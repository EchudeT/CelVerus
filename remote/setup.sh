#!/usr/bin/env bash
set -Eeuo pipefail
trap 'rc=$?; echo "Setup failed at line $LINENO (exit $rc): $BASH_COMMAND" >&2' ERR
root=$(cd "$(dirname "$0")/.." && pwd)
data=${CEL_ENVIRONMENT:-${CEL_RUNTIME:?}}
cd "$data"
export HOME="$data/home" CARGO_HOME="$data/cargo" RUSTUP_HOME="$data/rustup" UV_CACHE_DIR="$data/uv-cache" UV_PYTHON_INSTALL_DIR="$data/python" XDG_CACHE_HOME="$data/cache" CARGO_BUILD_JOBS=4
mkdir -p "$HOME" "$data/bin" "$XDG_CACHE_HOME" "$data/tmp"
export PATH="$data/bin:$CARGO_HOME/bin:$PATH"
export TMPDIR="$data/tmp" CARGO_NET_GIT_FETCH_WITH_CLI=true GIT_TERMINAL_PROMPT=0
[ "$(uname -sm)" = 'Linux x86_64' ] || { echo "This run needs Linux x86_64"; exit 1; }
download() {
    local url="$1" output="$2" rc delay
    for delay in 2 5 0; do
        if curl -fLsS --connect-timeout 15 --retry 2 "$url" -o "$output.part"; then
            mv "$output.part" "$output"
            return 0
        else
            rc=$?
        fi
        case $rc in 5|6|7|18|28|35|52|55|56) ;; *) return "$rc";; esac
        if [ "$delay" = 0 ]; then return "$rc"; fi
        sleep "$delay"
    done
}
checkout() {
    local url="$1" dest="$2" rev="$3"
    if [ ! -d "$dest/.git" ]; then git init -q "$dest"; git -C "$dest" remote add origin "$url"; fi
    if ! git -C "$dest" cat-file -e "$rev^{commit}" 2>/dev/null; then git -C "$dest" fetch --depth=1 origin "$rev"; fi
    git -C "$dest" checkout -q --detach "$rev"
}
checkout https://github.com/asterinas/KVerus.git KVerus eb08a42fae875a9ee99bd90a49675c87351e1e85
git -C KVerus submodule update --init --recursive --depth=1
checkout https://github.com/microsoft/verus-proof-synthesis.git VeruSAGE 828bf018d43e11df1a06f20325d0bd16c2362834
checkout https://github.com/rikosellic/verus-mathspec-bench.git mathspec c6fbb0c4386670879020b7849602e27c3bd58db1
checkout https://github.com/asterinas/vostd.git vostd bf72a0aaa77fff4187cd28e519f3299f77d129be
mkdir -p vostd/tools
checkout https://github.com/asterinas/verus.git vostd/tools/verus 094174fbf257e9c568e3c01f84e8f09887cd2841
for patch in "$root/04-baseline/kverus/patches/"{task-local-verus-diagnostics,bound-error-window}.patch; do
    if ! git -C KVerus apply --reverse --check "$patch" 2>/dev/null; then git -C KVerus apply "$patch"; fi
done
if [ ! -x "$CARGO_HOME/bin/rustup" ]; then
    download https://sh.rustup.rs rustup-init.sh
    sh rustup-init.sh -y --no-modify-path --default-toolchain none
fi
rustup toolchain install 1.95.0 --profile minimal --component rust-src
rustup toolchain install 1.91.0 --profile minimal --component rustc-dev --component llvm-tools --component rust-src --component rustfmt
rustup default 1.95.0
if [ ! -x "$data/bin/uv" ]; then
    download https://astral.sh/uv/install.sh uv-install.sh
    UV_UNMANAGED_INSTALL="$data/bin" sh uv-install.sh
fi
uv python install 3.12
if [ ! -d venv ]; then uv venv --python 3.12 venv; fi
export VIRTUAL_ENV="$data/venv" PATH="$data/venv/bin:$PATH"
processor="$data/KVerus/processor/promex-verus"
"$VIRTUAL_ENV/bin/python" -c 'import tomllib,pathlib; d=tomllib.loads(pathlib.Path("KVerus/pyproject.toml").read_text()); pathlib.Path("kverus-requirements.txt").write_text("\n".join(x for x in d["project"]["dependencies"] if x!="promex-verus"))'
py="$VIRTUAL_ENV/bin/python"
probe="$data/tmp/python-cc"
mkdir -p "$probe"
cat > "$probe/probe.c" <<'EOF'
#include <Python.h>
int python_cc_probe(void) { return (int) Py_GetVersion()[0]; }
EOF
read -r -a pyflags <<< "$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("CFLAGS") or "")')"
pyinclude=$("$py" -c 'import sysconfig; print(sysconfig.get_path("include"))')
probe_cc() {
    "$1" "${pyflags[@]}" -fstack-clash-protection -std=c11 -fPIC -I"$pyinclude" -shared \
        "$probe/probe.c" -o "$probe/probe.so" >"$probe/last.log" 2>&1 &&
        "$py" -c 'import ctypes,sys; assert ctypes.PyDLL(sys.argv[1]).python_cc_probe() == ord("3")' \
        "$probe/probe.so" >>"$probe/last.log" 2>&1
}
python_cc=
for candidate in "${CC:-cc}" cc gcc clang /usr/bin/gcc-[0-9]* /usr/bin/clang-[0-9]* /opt/rh/*/root/usr/bin/gcc; do
    resolved=$(command -v "$candidate") || continue
    if probe_cc "$resolved"; then python_cc="$resolved"; break; fi
done
if [ -z "$python_cc" ]; then
    echo "No compatible system compiler for Python extensions. Installing a local Zig C compiler."
    zigdir="$data/python-build-cc"
    if [ ! -x "$zigdir/ziglang/zig" ]; then
        uv pip install --python "$py" --target "$zigdir" --only-binary=:all: 'ziglang==0.13.0'
    fi
    python_cc="$probe/zig-cc"
    printf '#!/bin/sh\nexec "%s" cc "$@"\n' "$zigdir/ziglang/zig" > "$python_cc"
    chmod +x "$python_cc"
    probe_cc "$python_cc" || { cat "$probe/last.log" >&2; exit 1; }
fi
echo "Python extension compiler: $python_cc"
CC="$python_cc" LDSHARED="$python_cc -shared" uv pip install --python "$py" "$processor/tree-sitter-verus" "$processor" -r kverus-requirements.txt \
  'langchain==0.3.30' 'langchain-community==0.3.31' 'langchain-chroma==0.2.6' 'langchain-openai==0.3.35' \
  'chromadb==1.5.9' requests azure-identity onnxruntime tokenizers psutil
"$py" -c 'from tree_sitter import Language, Parser; import tree_sitter_verus; assert Parser(Language(tree_sitter_verus.language())).parse(b"fn f() {}").root_node.child_count'
if [ ! -x verus-x86-linux/verus ]; then
    url=https://github.com/verus-lang/verus/releases/download/release/0.2026.05.17.e479cce/verus-0.2026.05.17.e479cce-x86-linux.zip
    download "$url" math-verus.zip
    unzip -oq math-verus.zip
fi
if git apply --directory=verus-x86-linux --check "$root/04-baseline/kverus/patches/verus-release-cargo-metadata.patch" 2>/dev/null; then
    git apply --directory=verus-x86-linux "$root/04-baseline/kverus/patches/verus-release-cargo-metadata.patch"
fi
if [ ! -x bin/PromeX-Verus ]; then
    cargo +1.95.0 build --release --manifest-path "$processor/Cargo.toml" --target-dir "$data/promex-build"
    cp "$data/promex-build/release/PromeX-Verus" bin/
fi
cargo +1.95.0 build --manifest-path "$data/VeruSAGE/utils/lynette/source/Cargo.toml"
if [ ! -x vostd/tools/verus/source/target-verus/release/verus ]; then
    (cd vostd/tools/verus/source
     test -x z3 || bash tools/get-z3.sh
     set +u
     source ../tools/activate
     vargo build --release)
fi
mkdir -p extra
cverus="$data/vostd/tools/verus/source/target-verus/release/verus"
RUSTUP_TOOLCHAIN=1.91.0 "$cverus" --crate-name vstd_extra --crate-type lib --edition=2021 --compile --export "$data/extra/vstd_extra.verusdata" -o "$data/extra/libvstd_extra.rlib" "$data/vostd/vstd_extra/src/lib.rs"
echo "Dependencies installed. Checking original crates and both panels."
