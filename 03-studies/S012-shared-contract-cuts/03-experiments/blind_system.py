"""Generate from masked CortenMM interfaces, then independently inspect historical certificates."""
from collections import Counter, defaultdict
from contextlib import contextmanager
from pathlib import Path
import hashlib
import json
import re
import tempfile
from unittest.mock import patch

import path_induction as p
from system_contracts import Grounder
from system_native import load
from system_portfolio import path_proofs
from witness_index import Catalog
from witness_native import inventory, trial
from witness_search import Screen


RUN = p.STUDY / '04-results/20261119-014'
OUT = RUN / '01-outputs'
PREVIOUS = p.STUDY / '04-results/20261119-012/01-outputs'


@contextmanager
def masked_project(repo='cortenmm'):
    # Keep byte offsets and line numbers stable, including multibyte characters.
    owner, field = (p, 'SRC') if repo=='cortenmm' else (p.rep, 'SOURCE')
    original = getattr(owner, field)
    parser = p.rep.syntax()
    counts = Counter()
    with tempfile.TemporaryDirectory(dir=p.rep.WORKSPACE / '.cache') as directory:
        root = Path(directory)
        for file in (original / 'src').rglob('*.rs'):
            source = file.read_bytes()
            data = bytearray(source)
            def blank(start, end):
                data[start:end] = re.sub(rb'[^\r\n]', b' ', source[start:end])
            def visit(node):
                if node.type in ('line_comment', 'block_comment'):
                    blank(node.start_byte, node.end_byte)
                    return
                if node.type == 'function_item':
                    body = p.arg(node, 'body')
                    if body:
                        head = source[node.start_byte:body.start_byte]
                        if not re.search(rb'\bspec\s+fn\b', re.sub(rb'//[^\n]*|/\*.*?\*/', b' ', head, flags=re.S)):
                            blank(body.start_byte + 1, body.end_byte - 1)
                            counts['erased_bodies'] += 1
                            for part in node.named_children:
                                if part != body:
                                    visit(part)
                            return
                for child in node.named_children:
                    visit(child)
            visit(parser.parse(source).root_node)
            dst = root / file.relative_to(original)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
            counts['files'] += 1
        with patch.object(owner, field, root):
            yield counts


def fresh_space():
    with masked_project() as counts:
        cat = Catalog('cortenmm')
        grounding = Grounder(cat)
        screen = Screen(cat)
        paths = path_proofs()
        pools = {}
        fingerprints = {}
        for task in cat.tasks:
            decl = cat.target_by_pos[task['file'], task['line'], task['name']]
            block = p.arg(decl.node, 'body')
            if block.text.strip(b'{} \r\t\n'):
                raise ValueError('Target body visible during generation')
            simple = screen.target(task)['plans']
            options = ['{}', *(plan['body'] for plan in simple)]
            path = paths.get((task['file'], task['name']))
            if path:
                options.append('\n'.join(path))
            calls = grounding.target(task)['candidates']
            fingerprints[task['id']] = fingerprints_for(simple,calls)
            rendered = {}
            for call in calls:
                line = call['line']
                rendered[line] = line
                if call['guards']:
                    prefix = 'if ' + ' && '.join('(' + g + ')' for g in call['guards']) + ' { '
                    if not line.startswith(prefix) or not line.endswith(' }'):
                        raise ValueError('Guard rendering mismatch')
                    direct = line[len(prefix):-2]
                    rendered[direct] = direct
            pools[task['id']] = (options, rendered)
        return pools, dict(counts), paths, fingerprints


def fingerprints_for(simple, calls):
    def digest(value):
        data = json.dumps(value, sort_keys=True, ensure_ascii=False).encode()
        return hashlib.sha256(data).hexdigest()
    return dict(contract=digest(simple), grounded=digest(calls))


def main():
    p.rep.environment()
    pools, masking, paths, fingerprints = fresh_space()
    # Evaluation starts here. Match candidate membership, never use an old
    # line as a proposed proof if the new generator did not emit that line.
    archived = load(PREVIOUS / 'portfolio-bodies.json')
    previous_contracts = {r['id']:r['plans'] for r in load(p.STUDY/'04-results/20261119-009/01-outputs/cortenmm-search.json')}
    previous_calls = {r['id']:r['candidates'] for r in load(PREVIOUS/'plans.json')}
    historical_fingerprints = {k:fingerprints_for(previous_contracts[k],previous_calls[k]) for k in pools}
    differences = {kind:[k for k in pools if fingerprints[k][kind]!=historical_fingerprints[k][kind]]
                   for kind in ('contract','grounded')}
    rebuilt = {}
    kinds = defaultdict(list)
    for key, body in archived.items():
        options, dictionary = pools[key]
        if body in options:
            rebuilt[key] = options[options.index(body)]
            kinds['empty' if body == '{}' else 'whole_template'].append(key)
        else:
            lines = body.splitlines()
            if lines[0:1] == ['{'] and lines[-1:] == ['}'] and all(line in dictionary for line in lines[1:-1]):
                rebuilt[key] = '{\n' + '\n'.join(dictionary[line] for line in lines[1:-1]) + '\n}'
                kinds['call_sequence'].append(key)
    meta = {r['id']: r for r in inventory('cortenmm')}
    all_helpers = {k:'\n'.join(paths[m['file'],m['name']]) for k,m in meta.items() if (m['file'],m['name']) in paths}
    previous_helpers = load(PREVIOUS/'portfolio-before.json')['paths']
    native, _ = trial('cortenmm', rebuilt, meta)
    if not native['verified']:
        raise ValueError('Reconstructed portfolio failed native certification')
    p.rep.dump(OUT / 'audit-bodies.json', rebuilt)
    p.rep.dump(OUT / 'audit.json', dict(masking=masking, scanned=len(pools), native=native,
               sources=kinds, reconstructed=len(rebuilt), missing=sorted(archived.keys()-rebuilt.keys()),
               induced_paths=sorted(all_helpers), identical_induction_space=(all_helpers==previous_helpers),
               ordered_menu_differences=differences, fingerprints=fingerprints))
    print('audited', len(rebuilt), 'of', len(archived), native['summary'], flush=True)


if __name__ == '__main__':
    main()
