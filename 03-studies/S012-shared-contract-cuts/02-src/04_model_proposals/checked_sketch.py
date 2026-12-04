"""Choose a checked proof sketch using diagnostics from the native verifier."""


def obligations(verdict):
    errors = verdict["errors"]
    kinds = [error.partition(" | ")[0] for error in errors]
    if kinds and all(kind in {"assertion failed", "bitvector assertion not satisfied", "precondition not satisfied",
                              "postcondition not satisfied"} for kind in kinds):
        return kinds
    return ()


def usable_sketches(sketches):
    return sorted((pair for pair in sketches if obligations(pair[1])),
                  key=lambda pair: (pair[0].get("residuals", 99), len(pair[0]["body"])))


def without_failed_assertion(sketches):
    for draft, verdict in usable_sketches(sketches):
        failed = {e.partition(" | ")[2].strip() for e in verdict["errors"]
                  if e.startswith("assertion failed | ")}
        lines = draft["body"].splitlines()
        # Only standalone generated assertions with an exact diagnostic span.
        remove = {line for line in failed if line.startswith("assert(") and line.endswith(");")}
        if not remove:
            continue
        kept = [line for line in lines if line.strip() not in remove]
        if len(kept) < len(lines):
            yield "\n".join(kept)
