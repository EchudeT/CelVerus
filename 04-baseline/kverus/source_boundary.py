"""Constrain Python-side Rust source writes to one task and its trace directory."""
import json
import os
from pathlib import Path
import sys
import time


def install_source_boundary(roots, evidence):
    roots = tuple(Path(root).resolve() for root in roots)
    evidence = Path(evidence)
    evidence.parent.mkdir(parents=True, exist_ok=True)

    def check(path, event):
        if not isinstance(path, (str, bytes, os.PathLike)):
            return
        target = Path(os.fsdecode(path)).resolve()
        if target.suffix.lower() != '.rs' or any(target.is_relative_to(root) for root in roots):
            return
        with evidence.open('a', encoding='utf-8') as stream:
            stream.write(json.dumps(dict(event=event, path=str(target),
                allowed_roots=[str(root) for root in roots], time_ns=time.time_ns()))+'\n')
        raise PermissionError(f'Rust source write outside task boundary: {target}')

    def audit(event, args):
        if event == 'open':
            path, mode, flags = args
            if (isinstance(mode, str) and any(c in mode for c in 'wax+')) or (
                    isinstance(flags, int) and flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND)):
                check(path, event)
        elif event in ('os.rename', 'os.link'):
            check(args[0], event)
            check(args[1], event)
        elif event in ('os.remove', 'os.truncate'):
            check(args[0], event)

    sys.addaudithook(audit)
