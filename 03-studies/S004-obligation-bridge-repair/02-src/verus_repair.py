"""Source browsing, proof edits and author-compatible VerusWeave acceptance."""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

STUDY = Path(__file__).resolve().parents[1]
RESEARCH = STUDY.parents[1]
VENDOR = RESEARCH / '90-resources/vendor'
UPSTREAM = RESEARCH / '90-resources/benchmarks/verusweave/upstream'
CACHE = RESEARCH / '.cache'
tempfile.tempdir = str(CACHE)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


API = load('verus_model_api', RESEARCH / 'tools/model-api/run.py')
LYNETTE = load('verus_lynette', UPSTREAM / 'lynette/lynette.py')


def save(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2), encoding='utf-8')


def stop_verifier(process):
    # The Verus launcher starts rustup and rust_verify. Any surviving descendant
    # holding a pipe open prevents communicate() from observing EOF on Windows.
    if os.name == 'nt':
        helper = """import psutil, sys
try:
    root = psutil.Process(int(sys.argv[1]))
    for proc in [*reversed(root.children(recursive=True)), root]:
        try:
            proc.kill()
        except psutil.NoSuchProcess:
            pass
except psutil.NoSuchProcess:
    pass
"""
        try:
            stopped = subprocess.run([sys._base_executable, '-c', helper, str(process.pid)],
                                     capture_output=True, timeout=5)
            if stopped.returncode == 0:
                return
            subprocess.run(['taskkill', '/PID', str(process.pid), '/T', '/F'],
                           capture_output=True, timeout=5)
        except (OSError, subprocess.TimeoutExpired):
            pass
    if process.poll() is None:
        process.kill()


def tool(name, description, properties):
    return dict(type='function', name=name, description=description, strict=True,
                parameters=dict(type='object', properties=properties,
                                required=list(properties), additionalProperties=False))


TOOLS = [
    tool('read_source', 'Read an inclusive line range of the current candidate, with line numbers.',
         dict(start_line=dict(type='integer'), end_line=dict(type='integer'))),
    tool('search_source', 'Find a regular expression in the current source, with two lines of context.',
         dict(pattern=dict(type='string'))),
    tool('read_report', 'Read an inclusive line range of a saved verifier report. Reports are initial-feedback.txt or check-NN.txt.',
         dict(report=dict(type='string'), start_line=dict(type='integer'), end_line=dict(type='integer'))),
    tool('search_report', 'Search a saved verifier report by regular expression, returning matching line numbers and nearby lines.',
         dict(report=dict(type='string'), pattern=dict(type='string'))),
    tool('edit_source', 'Replace one unique exact source fragment with new proof code. Use enough context to make old unique.',
         dict(old=dict(type='string'), new=dict(type='string'))),
    tool('verify', 'Verify the current complete candidate using Verus and the author modification checker.', {}),
]

BRIDGE_TOOL = tool('check_bridge',
    'Check a ghost relationship in two stages using native Verus. '
    'First write the helper contract, an initial proof body and its actual call in the candidate. '
    'The consumer is checked first under called contracts. If it passes, the producer is checked '
    'to establish the helper contract. Revise the relationship or its application when the consumer '
    'fails; complete the helper proof when only the producer fails. Complete verification decides success. '
    'Use an empty module string for root functions and a module path for nested functions. '
    'For methods, give Type::method as the function and the module path separately.',
    dict(producer_module=dict(type='string'), producer=dict(type='string'),
         consumer_module=dict(type='string'), consumer=dict(type='string')))


GHOST = '''Work backward from each failed goal to the ghost relationship it needs.
For atomic operations, connect the concrete result with the abstract protocol state
and tracked resource ownership; restore resource transfers at the operation that
justifies them. For state-machine transitions, derive the post-state invariant from
the pre-state invariant and transition conditions. Use ghost state to retain needed
history or witnesses, and instantiate existing lemmas at their actual consumer.
Choose relationships that both establish the goal and can be maintained by the code.
All actual proofs must pass complete verification.'''


class SourceTools:
    def __init__(self, original, folder, max_checks=64):
        self.original = original
        self.source = original
        self.folder = folder
        self.path = folder / 'candidate.rs'
        self.path.write_text(original, encoding='utf-8')
        self.max_checks = max_checks
        self.checks = []
        self.replayed_seconds = 0
        self.accepted = False
        self.dirty = False
        self.env = dict(os.environ, RUSTUP_HOME=str(VENDOR / 'rustup'),
                        CARGO_HOME=str(VENDOR / 'cargo'), TEMP=str(CACHE), TMP=str(CACHE))
        self.checker = LYNETTE.Lynette()
        self.checker.meta_command = [str(VENDOR / 'lynette/lynette.exe')]
        self.checker.env = self.env

    def execute(self, name, arguments, seconds_left=600):
        if name in {'read_source', 'read_report'}:
            lines = (self.source if name == 'read_source' else
                     (self.folder / Path(arguments['report']).name).read_text(encoding='utf-8')).splitlines()
            start = max(1, arguments['start_line'])
            end = min(len(lines), arguments['end_line'], start + 249)
            return '\n'.join(f'{i}: {lines[i-1]}' for i in range(start, end+1))[:20000]
        if name in {'search_source', 'search_report'}:
            pattern = re.compile(arguments['pattern'])
            lines = (self.source if name == 'search_source' else
                     (self.folder / Path(arguments['report']).name).read_text(encoding='utf-8')).splitlines()
            hits = [i for i, line in enumerate(lines) if pattern.search(line)][:30]
            visible = sorted({j for i in hits for j in range(max(0, i-2), min(len(lines), i+3))})
            return '\n'.join(f'{i+1}: {lines[i]}' for i in visible)[:16000] or 'No matches.'
        if name == 'edit_source':
            old, new = arguments['old'], arguments['new']
            count = self.source.count(old) if old else 0
            if count != 1:
                return f'Edit needs one exact match; found {count}. Read the current source and include unique context.'
            self.source = self.source.replace(old, new, 1)
            self.path.write_text(self.source, encoding='utf-8')
            self.accepted, self.dirty = False, True
            return 'Source updated.'
        if name == 'verify':
            return self.verify(seconds_left)
        if name == 'check_bridge':
            if ((arguments['producer_module'], arguments['producer']) ==
                    (arguments['consumer_module'], arguments['consumer'])):
                return ('Choose the auxiliary ghost proof as producer and its distinct actual caller as consumer. '
                        'Use read_report or search_report to inspect ordinary verification errors.')
            started, replayed = time.perf_counter(), self.replayed_seconds
            feedback = []
            for role in ['consumer', 'producer']:
                remaining = seconds_left - (time.perf_counter()-started+self.replayed_seconds-replayed)
                if remaining <= 0:
                    feedback.append('Task time budget used.')
                    break
                feedback.append(self.verify(remaining, dict(role=role, module=arguments[role+'_module'],
                                                           function=arguments[role])))
                if not self.checks[-1]['verifier_accepted']:
                    feedback.append('Next: revise the ghost contract and its application to establish the consumer goal.'
                                    if role == 'consumer' else
                                    'Next: keep the useful consumer connection and prove the producer contract.')
                    break
            return '\n\n'.join(feedback) + ('\nThe producer contract needs a passing producer query. '
                'A passing consumer query is conditional on called contracts. '
                'Complete verification establishes the entire repair.')
        raise ValueError('Use the available source, report and verification tools.')

    def verify(self, seconds_left=600, selection=None):
        if self.max_checks and len(self.checks) >= self.max_checks:
            return 'Verification budget used. Complete the proof using the existing feedback.'
        number = len(self.checks) + 1
        record = self.folder / f'check-{number:02d}.json'
        if record.exists():
            row = json.loads(record.read_text(encoding='utf-8'))
            self.replayed_seconds += row['seconds']
        else:
            command = [str(VENDOR / 'verus-0.2026.08.30/verus.exe'), '--output-json',
                       '--rlimit', '30', '--num-threads', '1', str(self.path)]
            if selection:
                command += (['--verify-only-module', selection['module']] if selection['module'] else ['--verify-root'])
                command += ['--verify-function', selection['function']]
            start = time.perf_counter()
            process = subprocess.Popen(command, cwd=self.folder, env=self.env, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE, text=True, encoding='utf-8', errors='replace')
            timeout = False
            try:
                stdout, stderr = process.communicate(timeout=max(1, min(600, seconds_left)))
            except subprocess.TimeoutExpired:
                timeout = True
                stop_verifier(process)
                try:
                    stdout, stderr = process.communicate(timeout=5)
                except subprocess.TimeoutExpired:
                    stdout, stderr = '', 'Timeout while draining verifier output pipes.'
            try:
                verification = json.loads(stdout).get('verification-results', {})
            except json.JSONDecodeError:
                verification = {}
                stderr = stdout + '\n' + stderr
            scope_passed = (verification.get('verified', 0) > 0 and verification.get('errors') == 0
                            and not verification.get('encountered-error')) if selection else verification.get('success')
            verifier_accepted = bool(not timeout and process.returncode == 0 and scope_passed)
            checker_accepted = False
            checker_feedback = ''
            if verifier_accepted and not selection:
                try:
                    checker_accepted = self.checker.proof_completion_code_change_is_safe(self.original, self.source)
                    checker_feedback = 'Author modification checker: ' + ('accepted.' if checker_accepted else
                        'restore the original executable code, contracts and existing trusted assumptions.')
                except LYNETTE.LynetteCheckerError as error:
                    checker_feedback = 'Author checker error: ' + str(error)
            feedback = stderr.replace(str(self.path), 'candidate.rs') + '\n' + checker_feedback
            if timeout:
                feedback += '\nVerification process time limit reached.'
            if verifier_accepted and not selection:
                feedback += '\nComplete Verus verification passed.'
            if selection:
                scope = selection['module']+'::'+selection['function'] if selection['module'] else selection['function']
                feedback = (f"{selection['role'].upper()} QUERY: {scope}\n" + feedback +
                            '\nScoped verification: ' + ('PASS.' if verifier_accepted else 'UNRESOLVED.'))
            else:
                feedback += '\nFinal acceptance: ' + ('PASS.' if verifier_accepted and checker_accepted else 'FAIL.')
            (self.folder / f'check-{number:02d}.txt').write_text(feedback, encoding='utf-8')
            row = dict(exit_code=process.returncode, timeout=timeout, verification=verification,
                       verifier_accepted=verifier_accepted, checker_accepted=checker_accepted,
                       accepted=verifier_accepted and checker_accepted,
                       seconds=round(time.perf_counter()-start, 3), diagnostic=feedback)
            if selection:
                row['selection'] = selection
            save(record, row)
        self.checks.append(row)
        if not selection:
            self.accepted, self.dirty = row['accepted'], False
        status = ('PASS' if row['verifier_accepted'] else 'UNRESOLVED') if selection else (
            'PASS' if row['accepted'] else 'FAIL')
        label = selection['role'].upper() if selection else 'Complete verification'
        result = row.get('verification', {})
        report = f'check-{number:02d}.txt'
        return (f'{label}: {status}. Verified {result.get("verified", 0)}, '
                f'proof errors {result.get("errors", 0)}. Full report: {report} '
                f'({len(row["diagnostic"].splitlines())} lines). '
                'Use search_report to locate errors and read_report for their context.')
