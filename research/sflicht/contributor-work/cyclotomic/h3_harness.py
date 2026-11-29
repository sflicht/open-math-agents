#!/usr/bin/env python3
"""Build genuine H3 ancestors with selective imports, then audit the exact candidate bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


H3_PARENT = 'Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1'
ROOT_REDUCTION = 'Erdos1052.erdos_1052.R1'
IMPORTS = '''Mathlib.Analysis.SpecificLimits.Basic Mathlib.NumberTheory.Divisors
Mathlib.Data.Nat.Squarefree Mathlib.NumberTheory.Padics.PadicVal.Basic
Mathlib.NumberTheory.LucasPrimality Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
Mathlib.FieldTheory.Finite.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Order.Interval.Finset.Nat
Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Ring.GeomSum Mathlib.Tactic.NormNum.Prime
Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp
Mathlib.Tactic.IntervalCases Mathlib.Tactic.ReduceModChar Mathlib.Tactic.NormNum'''.split()


def write_changed(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != content:
        path.write_bytes(content)


def ancestors():
    proof_id = H3_PARENT
    result = []
    while True:
        result.append(proof_id)
        if proof_id == ROOT_REDUCTION:
            return list(reversed(result))
        proof_id = proof_id.rsplit('.', 2)[0]


def prepare(repo, fc, run):
    expected = json.loads((repo / 'data/catalog.json').read_bytes())['meta']['upstreamCommit']
    actual = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
    if actual != expected:
        raise SystemExit(f'Wrong formal-conjectures commit. Expected {expected}, found {actual}')
    source = (fc / 'FormalConjectures/ErdosProblems/1052.lean').read_text()
    exact = source[source.index('namespace Erdos1052'):source.index('/--\nAre there only finitely')]
    core = '\n'.join('import ' + name for name in IMPORTS) + '\n' + exact + 'end Erdos1052\n'
    modules = ['FormalConjectures/ErdosProblems/1052']
    write_changed(run / (modules[0] + '.lean'), core.encode())
    hashes = []
    for proof_id in ancestors():
        file = repo / 'reductions' / (proof_id + '.lean')
        original = file.read_bytes()
        hashes.append(f'{hashlib.sha256(original).hexdigest()}  {file.name}')
        body = original.decode().replace('\nimport Mathlib\n', '\n')
        if proof_id == ROOT_REDUCTION:
            body = body[:body.index('theorem main :')] + body[body.rindex('end OMA.'):]
        if proof_id == 'Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1':
            body = 'import Mathlib.Algebra.Order.Field.GeomSum\n' + body
        module = 'OMAReductions/R_' + proof_id.replace('.', '_')
        modules.append(module)
        write_changed(run / (module + '.lean'), body.encode())
    write_changed(run / 'sources.sha256', ('\n'.join(hashes) + '\n').encode())
    return modules


def run_lean(args, log, env, cwd):
    with log.open('w') as out:
        result = subprocess.run(['lean', *args], cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text(), file=sys.stderr)
        raise SystemExit(result.returncode)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, required=True)
    p.add_argument('--fc', type=Path, help='Default: REPO/.oma/formal-conjectures')
    p.add_argument('--work', type=Path, required=True, help='Private, isolated working directory')
    p.add_argument('--proof', type=Path, help='Default: REPO/proofs/<fixed H3 target>.lean')
    p.add_argument('--jobs', type=int, default=2, help='Number of Lean worker threads')
    p.add_argument('--ancestors-only', action='store_true')
    args = p.parse_args()
    repo = args.repo.resolve()
    fc = (args.fc or repo / '.oma/formal-conjectures').resolve()
    run = args.work.resolve()
    env = os.environ.copy()
    env['LEAN_PATH'] = str(run) + ':' + env.get('LEAN_PATH', '')
    previous_time = 0
    modules = prepare(repo, fc, run)
    oleans = fc / '.lake/packages/mathlib/.lake/build/lib/lean'
    needed = IMPORTS + ['Mathlib.Algebra.Order.Field.GeomSum']
    missing = [m for m in needed if not (oleans / (m.replace('.', '/') + '.olean')).is_file()]
    if missing:
        print('Building the missing Mathlib modules', flush=True)
        subprocess.run(['lake', 'build', *missing], cwd=fc, check=True)
    for name in modules:
        src, obj, log = (run / (name + ext) for ext in ['.lean', '.olean', '.log'])
        if not obj.exists() or obj.stat().st_mtime_ns < max(previous_time, src.stat().st_mtime_ns):
            print(f'Checking {name}', flush=True)
            run_lean(['-j', str(args.jobs), '-R', str(run), '-o', str(obj), str(src)], log, env, run)
        previous_time = obj.stat().st_mtime_ns
    if args.ancestors_only:
        return
    file = args.proof or repo / 'proofs' / (H3_PARENT + '.H3.lean')
    original = file.read_bytes()
    digest = hashlib.sha256(original).hexdigest()
    target = 'OMA.R_' + H3_PARENT.replace('.', '_') + '.H3'
    guard = f'\nexample : _root_.{target} := _root_.OMA.solution\n#print axioms OMA.solution\n'
    src, log = run / 'Submission.lean', run / 'Submission.log'
    write_changed(src, original + guard.encode())
    print('Checking H3 proof at SHA256 ' + digest, flush=True)
    run_lean(['-j', str(args.jobs), str(src)], log, env, run)
    text = log.read_text()
    ax = re.search(r"'OMA\.solution' depends on axioms: \[(.*?)\]", text, re.S)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    if ax is None or not {x.strip() for x in ax[1].split(',')} <= allowed:
        raise SystemExit('Missing or invalid axiom audit. Read ' + str(log))
    if original != file.read_bytes():
        raise SystemExit('Proof changed during validation. Run again to audit the current bytes.')
    print(ax[0] + '\nSHA256 ' + digest)


if __name__ == '__main__':
    main()
