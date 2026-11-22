"""Current-source Lean gate, separate from immutable publication snapshots.

Requires root-import coverage of every library module; runs every top-level
Lean file except the root and Lake configuration. No skip-success mode.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parents[1]


def clean_lean(s):
    """Remove nested comments and strings, preserving line boundaries."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(s):
        pair, c = s[i:i+2], s[i]
        if depth:
            if pair == '/-': depth += 1; i += 2; continue
            if pair == '-/': depth -= 1; i += 2; continue
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if quoted:
            if c == '\\': out.extend('  '); i += 2; continue
            if c == '"': quoted = False
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if pair == '/-': depth = 1; out.extend('  '); i += 2; continue
        if pair == '--':
            j = s.find('\n', i)
            if j < 0: break
            out.append(' ' * (j-i)); i = j; continue
        if c == '"': quoted = True; out.append(' '); i += 1; continue
        out.append(c); i += 1
    if depth or quoted:
        raise ValueError('Unclosed Lean comment/string')
    return ''.join(out)


def inventory(root):
    lean = root / 'Nullivance'
    files = sorted((lean / 'Nullivance').rglob('*.lean'))
    modules = {p.relative_to(lean).with_suffix('').as_posix().replace('/', '.'): p
               for p in files}
    all_sources = files + sorted(lean.glob('*.lean'))
    for p in all_sources:
        if re.search(r'\b(sorry|admit)\b', clean_lean(p.read_text(encoding='utf-8-sig'))):
            raise ValueError(f'Proof placeholder: {p}')
    modules['Nullivance'] = lean / 'Nullivance.lean'
    seen, pending = set(), ['Nullivance']
    while pending:
        name = pending.pop()
        if name in seen: continue
        if name not in modules: raise ValueError(f'Missing imported module: {name}')
        seen.add(name)
        body = clean_lean(modules[name].read_text(encoding='utf-8-sig'))
        for line in body.splitlines():
            if re.match(r'^\s*(?:(?:public|meta)\s+)*import\s', line):
                words = line.split()
                for dep in words[words.index('import')+1:]:
                    if dep == 'Nullivance' or dep.startswith('Nullivance.'):
                        pending.append(dep)
    missing = sorted(set(modules) - seen)
    if missing: raise ValueError('Outside default root imports: ' + ', '.join(missing))
    audits = sorted(p.name for p in lean.glob('*.lean')
                    if p.name not in {'Nullivance.lean', 'lakefile.lean'})
    for required in ['ResearchValidation.lean', 'RecognitionValidation.lean']:
        if required not in audits: raise ValueError(f'Missing required audit: {required}')
    return dict(modules=sorted(set(modules)-{'Nullivance'}), audits=audits)


def hashes(root):
    lean = root / 'Nullivance'
    paths = set((lean / 'Nullivance').rglob('*.lean')) | set(lean.glob('*.lean'))
    paths.update(p for p in [lean/'lean-toolchain', lean/'lake-manifest.json',
                            lean/'lakefile.toml', root/'scripts/Verify-LeanResearch.py',
                            root/'scripts/Test-LeanResearchGate.py'] if p.exists())
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(paths)}


def execute(args, cwd, log):
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(result.stdout)
    body = result.stdout.decode('utf-8', errors='replace')
    if result.returncode or re.search(r'\bsorryAx\b|declaration uses [\'\"]sorry', body):
        raise RuntimeError(f'Failed command {args}; exit={result.returncode}; see {log}')
    return dict(command=args, exit_code=result.returncode, log=log.name,
                sha256=hashlib.sha256(result.stdout).hexdigest(),
                native_dependency=('native_decide.ax_' in body or 'Lean.ofReduceBool' in body))


def run(root, jobs=2):
    started = datetime.now(timezone.utc)
    out = root / 'output/lean-research' / (started.strftime('%Y%m%dT%H%M%SZ')+'-'+uuid.uuid4().hex[:8])
    out.mkdir(parents=True, exist_ok=False)
    receipt = dict(status='running', started_utc=started.isoformat(), commands=[])
    path = out / 'receipt.json'
    def save(): path.write_text(json.dumps(receipt, indent=2)+'\n', encoding='utf-8')
    save()
    print(f'Evidence: {out}', flush=True)
    try:
        receipt['inputs'] = hashes(root)
        receipt['inventory'] = inventory(root)
        save()
        lean = root / 'Nullivance'
        for label, args in [('lean-version', ['lake','env','lean','--version']),
                            ('lake-build', ['lake','build'])]:
            receipt['commands'].append(execute(args, lean, out/(label+'.log')))
            save(); print(label+' passed', flush=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = {pool.submit(execute, ['lake','env','lean',name], lean,
                                   out/(name+'.log')): name
                       for name in receipt['inventory']['audits']}
            for future in as_completed(futures):
                receipt['commands'].append(future.result())
                save(); print(futures[future]+' passed', flush=True)
        if hashes(root) != receipt['inputs']:
            raise RuntimeError('Source inventory/bytes changed during verification')
        if inventory(root) != receipt['inventory']:
            raise RuntimeError('Coverage changed during verification')
        receipt['status'] = 'passed'
        print('All library modules covered and all audit entry points passed.', flush=True)
        return 0
    except BaseException as exc:
        receipt.update(status='failed', error=str(exc))
        print(str(exc), file=sys.stderr, flush=True)
        return 1
    finally:
        receipt['finished_utc'] = datetime.now(timezone.utc).isoformat()
        save()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 8: parser.error('--jobs must be between 1 and 8')
    sys.exit(run(ROOT, args.jobs))
