"""Check the original extracted bundle before replay (Python 3.11)."""
from pathlib import Path
import hashlib, json

base=Path(__file__).resolve().parent
lines=(base/'SHA256SUMS.txt').read_text().splitlines()
known={}
for line in lines:
    sha,name=line.split('  ',1)
    p=(base/name).resolve()
    if name in known or not p.is_relative_to(base) or hashlib.sha256(p.read_bytes()).hexdigest()!=sha:
        raise ValueError(name)
    known[name]=sha
run=json.loads((base/'evidence/receipt.json').read_text())
if run['status']!='passed' or len(run['commands'])!=66:
    raise ValueError('incomplete base audit')
for c in run['commands']:
    if c['exit_code']!=0 or known['evidence/'+c['log']]!=c['sha256']:
        raise ValueError(c['log'])
print('PASS:',len(known),'file digests;',len(run['commands']),'base commands')
