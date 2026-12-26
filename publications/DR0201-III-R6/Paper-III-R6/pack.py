from pathlib import Path
from hashlib import sha256
import json, zipfile
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Run without -O")
ev=here.parents[1]/"lean-research"/"20261226T084546Z-3492211e"
r=json.loads((ev/'receipt.json').read_text())
assert r['status']=='passed' and len(r['commands'])==66
art={n:(here/n).read_bytes() for n in ['Audit.lean','Audit.log','SearchKernel.lean','SearchKernel.log','Search.lean','Search.log','spectrum.py','Review.lean','Review.log','boundary.py','pack.py','test_bundle.py','check_files.py','CLAIM.md','crosscheck.py','PositiveNoise.lean','PositiveNoise.log','III.pdf','III.tex','REVIEW-VI.md','README.md','verify.py','CutRecognition.lean','CutRecognition.log','FoundationProfile.lean','FoundationProfile.log']}
for c in r['commands']:
    data=(ev/c['log']).read_bytes()
    assert c['exit_code']==0 and sha256(data).hexdigest()==c['sha256']
    art['evidence/'+c['log']]=data
art['evidence/receipt.json']=(ev/'receipt.json').read_bytes()
manifest=''.join(sha256(b).hexdigest()+'  '+k+'\n' for k,b in sorted(art.items()))
art['SHA256SUMS.txt']=manifest.encode()
with zipfile.ZipFile(here/'Paper-III-R6.zip','w') as z:
    for k,b in art.items():
        z.writestr(zipfile.ZipInfo('Paper-III-R6/'+k),b,compress_type=zipfile.ZIP_DEFLATED)
print('verified logs and packed',len(art))
