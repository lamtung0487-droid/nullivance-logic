"""Execute in the paper directory: python -B verify.py path/to/project [prepare|quick]."""
from pathlib import Path
import hashlib, re, os, shutil, subprocess, sys
here=Path(__file__).resolve().parent
proj=Path(sys.argv[1]).resolve()
lean=proj/'Nullivance'
mode=sys.argv[2] if len(sys.argv)>2 else 'full'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(name,args):
    print('running',name,flush=True)
    r=subprocess.run(args,cwd=here,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (here/(name+'.log')).write_bytes(r.stdout)
    msg=r.stdout.decode('utf8',errors='replace')
    if r.returncode or any(k in msg for k in ['warning:','sorryAx','error:','uses ' + "'sorry'"]):
        print(msg[:3500]);sys.exit(1)
    src=(here/(name+'.lean')).read_text(encoding='utf8')
    expected=re.findall(r'^#print axioms (\S+)',src,re.M)
    if name!='FoundationProfile':
        if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src):raise ValueError('placeholder')
        if expected!=re.findall(r'^theorem (\w+)',src,re.M):raise ValueError('audit coverage')
        expected=['Nullivance.PaperIII.'+x for x in expected]
    audits=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",msg,re.M)
    if [k for k,_ in audits]!=expected or len(audits)!={'FoundationProfile':84,'CutRecognition':35,'PositiveNoise':48,'Review':15,'SearchKernel':4,'Search':25,'Audit':14}[name]:
        raise ValueError('audit log incomplete or wrong declarations')
    for k,raw in audits:
        if raw and not {x.strip() for x in raw.split(',')}<={'propext','Quot.sound','Classical.choice'}:raise ValueError(k)
    print('audits:',len(audits))
    print('OK',name,sha(here/(name+'.log')),flush=True)
    return msg
if mode not in ('full','prepare','quick','env'):raise ValueError('invalid mode')
if mode not in ('quick','env'):
    if sha(here/'CutRecognition.lean')!='8d61b53d59f428612d196d4f9f8ee8ce7800816adb9ee80ee3b126332e7a51c9':raise ValueError('cut source changed')
    if sha(here/'PositiveNoise.lean')!='eaf79d25237116dc7e5915de5ac2ae53fe0340118b16913f6f2a24e11afde508':raise ValueError('R3 supplement changed')
    src=proj/'publications'/'DR0201-R3-V-RC1'/'FoundationProfile.lean'
    if not src.exists():src=here/src.name
    if not (here/src.name).exists():shutil.copyfile(src,here/src.name)
    if sha(here/src.name)!='20fcf61cf77dcbf3afa269188314424b256e3d6ef753aad2e3d3ddf9756b2e6a':raise ValueError('profile source changed')
if mode!='env':
    sys.exit(subprocess.call(['lake','env',sys.executable,'-X','utf8','-B',str(here/'verify.py'),str(proj),'env',mode],cwd=lean))
mode=sys.argv[3]
os.environ['LEAN_PATH']=str(here)+os.pathsep+os.environ.get('LEAN_PATH','')
if mode!='quick':
    run('FoundationProfile',['lean','-o','FoundationProfile.olean','FoundationProfile.lean'])
    run('CutRecognition',['lean','-o','CutRecognition.olean','CutRecognition.lean'])
    run('PositiveNoise',['lean','-o','PositiveNoise.olean','PositiveNoise.lean'])
    if sha(here/'Review.lean')!='78df05c32d9810dc5be72f0f2bda3142e26944da2d0c74575071f16b9414e7f3':raise ValueError('R4 supplement changed')
    run('Review',['lean','-o','Review.olean','Review.lean'])
if mode=='prepare':sys.exit(0)
run('SearchKernel',['lean','-o','SearchKernel.olean','SearchKernel.lean'])
run('Search',['lean','-o','Search.olean','Search.lean'])
msg=run('Audit',['lean','Audit.lean'])
print('\n'.join(l for l in msg.splitlines() if 'warning:' in l or 'error:' in l))
