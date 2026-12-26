"""Check the review supplements against a built DR0201 tree. No network access here."""
from pathlib import Path
import re, sys, subprocess, json
from hashlib import sha256
root=Path(sys.argv[1]).resolve()
here=Path(__file__).resolve().parent
def need(value,msg):
    if not value: raise ValueError(msg)
def read(f):return f.read_text(encoding='utf8')
counts={'PrintedPolicy':3,'MixedGap':1,'DynamicIndex':40,'FoundationProfile':84}
def digest(path):return sha256(path.read_bytes()).hexdigest()
def inputs():return {n:digest(here/n) for n in ['V.tex','Nen-tang-Nullivance.md','audit.py']+[f+'.lean' for f in counts]}
before=inputs()
for name,num in counts.items():
    src=here/(name+'.lean')
    code=read(src)
    need(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',code),name)
    p=subprocess.run(['lake','env','lean',str(src)],cwd=root/'Nullivance',capture_output=True,stderr=None)
    text=(p.stdout+p.stderr).decode('utf8').replace('\r\n','\n')
    if p.returncode: print(text[-2400:].encode('ascii','backslashreplace').decode());sys.exit(p.returncode)
    need('sorryAx' not in text and 'warning:' not in text,name)
    if name in ('FoundationProfile','DynamicIndex'):
        key='L' if name=='FoundationProfile' else 'M'
        refs=re.findall(r'^~'+key+r'\d\d\s+(\S+)',read(here/'Nen-tang-Nullivance.md'),re.M)
        need(refs==[n.removeprefix('Nullivance.') for n in re.findall(r'^#check (\S+)',code,re.M)],(name,refs))
    lines=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
    expected=re.findall(r'^#print axioms (\S+)',code,re.M)
    need(len(lines)==len(expected),(name,len(lines),len(expected)))
    for (actual,deps),short in zip(lines,expected):
        need(actual==short or actual.endswith('.'+short),(actual,short))
        need(not set(filter(None,re.split(r',\s*',deps.strip())))-{'propext','Classical.choice','Quot.sound'},(actual,deps))
    if name in ('FoundationProfile','DynamicIndex'):
        need(expected==re.findall(r'^#check (\S+)',code,re.M),name)
    need(len(expected)==num,name)
    (here/(name+'.log')).write_text(text,encoding='utf8',newline='\n')
    print(name,'exit 0;',len(lines),'dependency reports OK',flush=True)
need(before==inputs(),'manuscripts or review code changed')
receipt=dict(inputs=before,output={f+'.log':digest(here/(f+'.log')) for f in counts},reports=counts)
(here/'supplements.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8',newline='\n')
