"""Independent checks, without invoking a Lean process."""
from fractions import Fraction as F
from pathlib import Path
import sys, re, subprocess
here=Path(__file__).resolve().parent
def need(x,msg):
    if not x: raise ValueError(msg)
def path(rho,k):
    l,h=F(0),F(1,16)
    g=lambda x:min(2*x,F(1,4)+x/2)
    for i in range(k):
        yield l,h-l
        l=min(F(1,2),g(l)+rho)
        h=max(l,g(h)-rho)
for r,u,expected in [(4,128,[8,12,20,29,21.5,6.75,0]),(3,256,[16,26,46,67.5]),(5,256,[16,22,34,48.5])]:
    series=list(path(F(r,256),len(expected)))
    gaps=[u*d for l,d in series]
    need(gaps==expected,'gaps')
    hits=[i for i,x in enumerate(gaps) if x>u//8]
    if r==5: need([256*series[i][0]+16 for i in hits]==[31,51],'controller')
    print(r,'/256; scale',u,'gaps',*map(str,gaps),'clear',hits)
md=(here/'Nen-tang-Nullivance.md').read_text(encoding='utf8')
tex=(here/'V.tex').read_text(encoding='utf8')
need(re.findall(r'^\[(\d+)\] .* \| https://',md,re.M)==list(map(str,range(1,25))),'references')
for key,filename,k in [('L','FoundationProfile',84),('M','DynamicIndex',40)]:
    items=re.findall(r'^~'+key+r'(\d\d)\s+(\S+)',md,re.M)
    names=re.findall(r'^#check (\S+)',(here/(filename+'.lean')).read_text(encoding='utf8'),re.M)
    need(items==[(f'{i:02}',n.removeprefix('Nullivance.')) for i,n in enumerate(names,1)] and len(items)==k,filename)
cites=set(re.findall(r'\\cite(?:\[.*?\])?\{(.*?)\}',tex))
bib=re.findall(r'\\bibitem\{(.*?)\}',tex)
need(cites==set(bib) and len(cites)==len(bib)==7,bib)
for u in re.findall(r'\\href\{(https://[^}]+)\}',tex):
    need(u in md,u)
print('R3 24 sources, 124 Lean index entries, V 7 bibliography keys and shared targets OK')
if __name__=='__main__':
    root=Path(sys.argv[1]).resolve()
    for n in ['LeanResearchGate','DestructiveRecognition','CrossActivation','CoupledRecognition','PlaneRecognition']:
        cmd=['python','-B','scripts/Test-'+n+'.py']
        run=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (here/('Test-'+n+'.log')).write_bytes(run.stdout)
        print(n,run.returncode,run.stdout[-160:].decode(errors='replace'),flush=True)
        run.check_returncode()
