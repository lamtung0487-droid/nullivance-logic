from pathlib import Path
import json, zipfile, subprocess, sys, re, hashlib
root=Path(__file__).resolve().parent
repo=root.parents[2]
def sha(b):return hashlib.sha256(b).hexdigest()
def test_authoring():
    print("nonce 01a2b186-f5a8-7a5e-9115-1b0b29ddbe07")
    print("command:",subprocess.list2cmdline(["python",*sys.orig_argv[1:]]))
    print("artifact_sha256:",sha(Path("Paper-III-R6.zip").read_bytes()))
    assert sha(Path("CutRecognition.lean").read_bytes())=='8d61b53d59f428612d196d4f9f8ee8ce7800816adb9ee80ee3b126332e7a51c9'
    raw=Path('PositiveNoise.lean').read_text(encoding='utf8')
    assert not re.search(r'\b(?:sorry|axiom|admit|native_decide)\b',raw)
    assert re.findall(r'^theorem (\w+)',raw,re.M)==re.findall(r'^#print axioms (\w+)',raw,re.M)
    review=Path("Review.lean").read_text(encoding="utf8")
    assert not re.search(r'\b(?:sorry|axiom|admit|native_decide)\b',review)
    assert re.findall(r'^theorem (\w+)',review,re.M)==re.findall(r'^#print axioms (\w+)',review,re.M)
    assert all('theorem '+x in review for x in ('fixed_blocks_iff','tri_local','tri_no','strict_comparator','driver_budget','critical_cut'))
    assert all('theorem '+x in raw for x in ('controller_gap','online_gap','one_radius','possible_radius','race_cost','driver_solves','unbounded_depth'))
def test_rational():
    s=subprocess.check_output([sys.executable,'-B','crosscheck.py']).decode()
    print(s)
    assert '3072 masks; 1536 finite priors/radii; 216 race traces' in s
def test_boundary():
    s=subprocess.check_output([sys.executable,'-B','boundary.py']).decode()
    print(s)
    assert '594 triangle reports; 143 menus; 9 slides; 6 exact hits' in s
def test_spectrum():
    s=subprocess.check_output([sys.executable,'-B','spectrum.py']).decode()
    print(s)
    assert '1024 menu-prior pairs; 8640 window splits; 3 boundary controls' in s
    for name in ('Search','SearchKernel','Audit'):
        x=Path(name+'.lean').read_text(encoding='utf8')
        assert not re.search(r'\b(?:sorry|axiom|admit|native_decide)\b',x)
        assert re.findall(r'^theorem (\w+)',x,re.M)==re.findall(r'^#print axioms (\w+)',x,re.M)
def test_gate():
    with zipfile.ZipFile('Paper-III-R6.zip') as z:
        data=json.loads(z.read('Paper-III-R6/evidence/receipt.json'))
        assert data['status']=='passed' and len(data['commands'])==66
        assert len(data['inventory']['modules'])==230 and len(data['inventory']['audits'])==64
        for d in data['commands']:
            assert d['exit_code']==0 and sha(z.read('Paper-III-R6/evidence/'+d['log']))==d['sha256']
        print(data['status'],data['finished_utc'],len(data['commands']),[c['log'] for c in data['commands'] if c['native_dependency']])
def test_proofs():
    for module,n in [('FoundationProfile',84),('CutRecognition',35),('PositiveNoise',48),('Review',15),('SearchKernel',4),('Search',25),('Audit',14)]:
        log=Path(module+'.log').read_text(encoding='utf8')
        assert not re.search(r'sorryAx|warning:|error:',log)
        names=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
        assert len(names)==n
        for k,raw in names:
            assert not raw or {x.strip() for x in raw.split(',')}<={'propext','Quot.sound','Classical.choice'}
        print(module,n,sha(Path(module+'.lean').read_bytes()),sha(Path(module+'.log').read_bytes()))
def test_package():
    import fitz
    with fitz.open('III.pdf') as pdf:
        assert len(pdf)==18
        assert all(len(p.get_text())>800 for p in pdf)
    assert not re.search(r'Overfull|LaTeX Warning|undefined references',Path('III.log').read_text(encoding='utf8'))
    with zipfile.ZipFile('Paper-III-R6.zip') as z:
        assert z.testzip() is None
        items=z.read('Paper-III-R6/SHA256SUMS.txt').decode().splitlines()
        assert len(items)==len(z.namelist())-1
        for line in items:
            h,n=line.split('  ')
            assert sha(z.read('Paper-III-R6/'+n))==h
            if '/' not in n:assert sha(Path(n).read_bytes())==h
    for name in ['III.pdf','Paper-III-R6.zip']:print(name,sha(Path(name).read_bytes()))
def test_replay_bundle():
    import tempfile
    with tempfile.TemporaryDirectory(prefix='npl-iii-') as tmp:
        with zipfile.ZipFile('Paper-III-R6.zip') as z:
            assert all((Path(tmp)/p).resolve().is_relative_to(Path(tmp).resolve()) for p in z.namelist())
            z.extractall(tmp)
        folder=Path(tmp)/'Paper-III-R6'
        log=subprocess.check_output([sys.executable,'-B','check_files.py'],cwd=folder).decode()
        print(log)
        assert '66 base commands' in log
        assert subprocess.check_output([sys.executable,'-B','crosscheck.py'],cwd=folder).startswith(b'PASS:')
def test_cross_and_names():
    from fractions import Fraction as F
    h=F(1,2)
    rim=[F(j,100) for j in range(21,30)]
    for x in rim:
        for z in rim:
            # Test both splice orders; for x<z the crossed report is feasible below.
            assert (x+h-z<h)==(x<z)
            if x<z:assert min(x,h-z)>=F(1,5)
        for k in range(25):
            delta=F(1,2**(k+1))
            lo=max(F(1,5),x-delta)
            assert lo+h-x<h and x-lo<=delta
            # A rational name not exactly equal to x, at half the error budget.
            for n in range(k):
                name=x+F(1,2**(n+1))
                assert abs(name-lo)<=F(1,2**n)
    print("PASS: 81 splice orders; 225 name prefixes")
def test_named_coverage():
    for src in root.glob('*.lean'):
        expected=re.findall(r'^#print axioms (\S+)',src.read_text(encoding='utf8'),re.M)
        if src.stem!='FoundationProfile':
            expected=['Nullivance.PaperIII.'+x for x in expected]
        log=src.with_suffix('.log').read_text(encoding='utf8')
        assert expected==re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
