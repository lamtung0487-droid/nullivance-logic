from pathlib import Path
import hashlib, re, subprocess, sys, uuid, os
import fitz, requests, bs4, pytest

root = Path(__file__).parent
original = root.parent/'DR0201-R3-V-RC1'
stem = 'Nullivance-Foundations-R3-EN'
title = 'Foundations of Nullivance: From Two Evidence Channels to State-Changing Measurements'
vi = (original/'Nen-tang-Nullivance.md').read_text(encoding='utf-8')
en = (root/(stem+'.md')).read_text(encoding='utf-8')
pdf = (root/(stem+'.pdf')).read_bytes()
doc = fitz.open(stream=pdf, filetype='pdf')
def sha(b):
    return hashlib.sha256(b).hexdigest()

print('run_nonce:',os.getenv('R3_RUN_NONCE') or uuid.uuid4())
print('command:',subprocess.list2cmdline(sys.orig_argv))
print('PDF SHA256:',sha(pdf))
url = 'https://www.alphaxiv.org/abs/2612.nullivance-foundations'
old = '00bc1b2f67f3b54018d9f8130bdc171e8b23f1739fbe11993e29f55e65b1be31'

def test_original_source_and_structure():
    assert sha((original/'Nen-tang-Nullivance.pdf').read_bytes())==old
    vp,ep=[t.strip().split('\n\n---\n\n') for t in (vi,en)]
    assert len(vp)==len(ep)==len(doc)==len(doc.get_toc())==47
    for v,e in zip(vp,ep):
        for pattern in [r'^# (\S+)   ',r'^@\w+',r'^~[LM]\d\d.*',r'^~python.*',r'^(\[\d+\]).*? (https://\S+)$']:
            assert re.findall(pattern,v,re.M)==re.findall(pattern,e,re.M)
    assert doc.metadata['title']==title
    assert not re.search('[ăơưđĐĂƠƯẠ-ỹ]',en)

def test_indices_against_lean_logs():
    for letter,count,log,prefix in [('L',84,'FoundationProfile','Nullivance.'),('M',40,'DynamicIndex','Nullivance.Recognition.Destructive.')]:
        txt=(original/(log+'.log')).read_text(encoding='utf-8')
        idx=re.findall('^~'+letter+r'(\d\d)\s+(\S+)',en,re.M)
        assert len(idx)==count
        for i,(n,name) in enumerate(idx,1):
            assert int(n)==i
            assert prefix+name in txt, name
            assert name in ''.join(doc[p].get_text() for p in [40,41,42,45])
        print(letter,len(idx),log,sha((original/(log+'.log')).read_bytes()))

def test_policy_and_cutoffs():
    lean=(original/'PrintedPolicy.lean').read_text(encoding='utf-8')
    assert 'if (31 : ℝ)/256 < y then' in lean and 'z ≤ (51 : ℝ)/256' in lean
    assert 'printed_wins' in (original/'PrintedPolicy.log').read_text(encoding='utf-8')
    txt=doc[36].get_text()
    assert 'y ≤ 31/256' in txt and 'y ≤ 51/256' in txt

def test_glyphs_margins_links():
    for p in doc:
        for span in p.get_texttrace():
            assert all(c[1] != 0 for c in span['chars'])
            x,y,X,Y=span['bbox']
            assert 30 < x and X < p.rect.width-30 and 10 < y and Y < p.rect.height-10
    links=[l for p in doc for l in p.get_links()]
    ext={l['uri'] for l in links if 'uri' in l}
    assert len(ext)>=26
    assert set(re.findall(r'https://\S+',vi))<=ext
    for l in links:
        if 'uri' in l:
            continue
        dest=doc.xref_get_key(l['xref'],'Dest')[1]
        page=int(l['page']) if isinstance(l['page'],str) else l['page']+1
        assert 41<=page<=47
        assert int(re.search(r'\d+',dest)[0])==doc[page-1].xref
    print('pages',len(doc),'links',len(links),'external URLs',len(ext))

@pytest.mark.skipif(not os.getenv('R3_PUBLIC_VERSION'),reason='only after publication')
def test_public_version():
    version=os.environ['R3_PUBLIC_VERSION']
    for suffix in [version,'']:
        u=url+suffix
        page=requests.get(u,timeout=25)
        page.raise_for_status()
        soup=bs4.BeautifulSoup(page.content,'html.parser')
        meta={m['name']:m['content'] for m in soup.select('meta[name^=citation]')}
        print(u,meta['citation_title'],meta['citation_author'])
        assert meta['citation_title']==title
        assert meta['citation_author']=='Trinh Tung Lam'
        remote=requests.get(u+'.pdf' if suffix else meta['citation_pdf_url']+'?utm_source=alphaxiv-mcp&utm_medium=mcp',timeout=25)
        remote.raise_for_status()
        print(remote.url,sha(remote.content))
        assert sha(remote.content)==sha(pdf)
        assert bool(remote.content==pdf)
    raw=requests.get(url+'.pdf',timeout=25)
    raw.raise_for_status()
    print('Bare PDF (cache status, age, SHA256):',raw.headers.get('cf-cache-status'),raw.headers.get('age'),sha(raw.content))
    assert sha(raw.content) in (old,sha(pdf))
    archival=requests.get(url+'v1.pdf',timeout=25)
    archival.raise_for_status()
    print('v1.pdf',sha(archival.content))
    assert sha(archival.content)==old
