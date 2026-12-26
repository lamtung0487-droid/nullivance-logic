"""From this directory: python -B typeset.py V (TeX Live or MiKTeX)."""
import sys, subprocess, re
from pathlib import Path
for n in sys.argv[1:] or ['V']:
    assert n == 'V'
    tex=['pdflatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',n+'.tex']
    for args in [tex]*3:
        p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout.decode(errors='replace')[-1800:])
            sys.exit(p.returncode)
    log=Path(n+'.log').read_text(errors='replace')
    warnings=re.findall(r'^.*(?:Underfull|Overfull|Missing character|undefined|multiply defined|Rerun to get|LaTeX Warning|Package .* Warning).*$',log,re.M)
    print(n, warnings, flush=True)
    if warnings: sys.exit(1)
