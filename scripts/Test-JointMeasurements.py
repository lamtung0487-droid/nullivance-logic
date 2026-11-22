"""Independent DR-0194 disk-fixture oracle: enumerate grid values per coordinate,
then reread both cited octets by their advertised address. No Lean imports."""
import ast
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("contact", 1, [[20, 0], [40, 25]], [[40, 75], [80, 100]]),
    ("second-falsity", 2, [[0, 0, 0, 80], [0, 0, 0, 10]],
     [[100, 100, 100, 90], [100, 100, 100, 20]]),
    ("empty-history", 2, [], []),
    ("local-invalid", 1, [[80, 0]], [[70, 100]]),
]

def verify(path, n, lo, hi):
    r, d = len(lo), 2*n
    path.write_bytes(bytes([r, n, 50] + [v for plane in (lo, hi) for row in plane for v in row]))
    cmd = ["lake", "env", "lean", "--run", "ReadJointMeasurements.lean", str(path)]
    proc = subprocess.run(cmd, cwd=ROOT / "Nullivance", capture_output=True, text=True, encoding="utf-8")
    line = proc.stdout.strip()
    invalid = any(not 0 <= a <= b <= 100 for low, high in zip(lo, hi) for a, b in zip(low, high))
    if invalid:
        ok = proc.returncode == 2 and "invalidRow" in line and line.endswith(f"cost={4+4*r*d}")
    else:
        allowed = [[v for v in range(101) if all(a[c] <= v <= b[c] for a,b in zip(lo,hi))]
                   for c in range(d)]
        pre = 3+6*r*d+2*max(0,r-1)*d+d
        if all(allowed):
            m = re.fullmatch(r"feasible (.*) cost=(\d+)", line)
            ok = bool(m and proc.returncode == 0 and
                      ast.literal_eval(m[1]) == [(xs[0],xs[-1]) for xs in allowed] and
                      int(m[2]) == pre+1+2*d)
        else:
            m = re.fullmatch(r"conflict atom=(\d+) channel=(\d+) lower=(\d+):(\d+):(\d+) upper=(\d+):(\d+):(\d+) cost=(\d+)", line)
            ok = False
            if m and proc.returncode == 1:
                atom, ch, i, li, a, j, uj, b, cost = map(int, m.groups())
                c = 2*atom+ch
                packet = path.read_bytes()
                ok = (atom < n and ch < 2 and i < r and j < r and i != j
                      and li == 3+i*d+c and uj == 3+(r+j)*d+c
                      and packet[li] == a == lo[i][c] and packet[uj] == b == hi[j][c]
                      and a > b and not allowed[c] and cost == pre+9)
    if not ok:
        raise SystemExit(f"{path.stem}: exit={proc.returncode} stdout={line} stderr={proc.stderr}")
    print(f"{path.stem}: {line}", flush=True)

if __name__ == "__main__":
    with TemporaryDirectory(prefix="nullivance-joint-") as tmp:
        for name, n, lo, hi in CASES:
            verify(Path(tmp) / (name + ".bin"), n, lo, hi)
