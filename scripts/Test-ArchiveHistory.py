"""DR-0197: compare actual row files to an independent first-difference oracle."""
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1] / "Nullivance"
END = object()


def oracle(ref, candidate):
    for r, (a, b) in enumerate(zip_longest(ref, candidate, fillvalue=END)):
        prefix_work = sum(len(row) + 2 for row in ref[:r])
        if a is END or b is END:
            kind = "extra" if a is END else "missing"
            return 1, f"{kind}-row row={r} cost={prefix_work+1}"
        if a != b:
            j = next(j for j, (x, y) in enumerate(zip_longest(a, b, fillvalue=END)) if x != y)
            x = a[j] if j < len(a) else "end"
            y = b[j] if j < len(b) else "end"
            return 1, f"byte row={r} offset={j} expected={x} actual={y} cost={prefix_work+j+2}"
    return 0, f"equal cost={sum(map(len, ref)) + 2*len(ref) + 1}"


def run(case):
    name, ref, candidate = case
    with tempfile.TemporaryDirectory(prefix="archive-history-") as folder:
        args = ["lake", "env", "lean", "--run", "ReadArchiveHistory.lean", str(len(ref))]
        for i, row in enumerate(ref + candidate):
            path = Path(folder) / f"{i}.bin"
            path.write_bytes(row)
            args.append(str(path))
        p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=240)
    expected = oracle(ref, candidate)
    if (p.returncode, p.stdout.strip()) != expected or p.stderr.strip():
        raise AssertionError((name, expected, p.returncode, p.stdout, p.stderr))
    return f"{name}: {p.stdout.strip()}"


if __name__ == "__main__":
    p, q, u = (bytes(x) for x in ([20, 0, 40, 100], [60, 0, 80, 100], [50, 0, 70, 100]))
    cases = [
        ("empty", [], []), ("equal-duplicates", [b"", q, q], [b"", q, q]),
        ("missing-empty-row", [p, b""], [p]), ("extra-empty-row", [], [b""]),
        ("missing-final-byte", [q], [q[:-1]]), ("extra-zero-byte", [b""], [b"\x00"]),
        ("reordered", [p, q], [q, p]), ("same-summary", [p, q, q], [p, q, u]),
        ("last-byte", [q, q], [q, q[:-1] + b"\xff"]),
        ("row-boundary", [b"a", b"bc"], [b"ab", b"c"]),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        for line in pool.map(run, cases):
            print(line, flush=True)
