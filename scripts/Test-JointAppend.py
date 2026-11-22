"""Run the packet CLI and the existing batch CLI on real files; compare multi-step
results with an independent per-prefix replay. A rejected packet is not a row."""
import ast
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parents[1] / "Nullivance"

def cli(file, *args):
    return subprocess.run(["lake", "env", "lean", "--run", file, *map(str,args)],
                          cwd=LEAN, capture_output=True, text=True, encoding="utf-8")

def run_case(root, n, attempts):
    d = 2*n
    paths = []
    for i, raw in enumerate(attempts):
        path = root / f"packet-{n}-{i}.bin"
        path.write_bytes(bytes(raw))
        paths.append(path)
    proc = cli("ReadJointStream.lean", n, *paths)
    lines = proc.stdout.splitlines()
    if len(lines) != len(paths):
        raise ValueError((proc.stderr, lines))
    accepted, row_paths, rejected = [], [], False
    for path, line in zip(paths, lines):
        raw = path.read_bytes()
        msg, actual = line.rsplit(" file=",1)
        assert Path(actual) == path
        i = len(accepted)
        if len(raw) != 2*d or any(not raw[c] <= raw[d+c] <= 100 for c in range(d)):
            tag, w = ("badLength", 2) if len(raw) != 2*d else ("invalidRow", 2+4*d)
            assert msg.startswith("rejected ") and tag in msg and msg.endswith(f"nextRow={i} cost={w}"), msg
            rejected = True
            continue
        accepted.append(raw)
        row_paths.append(path)
        pairs = [(max(p[c] for p in accepted),min(p[d+c] for p in accepted)) for c in range(d)]
        fail = next((c for c,(a,b) in enumerate(pairs) if a>b), None)
        charge = 1 + (7 if i==0 else 9)*d
        if fail is None:
            m = re.fullmatch(r"row=(\d+) feasible (.*) cost=(\d+)",msg)
            assert m and int(m[1])==i and ast.literal_eval(m[2])==pairs and int(m[3])==charge+1+2*d, msg
        else:
            c = fail
            a,b = pairs[c]
            li = next(j for j,p in enumerate(accepted) if p[c]==a)
            ui = next(j for j,p in enumerate(accepted) if p[d+c]==b)
            assert msg == (f"row={i} conflict atom={c//2} channel={c%2} lower={li}:{c}:{a} "
                           f"upper={ui}:{d+c}:{b} cost={charge+9}"), msg
            assert row_paths[li].read_bytes()[c] == a > b == row_paths[ui].read_bytes()[d+c]
        print(msg,flush=True)
    assert proc.returncode == (2 if rejected else int(fail is not None))
    # Independent batch encoder for the final accepted prefix, not Lean pack.
    batch = root / f"batch-{n}.bin"
    batch.write_bytes(bytes([len(accepted), n, 0]) + b"".join(p[:d] for p in accepted)
                      + b"".join(p[d:] for p in accepted))
    replay = cli("ReadJointMeasurements.lean", batch)
    if fail is None:
        assert replay.returncode == 0 and f"feasible {pairs}" in replay.stdout, replay.stdout
    else:
        assert replay.returncode == 1 and (f"lower={li}:{3+li*d+c}:{a} "
               f"upper={ui}:{3+(len(accepted)+ui)*d+c}:{b}") in replay.stdout, replay.stdout
    print("batch:",replay.stdout.strip(),flush=True)

if __name__ == "__main__":
    with TemporaryDirectory(prefix="nullivance-stream-") as folder:
        run_case(Path(folder),1,[[20,0,40,100],[40,25,70,75],[60,0,80,100],
                               [8],[70,0,60,100],[60,0,80,100],[70,0,90,100]])
        run_case(Path(folder),2,[[0,0,0,80,100,100,100,90],[0,0,0,10,100,100,100,20]])
