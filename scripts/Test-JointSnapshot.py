"""Independent binary fixture and cross-process DR-0195/0196 file check."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1] / "Nullivance"

def cli(program, *args):
    return run(["lake", "env", "lean", "--run", program+".lean", *map(str,args)],
               cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=180)

def encode(fields):
    out = bytearray(b"NJ\x01")
    for v in fields:
        while v:
            out.extend((1,v % 256))
            v //= 256
        out.append(0)
    return bytes(out)

def test(root):
    def write(name, raw):
        p = root / name
        p.write_bytes(bytes(raw))
        return p
    a = write("a", [20,0,40,100])
    b = write("b", [60,0,80,100])
    c = write("c", [70,0,90,100])
    short = write("short",[7])
    valid = [a,b,b]
    suffix = [b,short,c]
    snap = root / "checkpoint.bin"
    saving = cli("ReadJointSnapshot","save",1,snap,*valid)
    assert saving.returncode == 0, (saving.stdout,saving.stderr)
    fields = [1,3,60,40,1,0,0,100,0,0]
    raw = encode(fields)
    assert snap.read_bytes() == raw
    forged = write("later-tie",encode([1,3,60,40,2,0,0,100,0,0]))
    padded = write("padded",raw+b"\x00")
    redundant = write("same-summary",[50,0,70,100])
    def restore(wire,archive,tail=()):
        return cli("ReadJointSnapshot","resume",1,wire,len(archive),*archive,*tail)
    with ThreadPoolExecutor(max_workers=3) as pool:
        direct = pool.submit(cli,"ReadJointStream",1,*valid,*suffix)
        resumed = pool.submit(restore,snap,valid,suffix)
        tamper = pool.submit(restore,forged,valid,suffix)
        extra = pool.submit(restore,padded,valid)
        broken = pool.submit(restore,snap,[a,b,short],suffix)
        same = pool.submit(restore,snap,[a,b,redundant])
        stale = pool.submit(restore,snap,[a,b])
        r,t = resumed.result(),direct.result()
        assert r.returncode == t.returncode == 2, (r,t)
        lines = r.stdout.splitlines()
        assert lines[0] == f"restored rows=3 cost={47+2*len(raw)+1}", lines
        assert lines[1:] == t.stdout.splitlines()[3:] and len(lines[1:]) == 3
        assert "lower=1:0:60 upper=0:2:40" in lines[1]
        assert "lower=3:0:70 upper=0:2:40" not in lines[-1]
        assert "lower=4:0:70 upper=0:2:40" in lines[-1]
        for name,task in [("wrong tie source",tamper),("trailing byte",extra),
                          ("invalid archived packet",broken),("stale count",stale)]:
            p = task.result()
            assert p.returncode == 3 and not p.stdout and "restore rejected" in p.stderr, p
            if name == "invalid archived packet":
                assert "cost=31" in p.stderr
            print(name, p.stderr.strip())
        assert same.result().returncode == 1 and same.result().stdout.startswith("restored rows=3")
    print(f"PASS: snapshot {len(raw)} bytes, {lines[0]}; all 3 continuation results match DR-0195")
    print("PASS: different redundant row accepted as the same summary (not archive authentication)")

if __name__ == "__main__":
    with TemporaryDirectory(prefix="joint-restart-") as d:
        test(Path(d))
