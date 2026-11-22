"""Exercise the DR-0193 file adapter, independently of the Lean literal fixtures."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("distinct", "02 01 32 00 00 19 19 19 19 32 32", 0, "exactRows 0 1", None),
    ("crossed", "02 01 32 00 4b 4b 00 19 64 64 19", 0, "separator", 101),
    # Last falsity upper bound at the second atom is BELOW its lower bound.
    ("inverted-second-atom", "01 02 32 00 00 01 10 0a 0a 05 0f", 1, "inverted", 16),
    ("out-of-range", "01 01 32 00 00 64 65", 1, "badValue", None),
]

if __name__ == "__main__":
    with TemporaryDirectory(prefix="nullivance-interval-") as tmp:
        for name, packet, code, tag, cost in CASES:
            path = Path(tmp) / (name + ".bin")
            path.write_bytes(bytes.fromhex(packet))
            got = subprocess.run(
                ["lake", "env", "lean", "--run", "ReadIntervalBytes.lean", str(path)],
                cwd=ROOT / "Nullivance", capture_output=True, text=True, encoding="utf-8",
            )
            if (got.returncode != code or tag not in got.stdout or
                    (cost is not None and f"logical cost = {cost}" not in got.stdout)):
                raise SystemExit(f"{name}: {got.returncode}: {got.stdout} {got.stderr}")
            print(f"{name}: {got.stdout.strip()}", flush=True)
