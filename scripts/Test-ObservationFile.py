"""DR-0192: exercise the filesystem boundary with independently specified bytes."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("crossing", "02 01 32 00 64 64 00", 0, "separator", 55),
    ("distinct", "02 01 19 00 64 19 4b", 0, "exactRows 0 1", None),
    ("trailing", "00 00 32 00", 1, "badLength", 3),
]

if __name__ == "__main__":
    with TemporaryDirectory(prefix="nullivance-observation-") as tmp:
        for name, payload, expected, tag, cost in CASES:
            file = Path(tmp) / (name + ".bin")
            file.write_bytes(bytes.fromhex(payload))
            proc = subprocess.run(
                ["lake", "env", "lean", "--run", "ReadObservationBytes.lean", str(file)],
                cwd=ROOT / "Nullivance", capture_output=True, text=True, encoding="utf-8",
            )
            if (proc.returncode != expected or tag not in proc.stdout
                    or (cost is not None and f"logical cost = {cost}" not in proc.stdout)):
                raise SystemExit(f"{name} failed ({proc.returncode}): {proc.stdout} {proc.stderr}")
            print(f"{name}: {proc.stdout.strip()}", flush=True)
