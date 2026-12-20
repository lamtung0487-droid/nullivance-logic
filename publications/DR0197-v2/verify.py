"""Check bundled log hashes and compare both receipts with a checkout or GitHub ZIP."""
import hashlib
import json
from pathlib import Path
import sys
from zipfile import ZipFile

here = Path(__file__).resolve().parent
receipts = {
    "20261206T182218Z-717ed51d": "e72ea0f8ff3baf6d8e54d217afaa184e5cfcef42c5e65119f1ca03d23157981f",
    "20261220T160416Z-fef9b2d0": "208e70e9b4c65fa5c8188f36670a5c073c8cff9c6a901b155a4a75d228be13b4",
}


def check(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch: {name}")


def verify(read):
    with ZipFile(here / "verification.zip") as logs:
        for run, expected in receipts.items():
            raw = logs.read(run + "/receipt.json")
            check(raw, expected, run)
            result = json.loads(raw)
            commands = result["commands"]
            if (result["status"] != "passed" or len(commands) != 62
                    or len(result["inputs"]) != 285 or any(c["exit_code"] for c in commands)):
                raise SystemExit(f"Unexpected gate result: {run}")
            for c in commands:
                check(logs.read(run + "/" + c["log"]), c["sha256"], c["log"])
            for name, digest in result["inputs"].items():
                check(read(name), digest, name)
            print(run, "OK: 285 inputs, 62 command logs")


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parents[1]
    if source.is_dir():
        verify(lambda name: (source / name).read_bytes())
    else:
        with ZipFile(source) as archive:
            roots = {x[:-len("Nullivance/lean-toolchain")] for x in archive.namelist()
                     if x.endswith("Nullivance/lean-toolchain")}
            if len(roots) != 1:
                raise SystemExit("Expected a single Lean project root")
            root = roots.pop()
            verify(lambda name: archive.read(root + name))
