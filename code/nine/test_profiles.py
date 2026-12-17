#!/usr/bin/env python3
"""Regression tests for the entry checks, independent of the enumeration run."""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
good = (root / "cases9.txt").read_text(encoding="ascii")
rows = good.splitlines(keepends=True)
bad = {
    "weight-one row": good.replace("CASE 448,", "CASE 64,", 1),
    "truncated case": "".join(rows[1:-1] + ["END 241\n"]),
    "duplicate record": "".join([rows[1], *rows[1:]]),
    "missing marker": "".join(rows[:-1]),
    "extra marker": good + "END 242\n",
    "out of range": good.replace("CASE 448,", "CASE 512,", 1),
    "wrong order": "".join([rows[1], rows[0], *rows[2:]]),
}
with tempfile.TemporaryDirectory() as d:
    p = Path(d) / "malformed.txt"
    for label, sample in bad.items():
        if sample == good:
            raise ValueError(f"No change in {label}")
        p.write_text(sample, encoding="ascii")
        proc = subprocess.run([sys.executable, "-IB", root / "profiles.py", p],
                              text=True, capture_output=True)
        if proc.returncode == 0 or "AssertionError" not in proc.stderr:
            raise ValueError(f"Unexpected result for {label}\n{proc.stdout}\n{proc.stderr}")
print(f"Rejected {len(bad)} malformed residual lists.")
