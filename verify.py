#!/usr/bin/env python3
"""Replay the numerical parts of the paper without installing Python packages.

Run python3 -IB verify.py --help for the available checks. All computations
use fresh temporary files. No proof input or archived log is overwritten.
"""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
CODE = ROOT / "code"
PAIRS = CODE / "pairs"
NINE = CODE / "nine"
PY = (sys.executable, "-IB")
CERT = "3596dd8373547c955f7be5cae5cf0a5fec803e969e2d427f66ec6d0a705bf4de"
HINTS = "f69fbd34a29682bdbe4bd0f36a77d52393d590c3f4111a2ff5ef2a97b90011e1"
CASES = "e8c36951f178bea687ff1cafe4c783d1143203468031fc5a599a396714576538"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Replay:
    def __init__(self, path, threads):
        self.tmp = path
        self.env = dict(os.environ, OMP_NUM_THREADS=str(threads), LC_ALL="C")
        self.threads = threads
        self.compiler = os.environ.get("CXX", "g++")
        self.start = time.monotonic()

    def run(self, *args, require_lines=(), stdin=None, skip_cases=False):
        argv = [str(x) for x in args]
        def rel(a):
            if a == sys.executable:
                return "python3"
            return a.replace(str(ROOT)+os.sep, "").replace(str(self.tmp)+os.sep, "./")
        print("\n$", " ".join(map(rel, argv)), flush=True)
        started = time.monotonic()
        result = subprocess.run(argv, cwd=self.tmp, input=stdin, env=self.env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8", errors="replace")
        output = result.stdout
        for line in output.splitlines():
            if not (skip_cases and line.startswith("CASE ")):
                print(rel(line))
        require(result.returncode == 0, f"{rel(argv[0])} exited with {result.returncode}")
        for test in require_lines:
            require(test in output, f"Missing expected text {test!r}")
        print(f"Passed in {time.monotonic()-started:.2f} s", flush=True)
        return output

    def cxx(self, folder, name, *flags):
        binary = self.tmp / name
        self.run(self.compiler, "-std=c++17", "-O3", *flags, CODE / folder / (name+".cpp"),
                 "-o", binary)
        return binary

    def pairs(self, expand):
        data = PAIRS / "certificate.json"
        require(sha(data) == CERT, "Unexpected certificate digest")
        for script in ("inputs.py", "pairs.py"):
            self.run(*PY, PAIRS / script)
        self.run(*PY, PAIRS / "check_cycle.py", require_lines=(
            "no compatible triple.", "All 265356 product pairs and 18954 line pairs pass."))
        self.run(*PY, PAIRS / "coverage.py", require_lines=(
            "All n >= 1239. Largest start 4214 tail 4095",))
        self.run(*PY, PAIRS / "check_cubes.py", require_lines=(
            "Residue arrangements for 766 moduli passed.", "PASS   cube examples"))
        if expand:
            self.run(*PY, PAIRS / "check_layers.py", require_lines=(
                "Passed 4493179 difference cases and rejected a misaligned singleton.",))
        self.run("node", PAIRS / "check_certificate.js",
                 require_lines=("Verified 1285 records", "All larger orders by 120 progressions"))
        self.run("node", PAIRS / "test_explanations.js",
                 require_lines=("539 finite targets and 2557 progression targets",))
        self.run(*PY, PAIRS / "check_alt.py", "--self-test",
                 *(["--expand"] if expand else []),
                 require_lines=("Combined coverage n >= 1239", "120 progressions, max 4214",
                                "Rejected 53 targeted corruptions", "rejected: 2938"))
        builder = self.tmp / "build_certificate.py"
        shutil.copyfile(PAIRS / builder.name, builder)
        self.run(*PY, builder)
        require(data.read_bytes() == (self.tmp / data.name).read_bytes(),
                "The regenerated certificate differs")
        print("Regenerated certificate matches byte for byte.", CERT)

    def read_hints(self):
        path = ROOT / "verification" / "deletions9.txt.xz"
        require(sha(path) == HINTS, "Unexpected digest for deletion hints")
        chunks = lzma.decompress(path.read_bytes()).split(b"ROUND ")
        rounds = (450, 1500, 6500, 9000, 32000)
        counts = (898460, 14962, 1187, 432, 266, 242)
        require(len(chunks) == 6 and not chunks[0], "Malformed deletion archive")
        total = 0
        for i, budget in enumerate(rounds):
            label, body = chunks[i+1].split(b"\n", 1)
            require(label == str(budget).encode(), "Out-of-order deletion stage")
            require(body.count(b"\n") == counts[i], "Unexpected number of hints")
            kept = 0
            for line in body.splitlines():
                n, *cells = map(int, line.split())
                require(len(set(cells)) == len(cells) == n and
                        all(0 <= v < 81 for v in cells), "Malformed deletion hint")
                total += n
                kept += (n == 0)
            require(kept == counts[i+1], "Different number of survivors")
            yield self.tmp / f"trace-{budget}.dat", body
        require(total == 992901, "Unexpected number of proposed deletions")
        print(f"Checked syntax of {total} deletion hints.")

    def profiles(self):
        target = NINE / "cases9.txt"
        require(sha(target) == CASES, "Unexpected residual file digest")
        self.run(*PY, NINE / "profiles.py", target, require_lines=("PASS.",))
        self.run(*PY, NINE / "test_profiles.py", require_lines=("Rejected 7",))
        for _ in self.read_hints():
            pass

    def small(self):
        out = self.run(self.cxx("small", "supports"))
        counts = re.findall(r"n=(\d+)\s+labeled ordered supports (\d+)", out)
        require(counts == list(zip("234567", ("0","0","0","0","270","47250"))),
                "Unexpected parallel counts")
        self.run(self.cxx("small", "obstruction8"), require_lines=(
            "Initial normalized matrices 679", "827960, row/column types 585",
            "swap and transpose 171", "Extension round 171 -> 1", "Extension round 1 -> 0"))
        self.run(self.cxx("small", "regular"), require_lines=(
            "modulus 10, labels 204", "modulus 5, labels 1532",
            "modulus 11, labels 2, only (570,1476)"))

    def check_small(self):
        folder = "independent-small"
        self.run(self.cxx(folder, "enum-check"), require_lines=(
            "found 270 222/222 x 270", "found 47250 223/223 x 47250", "found 827960"))
        self.run(self.cxx(folder, "row-check"), require_lines=(
            "round 1 in 171 out 1", "round 2 in 1 out 0"))
        self.run(self.cxx(folder, "catalog-compare"),
                 require_lines=("All sorted patterns and both partitions agree.",))
        self.run(*PY, CODE / folder / "reg-direct.py",
                 require_lines=("[(570, 1476), (1476, 570)]",))
        reg = self.cxx(folder, "reg-check")
        compare = self.cxx(folder, "reg-compare")
        cover = self.cxx(folder, "cover-check")
        for j, (m, count) in enumerate(((204, 18), (1532, 4027730))):
            print(f"Group index {j}, {m} labels")
            data = (self.tmp / f"reg-10-{j}.data").read_text(encoding="ascii")
            self.run(reg, stdin=data, require_lines=(f"labels {m} ", "survivors 0"))
            self.run(compare, stdin=data, require_lines=(
                "Labels and ordered adjacency entries all match.", "survivors 0"))
            self.run(cover, stdin=f"{m}\n", require_lines=(
                f"Length 9 all {count} cover 0 distinct cover 0",))

    def nine(self, cross, hints_only=False):
        flags = ["-fopenmp"] + (["-DCROSSCHECK"] if cross else [])
        if hints_only:
            flags.append("-DCATALOG_ONLY")
        exe = self.cxx("nine", "order9", *flags)
        print(f"Starting the order-nine enumeration on {self.threads} thread(s).", flush=True)
        out = self.run(exe, self.threads, skip_cases=True, require_lines=(
            "classes 3858", "parallel catalog 1078227", "Connected products 49",
            "Generic U,G 179767, others 898460"))
        target = self.tmp / "residual.txt"
        if hints_only:
            shutil.copyfile(NINE / "cases9.txt", target)
        else:
            counts = list(map(int, re.findall(r"retained (\d+)", out)))
            require(counts == [14962, 1187, 432, 266, 242],
                    "Reduction stages differ from reference run")
            body = "".join(s for s in out.splitlines(keepends=True)
                           if s.startswith(("CASE ", "END ")))
            require(body.encode("ascii") == (NINE / "cases9.txt").read_bytes(),
                    "Regenerated residual list differs")
            print("Regenerated residual list matches byte for byte.", CASES)
            target.write_text(body, encoding="ascii")
            self.run(*PY, NINE / "profiles.py", target, require_lines=("PASS.",))
        if cross:
            catalog = self.tmp / "parallel-check.bin"
            require(catalog.stat().st_size == 1078227*36, "Parallel catalog size")
            print("Local binary catalog SHA-256", sha(catalog))
            for path, body in self.read_hints():
                if hints_only:
                    path.write_bytes(body)
                else:
                    require(path.read_bytes() == body, f"Different deletion hints in {path.name}")
            if not hints_only:
                print("Regenerated all five lists of deletion hints byte for byte.")
            folder = "crosscheck"
            self.run(self.cxx(folder, "independent", "-fopenmp"), "res", "prod", "first",
                     require_lines=("All first supports coincide.", "VH paths 0 count 22",
                                    "Separate partition reserved 179767, active 898460"))
            self.run(self.cxx(folder, "test_columns", "-fopenmp"), require_lines=(
                "Feasible column with multiplicities 2,3,2 found by both searches.",
                "Omitted deletion rejected.", "All 512 three by three matching tests passed."))
            self.run(self.cxx(folder, "checks", "-fopenmp"),
                     require_lines=("Reference signatures match on 128 pairs",))
            self.run(self.cxx(folder, "compare", "-fopenmp"),
                     require_lines=("Catalog equivalence classes agree exactly.",))
            self.run(self.cxx(folder, "columns", "-fopenmp"),
                     require_lines=("Verified 992901 zero deletions in 898218 discarded comparisons.",
                                    "All 242 residual cases agree.",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["quick", "pairs", "small", "nine", "replay9", "full"],
                        nargs="?", default="quick",
                        help="quick = certificate, small positive seeds and archived profiles. "
                             "pairs = expanded classical inputs. small = exclusions through 8 "
                             "and regular actions. nine = regenerate the order-9 search. "
                             "replay9 = independently test archived deletion hints on a fresh "
                             "catalog. full = all primary calculations. Lean has a separate build.")
    parser.add_argument("--threads", type=int, default=3, help="OpenMP threads for order 9")
    parser.add_argument("--cross", action="store_true",
                        help="also run alternate enumerations in small, nine or full mode")
    a = parser.parse_args()
    require(sys.version_info >= (3,10), "Use Python 3.10 or later")
    require(1 <= a.threads, "Thread count must be positive")
    require(not a.cross or a.mode in ("small", "nine", "replay9", "full"),
            "--cross applies to small, nine, replay9 and full")
    with tempfile.TemporaryDirectory(prefix="qls-replay-") as directory:
        test = Replay(Path(directory), a.threads)
        print("Mode", a.mode, "with cross-checks" if a.cross or a.mode == "replay9" else "")
        print(sys.version.splitlines()[0])
        if a.mode in ("pairs", "quick", "full"):
            test.run("node", "--version")
            test.pairs(a.mode != "quick")
        if a.mode in ("quick", "nine", "replay9", "full"):
            test.profiles()
        if a.mode in ("small", "nine", "replay9", "full"):
            test.run(test.compiler, "--version")
        if a.mode in ("small", "full"):
            test.small()
            if a.cross:
                test.check_small()
        if a.mode in ("nine", "replay9", "full"):
            test.nine(a.cross or a.mode == "replay9", a.mode == "replay9")
        print(f"\nPASS {a.mode}, elapsed {time.monotonic()-test.start:.2f} s")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as err:
        sys.exit(f"FAILED: {err}")
