#!/usr/bin/env python3
"""Build the library, check its statements and axioms, and replay the kernel.

From a new extraction run 'lake exe cache get' in formal/ first. A local
dependency store is sufficient after that step. This checker does not use
the supplied verification logs. Lake may retrieve missing dependencies.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
LIB = "QuantumLatin"
AUDITS = ["Audit.lean","SemanticChecks.lean"]
REQUIRED = {"QuantumLatin.eventual_hilbert", "QuantumLatin.upper_strict", "QuantumLatin.order27", "QuantumLatin.order32", "FormalAudit.eventual_exact",
            "QuantumLatin.upper_rank", "QuantumLatin.upper_finite", "QuantumLatin.upper_480",
            "QuantumLatin.Rank.qmax_greatest", "QuantumLatin.Rank.qmax_sublinear",
            "FormalAudit.upper_rank_exact", "FormalAudit.upper_finite_exact",
            "QuantumLatin.upper_plogp",
            "QuantumLatin.Rank.qmax_asymptotic",
            "QuantumLatin.Effective.of_avoid",
            "QuantumLatin.Effective.uniform_hilbert",
            "QuantumLatin.Brun.avoid",
            "QuantumLatin.effective_bound",
            "QuantumLatin.effective_hilbert",
            "QuantumLatin.effective_lower",
            "FormalAudit.exact_mass",
            "FormalAudit.exact_plogp",
            "FormalAudit.exact_sizes",
            "FormalAudit.exact_greatest",
            "FormalAudit.exact_max_rank",
            "FormalAudit.exact_asymptotic",
            "FormalAudit.effective_exact",
            "FormalAudit.lower_exact",
            "QuantumLatin.I.iff_hilbert",
            "QuantumLatin.I.weighted",
            "QuantumLatin.I.weighted_fill",
            "QuantumLatin.I.fill",
            "QuantumLatin.M.delete",
            "QuantumLatin.IC.inflate",
            "QuantumLatin.I.scale",
            "QuantumLatin.layers",
            "QuantumLatin.asym_switch",
            "QuantumLatin.switch_required",
            "QuantumLatin.complete2",
            "QuantumLatin.complete3",
            "QuantumLatin.complete4",
            "QuantumLatin.pairs_short",
            "QuantumLatin.pairs_certificate",
            "QuantumLatin.pairs_hilbert",
            "FormalAudit.short_exact",
            "FormalAudit.pairs_exact",
            "FormalAudit.pair_member"}
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*args, cwd=HERE, verbose=True):
    if verbose:
        print("$", *args, flush=True)
    env = os.environ.copy()
    # Parallel import of many copies of Mathlib can exhaust a small machine.
    env.setdefault("LEAN_NUM_THREADS", "2")
    if "leanchecker" in args:
        env["LEAN_NUM_THREADS"] = "1"
    proc = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if verbose or proc.returncode:
        print(proc.stdout, end="", flush=True)
    require(proc.returncode == 0, f"command failed with return code {proc.returncode}")
    return proc.stdout


def main():
    pinned = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + pinned + "," in run("lean", "--version"), "Lean version")
    manifest = HERE / "lake-manifest.json"
    initial = manifest.read_bytes()
    data = json.loads(initial)
    output = run("lake", "build", LIB)
    require(not re.search(r"\b(?:warning|error):", output), "unexpected diagnostic")
    require(initial == manifest.read_bytes(), "dependency manifest changed")
    for package in data["packages"]:
        loc = HERE / data["packagesDir"] / package["name"]
        commit = run("git", "rev-parse", "HEAD", cwd=loc, verbose=False).strip()
        require(commit == package["rev"], "dependency revision " + package["name"])
        print(package["name"], commit)

    seen = set()
    for file in AUDITS:
        args = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
        if file.startswith(LIB + "/"):
            args.extend(["-o", ".lake/build/lib/lean/" + file[:-5] + ".olean"])
        trace = run(*args, file)
        checks = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", trace, re.M)
        pure = re.findall(r"^'([^']+)' does not depend on any axioms$", trace, re.M)
        names = set(re.findall(r"^#print axioms (\S+)", (HERE / file).read_text(), re.M))
        require(names and {name for name, _ in checks} | set(pure) == names and
                len(checks) + len(pure) == len(names), "missing axiom diagnostics " + file)
        seen.update(pure)
        for name, assumptions in checks:
            require(set(assumptions.split(", ")) <= PERMITTED, "axioms of " + name)
            seen.add(name)
    require(REQUIRED <= seen, "missing declarations " + repr(REQUIRED - seen))
    wanted = {LIB} | {LIB + "." + p.stem for p in (HERE / LIB).glob("*.lean")}
    replay = run("lake", "env", "leanchecker", "--verbose", LIB)
    modules = set(re.findall(r"^replaying (\S+)", replay, re.M))
    require(wanted <= modules, "missing kernel checks " + repr(wanted - modules))
    print("PASS", LIB, len(seen), "declarations,", len(wanted), "modules")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as err:
        sys.exit(f"FAILED: {err}")
