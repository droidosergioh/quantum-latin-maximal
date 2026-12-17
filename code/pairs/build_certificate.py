#!/usr/bin/env python3
"""Construct a proof of coverage from order 1239 on.

Run in an empty directory to create certificate.json. The proof checkers
do not assume that this search found every possible derivation.
"""
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path

LOWER, BASE = 1239, 120
LIMIT = 5000
MAX_BASE = 392
PRIMES = (11, 13, 17, 19, 23, 29, 41)
HOLES = ((3, 1), (4, 1), (4, 2), (5, 2), (6, 2), (6, 3), (7, 2), (7, 3),
         (8, 2), (9, 2), (10, 3), (11, 5), (13, 2), (13, 3), (13, 5), (13, 6))


def classical(t, n):
    return n > t and n != 6 and (t == 2 or n != 10) and (t != 4 or n != 22)


def initial():
    full = {1: ["unit"]}
    holes = {}
    for p, q in combinations_with_replacement(PRIMES, 2):
        full[p*q] = ["switch", p, q]
    for p in (7, 8):
        for q in PRIMES:
            full[p*q] = ["switch", p, q]
    for u in range(3, LIMIT//15 + 1):
        if not classical(2, u):
            continue
        for k in range(5, LIMIT//(3*u) + 1):
            if not classical(4, k):
                continue
            for v in range(3, LIMIT//(u*k) + 1):
                if classical(2, v):
                    full.setdefault(u*v*k, ["layer", u, v, k, 0])
            for v, s in HOLES:
                if u*v*k <= MAX_BASE and (s >= 2 or k in (11, 13)):
                    holes.setdefault((u*v*k, u*s*k), ["layer", u, v, k, s])
    for n in sorted(set(full) - {1}):
        if n-1 <= MAX_BASE:
            holes.setdefault((n-1, 1), ["delete"])
            for k in range(3, MAX_BASE//(n-1) + 1):
                if classical(2, k):
                    holes.setdefault(((n-1)*k, k), ["scale", n-1, 1, k])
        for k in (2, 3, 4):
            if n*k <= MAX_BASE:
                holes.setdefault((n*k, n), ["inflate", n, k, 1])
    return full, holes


def representations(holes, m, limit):
    weights = sorted(d for a, d in holes if a == m)
    ways = {0: []}
    for h in range(1, limit + 1):
        best = min((ways[h-d]+[d] for d in weights if h-d in ways),
                   key=len, default=None)
        if best is not None:
            ways[h] = best
    return ways


def pack(values):
    return [[d, c] for d, c in sorted(Counter(values).items())]


def weighted(full, holes):
    # The only nested step needed in this search uses four copies at base 80.
    if 80 in full:
        for h, ws in representations(holes, 80, 160).items():
            if h and len(ws) <= 4:
                holes.setdefault((320, h), ["weigh", 80, 4, pack(ws)])
    # All eleven slots are positive at base 90. No full order 90 is used.
    holes[990, 392] = ["weigh", 90, 11, [[1, 2], [30, 1], [45, 8]]]
    full[1382] = ["fill", 990, 392]
    candidates = {}
    bases = {a for a, d in holes} & full.keys()
    for m in sorted(bases):
        for h, ws in representations(holes, m, LIMIT//3).items():
            if h == 0:
                continue
            for k in range(max(4, len(ws)), (LIMIT-h)//m + 1):
                if classical(3, k):
                    candidates.setdefault(m*k+h, []).append((m, k, h, ws))
    for n, options in sorted(candidates.items()):
        if n in full:
            continue
        for m, k, h, ws in options:
            if h in full:
                holes.setdefault((m*k, h), ["weigh", m, k, pack(ws)])
                full[n] = ["fill", m*k, h]
                break


def progressions(full, holes):
    first = {}
    for h, ws in representations(holes, BASE, LIMIT//3).items():
        if h and h not in full:
            continue
        k = max(11, len(ws))
        val = k*BASE + h
        j = h % BASE
        if j not in first or val < first[j][0]:
            first[j] = val, [k, h, pack(ws)]
    return [first[j][1] for j in range(BASE)]


def certificate():
    full, holes = initial()
    weighted(full, holes)
    starts = progressions(full, holes)
    done = {}

    def visit(m, d=0):
        if (m, d) in done:
            return
        tag, *args = holes[m, d] if d else full[m]
        if tag == "fill":
            visit(*args)
            visit(args[1])
        elif tag == "weigh":
            a, k, weights = args
            if sum(c for x, c in weights) < k:
                visit(a)
            for x, c in weights:
                visit(a, x)
        elif tag == "delete":
            visit(m+1)
        elif tag == "scale":
            visit(*args[:2])
        elif tag == "inflate":
            visit(args[0])
        elif tag not in ("layer", "switch", "unit"):
            raise ValueError(tag)
        done[m, d] = [m, d, tag, *args]

    visit(BASE)
    for j, (k, h, weights) in enumerate(starts):
        for x, c in weights:
            visit(BASE, x)
        if h:
            visit(h)
        for n in range(LOWER + (j-LOWER) % BASE, BASE*k + h, BASE):
            visit(n)
    return dict(cutoff=LOWER, base=BASE, records=list(done.values()), starts=starts)


if __name__ == "__main__":
    text = json.dumps(certificate(), separators=(",", ":")) + "\n"
    with Path("certificate.json").open("x", encoding="ascii") as f:
        f.write(text)
    print("Wrote certificate.json")
