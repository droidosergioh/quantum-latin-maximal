#!/usr/bin/env python3
"""Check all residual order-nine profiles by integer set operations.
Uses Python 3.10+ without third-party modules. Never run with -O.
Usage: python3 profiles.py cases9.txt
"""
from itertools import combinations
from functools import lru_cache
from collections import Counter
import sys
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Enable assertions for verification.")
I = range(9)
FULL = 511
WEIGHT = [x.bit_count() for x in range(512)]
IN = [[i for i in I if x >> i & 1] for x in range(512)]
PAIRS = list(combinations(I, 2))
SIZES = dict(U=(2, 2, 2, 3), T=(3, 3, 3), V=(2, 2, 5))
WIDTH = dict(U=3, T=3, V=4)
V0 = (480, 480, 400, 400, 96, 12, 12, 3, 3)


def transpose(a):
    return tuple(sum(1 << j for j in I if a[j] >> i & 1) for i in I)


def blocks(a):
    """Return column blocks of the support graph."""
    remaining = FULL
    groups = []
    while remaining:
        x = remaining & -remaining
        old = 0
        while old != x:
            old = x
            for u in a:
                if x & u:
                    x |= u
        assert not x & ~remaining
        remaining ^= x
        groups.append(x)
    return groups


def kind(a):
    sizes = tuple(sorted(WEIGHT[x] for x in blocks(a)))
    if sizes == (9,):
        return "H"
    return {v: k for k, v in SIZES.items()}[sizes]


def check_v(a):
    """Recognize the specified five by five block independently."""
    x = next(c for c in blocks(a) if WEIGHT[c] == 5)
    counts = Counter(u for u in a if x & u)
    for j in IN[x]:
        for i, k in combinations(IN[x ^ (1 << j)], 2):
            u = x ^ (1 << j)
            v = (1 << i) | (1 << j) | (1 << k)
            if counts == Counter([u, u, v, v, x ^ v]):
                return
    raise AssertionError(a)


def partitions(sizes, free=FULL, previous=0):
    if not sizes:
        assert not free
        yield ()
        return
    for inds in combinations(IN[free], sizes[0]):
        x = sum(1 << i for i in inds)
        if x <= previous:
            continue
        low = x if len(sizes) > 1 and sizes[1] == sizes[0] else 0
        for tail in partitions(sizes[1:], free ^ x, low):
            yield (x,) + tail


PARTS = [(name, p) for name, sizes in SIZES.items() for p in partitions(sizes)]
N = len(PARTS)
assert Counter(t for t, p in PARTS) == dict(U=1260, T=280, V=378)
ALL = (1 << N) - 1
TOGETHER = [sum(1 << h for h, (_, p) in enumerate(PARTS)
                if any(c >> i & 1 and c >> j & 1 for c in p)) for i, j in PAIRS]
WIDE = sum(1 << i for i, (name, p) in enumerate(PARTS) if WIDTH[name] == 4)


def options(a):
    """For each column partition, which row partitions are still possible?"""
    planes = {x for x in blocks(a) if WEIGHT[x] == 2}
    apart = transpose(a)
    allow = [ALL] * 512
    for z in range(512):
        if WEIGHT[z] not in {2, 3, 5}:
            continue
        mask = ALL
        if z in planes:
            mask = 0  # otherwise three bases share this plane
        if WEIGHT[z] == 2:
            i, j = IN[z]
            width = WEIGHT[apart[i] ^ apart[j]]
            if width > 4:
                mask = 0
            elif width == 4:
                mask &= WIDE
        for k, (i, j) in enumerate(PAIRS):
            if WEIGHT[a[i] & a[j] & z] == 1:
                mask &= TOGETHER[k]
        allow[z] = mask
    for name, p in PARTS:
        m = ALL
        for z in p:
            m &= allow[z]
        yield m


def rectangles(a, rows, cols):
    for x in rows:
        for y in cols:
            r = c = 0
            for i in IN[x]:
                if a[i] & y:
                    r += 1
                    c |= a[i] & y
            if r == 1 or WEIGHT[c] == 1:
                return False
    return True


@lru_cache(maxsize=None)
def paths(a):
    """List ordered partitions on the two sides of the target matrix."""
    on_rows = list(options(transpose(a)))
    live = sum(1 << i for i, x in enumerate(on_rows) if x)
    ans = []
    for j, mask in enumerate(options(a)):
        choices = mask & live
        while choices:
            bit = choices & -choices
            choices ^= bit
            i = bit.bit_length() - 1
            if not (on_rows[i] >> j & 1):
                continue
            left, r = PARTS[i]
            right, c = PARTS[j]
            if rectangles(a, r, c):
                ans.append((left + right, r, c))
    return ans


def local():
    for mask in (7, 6):
        u = (mask, 7, 7, 24, 24, 96, 96, 384, 384)
        assert not paths(u)
    expected = dict(VV=8, VT=4, TV=4)
    for a in (V0, transpose(V0)):
        check_v(a)
        assert Counter(s for s, r, c in paths(a)) == expected
        for name in "VT":
            parts = [set(c) for s, r, c in paths(a) if s[1] == name]
            common = set.intersection(*parts)
            size = 2 if name == "V" else 3
            assert any(WEIGHT[z] == size for z in common)
            print("V target", "direct" if a == V0 else "transpose",
                  "last factor", name, "common masks", sorted(common))
    print("U targets have zero paths. V target paths", expected)


def check_support(a):
    """Check matrix invariants directly, including strong quadrangularity."""
    for rows in (a, transpose(a)):
        assert all(2 <= WEIGHT[u] <= 6 for u in rows), "weight"
        assert all(WEIGHT[u & v] != 1 for u, v in combinations(rows, 2)), "intersection"
        for c in blocks(rows):
            assert sum(bool(r & c) for r in rows) == WEIGHT[c], "unbalanced block"
        cols = transpose(rows)
        for mask in range(1, FULL+1):
            # A common nonzero coordinate in two or more selected rows.
            union = multi = 0
            for i in IN[mask]:
                multi |= union & rows[i]
                union |= rows[i]
            assert WEIGHT[union] >= WEIGHT[mask], "Hall deficit"
            if WEIGHT[union] == WEIGHT[mask]:
                assert all(not rows[i] & union for i in IN[FULL ^ mask]), "tight set"
            count = sum(bool(rows[i] & multi) for i in IN[mask])
            assert count <= WEIGHT[multi], "strong quadrangularity"
            if count == WEIGHT[multi]:
                assert all(WEIGHT[cols[i] & cols[j] & mask] != 1
                           for i, j in combinations(IN[multi], 2)), "tight submatrix"


def common_matching(p, q):
    choices = sorted((FULL ^ (x | y) for x, y in zip(p, q)), key=int.bit_count)
    @lru_cache(maxsize=None)
    def extend(used):
        if used == FULL:
            return True
        live = choices[WEIGHT[used]] & ~used
        return any(extend(used | (1 << j)) for j in IN[live])
    return extend(0)


def parse(filename):
    cases = []
    with open(filename, encoding="ascii") as f:
        lines = f.read().splitlines()
    for line in lines:
        if line.startswith("CASE "):
            _, x, y = line.split()
            p, q = (tuple(map(int, s.split(","))) for s in (x, y))
            assert len(p) == len(q) == 9
            assert all(0 < t < 512 for t in p+q)
            assert all(not x & y for x, y in zip(p, q))
            cases.append((p, q))
    assert len(set(cases)) == len(cases) == 242, "Unexpected residual count"
    assert lines[-1] == "END " + str(len(cases)), "Incomplete output"
    assert sum(line.startswith("END ") for line in lines) == 1, "Concatenated runs"
    checked = set()
    for p, q in cases:
        for a in (p, q):
            if a not in checked:
                check_support(a)
                checked.add(a)
        assert common_matching(p, q), "No matching of common zeros"
    # This validates the identity of the input, independently of the tests below.
    body = "".join(s + "\n" for s in lines if s.startswith(("CASE ", "END ")))
    digest = sha256(body.encode("ascii")).hexdigest()
    assert digest == "e8c36951f178bea687ff1cafe4c783d1143203468031fc5a599a396714576538", \
        "Residual list differs from the archived run"
    return cases


def check(cases):
    counts, hist = Counter(), Counter()
    for a, b in cases:
        k, l = kind(a), kind(b)
        if k == "H":
            k, l, a, b = l, k, b, a
        assert k + l in ("TT", "UU", "TH", "VH")
        counts[k + l] += 1
        if k == "V":
            check_v(a)
        if l == "H":
            d = paths(b)
            assert len(d) <= 1 and all(s == "TT" for s, _, _ in d)
            if k == "V":
                assert not d
            hist[k + l, len(d)] += 1
    assert counts == {"TT":86, "UU":68, "TH":66, "VH":22}, counts
    assert hist == {("TH",0):52, ("TH",1):14, ("VH",0):22}, hist
    print("Profiles", sorted(counts.items()))
    print("H targets and admissible partition counts", sorted(hist.items()))
    print("PASS. All residual profiles satisfy the hypotheses of the graph proof.")


if __name__ == "__main__":
    local()
    if len(sys.argv) != 2:
        raise SystemExit("Supply the full output of order9.")
    check(parse(sys.argv[1]))
