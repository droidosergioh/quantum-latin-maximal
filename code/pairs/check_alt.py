#!/usr/bin/env python3
"""Replay the pairs paper's finite existence proof, using Python 3 only.

Run with -IB and optionally --self-test.  No imports from the project, no
network access, no writes.  Input is the JSON proof, never the search state.
Record indices in diagnostics start at zero.  See ../../verification/INPUTS.md for
sources, mathematics and the distinction between checks and theorem inputs.
"""
import argparse
from copy import deepcopy
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import sys

BASE, LOWER, LAST_START, TAIL = 120, 1239, 4214, 4095
PRIMES = (11, 13, 17, 19, 23, 29, 41)


class Invalid(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Invalid(message)


def parse(text):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "duplicate JSON key")
        return dict(pairs)

    def reject(s):
        raise Invalid("nonintegral JSON number " + s)

    return json.loads(text, object_pairs_hook=unique, parse_float=reject,
                      parse_constant=reject)


def vector(x, n=None):
    require(type(x) is list and (n is None or len(x) == n), "wrong list shape")
    return x


def numbers(args, length):
    require(len(args) == length, "wrong argument count")
    require(all(type(x) is int and 0 <= x < 10**9 for x in args), "expected natural numbers")
    return args


def prime_powers(n):
    """Return pairs (p, p**e) for the exact primary factors of n > 0."""
    result = []
    p = 2
    while p * p <= n:
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        if q > 1:
            result.append((p, q))
        p += 1
    if n > 1:
        result.append((n, n))
    return result


def mols(t, k):
    # Classical premises. The proof also reconstructs all of these arrays.
    require(t in (2, 3, 4) and k >= t + 1 and k != 6 and
            (t == 2 or k != 10) and (t != 4 or k != 22), f"no C{t}({k}) input")


def imols(u, s):
    # Han et al., Lemma 2.4(2) with (v,k) = (u+s,s).
    require(s >= 1 and u + s >= 3 * s and (u + s, s) != (6, 1),
            f"no incomplete pair ({u}+{s},{s})")


# Rosin, arXiv:2611.16299, section 8.1, pp. 13-14 (original coordinates).
# Write 21 for infinity.  These are the numerical construction parameters.
ROSIN_R = ((21, 0, 0, 0, 1, 4), (0, 1, 4, 21, 14, 14),
           (0, 6, 16, 3, 11, 8), (0, 4, 6, 16, 12, 3),
           (0, 7, 11, 14, 3, 17), (0, 10, 3, 0, 7, 11))
ROSIN_F = ((0, 11, 19, 7, 18, 5), (0, 18, 12, 6, 9, 15),
           (0, 3, 9, 8, 5, 20), (0, 2, 13, 17, 1, 18),
           (0, 5, 1, 18, 20, 10))


def check_oa(words, width, n, hole=0):
    """The hole, if any, consists of the last 'hole' symbols in every column."""
    require(len(words) == n*n - hole*hole, "wrong number of OA rows")
    require(all(len(row) == width for row in words), "wrong OA width")
    target = {(a, b) for a in range(n) for b in range(n) if min(a, b) < n-hole}
    for i, j in combinations(range(width), 2):
        require({(row[i], row[j]) for row in words} == target,
                f"failed OA projection {i},{j} at ({n},{hole})")


def rosin22(r=ROSIN_R, f=ROSIN_F):
    qdm = list(f)
    for row in r:
        x = row
        for _ in range(3):
            qdm.append(x)
            x = tuple(21 if x[i] == 21 else 16*x[i] % 21 for i in (2, 0, 1, 5, 3, 4))
        require(x == row, "Rosin orbit")
    require(len(qdm) == 23 and all(col.count(21) == 1 for col in zip(*qdm)),
            "Rosin infinity multiplicities")
    for i, j in combinations(range(6), 2):
        diffs = [(x[i] - x[j]) % 21 for x in qdm if max(x[i], x[j]) < 21]
        require(sorted(diffs) == list(range(21)), f"Rosin differences {i},{j}")
    words = [tuple((a+t) % 21 if a < 21 else 21 for a in x)
             for x in qdm for t in range(21)]
    check_oa(words, 6, 22, 1)
    words.append((21,)*6)
    check_oa(words, 6, 22)
    return words


def full_span(generators, zero, add, size):
    # Closure under positive sums is the subgroup generated in a finite group.
    found, todo = {zero}, [zero]
    while todo:
        x = todo.pop()
        for g in generators:
            y = add(x, g)
            if y not in found:
                found.add(y)
                todo.append(y)
    require(len(found) == size, f"proper subgroup {len(found)}/{size}")


def check27():
    # Check every possible nonzero difference of cell labels as a character.
    f = range(3)
    triples = list(product(f, repeat=3))

    def J(t):
        return tuple(v for a, b in zip(t[::2], t[1::2])
                     for v in ((a+b) % 3, (a-b) % 3))

    a = [tuple(y for j, s in enumerate(t)
               for y in ((s, 0) if t[(j+1) % 3] == 0 else (0, s))) for t in triples]
    b = [J(x) for x in a]
    rows = [tuple(y for j, s in enumerate(t) for y in (s, -t[j-1] % 3)) for t in triples]
    cols = [J(x) for x in rows]
    labels = {tuple((x+y) % 3 for x, y in zip(r, c)) for r in rows for c in cols}
    require(labels == set(product(f, repeat=6)), "27 cell indexing")
    lines = set(rows + cols)
    zero = (0,)*6
    require(all(len(set(s)) == 27 and zero in s for s in (a, b)), "27 lists")
    for h in labels - {zero}:
        orth = []
        for s in (a, b):
            phases = [sum(x*y for x, y in zip(h, t)) % 3 for t in s]
            require(len(set(phases)) > 1, "27 repeated ray")
            orth.append(all(phases.count(i) == 9 for i in f))
        require(any(orth) and (h not in lines or all(orth)), "27 inner product")


A = ("0000", "0001", "0100", "0301", "1000", "1110", "3001", "3311")
B = ("0000", "0010", "1200", "1311", "2110", "2300", "3101", "3210")


def group64():
    # G is Z4^2 x Z2^2.  Also check the extra projection and toggle claims.
    a, b = [list(tuple(map(int, word)) for word in s) for s in (A, B)]
    zero = (0,)*4
    group = set(product(range(4), range(4), range(2), range(2)))

    def add(x, y):
        return tuple((s+t) % n for s, t, n in zip(x, y, (4, 4, 2, 2)))

    def T(v):
        x, y, z, w = v
        return (2*x % 4, 2*y % 4, z ^ w, z ^ w)

    for i, s in enumerate((a, b)):
        require(zero in s and set(s) <= group, "64 lists")
        full_span(s, zero, add, 64)
        toggle = {(x % 2, y % 2, z ^ w): (x, y)[i] for x, y, z, w in s}
        require(len(toggle) == 8, "32 triple")
        for p, q in product(range(2), repeat=2):
            require((toggle[p, q, 1] - toggle[p, q, 0]) % 4 == 2*(p, q)[i],
                    "32 toggle")
    require({add(x, y) for x in a for y in b} == group, "64 sum")
    require(all(T(T(v)) == zero for v in group), "64 nilpotence")

    def image(s, t):
        points = [(add(x, y), add(x, T(y))) for x in s for y in t]
        require(all(set(col) == group for col in zip(*points)), "64 projection")
        require((zero, zero) in points, "64 zero")
        return points

    left, right = image(a, b), image(b, a)

    def plus(x, y):
        return add(x[0], y[0]), add(x[1], y[1])

    for s in (left, right):
        full_span(s, (zero, zero), plus, 64**2)
    require(len({plus(x, y) for x in left for y in right}) == 64**2, "64 image sums")
    return a, b


def check32(a, b):
    # Vector = an outer basis index and eight exponents of exp(2 pi i/12).
    # Reduce the inner product in Z[X]/(X^4-X^2+1), without floating point.
    def orthogonal(x, y):
        if x[0] != y[0]:
            return True
        poly = [0]*12
        for i, j in zip(x[1], y[1]):
            poly[(i-j) % 12] += 1
        for i in range(11, 3, -1):
            poly[i-2] += poly[i]
            poly[i-4] -= poly[i]
        return not any(poly[:4])

    cells = []
    for r, s, t, rho, sigma, b0, c, g, h, d in product((0, 1), repeat=10):
        row = r, s, t, rho, sigma
        col = r ^ b0, s ^ c, t ^ g, g ^ h, d ^ b0 ^ c

        def entry(support, outer, ell, m, swap):
            exponents = []
            for x, y, z, w in support:
                p, q, u = x % 2, y % 2, z ^ w
                P, Q = (q, p) if swap else (p, q)
                chi = 3*(r*x+s*y) + 6*(t*z+rho*p+sigma*q+d*u)
                L = 4*(ell*u+m*P) + 6*(ell*P+m*(Q+u*P))
                exponents.append((chi+L) % 12)
            require(exponents[0] == 0, "32 first coordinate")
            return outer, tuple(exponents)

        cells.append((row, col, entry(a, (g, c), h, b0, False),
                      entry(b, (h, b0), g, c, True)))
    require(len({x[:2] for x in cells}) == 32**2, "32 cells")
    for i in (2, 3):
        require(len({x[i] for x in cells}) == 32**2, "32 repeated ray")
    for x, y in combinations(cells, 2):
        u, v = orthogonal(x[2], y[2]), orthogonal(x[3], y[3])
        require(u or v, "32 product")
        if x[0] == y[0] or x[1] == y[1]:
            require(u and v, "32 line")


def field(q):
    """Produce F_q in a polynomial basis, using a full multiplicative orbit."""
    factors = prime_powers(q)
    require(q > 1 and len(factors) == 1, f"not a prime power: {q}")
    p = factors[0][0]
    places = [1]
    while places[-1]*p < q:
        places.append(places[-1]*p)
    digits = [tuple(x//d % p for d in places) for x in range(q)]

    def sub(x, y):
        return sum(d*((a-b) % p) for d, a, b in zip(places, digits[x], digits[y]))

    # Try Z^e = c(Z). If powers of Z exhaust the nonzero residues then
    # every nonzero element of the quotient ring has an inverse.
    for c in digits[1:]:
        if not c[0]:
            continue
        x, powers, logs = 1, [], {}
        while x and x not in logs:
            logs[x] = len(powers)
            powers.append(x)
            v = digits[x]
            x = sum(d*((a+b*v[-1]) % p)
                    for d, a, b in zip(places, (0,) + v[:-1], c))
        if x == 1 and len(logs) == q-1:
            break
    else:
        raise Invalid(f"field construction failed at {q}")

    def mul(x, y):
        return powers[(logs[x]+logs[y]) % (q-1)] if x and y else 0

    def div(x, y):
        require(y != 0, "zero denominator")
        return powers[(logs[x]-logs[y]) % (q-1)] if x else 0

    return p, digits, sub, mul, div


def rank(rows, p):
    pivots = {}
    for v in rows:
        for i in range(len(v)):
            a = v[i]
            if a:
                if i not in pivots:
                    pivots[i] = [(x*pow(a, p-2, p)) % p for x in v]
                    break
                v = [(x-a*y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def field_companion(q):
    require(q == 16 or (q >= 9 and q % 2), f"no field R({q})")
    p, digits, sub, mul, div = field(q)
    if q == 16:
        U = {mul(mul(x, x), x) for x in range(1, q)}
    else:
        U = {mul(x, x) for x in range(1, q)}
    require(len(U) == (5 if q == 16 else (q-1)//2), "R subgroup")
    a, b = sorted(U)[:2]
    graph = [(x, mul(a if x in U else b, x)) for x in range(q)]
    require(graph[0] == (0, 0) and len({y for x, y in graph}) == q, "R permutation")
    require(rank([digits[x] + digits[y] for x, y in graph], p) == 2*len(digits[0]),
            f"R({q}) generation")
    # These two nonzero distinct slopes and the axes are pairwise independent.
    vs = sorted(U - {1, div(a, b)})[:2]
    slopes = {div(sub(a, mul(v, b)), sub(1, v)) for v in vs}
    require(len(slopes) == 2 and 0 not in slopes, "R slopes")
    for c in slopes:
        require(len({sub(y, mul(c, x)) for x, y in graph}) == q, "R slope map")


def check_singletons():
    """Both pairs of mates simultaneously, with a fixed global indexing."""
    for k in (11, 13):
        squares = {i*i % k for i in range(1, k)}
        f = [t if t in squares else 3*t % k for t in range(k)]
        data = [(r, c, *((r+a*c) % k for a in (8, 18, 4, 9)))
                for r, c in product(range(k), repeat=2)]
        check_oa(data, 6, k)
        for r, c, l0, l1, m0, m1 in data[1:]:
            for j, pair in ((1, (m0, m1)), (2, (l0, l1))):
                a = [(r*t + j*c*f[t]) % k for t in range(k)]
                require(len(set(a[1:])) > 1, "singleton lost a ray on nonzero t")
                if 0 in (r, c, *pair):
                    require(len(set(a)) == k, "wrong simultaneous companion")


def check_companions():
    """Check all rays and all three classes of lines at both small orders."""
    def bit(x, y):
        return bin(x & y).count("1") % 2

    def seven(r, c):
        return tuple((r*x + c*(x if x in (1, 2, 4) else 2*x)) % 7 for x in range(7))

    def eight(r, c):
        def power(x):
            tx = (x << 1) ^ (11 if x >= 4 else 0)
            sign = bit(r, x) + bit(c, tx)
            phase = bit(c, 1)*bit(x, 7) + bit(c, 4)*bit(x, 5) + bit(r, 4)*bit(x, 2)
            return (3*sign + 2*phase) % 6
        return tuple(map(power, range(8)))

    for n, modulus, vec in ((7, 7, seven), (8, 6, eight)):
        data = {(r, c, (r+3*c) % 7 if n == 7 else (r ^ c)): vec(r, c)
                for r, c in product(range(n), repeat=2)}
        check_oa(list(data), 3, n)
        require(len(set(data.values())) == n*n and all(v[0] == 0 for v in data.values()),
                   "ray collision in single-companion example")
        for a, va in data.items():
            for b, vb in data.items():
                if a < b and any(x == y for x, y in zip(a, b)):
                    diff = Counter((x-y) % modulus for x, y in zip(va, vb))
                    if n == 7:
                        require(len(diff) == 7, "order-seven inner product")
                    else:
                        require(all(diff[i] == diff[i+3] for i in range(3)),
                                   "order-eight inner product")


def slots(m, k, h, encoded):
    """Return all required I(m,d), including zero iff there is padding."""
    require(m >= 2, "unit used as a base")
    needs = set()
    total = used = 0
    for term in vector(encoded):
        d, count = numbers(vector(term, 2), 2)
        require(d and count, "nonpositive weight or multiplicity")
        require((m, d) not in needs, "duplicate weight")
        needs.add((m, d))
        total += d*count
        used += count
    require(used <= k, "too many slots")
    require(total == h, "wrong weight sum")
    if used < k:
        needs.add((m, 0))
    return needs


class Book:
    """Derive the conclusion, independently of the two claimed numbers."""
    def __init__(self):
        self.parents = {}
        self.counts = Counter()
        self.classical = {2: Counter(), 3: Counter(), 4: Counter()}
        self.partial = Counter()
        self.switches = Counter()
        self.starts = {}
        self.unpadded = 0
        self.no_base = 0
        self.one_fills = 0

    def classical_input(self, t, n):
        mols(t, n)
        self.classical[t][n] += 1

    def derive(self, m, d, tag, args):
        C = self.classical_input
        if tag in ("unit", "delete"):
            numbers(args, 0)
            if tag == "unit":
                return (1, 0), set()
            return (m, 1), {(m+1, 0)}
        if tag == "switch":
            a, b = numbers(args, 2)
            require(a in PRIMES + (7, 8) and b in PRIMES, "unsupported companions")
            self.switches[a] += 1
            self.switches[b] += 1
            return (a*b, 0), set()
        if tag == "layer":
            u, v, k, s = numbers(args, 4)
            C(2, u)
            C(4, k)
            if s:
                imols(v, s)
                require(s >= 2 or k in (11, 13), "unsupported singleton block")
                self.partial[v, s] += 1
            else:
                C(2, v)
            return (u*v*k, u*s*k), set()
        if tag == "scale":
            a, b, k = numbers(args, 3)
            require(a >= 2 and b >= 1, "scale needs a positive hole")
            C(2, k)
            return (a*k, b*k), {(a, b)}
        if tag == "fill":
            a, b = numbers(args, 2)
            require(a >= 2 and b >= 1, "empty fill")
            self.one_fills += (b == 1)
            return (a+b, 0), {(a, b), (b, 0)}
        if tag == "inflate":
            a, u, s = numbers(args, 3)
            require(a >= 2, "unit used as a base")
            imols(u, s)
            self.partial[u, s] += 1
            return (a*u, a*s), {(a, 0)}
        if tag == "weigh":
            require(len(args) == 3 and d > 0, "weight needs positive hole")
            a, k = numbers(args[:2], 2)
            C(3, k)
            needs = slots(a, k, d, args[2])
            self.unpadded += ((a, 0) not in needs)
            self.no_base += ((a, 0) not in self.parents)
            return (a*k, d), needs
        raise Invalid("unknown rule")

    def add(self, rec):
        require(len(vector(rec)) >= 3, "short record")
        m, d = numbers(rec[:2], 2)
        tag = rec[2]
        require(type(tag) is str, "bad rule name")
        require(tag == "unit" or m >= 2, "invalid ordinary size")
        require(2*d <= m, "oversize hole")
        result, needs = self.derive(m, d, tag, rec[3:])
        require(result == (m, d), f"wrong conclusion, derived {result}")
        for condition in sorted(needs):
            require(condition in self.parents, f"missing earlier {condition}")
        require(result not in self.parents, "duplicate conclusion")
        self.parents[result] = needs
        self.counts[tag] += 1

    def progression(self, j, rec):
        vector(rec, 3)
        k, h = numbers(rec[:2], 2)
        require(k >= 11, "master below 11")
        require(h % BASE == j, "wrong residue")
        # For t>=0 all C3(k+t) exist since k>=11. Even when k slots are
        # occupied, (BASE,0) is indispensable as soon as t>=1.
        needs = slots(BASE, k, h, rec[2]) | {(BASE, 0)}
        if h:
            needs.add((h, 0))
        for condition in sorted(needs):
            require(condition in self.parents, f"missing tail input {condition}")
        self.starts[j] = (BASE*k + h, needs)

def replay(data):
    require(type(data) is dict and set(data) == {"base", "cutoff", "records", "starts"},
            "unexpected document shape")
    require(numbers([data["base"], data["cutoff"]], 2) == [BASE, LOWER],
            "wrong base or cutoff")
    book = Book()
    for i, record in enumerate(vector(data["records"])):
        try:
            book.add(record)
        except Invalid as exc:
            raise Invalid(f"record {i} {record!r} - {exc}") from exc
    for j, rec in enumerate(vector(data["starts"], BASE)):
        try:
            book.progression(j, rec)
        except Invalid as exc:
            raise Invalid(f"residue {j} {rec!r} - {exc}") from exc
    top = max(x for x, _ in book.starts.values())
    tail = top - BASE + 1
    require((top, tail) == (LAST_START, TAIL), "wrong progression bounds")
    required = set()
    for j, (first, needs) in book.starts.items():
        required.update(needs)
        required.update((n, 0) for n in range(LOWER+(j-LOWER) % BASE, first, BASE))
    require(required <= book.parents.keys(), "missing finite order or progression input")
    for result in reversed(list(book.parents)):
        require(result in required, "unused proof record")
        required.update(book.parents[result])
    return book


# Supplementary constructive checks, independent of the existence tables.
# For numerical witness provenance and an explanation of the encodings see
# ../../verification/INPUTS.md. None of the following tables is a trusted premise.
DIGITS = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

# Cyclic starters found by an independent exact cover search. Each (u,s)
# has u-2s all-finite starters and s starters for each possible hole position.
INCOMPLETE = {
    (3, 1): "- 12 21 12 21",
    (4, 1): "- 31 32 21 31",
    (4, 2): "- 1221 2231 1033 0021",
    (5, 2): "- 2134 2431 1342 2134",
    (6, 2): "- 3143 3541 4254 2135",
    (6, 3): "- 004351 042352 052051 133441",
    (7, 2): "- 4153 5462 3165 4351",
    (7, 3): "- 143156 213563 162462 354154",
    (8, 2): "- 5175 3274 4765 5175",
    (9, 1): "000136324487562715853 78 41 68 27",
    (9, 2): "000146285654831 1426 6773 3278 4251",
    (10, 3): "- 516597 387185 648792 415975",
    (11, 5): "- 28597a87a1 182742859a 26798391a4 15364a5367",
    (13, 2): "- 97c9 51ba 97c4 a7b9",
    (13, 3): "- 75b7c9 1894ba 97abb1 7385c7",
    (13, 5): "- 3b47536ca6 326a91a4b8 3b457cb7c9 5c618795a8",
    (13, 6): "- 16344b6c72a7 263c6887b1ca 12256b7394c9 3149548aa5b7",
}


def incomplete(u, s, encoded):
    """Expand a four-column starter list over Z/u, with s fixed points."""
    first, *blocks = encoded.split()
    require(len(blocks) == 4, "incomplete starter groups")

    def read(group, size):
        require(len(group) % size == 0, "incomplete starter length")
        for i in range(0, len(group), size):
            v = [DIGITS.index(c) for c in group[i:i+size]]
            require(max(v) < u, "incomplete finite symbol")
            yield [0] + v

    if first == "-":
        rows = [[0, j, 2*j % u, 3*j % u] for j in range(u-2*s)]
    else:
        rows = list(read(first, 3))
    require(len(rows) == u-2*s, "incomplete starter count")
    for pos, group in enumerate(blocks):
        require(len(group) == 2*s, "incomplete hole count")
        for i, row in enumerate(read(group, 2)):
            row.insert(pos, u+i)
            rows.append(row)
    for i, j in combinations(range(4), 2):
        require(sorted((r[i]-r[j]) % u for r in rows if max(r[i], r[j]) < u)
                == list(range(u)), "incomplete difference list")
    result = [tuple((x+t) % u if x < u else x for x in row) for row in rows for t in range(u)]
    check_oa(result, 4, u+s, s)
    return result


# Normalized orbit data derived from SageMath's small-design database.
# See the audit for the source revision, individual entries and reconstruction.
CLASSICAL = {
    12: ((2, 6), "03728ba49651 0b5837196a42 "
                   "04b75a213869 053b768a2194"),
    14: ((7,), "628cb3179d50a40b768d31ac9425 db9c265043a18725d64a79c8130b "
                   "98351a27db064c508b796ac314d2 5c397a640218bd4316dc72a5b980"),
    15: ((15,), "3b91860d75c42ae da73eb9641c8520 "
                   "265a04c19d387be"),
    18: ((3, 3), "0c85h17a3be6dg2f94f39b8ed1g04h56a72c 0he1fc2gd63974a85bf50g31h4296ca7db8e "
                   "08h73c51ad4eb29f6gg7be5f90d8c43a21h6 0g78c34b21a96fh5ed9b3hg2dc74e60a58f1"),
    20: ((19,), "36g92df1-ae7c5b840hia 5bgi1ec-9d804f73ah26i "
                   "3i27cgb0f41-d98h6e5ai 530d7c2b8h41-69gfeai6"),
    21: ((21,), "0ha6b93ik524ejcgf17d8 09fa5k1j62edhcbi4738g "
                   "07e1d2a3gkf5b8h4i9jc6 0fbdjc5ae48139g7ki26h"),
    24: ((3, 2, 2, 2), "0257ifna3h6kejbmdg8lc194 0b1a8g9h2d3ci5j4fnem7k6l "
                   "0l3mcnfk1i2h9ead7546jbg8 0c487k3ganej6h2l1f5b9idm"),
    26: ((21,), "0-86d3-j-h5a9-4-2i1ce7bfgk25adh 0jc-fk8ega--74db92-3-61i5h3d4j9 "
                   "03-152fdk-e6hga4--8-7c9jibkfde7 0id4--1-a62j-b-3fkc85ehg9754e7c"),
    28: ((2, 2, 7), "0hpani5erb2q14m7dfck3gj96l8o 0mfh1gc3nk42biaqejdlr6po8579 "
                   "07jgq389orkadlhcn14bpi625mfe 0jh5kdq84lf1gcniambp6e3r97o2"),
    30: ((5, 5), "093-l-ajnhc6-48im1k-e-7bf25dgo45bhn 0g42-c-a1ebom-k-5l97jh-f6d83nie3h6k "
                   "0-e7ajmc-l-819og6-fd2k3i-54nhb3i8nd 0k-j5ne94-8-2idmhc-6-a1lgf3bo7bcdea"),
    33: ((33,), "0bpv9gor18methk75j4q32iwfdnlaus6c 07q4gonimv369kwhld8btj5rc21ufsape "
                   "08v75ew4tnrqho91j6kpsd2mif3cbglau 0o9m2fcwh4ng6t7b3pj1vkaq5ruid8esl"),
    34: ((33,), "0qw6p1ckft5-ai4u7rm8j2vohbsl3ed9gnc 07sibw39pjn2ht1ofv4ecmq8kdgu-r5al6b "
                   "0nirudlaebm98q6321-otgw4sfkcp7v5jhw 0ka-dlq4co8t13hwbnufvsemigr7962jp52"),
    36: ((2, 2, 3, 3), "0ktlu4y8pn5c6gobj13rfva7e2zhxqsi9mdw 0okin3q6ldfp9jgmacrwyzsuvxt4e2h5781b "
                   "0jcp96f3muq5n2r8xkwigodtazls7h4eybv1 0ygxf2h1zv4o3qupw569lbn8m7ajcseritkd"),
    38: ((37,), "g4z7xwcvjh1-li9pyof2m683n0art5skeqbduAp s8h6yorfwb-clq2vkmz43dAjip0gea5t1n7ux9A "
                   "gvfeujqzd10lcAhnm2ky7iaw59-s8bo6rt4x3pA sywar6zcinqb0vxetkmh54gpd91-2o8lju3f7A9"),
    39: ((39,), "0mv7uAtyencibxj41qf2BodCzk6slrgp5a39w8h 0oCrA6eqjz8wym9l2tsngbaBiuh57v4kdpx3c1f "
                   "06qbnz79mlCot38jBeycr5p2kvAaf1ihuw4gsdx 07sey9nlfckCx8BdhAa4zt3mq2v61jroigu5pbw"),
    42: ((35,), "4-m-s28glf3--iqtcy1069hn-wkejrx7-d-5abopuv18ajpry 47hte-p5b--302r1gcnvy8x-w--oua-l6iskd9qmfj7yivh1s "
                   "-m8f-uwa1hb9g-ts0--j76-4qoiyp35-krdnex2lcvbh5vuio nwyktb-i7upxc8---q9v--r42a5sh-o6f13mlgjed0827jsxr"),
    44: ((2, 2, 11), "0HgatnfEc84pxhvy7e2DAsl1Gq5kCjFmrd9wi6bBuo3z 0gE1CfGum37qw9AarHdlFh5ozkyiB4nj8pxtDs2cevb6 "
                   "0rd6mbDHp79huwikA5sFlqzg32xafvGEBje4tny18Cco 0Gj4iahtFyskeCquHn9wf6BxE1mz72rgovbp8c35DldA"),
    48: ((3, 2, 2, 2, 2), "6pbCr4A9fy2twdv0GJ3mLEk17iKFg5HIj8xqahozBuncsDel iwbdHp60e8nB35KsLlD1uAaIy4GgfFrxJ7qocCjhvtE2mk9z "
                   "5DJrEakywm8GpLB7Khfguxv02tzsidjIHo34nAbce9Cl61qF F9leaGdmj8LfbgcIKr0zoJw36BEtC5uHqy1kxpn27isAh4Dv"),
    52: ((2, 2, 13), "0yChdrlf4NqFxB6jLmkwIcpavGP3oJ5Otse2HgAK9EM18iu7bnzD 0kFNfMPqx715LgtAr8J2p9cIG4wbBsvHDKiuanh3OmeC6lzodjyE "
                   "0v74k2gMulioP15NDBHxCJfOdIyKrAbheGpEwzcsjq6aLm3nt8F9 0gPputEeoGBfbnmyj1M7FdADzHcCiOhw8JsKr594kx2NvLqaI63l"),
}


def affine(q, width):
    """On a field, use x-cy, appending y if all q slopes were used."""
    if q == 1:
        return [(0,)*width]
    require(width <= q+1, "too many field directions")
    _, _, sub, mul, _ = field(q)
    return [tuple(sub(x, mul(c, y)) for c in range(min(q, width))) +
            ((y,) if width == q+1 else ()) for x, y in product(range(q), repeat=2)]


def finish_hole(rows, n, s):
    if s:
        check_oa(rows, 6, n, s)
        rows.extend(tuple(n-s+x for x in row) for row in affine(s, 6))
    return rows


def complete(n, moduli, encoded):
    """Product of additive cyclic groups, in lexicographic element order."""
    group = list(product(*map(range, moduli)))
    q = len(group)
    label = {x: j for j, x in enumerate(group)}
    if n in (14, 18):  # two regular orbits
        s, c0, c1 = 0, "0"*n + DIGITS[q]*n, DIGITS[:n]*2
    else:              # one regular orbit with s fixed symbols
        s = n-q
        c0, c1 = "0"*n + "-"*s, DIGITS[:q] + "-"*s + "0"*s
    cols = [c0, c1] + encoded.split()
    require(len(cols) == (5 if n == 15 else 6), "wrong starter width")
    require(all(len(c) == len(c0) and c.count("-") == s for c in cols), "starters")
    shifts = [[label[tuple((a+b) % m for a, b, m in zip(g, t, moduli))]
               for g in group] for t in group]
    words = []
    for i, r in enumerate(zip(*cols)):
        # In a column the successive '-' stand for q,...,q+s-1.
        row = [q + c[:i].count("-") if x == "-" else DIGITS.index(x)
               for c, x in zip(cols, r)]
        for shift in shifts:
            image = tuple(x if x >= n-s else (x//q)*q + shift[x % q] for x in row)
            words.append(image + ((i,) if n == 15 else ()))
    return finish_hole(words, n, s)


def order46():
    # A V(4,9) vector over F_37. Develop its rotations and fill the hole.
    rows = [(x,)*6 for x in range(37)]
    roots = [x for x in range(37) if pow(x, 9, 37) == 1]
    for j, t in enumerate(roots):
        for a in range(37):
            r = [37+j] + [(a+t*x) % 37 for x in (0, 1, 3, 2, 8)]
            rows.extend(tuple(r[i:]+r[:i]) for i in range(6))
    return finish_hole(rows, 46, 9)


def order74():
    # AG(2,9) with seven points of a parabola removed. Each remaining
    # block has size 7, 8 or 9. Use field arrays with constant diagonals.
    _, _, sub, mul, _ = field(9)
    f = range(9)
    pts = sorted(set(product(f, repeat=2)) - {(x, mul(x, x)) for x in range(7)})
    subarrays = {q: [r for r in affine(q, 6) if len(set(r)) > 1] for q in (7, 8, 9)}
    words = [(x,)*6 for x in range(74)]
    for c, t in product(range(10), f):
        block = [i for i, (x, y) in enumerate(pts) if (x if c == 9 else sub(y, mul(c, x))) == t]
        require(len(block) in subarrays, "74 block")
        words.extend(tuple(block[x] for x in r) for r in subarrays[len(block)])
    return words


def primary(n, width):
    """The direct product of the field arrays on the exact primary factors."""
    rows = [(0,)*width]
    for _, q in prime_powers(n):
        local = affine(q, width)
        rows = [tuple(q*x+y for x, y in zip(a, b)) for a in rows for b in local]
    return rows


def plan4(limit, direct):
    """Elementary closure for C4. Codes describe the construction, not a bound."""
    plans = {1: ("direct",)}
    masters = [k for k in range(7, limit//5+1) if all(q >= 7 for _, q in prime_powers(k))]

    def witness(n):
        if n in direct:
            return ("direct",)
        if all(q >= 5 for _, q in prime_powers(n)):
            return ("field",)
        for a in plans:
            if a >= 5 and n % a == 0 and n//a in plans:
                return "product", a, n//a
        for k in masters:
            if 5*k > n:
                break
            for m in range(n//k, max(4, n//k-3), -1):
                if m not in plans or m+1 not in plans:
                    continue
                h = n-m*k
                if 1 <= h <= k and h in plans:
                    return "one", m, k, h, 0
                if m+2 in plans:
                    for s in range(max(h-k, 1), min(h, k+1)):
                        if s in plans and h-s in plans:
                            return "two", m, k, s, h-s
        raise Invalid(f"failed constructive C4({n})")

    for n in range(5, limit+1):
        if n not in (6, 10):
            plans[n] = witness(n)
    return plans


def remove_words(rows, m, number):
    """Identify 'number' disjoint words with singletons and omit them."""
    if not number:
        return rows
    chosen = [rows[0]]
    if number == 2:
        other = next((r for r in rows if all(x != y for x, y in zip(r, rows[0]))), None)
        require(other is not None, "no disjoint words")
        chosen.append(other)
    perm = []
    for c in zip(*chosen):
        order = sorted(set(range(m+number)) - set(c)) + list(c)
        perm.append({old: new for new, old in enumerate(order)})
    return [tuple(perm[i][x] for i, x in enumerate(r)) for r in rows if r not in chosen]


def expand4(n, plans, direct):
    """Actually produce the six-column array in the inductive proof."""
    kind, *params = plans[n]
    if kind == "direct":
        return direct[n]
    if kind == "field":
        return primary(n, 6)
    if kind == "product":
        a, b = params
        left = expand4(a, plans, direct)
        right = expand4(b, plans, direct)
        return [tuple(b*x+y for x, y in zip(r, s)) for r in left for s in right]

    m, k, s, t = params
    require(kind in ("one", "two") and m*k+s+t == n and 1 <= s <= k and 0 <= t <= k,
            "bad truncated master")
    local = [remove_words(expand4(m+j, plans, direct), m, j) for j in range(2+int(t > 0))]
    rows = []
    for r in primary(k, 8):
        extra = []
        if r[6] < s:
            extra.append(m*k + r[6])
        if r[7] < t:
            extra.append(m*k+s + r[7])
        maps = [list(range(m*x, m*x+m)) + extra for x in r[:6]]
        rows.extend(tuple(maps[i][x] for i, x in enumerate(w)) for w in local[len(extra)])
    for h, off in ((s, m*k), (t, m*k+s)):
        if h:
            rows.extend(tuple(x+off for x in w) for w in expand4(h, plans, direct))
    return rows


def check_large(words, n):
    """Same projection test as check_oa, using compact tables for the full arrays."""
    require(len(words) == n*n, f"expanded length at {n}")
    require(all(len(row) == 6 and 0 <= min(row) <= max(row) < n for row in words),
            f"expanded alphabet at {n}")
    for i, j in combinations(range(6), 2):
        hit = bytearray(n*n)
        for row in words:
            hit[n*row[i]+row[j]] = 1
        require(0 not in hit, f"expanded OA({n}) projection {i},{j}")


def constructive_inputs(book, expand):
    # All incomplete classical premises in this proof get actual witnesses.
    # A missing supplementary witness is not evidence against the IMOLS theorem.
    require(book.partial.keys() <= INCOMPLETE.keys(), "no supplementary IMOLS witness")
    for (u, s), encoded in INCOMPLETE.items():
        rows = incomplete(u, s, encoded)
        if (u, s) == (9, 1):
            check_oa(rows + [(9,)*4], 4, 10)
    check_oa(affine(3, 4), 4, 3)
    check_oa(affine(4, 5), 5, 4)
    direct = {n: complete(n, *data) for n, data in CLASSICAL.items()}
    direct.update({1: [(0,)*6], 22: rosin22(), 46: order46(), 74: order74()})
    for n, rows in direct.items():
        check_oa(rows, 6, n)
    limit = 487
    plans = plan4(limit, direct)
    stats = Counter(value[0] for n, value in plans.items() if n > 1)
    # Large n: n/8 <= k <= (n-11)/7 has length (n-88)/56. Choose k
    # coprime to 30. Then n=7k+h with 11<=h<=k. See the audit for induction.
    residues = [r for r in range(1, 31) if r % 2 and r % 3 and r % 5]
    gap = max(b-a for a, b in zip(residues, residues[1:] + [residues[0]+30]))
    require(limit+1-88 >= 56*gap and {7, 8} <= plans.keys(), "C4 tail")
    for t, extra in ((2, {3, 4, 10}), (3, {4}), (4, set())):
        for n in book.classical[t]:
            require(n in plans or n in extra or n > limit, "uncovered classical order")
    print(f"Constructive checks: {len(INCOMPLETE)} incomplete OAs, C2(3), C2(10), C3(4).")
    print(f"C4(5..{limit} except 6,10): {dict(stats)}, max coprime gap {gap} mod 30.")
    if expand:
        total = count = 0
        for n in sorted(plans):
            if n > 1:
                check_large(expand4(n, plans, direct), n)
                total += n*n
                count += 1
                if n % 100 == 0:
                    print(f"Expanded classical arrays through {n}", flush=True)
        print(f"Expanded {count} complete OAs, {total} words, {15*total} ordered pairs.")


def mutation_sweep(data):
    """Test local inferences in their true context, with the original prefix."""
    scratch = Book()
    attempts = 0

    def reject(fun, record, *args):
        nonlocal attempts
        try:
            fun(*args, record)
        except Invalid:
            attempts += 1
        else:
            raise Invalid(f"accepted one-unit change {record}")

    def counts(row):
        for i, (x, t) in enumerate(row[-1]):
            changed = list(row[-1])
            changed[i] = [x, t+1]
            yield row[:-1] + [changed]

    # Rejections can affect only scratch statistics. Each real conclusion
    # is committed to parents / starts only after all of its checks pass.
    for row in data["records"]:
        reject(scratch.add, [row[0], row[1]+1] + row[2:])
        if row[2] == "weigh":
            for copy in counts(row):
                reject(scratch.add, copy)
        scratch.add(row)
    for j, row in enumerate(data["starts"]):
        reject(scratch.progression, [row[0], row[1]+1, row[2]], j)
        for copy in counts(row):
            reject(scratch.progression, copy, j)
        scratch.progression(j, row)
    print(f"One-unit changes to every hole, filler and multiplicity rejected: {attempts}")


def patterns():
    """Formal Fourier sums for the cycle proof. Check the polynomial in n0,n1,n2."""
    # At a local cell -1 denotes no change. Values 0..3 name the unique
    # agreeing symbol (2*i+b). 4 means none agrees. A nonzero frequency
    # contributes -1 + n_j [agreement]. Record monomials by bit masks.
    for state in product(range(-1, 5), repeat=3):
        if state == (-1,)*3:
            continue
        vanishes = []
        for i in range(2):
            coefficients = [0]*8
            for active in range(8):
                allowed = 0
                for j, status in enumerate(state):
                    b = (active >> ((j+1) % 3)) & 1
                    if status in (-1, 2*i+b):
                        allowed |= active & (1 << j)
                for term in range(8):
                    if term & allowed == term:
                        coefficients[term] += (-1)**bin(active ^ term).count("1")
            vanishes.append(not any(coefficients))
        require(any(vanishes), "cycle product identity")
        if set(state) <= {-1, 4}:
            require(all(vanishes), "cycle line identity")


def self_test(data):
    count = 0

    def reject(f, *args):
        nonlocal count
        try:
            f(*args)
        except Invalid:
            count += 1
        else:
            raise Invalid(f"corruption accepted in {f.__name__}")

    for s in ('{"a":1,"a":2}', '1e-1', 'Infinity', 'NaN'):
        reject(parse, s)
    for k in (0, 1, 2, 6):
        reject(mols, 2, k)
    for t, n in ((3, 3), (3, 10), (4, 4), (4, 10), (4, 22)):
        reject(mols, t, n)
    for u, s in ((2, 0), (5, 1), (3, 2), (7, 4)):
        reject(imols, u, s)
    for rec in ([1, 0, 'unit', 2], [1, 0, 'delete'], [45, 0, 'unit'],
                [15, 0, 'layer', 3, 1, 5, 0], [45, 0, 'layer', 3, 3, 5, False],
                [63, 21, 'layer', 3, 3, 7, 1], [66, 0, 'switch', 6, 11],
                [77, 0, 'switch', 11, 7], [45, 0, 'multiply', 1, 45],
                [90, 45, 'inflate', 45, 2, 1], [90, 1, 'delete'],
                [45, 0, 'fill', 44, 1], [2, 2, 'weigh', 1, 2, [[1, 2]]]):
        reject(Book().add, rec)
    for encoded in ([[1, 2], [1, 2]], [[2, 3]], [[1, 0]], [[0, 2]], [[2, 2, 1]]):
        reject(slots, 8, 2, 4, encoded)
    reject(incomplete, 6, 3, '- 004350 042352 052051 133441')
    reject(rosin22, ROSIN_R[1:])
    reject(check_oa, [(0, 1)]*4, 2, 2)
    for k, v in (('base', 121), ('cutoff', 1238), ('starts', data['starts'][1:]),
                 ('records', data['records'][1:]), ('extra', 1)):
        reject(replay, dict(data, **{k: v}))
    for tag in ('unit', 'layer', 'switch', 'weigh', 'inflate', 'fill', 'delete', 'scale'):
        bad = deepcopy(data)
        next(row for row in bad['records'] if row[2] == tag)[0] += 1
        reject(replay, bad)
    reject(replay, dict(data, records=[rec for rec in data['records'] if rec[:2] != [LOWER, 0]]))
    bad = deepcopy(data)
    bad['starts'][0][0] = 10
    reject(replay, bad)
    print(f"Rejected {count} targeted corruptions")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?",
                        default=Path(__file__).resolve().parent / "certificate.json")
    parser.add_argument("--self-test", action="store_true", help="also test small corruptions")
    parser.add_argument("--expand", action="store_true",
                        help="also construct and check all 481 complete six-column OAs through 487")
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    print("Input SHA-256", hashlib.sha256(raw).hexdigest())
    data = parse(raw.decode("utf-8"))
    book = replay(data)
    constructive_inputs(book, args.expand)
    print("Rosin: all 15 finite difference lists and all 15 OA(484,6,22,2) projections passed")
    patterns()
    check27()
    check32(*group64())
    check_singletons()
    check_companions()
    for q in sorted(set(book.switches) - {7, 8}):
        field_companion(q)
    print(f"Order 27, 32 and 64 examples checked. Switch inputs {sorted(book.switches)}.")
    print("Record counts", len(book.parents), dict(sorted(book.counts.items())))
    print("Required incomplete pairs", sorted(book.partial))
    for t, c in book.classical.items():
        print(f"C{t} orders", sorted(c))
    print("Weighted records without zero padding", book.unpadded,
          "including", book.no_base, "without an earlier full base")
    top, j = max((x, j) for j, (x, _) in book.starts.items())
    finite = sum(len(range(LOWER+(j-LOWER) % BASE, first, BASE))
                 for j, (first, _) in book.starts.items())
    print(f"{BASE} progressions, max {top} at residue {j}, tail {top-BASE+1}")
    print(f"{finite} finite orders checked below their own starts")
    print(f"Combined coverage n >= {LOWER}")
    if args.self_test:
        self_test(data)
        mutation_sweep(data)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as exc:
        sys.exit(f"FAILED: {exc}")
