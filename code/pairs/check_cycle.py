#!/usr/bin/env python3
"""Exact illustrations of the appendix on the minimum for the three-factor formula.

Each tested inner product is computed directly in a cyclotomic ring. Entries
depend only on the word difference, so one table covers every pair of words.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, lcm, prod

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked.")

I = range(3)
BITS = (0, 1)


def divmod_monic(a, b):
    """Polynomial division, constant coefficient first, all over Z."""
    assert b[-1] == 1
    a = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for j in reversed(range(len(q))):
        q[j] = a[j + len(b) - 1]
        for k, v in enumerate(b):
            a[j + k] -= q[j] * v
    return q, a[:len(b) - 1]


@lru_cache(None)
def cyclotomic(n):
    f = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            f, rem = divmod_monic(f, cyclotomic(d))
            assert not any(rem)
    return tuple(f)


def raw_inner(n, delta):
    """Unnormalized sum of phase ratios from the coordinates themselves."""
    order = lcm(*n)
    hist = [0] * order
    for t in product(*(range(d) for d in n)):
        exponent = sum(t[j] * delta[2*j + (t[(j+1) % 3] != 0)] * (order // n[j])
                       for j in I)
        hist[exponent % order] += 1
    _, val = divmod_monic(hist, cyclotomic(order))
    assert not any(val[1:])
    return val[0]


def formula(n, delta):
    a = [n[j] * (delta[2*j+1] == 0) for j in I]
    d = [n[j] * (delta[2*j] == 0) for j in I]
    return prod(a) + sum((d[j] - a[j])*a[j-1] for j in I)


def binary(m, k, delta):
    p, r, q, s, u, v = delta
    e, f = 1 - 2*p, 1 - 2*r
    b, B, c, C = q == 0, s == 0, u == 0, v == 0
    return m*(1+f)*(b-B) + m*k*B*(c+f*C) + k*C*(e-f)


def inner_checks():
    small = {n for n in product(range(2, 7), repeat=3) if prod(n) < 27}
    assert len(small) == 22
    # Include every solution of (m-2)(k-2)=4 as well as the sharp example.
    extra = {(2, m, 3) for m in (5, 6, 7)} | {
        (2, 3, 5), (2, 3, 6), (2, 4, 4), (2, 2, 7), (3, 3, 3)
    }
    counts = [0, 0]
    table = {}
    for n in sorted(small | extra):
        alphabets = [range(d) for d in n for _ in BITS]
        table[n] = {}
        for delta in product(*alphabets):
            F = raw_inner(n, delta)
            assert F == formula(n, delta)
            assert abs(F) < prod(n) if any(delta) else F == prod(n)
            if n[0] == 2:
                _, m, k = n
                assert binary(m, k, delta) == F
                p, r, q, s, u, v = delta
                if k >= 3 and s == u == 0:
                    if r == 0:
                        assert F > 0
                    else:
                        assert (F == 0) == (p == 1 and v == 0)
                if m >= 3 and k >= 3:
                    if p == v == 0:
                        if r == s == 0:
                            assert F >= m*(k-2)
                        if r == 1:
                            assert F != 0
                    if r == s == 0 and u != 0 and F == 0:
                        assert (q == 0 and v != 0) or (
                            q != 0 and v == 0 and p == 1 and (m-2)*(k-2) == 4)
                    if r == 0 and s != 0 and F == 0:
                        if v != 0:
                            assert q != 0
                        elif q != 0:
                            assert p == 0
                    # For W, the only other case is settled by complementary V spaces.
                    if r == 0 and (s == 0) != (q == 0) and F == 0:
                        assert v == 0 and p == 1
                if n in small and k >= 3 and r == s == 0 and q != 0:
                    assert F != 0  # Five values in the original note.
            counts[int(n in extra)] += 1
            table[n][delta] = F
    # The common-complement calculation in the original order-24 proof.
    F = table[2, 4, 3]
    for s, expected in [(0, {-2, 6, 10, 18}), (1, {-6, 2})]:
        assert {F[1, 0, q, s, u, 0] for q, u in product(range(4), I)} == expected
    print(f"Direct cyclotomic sums match for all {len(small)} ordered triples below 27 "
          f"({counts[0]} differences) and {len(extra)} further triples ({counts[1]} differences).")
    return table


def binary_lines(values):
    def bits(x):
        return tuple((x >> i) & 1 for i in range(6))

    def quad(x):
        p, r, q, s, u, v = bits(x)
        return ((1+r)*(s+q) + (1+s)*(u+v) + (1+v)*(r+p)) % 2

    F = [values[bits(x)] for x in range(64)]
    assert all(f % 4 == 0 and (f//4) % 2 == quad(x) for x, f in enumerate(F))
    assert [x for x in range(64)
            if all(quad(x ^ y) == quad(x) ^ quad(y) for y in range(64))] == [0]

    # All lines through zero, without assuming closure under addition.
    def grow(L, options):
        if len(L) == 8:
            yield frozenset(L)
        elif len(L) + len(options) >= 8:
            for i, t in enumerate(options):
                yield from grow(L + [t], [z for z in options[i+1:] if F[t ^ z] == 0])

    lines = list(grow([0], [x for x in range(1, 64) if F[x] == 0]))
    assert len(lines) == 30
    assert all(x ^ y in L for L in lines for x, y in product(L, repeat=2))
    n = 0
    for A, B in combinations(lines, 2):
        if A & B == {0}:
            n += 1
            assert not any(A & L == B & L == {0} for L in lines)
            for x, y in combinations(A - {0}, 2):
                assert sum(F[x ^ z] == F[y ^ z] == 0 for z in B - {0}) == 1
    assert n == 120
    print(f"Order 8 has {len(lines)} lines through zero, {n} complementary pairs, "
          "and no mutually complementary triple.")


def repeated_words(values):
    def T(y):
        a, b, c = y
        return (b, c, a ^ b)

    def add(x, y):
        return tuple(a ^ b for a, b in zip(x, y))

    def word(z):
        return tuple(a for a in z for _ in BITS)

    V = list(product(BITS, repeat=3))
    grid = {(x, y): (word(add(x, y)), add(x, T(y))) for x, y in product(V, repeat=2)}
    assert len({h for h, z in grid.values()}) == 8
    for (x, y), (a, b) in combinations(grid, 2):
        h, z = grid[x, y]
        g, w = grid[a, b]
        F = values[add(h, g)]
        assert F == 0 or z != w
        if x == a or y == b:
            assert F == 0 and z != w
    print("Allowing repeated words gives an orthogonal pair at order 8 with eight model rays.")


def line_slices(table):
    # Three entries for fixed r,s on a line, with distinct u. Translations
    # set the first p,q,v to zero. Test all other p,q,v choices directly.
    cases = 0
    exceptional = []
    for (n, m, k), F in table.items():
        if n != 2 or min(m, k) < 3:
            continue
        options = list(product(BITS, range(m), range(k)))

        def compatible(x, y):
            p, q, v = x
            a, b, w = y
            # The u values differ, so any nonzero u difference gives the same sum.
            return F[p ^ a, 0, (q-b) % m, 0, 1, (v-w) % k] == 0

        admissible = 0
        for a, b in product(options, repeat=2):
            T = [(0, 0, 0), a, b]
            if all(compatible(x, y) for x, y in combinations(T, 2)):
                assert {q for p, q, v in T} == {0}
                assert len({v for p, q, v in T}) == 3
                admissible += 1
        assert admissible == 4*(k-1)*(k-2)
        if F[1, 0, 1, 0, 1, 0] == 0:
            exceptional.append((m, k))
        cases += 1
    assert exceptional == [(3, 6), (4, 4), (6, 3)]
    print(f"All normalized fixed-r,s triples force constant q and distinct v for {cases} "
          f"factor choices, including the extra pairwise zeros at {exceptional}.")


def bit_patterns():
    # k=3. Each pair of bits realizes all four values and determines the third.
    profiles = list(product(BITS, repeat=3))
    patterns = [T for T in combinations(profiles, 4)
                if all(len({(t[i], t[j]) for t in T}) == 4 for i, j in combinations(I, 2))]
    assert len(patterns) == 2
    for T in patterns:
        assert len({sum(t) % 2 for t in T}) == 1
        for r, c in combinations(T, 2):
            (v,) = [i for i in I if r[i] == c[i]]
            assert {t for t in T if t[v] == r[v]} == {r, c}
        for m in (3, 4):
            N = 6*m
            # Count rows or columns of each pattern under balanced marginals.
            solutions = []
            for a, b, c in product(range(N//2+1), repeat=3):
                counts = (a, b, c, N-a-b-c)
                if min(counts) >= 0 and all(sum(d*t[i] for d, t in zip(counts, T)) == N//2
                                            for i in I):
                    solutions.append(counts)
            assert solutions == ([(N//4,)*4] if N % 4 == 0 else [])
            for counts in solutions:
                required = sum((N-2*d)*m for d in counts)
                capacity = sum(d*d for d in counts)
                assert required > capacity
    print("Last factor 3 has two possible pattern sets. Balance fails at 18, "
          "and the projection count at 24 needs 192 units in 144 cells.")


def sign(perm):
    return (-1) ** sum(perm[i] > perm[j] for i, j in combinations(I, 2))


def matching_checks():
    # m=3. Test every pair of the 6! matchings using the exact cross-edge rule.
    perms = sorted(permutations(I), key=lambda x: -sign(x))
    J = range(6)
    agree = [[{i for i in I if s[i] == t[i]} for t in perms] for s in perms]
    for i, j in product(J, repeat=2):
        if (i < 3) != (j < 3):
            (s,) = agree[i][j]
            assert {t for t in J if s in agree[i][t]} == {i, j}
        else:
            assert bool(agree[i][j]) == (i == j)
        for s in I:
            H = s in agree[i][j]
            assert (i == j) == (H and (i < 3) == (j < 3))
            assert (i == j)*(1 if i < 3 else -1) == H*((i < 3)+(j < 3)-1)
    vertices = list(permutations(J))
    assert len(vertices) == 720
    adj = [set() for f in vertices]
    for i, j in combinations(range(len(vertices)), 2):
        f, g = vertices[i], vertices[j]
        if all(agree[a][b] != agree[f[a]][g[b]] for a in J for b in J):
            adj[i].add(j)
            adj[j].add(i)
            assert sum(t < 3 for t in f[:3] + g[:3]) == 3
    pairs = sum(len(A) for A in adj)
    assert pairs == 3132
    assert all(not A.intersection(adj[j]) for A in adj for j in A)
    print(f"Middle factor 3 has {len(vertices)} matchings, {pairs} ordered compatible "
          "pairs and no compatible triple.")


def sharpness(values):
    def J(h):
        return tuple((h[2*i] + s*h[2*i+1]) % 3 for i in I for s in (1, -1))

    def D(x):
        return tuple(a for j in I for a in (x[j], -x[j-1] % 3))

    def strings(h):
        return tuple(''.join(str(int(h[2*j+b] == 0)) for j in I) for b in (1, 0))

    def rotate(x, i):
        return x[i:] + x[:i]

    vectors = list(product(I, repeat=3))
    table = {(s, 0, 0): ("101", "011", "001", "001") for s in (1, 2)}
    for s in (1, 2):
        table[s, s, s] = ("000", "000", "000", "111")
        table[3-s, s, s] = ("000", "000", "110", "001")
        table[s, s, 0] = ("100", "001", "000", "010")
        table[s, 3-s, 0] = ("100", "001", "010", "000")
    assert {rotate(x, i) for x in table for i in I} == set(vectors[1:])
    for x, expected in table.items():
        obtained = strings(D(x)) + strings(J(D(x)))
        assert obtained == expected

    grid = [tuple((a+b) % 3 for a, b in zip(D(x), J(D(y))))
            for x, y in product(vectors, repeat=2)]
    assert set(grid) == set(values) == set(map(J, grid)) and len(grid) == 729
    pairs = lines = 0
    for i, j in combinations(range(729), 2):
        delta = tuple((a-b) % 3 for a, b in zip(grid[i], grid[j]))
        f, g = values[delta], values[J(delta)]
        assert f*g == 0
        pairs += 1
        if i // 27 == j // 27 or i % 27 == j % 27:
            assert f == g == 0
            lines += 1
    assert (pairs, lines) == (comb(729, 2), 54*comb(27, 2))
    print(f"Order 27 has 729 rays per square. All {pairs} product pairs and {lines} line pairs pass.")


if __name__ == "__main__":
    data = inner_checks()
    binary_lines(data[2, 2, 2])
    repeated_words(data[2, 2, 2])
    line_slices(data)
    bit_patterns()
    matching_checks()
    sharpness(data[3, 3, 3])
