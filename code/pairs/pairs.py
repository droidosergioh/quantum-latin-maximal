#!/usr/bin/env python3
"""Exact tests of the finite constructions. Python 3.9+, standard library only.

A stored vector is (block, tuple of phase exponents). Each of the m coordinates
in that block has magnitude 1/sqrt(m), all remaining coordinates are zero.
The implicit root of unity has order 3 for n=27, and 12 for n=32.
"""
from itertools import combinations, product
from math import comb


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def mix(v):
    return tuple(((x+y) % 3, (x-y) % 3) for x, y in v)


def points27():
    for t in product(range(3), repeat=3):
        yield tuple((0, x) if t[(i+1) % 3] else (x, 0)
                    for i, x in enumerate(t))


def indices27():
    for t in product(range(3), repeat=3):
        yield tuple((t[i], -t[i-1] % 3) for i in range(3))


def grid27():
    a, r = list(points27()), list(indices27())
    b, c = list(map(mix, a)), list(map(mix, r))

    def add(u, v):
        return tuple(((x+s) % 3, (y+t) % 3)
                     for (x, y), (s, t) in zip(u, v))

    def dot(u, v):
        return sum(x*s+y*t for (x, y), (s, t) in zip(u, v)) % 3

    def vector(h, points):
        return 0, tuple(dot(h, z) for z in points)

    require(len({add(x, y) for x in a for y in b}) == 729, "point tiling")
    require(len({add(x, y) for x in r for y in c}) == 729, "dual indexing")
    for x, y in product(r, c):
        h = add(x, y)
        yield vector(h, a), vector(h, b)


# The two sets of eight points are from Lv, Zhang & Cao, Eq. (4.1).
A = "0000 0001 0100 0301 1000 1110 3001 3311".split()
B = "0000 0010 1200 1311 2110 2300 3101 3210".split()


def grid32():
    # Build in parameter order, then explicitly invert the placement map.
    placed = {}
    for bits in product(range(2), repeat=10):
        r, s, t, u1, u2, b, c, g, h, d = bits
        row = (r, s, t, u1, u2)
        col = (r ^ b, s ^ c, t ^ g, g ^ h, d ^ b ^ c)

        def vector(points, block, ell, m, swap):
            phases = []
            for code in points:
                x, y, z, w = map(int, code)
                p, q, u = x % 2, y % 2, z ^ w
                P, Q = (q, p) if swap else (p, q)
                e = 3*(r*x+s*y) + 6*(t*z+u1*p+u2*q+d*u)
                e += 4*(ell*u+m*P) + 6*(ell*P+m*(Q+u*P))
                phases.append(e % 12)
            return block, tuple(phases)

        require((row, col) not in placed, "duplicate address")
        placed[row, col] = (vector(A, 2*g+c, h, b, False),
                            vector(B, 2*h+b, g, c, True))
    for k in sorted(placed):
        yield placed[k]


def orthogonal(v, w, order):
    if v[0] != w[0]:
        return True
    hist = [0]*order
    for x, y in zip(v[1], w[1]):
        hist[(x-y) % order] += 1
    if order == 3:
        # The minimal polynomial is 1 + X + X^2.
        return hist[0] == hist[1] == hist[2]
    require(order == 12, "unsupported cyclotomic order")
    # X^6 = -1, then X^4 = X^2 - 1 and X^5 = X^3 - X.
    a, b, c, d, e, f = (hist[i]-hist[i+6] for i in range(6))
    return (a-e, b-f, c+e, d+f) == (0, 0, 0, 0)


def verify_grid(n, order, cells):
    def ray(v):
        b, e = v
        require(b >= 0 and n % len(e) == 0 and b < n//len(e), "block")
        require(all(0 <= x < order for x in e), "exponent")
        return b, tuple((x-e[0]) % order for x in e)

    require(len(cells) == n*n, "wrong cell count")
    for k in range(2):
        require(len({len(x[k][1]) for x in cells}) == 1, "block size varies")
        require(len({ray(x[k]) for x in cells}) == n*n, ("repeated ray", k))
    rows = cols = pairs = double = 0
    for i, j in combinations(range(n*n), 2):
        a = orthogonal(cells[i][0], cells[j][0], order)
        b = orthogonal(cells[i][1], cells[j][1], order)
        require(a or b, ("product failure", n, i, j))
        same_row, same_col = i//n == j//n, i % n == j % n
        if same_row or same_col:
            require(a and b, ("line failure", n, i, j))
        rows += same_row
        cols += same_col
        pairs += 1
        double += a and b
    require(rows == cols == n*comb(n, 2) and pairs == comb(n*n, 2), "coverage")
    print(f"n={n}: {n*n} rays per square, {rows} row and {cols} column pairs,"
          f" {pairs} product pairs, {double} orthogonal in both")


def test_cubes(p):
    # Test the general three-coordinate construction by a second method.
    # A nonzero difference vector occurring in two point sets would be fatal.
    x = list(product(range(p), repeat=3))
    differences = set()
    for a in range(1, p, 2):
        points = [v + tuple(t*(a+bool(v[(i+1) % 3])) % p
                            for i, t in enumerate(v)) for v in x]
        require(len({v[3:] for v in points}) == p**3, "second projection")
        current = {tuple((s-t) % p for s, t in zip(u, v))
                   for u in points for v in points if u != v}
        require(current.isdisjoint(differences), "nonzero common difference")
        differences.update(current)
    print(f"n={p**3}: {(p-1)//2} point sets, all difference tests passed")


if __name__ == "__main__":
    verify_grid(27, 3, list(grid27()))
    verify_grid(32, 12, list(grid32()))
    for prime in (5, 7):
        test_cubes(prime)
