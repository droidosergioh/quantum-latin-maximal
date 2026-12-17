#!/usr/bin/env python3
"""Exact check of the layer vectors, independent of the recurrence.

No floating point. Work with actual differences of cell labels rather than
retesting cells that give the same lists of phase differences.
"""
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def lcm(a, b):
    return (a // gcd(a, b)) * b


def quotient(a, b):
    out = [0]*(len(a) - len(b) + 1)
    for i in reversed(range(len(out))):
        x = out[i] = a[i+len(b)-1]
        if x:
            for j, y in enumerate(b):
                a[i+j] -= x*y
    require(not any(a), "nonexact division")
    return out


@lru_cache(None)
def cyclotomic(n):
    p = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p = quotient(p, cyclotomic(d))
    return p


def classify(n, phases):
    """0 means orthogonal, 1 intermediate, 2 the same ray."""
    x = [0]*n
    for exponent in phases:
        x[exponent % n] += 1
    if sum(c != 0 for c in x) == 1:
        return 2
    phi = cyclotomic(n)
    terms = [(i, c) for i, c in enumerate(phi) if c]
    for i in reversed(range(n-len(phi)+1)):
        lead = x[i+len(phi)-1]
        if lead:
            for j, c in terms:
                x[i+j] -= lead*c
    return int(any(x))


def test(u, v, k, s, slopes, twist=2, verbose=True):
    """The third factor here is prime. All test cases have a field master."""
    require(len(set(slopes)) == 4 and all(0 < a < k for a in slopes), "bad directions")
    require(s != 1 or k in (11, 13), "singleton")
    n = v+s
    factors = range(u)
    slopes_a, slopes_b = slopes[:2], slopes[2:]
    squares = {j*j % k for j in range(1, k)}

    @lru_cache(None)
    def alpha(x, w):
        h = lcm(u, n)
        return classify(h, (a*x*(h//u) + int(a == 2)*w*(h//n) for a in factors))

    @lru_cache(None)
    def beta(side, size, z, y, r, c):
        if not size:
            return 0
        h = lcm(lcm(u, k), size)
        if size == 1:
            j = twist if side else 1
            phases = (int(t == 0)*y*(h//u) +
                      (r*t + j*c*(t if t in squares else 3*t))*(h//k)
                      for t in range(k))
        else:
            slopes_pair = slopes_b if side else slopes_a
            phases = (int(t == 0)*y*(h//u) + b*z*(h//size) +
                      t*(r+slopes_pair[b != 0]*c)*(h//k)
                      for b in range(size) for t in range(k))
        return classify(h, phases)

    def common_size(x, y):
        return 0 if (x < v) != (y < v) else (v if x < v else s)

    # Every pair of symbols except extra-extra occurs exactly once in the
    # middle array. Preserve both global differences and sector information.
    pairs = [(z, w) for z, w in product(range(n), repeat=2) if min(z, w) < v]
    patterns = {(common_size(z, p), common_size(w, q), z-p, w-q)
                for (z, w), (p, q) in product(pairs, repeat=2)}
    count = 0
    for (bz, bw, z, w), x, y, r, c in product(patterns, factors, factors, range(k), range(k)):
        if not (x or y or z or w or r or c):
            continue
        count += 1
        left = min(alpha(x, w), beta(0, bz, z, y, r, c))
        right = min(alpha(y, z), beta(1, bw, w, x, r, c))
        line = ((not x) == (not y) and (not z) == (not w) and (not r or not c))
        if max(left, right) == 2 or (left and right) or (line and (left or right)):
            raise ValueError(("inner products", (u, v, k, s), bz, bw, x, y, z, w,
                              r, c, left, right, line))
    if verbose:
        print((u, v, k, s), "I", (u*v*k, u*s*k), "difference cases", count)
    return count


def main():
    directions = (8, 7, 4, 9)
    rec = json.loads(Path(__file__).with_name("certificate.json").read_text())["records"]
    total = sum(test(u, v, k, s, (8, 18 % k, 4, 9))
                for u, v, k, s in (row[3:] for row in rec if row[2] == "layer" and row[-1] == 1))
    for u, v, k, s in ((3, 3, 5, 0), (3, 3, 7, 0), (4, 4, 5, 2), (3, 5, 7, 2)):
        total += test(u, v, k, s, (1, 2, 3, 4))
    try:
        test(3, 3, 11, 1, directions, twist=1, verbose=False)
    except ValueError as exc:
        require(exc.args[0][0] == "inner products", "unexpected self-test failure")
    else:
        raise ValueError("wrong singleton slopes accepted")
    print("Passed", total, "difference cases and rejected a misaligned singleton.")


if __name__ == "__main__":
    main()
