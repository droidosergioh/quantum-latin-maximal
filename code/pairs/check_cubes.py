#!/usr/bin/env python3
"""Check the all-directions construction at finite orders, without numeric phases.

For residue triples we check the final formula and the sets of symbols.
For small fields we evaluate the trace on every nonzero line difference,
and check every pair of local directions. This checks examples. The
general proof of the proposition is in the paper.
"""
from itertools import product, combinations


def check(ok, where):
    if not ok:
        raise ValueError(where)


def triples(n):
    """n=q-1. Odd n is used only if n=3 modulo 4."""
    m = n//2
    eta = m if n % 2 == 0 else 0
    if m % 2 == 1:
        h = m//2
        for i in range(m):
            b = (i+h) % m
            yield ((2*i+eta-1-6*h) % n, 2*b, 2*(3*h-i-b)), 1
        return

    check(n % 4 == 0 and n >= 8, n)
    k = n//4
    rows = [(i, (i+s) % k, (-2*i-s) % k) for i in range(k) for s in (0, 1)]
    # An occurrence (v, j) is joined to the other occurrence of its symbol.
    edges = {(j, x): [] for j in range(3) for x in range(k)}
    for v, row in enumerate(rows):
        for j, x in enumerate(row):
            edges[j, x].append(v)
    check(all(len(e) == 2 for e in edges.values()), 'not two occurrences')
    # Choose the column offsets by testing the four pairs at the first row.
    for a, b in product((0, 1), repeat=2):
        def initial(v, j):
            x = rows[v][j]
            return x + k*({(0, 0): a, (1, 0): b}.get((j, x), 0))
        y = [[initial(v, j) for j in range(3)] for v in range(m)]
        if sum(sum(row)//(2*k) for row in y) % 2 == 3*k % 2:
            break
    else:
        raise ValueError('no parity choice')
    # Initially put the higher offset at the later occurrence.
    for (j, _), (_, v) in edges.items():
        y[v][j] += 2*k
    # In integer row order, columns 0 and 1 already give a spanning path.
    for v in range(m-1):
        j = v % 2
        check(rows[v][j] == rows[v+1][j], 'no path edge')
        if sum(y[v]) % n not in (0, k):
            for z in (v, v+1):
                y[z][j] = (y[z][j] + 2*k) % n
    for row in y:
        check(sum(row) % n in (k, 0), 'residual parity')
        if sum(row) % n == k:
            yield tuple(row), k
        else:
            yield tuple((z+k) % n for z in row), -k


def verify(n):
    a = list(triples(n))
    check(len(a) == n//2, (n, 'row count'))
    eta = n//2 if n % 2 == 0 else 0
    for row, d in a:
        check(d % n and (sum(row)+d) % n == eta, (n, 'row sum'))
    for j in range(3):
        check(len({(v[j]+e) % n for v, d in a for e in (0, d)}) == 2*len(a),
              (n, 'collision', j))
    return a


def operations(q):
    """Return addition, multiplication and a generator, tested exactly."""
    if q in (4, 8, 16):
        poly = {4: 0b111, 8: 0b1011, 16: 0b10011}[q]

        def add(a, b):
            return a ^ b

        def mul(a, b):
            z = 0
            while b:
                if b & 1:
                    z ^= a
                b >>= 1
                a <<= 1
                if a & q:
                    a ^= poly
            return z
    elif q == 9:
        def add(a, b):
            return ((a % 3 + b % 3) % 3) + 3*((a//3 + b//3) % 3)

        def mul(a, b):
            return (a*b - (a//3)*(b//3)) % 3 + \
                   3*((a*(b//3)+b*(a//3)) % 3)
    else:
        def add(a, b):
            return (a+b) % q

        def mul(a, b):
            return (a*b) % q
    for a in range(q):
        check(len({add(a, b) for b in range(q)}) == q, 'translations')
        if a:
            check(len({mul(a, b) for b in range(q)}) == q, 'multipliers')
        for b, c in product(range(q), repeat=2):
            check(mul(a, add(b, c)) == add(mul(a, b), mul(a, c)), 'distributivity')
            check(mul(mul(a, b), c) == mul(a, mul(b, c)), 'associativity')
            check(add(add(a, b), c) == add(a, add(b, c)), 'addition')
    for g in range(1, q):
        powers = [1]
        for _ in range(q-2):
            powers.append(mul(powers[-1], g))
        if set(powers) == set(range(1, q)):
            return add, mul, powers
    raise ValueError('no generator')


def trace_value(z):
    # The sum on the eight zero/nonzero patterns, with the three entry
    # pairs written in the order (zero symbol, one symbol).
    return sum(a[i]*b[j]*c[k]
               for k, i, j in product(range(2), repeat=3)
               for a, b, c in [(z[0][k], z[1][i], z[2][j])])


def field(q):
    add, mul, powers = operations(q)
    n = q-1
    slopes = [[((1, 0), (0, 1))]*3]
    for v, d in verify(n):
        slopes.append([((1, powers[(a+d) % n]), (1, powers[a])) for a in v])
    check(len(slopes) == (q+1)//2, 'family size')
    for j in range(3):
        # Distinct projective directions imply independence for each pair.
        directions = [p for f in slopes for p in f[j]]
        for (a, b), (c, d) in combinations(directions, 2):
            check(mul(a, d) != mul(b, c), 'two directions coincide')
    scales = [1, 2, 3]
    # The two coordinates carrying the same variable give q^2 distinct pairs.
    for j in range(3):
        check(len({(add(x, mul(scales[j], y)), add(x, mul(scales[(j+1) % 3], y)))
                   for x, y in product(range(q), repeat=2)}) == q*q, 'cell labeling')
    total = 0
    for v in product(range(q), repeat=3):
        if not any(v):
            continue
        for scale in ([1, 1, 1], scales):
            for f in slopes:
                matrices = []
                for j in range(3):
                    high = []
                    for a, b in f[j]:
                        h = mul(scale[j], add(mul(a, v[j]), mul(b, v[j-1])))
                        high.append(q*(h == 0)-1)
                    matrices.append(((1, 1), tuple(high)))
                check(not trace_value(matrices), (q, v, f))
                total += 1
    print(f'q={q:2}   order {q**3:5}   {len(slopes):2} outputs   {total} line comparisons')


def main():
    moduli = [n for n in range(3, 1025)
              if (n % 2 == 0 and n != 4) or n % 4 == 3]
    for n in moduli:
        verify(n)
    print(f'Residue arrangements for {len(moduli)} moduli passed.')
    for q in (4, 7, 8, 9, 11, 13, 16, 17):
        field(q)
    print('PASS   cube examples')


if __name__ == '__main__':
    main()
