#!/usr/bin/env python3
"""Independent finite inputs of the paper. All comparisons use integers."""
from itertools import product, combinations


def check(ok, *data):
    if not ok:
        raise ValueError(data)


def generate(seeds, orders):
    def plus(u,v):
        return tuple((x+y) % n for x,y,n in zip(u,v,orders))
    span = {tuple(0 for n in orders)}
    while True:
        old = len(span)
        span |= {plus(x,y) for x in span for y in seeds}
        if old == len(span):
            return span


def order64():
    # Lv, Zhang and Cao, equation (4.1) and Lemma 4.3.
    A = [tuple(map(int,t)) for t in "0000 0001 0100 0301 1000 1110 3001 3311".split()]
    B = [tuple(map(int,t)) for t in "0000 0010 1200 1311 2110 2300 3101 3210".split()]
    g = (4,4,2,2)
    def T(a):
        x,y,z,w = a
        return (2*x%4,2*y%4,z^w,z^w)
    def sum_in_G(a,b):
        return tuple((s+t)%v for s,t,v in zip(a,b,g))
    for j,S in enumerate((A,B)):
        check(len(generate(S,g))==64 and S[0]==(0,0,0,0))
        data={(x%2,y%2,z^w):(x,y) for x,y,z,w in S}
        check(len(data)==8)
        for p,q in product(range(2),repeat=2):
            check((data[p,q,1][j]-data[p,q,0][j])%4==2*(p,q)[j])
    check(all(T(T(a))==(0,0,0,0) for a in product(*map(range,g))))
    for X,Y in [(A,B), (A,list(map(T,B))), (list(map(T,A)),B)]:
        check(len({sum_in_G(x,y) for x in X for y in Y})==64)
    print("Order 64 and inner lists of order 32 passed. Three sum maps, 64 images each.")


def order22():
    # Derived from C. D. Rosin, arXiv:2611.16299, section 8.1. We changed
    # column order to (6,4,5,3,1,2), negated finite entries and normalized
    # each starting row at its first coordinate. The extra symbol is 21.
    rows = [[0,4,3,4,21,4],[0,21,0,10,14,13],[0,5,18,13,8,2],[0,8,12,18,3,20],[0,3,14,6,17,10],[0,11,4,8,11,1],[0,19,8,7,5,15],[0,9,6,3,15,18],[0,12,15,11,20,17],[0,1,17,5,18,16],[0,13,11,9,10,5]]
    def T(r):
        return [v if v == 21 else 16*v%21 for v in (r[2],r[0],r[1],r[5],r[3],r[4])]
    base = [b for a in rows[:6] for b in (a,T(a),T(T(a)))] + rows[6:]
    words = [tuple(v if v == 21 else (v+t)%21 for v in a)
             for a in base for t in range(21)] + [(21,)*6]
    check(len(words)==484)
    for i,j in combinations(range(6),2):
        check({(w[i],w[j]) for w in words} == set(product(range(22),repeat=2)))
    print("Order 22 passed. Four classical squares, 484 words, 15 bijections.")


def formal_cycle():
    # Multiaffine identities checked at two distinct values per variable.
    def trace(status,r,sizes):
        A,B,C,D=1,0,0,1
        for t,n in zip(status,sizes):
            x=n*int(t in (-1,2*r))-1
            y=n*int(t in (-1,2*r+1))-1
            A,B,C,D=A+B*x,A+B*y,C+D*x,C+D*y
        return A+D
    for status in product(range(-1,5),repeat=3):
        if status==(-1,-1,-1):
            continue
        zero=[r for r in range(2) if all(trace(status,r,s)==0
              for s in product((5,7),repeat=3))]
        check(zero, status)
        if all(t in (-1,4) for t in status):
            check(len(zero)==2)
    print("All 215 nontrivial equality patterns of the three-factor argument passed.")


if __name__ == "__main__":
    order64()
    order22()
    formal_cycle()
