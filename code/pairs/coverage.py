#!/usr/bin/env python3
"""Independent finite arithmetic for n >= 1239, conditional on the stated lemmas.

Uses neither the JSON nor the search code. Classical premises have their own
constructive checks in check_alt.py. Here a set contains the orders already proved.
"""
from collections import defaultdict

# The only first factors needed by the asymmetric switch have order 7 or 8.
P = {11, 13, 17, 19, 23, 29, 41}
full = {1} | {a*b for a in P | {7, 8} for b in P}
weights = defaultdict(set)
holes = [(3, 1), (4, 1), (4, 2), (5, 2), (6, 2), (6, 3), (7, 2),
         (7, 3), (8, 2), (9, 2), (10, 3), (11, 5), (13, 2), (13, 3),
         (13, 5), (13, 6)]

# Complete and incomplete instances of the new lemma.
for k in range(5, 68):
    if k in (6, 10, 22):
        continue
    for u in range(3, 4094//(3*k)+1):
        if u == 6:
            continue
        a = u*k
        full.update(a*v for v in range(3, 4094//a+1) if v != 6)
        for v, s in holes:
            if a*v <= 364 and (s != 1 or k in (11, 13)):
                weights[a*v].add(a*s)

for m in range(2, 365):
    if m+1 in full:
        weights[m].add(1)
for m, k in [(44, 3), (44, 5), (44, 7), (80, 4), (98, 3)]:
    if 1 in weights[m]:
        weights[m*k].add(k)
if 45 in full:
    weights[135].add(45)  # Inflate the incomplete pair (3,1).
if {1, 40} <= weights[80]:
    weights[320].add(82)  # Four slots with 1,1,40,40.

# Sum exactly k slots. A zero is available only at a complete base.
choices = []
for m in range(80, 365):
    D = weights[m] | ({0} if m in full else set())
    H = {0}
    for k in range(1, 4094//m+1):
        H = {h+d for h in H for d in D}
        if k >= 4 and k not in (6, 10):
            choices.append((m*k, H))
for _ in range(2):
    full |= {a+h for a, H in choices for h in H & full if a+h <= 4094}

# For each residue, check a start and all smaller required orders directly.
if 120 not in full:
    raise ValueError("no padding at 120")
starts = [None]*120
H = {0}
for k in range(1, 36):
    H = {h+d for h in H for d in weights[120] | {0}}
    if k >= 11:
        for h in H & (full | {0}):
            j = h % 120
            if starts[j] is None or 120*k+h < starts[j]:
                starts[j] = 120*k+h
for j, start in enumerate(starts):
    if start is None or start > 4214:
        raise ValueError(("missing progression", j))
    for n in range(1239+(j-1239) % 120, start, 120):
        if n not in full:
            raise ValueError(("uncovered order", n))
print("All n >= 1239. Largest start", max(starts), "tail", max(starts)-119)
