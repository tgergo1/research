#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Independent count of the orbits of B_n on the Hamiltonian cycles of Q_n with stabilizer
C8, D4 (order 8) and D8 (order 16), by counting pairs of group elements (README.md).

Usage: dcheck.py n [dcount-binary]       (prints the three orbit numbers)
"""
import itertools
import subprocess
import sys
from fractions import Fraction

n = int(sys.argv[1])
BIN = sys.argv[2] if len(sys.argv) > 2 else "./dcount"
N = 1 << n


def mul(a, b):  # a after b; an element (p, t) maps x to t xor P(x), bit j of x to bit p[j]
    pa, ta = a
    pb, tb = b
    return (tuple(pa[pb[j]] for j in range(n)), ta ^ moveb(pa, tb))


def moveb(p, x):
    y = 0
    for j in range(n):
        if x >> j & 1:
            y |= 1 << p[j]
    return y


def table(g):
    p, t = g
    return [t ^ moveb(p, x) for x in range(N)]


ID = (tuple(range(n)), 0)
ELEMS = [(p, t) for p in itertools.permutations(range(n)) for t in range(N)]


def inv(g):
    p, t = g
    q = [0] * n
    for j in range(n):
        q[p[j]] = j
    q = tuple(q)
    return (q, moveb(q, t))


def power(g, k):
    r = ID
    for _ in range(k):
        r = mul(g, r)
    return r


def sign_type(g):
    p, t = g
    seen, typ = set(), []
    for j in range(n):
        if j in seen:
            continue
        L, s, k = 0, 0, j
        while k not in seen:
            seen.add(k)
            s ^= t >> k & 1
            k = p[k]
            L += 1
        typ.append((L, s))
    return tuple(sorted(typ))


def free(g):
    tb = table(g)
    return all(tb[x] != x for x in range(N))


def order(g):
    k, r = 1, g
    while r != ID:
        r, k = mul(g, r), k + 1
    return k


def dcount(mode, m, tabs):
    data = f"{N} {m} {mode}\n" + "\n".join(" ".join(map(str, tb)) for tb in tabs) + "\n"
    r = subprocess.run([BIN], input=data, capture_output=True, text=True)
    if r.returncode == 2:
        return None  # the group does not act freely
    r.check_returncode()
    return int(r.stdout)


reps = {}
for g in ELEMS:
    reps.setdefault(sign_type(g), g)

S_rot8 = Fraction(0)  # sum over classes of h (order 8) of P8(h)/|C(h)| = A/4 + D/8
S_dih = {4: Fraction(0), 8: Fraction(0)}  # sum of G(h, s)/|C(h)| = B + D (m = 4), D (m = 8)
for st, h in sorted(reps.items()):
    m = order(h)
    if m not in (4, 8) or not all(free(power(h, k)) for k in range(1, m)):
        continue
    hinv = inv(h)
    C, sig = [], []
    for b in ELEMS:
        bh = mul(b, h)
        if bh == mul(h, b):
            C.append(b)
        elif bh == mul(hinv, b) and mul(b, b) == ID:
            sig.append(b)
    if m == 8:
        P = dcount("R", 8, [table(h)])
        S_rot8 += Fraction(P, len(C))
    # orbits of C(h) on the involutions s with s h s = h^-1
    left, tot, jobs = set(sig), 0, 0
    Cinv = [(c, inv(c)) for c in C]
    while left:
        s0 = next(iter(left))
        orb = {mul(mul(c, s0), ci) for c, ci in Cinv}
        left -= orb
        cnt = dcount("D", m, [table(h), table(s0)])
        jobs += 1
        if cnt is None:
            continue
        assert cnt % 2 == 0
        tot += len(orb) * (cnt // 2)
    S_dih[m] += Fraction(tot, len(C))
    name = "".join(f"{L}{'-' if s else '+'}" for L, s in st)
    print(f"# order {m} {name:>16} |C(h)| = {len(C):6} involutions {len(sig):6} "
          f"orbits {jobs:4} weighted G = {tot}", flush=True)

D = S_dih[8]
B = S_dih[4] - D
A = 4 * (S_rot8 - D / 8)
print(f"n = {n}: orbits with stabilizer C8: {A}, D4: {B}, D8: {D}")
assert all(x.denominator == 1 for x in (A, B, D))
