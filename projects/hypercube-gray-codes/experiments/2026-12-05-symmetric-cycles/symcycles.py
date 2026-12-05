#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Hamiltonian cycles of the n-cube with large symmetry groups.

Let a(n) be the number of (undirected) Hamiltonian cycles of Q_n and B_n = Aut(Q_n), of
order 2^n n!. The stabiliser in B_n of a Hamiltonian cycle C acts faithfully on C, so it is
a subgroup of the dihedral group of the 2^n-gon, of order 2^s(C). Hence

    a(n) = odd(|B_n|) * sum over orbits O of 2^(v - s(O)),   v = v_2(|B_n|).

A rotation subgroup is cyclic and acts freely on the vertices, so its order is at most the
largest order 2^r of an element of B_n of 2-power order that acts freely; hence s <= r + 1.

This program finds every Hamiltonian cycle whose stabiliser has order >= 8 and counts the
orbits with s = 3 and s = 4 by the mass formula

    #orbits with rotation part conjugate to H and s(C) = t
        = #{C : rot(C) = H, s(C) = t} * 2^t / |N(H)|.

Usage: symcycles.py n
"""
import sys
import itertools
from math import factorial

n = int(sys.argv[1])
N = 1 << n


# --- the group B_n: x -> t XOR P(x), P a permutation of the coordinates -------------------
def apply(g, x):
    p, t = g
    y = t
    j = 0
    while x:
        if x & 1:
            y ^= 1 << p[j]
        x >>= 1
        j += 1
    return y


def compose(g1, g2):  # g1 o g2
    p1, t1 = g1
    p2, t2 = g2
    return (tuple(p1[p2[j]] for j in range(n)), apply((p1, 0), t2) ^ t1)


def inverse(g):
    p, t = g
    q = [0] * n
    for j in range(n):
        q[p[j]] = j
    q = tuple(q)
    return (q, apply((q, 0), t))


IDENT = (tuple(range(n)), 0)


def power(g, k):
    r = IDENT
    for _ in range(k):
        r = compose(g, r)
    return r


def order(g):
    k, r = 1, g
    while r != IDENT:
        r = compose(g, r)
        k += 1
    return k


def signed_type(g):
    p, t = g
    seen = [False] * n
    typ = []
    for j in range(n):
        if not seen[j]:
            L, s, k = 0, 0, j
            while not seen[k]:
                seen[k] = True
                s ^= (t >> p[k]) & 1
                k = p[k]
                L += 1
            typ.append((L, s))
    return tuple(sorted(typ))


def all_elements():
    for p in itertools.permutations(range(n)):
        for t in range(N):
            yield (p, t)


def perm_table(g):
    return [apply(g, x) for x in range(N)]


def is_free(g, k):
    """the cyclic group <g> of order k acts freely on the vertices"""
    r = g
    for _ in range(1, k):
        tab = perm_table(r)
        if any(tab[x] == x for x in range(N)):
            return False
        r = compose(g, r)
    return True


# --- adjacency ---------------------------------------------------------------------------
NB = [[x ^ (1 << j) for j in range(n)] for x in range(N)]


def adjacent(x, y):
    d = x ^ y
    return d != 0 and d & (d - 1) == 0


# --- stabiliser of a cycle given as a vertex sequence --------------------------------------
def stabiliser(c):
    """list of (eps, t) such that c_i -> c_(eps*i+t) is induced by an automorphism"""
    pos = [0] * N
    for i, x in enumerate(c):
        pos[x] = i
    res = []
    for eps in (1, -1):
        for t in range(N):
            img = lambda x: c[(eps * pos[x] + t) % N]
            t0 = img(0)
            p = []
            ok = True
            for j in range(n):
                d = img(1 << j) ^ t0
                if d == 0 or d & (d - 1):
                    ok = False
                    break
                p.append(d.bit_length() - 1)
            if not ok or len(set(p)) != n:
                continue
            g = (tuple(p), t0)
            if all(apply(g, c[i]) == c[(eps * i + t) % N] for i in range(N)):
                res.append((eps, t))
    return res


def edgeset(c):
    return frozenset((min(c[i], c[(i + 1) % N]), max(c[i], c[(i + 1) % N])) for i in range(N))


# --- search 1: cycles on which <h> (order k, free) acts by rotations ------------------------
def rotation_cycles(h, k):
    """all cycles C (as vertex sequences from 0) such that h shifts C by N/k steps forward
    in one of its two directions"""
    L = N // k
    tab = perm_table(h)
    orb = [-1] * N
    nid = 0
    for x in range(N):
        if orb[x] < 0:
            y = x
            while orb[y] < 0:
                orb[y] = nid
                y = tab[y]
            nid += 1
    used = [False] * nid
    path = [0]
    used[orb[0]] = True
    target = tab[0]
    out = []

    def dfs():
        x = path[-1]
        if len(path) == L:
            if adjacent(x, target):
                seg = list(path)
                cyc = list(seg)
                g = seg
                for _ in range(k - 1):
                    g = [tab[y] for y in g]
                    cyc.extend(g)
                out.append(cyc)
            return
        for y in NB[x]:
            o = orb[y]
            if not used[o]:
                used[o] = True
                path.append(y)
                dfs()
                path.pop()
                used[o] = False

    dfs()
    return out


# --- search 2: cycles invariant under <h, sigma>, h rotation by N/4, sigma a reflection ----
def dihedral4_cycles(h, sigma):
    Q = N // 4
    M = Q // 2
    th = perm_table(h)
    ts = perm_table(sigma)
    ths = [th[ts[x]] for x in range(N)]  # h o sigma
    # orbits of D = <h, sigma>
    orb = [-1] * N
    osize = []
    nid = 0
    for x in range(N):
        if orb[x] < 0:
            stack = [x]
            orb[x] = nid
            cnt = 0
            while stack:
                y = stack.pop()
                cnt += 1
                for z in (th[y], ts[y]):
                    if orb[z] < 0:
                        orb[z] = nid
                        stack.append(z)
            osize.append(cnt)
            nid += 1
    found = []
    used = [False] * nid

    def build(fund):
        # fund = c_(-M+...)... fundamental domain of length Q for h, in cycle order
        cyc = list(fund)
        g = fund
        for _ in range(3):
            g = [th[y] for y in g]
            cyc.extend(g)
        return cyc

    # vertex type: c_0 in Fix(sigma), c_M in Fix(h sigma), c_1..c_(M-1) in free orbits
    starts = [x for x in range(N) if ts[x] == x]
    path = []

    def dfs_v():
        x = path[-1]
        if len(path) == M:  # have c_0..c_(M-1); choose c_M
            for y in NB[x]:
                if ths[y] == y and not used[orb[y]]:
                    seg = path + [y]  # c_0..c_M
                    left = [ts[seg[i]] for i in range(M, 0, -1)]  # c_-M..c_-1
                    fund = left + seg[:M]  # c_-M..c_(M-1)
                    found.append(build(fund))
            return
        for y in NB[x]:
            o = orb[y]
            if not used[o] and osize[o] == 8:
                used[o] = True
                path.append(y)
                dfs_v()
                path.pop()
                used[o] = False

    for s0 in starts:
        path = [s0]
        used[orb[s0]] = True
        dfs_v()
        used[orb[s0]] = False

    # edge type: c_1 adjacent to sigma(c_1), c_M adjacent to h sigma(c_M); c_1..c_M free orbits
    def dfs_e():
        x = path[-1]
        if len(path) == M:
            if adjacent(x, ths[x]):
                seg = list(path)  # c_1..c_M
                left = [ts[seg[i]] for i in range(M - 1, -1, -1)]  # c_(1-M)..c_0
                found.append(build(left + seg))
            return
        for y in NB[x]:
            o = orb[y]
            if not used[o] and osize[o] == 8:
                used[o] = True
                path.append(y)
                dfs_e()
                path.pop()
                used[o] = False

    for s1 in range(N):
        if osize[orb[s1]] == 8 and adjacent(s1, ts[s1]):
            path = [s1]
            used[orb[s1]] = True
            dfs_e()
            used[orb[s1]] = False
    return found


def check_cycle(c):
    assert len(c) == N and len(set(c)) == N
    for i in range(N):
        assert adjacent(c[i], c[(i + 1) % N])


def main():
    G = 2 ** n * factorial(n)
    v = (G & -G).bit_length() - 1
    odd = G >> v
    print(f"n={n} |B_n|={G} = 2^{v} * {odd}")
    elems = list(all_elements())
    # representatives of conjugacy classes (signed cycle type) of free elements of order 4, 8
    reps = {}
    for g in elems:
        st = signed_type(g)
        if st not in reps:
            reps[st] = g
    free = {4: [], 8: [], 16: []}
    maxrot = 1
    for st, g in reps.items():
        k = order(g)
        if k & (k - 1) == 0 and k > 1 and is_free(g, k):
            maxrot = max(maxrot, k)
            if k in free:
                free[k].append((st, g))
    print("largest free 2-power rotation order:", maxrot, "-> s <=", maxrot.bit_length())
    for k in (4, 8, 16):
        print(f"free classes of order {k}:", [st for st, _ in free[k]])
    assert maxrot <= 8

    def normaliser(h, k):
        H = set()
        r = IDENT
        for _ in range(k):
            H.add(r)
            r = compose(h, r)
        res = []
        for g in elems:
            if compose(compose(g, h), inverse(g)) in H:
                res.append(g)
        return H, res

    orbits = {3: 0, 4: 0}  # as fractions numerators: keep exact with Fraction
    from fractions import Fraction
    orbits = {3: Fraction(0), 4: Fraction(0)}
    detail = []
    # rotation part of order 8
    for st, h in free[8]:
        H, NH = normaliser(h, 8)
        cyc = rotation_cycles(h, 8) + rotation_cycles(power(h, 3), 8)
        n1 = len(rotation_cycles(h, 8))
        seen = set()
        cnt = {3: 0, 4: 0}
        for c in cyc:
            check_cycle(c)
            e = edgeset(c)
            assert e not in seen
            seen.add(e)
            S = stabiliser(c)
            rot = sum(1 for eps, _ in S if eps == 1)
            assert rot == 8, rot
            s = len(S).bit_length() - 1
            cnt[s] += 1
        for t in (3, 4):
            orbits[t] += Fraction(cnt[t] * 2 ** t, len(NH))
        detail.append(("C8", st, len(NH), len(cyc), n1, dict(cnt)))
    # rotation part exactly of order 4, with a reflection (stabiliser D4 of order 8)
    for st, h in free[4]:
        H, NH = normaliser(h, 4)
        hinv = inverse(h)
        sigmas = [g for g in NH if g not in H and compose(g, g) == IDENT
                  and compose(compose(g, h), g) == hinv]
        seen = set()
        cnt = 0
        for sg in sigmas:
            for c in dihedral4_cycles(h, sg):
                check_cycle(c)
                e = edgeset(c)
                if e in seen:
                    continue
                seen.add(e)
                S = stabiliser(c)
                rot = sum(1 for eps, _ in S if eps == 1)
                # the rotation part must contain H: check that h acts as a rotation
                if rot == 4:
                    assert len(S) == 8
                    cnt += 1
        orbits[3] += Fraction(cnt * 8, len(NH))
        detail.append(("D4", st, len(NH), len(sigmas), cnt))
    for d in detail:
        print(d)
    print("orbits with s=4:", orbits[4], " orbits with s=3:", orbits[3])
    assert orbits[3].denominator == 1 and orbits[4].denominator == 1
    R4 = (int(orbits[4]) + 2 * int(orbits[3])) % 4
    print(f"a({n}) / (odd * 2^(v-4)) = a({n}) / {odd * 2 ** (v - 4)} == {R4} (mod 4)")


if __name__ == "__main__":
    main()
