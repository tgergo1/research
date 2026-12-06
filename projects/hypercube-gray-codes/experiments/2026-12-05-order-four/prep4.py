#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Write the counting jobs for count4.c (see README.md).

C jobs: one per conjugacy class of cyclic subgroups H = <h> of Aut(Q_n) of order 4 acting
freely on the vertices. The job is the quotient multigraph Q_n/H (vertices: H-orbits;
edges: H-orbits of edges, loops removed) with two weightings of the directed edges: 1, and
(-1)^k where the edge p_rep -> h^k q_rep carries holonomy h^k. The H-invariant Hamiltonian
cycles of Q_n are the Hamiltonian cycles of the quotient with odd holonomy.

P jobs: one per piece of an orbit of marked Klein four-groups (V, g), V = {1, g, s, sg},
g a free involution, under conjugation by the centraliser C(g), such that s and sg have no
fixed vertices. The job is the quotient multigraph Q_n/V (vertices: V-orbits; edges:
V-orbits of edges, loops removed) with start set {[x] : x ~ s(x)}, end set
{[y] : y ~ sg(y)} and path length N/4 - 1. (If s fixes a vertex, it fixes at least
2^ceil(n/2) > 2 vertices, while a reflection of a Hamiltonian cycle fixes at most two;
so for n >= 3 no cycle of Q_n has g as half-turn and s as reflection, and there is no job.)

Output, for each job, the data count4.c reads; weights for combine4.py are in the header.
Usage: prep4.py n > jobs.txt

With --elements, print instead, for each job in the same order, its kind, label and weight
and the vertex permutations x -> h(x) (C jobs) or x -> g(x), x -> s(x) (P jobs), for
count5.c, which builds the quotients itself (see README.md, "Third counter").
"""
import sys
import itertools
import random

n = int(sys.argv[1])
N = 1 << n
GROUP_ELEMS = []


def mk_apply(p, t):
    out = []
    for x in range(N):
        y = t
        for j in range(n):
            if (x >> j) & 1:
                y ^= 1 << p[j]
        out.append(y)
    return tuple(out)


def comp(a, b):  # (p, t) pairs: a o b
    pa, ta = a
    pb, tb = b
    p = tuple(pa[pb[j]] for j in range(n))
    t = ta
    for j in range(n):
        if (tb >> j) & 1:
            t ^= 1 << pa[j]
    return (p, t)


def inv(a):
    p, t = a
    q = [0] * n
    for j in range(n):
        q[p[j]] = j
    q = tuple(q)
    # a^-1 (y) = P^-1 (y + t)
    s = 0
    for j in range(n):
        if (t >> j) & 1:
            s ^= 1 << q[j]
    return (q, s)


ID = (tuple(range(n)), 0)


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


def name(st):
    return "".join(f"{L}{'-' if s else '+'}" for L, s in st)


ELEMS = [(p, t) for p in itertools.permutations(range(n)) for t in range(N)]


def order(g):
    k, r = 1, g
    while r != ID:
        r = comp(g, r)
        k += 1
    return k


def nfix(tab):
    return sum(1 for x in range(N) if tab[x] == x)


def adjacent(x, y):
    d = x ^ y
    return d != 0 and d & (d - 1) == 0


def orbits_of(group_tabs):
    orb = [-1] * N
    reps = []
    for x in range(N):
        if orb[x] < 0:
            i = len(reps)
            reps.append(x)
            for tab in group_tabs:
                orb[tab[x]] = i
    return orb, reps


def emit(kind, label, weight, M, edges, start, end, L):
    print(kind, label, weight, M, len(edges), L)
    print(*[f"{u} {v} {a} {b}" for u, v, a, b in edges])
    print(*start)
    print(*end)


def c_jobs():
    reps = {}
    for g in ELEMS:
        st = signed_type(g)
        if st not in reps:
            reps[st] = g
    out = []
    for st, h in sorted(reps.items()):
        if order(h) != 4:
            continue
        h2 = comp(h, h)
        th, th2 = mk_apply(*h), mk_apply(*h2)
        if nfix(th) or nfix(th2):
            continue
        H = [ID, h, h2, comp(h2, h)]
        Hs = set(H)
        hinv = inv(h)
        nh = sum(1 for b in ELEMS if comp(comp(b, h), inv(b)) in Hs)
        tabs = [mk_apply(*x) for x in H]
        orb, reps_ = orbits_of(tabs)
        expo = [0] * N
        for i, r in enumerate(reps_):
            for k, tab in enumerate(tabs):
                expo[tab[r]] = k
        M = len(reps_)
        A = {}
        for i, r in enumerate(reps_):
            for j in range(n):
                y = r ^ (1 << j)
                if orb[y] == i:
                    continue
                a, b = A.get((i, orb[y]), (0, 0))
                A[(i, orb[y])] = (a + 1, b + (-1) ** expo[y])
        edges = [(u, v, a, b) for (u, v), (a, b) in sorted(A.items())]
        out.append(("C", name(st), nh, M, edges, [0], [0], M))
        GROUP_ELEMS.append([h])
    return out


def p_jobs():
    reps = {}
    for g in ELEMS:
        st = signed_type(g)
        if st not in reps:
            reps[st] = g
    out = []
    rnd = random.Random(1)
    for st, g in sorted(reps.items()):
        if order(g) != 2 or nfix(mk_apply(*g)):
            continue
        C = [b for b in ELEMS if comp(b, g) == comp(g, b)]
        gens = [rnd.choice(C) for _ in range(12)]
        gens = [(b, inv(b)) for b in gens]
        sig = [s for s in C if s != ID and s != g and comp(s, s) == ID]
        sigset = set(sig)
        done = set()
        for s0 in sig:
            if s0 in done:
                continue
            orbit = {s0}
            stack = [s0]
            while stack:
                x = stack.pop()
                nb = [comp(comp(b, x), bi) for b, bi in gens] + [comp(x, g)]
                for y in nb:
                    assert y in sigset
                    if y not in orbit:
                        orbit.add(y)
                        stack.append(y)
            done |= orbit
            w = len(orbit)
            s, sg = s0, comp(s0, g)
            ts, tsg, tg = mk_apply(*s), mk_apply(*sg), mk_apply(*g)
            fs, fsg = nfix(ts), nfix(tsg)
            label = f"{name(st)}/{name(signed_type(s))}/{name(signed_type(sg))}"
            tabs = [tuple(range(N)), tg, ts, tsg]
            orb, reps_ = orbits_of(tabs)
            M = len(reps_)
            eo = set()
            for x in range(N):
                for j in range(n):
                    y = x ^ (1 << j)
                    if orb[x] == orb[y]:
                        continue
                    eo.add(min(tuple(sorted((tab[x], tab[y]))) for tab in tabs))
            A = {}
            for x, y in eo:
                for u, v in ((orb[x], orb[y]), (orb[y], orb[x])):
                    A[(u, v)] = A.get((u, v), 0) + 1
            edges = [(u, v, a, a) for (u, v), a in sorted(A.items())]
            if fs or fsg:
                continue
            start = [i for i, r in enumerate(reps_) if adjacent(r, ts[r])]
            end = [i for i, r in enumerate(reps_) if adjacent(r, tsg[r])]
            L = M - 1
            if not start or not end:
                continue
            out.append(("P", label, f"{w}/{len(C)}", M, edges, start, end, L))
            GROUP_ELEMS.append([g, s0])
    return out


def main():
    jobs = c_jobs() + p_jobs()
    assert len(GROUP_ELEMS) == len(jobs)
    if "--elements" in sys.argv[2:]:
        print(n, len(jobs))
        for j, els in zip(jobs, GROUP_ELEMS):
            print(j[0], j[1], j[2])
            for e in els:
                print(*mk_apply(*e))
        return
    print(n, len(jobs))
    for j in jobs:
        emit(*j)


if __name__ == "__main__":
    main()
