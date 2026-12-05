#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Write the search jobs for symcycles.c: one job per conjugacy class of free cyclic
subgroups H of order 8 (rotation searches) and of order 4 (dihedral searches), with |N(H)|
and, for order 4, all involutions sigma in N(H) \\ H with sigma h sigma = h^-1.

Usage: prep.py n > jobs.txt
"""
import sys
import itertools

n = int(sys.argv[1])
N = 1 << n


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


def table(g):
    return tuple(apply(g, x) for x in range(N))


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


def comp(a, b):  # tables: a o b
    return tuple(a[b[x]] for x in range(N))


def inv(a):
    r = [0] * N
    for x in range(N):
        r[a[x]] = x
    return tuple(r)


ID = tuple(range(N))


def order(a):
    k, r = 1, a
    while r != ID:
        r = comp(a, r)
        k += 1
    return k


def free(a, k):
    r = a
    for _ in range(1, k):
        if any(r[x] == x for x in range(N)):
            return False
        r = comp(a, r)
    return True


def main():
    elems = [table((p, t)) for p in itertools.permutations(range(n)) for t in range(N)]
    reps = {}
    for p in itertools.permutations(range(n)):
        for t in range(N):
            st = signed_type((p, t))
            if st not in reps:
                reps[st] = table((p, t))
    maxrot = 1
    jobs = []
    for st, h in sorted(reps.items()):
        k = order(h)
        if k & (k - 1) or k == 1 or not free(h, k):
            continue
        maxrot = max(maxrot, k)
        if k not in (4, 8):
            continue
        H = set()
        r = ID
        for _ in range(k):
            H.add(r)
            r = comp(h, r)
        hinv = inv(h)
        NH = []
        sig = []
        for g in elems:
            c = comp(comp(g, h), inv(g))
            if c in H:
                NH.append(g)
                if k == 4 and g not in H and comp(g, g) == ID and c == hinv:
                    sig.append(g)
        # sigma orbits under conjugation by a few elements of N(H); the number of cycles
        # found for sigma is invariant under such conjugation, so one representative per
        # orbit, weighted by the orbit size, gives the same total
        import random
        rnd = random.Random(1)
        gens = [rnd.choice(NH) for _ in range(12)]
        gens = [(g, inv(g)) for g in gens]
        sigset = set(sig)
        done = set()
        wsig = []
        for s0 in sig:
            if s0 in done:
                continue
            orbit = {s0}
            stack = [s0]
            while stack:
                x = stack.pop()
                for g, gi in gens:
                    y = comp(comp(g, x), gi)
                    assert y in sigset
                    if y not in orbit:
                        orbit.add(y)
                        stack.append(y)
            done |= orbit
            wsig.append((len(orbit), s0))
        assert sum(w for w, _ in wsig) == len(sig)
        jobs.append((k, st, len(NH), h, wsig))
    print(f"# n={n} maxrot={maxrot}", file=sys.stderr)
    assert maxrot <= 8
    print(n, len(jobs))
    for k, st, nh, h, sig in jobs:
        name = "".join(f"{L}{'-' if s else '+'}" for L, s in st)
        print("C8" if k == 8 else "D4", name, nh, len(sig))
        print(*h)
        if k == 8:
            print(*comp(h, comp(h, h)))
        for w, s in sig:
            print(w, *s)


if __name__ == "__main__":
    main()
