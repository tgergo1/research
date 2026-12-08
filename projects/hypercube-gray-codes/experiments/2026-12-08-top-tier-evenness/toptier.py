#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Top-tier Hamiltonian cycles of Q_n by maximal dihedral class (README.md).

Usage:
  toptier.py classes n    per class of (h, s): |C(h,s)|, |G(h,s)|, |G|/|C(h,s)|, B_n-orbits
  toptier.py pairing n    elements g of B_n with g(Paths) = Paths or g(rev Paths) = Paths
  toptier.py exchange n   terms of the Posa-rotation parity identity
  toptier.py reversal n   the elements phi that reverse a path up to N_s, and <h, s, phi>
  toptier.py switch n     re-closing a path with another A-reflection at its start

Conventions. An element of B_n is (t, p) and maps x to t xor P(x), where P sends bit i of
x to bit p[i]. r = ceil(log2 n), R = 2^r. A maximal free dihedral pair (h, s) has
ord(h) = R, s^2 = 1, s h s = h^-1, and every element h^k s and h^k (0 < k < R) acts on the
vertices without fixed points. For such a pair, G(h, s) is the set of Hamiltonian cycles C
with Stab(C) >= <h, s> on which h is a rotation by +-2^n/R positions; Paths(h, s) is the
set of vertex sequences (c_0, ..., c_{K-1}), K = 2^n / (2R), meeting each <h, s>-orbit once,
with c_{i+1} adjacent to c_i, s(c_0) adjacent to c_0 and hs(c_{K-1}) adjacent to c_{K-1}.
Each cycle of G(h, s) is built from a path by closing it under <h, s>; every cycle is
checked explicitly.
"""
import itertools
import sys
from collections import Counter

mode, n = sys.argv[1], int(sys.argv[2])
N = 1 << n
r = (n - 1).bit_length()
R = 1 << r
ID = (0, tuple(range(n)))
PERMS = list(itertools.permutations(range(n)))


def P(p, x):
    y = 0
    for i in range(n):
        if x >> i & 1:
            y |= 1 << p[i]
    return y


def mul(g, k):  # g after k
    return (g[0] ^ P(g[1], k[0]), tuple(g[1][k[1][i]] for i in range(n)))


def inv(g):
    q = [0] * n
    for i in range(n):
        q[g[1][i]] = i
    q = tuple(q)
    return (P(q, g[0]), q)


def power(g, k):
    res = ID
    for _ in range(k):
        res = mul(res, g)
    return res


def vmap(g):
    return [g[0] ^ P(g[1], x) for x in range(N)]


def free(g):
    m = vmap(g)
    return all(m[x] != x for x in range(N))


def adj(a, b):
    d = a ^ b
    return d != 0 and d & (d - 1) == 0


def order(g):
    k, x = 1, g
    while x != ID:
        x, k = mul(x, g), k + 1
    return k


def partitions(m, mx):
    if m == 0:
        yield []
        return
    for a in range(min(m, mx), 0, -1):
        for rest in partitions(m - a, a):
            yield [a] + rest


def rotation_reps():
    """One h per signed cycle type such that <h> is cyclic of order R and acts freely."""
    out = []
    for part in partitions(n, n):
        if any(a & (a - 1) for a in part):
            continue
        for signs in itertools.product([0, 1], repeat=len(part)):
            key = tuple(zip(part, signs))
            if key != tuple(sorted(key, reverse=True)):
                continue
            p, t, c = [0] * n, 0, 0
            for a, sg in key:
                for j in range(a):
                    p[c + j] = c + (j + 1) % a
                if sg:
                    t |= 1 << c
                c += a
            h = (t, tuple(p))
            if order(h) == R and all(free(power(h, k)) for k in range(1, R)):
                out.append((key, h))
    return out


def reflections(h):
    hi, S = inv(h), []
    for p in PERMS:
        if any(p[p[i]] != i for i in range(n)):
            continue
        for t in range(N):
            s = (t, p)
            if mul(s, s) != ID or mul(mul(s, h), s) != hi:
                continue
            g, ok = s, True
            for _ in range(R):
                if not free(g):
                    ok = False
                    break
                g = mul(h, g)
            if ok:
                S.append(s)
    return S


def centralizer(gens):
    return [(t, p) for p in PERMS for t in range(N)
            if all(mul((t, p), x) == mul(x, (t, p)) for x in gens)]


def type_label(key):
    return "".join(f"({a}{'-' if sg else '+'})" for a, sg in key)


class Pair:
    def __init__(self, h, s):
        self.h, self.s = h, s
        self.rots = [power(h, k) for k in range(R)]
        self.refl = [mul(x, s) for x in self.rots]  # h^k s: k even A-type, k odd B-type
        self.Dm = [vmap(d) for d in self.rots + self.refl]
        self.Rm = [vmap(d) for d in self.refl]
        self.Om = [vmap(d) for d in self.rots]
        self.orb = [-1] * N
        K = 0
        for x in range(N):
            if self.orb[x] < 0:
                for m in self.Dm:
                    self.orb[m[x]] = K
                K += 1
        self.K = K
        self.sm, self.hsm, self.hm = vmap(s), vmap(mul(h, s)), vmap(h)

    def transversals(self):
        """Transversal paths of length K starting at a vertex y with s(y) adjacent to y."""
        out, K, orb = [], self.K, self.orb

        def dfs(path, used):
            if len(path) == K:
                out.append(tuple(path))
                return
            v = path[-1]
            for i in range(n):
                w = v ^ (1 << i)
                if not used[orb[w]]:
                    used[orb[w]] = 1
                    path.append(w)
                    dfs(path, used)
                    path.pop()
                    used[orb[w]] = 0

        for y in range(N):
            if adj(y, self.sm[y]):
                used = [0] * K
                used[orb[y]] = 1
                dfs([y], used)
        return out

    def paths(self):
        return [q for q in self.transversals() if adj(q[-1], self.hsm[q[-1]])]

    def close(self, path):
        """Cycle generated by a path: position 2K-1-p is hs(p), p+2K is h(p), -1-p is s(p)."""
        K, seq = self.K, [None] * N
        for i in range(K):
            seq[i] = path[i]
            seq[2 * K - 1 - i] = self.hsm[path[i]]
        for p in range(2 * K, N):
            seq[p] = self.hm[seq[p - 2 * K]]
        assert all(seq[N - 1 - i] == self.sm[path[i]] for i in range(K))
        assert len(set(seq)) == N and all(adj(seq[p], seq[(p + 1) % N]) for p in range(N))
        return seq


def canon(seq):
    """Canonical form of a Hamiltonian cycle under B_n: least relabelled transition word."""
    w = [(seq[i] ^ seq[(i + 1) % N]).bit_length() - 1 for i in range(N)]
    best = None
    for ww in (w, w[::-1]):
        for st in range(N):
            m, out = {}, []
            for k in range(N):
                a = ww[(st + k) % N]
                if a not in m:
                    m[a] = len(m)
                out.append(m[a])
            t = tuple(out)
            if best is None or t < best:
                best = t
    return best


def classes():
    """C(h)-classes of reflections s for each rotation type, with |C(h,s)|."""
    for key, h in rotation_reps():
        S = reflections(h)
        if not S:
            continue
        Ch = centralizer([h])
        seen = set()
        for s in S:
            if s in seen:
                continue
            cls = {mul(mul(c, s), inv(c)) for c in Ch}
            seen |= cls
            yield key, h, s, len(Ch), len(Ch) // len(cls)


def run_classes():
    total, all_orbits = 0, set()
    print(f"n = {n}, maximal stabilizer order {2 * R}")
    for key, h, s, ch, chs in classes():
        pr = Pair(h, s)
        cycles = {frozenset(frozenset((c[p], c[(p + 1) % N])) for p in range(N))
                  for c in map(pr.close, pr.paths())}
        if not cycles:
            continue
        G = len(cycles)
        orbits = set()
        for c in cycles:
            nb = {}
            for e in c:
                a, b = tuple(e)
                nb.setdefault(a, []).append(b)
                nb.setdefault(b, []).append(a)
            seq, prev, cur = [0], None, 0
            for _ in range(N - 1):
                nx = nb[cur][0] if nb[cur][0] != prev else nb[cur][1]
                seq.append(nx)
                prev, cur = cur, nx
            orbits.add(canon(seq))
        all_orbits |= orbits
        row = G / chs
        total += G / chs
        print(f"h {type_label(key)} s {s}: |C(h)| {ch} |C(h,s)| {chs} |G| {G} "
              f"|G|/|C(h,s)| {row:g} B_n-orbits {len(orbits)}")
    print(f"sum over classes of |G|/|C(h,s)| = {total:g} (= O_max, Burnside)")
    print(f"distinct B_n-orbits over all classes: {len(all_orbits)}")


def run_pairing():
    allB = [(t, p) for p in PERMS for t in range(N)]
    for key, h, s, ch, chs in classes():
        pr = Pair(h, s)
        paths = pr.paths()
        if not paths:
            continue
        pset = set(paths)
        D = set(pr.rots + pr.refl)
        fwd = rev = nonnorm = 0
        for g in allB:
            gm = vmap(g)
            f = {tuple(gm[v] for v in q) for q in paths} == pset
            b = {tuple(gm[v] for v in q[::-1]) for q in paths} == pset
            if f or b:
                fwd += f
                rev += b
                gi = inv(g)
                if not all(mul(mul(g, d), gi) in D for d in D):
                    nonnorm += 1
        print(f"h {type_label(key)} s {s}: |Paths| {len(paths)} |C(h,s)| {chs} "
              f"maps g(P)=P: {fwd}, g(rev P)=P: {rev}, not normalizing <h,s>: {nonnorm}")


def rotations_at_end(pr, q):
    w, K = q[-1], pr.K
    pos = {pr.orb[v]: i for i, v in enumerate(q)}
    out = []
    for i in range(n):
        u = w ^ (1 << i)
        j = pos[pr.orb[u]]
        if j == K - 1 or u == q[K - 2]:
            continue
        d = [m for m in pr.Dm if m[q[j]] == u]
        assert len(d) == 1
        dinv = [0] * N
        for x in range(N):
            dinv[d[0][x]] = x
        out.append(tuple(q[:j + 1]) + tuple(dinv[x] for x in q[j + 1:][::-1]))
    return out


def run_exchange():
    allB = [(t, p) for p in PERMS for t in range(N)]
    for key, h, s, ch, chs in classes():
        pr = Pair(h, s)
        T = pr.transversals()
        if not any(adj(q[-1], pr.hsm[q[-1]]) for q in T):
            continue
        hp = set(pr.rots)
        Ns = [g for g in allB if mul(g, s) == mul(s, g) and mul(mul(g, h), inv(g)) in hp]
        Nm = [vmap(g) for g in Ns]
        rep, nonfree = {}, 0
        for q in T:
            if q in rep:
                continue
            imgs = [tuple(m[v] for v in q) for m in Nm]
            nonfree += len(set(imgs)) != len(Ns)
            for x in imgs:
                rep[x] = q
        reps = sorted(set(rep.values()))
        tot, flips, iota_fixed = Counter(), 0, 0
        for q in reps:
            w = q[-1]
            la = [k for k in range(0, R, 2) if adj(w, pr.Rm[k][w])]
            lb = sum(1 for k in range(1, R, 2) if adj(w, pr.Rm[k][w]))
            lr = sum(1 for k in range(1, R) if adj(w, pr.Om[k][w]))
            nb = rotations_at_end(pr, q)
            assert len(nb) == n - 1 - len(la) - lb - lr
            flips += sum(1 for x in nb if rep[x] == q)
            for k2 in la:
                hk = pr.Om[(-(k2 // 2)) % R]
                iota_fixed += rep[tuple(hk[v] for v in q[::-1])] == q
            tot["A"] += len(la)
            tot["B"] += lb
            tot["rot"] += lr
        lhs = tot["B"] % 2
        rhs = ((n - 1) * len(reps) + tot["A"] + tot["rot"] + flips) % 2
        print(f"h {type_label(key)} s {s}: |T| {len(T)} |N_s| {len(Ns)} free {nonfree == 0} "
              f"T/N_s {len(reps)} sum_B {tot['B']} sum_A {tot['A']} sum_rot {tot['rot']} "
              f"half-edge orbits {flips} reversal-fixed A-pairs {iota_fixed} "
              f"identity {'holds' if lhs == rhs else 'FAILS'}")


def gen_group(gens):
    G, frontier = {ID}, [ID]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in G:
                    G.add(y)
                    nxt.append(y)
        frontier = nxt
    return G


def minus_one_coords(g):
    t, p = g
    return [i for i in range(n) if p[i] == i and (t >> i) & 1]


def run_reversal():
    """For each N_s-orbit of T and A-reflection h^k s at the end with h^-k(rev P) = g P for some
    g in N_s, phi = h^k g reverses P; report the order of <h, s, phi>, whether it acts freely,
    and whether phi is an involution."""
    allB = [(t, p) for p in PERMS for t in range(N)]
    for key, h, s, ch, chs in classes():
        pr = Pair(h, s)
        T = pr.transversals()
        if not any(adj(q[-1], pr.hsm[q[-1]]) for q in T):
            continue
        hp = set(pr.rots)
        D = pr.rots + pr.refl
        Ns = [g for g in allB if mul(g, s) == mul(s, g) and mul(mul(g, h), inv(g)) in hp]
        Nm = {g: vmap(g) for g in Ns}
        rep, repg = {}, {}
        for q in T:
            if q in rep:
                continue
            for g, m in Nm.items():
                x = tuple(m[v] for v in q)
                rep[x], repg[x] = q, g
        stats = Counter()
        for q in sorted(set(rep.values())):
            w = q[-1]
            for k2 in range(0, R, 2):
                if not adj(w, pr.Rm[k2][w]):
                    continue
                k = k2 // 2
                Q = tuple(pr.Om[(-k) % R][v] for v in q[::-1])
                if rep[Q] != q:
                    continue
                phi = mul(power(h, k % R), repg[Q])
                pm = vmap(phi)
                assert tuple(pm[v] for v in q) == q[::-1]
                Dh = gen_group(D + [phi])
                fr = all(free(d) for d in Dh if d != ID)
                stats[(len(Dh), fr, mul(phi, phi) == ID)] += 1
        print(f"h {type_label(key)} s {s} (-1 coords {minus_one_coords(s)}): reversal-fixed A-pairs "
              f"{sum(stats.values())}; (|<h,s,phi>|, free, phi^2 = 1): {dict(stats)}")


def run_switch():
    """For each path P of Paths(h, s): a(c_0) = number of A-reflections h^(2j) s moving c_0 to a
    neighbour. If a(c_0) = 2, close P with the other one, s2, instead of s (rotation h s s2),
    and record the map on B_n-orbits of cycles."""
    for key, h, s, ch, chs in classes():
        pr = Pair(h, s)
        PL = pr.paths()
        if not PL:
            continue
        hs = mul(h, s)
        lam_a = Counter(sum(adj(c, pr.Rm[k][c]) for k in range(0, R, 2)) for c in range(N))
        lam_b = Counter(sum(adj(c, pr.Rm[k][c]) for k in range(1, R, 2)) for c in range(N))
        dist, img = Counter(), {}
        for q in PL:
            c0 = q[0]
            others = [k for k in range(2, R, 2) if adj(c0, pr.Rm[k][c0])]
            dist[1 + len(others)] += 1
            if len(others) != 1:
                continue
            s2 = pr.refl[others[0]]
            p2 = Pair(mul(hs, s2), s2)
            assert mul(p2.h, s2) == hs and p2.K == pr.K
            img.setdefault(canon(pr.close(q)), set()).add(canon(p2.close(q)))
        welldef = all(len(v) == 1 for v in img.values())
        f = {c: next(iter(v)) for c, v in img.items()}
        invol = welldef and all(f.get(f[c]) == c for c in f)
        fixed = sum(1 for c in f if f[c] == c)
        print(f"h {type_label(key)} s {s} (-1 coords {minus_one_coords(s)}): vertices by lambda_A "
              f"{dict(sorted(lam_a.items()))} by lambda_B {dict(sorted(lam_b.items()))}; paths by a(c_0) "
              f"{dict(sorted(dist.items()))}; orbits with a = 2: {len(f)}; well defined {welldef}; "
              f"involution {invol}; fixed orbits {fixed}")


{"classes": run_classes, "pairing": run_pairing, "exchange": run_exchange,
 "reversal": run_reversal, "switch": run_switch}[mode]()
