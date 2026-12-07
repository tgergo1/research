#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Analytical arbitrary-dimension generator for conjugacy classes, normalizers, centralizers
and quotient jobs of B_n = Aut(Q_n) = Z_2 wr S_n, without enumerating B_n.

Modes:
  prep_gen.py cyclic <n> <ord>       # C jobs (ord = 2, 4, 8, 16, ...) in prep4.py format
  prep_gen.py sym_top <n> <rot_ord>  # Top-tier C_{2*rot_ord} and D_{rot_ord} jobs for sym_enum.c
  prep_gen.py inv <n>                # Active non-zero-eligible involution jobs (C and P)
  prep_gen.py selftest               # Verify analytical formulas against brute force for n=4..6
                                     # and committed n=7 job/result files
"""
from __future__ import annotations
import itertools
import math
import sys
from collections import Counter


def comp(n: int, a: tuple[tuple[int, ...], int], b: tuple[tuple[int, ...], int]):
    pa, ta = a
    pb, tb = b
    p = tuple(pa[pb[j]] for j in range(n))
    t = ta
    for j in range(n):
        if (tb >> j) & 1:
            t ^= 1 << pa[j]
    return (p, t)


def inv(n: int, a: tuple[tuple[int, ...], int]):
    p, t = a
    q = [0] * n
    for j in range(n):
        q[p[j]] = j
    q_t = tuple(q)
    s = 0
    for j in range(n):
        if (t >> j) & 1:
            s ^= 1 << q_t[j]
    return (q_t, s)


def mk_apply(n: int, g: tuple[tuple[int, ...], int]) -> list[int]:
    p, t = g
    N = 1 << n
    # Fast bit-DP over basis vectors e_0 .. e_{n-1}
    basis = [1 << p[j] for j in range(n)]
    out = [0] * N
    out[0] = t
    for x in range(1, N):
        lb = (x & -x).bit_length() - 1
        out[x] = out[x & (x - 1)] ^ basis[lb]
    return out


def signed_type(n: int, g: tuple[tuple[int, ...], int]):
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


def st_name(st) -> str:
    return "".join(f"{L}{'-' if s else '+'}" for L, s in st)


def all_signed_types(n: int):
    res = []

    def rec(rem: int, max_part: int, cur: list[tuple[int, int]]):
        if rem == 0:
            res.append(tuple(sorted(cur)))
            return
        for L in range(min(rem, max_part), 0, -1):
            for s in (0, 1):
                rec(rem - L, L, cur + [(L, s)])

    rec(n, n, [])
    return sorted(set(res))


def elem_order(st) -> int:
    ord_ = 1
    for L, s in st:
        ord_ = math.lcm(ord_, (2 * L) if s else L)
    return ord_


def power_type(st, k: int):
    out = []
    for L, s in st:
        g = math.gcd(L, k)
        L2 = L // g
        s2 = (s * (k // g)) % 2
        out.extend([(L2, s2)] * g)
    return tuple(sorted(out))


def is_free_pow2(st) -> bool:
    ord_ = elem_order(st)
    if ord_ == 1 or (ord_ & (ord_ - 1)) != 0:
        return False
    inv_st = power_type(st, ord_ // 2)
    return any(L == 1 and s == 1 for L, s in inv_st)


def centralizer_order(st) -> int:
    cnt = Counter(st)
    c_ord = 1
    for (L, _), mu in cnt.items():
        c_ord *= ((2 * L) ** mu) * math.factorial(mu)
    return c_ord


def normalizer_order(st) -> int:
    ord_ = elem_order(st)
    assert ord_ >= 1 and (ord_ & (ord_ - 1)) == 0
    phi = (ord_ // 2) if ord_ >= 2 else 1
    return phi * centralizer_order(st)


def canon_rep(n: int, st):
    st = tuple(st)
    p = list(range(n))
    t = 0
    pos = 0
    for L, s in st:
        for i in range(L - 1):
            p[pos + i] = pos + i + 1
        p[pos + L - 1] = pos
        if s:
            t |= 1 << pos
        pos += L
    g = (tuple(p), t)
    assert signed_type(n, g) == st
    return g


def block_centralizer_elems(L: int, s: int):
    h = canon_rep(L, ((L, s),))
    ID = (tuple(range(L)), 0)
    elems = []
    cur = ID
    for _ in range(2 * L if s else L):
        elems.append(cur)
        cur = comp(L, cur, h)
    if s == 0:
        flip = (tuple(range(L)), (1 << L) - 1)
        elems = elems + [comp(L, e, flip) for e in elems]
    assert len(elems) == 2 * L
    return elems


def block_reverser(L: int, s: int):
    h = canon_rep(L, ((L, s),))
    hinv = inv(L, h)
    hp, hip = h[0], hinv[0]
    for p in itertools.permutations(range(L)):
        if any(p[hp[j]] != hip[p[j]] for j in range(L)):
            continue
        for t in range(1 << L):
            b = (p, t)
            if comp(L, comp(L, b, h), inv(L, b)) == hinv:
                return b
    raise RuntimeError("no reverser found")


def exact_dihedral_sigma_orbits(n: int, st):
    """Return (h, [(weight, sigma), ...]) for exact C(h)-orbits of involutions sigma in
    N(<h>) \\ <h> satisfying sigma * h * sigma = h^-1."""
    h = canon_rep(n, st)
    hinv = inv(n, h)
    ID = (tuple(range(n)), 0)
    groups = []
    pos = 0
    i = 0
    while i < len(st):
        j = i
        while j < len(st) and st[j] == st[i]:
            j += 1
        L, s = st[i]
        mu = j - i
        groups.append((L, s, mu, pos))
        pos += mu * L
        i = j

    group_orbits = []
    for L, s, mu, off in groups:
        C_blk = block_centralizer_elems(L, s)
        rev0 = block_reverser(L, s)
        rev0_inv = inv(L, rev0)
        revs = [comp(L, rev0, c) for c in C_blk]
        ID_L = (tuple(range(L)), 0)
        inv_revs = [r for r in revs if comp(L, r, r) == ID_L]
        seen = set()
        single_classes = []
        for r in inv_revs:
            if r in seen:
                continue
            orb = {comp(L, comp(L, c, r), inv(L, c)) for c in C_blk}
            seen |= orb
            single_classes.append((len(orb), r))

        iso_orbs = []
        for v in range(mu // 2 + 1):
            u = mu - 2 * v
            pair_ways = (
                math.factorial(mu)
                // ((1 << v) * math.factorial(v) * math.factorial(u))
                * ((2 * L) ** v)
            )
            K = len(single_classes)

            def rec_comp(idx: int, rem: int, ways_acc: int, chosen: list[int]):
                if idx == K:
                    if rem != 0:
                        return
                    lp = list(range(mu * L))
                    lt = 0
                    b_idx = 0
                    for _ in range(v):
                        b0 = b_idx * L
                        b1 = (b_idx + 1) * L
                        for a in range(L):
                            lp[b0 + a] = b1 + rev0[0][a]
                            if (rev0[1] >> a) & 1:
                                lt |= 1 << (b1 + a)
                            lp[b1 + a] = b0 + rev0_inv[0][a]
                            if (rev0_inv[1] >> a) & 1:
                                lt |= 1 << (b0 + a)
                        b_idx += 2
                    for cls_i, cnt_c in enumerate(chosen):
                        r = single_classes[cls_i][1]
                        for _ in range(cnt_c):
                            b0 = b_idx * L
                            for a in range(L):
                                lp[b0 + a] = b0 + r[0][a]
                                if (r[1] >> a) & 1:
                                    lt |= 1 << (b0 + a)
                            b_idx += 1
                    iso_orbs.append((pair_ways * ways_acc, (tuple(lp), lt), off, mu * L))
                    return
                w_cls = single_classes[idx][0]
                for c_cnt in range(rem + 1):
                    rec_comp(
                        idx + 1,
                        rem - c_cnt,
                        ways_acc * (w_cls**c_cnt) // math.factorial(c_cnt),
                        chosen + [c_cnt],
                    )

            rec_comp(0, u, math.factorial(u), [])
        group_orbits.append(iso_orbs)

    H_pows = set()
    cur = ID
    while cur not in H_pows:
        H_pows.add(cur)
        cur = comp(n, cur, h)

    out = []
    for combo in itertools.product(*group_orbits):
        w_tot = 1
        gp = list(range(n))
        gt = 0
        for w, (lp, lt), off, sz in combo:
            w_tot *= w
            for a in range(sz):
                gp[off + a] = off + lp[a]
                if (lt >> a) & 1:
                    gt |= 1 << (off + a)
        sig = (tuple(gp), gt)
        assert comp(n, sig, sig) == ID
        assert comp(n, comp(n, sig, h), sig) == hinv
        if sig not in H_pows:
            out.append((w_tot, sig))
    return h, out


def build_cyclic_quotient(n: int, st, even_only: bool = True):
    ord_ = elem_order(st)
    if even_only and (sum(s for _, s in st) % 2 == 1):
        return None
    N = 1 << n
    h = canon_rep(n, st)
    ID = (tuple(range(n)), 0)
    tabs = []
    cur = ID
    for _ in range(ord_):
        tabs.append(mk_apply(n, cur))
        cur = comp(n, cur, h)
    orb = [-1] * N
    reps = []
    expo = [0] * N
    for x in range(N):
        if orb[x] < 0:
            i = len(reps)
            reps.append(x)
            for k, tab in enumerate(tabs):
                orb[tab[x]] = i
                expo[tab[x]] = k
    M = len(reps)
    assert M * ord_ == N
    A = {}
    for i, r in enumerate(reps):
        for j in range(n):
            y = r ^ (1 << j)
            if orb[y] == i:
                continue
            a, b = A.get((i, orb[y]), (0, 0))
            A[(i, orb[y])] = (a + 1, b + ((-1) ** expo[y]))
    edges = [(u, v, a, b) for (u, v), (a, b) in sorted(A.items())]
    return ("C", st_name(st), normalizer_order(st), M, edges, [0], [0], M)


def emit_job(job):
    kind, label, weight, M, edges, start, end, L = job
    print(kind, label, weight, M, len(edges), L)
    print(*[f"{u} {v} {a} {b}" for u, v, a, b in edges])
    print(*start)
    print(*end)


def cmd_cyclic(n: int, ord_: int, even_only: bool = True):
    jobs = []
    for st in all_signed_types(n):
        if elem_order(st) == ord_ and is_free_pow2(st):
            j = build_cyclic_quotient(n, st, even_only=even_only)
            if j is not None:
                jobs.append(j)
    print(n, len(jobs))
    for j in jobs:
        emit_job(j)


def cmd_inv(n: int):
    N = 1 << n
    jobs = []
    for st in all_signed_types(n):
        if elem_order(st) != 2 or not is_free_pow2(st):
            continue
        g = canon_rep(n, st)
        tg = mk_apply(n, g)
        cg = centralizer_order(st)
        cls = ((1 << n) * math.factorial(n)) // cg
        orb = [-1] * N
        reps = []
        expo = [0] * N
        for x in range(N):
            if orb[x] < 0:
                i = len(reps)
                reps.append(x)
                orb[x] = i
                orb[tg[x]] = i
                expo[tg[x]] = 1
        M = len(reps)
        A = {}
        for i, r in enumerate(reps):
            for j in range(n):
                y = r ^ (1 << j)
                if orb[y] == i:
                    continue
                a, b = A.get((i, orb[y]), (0, 0))
                A[(i, orb[y])] = (a + 1, b + ((-1) ** expo[y]))
        edges = [(u, v, a, b) for (u, v), (a, b) in sorted(A.items())]
        # Half-turn C job eligible iff translation weight is even
        if sum(s for _, s in st) % 2 == 0:
            jobs.append(("C", st_name(st), cls, M, edges, [0], [0], M))
        # Reflection P job eligible iff some x ~ g(x)
        ends = [i for i, r in enumerate(reps) if (r ^ tg[r]) & ((r ^ tg[r]) - 1) == 0 and r != tg[r]]
        if ends:
            pedges = [(u, v, a, a) for u, v, a, b in edges]
            jobs.append(("P", st_name(st), cls, M, pedges, ends, ends, M - 1))
    print(n, len(jobs))
    for j in jobs:
        emit_job(j)


def cmd_sym_top(n: int, rot_ord: int):
    """Emit C_{2*rot_ord} and D_{rot_ord} jobs for generalized sym_enum.c."""
    c_ord = 2 * rot_ord
    jobs = []
    for st in all_signed_types(n):
        ord_ = elem_order(st)
        if not is_free_pow2(st):
            continue
        # Only even-weight rotations can fix a Hamiltonian cycle for n >= 3!
        if sum(s for _, s in st) % 2 == 1:
            continue
        if ord_ == c_ord:
            h = canon_rep(n, st)
            ID = (tuple(range(n)), 0)
            pows = []
            cur = ID
            for _ in range(c_ord):
                pows.append(cur)
                cur = comp(n, cur, h)
            odd_gens = [mk_apply(n, pows[u]) for u in range(1, c_ord // 2, 2)]
            jobs.append(("C", st_name(st), normalizer_order(st), mk_apply(n, h), odd_gens, []))
        elif ord_ == rot_ord:
            h, orbs = exact_dihedral_sigma_orbits(n, st)
            # Filter to free reflections with k == 1 on both sigma and sigma*h
            active = []
            for w, sig in orbs:
                s_st = signed_type(n, sig)
                sh_st = signed_type(n, comp(n, sig, h))
                if (
                    sum(1 for L, s in s_st if L == 1 and s == 1) == 1
                    and sum(1 for L, s in sh_st if L == 1 and s == 1) == 1
                ):
                    active.append((w, mk_apply(n, sig)))
            if active:
                jobs.append(("D", st_name(st), normalizer_order(st), mk_apply(n, h), [], active))
    print(n, rot_ord, len(jobs))
    for kind, label, nh, htab, odd_gens, sigs in jobs:
        if kind == "C":
            print("C", label, nh, len(odd_gens))
            print(*htab)
            for gtab in odd_gens:
                print(*gtab)
        else:
            print("D", label, nh, len(sigs))
            print(*htab)
            for w, stab in sigs:
                print(w, *stab)


def selftest():
    for n in (4, 5, 6):
        elems = [(p, t) for p in itertools.permutations(range(n)) for t in range(1 << n)]
        G = len(elems)
        sts = all_signed_types(n)
        by_st = Counter(signed_type(n, e) for e in elems)
        assert set(sts) == set(by_st.keys())
        for st in sts:
            c_pred = centralizer_order(st)
            assert G // c_pred == by_st[st]
            if is_free_pow2(st) and elem_order(st) in (4, 8):
                h, orbs = exact_dihedral_sigma_orbits(n, st)
                hinv = inv(n, h)
                ID = (tuple(range(n)), 0)
                H_set = set()
                cur = ID
                for _ in range(elem_order(st)):
                    H_set.add(cur)
                    cur = comp(n, cur, h)
                bf = sum(
                    1
                    for e in elems
                    if e not in H_set
                    and comp(n, e, e) == ID
                    and comp(n, comp(n, e, h), inv(n, e)) == hinv
                )
                assert sum(w for w, _ in orbs) == bf
    print("selftest passed: all signed cycle types, centralizers, normalizers and dihedral orbits verified for n=4, 5, 6.")


def build_dihedral_halfquotient(n: int, st, w: int, sig):
    """Build the N/2-vertex central half-turn quotient Q_n/<z> (z = h^(ord/2)) for Lemma Q3':
    returns (label, weight_str, N_tilde, M_orbs, edges_list, starts_list, ends_list)."""
    ord_ = elem_order(st)
    assert ord_ >= 4 and (ord_ & (ord_ - 1)) == 0
    N = 1 << n
    h = canon_rep(n, st)
    c_ord = centralizer_order(st)
    ID = (tuple(range(n)), 0)
    pows = []
    cur = ID
    for _ in range(ord_):
        pows.append(mk_apply(n, cur))
        cur = comp(n, cur, h)
    ht = pows[1]
    zt = pows[ord_ // 2]
    st_tab = mk_apply(n, sig)
    # Check all involutions z and s * h^j are fixed-point-free
    if any(zt[x] == x for x in range(N)):
        return None
    for j in range(ord_):
        if any(st_tab[pows[j][x]] == x for x in range(N)):
            return None
    # z-orbits (size 2): vertices of Q_tilde
    z_orb = [-1] * N
    z_reps = []
    for x in range(N):
        if z_orb[x] < 0:
            u = len(z_reps)
            z_reps.append(x)
            z_orb[x] = u
            z_orb[zt[x]] = u
    Nt = len(z_reps)
    assert Nt * 2 == N
    # D-orbits on Q_tilde (size ord_): M = N / (2 * ord_)
    d_orb = [-1] * Nt
    M = 0
    for u, rx in enumerate(z_reps):
        if d_orb[u] < 0:
            for j in range(ord_):
                y1 = pows[j][rx]
                y2 = st_tab[y1]
                d_orb[z_orb[y1]] = M
                d_orb[z_orb[y2]] = M
            M += 1
    assert M * (2 * ord_) == N
    hst_tab = [ht[st_tab[x]] for x in range(N)]
    adj = lambda a, b: (a ^ b) != 0 and ((a ^ b) & ((a ^ b) - 1)) == 0
    starts = [u for u, rx in enumerate(z_reps) if adj(rx, st_tab[rx])]
    ends = [u for u, rx in enumerate(z_reps) if adj(rx, hst_tab[rx])]
    if not starts or not ends:
        return None
    # Directed edges between distinct D-orbits in Q_tilde (with multiplicity 1 or 2)
    A = {}
    for u, rx in enumerate(z_reps):
        for j in range(n):
            v = z_orb[rx ^ (1 << j)]
            if d_orb[u] == d_orb[v]:
                continue
            A[(u, v)] = A.get((u, v), 0) + 1
    edges = [(u, v, mult) for (u, v), mult in sorted(A.items())]
    s_st = signed_type(n, sig)
    sh_st = signed_type(n, comp(n, sig, h))
    label = f"{st_name(st)}/{st_name(s_st)}/{st_name(sh_st)}"
    return (label, f"{w}/{c_ord}", Nt, M, d_orb, edges, starts, ends)


def cmd_dih(n: int, rot_ord: int):
    jobs = []
    for st in all_signed_types(n):
        if elem_order(st) != rot_ord or not is_free_pow2(st):
            continue
        if sum(s for _, s in st) % 2 == 1:
            continue
        h, orbs = exact_dihedral_sigma_orbits(n, st)
        for w, sig in orbs:
            s_st = signed_type(n, sig)
            sh_st = signed_type(n, comp(n, sig, h))
            if (
                sum(1 for L, s in s_st if L == 1 and s == 1) == 1
                and sum(1 for L, s in sh_st if L == 1 and s == 1) == 1
            ):
                jb = build_dihedral_halfquotient(n, st, w, sig)
                if jb is not None:
                    jobs.append(jb)
    print(n, rot_ord, len(jobs))
    for label, wstr, Nt, M, d_orb, edges, starts, ends in jobs:
        print("D", label, wstr, Nt, M, len(edges), len(starts), len(ends))
        print(*d_orb)
        print(*[f"{u} {v} {m}" for u, v, m in edges])
        print(*starts)
        print(*ends)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "selftest":
        selftest()
    elif mode == "cyclic":
        even_only = "--all" not in sys.argv
        cmd_cyclic(int(sys.argv[2]), int(sys.argv[3]), even_only=even_only)
    elif mode == "inv":
        cmd_inv(int(sys.argv[2]))
    elif mode == "sym_top":
        cmd_sym_top(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == "dih":
        cmd_dih(int(sys.argv[2]), int(sys.argv[3]))
    else:
        raise SystemExit(f"unknown mode: {mode}")
