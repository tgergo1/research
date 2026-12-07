#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Exact 2-adic Smith Normal Form / modular rank spectrum of the Hamiltonian gluing matrix H_s
on (2s - 1)!! perfect matchings of 2s boundary vertices (1 <= s <= 5).

For two perfect matchings M_1, M_2 on {0, ..., 2s - 1}, H_s[M_1, M_2] = 1 if M_1 union M_2 is a
single Hamiltonian cycle of length 2s, and 0 otherwise.
Also computes the bipartite restriction B_s on s! bijections (perfect matchings of K_{s, s}),
which arises when gluing across an edge cut between opposite colour classes (such as V_3 -- V_4
in Q_7, or Q_6^(0) -- Q_6^(1)).
"""
from __future__ import annotations
import itertools
import math
from collections import Counter


def all_matchings(verts: list[int]):
    if not verts:
        return [()]
    v0 = verts[0]
    res = []
    for i in range(1, len(verts)):
        v1 = verts[i]
        rem = verts[1:i] + verts[i + 1 :]
        for m in all_matchings(rem):
            res.append(((v0, v1),) + m)
    return res


def is_single_cycle(m1, m2, n_verts: int) -> bool:
    adj = [[] for _ in range(n_verts)]
    for u, v in m1:
        adj[u].append(v)
        adj[v].append(u)
    for u, v in m2:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n_verts
    cur = 0
    cnt = 0
    while not seen[cur]:
        seen[cur] = True
        cnt += 1
        nxts = [w for w in adj[cur] if not seen[w]]
        if not nxts:
            break
        cur = nxts[0]
    return cnt == n_verts


def snf_2adic_valuations(H: list[list[int]], max_k: int = 16) -> dict[int, int]:
    """Return {v_2(d_i): count} for the 2-adic invariant factors d_i of integer matrix H,
    computed modulo 2^max_k via exact 2-adic pivot elimination."""
    D = len(H)
    mod = 1 << max_k
    A = [[x % mod for x in row] for row in H]
    pivs = []
    row0 = 0
    for _ in range(D):
        best_v = max_k
        pr = pc = -1
        for r in range(row0, D):
            row_r = A[r]
            for c in range(row0, D):
                val = row_r[c]
                if val:
                    v = (val & -val).bit_length() - 1
                    if v < best_v:
                        best_v, pr, pc = v, r, c
                        if v == 0:
                            break
            if best_v == 0:
                break
        if best_v >= max_k:
            break
        if pr != row0:
            A[row0], A[pr] = A[pr], A[row0]
        if pc != row0:
            for r in range(D):
                A[r][row0], A[r][pc] = A[r][pc], A[r][row0]
        pv = A[row0][row0]
        u_odd = pv >> best_v
        u_inv = pow(u_odd, -1, mod)
        piv_row = A[row0]
        for r in range(row0 + 1, D):
            val = A[r][row0]
            if not val:
                continue
            q = ((val >> best_v) * u_inv) % mod
            row_r = A[r]
            for c in range(row0, D):
                row_r[c] = (row_r[c] - q * piv_row[c]) % mod
        pivs.append(best_v)
        row0 += 1
    return dict(sorted(Counter(pivs).items()))


def v2_fact(m: int) -> int:
    f = math.factorial(m)
    return (f & -f).bit_length() - 1


def main():
    print("=== General perfect-matching gluing matrix H_s on 2s vertices ===")
    for s in range(1, 6):
        ms = all_matchings(list(range(2 * s)))
        D = len(ms)
        H = [[0] * D for _ in range(D)]
        for i in range(D):
            for j in range(i, D):
                if is_single_cycle(ms[i], ms[j], 2 * s):
                    H[i][j] = H[j][i] = 1
        spec = snf_2adic_valuations(H, max_k=14)
        tot_nz = sum(spec.values())
        max_v = max(spec.keys())
        pred_max_v = (s - 1) + v2_fact(s - 1)
        assert tot_nz == D, f"Expected full rational rank {D}, got {tot_nz}"
        assert spec[0] == (1 << (s - 1)), f"Expected F_2 rank 2^(s-1), got {spec[0]}"
        assert max_v == pred_max_v, f"Expected max v_2 = {pred_max_v}, got {max_v}"
        ranks_mod = {k: sum(cnt for v, cnt in spec.items() if v < k) for k in (1, 2, 3, 4, 8)}
        print(
            f"s={s}: (2s-1)!!={D:4d} | F_2 rank={spec[0]:3d} (=2^{s-1}) | "
            f"max v_2={max_v} | rank mod (2,4,8,16,256)={tuple(ranks_mod.values())} | SNF v_2={spec}"
        )

    print("\n=== Bipartite perfect-matching gluing matrix B_s on K_{s, s} ===")
    for s in range(1, 6):
        perms = list(itertools.permutations(range(s)))
        D = len(perms)
        B = [[0] * D for _ in range(D)]
        for i, p in enumerate(perms):
            m1 = tuple((a, s + p[a]) for a in range(s))
            for j in range(i, D):
                q = perms[j]
                m2 = tuple((a, s + q[a]) for a in range(s))
                if is_single_cycle(m1, m2, 2 * s):
                    B[i][j] = B[j][i] = 1
        spec = snf_2adic_valuations(B, max_k=14)
        ranks_mod = {k: sum(cnt for v, cnt in spec.items() if v < k) for k in (1, 2, 3, 4, 8)}
        print(
            f"s={s}: s!={D:4d} | F_2 rank={spec.get(0, 0):3d} (=C({s-1},{(s-1)//2})? / 2^{max(0, s-2)}) | "
            f"rank mod (2,4,8,16,256)={tuple(ranks_mod.values())} | SNF v_2={spec}"
        )


if __name__ == "__main__":
    main()
