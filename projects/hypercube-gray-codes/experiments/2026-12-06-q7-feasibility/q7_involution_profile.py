#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Deterministic profile of the 16 free involution classes of B_7 = Aut(Q_7),
their 10 active quotient jobs (6 half-turn C jobs + 4 reflection P jobs) on M = 64
vertices, 2-adic Burnside precision requirements, and BFS layer profiles
distinguishing bipartite independent-layer quotients (0 intra-layer edges) from
non-bipartite reflection quotients (Stage 4 / Results R9 and R10).
"""
from __future__ import annotations
import os
import subprocess
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
PREP = os.path.join(HERE, "..", "2026-12-06-general-quotients", "prep_gen.py")
sys.path.insert(0, os.path.dirname(PREP))
import prep_gen as pg  # noqa: E402


def v2(x: int) -> int:
    assert x > 0
    return (x & -x).bit_length() - 1


def best_bfs_layers(M: int, adj: list[set[int]]) -> tuple[int, int, list[int]]:
    """Return (min_intra_edges, min_max_width, layer_profile) over single- and pair-source BFS."""
    best_key = (10**9, M + 1, 999)
    best_prof: list[int] = []
    seeds = [[u] for u in range(M)]
    for u in range(M):
        for v in range(u + 1, M):
            seeds.append([u, v])
    for src in seeds:
        dist = [-1] * M
        q = deque(src)
        for u in src:
            dist[u] = 0
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    q.append(w)
        if any(d < 0 for d in dist):
            continue
        intra = sum(1 for u in range(M) for w in adj[u] if u < w and dist[u] == dist[w])
        mx = max(dist)
        prof = [0] * (mx + 1)
        for d in dist:
            prof[d] += 1
        w = max(prof)
        key = (intra, w, len(prof))
        if key < best_key:
            best_key = key
            best_prof = prof
    return best_key[0], best_key[1], best_prof


def main() -> None:
    n = 7
    b7 = (1 << n) * 5040
    print("=== Modulo-16 Valuation Bifurcation of a(7) ===")
    o16, o8, o4 = 1326, 4166525, 5524199587634
    known_sum = o16 + 2 * o8 + 4 * o4
    print(f"O_16(7) = {o16}")
    print(f"O_8(7)  = {o8}")
    print(f"O_4(7)  = {o4}")
    print(f"O_16(7) + 2*O_8(7) + 4*O_4(7) = {known_sum} = 16 * {known_sum // 16} + {known_sum % 16}")
    assert known_sum % 16 == 0
    print("=> a(7) / 8! === 8 * O_2(7) (mod 16):")
    print("   * O_2(7) odd  <=> v_2(a(7)) = 10  (a(7)/8! === 8 mod 16)")
    print("   * O_2(7) even <=> v_2(a(7)) >= 11 (|B_7| = 645120 divides a(7))\n")

    free_invs = [st for st in pg.all_signed_types(n) if pg.elem_order(st) == 2 and pg.is_free_pow2(st)]
    print(f"=== All {len(free_invs)} Free Involution Conjugacy Classes of B_7 ===")
    for st in free_invs:
        k_neg1 = sum(1 for L, s in st if L == 1 and s == 1)
        k_pos1 = sum(1 for L, s in st if L == 1 and s == 0)
        k_pos2 = sum(1 for L, s in st if L == 2 and s == 0)
        c_ord = pg.centralizer_order(st)
        cls_sz = b7 // c_ord
        roles = []
        if k_neg1 % 2 == 0:
            roles.append("C (half-turn)")
        if k_neg1 == 1:
            roles.append("P (reflection)")
        role_str = ", ".join(roles) if roles else "INACTIVE (F_half=0 by parity, F_refl=0 since k!=1)"
        print(
            f"  {pg.st_name(st):16s} (1+:{k_pos1}, 1-:{k_neg1}, 2+:{k_pos2}) | "
            f"|Cl|={cls_sz:5d} | |C_B7(g)|={c_ord:6d} (v_2={v2(c_ord):2d}) | {role_str}"
        )

    print("\n=== Active M=64 Quotient Jobs for Q_7 Involutions ===")
    lines = subprocess.check_output([sys.executable, PREP, "inv", "7"]).decode().splitlines()
    for i in range(1, len(lines), 4):
        hdr = lines[i].split()
        kind, label, wt, M, E = hdr[0], hdr[1], int(hdr[2]), int(hdr[3]), int(hdr[4])
        c_ord = b7 // wt
        raw = list(map(int, lines[i + 1].split()))
        adj = [set() for _ in range(M)]
        simple_edges = 0
        doubled_bundles = 0
        for k in range(E):
            u, v, a, b = raw[4 * k : 4 * k + 4]
            if u < v:
                adj[u].add(v)
                adj[v].add(u)
                simple_edges += 1
                if a > 1:
                    doubled_bundles += 1
        A = list(map(int, lines[i + 2].split())) if lines[i + 2].strip() else []
        intra, w_bfs, prof = best_bfs_layers(M, adj)
        req_pow2 = v2(c_ord)
        extra = f"|A|={len(A):2d} " if kind == "P" else "       "
        bip_tag = "bipartite (0 intra)" if intra == 0 else f"non-bip ({intra:2d} intra)"
        print(
            f"  {kind} {label:16s} | |Cl|={wt:4d} | |C|={c_ord:6d} -> need F mod 2^{req_pow2:<2d} | "
            f"edges={simple_edges:3d} (mult>1:{doubled_bundles:2d}) {extra}| {bip_tag:19s} width={w_bfs:2d} {prof}"
        )
    print(
        "\nNote on P 1+1+1+1+1+1+1-: quotient is Q_6 with A = V(Q_6), so F_refl = A284673(6) = A091299(6)/2 "
        "= 960 * h_{0->1->3}(Q_6) = 2^6 * 15 * h_{0->1->3}(Q_6); thus F_refl mod 2^11 reduces to h_{0->1->3}(Q_6) mod 2^5."
    )


if __name__ == "__main__":
    main()
