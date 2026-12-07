#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Generate simple M = 2^(n-1)-vertex quotient jobs for active reflection involutions
g of signed cycle type (1+)^f (1-)^1 (2+)^c in B_n (f + 1 + 2c = n), counting
undirected Hamiltonian paths of Q_n fixed by g.

Modes:
  prep_paths.py gen <n>     # Emit all active jobs for Q_n (c = 0 .. floor((n-1)/2))
  prep_paths.py selftest    # Verify quotient simplicity and match brute-force half-paths on Q_1..Q_5
"""
from __future__ import annotations
import math
import sys


def canon_refl(n: int, c: int) -> tuple[tuple[int, ...], int]:
    """Canonical representative g = (pi, t) of type (1+)^f (1-)^1 (2+)^c with f = n - 1 - 2c."""
    assert 0 <= c and 1 + 2 * c <= n
    f = n - 1 - 2 * c
    p = list(range(n))
    for i in range(c):
        a = f + 1 + 2 * i
        b = a + 1
        p[a] = b
        p[b] = a
    t = 1 << f
    return tuple(p), t


def mk_apply(n: int, g: tuple[tuple[int, ...], int]) -> list[int]:
    p, t = g
    basis = [1 << p[j] for j in range(n)]
    out = [0] * (1 << n)
    out[0] = t
    for x in range(1, 1 << n):
        lb = (x & -x).bit_length() - 1
        out[x] = out[x & (x - 1)] ^ basis[lb]
    return out


def centralizer_order(n: int, c: int) -> int:
    f = n - 1 - 2 * c
    return (1 << n) * math.factorial(f) * math.factorial(c)


def build_quotient(n: int, c: int):
    """Return (label, c_ord, M, adj, is_bridge) for g = (1+)^f (1-)^1 (2+)^c."""
    f = n - 1 - 2 * c
    lbl = ("1+" * f) + "1-" + ("2+" * c)
    g = canon_refl(n, c)
    g_img = mk_apply(n, g)
    N = 1 << n
    M = N // 2
    orb = [-1] * N
    reps = []
    oid = 0
    for x in range(N):
        assert g_img[x] != x and g_img[g_img[x]] == x
        assert (x ^ g_img[x]).bit_count() % 2 == 1
        if orb[x] == -1:
            orb[x] = oid
            orb[g_img[x]] = oid
            reps.append(x)
            oid += 1
    assert oid == M

    is_bridge = [0] * M
    adj = [set() for _ in range(M)]
    for u in range(M):
        x = reps[u]
        if (x ^ g_img[x]).bit_count() == 1:
            is_bridge[u] = 1
        nbr_orbits = []
        for bit in range(n):
            y = x ^ (1 << bit)
            v = orb[y]
            if v != u:
                nbr_orbits.append(v)
        # Assert every inter-orbit edge has multiplicity exactly 1
        assert len(nbr_orbits) == len(set(nbr_orbits)), f"Multi-edge found for {lbl}"
        for v in nbr_orbits:
            adj[u].add(v)
            adj[v].add(u)

    for u in range(M):
        assert len(adj[u]) == n - is_bridge[u]

    return lbl, centralizer_order(n, c), M, [sorted(s) for s in adj], is_bridge


def count_bruteforce_dp(M: int, adj: list[list[int]], is_bridge: list[int]) -> int:
    """Exact subset Held-Karp DP on Q_n / <g> for verification on M <= 16."""
    dp: dict[tuple[int, int], int] = {}
    for u in range(M):
        if is_bridge[u]:
            dp[(1 << u, u)] = 1
    for _ in range(M - 1):
        ndp: dict[tuple[int, int], int] = {}
        for (mask, u), cnt in dp.items():
            for v in adj[u]:
                bit = 1 << v
                if not (mask & bit):
                    k = (mask | bit, v)
                    ndp[k] = ndp.get(k, 0) + cnt
        dp = ndp
    full = (1 << M) - 1
    return sum(cnt for (mask, _), cnt in dp.items() if mask == full)


def selftest():
    expected_A091299 = {0: 1, 1: 2, 2: 8, 3: 144, 4: 91392}
    expected_P2 = {1: 1, 2: 1, 3: 3, 4: 24, 5: 11854}
    for n in range(1, 6):
        tot = 0
        for c in range((n - 1) // 2 + 1):
            lbl, c_ord, M, adj, is_bridge = build_quotient(n, c)
            cnt = count_bruteforce_dp(M, adj, is_bridge)
            if c == 0:
                assert cnt == expected_A091299[n - 1], f"n={n} c=0 got {cnt}"
            assert (2 * cnt) % c_ord == 0
            tot += (2 * cnt) // c_ord
        assert tot == expected_P2[n], f"P_2({n}) got {tot}, expected {expected_P2[n]}"
    # Also verify quotient construction on n = 6 (simplicity, degree, |A_g|)
    for c in range(3):
        lbl, c_ord, M, adj, is_bridge = build_quotient(6, c)
        assert M == 32 and len(adj) == 32 and len(is_bridge) == 32
    print("prep_paths.py selftest: OK (Q_1..Q_5 exact P_2 and Q_6 quotients verified)")


def main():
    if len(sys.argv) < 2:
        sys.exit("Usage: prep_paths.py gen <n> | prep_paths.py selftest")
    cmd = sys.argv[1]
    if cmd == "selftest":
        selftest()
        return
    if cmd == "gen":
        n = int(sys.argv[2])
        jobs = [build_quotient(n, c) for c in range((n - 1) // 2 + 1)]
        print(f"{n} {len(jobs)}")
        for lbl, c_ord, M, adj, is_bridge in jobs:
            edges = []
            for u in range(M):
                for v in adj[u]:
                    if u < v:
                        edges.append((u, v))
            starts = [u for u in range(M) if is_bridge[u]]
            print(f"P {lbl} {c_ord} {M} {len(edges)} {len(starts)}")
            print(" ".join(str(u) for u in starts))
            print(" ".join(f"{u} {v}" for u, v in edges))
        return
    sys.exit(f"Unknown command: {cmd}")


if __name__ == "__main__":
    main()
