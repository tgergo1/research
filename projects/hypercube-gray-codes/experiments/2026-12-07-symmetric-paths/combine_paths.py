#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""CRT-reconstruct exact fixed-point counts Fix_{P(Q_n)}(g) for 1 <= n <= 6 from two
independent algorithms:
  1. `path_ie_mt.c` (`mod 2^64` and `mod (2^61 - 1)`, CRT > 2^125);
  2. `path_ie_v16.c` (`mod 2^32`, `mod 268435399`, `mod 268435367`, CRT > 2^87.9).

Verifies exact equality across both independent CRT reconstructions and against A091299(n-1)
on every c = 0 class `(1+)^(n-1)(1-)`, checks integer divisibility 2 * Fix(g) / |C_{B_n}(g)|,
and computes P_2(n), P_1(n), and P(n) = P_1(n) + P_2(n).
"""
from __future__ import annotations
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
P61 = (1 << 61) - 1
P1 = 268435399
P2 = 268435367

A091299 = {
    0: 1,
    1: 2,
    2: 8,
    3: 144,
    4: 91392,
    5: 187499658240,
}

A284673 = {
    1: 1,
    2: 4,
    3: 72,
    4: 45696,
    5: 93749829120,
}


def read_rows(path: Path):
    rows = []
    for line in path.read_text().splitlines():
        f = line.split()
        if not f:
            continue
        rows.append((f[0], f[1], int(f[2]), int(f[3])))
    return rows


def crt_general(residues_and_moduli: list[tuple[int, int]]) -> int:
    x, m = 0, 1
    for r, mod in residues_and_moduli:
        k = ((r - x) % mod) * pow(m % mod, -1, mod) % mod
        x += m * k
        m *= mod
    return x


def main():
    print("Symmetry-orbit enumeration of undirected Hamiltonian paths of Q_n (1 <= n <= 6)")
    print("=" * 80)
    for n in range(1, 7):
        M = 1 << (n - 1)
        upper = M * (n ** max(0, M - 1))
        r64 = read_rows(HERE / f"path_n{n}_mod64.txt")
        rp = read_rows(HERE / f"path_n{n}_modp.txt")
        rv0 = read_rows(HERE / f"path_n{n}_v16_m32.txt")
        rv1 = read_rows(HERE / f"path_n{n}_v16_p1.txt")
        rv2 = read_rows(HERE / f"path_n{n}_v16_p2.txt")
        assert len(r64) == len(rp) == len(rv0) == len(rv1) == len(rv2)

        print(f"\n=== Q_{n} (|B_{n}|/2 = {2**(n-1)*math.factorial(n)}, M = {M}, walk bound <= {upper} < 2^{upper.bit_length()}) ===")
        assert (1 << 64) * P61 > upper
        assert (1 << 32) * P1 * P2 > upper

        tot = Fraction(0)
        for idx, (a, b, c0, c1, c2) in enumerate(zip(r64, rp, rv0, rv1, rv2)):
            assert a[:3] == b[:3] == c0[:3] == c1[:3] == c2[:3]
            kind, lbl, c_ord = a[0], a[1], a[2]
            F_mt = crt_general([(a[3], 1 << 64), (b[3], P61)])
            F_v16 = crt_general([(c0[3], 1 << 32), (c1[3], P1), (c2[3], P2)])
            assert F_mt <= upper and F_v16 <= upper
            assert F_mt == F_v16, f"Solver mismatch on n={n} {lbl}: {F_mt} vs {F_v16}"
            if idx == 0:
                assert F_mt == A091299[n - 1], f"A091299({n-1}) mismatch: {F_mt} vs {A091299[n-1]}"
            contrib = Fraction(2 * F_mt, c_ord)
            assert contrib.denominator == 1, f"Non-integer contribution {contrib} on {lbl}"
            tot += contrib
            print(f"  {kind} {lbl:<14} |C(g)|={c_ord:>6}  Fix_P(g)={F_mt:>26}  orbits={int(contrib):>22}")

        P2_n = int(tot)
        print(f"  Total reversible path orbits P_2({n}) = {P2_n} (parity: {'EVEN' if P2_n % 2 == 0 else 'ODD'})")
        if n in A284673:
            denom = (1 << (n - 1)) * math.factorial(n)
            assert A284673[n] % denom == 0
            q = A284673[n] // denom
            assert (q - P2_n) % 2 == 0
            P1_n = (q - P2_n) // 2
            print(f"  Rigid path orbits            P_1({n}) = {P1_n}")
            print(f"  Total path orbits            P({n})   = {P1_n + P2_n}")


if __name__ == "__main__":
    main()
