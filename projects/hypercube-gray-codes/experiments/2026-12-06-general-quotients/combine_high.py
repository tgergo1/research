#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Verify CRT exactness (mod 2^64 vs mod 2^61 - 1, Held-Karp DP where available, and exact 128-bit
IE on Q_10 cross-checked against independent 16-lane 32-bit SIMD on the dual reflection jobs) and
compute the exact high-order orbit counts for Q_8, Q_9, and Q_10 via the generalized Möbius formulas:
  - Q_8:  O_16(8)  (= O_16^{D_8}(8))  and O_8^{C_8}(8)
  - Q_9:  O_32(9)  (= O_32^{D_16}(9)) and O_16^{C_16}(9)
  - Q_10: O_32(10) (= O_32^{D_16}(10))
"""
from __future__ import annotations
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
P61 = (1 << 61) - 1


def read_rows(path: Path):
    rows = []
    for line in path.read_text().splitlines():
        f = line.split()
        if not f:
            continue
        rows.append((f[0], f[1], f[2], int(f[3])))
    return rows


def crt_exact(r_pow2: int, mod_pow2_bits: int, r_p: int, upper_bound_bits: int) -> int:
    """Reconstruct exact non-negative integer F < 2^upper_bound_bits from F mod 2^b and F mod P61."""
    mod2 = 1 << mod_pow2_bits
    assert mod_pow2_bits + 61 > upper_bound_bits
    # F = r_pow2 + mod2 * k, with r_pow2 + mod2 * k == r_p (mod P61)
    diff = (r_p - (r_pow2 % P61)) % P61
    inv_m2 = pow(mod2 % P61, -1, P61)
    k = (diff * inv_m2) % P61
    F = r_pow2 + mod2 * k
    assert F < (1 << upper_bound_bits), f"CRT value {F} exceeds 2^{upper_bound_bits}"
    return F


def verify_dih(n: int, rot_ord: int, mod64_file: str, modp_file: str, hk_file: str) -> int:
    r64 = read_rows(HERE / mod64_file)
    rp = read_rows(HERE / modp_file)
    rhk = read_rows(HERE / hk_file)
    assert len(r64) == len(rp) == len(rhk)
    M = (1 << n) // (2 * rot_ord)
    Nt = 1 << (n - 1)
    # Walk bound: Nt * n^(M - 1)
    bound_bits = (Nt * (n ** (M - 1))).bit_length() + 1
    tot = Fraction(0)
    print(f"=== Q_{n} Dihedral D_{rot_ord} (|Stab| = {2 * rot_ord}, M = {M}, walk bound < 2^{bound_bits}) ===")
    for (k1, l1, w1, v64), (k2, l2, w2, vp), (k3, l3, w3, vhk) in zip(r64, rp, rhk):
        assert (k1, l1, w1) == (k2, l2, w2) == (k3, l3, w3)
        F = crt_exact(v64, 64, vp, bound_bits)
        assert F == vhk, f"CRT {F} != Held-Karp {vhk} on {l1}"
        w_num, c_ord = map(int, w1.split("/"))
        contrib = Fraction(w_num * F, c_ord)
        tot += contrib
        print(f"  D {l1:<44} weight={w1:>8}  F={F:>12}  contrib={contrib}")
    print(f"  Sigma_D_{rot_ord}({n}) = {tot}")
    assert tot.denominator == 1 and tot >= 0
    return int(tot)


def verify_cyc(n: int, c_ord: int, mod64_file: str, modp_file: str) -> int:
    r64 = read_rows(HERE / mod64_file)
    rp = read_rows(HERE / modp_file)
    assert len(r64) == len(rp)
    M = (1 << n) // c_ord
    bound_bits = (n**M).bit_length() + 1
    tot = Fraction(0)
    print(f"=== Q_{n} Cyclic C_{c_ord} (|Stab| >= {c_ord}, M = {M}, cycle bound < 2^{bound_bits}) ===")
    for (k1, l1, w1, v64), (k2, l2, w2, vp) in zip(r64, rp):
        assert (k1, l1, w1) == (k2, l2, w2)
        # Note: in count_cyc_mt without MODP, (wa - wb) >> 2 determines F mod 2^62!
        F = crt_exact(v64 & ((1 << 62) - 1), 62, vp, bound_bits)
        nh = int(w1)
        contrib = Fraction(c_ord * F, nh)
        assert contrib.denominator == 1, f"Non-integer C contribution {contrib} on {l1}"
        tot += contrib
        print(f"  C {l1:<20} |N(H)|={nh:>6}  F={F:>20}  contrib={contrib}")
    print(f"  Sigma_C_{c_ord}({n}) = {tot}")
    assert tot.denominator == 1 and tot >= 0
    return int(tot)


def verify_dih_q10() -> int:
    M32 = (1 << 32) - 1
    r_i128 = read_rows(HERE / "dih_n10_r16_i128.txt")
    r_dual = read_rows(HERE / "dih_n10_r16_dual_mod32.txt")
    assert len(r_i128) == 2 and len(r_dual) == 2
    bound = 64 * (9 ** 31)
    print(f"\n=== Q_10 Dihedral D_16 (|Stab| = 32, M = 32, exact i128 bound 64*9^31 < 2^{bound.bit_length()} < 2^127) ===")
    tot = Fraction(0)
    for (_, lbl, wstr, F), (_, dlbl, dwstr, v32) in zip(r_i128, r_dual):
        assert wstr == dwstr, f"Weight mismatch {wstr} != {dwstr}"
        assert 0 <= F < bound, f"i128 value {F} out of range on {lbl}"
        assert (F & M32) == v32, f"Dual mod 2^32 mismatch: {lbl} ({F & M32}) != {dlbl} ({v32})"
        w_num, c_ord = map(int, wstr.split("/"))
        c_single = Fraction(w_num * F, c_ord)
        assert c_single.denominator == 1
        c_pair = 2 * c_single
        tot += c_pair
        print(f"  D {lbl:<40} weight={wstr:>6}  F={F:>20}  single={c_single}")
        print(f"  D {dlbl:<40} weight={dwstr:>6}  F={F:>20}  [verified == F mod 2^32 = {v32}]")
    print(f"  Sigma_D_16(10) = {tot}")
    assert tot.denominator == 1 and tot >= 0
    return int(tot)


def main():
    # 1. Q_8: O_16(8) and O_8^{C_8}(8)
    o16_q8 = verify_dih(8, 8, "dih_n8_r8_mod64.txt", "dih_n8_r8_modp.txt", "dih_n8_r8_hk.txt")
    sig_c8_q8 = verify_cyc(8, 8, "cyc_n8_r8_mod64.txt", "cyc_n8_r8_modp.txt")
    assert o16_q8 % 2 == 0, f"Expected O_16(8) even, got {o16_q8}"
    o8_c8_q8 = sig_c8_q8 - (o16_q8 // 2)
    print(f"\n==> Q_8 Summary:")
    print(f"    O_16(8) [all D_8]     = {o16_q8}")
    print(f"    O_8^{{C_8}}(8) [cyclic] = {o8_c8_q8}\n")

    # 2. Q_9: O_32(9) and O_16^{C_16}(9)
    o32_q9 = verify_dih(9, 16, "dih_n9_r16_mod64.txt", "dih_n9_r16_modp.txt", "dih_n9_r16_hk.txt")
    sig_c16_q9 = verify_cyc(9, 16, "cyc_n9_r16_mod64.txt", "cyc_n9_r16_modp.txt")
    assert o32_q9 % 2 == 0, f"Expected O_32(9) even, got {o32_q9}"
    o16_c16_q9 = sig_c16_q9 - (o32_q9 // 2)
    print(f"\n==> Q_9 Summary:")
    print(f"    O_32(9) [all D_16]      = {o32_q9}")
    print(f"    O_16^{{C_16}}(9) [cyclic] = {o16_c16_q9}")

    # 3. Q_10: O_32(10)
    o32_q10 = verify_dih_q10()
    print(f"\n==> Q_10 Summary:")
    print(f"    O_32(10) [all D_16]     = {o32_q10} (mod 64 = {o32_q10 % 64})")


if __name__ == "__main__":
    main()
