/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# Round 10, Theorem F: the arithmetic

No machines and no graphs: the bound of Lemma 8 at the level with `K^25 ≤ n ≤ K^(25 C₀)` and
`g = 3K⁸`, with `gP ≤ 29Δn`, `U ≤ 18Δn`, is at most `2^(C Δn/√(lg n)) τ`. Plan of the research
thread (`papers/hamiltonian-cycle-count-lean-plan.md`, part D), with other constants.
-/

@[expose] public noncomputable section

namespace Research.Projects.HamiltonianCycleCount.CountArith

open Real

/-- The constant of Theorem F. -/
def cst (C₀ C₁ E : ℕ) : ℕ :=
  75 * C₀ + 240 * E * C₀ + 25 * C₀ ^ 2 * (9 + 50 * C₀) + 1450 * C₀ + 25 * C₀ * C₁ * (6 + 25 * C₀) + 2

theorem two_pow_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- A natural number below `2^y` raised to the `m`-th power is below `2^(y m)`. -/
theorem npow_le {x y m : ℕ} (h : x ≤ 2 ^ y) : ((x : ℝ)) ^ m ≤ (2 : ℝ) ^ ((y * m : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _

set_option maxHeartbeats 2000000 in
theorem arith (K n Δ τ C₀ C₁ E P U L B' g : ℕ) (e : ℝ)
    (hK : 2 ≤ K) (hC₀ : 1 ≤ C₀) (hΔ : 1 ≤ Δ) (hτ : 1 ≤ τ) (hg : g = 3 * K ^ 8)
    (hn1 : K ^ 25 ≤ n) (hn2 : n ≤ K ^ (25 * C₀))
    (hgP : g * P ≤ 29 * (Δ * n)) (hU : U ≤ 18 * (Δ * n))
    (hL : (L : ℝ) ≤ ((U : ℝ) + g * P / K) / (K : ℝ) ^ 2 + 1)
    (hB' : B' ≤ 2 * g * P + K + g ^ 2) (hB'1 : 1 ≤ B')
    (he0 : 0 ≤ e) (he : e ≤ E / √(Real.logb 2 K)) :
    (((K : ℝ)) ^ g + ((⌈(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * L) *
        ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2)⌉₊ : ℕ) : ℝ) *
        (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * τ) * ((g : ℝ) * ((P : ℝ) + 1)) ^ C₁ ≤
      (2 : ℝ) ^ ((cst C₀ C₁ E : ℝ) * ((Δ : ℝ) * n) / √(Real.logb 2 n)) * τ := by
  -- basic sizes
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hK25 : K ^ 24 * K = K ^ 25 := by ring
  have hn : 2 ≤ n := le_trans (le_trans hK (Nat.le_self_pow (by norm_num) K)) hn1
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set D : ℕ := Δ * n with hD
  have hDn : n ≤ D := Nat.le_mul_of_pos_left n hΔ
  have hDr : (n : ℝ) ≤ D := by exact_mod_cast hDn
  have hDpos : (0 : ℝ) < D := by linarith
  -- logarithms
  set lK := Real.logb 2 K with hlK
  set ln := Real.logb 2 n with hln
  have hlK1 : 1 ≤ lK := by
    rw [hlK, Real.le_logb_iff_rpow_le (by norm_num) hKpos, Real.rpow_one]; exact hKr
  have hlKK : lK ≤ K := by
    rw [hlK, Real.logb_le_iff_le_rpow (by norm_num) hKpos, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hln_le : ln ≤ 25 * C₀ * lK := by
    have : ln ≤ Real.logb 2 ((K : ℝ) ^ (25 * C₀)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by exact_mod_cast hn2)
    rw [Real.logb_pow] at this; push_cast at this; linarith
  have hln1 : 1 ≤ ln := by
    rw [hln, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hnr
  set s := √ln with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hln1
  have hspos : (0 : ℝ) < s := by linarith
  have hsln : s ≤ ln := by
    rw [hs, Real.sqrt_le_left (by linarith)]; nlinarith
  have hsK : s ≤ 25 * C₀ * K := by
    have : (25 * C₀ : ℝ) * lK ≤ 25 * C₀ * K := by
      apply mul_le_mul_of_nonneg_left hlKK; positivity
    linarith
  have hsK' : s ≤ 5 * C₀ * √lK := by
    rw [hs, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    have hC : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
    nlinarith
  set R := (D : ℝ) / s with hR
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hspos, one_mul]
    have : ln ≤ n := by
      rw [hln, Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  -- F2 and F3
  have F2 : (D : ℝ) / √lK ≤ 5 * C₀ * R := by
    have hq : 0 < √lK := Real.sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ hq, hR]
    calc (D : ℝ) = D / s * s := by field_simp
      _ ≤ D / s * (5 * C₀ * √lK) := by gcongr
      _ = 5 * C₀ * (D / s) * √lK := by ring
  have F3 : (D : ℝ) / K ≤ 25 * C₀ * R := by
    rw [div_le_iff₀ hKpos, hR]
    calc (D : ℝ) = D / s * s := by field_simp
      _ ≤ D / s * (25 * C₀ * K) := by gcongr
      _ = 25 * C₀ * (D / s) * K := by ring
  have hΔK : ((Δ : ℝ)) * (K : ℝ) ^ 24 ≤ D / K := by
    rw [le_div_iff₀ hKpos]
    have : Δ * K ^ 24 * K ≤ D := by
      rw [hD, mul_assoc, hK25]; exact Nat.mul_le_mul_left _ hn1
    exact_mod_cast this
  have hpow : ∀ j ≤ 24, ((Δ : ℝ)) * (K : ℝ) ^ j ≤ 25 * C₀ * R := by
    intro j hj
    have : (K : ℝ) ^ j ≤ (K : ℝ) ^ 24 := pow_le_pow_right₀ (by linarith) hj
    have hΔr : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    nlinarith
  have hC0r : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  -- sizes in terms of D
  have hgK2 : g ^ 2 ≤ D := by
    have : 9 ≤ K ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left hK 9)
    have : g ^ 2 ≤ K ^ 25 := by
      rw [hg]; calc (3 * K ^ 8) ^ 2 = 9 * K ^ 16 := by ring
        _ ≤ K ^ 9 * K ^ 16 := Nat.mul_le_mul_right _ this
        _ = K ^ 25 := by ring
    omega
  have hKD : K ^ 2 ≤ D := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) (hn1.trans hDn)
  have hKD1 : K ≤ D := le_trans (Nat.le_self_pow (by norm_num) K) hKD
  have hgD : g ≤ D := le_trans (Nat.le_self_pow (by norm_num) g) hgK2
  have hK2L : (K : ℝ) ^ 2 * L ≤ 48 * D := by
    have h1 : (K : ℝ) ^ 2 * L ≤ U + g * P / K + K ^ 2 := by
      have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      calc (K : ℝ) ^ 2 * L ≤ (K : ℝ) ^ 2 * (((U : ℝ) + g * P / K) / (K : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hL hK2.le
        _ = U + g * P / K + K ^ 2 := by field_simp
    have h2 : (g : ℝ) * P / K ≤ g * P := div_le_self (by positivity) (by linarith)
    have h3 : ((g * P : ℕ) : ℝ) ≤ 29 * D := by exact_mod_cast hgP
    have h4 : (U : ℝ) ≤ 18 * D := by exact_mod_cast hU
    have h5 : ((K ^ 2 : ℕ) : ℝ) ≤ D := by exact_mod_cast hKD
    push_cast at h3 h5
    linarith
  have hLD : L ≤ 48 * D := by
    have : (L : ℝ) ≤ 48 * D := by
      have : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    exact_mod_cast this
  have hB'D : B' ≤ 60 * D := by
    have : 2 * g * P ≤ 58 * D := by
      calc 2 * g * P = 2 * (g * P) := by ring
        _ ≤ 58 * D := by omega
    omega
  -- powers of two
  set z := Δ + K * (25 * C₀) with hz
  have hDz : D ≤ 2 ^ z := by
    rw [hD, hz, pow_add, pow_mul]
    refine Nat.mul_le_mul (Nat.lt_two_pow_self).le (hn2.trans ?_)
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have hKLB : K * (L + B') ≤ 2 ^ (7 + 2 * z) := by
    calc K * (L + B') ≤ D * (108 * D) := Nat.mul_le_mul hKD1 (by omega)
      _ = 108 * (D * D) := by ring
      _ ≤ 2 ^ 7 * (2 ^ z * 2 ^ z) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hDz hDz)
      _ = 2 ^ (7 + 2 * z) := by ring
  have hgP1 : g * (P + 1) ≤ 2 ^ (5 + z) := by
    calc g * (P + 1) = g * P + g := by ring
      _ ≤ 32 * D := by omega
      _ ≤ 2 ^ 5 * 2 ^ z := Nat.mul_le_mul (by norm_num) hDz
      _ = 2 ^ (5 + z) := by ring
  -- the factors
  set a1 : ℝ := ((K * g : ℕ) : ℝ) with ha1def
  set a2 : ℝ := e * (K : ℝ) ^ 2 * L with ha2def
  set a3 : ℝ := (((7 + 2 * z) * (C₀ * K ^ 2) : ℕ) : ℝ) with ha3def
  set a4 : ℝ := 2 * (g : ℝ) * P / K with ha4def
  set a5 : ℝ := (((5 + z) * C₁ : ℕ) : ℝ) with ha5def
  have ha2 : 0 ≤ a2 := by positivity
  have ha4 : 0 ≤ a4 := by positivity
  have f1 : (K : ℝ) ^ g ≤ (2 : ℝ) ^ a1 := npow_le (Nat.lt_two_pow_self).le
  have f3 : ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2) ≤ (2 : ℝ) ^ a3 := by
    have := npow_le (m := C₀ * K ^ 2) hKLB
    rw [Nat.cast_mul, Nat.cast_add] at this; exact this
  have f5 : ((g : ℝ) * ((P : ℝ) + 1)) ^ C₁ ≤ (2 : ℝ) ^ a5 := by
    have := npow_le (m := C₁) hgP1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this; exact this
  have hbd1 : 1 ≤ (2 : ℝ) ^ a2 * ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2) := by
    have h1 : 1 ≤ (2 : ℝ) ^ a2 := Real.one_le_rpow (by norm_num) ha2
    have h2 : 1 ≤ ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2) := by
      apply one_le_pow₀
      have : 1 ≤ K * (L + B') := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hceil : ((⌈(2 : ℝ) ^ a2 * ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2)⌉₊ : ℕ) : ℝ) ≤
      2 * ((2 : ℝ) ^ a2 * (2 : ℝ) ^ a3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ a2 *
      ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2))
    have h2 : (2 : ℝ) ^ a2 * ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2) ≤ (2 : ℝ) ^ a2 * (2 : ℝ) ^ a3 :=
      mul_le_mul_of_nonneg_left f3 (by positivity)
    linarith only [this, hbd1, h2]
  -- each exponent is a multiple of R
  have hΔK1 : (1 : ℝ) ≤ Δ * K := one_le_mul_of_one_le_of_one_le hΔr (by linarith only [hKr])
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hC00 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  have p1 : a1 ≤ 75 * C₀ * R := by
    have e1 : a1 = 3 * (K : ℝ) ^ 9 := by rw [ha1def]; rw [hg]; push_cast; ring
    rw [e1]
    have h := hpow 9 (by norm_num)
    have : (K : ℝ) ^ 9 ≤ Δ * K ^ 9 := le_mul_of_one_le_left (by positivity) hΔr
    linarith only [h, this]
  have p2 : a2 ≤ 240 * E * C₀ * R := by
    have hE0 : 0 ≤ (E : ℝ) / √lK := by positivity
    have hE1 : (0 : ℝ) ≤ 48 * E := by positivity
    calc a2 = e * ((K : ℝ) ^ 2 * L) := by rw [ha2def]; ring
      _ ≤ (E / √lK) * (48 * D) := mul_le_mul he hK2L (by positivity) hE0
      _ = 48 * E * (D / √lK) := by ring
      _ ≤ 48 * E * (5 * C₀ * R) := mul_le_mul_of_nonneg_left F2 hE1
      _ = 240 * E * C₀ * R := by ring
  have p3 : a3 ≤ 25 * C₀ ^ 2 * (9 + 50 * C₀) * R := by
    have e3 : a3 = (7 + 2 * ((Δ : ℝ) + K * (25 * C₀))) * (C₀ * (K : ℝ) ^ 2) := by
      rw [ha3def, hz]; push_cast; ring
    rw [e3]
    have hk : 7 + 2 * ((Δ : ℝ) + K * (25 * C₀)) ≤ (9 + 50 * C₀) * (Δ * K) := by
      have : (Δ : ℝ) ≤ Δ * K := le_mul_of_one_le_right hΔ0 (by linarith)
      have : (C₀ : ℝ) * K ≤ C₀ * (Δ * K) := by
        have : (K : ℝ) ≤ Δ * K := le_mul_of_one_le_left hKpos.le hΔr
        exact mul_le_mul_of_nonneg_left this hC00
      nlinarith only [this, ‹(Δ : ℝ) ≤ Δ * K›, hΔK1, hC00]
    have h3 := hpow 3 (by norm_num)
    have hc : (0 : ℝ) ≤ C₀ * (K : ℝ) ^ 2 := by positivity
    calc (7 + 2 * ((Δ : ℝ) + K * (25 * C₀))) * (C₀ * (K : ℝ) ^ 2)
        ≤ (9 + 50 * C₀) * (Δ * K) * (C₀ * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hk hc
      _ = C₀ * (9 + 50 * C₀) * (Δ * (K : ℝ) ^ 3) := by ring
      _ ≤ C₀ * (9 + 50 * C₀) * (25 * C₀ * R) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 25 * C₀ ^ 2 * (9 + 50 * C₀) * R := by ring
  have p4 : a4 ≤ 1450 * C₀ * R := by
    have h : ((g * P : ℕ) : ℝ) ≤ 29 * D := by exact_mod_cast hgP
    push_cast at h
    calc a4 = 2 * ((g : ℝ) * P) / K := by rw [ha4def]; ring
      _ ≤ 2 * (29 * D) / K := by gcongr
      _ = 58 * (D / K) := by ring
      _ ≤ 58 * (25 * C₀ * R) := by gcongr
      _ = 1450 * C₀ * R := by ring
  have p5 : a5 ≤ 25 * C₀ * C₁ * (6 + 25 * C₀) * R := by
    have e5 : a5 = (5 + ((Δ : ℝ) + K * (25 * C₀))) * C₁ := by rw [ha5def, hz]; push_cast; ring
    rw [e5]
    have hk : 5 + ((Δ : ℝ) + K * (25 * C₀)) ≤ (6 + 25 * C₀) * (Δ * K) := by
      have : (Δ : ℝ) ≤ Δ * K := le_mul_of_one_le_right hΔ0 (by linarith)
      have : (C₀ : ℝ) * K ≤ C₀ * (Δ * K) := by
        have : (K : ℝ) ≤ Δ * K := le_mul_of_one_le_left hKpos.le hΔr
        exact mul_le_mul_of_nonneg_left this hC00
      nlinarith only [this, ‹(Δ : ℝ) ≤ Δ * K›, hΔK1, hC00]
    have h1 := hpow 1 (by norm_num)
    rw [pow_one] at h1
    have hC1 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
    calc (5 + ((Δ : ℝ) + K * (25 * C₀))) * C₁ ≤ (6 + 25 * C₀) * (Δ * K) * C₁ :=
          mul_le_mul_of_nonneg_right hk hC1
      _ ≤ (6 + 25 * C₀) * (25 * C₀ * R) * C₁ := by gcongr
      _ = 25 * C₀ * C₁ * (6 + 25 * C₀) * R := by ring
  have hsum : a1 + a2 + a3 + a4 + a5 + 2 ≤ (cst C₀ C₁ E : ℝ) * R := by
    simp only [cst]; push_cast
    nlinarith only [p1, p2, p3, p4, p5, hR1]
  -- putting the factors together
  have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ a1 := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have ha3 : (1 : ℝ) ≤ (2 : ℝ) ^ a3 := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have ha2' : (1 : ℝ) ≤ (2 : ℝ) ^ a2 := Real.one_le_rpow (by norm_num) ha2
  have ha4' : (1 : ℝ) ≤ (2 : ℝ) ^ a4 := Real.one_le_rpow (by norm_num) ha4
  have ha5 : (0 : ℝ) ≤ (2 : ℝ) ^ a5 := by positivity
  have hτr : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hsplit : (2 : ℝ) ^ (a1 + a2 + a3 + a4 + a5 + 2) =
      (2 : ℝ) ^ a1 * ((2 : ℝ) ^ a2 * (2 : ℝ) ^ a3 * (2 : ℝ) ^ a4) * (2 : ℝ) ^ a5 * 4 := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [Real.rpow_add h2, Real.rpow_add h2, Real.rpow_add h2, Real.rpow_add h2, Real.rpow_add h2,
      Real.rpow_two]
    ring
  have hRe : (cst C₀ C₁ E : ℝ) * ((Δ : ℝ) * n) / √(Real.logb 2 n) = (cst C₀ C₁ E : ℝ) * R := by
    rw [hR, hs, hln, hD]; push_cast; ring
  rw [hRe]
  set X := (2 : ℝ) ^ a2 * (2 : ℝ) ^ a3 * (2 : ℝ) ^ a4 with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha2' ha3) ha4'
  have hfirst : (K : ℝ) ^ g + ((⌈(2 : ℝ) ^ a2 * ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2)⌉₊ : ℕ) : ℝ) *
      (2 : ℝ) ^ a4 * τ ≤ (2 : ℝ) ^ a1 * X * 4 * τ := by
    have h2 : ((⌈(2 : ℝ) ^ a2 * ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2)⌉₊ : ℕ) : ℝ) *
        (2 : ℝ) ^ a4 * τ ≤ 2 * X * τ := by
      have := mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a4)
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ τ)
      rw [hX]; linarith only [this]
    have hA : (2 : ℝ) ^ a1 ≤ (2 : ℝ) ^ a1 * X * τ := by
      have : (1 : ℝ) ≤ X * τ := one_le_mul_of_one_le_of_one_le hX1 hτr
      nlinarith only [this, ha1]
    have hB : 2 * X * τ ≤ 2 * ((2 : ℝ) ^ a1 * X * τ) := by
      have : 0 ≤ X * τ := by positivity
      nlinarith only [this, ha1]
    nlinarith only [f1, h2, hA, hB]
  calc ((K : ℝ) ^ g + ((⌈(2 : ℝ) ^ a2 * ((K : ℝ) * ((L : ℝ) + B')) ^ (C₀ * K ^ 2)⌉₊ : ℕ) : ℝ) *
        (2 : ℝ) ^ a4 * τ) * ((g : ℝ) * ((P : ℝ) + 1)) ^ C₁
      ≤ ((2 : ℝ) ^ a1 * X * 4 * τ) * (2 : ℝ) ^ a5 :=
        mul_le_mul hfirst f5 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (a1 + a2 + a3 + a4 + a5 + 2) * τ := by rw [hsplit, hX]; ring
    _ ≤ (2 : ℝ) ^ ((cst C₀ C₁ E : ℝ) * R) * τ :=
        mul_le_mul_of_nonneg_right (two_pow_le hsum) (by positivity)

end Research.Projects.HamiltonianCycleCount.CountArith

end
