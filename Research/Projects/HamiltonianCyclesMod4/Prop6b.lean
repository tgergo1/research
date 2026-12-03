/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Prop6

/-!
# Proposition R9, part 2, and Corollary R14, part 4

For `m` even and an edge `c = u a1`, the number `HC/2` has the parity of `Q(c)`: the number of
perfect matchings through `c` whose complement consists of exactly two cycles, both of length
divisible by 4 (`prop6_Q`). With the formula modulo 4 this gives the parity of `Q(c)`
(`Q_parity`, `Q_even`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {col : V → Bool}
  {u v w z t a1 a2 a3 : V} {p q r p' q' : V → V} {m : ℕ} {l : List V}

/-! ### The length of a cycle -/

/-- The number of vertices on the cycle of `z`. -/
def clen (col : V → Bool) (B : Finset V) (p q : V → V) (z : V) : ℕ :=
  (B.filter fun w => (gamP col p q).SameCycle z w).card

lemma clen_congr (hs : ∀ w t, (gamP col p' q').SameCycle w t ↔ (gamP col p q).SameCycle w t)
    (z : V) : clen col B p' q' z = clen col B p q z := by
  unfold clen
  congr 1
  apply Finset.filter_congr
  intro w _
  exact hs z w

lemma clen_even (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (z : V) :
    Even (clen col B p q z) := by
  have := even_ncard_of_involution {w | w ∈ B ∧ (gamP col p q).SameCycle z w} (Set.toFinite _) p
    (fun w hw => ⟨hp.mem w hw.1, (same_pq h hp hq hw.2).1⟩) (fun w _ => hp.inv w)
    (fun w hw => hp.ne hw.1)
  rw [clen, ← Set.ncard_coe_finset]
  convert this using 2
  ext w
  simp

lemma clen_add (hF : Fx B u z (gamP col p q)) (hne : ¬ (gamP col p q).SameCycle u z) :
    clen col B p q u + clen col B p q z = B.card := by
  have k := Finset.card_filter_add_card_filter_not (s := B)
    (fun w => (gamP col p q).SameCycle u w)
  have e : (B.filter fun w => ¬ (gamP col p q).SameCycle u w) =
      B.filter fun w => (gamP col p q).SameCycle z w := by
    apply Finset.filter_congr
    intro w hw
    constructor
    · intro k1
      exact (hF w hw).resolve_left k1
    · intro k1 k2
      exact hne (k2.trans k1.symm)
  unfold clen
  rw [← k, e]

/-! ### The effect of a swap on the other two signs -/

lemma units_solve (x y a c : ℤˣ) (t : x * y * (a * c) = a) : y = x * c := by
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    first
      | rfl
      | (exfalso; revert t; decide)

/-- The alternating permutation of `p` and of `p` swapped with `q` on the cycle of `z`: that
cycle, and the transpositions of `p` elsewhere. -/
lemma sign_mix (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hm : B.card = 2 * m)
    (hz : z ∈ B) {ℓ : ℕ} (hℓ : clen col B p q z = 2 * ℓ) :
    Equiv.Perm.sign (gamP col p (ksp col z p q)) = (-1) ^ m * (-1) ^ (ℓ + 1) := by
  have hinv : Function.Involutive
      (fun w => if (gamP col p q).SameCycle z w then w else p w) := by
    intro w
    by_cases hw : (gamP col p q).SameCycle z w
    · dsimp only
      rw [ite_eq_left hw, ite_eq_left hw]
    · have hpw : ¬ (gamP col p q).SameCycle z (p w) := fun k => hw (by
        have := (same_pq h hp hq k).1
        rwa [hp.inv] at this)
      dsimp only
      rw [ite_eq_right hw, ite_eq_right hpw, hp.inv]
  have e : gamP col p (ksp col z p q) =
      (gamP col p q).cycleOf z * Function.Involutive.toPerm _ hinv := by
    ext w
    rw [gamP_apply h hp (MF_ksp h hp hq), Equiv.Perm.mul_apply,
      Function.Involutive.coe_toPerm, Equiv.Perm.cycleOf_apply]
    by_cases hw : (gamP col p q).SameCycle z w
    · rw [ite_eq_left hw, ite_eq_left hw, gamP_apply h hp hq]
      unfold gam
      rw [(ksp_on hw).1]
    · have hpw : ¬ (gamP col p q).SameCycle z (p w) := fun k => hw (by
        have := (same_pq h hp hq k).1
        rwa [hp.inv] at this)
      rw [ite_eq_right hw, ite_eq_right hpw]
      unfold gam
      rw [(ksp_off hw).1]
      split_ifs <;> rfl
  have s1 : Equiv.Perm.sign ((gamP col p q).cycleOf z) = -1 := by
    rw [(Equiv.Perm.isCycle_cycleOf _ (gamP_ne h hp hq hz)).sign]
    have : ((gamP col p q).cycleOf z).support =
        B.filter fun w => (gamP col p q).SameCycle z w := by
      ext w
      rw [Equiv.Perm.mem_support_cycleOf_iff, Finset.mem_filter]
      constructor
      · rintro ⟨hs, -⟩
        exact ⟨sameCycle_mem h hp hq hz hs, hs⟩
      · rintro ⟨-, hs⟩
        exact ⟨hs, Equiv.Perm.mem_support.2 (gamP_ne h hp hq hz)⟩
    rw [this]
    have hc : (B.filter fun w => (gamP col p q).SameCycle z w).card = 2 * ℓ := hℓ
    rw [hc, pow_mul]
    simp
  have hsup : (Function.Involutive.toPerm _ hinv).support =
      B.filter fun w => ¬ (gamP col p q).SameCycle z w := by
    ext w
    rw [Equiv.Perm.mem_support, Function.Involutive.coe_toPerm, Finset.mem_filter]
    by_cases hw : (gamP col p q).SameCycle z w
    · rw [ite_eq_left hw]
      simp [hw]
    · rw [ite_eq_right hw]
      by_cases hwB : w ∈ B
      · simp [hw, hwB, hp.ne hwB]
      · simp [hwB, hp.out w hwB]
  have hcard : (B.filter fun w => ¬ (gamP col p q).SameCycle z w).card + 2 * ℓ = 2 * m := by
    have k := Finset.card_filter_add_card_filter_not (s := B)
      (fun w => (gamP col p q).SameCycle z w)
    have hc : (B.filter fun w => (gamP col p q).SameCycle z w).card = 2 * ℓ := hℓ
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = ℓ + k := Nat.exists_eq_add_of_le (by omega)
  have s2 : Equiv.Perm.sign (Function.Involutive.toPerm _ hinv) = (-1) ^ k := by
    by_cases hne : (B.filter fun w => ¬ (gamP col p q).SameCycle z w).Nonempty
    · exact sign_invol _ (fun v => hinv v) hsup (by omega) hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Equiv.Perm.support_eq_empty_iff] at hsup
      rw [hne, Finset.card_empty] at hcard
      have : k = 0 := by omega
      rw [hsup, this]
      simp
  rw [e, map_mul, s1, s2, pow_add, pow_succ]
  have hsq : ((-1 : ℤˣ) ^ ℓ) * (-1) ^ ℓ = 1 := Int.units_mul_self _
  calc -1 * (-1 : ℤˣ) ^ k = ((-1) ^ ℓ * (-1) ^ ℓ) * (-1 * (-1) ^ k) := by rw [hsq, one_mul]
    _ = (-1) ^ ℓ * (-1) ^ k * ((-1) ^ ℓ * -1) := by
      simp only [mul_comm, mul_left_comm, mul_assoc]

lemma ksq_eq_ksp (h : CB H B col) (hp : MF H B p) (hq : MF H B q) :
    ksq col z p q = ksp col z q p := by
  funext w
  unfold ksq ksp
  rw [← gamP_inv h hp hq]
  simp only [Equiv.Perm.sameCycle_inv]

lemma clen_comm (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (z : V) :
    clen col B q p z = clen col B p q z := by
  apply clen_congr
  intro w t
  rw [← gamP_inv h hp hq]
  exact Equiv.Perm.sameCycle_inv

/-- A swap on a cycle with `2ℓ` vertices multiplies the signs of the two other pairs of
matchings by `(-1)^(ℓ+1)`. -/
lemma swap_sign (h : CB H B col) (hr : MF H B r) (hp : MF H B p) (hq : MF H B q)
    (hm : B.card = 2 * m) (hz : z ∈ B) :
    Equiv.Perm.sign (gamP col r (ksp col z p q)) =
        Equiv.Perm.sign (gamP col r p) * (-1) ^ (clen col B p q z / 2 + 1) ∧
      Equiv.Perm.sign (gamP col r (ksq col z p q)) =
        Equiv.Perm.sign (gamP col r q) * (-1) ^ (clen col B p q z / 2 + 1) := by
  obtain ⟨ℓ, hℓ⟩ := clen_even h hp hq z
  have hℓ' : clen col B p q z = 2 * ℓ := by omega
  have hdiv : clen col B p q z / 2 = ℓ := by omega
  rw [hdiv]
  constructor
  · have t := sign_triple h hr hp (MF_ksp (z := z) h hp hq) hm ⟨z, hz⟩
    rw [sign_mix h hp hq hm hz hℓ'] at t
    exact units_solve _ _ _ _ t
  · have t := sign_triple h hr hq (MF_ksp (z := z) h hq hp) hm ⟨z, hz⟩
    rw [sign_mix h hq hp hm hz (by rw [clen_comm h hp hq]; exact hℓ')] at t
    rw [ksq_eq_ksp h hp hq]
    exact units_solve _ _ _ _ t

/-! ### Two colourings with the same first matching -/

lemma agree_cycle {g g' : Equiv.Perm V} (hcl : ∀ w, g' w = g w ∨ g' w = g⁻¹ w)
    (hsq : ∀ w, g' (g' w) = w → g' w = w) {z : V} (hz : g' z = g z) :
    ∀ t, g.SameCycle z t → g' t = g t := by
  have key : ∀ n : ℕ, g' ((g ^ n) z) = g ((g ^ n) z) := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases hcl (g ((g ^ n) z)) with k | k
      · exact k
      · have k : g' (g ((g ^ n) z)) = (g ^ n) z := by simpa using k
        have e1 : g' (g' ((g ^ n) z)) = (g ^ n) z := by rw [ih, k]
        have e2 := hsq _ e1
        rw [ih] at e2
        rw [k, e2, e2]
  intro t ht
  obtain ⟨i, -, -, hi⟩ := ht.exists_pow_eq g
  rw [← hi]
  exact key i

lemma agree_cycle_inv {g g' : Equiv.Perm V} (hcl : ∀ w, g' w = g w ∨ g' w = g⁻¹ w)
    (hsq : ∀ w, g' (g' w) = w → g' w = w) {z : V} (hz : g' z = g⁻¹ z) :
    ∀ t, g.SameCycle z t → g' t = g⁻¹ t := by
  intro t ht
  exact agree_cycle (g := g⁻¹) (fun w => by rw [inv_inv]; exact (hcl w).symm) hsq hz t
    (Equiv.Perm.sameCycle_inv.2 ht)

lemma nb_of_EC {φ : Tri V} (h : CB H B col) (hφ : EC H B φ) (hw : w ∈ B) :
    nb H B w = {φ.1 w, φ.2.1 w, φ.2.2 w} := by
  have hφ0 := hφ
  obtain ⟨ha, hb, hc, hd⟩ := hφ
  obtain ⟨t, ht1, ht2, hN⟩ := card_three_of_two (h.cubic w hw)
    (mem_nb.2 ⟨hb.mem w hw, hb.adj w hw⟩) (mem_nb.2 ⟨hc.mem w hw, hc.adj w hw⟩) (hd w hw).2.2
  have := ec_third hφ0 hw hN rfl rfl
  rw [hN, this]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma gamP_sq_ne (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hd : ∀ w ∈ B, p w ≠ q w)
    (hw : w ∈ B) : gamP col p q (gamP col p q w) ≠ w := by
  intro e
  have e' : gamP col p q w = (gamP col p q)⁻¹ w := Equiv.Perm.eq_inv_iff_eq.2 e
  rw [gamP_apply h hp hq, gamP_inv_apply h hp hq] at e'
  unfold gam at e'
  by_cases hc : col w = true
  · rw [ite_eq_left hc, ite_eq_left hc] at e'
    exact hd w hw e'
  · rw [ite_eq_right hc, ite_eq_right hc] at e'
    exact hd w hw e'.symm

lemma rigid_cl (h : CB H B col) (hφ : EC H B (r, p, q)) (hφ' : EC H B (r, p', q')) (w : V) :
    gamP col p' q' w = gamP col p q w ∨ gamP col p' q' w = (gamP col p q)⁻¹ w := by
  have hp : MF H B p := hφ.2.1
  have hq : MF H B q := hφ.2.2.1
  have hp' : MF H B p' := hφ'.2.1
  have hq' : MF H B q' := hφ'.2.2.1
  by_cases hw : w ∈ B
  · have N := nb_of_EC h hφ hw
    dsimp only at N
    have m1 : p' w ∈ nb H B w := mem_nb.2 ⟨hp'.mem w hw, hp'.adj w hw⟩
    have m2 : q' w ∈ nb H B w := mem_nb.2 ⟨hq'.mem w hw, hq'.adj w hw⟩
    rw [N] at m1 m2
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    have d := hφ'.2.2.2 w hw
    dsimp only at d
    have m1' : p' w = p w ∨ p' w = q w := m1.resolve_left (fun k => d.1 k.symm)
    have m2' : q' w = p w ∨ q' w = q w := m2.resolve_left (fun k => d.2.1 k.symm)
    rw [gamP_apply h hp' hq', gamP_apply h hp hq, gamP_inv_apply h hp hq]
    unfold gam
    by_cases hc : col w = true
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
      exact m1'
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
      exact m2'.symm
  · left
    rw [gamP_out h hp' hq' hw, gamP_out h hp hq hw]

/-- Two colourings in normal form at `u` with the same first matching, whose other two
matchings form two cycles, are equal or differ by the swap on the cycle that avoids `u`. -/
lemma rigid (h : CB H B col) (hN : (r, p, q) ∈ NN H B u u a1 a2 a3 a1 a2 a3)
    (hN' : (r, p', q') ∈ NN H B u u a1 a2 a3 a1 a2 a3) (hu : u ∈ B)
    (hF : Fx B u z (gamP col p q)) :
    (r, p', q') = (r, p, q) ∨ (r, p', q') = (r, ksp col z p q, ksq col z p q) := by
  have hp : MF H B p := hN.1.2.1
  have hq : MF H B q := hN.1.2.2.1
  have hp' : MF H B p' := hN'.1.2.1
  have hq' : MF H B q' := hN'.1.2.2.1
  have hcl := rigid_cl (col := col) h hN.1 hN'.1
  have hsq : ∀ w, gamP col p' q' (gamP col p' q' w) = w → gamP col p' q' w = w := by
    intro w e
    by_cases hw : w ∈ B
    · exact absurd e (gamP_sq_ne h hp' hq' (fun x hx => (hN'.1.2.2.2 x hx).2.2) hw)
    · exact gamP_out h hp' hq' hw
  have e2 : p u = a2 := hN.2.2.1
  have e3 : q u = a3 := hN.2.2.2.1
  have e2' : p' u = a2 := hN'.2.2.1
  have e3' : q' u = a3 := hN'.2.2.2.1
  have hgu : gamP col p' q' u = gamP col p q u := by
    rw [gamP_apply h hp' hq', gamP_apply h hp hq]
    unfold gam
    rw [e2, e3, e2', e3']
  have on_u := agree_cycle hcl hsq hgu
  rcases hcl z with k | k
  · left
    have on_z := agree_cycle hcl hsq k
    have : gamP col p' q' = gamP col p q := by
      ext w
      by_cases hw : w ∈ B
      · rcases hF w hw with s | s
        · exact on_u w s
        · exact on_z w s
      · rw [gamP_out h hp' hq' hw, gamP_out h hp hq hw]
    exact ec_ext h hN'.1 hN.1 this
  · right
    have on_z := agree_cycle_inv hcl hsq k
    have hzu : ¬ (gamP col p q).SameCycle z u := by
      intro s
      have k1 := on_u u (Equiv.Perm.SameCycle.refl _ _)
      have k2 := on_z u s
      have k3 : gamP col p q u = (gamP col p q)⁻¹ u := k1.symm.trans k2
      exact gamP_sq_ne h hp hq (fun x hx => (hN.1.2.2.2 x hx).2.2) hu
        (Equiv.Perm.eq_inv_iff_eq.1 k3)
    have hsw := NN_swap h hN hzu
    have : gamP col p' q' = gamP col (ksp col z p q) (ksq col z p q) := by
      ext w
      rw [gamP_ksp h hp hq]
      by_cases hw : (gamP col p q).SameCycle z w
      · rw [ite_eq_left hw]
        exact on_z w hw
      · rw [ite_eq_right hw]
        by_cases hwB : w ∈ B
        · rcases hF w hwB with s | s
          · exact on_u w s
          · exact absurd s hw
        · rw [gamP_out h hp' hq' hwB, gamP_out h hp hq hwB]
    exact ec_ext h hN'.1 hsw.1 this

/-! ### The swap on the chosen cycle -/

/-- The swap on the chosen cycle that avoids `u`. -/
def sg (col : V → Bool) (B : Finset V) (u : V) (φ : Tri V) : Tri V :=
  (φ.1, ksp col (Z1 col B u φ.2.1 φ.2.2) φ.2.1 φ.2.2,
    ksq col (Z1 col B u φ.2.1 φ.2.2) φ.2.1 φ.2.2)

/-- The class of a colouring whose last two matchings form an even number of cycles: `t` says
whether there are more than two cycles, `d` whether the chosen cycle has length divisible
by 4. -/
def KK (col : V → Bool) (B : Finset V) (u : V) (t d : Prop) (φ : Tri V) : Prop :=
  ((T2 col B u φ.2.1 φ.2.2).Nonempty ↔ t) ∧ Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
    (4 ∣ clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2) ↔ d)

lemma T2_empty_iff : ¬ (T2 col B u p q).Nonempty ↔
    Fx B u (Z1 col B u p q) (gamP col p q) := by
  constructor
  · intro hT w hw
    by_contra hcon
    push Not at hcon
    exact hT ⟨w, Finset.mem_filter.2 ⟨hw, hcon.1, hcon.2⟩⟩
  · rintro hF ⟨w, hw⟩
    rw [T2, Finset.mem_filter] at hw
    rcases hF w hw.1 with k | k
    · exact hw.2.1 k
    · exact hw.2.2 k

section sgsec

variable (h : CB H B col) (hm : B.card = 2 * m) (hu : u ∈ B) {φ : Tri V} {td dd : Prop}

include h hm hu in
lemma KK_TT (hN : φ ∈ NN H B u u a1 a2 a3 a1 a2 a3) (hK : KK col B u td dd φ) :
    (TT col B u u φ.2.1 φ.2.2).Nonempty := by
  rw [← not_Fx_iff]
  intro hF
  have := sign_full h hN.1.2.1 hN.1.2.2.1 hm hu hF (Equiv.Perm.SameCycle.refl _ _)
  rw [hK.2.1] at this
  exact absurd this (by decide)

include h hm in
lemma sg_spec (hN : φ ∈ NN H B u u a1 a2 a3 a1 a2 a3)
    (hT : (TT col B u u φ.2.1 φ.2.2).Nonempty) :
    sg col B u φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ sg col B u (sg col B u φ) = φ ∧
      sg col B u φ ≠ φ ∧
      (∀ t d : Prop, KK col B u t d φ → KK col B u t d (sg col B u φ)) ∧
      Equiv.Perm.sign (gamP col (sg col B u φ).1 (sg col B u φ).2.2) =
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) *
          (-1) ^ (clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2) / 2 + 1) := by
  obtain ⟨fa, fb, fc⟩ := φ
  have hb : MF H B fb := hN.1.2.1
  have hc : MF H B fc := hN.1.2.2.1
  obtain ⟨k1, k2, -⟩ := zz_spec hT
  have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z1 col B u fb fc) h hb hc)
  refine ⟨NN_swap h hN (fun k => k2 k.symm), ?_, ?_, ?_, ?_⟩
  · unfold sg
    dsimp only
    rw [zc.1, (ksp_ksp h hb hc).1, (ksp_ksp h hb hc).2]
  · intro e
    have e' : ksp col (Z1 col B u fb fc) fb fc = fb := congrArg (fun φ : Tri V => φ.2.1) e
    have := congrFun e' (Z1 col B u fb fc)
    rw [(ksp_on (Equiv.Perm.SameCycle.refl (gamP col fb fc) (Z1 col B u fb fc))).1] at this
    exact (hN.1.2.2.2 _ k1).2.2 this.symm
  · rintro t d ⟨c1, c2, c3⟩
    unfold KK sg
    dsimp only
    rw [zc.2.1, sign_ksp h hb hc, zc.1,
      clen_congr (same_ksp (z := Z1 col B u fb fc) h hb hc)]
    exact ⟨c1, c2, c3⟩
  · exact (swap_sign h hN.1.1 hb hc hm k1).2

include h hm hu in
lemma sb_sg_false (hN : φ ∈ NN H B u u a1 a2 a3 a1 a2 a3) (hK : KK col B u td False φ) :
    Equiv.Perm.sign (gamP col (sg col B u φ).1 (sg col B u φ).2.2) =
      Equiv.Perm.sign (gamP col φ.1 φ.2.2) := by
  rw [(sg_spec h hm hN (KK_TT h hm hu hN hK)).2.2.2.2]
  obtain ⟨ℓ, hℓ⟩ := clen_even h hN.1.2.1 hN.1.2.2.1 (Z1 col B u φ.2.1 φ.2.2)
  have hnd : ¬ 4 ∣ clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2) := fun k => hK.2.2.1 k
  have hdiv : clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2) / 2 = ℓ := by omega
  have hodd : Odd ℓ := by
    by_contra hno
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.1 hno
    exact hnd ⟨j, by omega⟩
  rw [hdiv, (Odd.add_one hodd).neg_one_pow, mul_one]

include h hm hu in
lemma sb_sg_true (hN : φ ∈ NN H B u u a1 a2 a3 a1 a2 a3) (hK : KK col B u td True φ) :
    Equiv.Perm.sign (gamP col (sg col B u φ).1 (sg col B u φ).2.2) = -1 ↔
      ¬ Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1 := by
  rw [(sg_spec h hm hN (KK_TT h hm hu hN hK)).2.2.2.2]
  obtain ⟨ℓ, hℓ⟩ := clen_even h hN.1.2.1 hN.1.2.2.1 (Z1 col B u φ.2.1 φ.2.2)
  obtain ⟨j, hj⟩ : 4 ∣ clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2) := hK.2.2.2 trivial
  have hdiv : clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2) / 2 = ℓ := by omega
  have hev : Even ℓ := ⟨j, by omega⟩
  rw [hdiv, (Even.add_one hev).neg_one_pow]
  generalize Equiv.Perm.sign (gamP col φ.1 φ.2.2) = x
  rcases Int.units_eq_one_or x with rfl | rfl <;> decide

include h hm hu in
/-- If the chosen cycle has length `2 (mod 4)`, the swap keeps the three signs: an even
number of colourings. -/
lemma sg_even (a1 a2 a3 : V) (t : Prop) :
    Even {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u t False φ ∧
      Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard := by
  apply even_ncard_of_involution _ (Set.toFinite _) (sg col B u)
  · rintro φ ⟨hN, hK, hs⟩
    have sp := sg_spec h hm hN (KK_TT h hm hu hN hK)
    exact ⟨sp.1, sp.2.2.2.1 _ _ hK, by rw [sb_sg_false h hm hu hN hK]; exact hs⟩
  · rintro φ ⟨hN, hK, hs⟩
    exact (sg_spec h hm hN (KK_TT h hm hu hN hK)).2.1
  · rintro φ ⟨hN, hK, hs⟩
    exact (sg_spec h hm hN (KK_TT h hm hu hN hK)).2.2.1

include h hm hu in
/-- If the chosen cycle has length divisible by 4, the swap changes the sign of the pair
(first, third): exactly half of the colourings have sign `-1` there. -/
lemma sg_half (a1 a2 a3 : V) (t : Prop) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u t True φ}.ncard =
      2 * {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u t True φ ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard := by
  have sp := ncard_split {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u t True φ}
    (Set.toFinite _) (fun φ : Tri V => Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1)
  have eq : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        KK col B u t True φ} ∧ ¬ Equiv.Perm.sign (gamP col x.1 x.2.2) = -1}.ncard =
      {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        KK col B u t True φ} ∧ Equiv.Perm.sign (gamP col x.1 x.2.2) = -1}.ncard := by
    apply ncard_eq_of_bij _ _ (sg col B u)
    · rintro φ ⟨⟨hN, hK⟩, hs⟩
      have sp := sg_spec h hm hN (KK_TT h hm hu hN hK)
      exact ⟨⟨sp.1, sp.2.2.2.1 _ _ hK⟩, fun k => (sb_sg_true h hm hu hN hK).1 k hs⟩
    · rintro φ ⟨⟨hN, hK⟩, hs⟩
      have sp := sg_spec h hm hN (KK_TT h hm hu hN hK)
      exact ⟨sg col B u φ, ⟨⟨sp.1, sp.2.2.2.1 _ _ hK⟩, (sb_sg_true h hm hu hN hK).2 hs⟩, sp.2.1⟩
    · rintro φ ⟨⟨hN, hK⟩, hs⟩ ψ ⟨⟨hN', hK'⟩, hs'⟩ e
      rw [← (sg_spec h hm hN (KK_TT h hm hu hN hK)).2.1,
        ← (sg_spec h hm hN' (KK_TT h hm hu hN' hK')).2.1, e]
  have e : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        KK col B u t True φ} ∧ Equiv.Perm.sign (gamP col x.1 x.2.2) = -1} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u t True φ ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} := by
    ext x
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  rw [eq, e] at sp
  omega

include h hm hu in
/-- More than two cycles, chosen cycle of length divisible by 4: an even number. -/
lemma A_TT_even (a1 a2 a3 : V) :
    Even {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u True True φ ∧
      Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard := by
  have k4 := kempe_four (u := u) (a1 := a1) (a2 := a2) (a3 := a3) h
    (fun φ => Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
      4 ∣ clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2))
    (by
      rintro fa fb fc z hb hc ⟨c2, c3⟩
      dsimp only
      rw [sign_ksp h hb hc, (Z_congr (B := B) (u := u) (same_ksp (z := z) h hb hc)).1,
        clen_congr (same_ksp (z := z) h hb hc)]
      exact ⟨c2, c3⟩)
  have e : {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ (T2 col B u φ.2.1 φ.2.2).Nonempty ∧
        (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
          4 ∣ clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2))} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u True True φ} := by
    ext φ
    simp only [Set.mem_ofPred_eq, KK, iff_true]
  rw [e, sg_half h hm hu] at k4
  obtain ⟨j, hj⟩ := k4
  exact ⟨j, by omega⟩

end sgsec

/-! ### The number `Q(c)` -/

/-- `Q(c)` for the edge `c = u a1`: the perfect matchings through `c` (matching functions `r`
with `r u = a1`) whose complement, split into the matchings `p ∋ u a2` and `q ∋ u a3`, consists
of exactly two cycles (not one, and every vertex is on the cycle of `u` or on the cycle of a
chosen vertex off it), both of length divisible by 4. -/
def Qc (H : SimpleGraph V) (B : Finset V) (col : V → Bool) (u a1 a2 a3 : V) : ℕ :=
  {r : V → V | ∃ p q : V → V, (r, p, q) ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
    ¬ Fx B u u (gamP col p q) ∧ Fx B u (Z1 col B u p q) (gamP col p q) ∧
    4 ∣ clen col B p q u ∧ 4 ∣ clen col B p q (Z1 col B u p q)}.ncard

/-- Exactly two cycles, both of length divisible by 4: half of the colourings, one for each
matching counted by `Q(c)`. -/
lemma A_FT_eq (h : CB H B col) (hm : B.card = 2 * m) (hme : Even m) (hu : u ∈ B)
    (a1 a2 a3 : V) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u False True φ ∧
      Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard = Qc H B col u a1 a2 a3 := by
  symm
  unfold Qc
  apply ncard_eq_of_bij _ _ (fun φ : Tri V => φ.1)
  · rintro ⟨r, p, q⟩ ⟨hN, hK, hs⟩
    have hT := KK_TT h hm hu hN hK
    obtain ⟨k1, k2, -⟩ := zz_spec hT
    have hF : Fx B u (Z1 col B u p q) (gamP col p q) := T2_empty_iff.1 (fun k => hK.1.1 k)
    have hadd := clen_add hF k2
    have h4 : 4 ∣ clen col B p q (Z1 col B u p q) := hK.2.2.2 trivial
    refine ⟨p, q, hN, not_Fx_iff.2 hT, hF, ?_, h4⟩
    obtain ⟨j, hj⟩ := hme
    obtain ⟨i, hi⟩ := h4
    exact ⟨j - i, by omega⟩
  · rintro r ⟨p, q, hN, hnF, hF, h4u, h4z⟩
    have hT := not_Fx_iff.1 hnF
    obtain ⟨k1, k2, -⟩ := zz_spec hT
    have hK : KK col B u False True (r, p, q) :=
      ⟨⟨fun k => T2_empty_iff.2 hF k, False.elim⟩,
        sign_two h hN.1.2.1 hN.1.2.2.1 hm hu k1 hF k2, ⟨fun _ => trivial, fun _ => h4z⟩⟩
    by_cases hs : Equiv.Perm.sign (gamP col r q) = -1
    · exact ⟨(r, p, q), ⟨hN, hK, hs⟩, rfl⟩
    · have sp := sg_spec h hm hN hT
      exact ⟨sg col B u (r, p, q), ⟨sp.1, sp.2.2.2.1 _ _ hK,
        (sb_sg_true h hm hu hN hK).2 hs⟩, rfl⟩
  · rintro ⟨r, p, q⟩ ⟨hN, hK, hs⟩ ⟨r', p', q'⟩ ⟨hN', hK', hs'⟩ e
    have e' : r = r' := e
    subst e'
    have hF : Fx B u (Z1 col B u p q) (gamP col p q) := T2_empty_iff.1 (fun k => hK.1.1 k)
    rcases rigid h hN hN' hu hF with k | k
    · exact k.symm
    · exfalso
      have k' : (r, p', q') = sg col B u (r, p, q) := k
      have hs'' : Equiv.Perm.sign (gamP col (sg col B u (r, p, q)).1
          (sg col B u (r, p, q)).2.2) = -1 := by
        rw [← k']
        exact hs'
      exact (sb_sg_true h hm hu hN hK).1 hs'' hs

lemma split4 {α : Type*} (S : Set α) (hS : S.Finite) (X Y : α → Prop) :
    S.ncard = {x | x ∈ S ∧ X x ∧ Y x}.ncard + {x | x ∈ S ∧ X x ∧ ¬ Y x}.ncard +
      ({x | x ∈ S ∧ ¬ X x ∧ Y x}.ncard + {x | x ∈ S ∧ ¬ X x ∧ ¬ Y x}.ncard) := by
  have s1 := ncard_split S hS X
  have s2 := ncard_split {x | x ∈ S ∧ X x} (hS.subset fun x hx => hx.1) Y
  have s3 := ncard_split {x | x ∈ S ∧ ¬ X x} (hS.subset fun x hx => hx.1) Y
  have e : ∀ A C : α → Prop, {x | x ∈ {x | x ∈ S ∧ A x} ∧ C x} = {x | x ∈ S ∧ A x ∧ C x} := by
    intro A C
    ext x
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  rw [e, e] at s2 s3
  omega

/-- The colourings whose last two matchings form an even number of cycles and whose first and
third matchings form an odd number have the parity of `Q(c)`. -/
theorem Y_parity (h : CB H B col) (hm : B.card = 2 * m) (hme : Even m) (hu : u ∈ B)
    (a1 a2 a3 : V) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard ≡ Qc H B col u a1 a2 a3 [MOD 2] := by
  have s := split4 {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
      Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
      Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} (Set.toFinite _)
    (fun φ : Tri V => (T2 col B u φ.2.1 φ.2.2).Nonempty)
    (fun φ : Tri V => 4 ∣ clen col B φ.2.1 φ.2.2 (Z1 col B u φ.2.1 φ.2.2))
  have e1 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} ∧ (T2 col B u x.2.1 x.2.2).Nonempty ∧
        4 ∣ clen col B x.2.1 x.2.2 (Z1 col B u x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u True True φ ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} := by
    ext φ
    simp only [Set.mem_ofPred_eq, KK, iff_true, iff_false]
    tauto
  have e2 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} ∧ (T2 col B u x.2.1 x.2.2).Nonempty ∧
        ¬ 4 ∣ clen col B x.2.1 x.2.2 (Z1 col B u x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u True False φ ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} := by
    ext φ
    simp only [Set.mem_ofPred_eq, KK, iff_true, iff_false]
    tauto
  have e3 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} ∧ ¬ (T2 col B u x.2.1 x.2.2).Nonempty ∧
        4 ∣ clen col B x.2.1 x.2.2 (Z1 col B u x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u False True φ ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} := by
    ext φ
    simp only [Set.mem_ofPred_eq, KK, iff_true, iff_false]
    tauto
  have e4 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} ∧ ¬ (T2 col B u x.2.1 x.2.2).Nonempty ∧
        ¬ 4 ∣ clen col B x.2.1 x.2.2 (Z1 col B u x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ KK col B u False False φ ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} := by
    ext φ
    simp only [Set.mem_ofPred_eq, KK, iff_true, iff_false]
    tauto
  rw [e1, e2, e3, e4, A_FT_eq h hm hme hu] at s
  obtain ⟨j1, hj1⟩ := A_TT_even h hm hu a1 a2 a3
  obtain ⟨j2, hj2⟩ := sg_even h hm hu a1 a2 a3 True
  obtain ⟨j3, hj3⟩ := sg_even h hm hu a1 a2 a3 False
  unfold Nat.ModEq
  omega

lemma units_ne (sa sb sc : ℤˣ) (hk : sc * sb * sa = 1) :
    ((¬ (sa = sb ∧ sa = sc) ∧ sa = -1) ↔ sa = -1) ∧
      ((¬ (sa = sb ∧ sa = sc) ∧ ¬ sa = -1) ↔ (sa = 1 ∧ sb = -1)) := by
  rcases Int.units_eq_one_or sa with rfl | rfl <;>
    rcases Int.units_eq_one_or sb with rfl | rfl <;>
    rcases Int.units_eq_one_or sc with rfl | rfl <;>
    revert hk <;> decide

/-- **Proposition R9, part 2.** If `m` is even, then for every edge `c = u a1` the number
`HC/2` has the parity of `Q(c)`: `HC ≡ 2 Q(c) (mod 4)`. -/
theorem prop6_Q (h : CB H B col) (hconn : Conn H B) (hm : B.card = 2 * m) (hme : Even m)
    (hu : u ∈ B) (hNu : nb H B u = {a1, a2, a3}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3)
    (h23 : a2 ≠ a3) : hc H B ≡ 2 * Qc H B col u a1 a2 a3 [MOD 4] := by
  have k1 := prop6_even h hm hme hu hNu h12 h13 h23
  have sp := ncard_split {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ ¬ SS col φ}
    (Set.toFinite _) (fun φ : Tri V => Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1)
  have tri : ∀ φ : Tri V, φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 →
      Equiv.Perm.sign (gamP col φ.1 φ.2.1) * Equiv.Perm.sign (gamP col φ.1 φ.2.2) *
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 := by
    intro φ hφ
    have := sign_triple h hφ.1.1 hφ.1.2.1 hφ.1.2.2.1 hm ⟨u, hu⟩
    rwa [hme.neg_one_pow] at this
  have e1 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ ¬ SS col φ} ∧
        Equiv.Perm.sign (gamP col x.2.1 x.2.2) = -1} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1} := by
    ext φ
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨a, c⟩
    · rintro ⟨a, c⟩
      exact ⟨⟨a, ((units_ne _ _ _ (tri φ a)).1.2 c).1⟩, c⟩
  have e2 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ ¬ SS col φ} ∧
        ¬ Equiv.Perm.sign (gamP col x.2.1 x.2.2) = -1} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = 1 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} := by
    ext φ
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨a, (units_ne _ _ _ (tri φ a)).2.1 ⟨b, c⟩⟩
    · rintro ⟨a, c⟩
      have := (units_ne _ _ _ (tri φ a)).2.2 c
      exact ⟨⟨a, this.1⟩, this.2⟩
  rw [e1, e2] at sp
  have kA := countA4 h hm hu a1 a2 a3
  rw [bridge_E h hu hNu] at kA
  have m2 : a2 ∈ nb H B u := by rw [hNu]; simp
  have m3 : a3 ∈ nb H B u := by rw [hNu]; simp
  have m1 : a1 ∈ nb H B u := by rw [hNu]; simp
  obtain ⟨z1, z2, -, -, hsum, hp1, hp2⟩ := two_path h hconn (nb_mem m2) hu (nb_mem m3)
    (nb_adj m2).symm (nb_adj m3) h23 hu (nb_mem m1) (nb_adj m1)
  have kY := Y_parity h hm hme hu a1 a2 a3
  unfold Fne at k1
  unfold Nat.ModEq at *
  omega

/-! ### Corollary R14, part 4 -/

section graph

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Corollary R14, part 4**, `n ≡ 0 (mod 8)`: `Q(c)` has the parity `π(G)`, the parity of
the number of Hamiltonian cycles of `G` minus the two ends of an edge. -/
theorem Q_parity (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    {m : ℕ} (hm : Fintype.card V = 2 * m) (hm4 : m % 4 = 0)
    (hNu : nb G Finset.univ u = {a1, a2, a3}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    Qc G Finset.univ col u a1 a2 a3 ≡ hc G ((Finset.univ.erase u).erase a1) [MOD 2] := by
  have huv : G.Adj u a1 := nb_adj (show a1 ∈ nb G Finset.univ u by rw [hNu]; simp)
  have k1 := prop6_Q (CB_univ hcub col) (conn_univ hconn) (by rw [Finset.card_univ, hm])
    (Nat.even_iff.2 (by omega)) (Finset.mem_univ u) hNu h12 h13 h23
  have k2 := ham_mod4_two hconn hcub col hm (Or.inl hm4) huv
  unfold Nat.ModEq at *
  omega

/-- **Corollary R14, part 4**, `n ≡ 4 (mod 8)`: `Q(c)` is even. -/
theorem Q_even (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    {m : ℕ} (hm : Fintype.card V = 2 * m) (hm4 : m % 4 = 2)
    (hNu : nb G Finset.univ u = {a1, a2, a3}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    Even (Qc G Finset.univ col u a1 a2 a3) := by
  have k1 := prop6_Q (CB_univ hcub col) (conn_univ hconn) (by rw [Finset.card_univ, hm])
    (Nat.even_iff.2 (by omega)) (Finset.mem_univ u) hNu h12 h13 h23
  obtain ⟨j, hj⟩ := ham_mod4_dvd hconn hcub col hm (Or.inr hm4)
  unfold Nat.ModEq at k1
  rw [Nat.even_iff]
  omega

end graph

end Research.Projects.HamiltonianCyclesMod4

end
