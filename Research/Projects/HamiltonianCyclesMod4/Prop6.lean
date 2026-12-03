/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Cuts

/-!
# Proposition R9, part 1: Hamiltonian cycles modulo 4 and edge colourings

An edge colouring of a cubic bipartite graph is a partition of the edges into three perfect
matchings. Here it is a triple of matching functions (`EC`), and to count each colouring once
it is put in *normal form* at a vertex `u` with neighbours `a1, a2, a3`: the first matching
contains `u a1`, the second `u a2`, the third `u a3` (the set `NN H B u u a1 a2 a3 a1 a2 a3`).

For two matchings `M1, M2` of a colouring, the sign rule (Lemma R8) says
`ε(M1) ε(M2) = (-1)^(m - k)`, where `k` is the number of cycles of `M1 ∪ M2`; the alternating
permutation `gamP` of the two matchings has sign `(-1)^k`. So the three matchings have the same
sign exactly when the three alternating permutations have the same sign (`SS`).

* `prop6_even`: if `m` is even, `HC ≡ 2 F_ne (mod 4)`.
* `prop6_odd`: if `m` is odd, `HC ≡ 3 F_eq + F_ne (mod 4)`.

The proof counts, for each of the three pairs of matchings, the colourings in which the pair
forms an odd number of cycles. Those with at least three cycles come in fours (`kempe_four`:
two commuting Kempe swaps on two cycles that avoid `u`), and those with one cycle are the
Hamiltonian cycles that avoid one edge at `u` (`bridge_E`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {col : V → Bool}
  {u v w z t a1 a2 a3 : V} {p q r p' q' : V → V} {m : ℕ} {l : List V}

/-! ### The swap on the cycle of a given vertex -/

/-- Exchange `p` and `q` on the cycle of `z`: the first function. -/
def ksp (col : V → Bool) (z : V) (p q : V → V) (w : V) : V :=
  if (gamP col p q).SameCycle z w then q w else p w

/-- Exchange `p` and `q` on the cycle of `z`: the second function. -/
def ksq (col : V → Bool) (z : V) (p q : V → V) (w : V) : V :=
  if (gamP col p q).SameCycle z w then p w else q w

lemma ksp_on (hw : (gamP col p q).SameCycle z w) :
    ksp col z p q w = q w ∧ ksq col z p q w = p w := by
  unfold ksp ksq
  rw [ite_eq_left hw, ite_eq_left hw]
  exact ⟨rfl, rfl⟩

lemma ksp_off (hw : ¬ (gamP col p q).SameCycle z w) :
    ksp col z p q w = p w ∧ ksq col z p q w = q w := by
  unfold ksp ksq
  rw [ite_eq_right hw, ite_eq_right hw]
  exact ⟨rfl, rfl⟩

lemma ksp_val (col : V → Bool) (z : V) (p q : V → V) (w : V) :
    (ksp col z p q w = p w ∧ ksq col z p q w = q w) ∨
      (ksp col z p q w = q w ∧ ksq col z p q w = p w) := by
  by_cases hw : (gamP col p q).SameCycle z w
  · exact Or.inr (ksp_on hw)
  · exact Or.inl (ksp_off hw)

section swap

variable (h : CB H B col) (hp : MF H B p) (hq : MF H B q)

include h hp hq in
lemma MF_ksp : MF H B (ksp col z p q) :=
  MF_ksw hp hq fun w hs => same_pq h hp hq hs

include h hp hq in
lemma MF_ksq : MF H B (ksq col z p q) :=
  MF_ksw hq hp fun w hs => (same_pq h hp hq hs).symm

include h hp hq in
lemma gamP_ksp (w : V) : gamP col (ksp col z p q) (ksq col z p q) w =
    if (gamP col p q).SameCycle z w then (gamP col p q)⁻¹ w else gamP col p q w := by
  rw [gamP_apply h (MF_ksp h hp hq) (MF_ksq h hp hq), gamP_inv_apply h hp hq, gamP_apply h hp hq]
  unfold gam ksp ksq
  split_ifs <;> rfl

include h hp hq in
lemma same_ksp (w t : V) : (gamP col (ksp col z p q) (ksq col z p q)).SameCycle w t ↔
    (gamP col p q).SameCycle w t :=
  kempe_same (gamP_ksp h hp hq) w t

include h hp hq in
lemma sign_ksp : Equiv.Perm.sign (gamP col (ksp col z p q) (ksq col z p q)) =
    Equiv.Perm.sign (gamP col p q) :=
  kempe_sign (gamP_ksp h hp hq)

include h hp hq in
lemma ksp_ksp : ksp col z (ksp col z p q) (ksq col z p q) = p ∧
    ksq col z (ksp col z p q) (ksq col z p q) = q := by
  have e1 : ∀ p' q' : V → V, ∀ w, ksp col z p' q' w =
      if (gamP col p' q').SameCycle z w then q' w else p' w := fun _ _ _ => rfl
  have e2 : ∀ p' q' : V → V, ∀ w, ksq col z p' q' w =
      if (gamP col p' q').SameCycle z w then p' w else q' w := fun _ _ _ => rfl
  constructor
  · funext w
    rw [e1 (ksp col z p q) (ksq col z p q)]
    simp only [same_ksp h hp hq, e1 p q, e2 p q]
    split_ifs <;> rfl
  · funext w
    rw [e2 (ksp col z p q) (ksq col z p q)]
    simp only [same_ksp h hp hq, e1 p q, e2 p q]
    split_ifs <;> rfl

end swap

/-! ### Two chosen cycles that avoid `u` -/

/-- A chosen vertex on a cycle that avoids `u`. -/
def Z1 (col : V → Bool) (B : Finset V) (u : V) (p q : V → V) : V := ch u (TT col B u u p q)

/-- The vertices on the cycles other than those of `u` and of `Z1`. -/
def T2 (col : V → Bool) (B : Finset V) (u : V) (p q : V → V) : Finset V :=
  B.filter fun w => ¬ (gamP col p q).SameCycle u w ∧
    ¬ (gamP col p q).SameCycle (Z1 col B u p q) w

/-- A chosen vertex on a third cycle. -/
def Z2 (col : V → Bool) (B : Finset V) (u : V) (p q : V → V) : V := ch u (T2 col B u p q)

lemma Z_congr (hs : ∀ w t, (gamP col p' q').SameCycle w t ↔ (gamP col p q).SameCycle w t) :
    Z1 col B u p' q' = Z1 col B u p q ∧ T2 col B u p' q' = T2 col B u p q ∧
      Z2 col B u p' q' = Z2 col B u p q := by
  have e1 : TT col B u u p' q' = TT col B u u p q := by
    unfold TT
    apply Finset.filter_congr
    intro z _
    simp only [hs]
  have e2 : Z1 col B u p' q' = Z1 col B u p q := by unfold Z1; rw [e1]
  have e3 : T2 col B u p' q' = T2 col B u p q := by
    unfold T2
    rw [e2]
    apply Finset.filter_congr
    intro z _
    simp only [hs]
  exact ⟨e2, e3, by unfold Z2; rw [e3]⟩

lemma spec12 (hT : (T2 col B u p q).Nonempty) :
    Z1 col B u p q ∈ B ∧ ¬ (gamP col p q).SameCycle u (Z1 col B u p q) ∧
      Z2 col B u p q ∈ B ∧ ¬ (gamP col p q).SameCycle u (Z2 col B u p q) ∧
      ¬ (gamP col p q).SameCycle (Z1 col B u p q) (Z2 col B u p q) := by
  have h2 := ch_mem (u := u) hT
  rw [T2, Finset.mem_filter] at h2
  have hT1 : (TT col B u u p q).Nonempty :=
    ⟨Z2 col B u p q, Finset.mem_filter.2 ⟨h2.1, h2.2.1, h2.2.1⟩⟩
  obtain ⟨k1, k2, -⟩ := zz_spec hT1
  exact ⟨k1, k2, h2.1, h2.2.1, h2.2.2⟩

/-- A swap on a cycle that avoids `u` keeps a colouring in normal form at `u`. -/
lemma NN_swap (h : CB H B col) {fa fb fc : V → V}
    (hφ : (fa, fb, fc) ∈ NN H B u u a1 a2 a3 a1 a2 a3)
    (hz : ¬ (gamP col fb fc).SameCycle z u) :
    (fa, ksp col z fb fc, ksq col z fb fc) ∈ NN H B u u a1 a2 a3 a1 a2 a3 := by
  obtain ⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩ := hφ
  obtain ⟨k1, k2⟩ := ksp_off hz
  refine ⟨⟨ha, MF_ksp h hb hc, MF_ksq h hb hc, fun w hw => ?_⟩, e1, k1.trans e2, k2.trans e3,
    e1, k1.trans e2, k2.trans e3⟩
  obtain ⟨d1, d2, d3⟩ := hd w hw
  rcases ksp_val col z fb fc w with ⟨k5, k6⟩ | ⟨k5, k6⟩
  · show fa w ≠ ksp col z fb fc w ∧ fa w ≠ ksq col z fb fc w ∧
      ksp col z fb fc w ≠ ksq col z fb fc w
    rw [k5, k6]; exact ⟨d1, d2, d3⟩
  · show fa w ≠ ksp col z fb fc w ∧ fa w ≠ ksq col z fb fc w ∧
      ksp col z fb fc w ≠ ksq col z fb fc w
    rw [k5, k6]; exact ⟨d2, d1, d3.symm⟩

/-! ### Counting modulo 4 -/

/-- A set with a fixed-point-free involution `τ` and a second involution `σ` that exchanges a
`τ`-invariant property with its negation has a number of elements divisible by 4. -/
lemma four_dvd_ncard {α : Type*} (S : Set α) (hS : S.Finite) (σ τ : α → α) (R : α → Prop)
    (hσm : ∀ x ∈ S, σ x ∈ S) (hσi : ∀ x ∈ S, σ (σ x) = x) (hσR : ∀ x ∈ S, (R (σ x) ↔ ¬ R x))
    (hτm : ∀ x ∈ S, τ x ∈ S) (hτi : ∀ x ∈ S, τ (τ x) = x) (hτf : ∀ x ∈ S, τ x ≠ x)
    (hτR : ∀ x ∈ S, (R (τ x) ↔ R x)) : 4 ∣ S.ncard := by
  have sp := ncard_split S hS R
  have eq : {x | x ∈ S ∧ ¬ R x}.ncard = {x | x ∈ S ∧ R x}.ncard := by
    apply ncard_eq_of_bij _ _ σ
    · rintro x ⟨hx, hR⟩
      exact ⟨hσm x hx, fun k => ((hσR x hx).1 k) hR⟩
    · rintro a ⟨ha, hR⟩
      exact ⟨σ a, ⟨hσm a ha, (hσR a ha).2 hR⟩, hσi a ha⟩
    · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ e
      rw [← hσi x hx, ← hσi y hy, e]
  have ev : Even {x | x ∈ S ∧ R x}.ncard := by
    apply even_ncard_of_involution {x | x ∈ S ∧ R x} (hS.subset fun x hx => hx.1) τ
    · rintro x ⟨hx, hR⟩
      exact ⟨hτm x hx, (hτR x hx).2 hR⟩
    · rintro x ⟨hx, -⟩
      exact hτi x hx
    · rintro x ⟨hx, -⟩
      exact hτf x hx
  obtain ⟨k, hk⟩ := ev
  exact ⟨k, by omega⟩

/-- Among the colourings in normal form at `u`, those whose last two matchings form at least
three cycles come in fours, inside every class `K` that is invariant under the swaps. -/
theorem kempe_four (h : CB H B col) (K : Tri V → Prop)
    (hK : ∀ fa fb fc z, MF H B fb → MF H B fc → K (fa, fb, fc) →
      K (fa, ksp col z fb fc, ksq col z fb fc)) :
    4 ∣ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
      (T2 col B u φ.2.1 φ.2.2).Nonempty ∧ K φ}.ncard := by
  apply four_dvd_ncard _ (Set.toFinite _)
    (fun φ => (φ.1, ksp col (Z1 col B u φ.2.1 φ.2.2) φ.2.1 φ.2.2,
      ksq col (Z1 col B u φ.2.1 φ.2.2) φ.2.1 φ.2.2))
    (fun φ => (φ.1, ksp col (Z2 col B u φ.2.1 φ.2.2) φ.2.1 φ.2.2,
      ksq col (Z2 col B u φ.2.1 φ.2.2) φ.2.1 φ.2.2))
    (fun φ => φ.2.1 (Z1 col B u φ.2.1 φ.2.2) =
      ch u {φ.2.1 (Z1 col B u φ.2.1 φ.2.2), φ.2.2 (Z1 col B u φ.2.1 φ.2.2)})
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩
    have hb := hN.1.2.1
    have hc := hN.1.2.2.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := spec12 hT
    have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z1 col B u fb fc) h hb hc)
    refine ⟨NN_swap h hN (fun k => k2 k.symm), ?_, hK fa fb fc _ hb hc hKφ⟩
    show (T2 col B u (ksp col (Z1 col B u fb fc) fb fc) (ksq col (Z1 col B u fb fc) fb fc)).Nonempty
    rw [zc.2.1]; exact hT
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩
    have hb := hN.1.2.1
    have hc := hN.1.2.2.1
    have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z1 col B u fb fc) h hb hc)
    show (fa, ksp col (Z1 col B u (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc)) (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc),
      ksq col (Z1 col B u (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc)) (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc)) = (fa, fb, fc)
    rw [zc.1, (ksp_ksp h hb hc).1, (ksp_ksp h hb hc).2]
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩
    have hb := hN.1.2.1
    have hc := hN.1.2.2.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := spec12 hT
    have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z1 col B u fb fc) h hb hc)
    obtain ⟨o1, o2⟩ := ksp_on (Equiv.Perm.SameCycle.refl (gamP col fb fc) (Z1 col B u fb fc))
    have hne : fb (Z1 col B u fb fc) ≠ fc (Z1 col B u fb fc) := (hN.1.2.2.2 _ k1).2.2
    have hmem := ch_mem (u := u)
      (T := {fb (Z1 col B u fb fc), fc (Z1 col B u fb fc)}) ⟨_, Finset.mem_insert_self _ _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    show ksp col (Z1 col B u fb fc) fb fc (Z1 col B u (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc)) =
      ch u {ksp col (Z1 col B u fb fc) fb fc (Z1 col B u (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc)),
        ksq col (Z1 col B u fb fc) fb fc (Z1 col B u (ksp col (Z1 col B u fb fc) fb fc)
        (ksq col (Z1 col B u fb fc) fb fc))} ↔
      ¬ fb (Z1 col B u fb fc) = ch u {fb (Z1 col B u fb fc), fc (Z1 col B u fb fc)}
    rw [zc.1, o1, o2, Finset.pair_comm]
    constructor
    · intro e1 e2
      exact hne (e2.trans e1.symm)
    · intro e
      rcases hmem with k | k
      · exact absurd k.symm e
      · exact k.symm
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩
    have hb := hN.1.2.1
    have hc := hN.1.2.2.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := spec12 hT
    have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z2 col B u fb fc) h hb hc)
    refine ⟨NN_swap h hN (fun k => k4 k.symm), ?_, hK fa fb fc _ hb hc hKφ⟩
    show (T2 col B u (ksp col (Z2 col B u fb fc) fb fc) (ksq col (Z2 col B u fb fc) fb fc)).Nonempty
    rw [zc.2.1]; exact hT
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩
    have hb := hN.1.2.1
    have hc := hN.1.2.2.1
    have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z2 col B u fb fc) h hb hc)
    show (fa, ksp col (Z2 col B u (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc)) (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc),
      ksq col (Z2 col B u (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc)) (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc)) = (fa, fb, fc)
    rw [zc.2.2, (ksp_ksp h hb hc).1, (ksp_ksp h hb hc).2]
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩ e
    obtain ⟨k1, k2, k3, k4, k5⟩ := spec12 hT
    obtain ⟨o1, o2⟩ := ksp_on (Equiv.Perm.SameCycle.refl (gamP col fb fc) (Z2 col B u fb fc))
    have e' : ksp col (Z2 col B u fb fc) fb fc = fb := congrArg (fun φ : Tri V => φ.2.1) e
    have := congrFun e' (Z2 col B u fb fc)
    rw [o1] at this
    exact (hN.1.2.2.2 _ k3).2.2 this.symm
  · rintro ⟨fa, fb, fc⟩ ⟨hN, hT, hKφ⟩
    have hb := hN.1.2.1
    have hc := hN.1.2.2.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := spec12 hT
    have zc := Z_congr (B := B) (u := u) (same_ksp (z := Z2 col B u fb fc) h hb hc)
    obtain ⟨o1, o2⟩ := ksp_off (p := fb) (q := fc) (fun k => k5 k.symm)
    show ksp col (Z2 col B u fb fc) fb fc (Z1 col B u (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc)) =
      ch u {ksp col (Z2 col B u fb fc) fb fc (Z1 col B u (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc)),
        ksq col (Z2 col B u fb fc) fb fc (Z1 col B u (ksp col (Z2 col B u fb fc) fb fc)
        (ksq col (Z2 col B u fb fc) fb fc))} ↔
      fb (Z1 col B u fb fc) = ch u {fb (Z1 col B u fb fc), fc (Z1 col B u fb fc)}
    rw [zc.1, o1, o2]

/-- Modulo 4, the colourings whose last two matchings form an odd number of cycles may be
counted on those with one cycle. -/
lemma countA4 (h : CB H B col) (hm : B.card = 2 * m) (hu : u ∈ B) (a1 a2 a3 : V) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Fx B u u (gamP col φ.2.1 φ.2.2)}.ncard [MOD 4] := by
  have sp := ncard_split {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
      Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1} (Set.toFinite _)
    (fun φ : Tri V => Fx B u u (gamP col φ.2.1 φ.2.2))
  have e1 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1} ∧ Fx B u u (gamP col x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ Fx B u u (gamP col φ.2.1 φ.2.2)} := by
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨k1, -⟩, k2⟩
      exact ⟨k1, k2⟩
    · rintro ⟨k1, k2⟩
      exact ⟨⟨k1, sign_full h k1.1.2.1 k1.1.2.2.1 hm hu k2 (Equiv.Perm.SameCycle.refl _ _)⟩, k2⟩
  have e2 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1} ∧ ¬ Fx B u u (gamP col x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ (T2 col B u φ.2.1 φ.2.2).Nonempty ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1} := by
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨k1, k2⟩, k3⟩
      refine ⟨k1, ?_, k2⟩
      by_contra hT
      obtain ⟨hz1B, hz1, -⟩ := zz_spec (not_Fx_iff.1 k3)
      have hF : Fx B u (Z1 col B u φ.2.1 φ.2.2) (gamP col φ.2.1 φ.2.2) := by
        intro w hw
        by_contra hcon
        push Not at hcon
        exact hT ⟨w, Finset.mem_filter.2 ⟨hw, hcon.1, hcon.2⟩⟩
      have := sign_two h k1.1.2.1 k1.1.2.2.1 hm hu hz1B hF hz1
      rw [this] at k2
      exact absurd k2 (by decide)
    · rintro ⟨k1, k2, k3⟩
      refine ⟨⟨k1, k3⟩, fun hF => ?_⟩
      obtain ⟨z, hz⟩ := k2
      rw [T2, Finset.mem_filter] at hz
      rcases hF z hz.1 with k | k <;> exact hz.2.1 k
  rw [e1, e2] at sp
  obtain ⟨k, hk⟩ := kempe_four (u := u) (a1 := a1) (a2 := a2) (a3 := a3) h
    (fun φ => Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1)
    (fun fa fb fc z hb hc hK => by
      show Equiv.Perm.sign (gamP col (ksp col z fb fc) (ksq col z fb fc)) = -1
      rw [sign_ksp h hb hc]; exact hK)
  unfold Nat.ModEq
  omega

/-! ### One cycle: the Hamiltonian cycles that avoid an edge at `u` -/

lemma CB_flip (h : CB H B col) : CB H B (fun w => !col w) :=
  ⟨h.cubic, fun a ha b hb hab => by
    have := h.bip a ha b hb hab
    cases h1 : col a <;> cases h2 : col b <;> simp_all⟩

lemma gamP_flip (h : CB H B col) (hp : MF H B p) (hq : MF H B q) :
    gamP (fun w => !col w) p q = (gamP col p q)⁻¹ := by
  ext w
  rw [gamP_apply (CB_flip h) hp hq, gamP_inv_apply h hp hq]
  simp only [gam]
  by_cases hc : col w = true <;> simp [hc]

lemma bridge_E_aux (h : CB H B col) (hu : u ∈ B) (hcu : col u = true)
    (hNu : nb H B u = {a1, a2, a3}) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ Fx B u u (gamP col φ.2.1 φ.2.2)}.ncard =
      P H (B.erase u) a2 a3 := by
  have adj2 : H.Adj u a2 := nb_adj (show a2 ∈ nb H B u by rw [hNu]; simp)
  have adj3 : H.Adj u a3 := nb_adj (show a3 ∈ nb H B u by rw [hNu]; simp)
  have h6 := h.six_le hu
  unfold P
  apply ncard_eq_of_rel' _ _
    (fun (φ : Tri V) (l : List V) => gamP col φ.2.1 φ.2.2 = (u :: l).formPerm)
  · -- from a colouring to a path
    rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, -, -, -⟩, hF⟩
    dsimp only at *
    have gu := gam_true h hb hc hcu
    rw [e2, e3] at gu
    have hgu : gamP col fb fc u ≠ u := gamP_ne h hb hc hu
    have hcyc := isCycle_of_Fx h hb hc hu hF (Equiv.Perm.SameCycle.refl _ _)
    obtain ⟨l, hL, hh, hlast⟩ := cyc_struct (gamP col fb fc) u hgu
    rw [gu.1] at hh
    rw [gu.2] at hlast
    have hfp : (u :: l).formPerm = gamP col fb fc := by
      rw [← hL, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq hgu]
    have hnd : (u :: l).Nodup := hL ▸ Equiv.Perm.nodup_toList (gamP col fb fc) u
    have hcov : ∀ z, z ∈ u :: l ↔ z ∈ B := by
      intro z
      rw [← hL, mem_toList h hb hc hu]
      constructor
      · exact sameCycle_mem h hb hc hu
      · intro hz
        rcases hF z hz with k | k <;> exact k
    have hch : (u :: l).IsChain H.Adj := hL ▸ toList_chain h hb hc hu
    refine ⟨l, ⟨⟨(List.nodup_cons.1 hnd).2, ?_, (List.isChain_cons.1 hch).2⟩, hh, hlast⟩,
      hfp.symm⟩
    ext z
    rw [List.mem_toFinset, Finset.mem_erase]
    constructor
    · intro hz
      exact ⟨fun e => (List.nodup_cons.1 hnd).1 (e ▸ hz),
        (hcov z).1 (List.mem_cons_of_mem _ hz)⟩
    · rintro ⟨k1, k2⟩
      exact (List.mem_cons.1 ((hcov z).2 k2)).resolve_left k1
  · -- from a path to a colouring
    rintro l ⟨hl, hh, hlast⟩
    have hlne : l ≠ [] := ne_nil_of_head? hh
    have hul : u ∉ l := by rw [hl.mem]; simp
    have hnd : (u :: l).Nodup := List.nodup_cons.2 ⟨hul, hl.nodup⟩
    have hcov : ∀ z, z ∈ u :: l ↔ z ∈ B := by
      intro z
      rw [List.mem_cons, hl.mem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, k⟩)
        exacts [hu, k]
      · intro hz
        by_cases k : z = u
        · exact Or.inl k
        · exact Or.inr ⟨k, hz⟩
    have hlen : 3 ≤ (u :: l).length := by
      have : (u :: l).toFinset = B := by
        ext z; rw [List.mem_toFinset]; exact hcov z
      rw [← List.toFinset_card_of_nodup hnd, this]
      omega
    have hch : (u :: l).IsChain H.Adj := by
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, hl.chain⟩
      rw [hh] at hy
      simp at hy
      subst hy
      exact adj2
    have hadj : ∀ w ∈ B, H.Adj w ((u :: l).formPerm w) := fun w hw =>
      formPerm_adj _ hnd hch (by
        intro a b ka kb
        have ka' : a = u := by simpa using ka.symm
        rw [List.getLast?_cons_of_ne_nil hlne, hlast] at kb
        rw [ka', ← Option.some.inj kb]
        exact adj3.symm) ((hcov w).2 hw)
    obtain ⟨⟨r, p, q⟩, hEC, hπ⟩ := ec_of_perm h (u :: l).formPerm hadj
      (fun w hw => (hcov _).1 (List.formPerm_apply_mem_of_mem ((hcov w).2 hw)))
      (fun w hw => List.formPerm_apply_of_notMem fun hm => hw ((hcov w).1 hm))
      (fun w hw => formPerm_sq_ne _ hnd hlen ((hcov w).2 hw))
    dsimp only at hπ
    have hEC0 := hEC
    obtain ⟨hr, hp, hq, hd⟩ := hEC
    dsimp only at hr hp hq hd
    have gu := gam_true h hp hq hcu
    rw [hπ] at gu
    have πu : (u :: l).formPerm u = a2 := by
      obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hlne
      have hc : c = a2 := by simpa using hh
      subst hc
      exact List.formPerm_apply_head u c _ hnd
    have last : (u :: l).getLast (List.cons_ne_nil u l) = a3 := by
      have := List.getLast?_eq_some_getLast (List.cons_ne_nil u l)
      rw [List.getLast?_cons_of_ne_nil hlne, hlast] at this
      exact (Option.some.inj this).symm
    have πa3 : (u :: l).formPerm a3 = u := by
      have := List.formPerm_apply_getLast u l
      rwa [last] at this
    have pu : p u = a2 := gu.1.symm.trans πu
    have qu : q u = a3 := by
      rw [← gu.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πa3.symm
    have ru : r u = a1 := ec_third (φ := (r, p, q)) hEC0 hu
      (by rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pu qu
    refine ⟨(r, p, q), ⟨⟨hEC0, ru, pu, qu, ru, pu, qu⟩, fun z hz => Or.inl ?_⟩, hπ⟩
    rw [hπ]
    exact (List.isCycle_formPerm hnd (by omega)).sameCycle (hadj u hu).ne' (hadj z hz).ne'
  · -- the path is determined
    rintro φ - l ⟨hl, hh, -⟩ l' ⟨hl', hh', -⟩ r1 r2
    have n1 : (u :: l).Nodup := List.nodup_cons.2 ⟨by rw [hl.mem]; simp, hl.nodup⟩
    have n2 : (u :: l').Nodup := List.nodup_cons.2 ⟨by rw [hl'.mem]; simp, hl'.nodup⟩
    exact formPerm_inj_cons n1 n2 (ne_nil_of_head? hh) (ne_nil_of_head? hh') (r1.symm.trans r2)
  · -- the colouring is determined
    rintro l - φ hφ φ' hφ' r1 r2
    exact ec_ext h hφ.1.1 hφ'.1.1 (r1.trans r2.symm)

/-- **Bridge E.** The colourings in normal form at `u` whose last two matchings form a
Hamiltonian cycle are the Hamiltonian paths of `G − u` between the two neighbours that these
matchings give to `u`: the Hamiltonian cycles that avoid the edge `u a1`. -/
theorem bridge_E (h : CB H B col) (hu : u ∈ B) (hNu : nb H B u = {a1, a2, a3}) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ Fx B u u (gamP col φ.2.1 φ.2.2)}.ncard =
      P H (B.erase u) a2 a3 := by
  by_cases hcu : col u = true
  · exact bridge_E_aux h hu hcu hNu
  · rw [← bridge_E_aux (CB_flip h) hu (by simpa using hcu) hNu]
    congr 1
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k1, k2⟩
      refine ⟨k1, ?_⟩
      rw [gamP_flip h k1.1.2.1 k1.1.2.2.1]
      intro z hz
      simpa using k2 z hz
    · rintro ⟨k1, k2⟩
      refine ⟨k1, ?_⟩
      rw [gamP_flip h k1.1.2.1 k1.1.2.2.1] at k2
      intro z hz
      simpa using k2 z hz

/-! ### Proposition R9, part 1 -/

/-- The three matchings of the colouring have the same sign: by the sign rule, the three
alternating permutations have the same sign. -/
def SS (col : V → Bool) (φ : Tri V) : Prop :=
  Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = Equiv.Perm.sign (gamP col φ.1 φ.2.2) ∧
    Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = Equiv.Perm.sign (gamP col φ.1 φ.2.1)

/-- `F_eq`: the number of edge colourings whose three matchings have the same sign. Each
colouring is counted once, in its normal form at `u`. -/
def Feq (H : SimpleGraph V) (B : Finset V) (col : V → Bool) (u a1 a2 a3 : V) : ℕ :=
  {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ SS col φ}.ncard

/-- `F_ne`: the number of edge colourings whose three matchings do not have the same sign. -/
def Fne (H : SimpleGraph V) (B : Finset V) (col : V → Bool) (u a1 a2 a3 : V) : ℕ :=
  {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧ ¬ SS col φ}.ncard

lemma signs_even (sa sb sc : ℤˣ) [Decidable (sa = -1)] [Decidable (sb = -1)]
    [Decidable (sc = -1)] [Decidable (sa = sb ∧ sa = sc)] (hk : sc * sb * sa = 1) :
    ((if sa = -1 then 1 else 0) + (if sb = -1 then 1 else 0) + (if sc = -1 then 1 else 0) : ℕ) =
      if sa = sb ∧ sa = sc then 0 else 2 := by
  have e1 : ((1 : ℤˣ) = -1) = False := eq_false (by decide)
  have e2 : ((-1 : ℤˣ) = 1) = False := eq_false (by decide)
  rcases Int.units_eq_one_or sa with rfl | rfl <;>
    rcases Int.units_eq_one_or sb with rfl | rfl <;>
    rcases Int.units_eq_one_or sc with rfl | rfl <;>
    first
      | (exfalso; revert hk; decide)
      | simp only [e1, e2, ite_false, ite_true, and_self, and_false, false_and, and_true]

lemma signs_odd (sa sb sc : ℤˣ) [Decidable (sa = -1)] [Decidable (sb = -1)]
    [Decidable (sc = -1)] [Decidable (sa = sb ∧ sa = sc)] (hk : sc * sb * sa = -1) :
    ((if sa = -1 then 1 else 0) + (if sb = -1 then 1 else 0) + (if sc = -1 then 1 else 0) : ℕ) =
      if sa = sb ∧ sa = sc then 3 else 1 := by
  have e1 : ((1 : ℤˣ) = -1) = False := eq_false (by decide)
  have e2 : ((-1 : ℤˣ) = 1) = False := eq_false (by decide)
  rcases Int.units_eq_one_or sa with rfl | rfl <;>
    rcases Int.units_eq_one_or sb with rfl | rfl <;>
    rcases Int.units_eq_one_or sc with rfl | rfl <;>
    first
      | (exfalso; revert hk; decide)
      | simp only [e1, e2, ite_false, ite_true, and_self, and_false, false_and, and_true]

/-- The colourings in which a pair of matchings forms an odd number of cycles, summed over
the three pairs, counted through the signs. -/
lemma sum_signs (h : CB H B col) (hm : B.card = 2 * m) (hu : u ∈ B) (a1 a2 a3 : V) :
    {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1}.ncard +
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard +
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.1) = -1}.ncard =
      if Even m then 2 * Fne H B col u a1 a2 a3
      else 3 * Feq H B col u a1 a2 a3 + Fne H B col u a1 a2 a3 := by
  have hfin : (NN H B u u a1 a2 a3 a1 a2 a3).Finite := Set.toFinite _
  unfold Feq Fne
  rw [ncard_filter _ hfin, ncard_filter _ hfin, ncard_filter _ hfin, ncard_filter _ hfin,
    ncard_filter _ hfin, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have tri : ∀ φ ∈ hfin.toFinset, Equiv.Perm.sign (gamP col φ.1 φ.2.1) *
      Equiv.Perm.sign (gamP col φ.1 φ.2.2) * Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) =
      (-1) ^ m := by
    intro φ hφ
    obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := hfin.mem_toFinset.1 hφ
    exact sign_triple h ha hb hc hm ⟨u, hu⟩
  by_cases hme : Even m
  · rw [ite_eq_left hme]
    refine (Finset.sum_congr rfl (g := fun φ => if SS col φ then 0 else 2)
      fun φ hφ => ?_).trans ?_
    · have := tri φ hφ
      rw [hme.neg_one_pow] at this
      convert signs_even _ _ _ this
      exact Iff.rfl
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add, mul_comm]
      congr!
  · rw [ite_eq_right hme]
    have hmo := Nat.not_even_iff_odd.1 hme
    refine (Finset.sum_congr rfl (g := fun φ => if SS col φ then 3 else 1)
      fun φ hφ => ?_).trans ?_
    · have := tri φ hφ
      rw [hmo.neg_one_pow] at this
      convert signs_odd _ _ _ this
      exact Iff.rfl
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
      congr!

/-- The number of Hamiltonian cycles is congruent modulo 4 to the number of pairs (colouring,
pair of its matchings that forms an odd number of cycles). -/
lemma hc_signs (h : CB H B col) (hm : B.card = 2 * m) (hu : u ∈ B)
    (hNu : nb H B u = {a1, a2, a3}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    hc H B ≡ {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1}.ncard +
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard +
      {φ : Tri V | φ ∈ NN H B u u a1 a2 a3 a1 a2 a3 ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.1) = -1}.ncard [MOD 4] := by
  have h6 := h.six_le hu
  have hcard : 1 < (B.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  have kA := countA4 h hm hu a1 a2 a3
  rw [bridge_E h hu hNu] at kA
  have kB := countA4 h hm hu a2 a1 a3
  rw [bridge_E h hu (by rw [hNu, Finset.insert_comm]),
    ← ncard_rotB (fun g => Equiv.Perm.sign g = -1)] at kB
  have kC := countA4 h hm hu a3 a1 a2
  rw [bridge_E h hu (by
      rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
    ← ncard_rotC (fun g => Equiv.Perm.sign g = -1)] at kC
  rw [hc_vertex hu hNu h12 h13 h23 hcard]
  unfold Nat.ModEq at *
  omega

/-- **Proposition R9, part 1, `m` even**: `HC ≡ 2 F_ne (mod 4)`. -/
theorem prop6_even (h : CB H B col) (hm : B.card = 2 * m) (hme : Even m) (hu : u ∈ B)
    (hNu : nb H B u = {a1, a2, a3}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    hc H B ≡ 2 * Fne H B col u a1 a2 a3 [MOD 4] := by
  have k := hc_signs h hm hu hNu h12 h13 h23
  rw [sum_signs h hm hu, ite_eq_left hme] at k
  exact k

/-- **Proposition R9, part 1, `m` odd**: `HC ≡ 3 F_eq + F_ne (mod 4)`. -/
theorem prop6_odd (h : CB H B col) (hm : B.card = 2 * m) (hmo : Odd m) (hu : u ∈ B)
    (hNu : nb H B u = {a1, a2, a3}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    hc H B ≡ 3 * Feq H B col u a1 a2 a3 + Fne H B col u a1 a2 a3 [MOD 4] := by
  have k := hc_signs h hm hu hNu h12 h13 h23
  rw [sum_signs h hm hu, ite_eq_right (Nat.not_even_iff_odd.2 hmo)] at k
  exact k

end Research.Projects.HamiltonianCyclesMod4

end
