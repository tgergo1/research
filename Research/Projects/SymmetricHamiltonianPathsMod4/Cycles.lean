/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# Cycles of a permutation multiplied by a transposition

Elementary facts on the relation `Equiv.Perm.SameCycle`, for a permutation `π` of a finite type
and `swap a b * π`, and the operation `rev π v`, which reverses all cycles of `π` except the one
through `v`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset

/-- A finite set with an involution without fixed points has an even number of elements. -/
lemma even_card_of_invol {α : Type*} (s : Finset α) (g : α → α) (hg : ∀ x ∈ s, g x ∈ s)
    (hinv : ∀ x ∈ s, g (g x) = x) (hne : ∀ x ∈ s, g x ≠ x) : Even s.card := by
  have h : ∑ _x ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => g x) (fun _ _ => rfl) (fun x hx _ => hne x hx) hg hinv
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
  exact even_iff_two_dvd.2 h

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sc_invariant {π : Perm V} {T : V → Prop} (hT : ∀ x, T x → T (π x)) {a x : V}
    (ha : T a) (h : π.SameCycle a x) : T x := by
  obtain ⟨i, _, rfl⟩ := h.exists_pow_eq'
  clear h
  induction i with
  | zero => exact ha
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hT _ (ih (by omega))

lemma sc_congr {π σ : Perm V} {T : V → Prop} (hT : ∀ x, T x → T (π x))
    (hag : ∀ x, T x → σ x = π x) {a x : V} (ha : T a) (h : π.SameCycle a x) :
    σ.SameCycle a x := by
  refine (sc_invariant (π := π) (T := fun x => T x ∧ σ.SameCycle a x) ?_
    ⟨ha, Perm.SameCycle.refl _ _⟩ h).2
  rintro x ⟨h1, h2⟩
  refine ⟨hT x h1, ?_⟩
  rw [← hag x h1]
  exact Perm.sameCycle_apply_right.2 h2

lemma swap_mul_swap_mul (a b : V) (π : Perm V) : swap a b * (swap a b * π) = π := by
  rw [← mul_assoc, swap_mul_self, one_mul]

/-- If `a` and `b` lie in different cycles of `π`, they lie in the same cycle of
`swap a b * π`. -/
lemma sc_swap_mul_of_not {π : Perm V} {a b : V} (h : ¬ π.SameCycle a b) :
    (swap a b * π).SameCycle a b := by
  classical
  by_contra hb
  let S : Finset V := univ.filter fun x => π.SameCycle a x ∧ (swap a b * π).SameCycle a x
  have haS : a ∈ S := by simp [S, Perm.SameCycle.refl]
  have hsub : S.image π ⊆ S.erase a := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
    have h3 : π.SameCycle a (π x) := Perm.sameCycle_apply_right.2 h1
    have h4 : (swap a b * π).SameCycle a ((swap a b * π) x) := Perm.sameCycle_apply_right.2 h2
    rw [Perm.mul_apply] at h4
    have hxb : π x ≠ b := fun e => h (e ▸ h3)
    have hxa : π x ≠ a := by
      intro e
      rw [e, swap_apply_left] at h4
      exact hb h4
    rw [swap_apply_of_ne_of_ne hxa hxb] at h4
    exact Finset.mem_erase.2 ⟨hxa, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ π.injective, Finset.card_erase_of_mem haS] at this
  have := Finset.card_pos.2 ⟨a, haS⟩
  omega

/-- The union of the cycles through `a` and `b` is the same for `π` and `swap a b * π`. -/
lemma sc_or_swap_mul {π : Perm V} {a b x : V}
    (h : π.SameCycle a x ∨ π.SameCycle b x) :
    (swap a b * π).SameCycle a x ∨ (swap a b * π).SameCycle b x := by
  set σ := swap a b * π with hσ
  have hT : ∀ y, (σ.SameCycle a y ∨ σ.SameCycle b y) →
      (σ.SameCycle a (π y) ∨ σ.SameCycle b (π y)) := by
    intro y hy
    have h1 : σ.SameCycle a (σ y) ∨ σ.SameCycle b (σ y) :=
      hy.imp Perm.sameCycle_apply_right.2 Perm.sameCycle_apply_right.2
    have h2 : σ y = swap a b (π y) := rfl
    by_cases e1 : π y = a
    · rw [e1]; exact Or.inl (Perm.SameCycle.refl _ _)
    by_cases e2 : π y = b
    · rw [e2]; exact Or.inr (Perm.SameCycle.refl _ _)
    rwa [h2, swap_apply_of_ne_of_ne e1 e2] at h1
  rcases h with h | h
  · exact sc_invariant hT (Or.inl (Perm.SameCycle.refl _ _)) h
  · exact sc_invariant hT (Or.inr (Perm.SameCycle.refl _ _)) h

lemma sc_or_swap_mul_iff {π : Perm V} {a b x : V} :
    ((swap a b * π).SameCycle a x ∨ (swap a b * π).SameCycle b x) ↔
      (π.SameCycle a x ∨ π.SameCycle b x) := by
  refine ⟨fun h => ?_, sc_or_swap_mul⟩
  have := sc_or_swap_mul h
  rwa [swap_mul_swap_mul] at this

/-- If `a ≠ b` lie in the same cycle of `π`, they lie in different cycles of `swap a b * π`. -/
lemma not_sc_swap_mul {π : Perm V} {a b : V} (hab : a ≠ b) (h : π.SameCycle a b) :
    ¬ (swap a b * π).SameCycle a b := by
  intro h'
  set σ := swap a b * π with hσ
  have hU : ∀ x, σ.SameCycle a x ↔ π.SameCycle a x := by
    intro x
    have := sc_or_swap_mul_iff (π := π) (a := a) (b := b) (x := x)
    rw [← hσ] at this
    have e1 : σ.SameCycle b x → σ.SameCycle a x := fun k => h'.trans k
    have e2 : π.SameCycle b x → π.SameCycle a x := fun k => h.trans k
    tauto
  have hπa : π a ≠ a := fun e => hab (by
    obtain ⟨i, hi⟩ := h
    rw [← hi, Perm.zpow_apply_eq_self_of_apply_eq_self e])
  have hσa : σ a ≠ a := fun e => hab (by
    obtain ⟨i, hi⟩ := h'
    rw [← hi, Perm.zpow_apply_eq_self_of_apply_eq_self e])
  have hmul : σ.cycleOf a = swap a b * π.cycleOf a := by
    ext x
    rw [Perm.mul_apply, Perm.cycleOf_apply, Perm.cycleOf_apply]
    by_cases hx : π.SameCycle a x
    · rw [ite_eq_left hx, ite_eq_left ((hU x).2 hx)]; rfl
    · rw [ite_eq_right hx, ite_eq_right (fun k => hx ((hU x).1 k))]
      rw [swap_apply_of_ne_of_ne]
      · rintro rfl; exact hx (Perm.SameCycle.refl _ _)
      · rintro rfl; exact hx h
  have hsupp : (σ.cycleOf a).support = (π.cycleOf a).support := by
    ext x
    rw [Perm.mem_support_cycleOf_iff' hσa, Perm.mem_support_cycleOf_iff' hπa, hU]
  have s1 := (Perm.isCycle_cycleOf σ hσa).sign
  have s2 := (Perm.isCycle_cycleOf π hπa).sign
  rw [hsupp, ← s2, hmul, Perm.sign_mul, Perm.sign_swap hab] at s1
  rcases Int.units_eq_one_or (Perm.sign (π.cycleOf a)) with e | e <;> rw [e] at s1 <;>
    exact absurd s1 (by decide)

/-- Away from the cycles through `a` and `b`, the cycles of `π` and `swap a b * π` coincide. -/
lemma sc_swap_mul_of_outside {π : Perm V} {a b v x : V} (h1 : ¬ π.SameCycle a v)
    (h2 : ¬ π.SameCycle b v) (h : π.SameCycle v x) : (swap a b * π).SameCycle v x := by
  refine sc_congr (T := fun y => ¬ π.SameCycle a y ∧ ¬ π.SameCycle b y) ?_ ?_ ⟨h1, h2⟩ h
  · rintro y ⟨k1, k2⟩
    exact ⟨fun k => k1 (Perm.sameCycle_apply_right.1 k),
      fun k => k2 (Perm.sameCycle_apply_right.1 k)⟩
  · rintro y ⟨k1, k2⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
    · intro e; exact k1 (Perm.sameCycle_apply_right.1 (e ▸ Perm.SameCycle.refl _ _))
    · intro e; exact k2 (Perm.sameCycle_apply_right.1 (e ▸ Perm.SameCycle.refl _ _))

/-! ### Reversing the cycles that avoid `v` -/

/-- The permutation that agrees with `π` on the cycle through `v` and with `π⁻¹` elsewhere. -/
def rev (π : Perm V) (v : V) : Perm V := π⁻¹ * (π.cycleOf v * π.cycleOf v)

lemma rev_apply_of_sc {π : Perm V} {v x : V} (h : π.SameCycle v x) : rev π v x = π x := by
  have h' : π.SameCycle v (π x) := Perm.sameCycle_apply_right.2 h
  simp [rev, Perm.cycleOf_apply, h]

lemma rev_apply_of_not {π : Perm V} {v x : V} (h : ¬ π.SameCycle v x) :
    rev π v x = π⁻¹ x := by
  simp [rev, Perm.cycleOf_apply, h]

lemma sc_rev_iff_v {π : Perm V} {v x : V} : (rev π v).SameCycle v x ↔ π.SameCycle v x := by
  constructor
  · intro h
    refine sc_invariant (π := rev π v) (T := fun y => π.SameCycle v y) ?_ (Perm.SameCycle.refl _ _) h
    intro y hy
    rw [rev_apply_of_sc hy]
    exact Perm.sameCycle_apply_right.2 hy
  · intro h
    exact sc_congr (T := fun y => π.SameCycle v y) (fun y => Perm.sameCycle_apply_right.2)
      (fun y hy => rev_apply_of_sc hy) (Perm.SameCycle.refl _ _) h

lemma rev_rev (π : Perm V) (v : V) : rev (rev π v) v = π := by
  ext x
  by_cases h : π.SameCycle v x
  · rw [rev_apply_of_sc (sc_rev_iff_v.2 h), rev_apply_of_sc h]
  · rw [rev_apply_of_not (fun k => h (sc_rev_iff_v.1 k)), Perm.inv_eq_iff_eq, rev_apply_of_not]
    · simp
    · intro k; exact h (Perm.sameCycle_apply_right.1 k)

lemma sc_rev_of_not {π : Perm V} {v x y : V} (hx : ¬ π.SameCycle v x) (h : π.SameCycle x y) :
    (rev π v).SameCycle x y := by
  refine sc_congr (π := π⁻¹) (T := fun y => ¬ π.SameCycle v y) ?_ ?_ hx
    (Perm.sameCycle_inv.2 h)
  · intro y hy k
    exact hy (by simpa using Perm.sameCycle_apply_right.2 k)
  · intro y hy
    exact rev_apply_of_not hy

lemma sc_rev_iff {π : Perm V} {v x y : V} : (rev π v).SameCycle x y ↔ π.SameCycle x y := by
  have key : ∀ {ρ : Perm V}, ρ.SameCycle x y → (rev ρ v).SameCycle x y := by
    intro ρ h
    by_cases hx : ρ.SameCycle v x
    · exact (sc_rev_iff_v.2 hx).symm.trans (sc_rev_iff_v.2 (hx.trans h))
    · exact sc_rev_of_not hx h
  refine ⟨fun h => ?_, key⟩
  have := key h
  rwa [rev_rev] at this

end Research.Projects.SymmetricHamiltonianPathsMod4
