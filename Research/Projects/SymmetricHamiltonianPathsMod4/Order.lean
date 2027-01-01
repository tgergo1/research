/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Cycles

/-!
# Hamiltonian paths and an involution (combinatorial part of Theorem H)

A Hamiltonian path `u = y₁, …, y_K = v` is encoded by the cyclic permutation `y_i ↦ y_{i+1}`,
`v ↦ u`. For a symmetric relation `E` on `V`, `hamPerms E u v` is the set of the permutations `π`
with a single cycle, `π v = u` and `E x (π x)` for all `x ≠ v`.

`four_dvd_card_hamPerms`: let `τ` be an involution that preserves `E`, fixes `u ≠ v` and moves at
least four vertices, among them `a`. If the set `thetaSet E u v a (τ a)` has an even number of
elements, then `4 ∣ (hamPerms E u v).card`. The proof follows Lemma H, Lemma H′ and Theorem H of the
attempt record (section 11).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `π v = u`, and `π` moves along `E` outside `v`. -/
def Good (E : V → V → Prop) (u v : V) (π : Perm V) : Prop :=
  π v = u ∧ ∀ x, x ≠ v → E x (π x)

open Classical in
/-- The cyclic permutations that encode the Hamiltonian paths from `u` to `v`. -/
noncomputable def hamPerms (E : V → V → Prop) (u v : V) : Finset (Perm V) :=
  univ.filter fun π => Good E u v π ∧ ∀ x, π.SameCycle v x

open Classical in
/-- The permutations `π` such that `swap a b * π` has an odd number of invariant sets that
contain `a` and contain neither `b` nor `v`. -/
noncomputable def thetaSet (E : V → V → Prop) (u v a b : V) : Finset (Perm V) :=
  univ.filter fun π => Good E u v π ∧ ¬ (swap a b * π).SameCycle a b ∧
    ¬ (swap a b * π).SameCycle a v ∧
    ∀ x, (swap a b * π).SameCycle a x ∨ (swap a b * π).SameCycle b x ∨
      (swap a b * π).SameCycle v x

lemma good_rev {E : V → V → Prop} (hE : ∀ x y, E x y → E y x) {u v : V} {π : Perm V}
    (h : Good E u v π) : Good E u v (rev π v) := by
  refine ⟨by rw [rev_apply_of_sc (Perm.SameCycle.refl _ _)]; exact h.1, fun x hx => ?_⟩
  by_cases hs : π.SameCycle v x
  · rw [rev_apply_of_sc hs]; exact h.2 x hx
  · rw [rev_apply_of_not hs]
    have hne : π⁻¹ x ≠ v := by
      intro e
      apply hs
      rw [← Perm.sameCycle_inv, ← Perm.sameCycle_apply_right, e]
    have := h.2 _ hne
    have e : π (π⁻¹ x) = x := π.apply_symm_apply _
    rw [e] at this
    exact hE _ _ this

section Involution

variable {E : V → V → Prop} {u v : V} {τ : Perm V}

lemma inv_eq_of_invol (hτ : ∀ x, τ (τ x) = x) (x : V) : τ⁻¹ x = τ x := by
  rw [Perm.inv_eq_iff_eq, hτ]

lemma conj_apply (hτ : ∀ x, τ (τ x) = x) (π : Perm V) (x : V) :
    (τ * π * τ⁻¹) x = τ (π (τ x)) := by
  rw [Perm.mul_apply, Perm.mul_apply, inv_eq_of_invol hτ]

lemma good_conj (hτ : ∀ x, τ (τ x) = x) (hτE : ∀ x y, E x y → E (τ x) (τ y)) (hu : τ u = u)
    (hv : τ v = v) {π : Perm V} (h : Good E u v π) : Good E u v (τ * π * τ⁻¹) := by
  refine ⟨by rw [conj_apply hτ, hv, h.1, hu], fun x hx => ?_⟩
  have h1 : τ x ≠ v := fun e => hx (by rw [← hτ x, e, hv])
  have := hτE _ _ (h.2 _ h1)
  rw [hτ] at this
  rwa [conj_apply hτ]

lemma conj_conj (hτ : ∀ x, τ (τ x) = x) (π : Perm V) : τ * (τ * π * τ⁻¹) * τ⁻¹ = π := by
  ext x; rw [conj_apply hτ, conj_apply hτ, hτ, hτ]

/-- A family of permutations all of whose vertices outside the cycle of `v` lie in one cycle, and
which is closed under `rev` and under conjugation by `τ`, has an even number of elements if `τ`
moves at least four vertices. -/
lemma even_card_two_cycles (hE : ∀ x y, E x y → E y x) (hτ : ∀ x, τ (τ x) = x)
    (hτE : ∀ x y, E x y → E (τ x) (τ y)) (hu : τ u = u) (hv : τ v = v) {a c : V}
    (ha : τ a ≠ a) (hc : τ c ≠ c) (hca : c ≠ a) (hca' : c ≠ τ a) (P : Perm V → Prop)
    (hPr : ∀ π, P π → P (rev π v)) (hPt : ∀ π, P π → P (τ * π * τ⁻¹))
    (hP1 : ∀ π, P π → ∀ x y, ¬ π.SameCycle v x → ¬ π.SameCycle v y → π.SameCycle x y)
    (s : Finset (Perm V)) (hs : ∀ π, π ∈ s ↔ Good E u v π ∧ P π) : Even s.card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun π => rev π v = π)]
  refine Even.add ?_ ?_
  · refine even_card_of_invol _ (fun π => τ * π * τ⁻¹) ?_ (fun π _ => conj_conj hτ π) ?_
    · intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hπ
      obtain ⟨h3, h4⟩ := (hs π).1 h1
      refine Finset.mem_filter.2 ⟨(hs _).2 ⟨good_conj hτ hτE hu hv h3, hPt _ h4⟩, ?_⟩
      ext x
      have hiff : (τ * π * τ⁻¹).SameCycle v x ↔ π.SameCycle v (τ x) := by
        rw [Perm.sameCycle_conj, inv_eq_of_invol hτ, inv_eq_of_invol hτ, hv]
      by_cases hx : π.SameCycle v (τ x)
      · rw [rev_apply_of_sc (hiff.2 hx)]
      · rw [rev_apply_of_not (fun k => hx (hiff.1 k)), Perm.inv_eq_iff_eq, conj_apply hτ,
          conj_apply hτ, hτ]
        have := rev_apply_of_not hx
        rw [h2] at this
        have e : π (π⁻¹ (τ x)) = τ x := π.apply_symm_apply _
        rw [this, e, hτ]
    · intro π hπ hfix
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hπ
      obtain ⟨_, h4⟩ := (hs π).1 h1
      have hcomm : ∀ x, τ (π x) = π (τ x) := by
        intro x
        have := congrArg (fun f : Perm V => f (τ x)) hfix
        rwa [conj_apply hτ, hτ] at this
      have hτv : ∀ x, π.SameCycle v x → τ x = x := by
        intro x hx
        refine sc_invariant (T := fun y => τ y = y) (fun y hy => ?_) hv hx
        rw [hcomm, hy]
      have hna : ¬ π.SameCycle v a := fun k => ha (hτv _ k)
      have hnc : ¬ π.SameCycle v c := fun k => hc (hτv _ k)
      have hnb : ¬ π.SameCycle v (τ a) := fun k => ha (by
        have := hτv _ k
        rw [hτ] at this; exact this.symm)
      have hππ : π (π a) = a := by
        have := rev_apply_of_not hna
        rw [h2] at this
        rw [this]; simp
      have hcyc : ∀ x, ¬ π.SameCycle v x → x = a ∨ x = π a := by
        intro x hx
        refine sc_invariant (π := π) (T := fun y => y = a ∨ y = π a) ?_ (Or.inl rfl)
          (hP1 π h4 a x hna hx)
        rintro y (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl hππ
      have e1 : τ a = π a := (hcyc _ hnb).resolve_left ha
      rcases hcyc c hnc with e | e
      · exact hca e
      · exact hca' (by rw [e1, e])
  · refine even_card_of_invol _ (fun π => rev π v) ?_ (fun π _ => rev_rev π v) ?_
    · intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hπ
      obtain ⟨h3, h4⟩ := (hs π).1 h1
      refine Finset.mem_filter.2 ⟨(hs _).2 ⟨good_rev hE h3, hPr _ h4⟩, ?_⟩
      rw [rev_rev]
      exact fun e => h2 e.symm
    · intro π hπ
      exact (Finset.mem_filter.1 hπ).2

lemma swap_mul_conj (hτ : ∀ x, τ (τ x) = x) (a : V) (π : Perm V) :
    swap a (τ a) * (τ * π * τ⁻¹) = τ * (swap a (τ a) * π) * τ⁻¹ := by
  have h : τ * swap a (τ a) = swap a (τ a) * τ := by
    rw [Equiv.mul_swap_eq_swap_mul, hτ, swap_comm]
  calc _ = (swap a (τ a) * τ) * π * τ⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

/-- **Theorem H** (combinatorial form): the number of Hamiltonian paths is twice the number of
those in which `a` comes before `τ a`, and the parity of the latter is that of `thetaSet`. -/
theorem four_dvd_card_hamPerms (hE : ∀ x y, E x y → E y x) (hτ : ∀ x, τ (τ x) = x)
    (hτE : ∀ x y, E x y → E (τ x) (τ y)) (hu : τ u = u) (hv : τ v = v) {a c : V}
    (ha : τ a ≠ a) (hc : τ c ≠ c) (hca : c ≠ a) (hca' : c ≠ τ a)
    (h : Even (thetaSet E u v a (τ a)).card) : 4 ∣ (hamPerms E u v).card := by
  classical
  let P : Perm V → Prop := fun π => π.SameCycle a (τ a) ∧ ¬ π.SameCycle a v ∧
    ∀ x, π.SameCycle a x ∨ π.SameCycle v x
  let A₁ : Finset (Perm V) := (hamPerms E u v).filter
    fun π => ¬ (swap a (τ a) * π).SameCycle a v
  let A₂ : Finset (Perm V) := univ.filter fun π => Good E u v π ∧ P π
  have hA₂ : Even A₂.card := by
    refine even_card_two_cycles hE hτ hτE hu hv ha hc hca hca' P ?_ ?_ ?_ A₂ (by simp [A₂])
    · rintro π ⟨h1, h2, h3⟩
      simp only [P, sc_rev_iff]
      exact ⟨h1, h2, h3⟩
    · rintro π ⟨h1, h2, h3⟩
      simp only [P, Perm.sameCycle_conj, inv_eq_of_invol hτ, hτ, hv]
      refine ⟨h1.symm, fun k => h2 (h1.trans k), fun x => ?_⟩
      exact (h3 (τ x)).imp (fun k => h1.symm.trans k) id
    · rintro π ⟨_, _, h3⟩ x y hx hy
      exact ((h3 x).resolve_right hx).symm.trans ((h3 y).resolve_right hy)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    have h3 := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.2 a
    exact (Finset.mem_filter.1 h2).2.2.2.1 h3.symm
  have hunion : thetaSet E u v a (τ a) = A₁ ∪ A₂ := by
    ext π
    simp only [thetaSet, A₁, A₂, P, hamPerms, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    set b := τ a with hb
    have hU : ∀ x, _ ↔ _ := fun x => sc_or_swap_mul_iff (π := π) (a := a) (b := b) (x := x)
    constructor
    · rintro ⟨hg, h1, h2, h3⟩
      have hab : π.SameCycle a b := by
        by_contra k; exact h1 (sc_swap_mul_of_not k)
      have hb' : ∀ x, π.SameCycle b x → π.SameCycle a x := fun x k => hab.trans k
      by_cases hav : π.SameCycle a v
      · refine Or.inl ⟨⟨hg, fun x => hav.symm.trans ?_⟩, h2⟩
        have hx : (swap a b * π).SameCycle a x ∨ (swap a b * π).SameCycle b x := by
          rcases h3 x with k | k | k
          · exact Or.inl k
          · exact Or.inr k
          · rcases (hU v).2 (Or.inl hav) with k' | k'
            · exact absurd k' h2
            · exact Or.inr (k'.trans k)
        rcases (hU x).1 hx with k | k
        · exact k
        · exact hb' x k
      · refine Or.inr ⟨hg, hab, hav, fun x => ?_⟩
        have hnot : ¬ ((swap a b * π).SameCycle a v ∨ (swap a b * π).SameCycle b v) := by
          rw [hU]
          rintro (k | k)
          · exact hav k
          · exact hav (hb' v k)
        rcases or_assoc.2 (h3 x) with k | k
        · rcases (hU x).1 k with k | k
          · exact Or.inl k
          · exact Or.inl (hb' x k)
        · right
          have := sc_swap_mul_of_outside (fun k => hnot (Or.inl k)) (fun k => hnot (Or.inr k)) k
          rwa [swap_mul_swap_mul] at this
    · rintro (⟨⟨hg, h1⟩, h2⟩ | ⟨hg, h1, h2, h3⟩)
      · refine ⟨hg, not_sc_swap_mul ha.symm ((h1 a).symm.trans (h1 b)), h2, fun x => ?_⟩
        exact or_assoc.1 (Or.inl ((hU x).2 (Or.inl ((h1 a).symm.trans (h1 x)))))
      · have hbv : ¬ π.SameCycle b v := fun k => h2 (h1.trans k)
        refine ⟨hg, not_sc_swap_mul ha.symm h1, fun k => ?_, fun x => or_assoc.1 ?_⟩
        · rcases (hU v).1 (Or.inl k) with k | k
          · exact h2 k
          · exact hbv k
        · rcases h3 x with k | k
          · exact Or.inl ((hU x).2 (Or.inl k))
          · exact Or.inr (sc_swap_mul_of_outside h2 hbv k)
  have hA₁ : Even A₁.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj] at h
    exact (Nat.even_add.1 h).2 hA₂
  have hhalf : ((hamPerms E u v).filter fun π => ¬ ¬ (swap a (τ a) * π).SameCycle a v).card =
      A₁.card := by
    have key : ∀ π ∈ hamPerms E u v, τ * π * τ⁻¹ ∈ hamPerms E u v ∧
        ((swap a (τ a) * (τ * π * τ⁻¹)).SameCycle a v ↔
          ¬ (swap a (τ a) * π).SameCycle a v) := by
      intro π hπ
      simp only [hamPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨⟨good_conj hτ hτE hu hv hπ.1, fun x => ?_⟩, ?_⟩
      · rw [Perm.sameCycle_conj, inv_eq_of_invol hτ, inv_eq_of_invol hτ, hv]
        exact hπ.2 _
      · rw [swap_mul_conj hτ, Perm.sameCycle_conj, inv_eq_of_invol hτ, inv_eq_of_invol hτ, hv]
        have h1 := not_sc_swap_mul ha.symm ((hπ.2 a).symm.trans (hπ.2 (τ a)))
        have h2 := (sc_or_swap_mul_iff (π := π) (a := a) (b := τ a) (x := v)).2
          (Or.inl (hπ.2 a).symm)
        constructor
        · intro k k'; exact h1 (k'.trans k.symm)
        · intro k; exact h2.resolve_left k
    refine Finset.card_nbij' (fun π => τ * π * τ⁻¹) (fun π => τ * π * τ⁻¹) ?_ ?_
      (fun π _ => conj_conj hτ π) (fun π _ => conj_conj hτ π)
    · intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hπ
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(key π h1).1, fun k => h2 ((key π h1).2.1 k)⟩)
    · intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hπ
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(key π h1).1, fun k => k ((key π h1).2.2 h2)⟩)
  have htot := Finset.card_filter_add_card_filter_not (s := hamPerms E u v)
    (fun π => ¬ (swap a (τ a) * π).SameCycle a v)
  rw [hhalf] at htot
  obtain ⟨k, hk⟩ := hA₁
  change A₁.card + A₁.card = _ at htot
  exact ⟨k, by omega⟩

end Involution

end Research.Projects.SymmetricHamiltonianPathsMod4
