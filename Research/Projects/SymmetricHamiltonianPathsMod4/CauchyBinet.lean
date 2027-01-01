/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# The Cauchy–Binet formula

`det_mul_transpose_eq_sum`: for `ι × Ω` matrices `A` and `B` over a commutative ring,
`det (A * Bᵀ)` is the sum over the subsets `T` of `Ω` with `|T| = |ι|` of the product of the minors
of `A` and `B` on the columns `T`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {ι Ω R : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [CommRing R]

/-- The product of the minors of `A` and `B` on the columns `T`; it is `0` if `|T| ≠ |ι|`. -/
noncomputable def cbTerm (A B : Matrix ι Ω R) (T : Finset Ω) : R :=
  if h : Fintype.card ι = Fintype.card T then
    (A.submatrix id fun i => (Fintype.equivOfCardEq h i).1).det *
      (B.submatrix id fun i => (Fintype.equivOfCardEq h i).1).det
  else 0

lemma det_mul_transpose_aux (A B : Matrix ι Ω R) :
    (A * Bᵀ).det = ∑ p : ι → Ω, (∏ i, B i (p i)) * (A.submatrix id p).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply,
    Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  ring

theorem det_mul_transpose_eq_sum (A B : Matrix ι Ω R) :
    (A * Bᵀ).det = ∑ T : Finset Ω, cbTerm A B T := by
  rw [det_mul_transpose_aux,
    ← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Finset Ω)))
      (g := fun p : ι → Ω => univ.image p) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : Fintype.card ι = Fintype.card T
  · let e := Fintype.equivOfCardEq h
    have hT : cbTerm A B T = (A.submatrix id fun i => (e i).1).det *
        (B.submatrix id fun i => (e i).1).det := dite_eq_left h
    rw [hT, ← Matrix.det_transpose (B.submatrix id _), Matrix.det_apply' (B.submatrix id _)ᵀ,
      Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (σ : Perm ι) _ => fun i => (e (σ i)).1) ?_ ?_ ?_ ?_
    · intro σ _
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e (σ i)).2
      · intro hx
        exact ⟨σ.symm (e.symm ⟨x, hx⟩), by simp⟩
    · intro σ _ σ' _ hσ
      ext i
      exact e.injective (Subtype.ext (congrFun hσ i))
    · intro p hp
      have hp := (Finset.mem_filter.1 hp).2
      have hmem : ∀ i, p i ∈ T := fun i => hp ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)
      let f : ι → ι := fun i => e.symm ⟨p i, hmem i⟩
      have hf : Function.Surjective f := by
        intro j
        have : (e j).1 ∈ univ.image p := hp ▸ (e j).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 this
        exact ⟨i, by simp [f, hi]⟩
      exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hf), Finset.mem_univ _,
        funext fun i => by simp [f]⟩
    · intro σ _
      have h1 : (A.submatrix id fun i => (e (σ i)).1).det =
          ((Perm.sign σ : ℤ) : R) * (A.submatrix id fun i => (e i).1).det := by
        rw [← Matrix.det_permute' σ]; rfl
      rw [h1]
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id]
      ring
  · rw [cbTerm, dite_eq_right h]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp := (Finset.mem_filter.1 hp).2
    have hinj : ¬ Function.Injective p := by
      intro hi
      apply h
      rw [Fintype.card_coe, ← hp, Finset.card_image_of_injective _ hi, Finset.card_univ]
    rw [Function.not_injective_iff] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    rw [Matrix.det_zero_of_column_eq hne fun k => by simp [hij], mul_zero]

end Research.Projects.SymmetricHamiltonianPathsMod4
