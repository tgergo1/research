/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# The degree bound, and a factorization of `L`

* `sum_det_eq_zero`: let `T` and `G k` be symmetric matrices over `F_2` indexed by `ι`, where the
  `G k` have zero diagonal and a common zero row `i₀`. If `|ι| - 1 < 2 |κ|`, then
  `∑ t : κ → F_2, det (T + ∑ k, t k • G k) = 0`. Permutations that are not involutions cancel with
  their inverses; the product along an involution is a polynomial in `t` of degree at most
  `(|ι| - 1) / 2`, whose sum over `F_2^κ` is zero (`MvPolynomial.sum_eval_eq_zero`). This is
  step (v) of the written proof, with the researcher's improvement by a common kernel vector.
* `exists_factor`: a symmetric `L` over `F_2` with `1` in its image is `U S Uᵀ` with `S` symmetric
  and invertible, the columns of `U` a basis of the image of `L`, and one column equal to `1`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset Matrix

section Matching

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The contribution of an involution `σ` to `sum_det_eq_zero`. -/
lemma sum_prod_involution (T : Matrix ι ι (ZMod 2)) (G : κ → Matrix ι ι (ZMod 2))
    (hT : T.IsSymm) (hG : ∀ k, (G k).IsSymm) (hd : ∀ k i, G k i i = 0) (i₀ : ι)
    (h₀ : ∀ k j, G k i₀ j = 0) (hcard : Fintype.card ι - 1 < 2 * Fintype.card κ)
    (σ : Equiv.Perm ι) (hσ : ∀ j, σ (σ j) = j) :
    ∑ t : κ → ZMod 2, ∏ j, (T + ∑ k, t k • G k) (σ j) j = 0 := by
  classical
  let e : ι → ℕ := fun j => (Fintype.equivFin ι j : ℕ)
  have he : ∀ i j, e i = e j → i = j := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext h)
  let A : Finset ι := univ.filter fun j => e j < e (σ j)
  let P : ι → MvPolynomial κ (ZMod 2) := fun j =>
    MvPolynomial.C (T (σ j) j) + ∑ k, MvPolynomial.C (G k (σ j) j) * MvPolynomial.X k
  let q : MvPolynomial κ (ZMod 2) :=
    MvPolynomial.C (∏ j with σ j = j, T j j) * ∏ j ∈ A, P j
  have hM : ∀ t : κ → ZMod 2, ∀ i j, (T + ∑ k, t k • G k) i j = T i j + ∑ k, t k * G k i j := by
    intro t i j
    simp [Matrix.add_apply, Matrix.sum_apply]
  have hsymm : ∀ t : κ → ZMod 2, ∀ i j,
      (T + ∑ k, t k • G k) i j = (T + ∑ k, t k • G k) j i := by
    intro t i j
    rw [hM, hM, hT.apply j i]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [(hG k).apply j i]
  have heval : ∀ t : κ → ZMod 2,
      ∏ j, (T + ∑ k, t k • G k) (σ j) j = MvPolynomial.eval t q := by
    intro t
    set M := T + ∑ k, t k • G k with hMdef
    have hP : ∀ j, MvPolynomial.eval t (P j) = M (σ j) j := by
      intro j
      rw [hMdef, hM]
      simp [P, mul_comm]
    have hq : MvPolynomial.eval t q = (∏ j with σ j = j, T j j) * ∏ j ∈ A, M (σ j) j := by
      simp only [q, map_mul, MvPolynomial.eval_C, map_prod, hP]
    rw [hq, ← Finset.prod_filter_mul_prod_filter_not univ (fun j => σ j = j)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2, hMdef, hM]
      simp [hd]
    · have hsplit : univ.filter (fun j => ¬ σ j = j) = A ∪ A.image σ := by
        ext j
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        constructor
        · intro h
          rcases lt_trichotomy (e j) (e (σ j)) with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd (he _ _ h1).symm h
          · exact Or.inr ⟨σ j, by rwa [hσ], hσ j⟩
        · rintro (h | ⟨i, hi, rfl⟩) h2
          · rw [h2] at h; exact lt_irrefl _ h
          · rw [hσ] at h2; rw [← h2] at hi; exact lt_irrefl _ hi
      have hdisj : Disjoint A (A.image σ) := by
        rw [Finset.disjoint_left]
        intro j hj hj2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj2
        have h1 := (Finset.mem_filter.1 hi).2
        have h2 := (Finset.mem_filter.1 hj).2
        rw [hσ] at h2
        omega
      rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => σ.injective h),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hσ, hMdef, hsymm t j (σ j)]
      generalize (T + ∑ k, t k • G k) (σ j) j = x
      revert x; decide
  have hzero : ∀ j, (j = i₀ ∨ σ j = i₀) → ∀ k, G k (σ j) j = 0 := by
    rintro j (h | h) k
    · rw [h, (hG k).apply, h₀]
    · rw [h, h₀]
  let B : Finset ι := A.filter fun j => j ≠ i₀ ∧ σ j ≠ i₀
  have hdegP : ∀ j, (P j).totalDegree ≤ if j ≠ i₀ ∧ σ j ≠ i₀ then 1 else 0 := by
    intro j
    split_ifs with h
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    · have : ∀ k, G k (σ j) j = 0 := hzero j (by tauto)
      simp [P, this]
  have hdeg : q.totalDegree ≤ B.card := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdegP j).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hB : 2 * B.card ≤ Fintype.card ι - 1 := by
    have hdisj : Disjoint B (B.image σ) := by
      rw [Finset.disjoint_left]
      intro j hj hj2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj2
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
      rw [hσ] at h2
      omega
    have hsub : B ∪ B.image σ ⊆ univ.erase i₀ := by
      intro j hj
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.1 hj with h | h
      · exact (Finset.mem_filter.1 h).2.1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hi).2.2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
    omega
  simp_rw [heval]
  apply MvPolynomial.sum_eval_eq_zero
  rw [ZMod.card]
  omega

/-- The degree bound of step (v): the sum of `det (T + ∑ k, t k • G k)` over all `t` vanishes
when the number of parameters exceeds `(|ι| - 1) / 2`. -/
theorem sum_det_eq_zero (T : Matrix ι ι (ZMod 2)) (G : κ → Matrix ι ι (ZMod 2))
    (hT : T.IsSymm) (hG : ∀ k, (G k).IsSymm) (hd : ∀ k i, G k i i = 0) (i₀ : ι)
    (h₀ : ∀ k j, G k i₀ j = 0) (hcard : Fintype.card ι - 1 < 2 * Fintype.card κ) :
    ∑ t : κ → ZMod 2, (T + ∑ k, t k • G k).det = 0 := by
  classical
  have hsign : ∀ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ZMod 2) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> rfl
  simp_rw [Matrix.det_apply', hsign, one_mul]
  rw [Finset.sum_comm]
  have hsymm : ∀ t : κ → ZMod 2, (T + ∑ k, t k • G k).IsSymm := by
    intro t
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
    rw [hT.apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [(hG k).apply]
  refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun σ _ => inv_inv σ)
  · intro σ _
    have : ∑ t : κ → ZMod 2, ∏ j, (T + ∑ k, t k • G k) (σ⁻¹ j) j =
        ∑ t : κ → ZMod 2, ∏ j, (T + ∑ k, t k • G k) (σ j) j := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j, (hsymm t).apply]
    rw [this, CharTwo.add_self_eq_zero]
  · intro σ _ hne h
    apply hne
    refine sum_prod_involution T G hT hG hd i₀ h₀ hcard σ fun j => ?_
    have := congrArg (· (σ j)) h
    simpa using this.symm

end Matching

section Factor

universe w
variable {V : Type w} [Fintype V] [DecidableEq V]

/-- Factorization `L = U S Uᵀ` of a symmetric matrix over `F_2` with the all-ones vector in its
image, with the all-ones vector as column `i₀` of `U`. -/
theorem exists_factor {L : Matrix V V (ZMod 2)} (hsymm : L.IsSymm) [Nonempty V]
    (h1 : ∃ x, L *ᵥ x = 1) :
    ∃ (ι : Type w) (_ : Fintype ι) (_ : DecidableEq ι) (i₀ : ι) (U : Matrix V ι (ZMod 2))
      (S : Matrix ι ι (ZMod 2)),
      S.IsSymm ∧ S.det = 1 ∧ L = U * S * Uᵀ ∧ (∀ w, U w i₀ = 1) ∧
      (∀ k, L *ᵥ k = 0 → Uᵀ *ᵥ k = 0) ∧ (∀ x, ∃ c, L *ᵥ x = U *ᵥ c) ∧
      (∀ i, ∃ x, L *ᵥ x = fun w => U w i) ∧
      Fintype.card ι = Module.finrank (ZMod 2) (LinearMap.range L.mulVecLin) := by
  classical
  obtain ⟨x₁, hx₁⟩ := h1
  let R := LinearMap.range L.mulVecLin
  let o : R := ⟨1, x₁, hx₁⟩
  have ho : o ≠ 0 := by
    intro h
    obtain ⟨w⟩ := ‹Nonempty V›
    have := congrFun (congrArg Subtype.val h) w
    exact one_ne_zero this
  have hs : LinearIndepOn (ZMod 2) id ({o} : Set R) := (linearIndepOn_singleton_iff (ZMod 2)).2 ho
  let B := Module.Basis.extend hs
  let ι := hs.extend (Set.subset_univ ({o} : Set R))
  have hfin : Finite ι := Module.Finite.finite_basis B
  let _ : Fintype ι := Fintype.ofFinite ι
  let i₀ : ι := ⟨o, Module.Basis.subset_extend hs rfl⟩
  have hB : ∀ i : ι, B i = (i : R) := Module.Basis.extend_apply_self hs
  let U : Matrix V ι (ZMod 2) := fun w i => (B i : V → ZMod 2) w
  have hUc : ∀ c : ι → ZMod 2, U *ᵥ c = ((∑ i, c i • B i : R) : V → ZMod 2) := by
    intro c
    funext w
    simp [U, Matrix.mulVec, dotProduct, mul_comm]
  have hrange : ∀ x, ∃ c, L *ᵥ x = U *ᵥ c := by
    intro x
    refine ⟨B.repr ⟨L *ᵥ x, x, rfl⟩, ?_⟩
    rw [hUc, B.sum_repr]
  have hcol : ∀ i, ∃ x, L *ᵥ x = fun w => U w i := fun i => (B i).2
  have hker : ∀ k, L *ᵥ k = 0 → Uᵀ *ᵥ k = 0 := by
    intro k hk
    funext i
    obtain ⟨x, hx⟩ := hcol i
    have : (Uᵀ *ᵥ k) i = (fun w => U w i) ⬝ᵥ k := rfl
    rw [this, ← hx, ← vecMul_transpose, hsymm.eq, ← dotProduct_mulVec, hk, dotProduct_zero]
    rfl
  have hinj : Function.Injective U.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [Matrix.mulVecLin_apply, hUc] at hc
    have h2 : (∑ i, c i • B i : R) = 0 := Subtype.ext hc
    funext i
    exact (Fintype.linearIndependent_iff.1 B.linearIndependent) c h2 i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective U.mulVecLin
    (LinearMap.ker_eq_bot.2 hinj)
  let W : Matrix ι V (ZMod 2) := LinearMap.toMatrix' g
  have hWU : W * U = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hg
  choose q hq using fun b : V => hrange (Pi.single b 1)
  have hLQ : L = U * (Matrix.of fun i b => q b i) := by
    ext w b
    have := congrFun (hq b) w
    rw [Matrix.mulVec_single_one] at this
    exact this
  have hUWL : U * W * L = L := by
    conv_lhs => rw [hLQ, Matrix.mul_assoc, ← Matrix.mul_assoc W, hWU, Matrix.one_mul]
    exact hLQ.symm
  have hLWU : L * (Wᵀ * Uᵀ) = L := by
    have := congrArg Matrix.transpose hUWL
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hsymm.eq] at this
  have hfac : L = U * (W * L * Wᵀ) * Uᵀ := by
    calc L = U * W * L := hUWL.symm
      _ = U * W * (L * (Wᵀ * Uᵀ)) := by rw [hLWU]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨ι, inferInstance, inferInstance, i₀, U, W * L * Wᵀ, ?_, ?_, hfac, ?_, hker, hrange,
    hcol, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsymm.eq, Matrix.mul_assoc]
  · have : (W * L * Wᵀ).det ≠ 0 := by
      intro h
      obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
      apply hy
      have hUW : Uᵀ * Wᵀ = 1 := by rw [← Matrix.transpose_mul, hWU, Matrix.transpose_one]
      have h3 : L *ᵥ (Wᵀ *ᵥ y) = 0 := by
        conv_lhs => rw [hfac]
        rw [← mulVec_mulVec, mulVec_mulVec _ Uᵀ, hUW, one_mulVec, ← mulVec_mulVec, hy0,
          mulVec_zero]
      have h4 := hker _ h3
      rwa [mulVec_mulVec, hUW, one_mulVec] at h4
    revert this
    generalize (W * L * Wᵀ).det = d
    revert d; decide
  · intro w
    change (B i₀ : V → ZMod 2) w = 1
    rw [hB]; rfl
  · exact (Module.finrank_eq_card_basis B).symm

end Factor

end Research.Projects.SquareZeroLaplacianParity
