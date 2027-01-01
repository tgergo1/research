/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Order

/-!
# The sum of products of two minors (`Θ`)

* `blk M S` is the matrix `M` with the entries between `S` and its complement replaced by `0`. Its
  determinant is the product of the principal minors of `M` on `S` and on the complement
  (`det_blk`) and the part of the Leibniz expansion of `det M` that comes from the permutations
  preserving `S` (`det_blk_eq_sum`).
* `theta M u v a b` is the sum `Θ_M(a, b)` of section 11 of the attempt record, for a matrix over
  `F_2`; here `S = I ∪ {a}`. `theta_eq` expresses it by `thetaSet`.
* `theta_term_rank`: in a nonzero term both minors are at most as large as the rank of `M`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- `M` with the entries between `S` and its complement replaced by `0`. -/
def blk (M : Matrix V V R) (S : Finset V) : Matrix V V R :=
  Matrix.of fun x y => if (x ∈ S ↔ y ∈ S) then M x y else 0

lemma det_blk (M : Matrix V V R) (S : Finset V) :
    (blk M S).det = (M.submatrix (fun x : {x // x ∈ S} => x.1) fun x => x.1).det *
      (M.submatrix (fun x : {x // ¬ x ∈ S} => x.1) fun x => x.1).det := by
  have e1 : toSquareBlockProp (blk M S) (fun x => x ∈ S) =
      M.submatrix (fun x : {x // x ∈ S} => x.1) fun x => x.1 := by
    ext x y
    simp [blk, toSquareBlockProp, toBlock, x.2, y.2]
  have e2 : toSquareBlockProp (blk M S) (fun x => ¬ x ∈ S) =
      M.submatrix (fun x : {x // ¬ x ∈ S} => x.1) fun x => x.1 := by
    ext x y
    simp [blk, toSquareBlockProp, toBlock, x.2, y.2]
  have h := Matrix.twoBlockTriangular_det (blk M S) (fun x => x ∈ S) fun i hi j hj => by
    simp [blk, hi, hj]
  rw [e1, e2] at h
  convert h

lemma rank_add_le' {m n K : Type*} [Fintype m] [Fintype n] [Field K] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma prod_blk (M : Matrix V V R) (S : Finset V) (σ : Perm V) :
    ∏ x, blk M S x (σ x) = if ∀ x, x ∈ S ↔ σ x ∈ S then ∏ x, M x (σ x) else 0 := by
  split_ifs with h
  · exact Finset.prod_congr rfl fun x _ => by simp [blk, h x]
  · push Not at h
    obtain ⟨x, hx⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    simp only [blk, Matrix.of_apply]
    rw [ite_eq_right]
    tauto

lemma det_eq_sum (M : Matrix V V R) :
    M.det = ∑ σ : Perm V, ((Perm.sign σ : ℤ) : R) * ∏ x, M x (σ x) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

lemma det_blk_eq_sum (M : Matrix V V R) (S : Finset V) :
    (blk M S).det = ∑ σ : Perm V, if ∀ x, x ∈ S ↔ σ x ∈ S then
      ((Perm.sign σ : ℤ) : R) * ∏ x, M x (σ x) else 0 := by
  rw [det_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_blk, mul_ite, mul_zero]

lemma sign_zmod_two (σ : Perm V) : ((Perm.sign σ : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> rw [h] <;> rfl

lemma prod_zmod_two {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, f i = if ∀ i ∈ s, f i = 1 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    refine Finset.prod_eq_zero hi ?_
    revert hne
    generalize f i = x
    revert x; decide

open Classical in
/-- Modulo 2, the number of `σ`-invariant sets that contain `a` and avoid `b` and `v`. -/
lemma card_invariant_sets (σ : Perm V) (a b v : V) :
    ((univ.filter fun S : Finset V => (a ∈ S ∧ b ∉ S ∧ v ∉ S) ∧ ∀ x, x ∈ S ↔ σ x ∈ S).card :
      ZMod 2) = if ¬ σ.SameCycle a b ∧ ¬ σ.SameCycle a v ∧
        ∀ x, σ.SameCycle a x ∨ σ.SameCycle b x ∨ σ.SameCycle v x then 1 else 0 := by
  have hinv : ∀ S : Finset V, (∀ x, x ∈ S ↔ σ x ∈ S) → ∀ x y, σ.SameCycle x y →
      (x ∈ S ↔ y ∈ S) := by
    intro S hS x y h
    constructor
    · intro hx
      exact sc_invariant (T := fun z => z ∈ S) (fun z => (hS z).1) hx h
    · intro hy
      exact sc_invariant (T := fun z => z ∈ S) (fun z => (hS z).1) hy h.symm
  by_cases h1 : σ.SameCycle a b
  · rw [ite_eq_right (fun h => h.1 h1), Finset.filter_eq_empty_iff.2, Finset.card_empty,
      Nat.cast_zero]
    rintro S - ⟨⟨h2, h3, _⟩, h4⟩
    exact h3 ((hinv S h4 _ _ h1).1 h2)
  by_cases h2 : σ.SameCycle a v
  · rw [ite_eq_right (fun h => h.2.1 h2), Finset.filter_eq_empty_iff.2, Finset.card_empty,
      Nat.cast_zero]
    rintro S - ⟨⟨h3, _, h3'⟩, h4⟩
    exact h3' ((hinv S h4 _ _ h2).1 h3)
  by_cases h3 : ∀ x, σ.SameCycle a x ∨ σ.SameCycle b x ∨ σ.SameCycle v x
  · rw [ite_eq_left ⟨h1, h2, h3⟩]
    have : (univ.filter fun S : Finset V => (a ∈ S ∧ b ∉ S ∧ v ∉ S) ∧ ∀ x, x ∈ S ↔ σ x ∈ S) =
        {univ.filter fun x => σ.SameCycle a x} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k1, k2, k3⟩, k4⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          rcases h3 x with h | h | h
          · exact h
          · exact absurd ((hinv S k4 _ _ h).2 hx) k2
          · exact absurd ((hinv S k4 _ _ h).2 hx) k3
        · intro hx
          exact (hinv S k4 _ _ hx).1 k1
      · rintro rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨Perm.SameCycle.refl _ _, h1, h2⟩, fun x => Perm.sameCycle_apply_right.symm⟩
    rw [this, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right (fun h => h3 h.2.2), ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    push Not at h3
    obtain ⟨z, hz1, hz2, hz3⟩ := h3
    let C : Finset V := univ.filter fun x => σ.SameCycle z x
    have hC : ∀ x, x ∈ C ↔ σ.SameCycle z x := by simp [C]
    refine even_card_of_invol _ (fun S => symmDiff S C) ?_ ?_ ?_
    · intro S hS
      obtain ⟨⟨k1, k2, k3⟩, k4⟩ := (Finset.mem_filter.1 hS).2
      have ha : a ∉ C := fun h => hz1 ((hC a).1 h).symm
      have hb : b ∉ C := fun h => hz2 ((hC b).1 h).symm
      have hv : v ∉ C := fun h => hz3 ((hC v).1 h).symm
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun x => ?_⟩
      · simp only [Finset.mem_symmDiff]; tauto
      · simp only [Finset.mem_symmDiff, hC, Perm.sameCycle_apply_right, ← k4 x]
    · intro S _; exact symmDiff_symmDiff_cancel_right _ _
    · intro S _ h
      have : z ∈ C := (hC z).2 (Perm.SameCycle.refl _ _)
      have h' := Finset.ext_iff.1 h z
      simp only [Finset.mem_symmDiff] at h'
      tauto

/-- `M` with row `v` replaced by the unit vector at `u` and columns `a`, `b` exchanged. -/
def twist (M : Matrix V V (ZMod 2)) (u v a b : V) : Matrix V V (ZMod 2) :=
  Matrix.of fun x y => if x = v then (if y = u then 1 else 0) else M x (swap a b y)

/-- The sum `Θ_M(a, b)`, over the sets `S = I ∪ {a}`. -/
def theta (M : Matrix V V (ZMod 2)) (u v a b : V) : ZMod 2 :=
  ∑ S : Finset V with a ∈ S ∧ b ∉ S ∧ v ∉ S, (blk (twist M u v a b) S).det

lemma prod_twist (M : Matrix V V (ZMod 2)) {u v a b : V} (hua : u ≠ a) (hub : u ≠ b)
    (σ : Perm V) [Decidable (Good (fun x y => M x y = 1) u v (swap a b * σ))] :
    ∏ x, twist M u v a b x (σ x) =
      if Good (fun x y => M x y = 1) u v (swap a b * σ) then 1 else 0 := by
  rw [prod_zmod_two]
  congr 1
  simp only [Finset.mem_univ, true_implies, Good, twist, Matrix.of_apply, Perm.mul_apply, eq_iff_iff]
  have hsw : swap a b (σ v) = u ↔ σ v = u := by
    rw [Equiv.swap_apply_eq_iff, swap_apply_of_ne_of_ne hua hub]
  rw [hsw]
  constructor
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · by_contra k
      have := h v
      simp [k] at this
    · have := h x
      rwa [ite_eq_right hx] at this
  · rintro ⟨h1, h2⟩ x
    by_cases hx : x = v
    · subst hx; simp [h1]
    · rw [ite_eq_right hx]; exact h2 x hx

theorem theta_eq (M : Matrix V V (ZMod 2)) {u v a b : V} (hua : u ≠ a) (hub : u ≠ b) :
    theta M u v a b = ((thetaSet (fun x y => M x y = 1) u v a b).card : ZMod 2) := by
  classical
  have h1 : theta M u v a b = ∑ σ : Perm V,
      if Good (fun x y => M x y = 1) u v (swap a b * σ) ∧ (¬ σ.SameCycle a b ∧
        ¬ σ.SameCycle a v ∧ ∀ x, σ.SameCycle a x ∨ σ.SameCycle b x ∨ σ.SameCycle v x)
      then 1 else 0 := by
    unfold theta
    simp_rw [det_blk_eq_sum, sign_zmod_two, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
      card_invariant_sets, prod_twist M hua hub]
    by_cases k1 : Good (fun x y => M x y = 1) u v (swap a b * σ)
    · simp [k1]
    · simp [k1]
  rw [h1, ← Equiv.sum_comp (Equiv.mulLeft (swap a b))]
  simp only [Equiv.coe_mulLeft, swap_mul_swap_mul]
  rw [Finset.sum_boole]
  rfl

/-- Both minors in a nonzero term of `Θ_M` are at most as large as the rank of `M`. -/
lemma theta_term_rank (M : Matrix V V (ZMod 2)) {u v a b : V} {S : Finset V} (hv : v ∉ S)
    (h : (blk (twist M u v a b) S).det ≠ 0) :
    S.card ≤ M.rank ∧ Fintype.card V ≤ S.card + M.rank + 1 := by
  rw [det_blk] at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have r1 := Matrix.rank_of_det_ne_zero h1
  have r2 := Matrix.rank_of_det_ne_zero h2
  constructor
  · have e : (twist M u v a b).submatrix (fun x : {x // x ∈ S} => x.1) (fun x => x.1) =
        M.submatrix (fun x : {x // x ∈ S} => x.1) (fun x : {x // x ∈ S} => swap a b x.1) := by
      ext x y
      have : x.1 ≠ v := fun k => hv (k ▸ x.2)
      simp [twist, this]
    rw [e] at r1
    have := M.rank_submatrix_le (fun x : {x // x ∈ S} => x.1) (fun x : {x // x ∈ S} => swap a b x.1)
    rw [r1, Fintype.card_coe] at this
    exact this
  · have e : twist M u v a b = M.submatrix id (swap a b) +
        vecMulVec (Pi.single v 1) ((Pi.single u 1 : V → ZMod 2) - fun y => M v (swap a b y)) := by
      ext x y
      by_cases hx : x = v
      · subst hx; simp [twist, vecMulVec_apply, Pi.single_apply]
      · simp [twist, vecMulVec_apply, hx]
    have k1 := (twist M u v a b).rank_submatrix_le (fun x : {x // ¬ x ∈ S} => x.1)
      (fun x : {x // ¬ x ∈ S} => x.1)
    have k2 : (twist M u v a b).rank ≤ M.rank + 1 := by
      rw [e]
      refine (rank_add_le' _ _).trans (add_le_add ?_ (Matrix.rank_vecMulVec_le _ _))
      exact M.rank_submatrix_le _ _
    rw [r2, Fintype.card_subtype_compl, Fintype.card_coe] at k1
    omega

/-- `Θ_M = 0` if `2 · rank M < |V| - 1`. -/
lemma theta_eq_zero_of_rank (M : Matrix V V (ZMod 2)) (u v a b : V)
    (h : 2 * M.rank + 1 < Fintype.card V) : theta M u v a b = 0 := by
  refine Finset.sum_eq_zero fun S hS => ?_
  by_contra hne
  have := theta_term_rank M (Finset.mem_filter.1 hS).2.2.2 hne
  omega

end Research.Projects.SymmetricHamiltonianPathsMod4
