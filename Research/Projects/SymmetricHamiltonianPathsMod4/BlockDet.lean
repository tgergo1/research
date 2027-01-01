/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.MinorSum
public import Research.Projects.SymmetricHamiltonianPathsMod4.PairMatrix

/-!
# Determinants of matrices that commute with an involution, over `ℤ/4`

`bigM A B C P P'` is the matrix, in the basis "fixed points, representatives of the moved pairs,
their images", of a matrix that commutes with an involution.

* `det_bigM`: its determinant is a product of two smaller determinants (Lemma 2 of the attempt
  record).
* `det_add_two`: `det (X + 2 Y)` over `ℤ/4`.
* `sum_corr4_bigM`: the sum, over all sets `P` of moved pairs, of the corrections `corr4` of the
  products of complementary minors is zero, if the pair matrix is symmetric with square zero and of
  order `3` or at least `5`. This is the part of Theorem 6 of the attempt record that concerns the
  sets invariant under the involution.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

section General

variable {F R S : Type*} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [CommRing S]

/-- The matrix with the given blocks. -/
def bigM (A : Matrix F F S) (B : Matrix F R S) (C : Matrix R F S) (P P' : Matrix R R S) :
    Matrix ((F ⊕ R) ⊕ R) ((F ⊕ R) ⊕ R) S :=
  fromBlocks (fromBlocks A B C P) (fromRows B P') (fromCols C P') P

lemma det_bigM (A : Matrix F F S) (B : Matrix F R S) (C : Matrix R F S) (P P' : Matrix R R S) :
    (bigM A B C P P').det = (fromBlocks A (B + B) C (P + P')).det * (P - P').det := by
  have h1 : bigM A B C P P' * fromBlocks 1 0 (fromCols 0 1) 1 =
      fromBlocks (fromBlocks A (B + B) C (P + P')) (fromRows B P') (fromCols C (P + P')) P := by
    rw [bigM, fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_one, fromRows_mul_fromCols, fromBlocks_add]
      simp
    · simp
    · rw [Matrix.mul_one, mul_fromCols]
      ext i j
      cases j <;> simp [add_comm]
    · simp
  have h2 : fromBlocks 1 0 (-fromCols 0 1) 1 *
      fromBlocks (fromBlocks A (B + B) C (P + P')) (fromRows B P') (fromCols C (P + P')) P =
      fromBlocks (fromBlocks A (B + B) C (P + P')) (fromRows B P') 0 (P - P') := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · rw [Matrix.neg_mul, fromCols_mul_fromBlocks]
      ext i j
      cases j <;> simp
    · rw [Matrix.neg_mul, fromCols_mul_fromRows]
      simp [sub_eq_add_neg, add_comm]
  have h3 := congrArg Matrix.det h1
  have h4 := congrArg Matrix.det h2
  rw [Matrix.det_mul, det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one, mul_one] at h3
  rw [Matrix.det_mul, det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one, one_mul,
    det_fromBlocks_zero₂₁] at h4
  rw [h3, h4]

end General

section Four

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma prod_add_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ZMod 4) :
    ∏ i ∈ s, (a i + 2 * b i) = ∏ i ∈ s, a i + 2 * ∑ i ∈ s, ∏ j ∈ s, if j = i then b j else a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h4 : (2 : ZMod 4) * 2 = 0 := rfl
    have h1 : ∏ j ∈ s, (if j = x then b j else a j) = ∏ j ∈ s, a j :=
      Finset.prod_congr rfl fun j hj => ite_eq_right fun (k : j = x) => hx (k ▸ hj)
    have h2 : ∀ i ∈ s, ∏ j ∈ insert x s, (if j = i then b j else a j) =
        a x * ∏ j ∈ s, if j = i then b j else a j := fun i hi => by
      rw [Finset.prod_insert hx, ite_eq_right fun (k : x = i) => hx (k ▸ hi)]
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ih, Finset.sum_insert hx,
      Finset.prod_insert hx, ite_eq_left rfl, h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]
    linear_combination (b x * ∑ i ∈ s, ∏ j ∈ s, if j = i then b j else a j) * h4

/-- The first-order expansion of the determinant over `ℤ/4`. -/
lemma det_add_two (X Y : Matrix n n (ZMod 4)) :
    (X + (Y + Y)).det = X.det + 2 * ∑ x, ∑ j, Y x j * X.adjugate j x := by
  have h1 : ∀ x, (X.updateRow x (Y x)).det = ∑ j, Y x j * X.adjugate j x := by
    intro x
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, mul_comm]
  simp_rw [← h1, det_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h2 : ∀ x, (X + (Y + Y)) x (σ x) = X x (σ x) + 2 * Y x (σ x) := fun x => by
    rw [Matrix.add_apply, Matrix.add_apply]; ring
  simp_rw [h2]
  rw [prod_add_two, ← Finset.mul_sum]
  have h3 : ∀ i x, (X.updateRow i (Y i)) x (σ x) = if x = i then Y x (σ x) else X x (σ x) := by
    intro i x
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [h]
    · rfl
  simp_rw [h3]
  ring

lemma det_one_add_two (Y : Matrix n n (ZMod 4)) :
    (1 + (Y + Y)).det = 1 + 2 * ∑ x, Y x x := by
  rw [det_add_two, Matrix.det_one, adjugate_one]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x] <;> simp +contextual

lemma red2_det (X : Matrix n n (ZMod 4)) : red2 X.det = (X.map red2).det := by
  rw [RingHom.map_det]; rfl

lemma z4_isUnit {x : ZMod 4} (h : red2 x ≠ 0) : IsUnit x := by
  have : x * x = 1 := by revert h; revert x; decide
  exact IsUnit.of_mul_eq_one x this

lemma corr4_add_two (a x : ZMod 4) : corr4 (a + 2 * x) = corr4 a + 2 * x := by
  unfold corr4; revert a x; decide

lemma two_mul_eq_zero_of_red {x : ZMod 4} (h : red2 x = 0) : 2 * x = 0 := by
  revert h; revert x; decide

lemma map_red2_inv {X : Matrix n n (ZMod 4)} (h : (X.map red2).det ≠ 0) :
    X⁻¹.map red2 = (X.map red2)⁻¹ := by
  have hu : IsUnit X.det := z4_isUnit (by rwa [red2_det])
  refine (Matrix.inv_eq_right_inv ?_).symm
  have := congrArg (fun Z : Matrix n n (ZMod 4) => Z.map red2) (Matrix.mul_nonsing_inv X hu)
  simp only [Matrix.map_mul] at this
  rw [this]
  exact Matrix.map_one _ (map_zero _) (map_one _)

end Four

variable {F R : Type*} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]

/-- `B` with the entries between different sides replaced by `0`. -/
def blkR (B : Matrix F R (ZMod 4)) (I : Finset F) (P : Finset R) : Matrix F R (ZMod 4) :=
  Matrix.of fun f r => if (f ∈ I ↔ r ∈ P) then B f r else 0

/-- `C` with the entries between different sides replaced by `0`. -/
def blkC (C : Matrix R F (ZMod 4)) (I : Finset F) (P : Finset R) : Matrix R F (ZMod 4) :=
  Matrix.of fun r f => if (r ∈ P ↔ f ∈ I) then C r f else 0

lemma blk_map (X : Matrix R R (ZMod 4)) (P : Finset R) :
    (blk X P).map red2 = blk (X.map red2) P := by
  ext x y
  simp only [blk, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rfl
  · exact map_zero _

lemma blk_add (X Y : Matrix R R (ZMod 4)) (P : Finset R) : blk X P + blk Y P = blk (X + Y) P := by
  ext x y
  simp only [blk, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The linear term of the product that belongs to an admissible set `P`. -/
noncomputable def linTerm (A : Matrix F F (ZMod 4)) (B : Matrix F R (ZMod 4))
    (C : Matrix R F (ZMod 4)) (P₀ P₁ : Matrix R R (ZMod 4)) (I : Finset F) (P : Finset R) :
    ZMod 4 :=
  let S := (blk (P₀ + P₁) P)⁻¹
  (∑ r, ∑ t, S r t * blk P₁ P t r) * (blk A I).det +
    ∑ f, ∑ g, (∑ t, (∑ r, blkR B I P f r * S r t) * blkC C I P t g) * (blk A I).adjugate g f

/-- The product of complementary minors that belongs to an invariant set. -/
lemma det_bigM_four (A : Matrix F F (ZMod 4)) (B : Matrix F R (ZMod 4)) (C : Matrix R F (ZMod 4))
    (P₀ P₁ : Matrix R R (ZMod 4)) (I : Finset F) (P : Finset R) :
    (bigM (blk A I) (blkR B I P) (blkC C I P) (blk P₀ P) (blk P₁ P)).det =
      if (blk ((P₀ + P₁).map red2) P).det ≠ 0 then
        (blk A I).det + 2 * linTerm A B C P₀ P₁ I P else 0 := by
  have hminus : blk P₀ P - blk P₁ P = blk (P₀ + P₁) P + (blk P₁ P + blk P₁ P) := by
    rw [blk_add, blk_add]
    ext x y
    have : ∀ a b : ZMod 4, a - b = a + b + (b + b) := by decide
    simp only [blk, Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · exact this _ _
    · rfl
  have h4 : ∀ a : ZMod 4, a + a + (a + a) = 0 := by decide
  rw [det_bigM, blk_add, hminus]
  set X := blk (P₀ + P₁) P with hX
  have hXred : X.map red2 = blk ((P₀ + P₁).map red2) P := blk_map _ _
  rw [← hXred]
  split_ifs with h
  · have hu : IsUnit X.det := z4_isUnit (by rwa [red2_det])
    have hsq : X.det * X.det = 1 := by
      have hr : red2 X.det ≠ 0 := by rwa [red2_det]
      generalize X.det = x at hr
      revert hr; revert x; decide
    let _ := X.invertibleOfIsUnitDet hu
    have hinv : ⅟X = X⁻¹ := (Matrix.invOf_eq_nonsing_inv X)
    have e1 : X + (blk P₁ P + blk P₁ P) = X * (1 + (X⁻¹ * blk P₁ P + X⁻¹ * blk P₁ P)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv X hu, Matrix.one_mul]
    have e2 : blk A I - (blkR B I P + blkR B I P) * X⁻¹ * blkC C I P = blk A I +
        (blkR B I P * X⁻¹ * blkC C I P + blkR B I P * X⁻¹ * blkC C I P) := by
      rw [Matrix.add_mul, Matrix.add_mul, sub_eq_add_neg]
      congr 1
      ext x y
      rw [Matrix.neg_apply, Matrix.add_apply]
      generalize (blkR B I P * X⁻¹ * blkC C I P) x y = a
      revert a; decide
    rw [det_fromBlocks₂₂, hinv, e2, e1, Matrix.det_mul, det_one_add_two, det_add_two, linTerm]
    simp only [Matrix.mul_apply, ← hX]
    generalize ∑ r, ∑ t, X⁻¹ r t * blk P₁ P t r = a
    generalize ∑ f, ∑ g, (∑ t, (∑ r, blkR B I P f r * X⁻¹ r t) * blkC C I P t g) *
      (blk A I).adjugate g f = b
    have h22 : (2 : ZMod 4) * 2 = 0 := rfl
    linear_combination ((blk A I).det + 2 * b) * (1 + 2 * a) * hsq + a * b * h22
  · have hz : ∀ x : ZMod 2, ¬ x ≠ 0 → x = 0 := fun x hx => not_not.1 hx
    refine z4_mul_eq_zero ?_ ?_
    · have hB : (fromBlocks (blk A I) (blkR B I P + blkR B I P) (blkC C I P) X).map red2 =
          fromBlocks ((blk A I).map red2) 0 ((blkC C I P).map red2) (X.map red2) := by
        rw [fromBlocks_map]
        congr 1
        ext x y
        rw [Matrix.map_apply, Matrix.add_apply, map_add, CharTwo.add_self_eq_zero]; rfl
      rw [red2_det, hB, det_fromBlocks_zero₁₂, hz _ h, mul_zero]
    · have hB : (X + (blk P₁ P + blk P₁ P)).map red2 = X.map red2 := by
        ext x y
        rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add, map_add,
          CharTwo.add_self_eq_zero, add_zero]; rfl
      rw [red2_det, hB, hz _ h]

open Classical in
/-- A weighted form of `sum_inv_mem` and `sum_inv_notMem`. -/
lemma sum_inv_weight {Q : Matrix R R (ZMod 2)} (hQ : Qᵀ = Q) (h2 : Q * Q = 0)
    (hm : Fintype.card R = 3 ∨ 5 ≤ Fintype.card R) (r t : R) (w : Prop → Prop → ZMod 2) :
    ∑ P : Finset R with (blk Q P).det ≠ 0, w (r ∈ P) (t ∈ P) * (blk Q P)⁻¹ r t = 0 := by
  have hle := two_mul_rank_le h2
  have hzero : ∀ P : Finset R, (blk Q P).det ≠ 0 → r ∈ P → t ∉ P → (blk Q P)⁻¹ r t = 0 := by
    intro P h1 h3 h4
    have hcard := admissible_card h1
    have hm' : Fintype.card R = 2 * Q.rank := by omega
    have hI := (admissible_iff hQ h2 rfl hm').1 h1
    obtain ⟨T, _, hT⟩ := exists_coeffForm hQ hI
    rw [inv_blk_apply hQ h2 rfl hm' hI hT h3, ite_eq_right h4]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => r ∈ P), Finset.filter_filter,
    Finset.filter_filter]
  have e1 : ∀ P ∈ univ.filter (fun P : Finset R => (blk Q P).det ≠ 0 ∧ r ∈ P),
      w (r ∈ P) (t ∈ P) * (blk Q P)⁻¹ r t = w True True * (blk Q P)⁻¹ r t := by
    intro P hP
    obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hP).2
    by_cases h4 : t ∈ P
    · simp only [h3, h4]
    · rw [hzero P h1 h3 h4, mul_zero, mul_zero]
  have e2 : ∀ P ∈ univ.filter (fun P : Finset R => (blk Q P).det ≠ 0 ∧ r ∉ P),
      w (r ∈ P) (t ∈ P) * (blk Q P)⁻¹ r t = w False False * (blk Q P)⁻¹ r t := by
    intro P hP
    obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hP).2
    by_cases h4 : t ∈ P
    · have := hzero Pᶜ (by rwa [blk_compl]) (Finset.mem_compl.2 h3)
        (fun k => Finset.mem_compl.1 k h4)
      rw [blk_compl] at this
      rw [this, mul_zero, mul_zero]
    · simp only [h3, h4]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_inv_mem hQ h2 hm, sum_inv_notMem hQ h2 hm, mul_zero, mul_zero, add_zero]

open Classical in
/-- The contribution of the invariant sets with a given set `I` of fixed points is zero. -/
theorem sum_corr4_bigM (A : Matrix F F (ZMod 4)) (B : Matrix F R (ZMod 4))
    (C : Matrix R F (ZMod 4)) (P₀ P₁ : Matrix R R (ZMod 4)) (I : Finset F)
    (hQ : ((P₀ + P₁).map red2)ᵀ = (P₀ + P₁).map red2)
    (h2 : (P₀ + P₁).map red2 * (P₀ + P₁).map red2 = 0)
    (hm : Fintype.card R = 3 ∨ 5 ≤ Fintype.card R) :
    ∑ P : Finset R,
      corr4 (bigM (blk A I) (blkR B I P) (blkC C I P) (blk P₀ P) (blk P₁ P)).det = 0 := by
  have h1 : ∀ P : Finset R,
      corr4 (bigM (blk A I) (blkR B I P) (blkC C I P) (blk P₀ P) (blk P₁ P)).det =
        if (blk ((P₀ + P₁).map red2) P).det ≠ 0 then
          corr4 (blk A I).det + 2 * linTerm A B C P₀ P₁ I P else 0 := by
    intro P
    rw [det_bigM_four]
    split_ifs
    · rw [corr4_add_two]
    · rfl
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    (ZMod.natCast_eq_zero_iff _ 4).2 (by convert four_dvd_card_admissible hQ h2 hm), zero_mul,
    zero_add, ← Finset.mul_sum]
  refine two_mul_eq_zero_of_red ?_
  rw [map_sum]
  set Q := (P₀ + P₁).map red2 with hQdef
  have h3 : ∀ P ∈ univ.filter (fun P : Finset R => (blk Q P).det ≠ 0),
      red2 (linTerm A B C P₀ P₁ I P) =
        (∑ r, ∑ t, (if (t ∈ P ↔ r ∈ P) then red2 (P₁ t r) else 0) * (blk Q P)⁻¹ r t) *
          red2 (blk A I).det +
        ∑ f, ∑ g, (∑ t, ∑ r, ((if (f ∈ I ↔ r ∈ P) then red2 (B f r) else 0) *
          (if (t ∈ P ↔ g ∈ I) then red2 (C t g) else 0)) * (blk Q P)⁻¹ r t) *
            red2 ((blk A I).adjugate g f) := by
    intro P hP
    have hP := (Finset.mem_filter.1 hP).2
    have hS : ∀ r t, red2 ((blk (P₀ + P₁) P)⁻¹ r t) = (blk Q P)⁻¹ r t := by
      intro r t
      have := map_red2_inv (X := blk (P₀ + P₁) P) (by rwa [blk_map])
      rw [blk_map] at this
      exact congrFun (congrFun this r) t
    have b1 : ∀ r t, red2 (blk P₁ P t r) = if (t ∈ P ↔ r ∈ P) then red2 (P₁ t r) else 0 := by
      intro r t
      rw [blk, Matrix.of_apply, apply_ite red2, map_zero]
    have b2 : ∀ f r, red2 (blkR B I P f r) = if (f ∈ I ↔ r ∈ P) then red2 (B f r) else 0 := by
      intro f r
      rw [blkR, Matrix.of_apply, apply_ite red2, map_zero]
    have b3 : ∀ t g, red2 (blkC C I P t g) = if (t ∈ P ↔ g ∈ I) then red2 (C t g) else 0 := by
      intro t g
      rw [blkC, Matrix.of_apply, apply_ite red2, map_zero]
    simp only [linTerm, map_add, map_mul, map_sum, hS, b1, b2, b3]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm]
    · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
  have h4 : ∀ r, ∑ P : Finset R with (blk Q P).det ≠ 0,
      ∑ t, (if (t ∈ P ↔ r ∈ P) then red2 (P₁ t r) else 0) * (blk Q P)⁻¹ r t = 0 := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    convert sum_inv_weight hQ h2 hm r t fun p q => if (q ↔ p) then red2 (P₁ t r) else 0
  rw [Finset.sum_eq_zero fun r _ => h4 r, zero_mul, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← Finset.sum_mul, Finset.sum_comm]
  refine mul_eq_zero_of_left (Finset.sum_eq_zero fun t _ => ?_) _
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  convert sum_inv_weight hQ h2 hm r t fun p q => (if (f ∈ I ↔ p) then red2 (B f r) else 0) *
    (if (q ↔ g ∈ I) then red2 (C t g) else 0)

end Research.Projects.SymmetricHamiltonianPathsMod4
