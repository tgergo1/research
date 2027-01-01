/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Bridge

/-!
# Complementary principal minors of a symmetric matrix with square zero

Let `Q` be a symmetric matrix over `F_2` with `Q² = 0` whose order is `3` or at least `5`. A set `P`
of indices is *admissible* if the minors of `Q` on `P` and on its complement are both nonzero, that
is, `det (blk Q P) ≠ 0`.

* `four_dvd_card_admissible`: the number of admissible sets is divisible by 4 (Lemma 3a of the
  attempt record).
* `sum_inv_mem`, `sum_inv_notMem`: for all `r` and `s`, the entries `(r, s)` of the inverses of
  `blk Q P` have sum zero over the admissible sets `P` that contain `r`, and over those that do not
  contain `r` (a refined form of Lemma 3b of the attempt record, with a different proof).

For order `4` the second statement fails, which is why eight moved vertices are excluded in the
final theorem.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {R : Type*} [Fintype R] [DecidableEq R] {Q : Matrix R R (ZMod 2)}

lemma blk_compl (Q : Matrix R R (ZMod 2)) (P : Finset R) : blk Q Pᶜ = blk Q P := by
  ext x y
  simp only [blk, Matrix.of_apply, Finset.mem_compl, not_iff_not]

lemma blk_mulVec_mem (Q : Matrix R R (ZMod 2)) {P : Finset R} (x : R → ZMod 2) {r : R}
    (hr : r ∈ P) : (blk Q P *ᵥ x) r = (Q *ᵥ fun t => if t ∈ P then x t else 0) r := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ P <;> simp [blk, hr, ht]

lemma admissible_card {P : Finset R} (h : (blk Q P).det ≠ 0) :
    P.card ≤ Q.rank ∧ Fintype.card R ≤ P.card + Q.rank := by
  rw [det_blk] at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have r1 := Matrix.rank_of_det_ne_zero h1
  have r2 := Matrix.rank_of_det_ne_zero h2
  have k1 := Q.rank_submatrix_le (fun x : {x // x ∈ P} => x.1) (fun x : {x // x ∈ P} => x.1)
  have k2 := Q.rank_submatrix_le (fun x : {x // ¬ x ∈ P} => x.1) (fun x : {x // ¬ x ∈ P} => x.1)
  rw [r1, Fintype.card_coe] at k1
  rw [r2, Fintype.card_subtype_compl, Fintype.card_coe] at k2
  omega

lemma det_ne_zero_iff_mulVec (A : Matrix R R (ZMod 2)) :
    A.det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → z = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  exact ⟨fun h z k => by by_contra k'; exact h z k' k, fun h z k k' => k (h z k')⟩

lemma admissible_iff (hQ : Qᵀ = Q) (h2 : Q * Q = 0) {s : ℕ} (hr : Q.rank = s)
    (hm : Fintype.card R = 2 * s) {P : Finset R} : (blk Q P).det ≠ 0 ↔ Info (rowC Q) P := by
  have hD := selfDual_rowC hQ h2 hr hm
  have hfr : Module.finrank (ZMod 2) (rowC Q) = s := hr
  constructor
  · intro h
    have hc : P.card = s := by have := admissible_card h; omega
    refine ((nons_iff_info hQ (R := P) (T := P) (by rw [hc, hfr]) (by rw [hc, hfr])).1 ?_).1
    intro x hx h0
    refine (det_ne_zero_iff_mulVec _).1 h x (funext fun r => ?_)
    have hxP : (fun t => if t ∈ P then x t else 0) = x := by
      funext t; by_cases ht : t ∈ P <;> simp [ht, hx]
    have hxP' : (fun t => if t ∈ Pᶜ then x t else 0) = 0 := by
      funext t; by_cases ht : t ∈ P <;> simp [ht, hx]
    by_cases hrP : r ∈ P
    · rw [blk_mulVec_mem Q x hrP, hxP, h0 r hrP]; rfl
    · rw [← blk_compl, blk_mulVec_mem Q x (Finset.mem_compl.2 hrP), hxP', mulVec_zero]
  · intro h
    have key : ∀ P : Finset R, Info (rowC Q) P → ∀ x, blk Q P *ᵥ x = 0 → ∀ r ∈ P, x r = 0 := by
      intro P h x hx r hr
      have h3 := (nons_iff_info hQ h.1 h.1).2 ⟨h, h⟩ (fun t => if t ∈ P then x t else 0)
        (fun t ht => ite_eq_right ht) fun r hr => by rw [← blk_mulVec_mem Q x hr, hx]; rfl
      have := congrFun h3 r
      simpa [hr] using this
    rw [det_ne_zero_iff_mulVec]
    intro x hx
    funext r
    by_cases hr : r ∈ P
    · exact key P h x hx r hr
    · exact key Pᶜ (hD.compl h) x (by rw [blk_compl, hx]) r (Finset.mem_compl.2 hr)

open Classical in
/-- Lemma 3a: the number of admissible sets is divisible by 4. -/
theorem four_dvd_card_admissible (hQ : Qᵀ = Q) (h2 : Q * Q = 0)
    (hm : Fintype.card R = 3 ∨ 5 ≤ Fintype.card R) :
    4 ∣ (univ.filter fun P : Finset R => (blk Q P).det ≠ 0).card := by
  have hle := two_mul_rank_le h2
  rcases (univ.filter fun P : Finset R => (blk Q P).det ≠ 0).eq_empty_or_nonempty with h | ⟨P, hP⟩
  · rw [h]; exact dvd_zero 4
  have hP := (Finset.mem_filter.1 hP).2
  have hcard := admissible_card hP
  have hm' : Fintype.card R = 2 * Q.rank := by omega
  have hI := (admissible_iff hQ h2 rfl hm').1 hP
  have hPc : 2 ≤ P.card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < P.card)
  obtain ⟨d, hd, d1, _⟩ := hI.exists_word hp
  obtain ⟨e, he, e1, e2⟩ := hI.exists_word hq
  have := four_dvd_card_info (orth_rowC hQ h2) (A := univ) hd he (by simp) (by simp)
    (fun k => by rw [k] at d1; exact zero_ne_one d1)
    (fun k => by rw [k] at e1; exact zero_ne_one e1)
    (fun k => by rw [k, e2 p hp hpq] at d1; exact zero_ne_one d1)
  convert this using 2
  ext K
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ]
  exact admissible_iff hQ h2 rfl hm'

/-- The entries of the inverse of `blk Q P`, for an information set `P`. -/
lemma inv_blk_apply (hQ : Qᵀ = Q) (h2 : Q * Q = 0) {s : ℕ} (hr : Q.rank = s)
    (hm : Fintype.card R = 2 * s) {P : Finset R} (h : Info (rowC Q) P) {T : R → R → ZMod 2}
    {Y : Finset R}
    (hT : ∀ x : R → ZMod 2, ∀ c ∈ rowC Q, x ⬝ᵥ c = coeffForm T Y (Q *ᵥ x) c) {r : R} (hrP : r ∈ P)
    (t : R) : (blk Q P)⁻¹ r t = if t ∈ P then
      coeffForm T Y (cw (rowC Q) (P.erase t)) (cw (rowC Q) (P.erase r)) else 0 := by
  have hdet := (admissible_iff hQ h2 hr hm).2 h
  have hu : IsUnit (blk Q P).det := isUnit_iff_ne_zero.2 hdet
  let x : R → ZMod 2 := fun y => (blk Q P)⁻¹ y t
  have hx : ∀ y, (blk Q P *ᵥ x) y = if y = t then 1 else 0 := by
    intro y
    have := congrFun (congrFun (Matrix.mul_nonsing_inv (blk Q P) hu) y) t
    rw [Matrix.one_apply] at this
    exact this
  let z : R → ZMod 2 := fun y => if y ∈ P then x y else 0
  have hz0 : ∀ y, y ∉ P → z y = 0 := fun y hy => ite_eq_right hy
  have hz : ∀ y ∈ P, (Q *ᵥ z) y = if y = t then 1 else 0 := fun y hy => by
    rw [← hx y, blk_mulVec_mem Q x hy]
  have hzr : z r = (blk Q P)⁻¹ r t := ite_eq_left hrP
  rw [← hzr]
  split_ifs with ht
  · have hwt : cw (rowC Q) (P.erase t) = Q *ᵥ z :=
      cw_eq_of_info (Finset.notMem_erase t P) (by rwa [Finset.insert_erase ht]) ⟨z, rfl⟩
        (fun y hy => by
          obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hy
          rw [hz y k2, ite_eq_right k1]) (by rw [hz t ht, ite_eq_left rfl])
    obtain ⟨w1, w2, w3⟩ := cw_spec (Finset.notMem_erase r P) (by rwa [Finset.insert_erase hrP])
    rw [hwt, ← hT z _ w1, dotProduct, Finset.sum_eq_single r, w3, mul_one]
    · intro y _ hy
      by_cases hyP : y ∈ P
      · rw [w2 y (Finset.mem_erase.2 ⟨hy, hyP⟩), mul_zero]
      · rw [hz0 y hyP, zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  · have := (nons_iff_info hQ h.1 h.1).2 ⟨h, h⟩ z hz0 fun y hy => by
      rw [hz y hy, ite_eq_right fun k => ht (by rwa [← k])]
    rw [this]; rfl

open Classical in
/-- The entries `(r, t)` of the inverses of `blk Q P` have sum zero over the admissible sets that
contain `r`. -/
theorem sum_inv_mem (hQ : Qᵀ = Q) (h2 : Q * Q = 0)
    (hm : Fintype.card R = 3 ∨ 5 ≤ Fintype.card R) (r t : R) :
    ∑ P : Finset R with (blk Q P).det ≠ 0 ∧ r ∈ P, (blk Q P)⁻¹ r t = 0 := by
  have hle := two_mul_rank_le h2
  by_cases hex : ∃ P : Finset R, (blk Q P).det ≠ 0 ∧ r ∈ P ∧ t ∈ P
  swap
  · refine Finset.sum_eq_zero fun P hP => ?_
    obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hP).2
    have hcard := admissible_card h1
    have hm' : Fintype.card R = 2 * Q.rank := by omega
    have hI := (admissible_iff hQ h2 rfl hm').1 h1
    obtain ⟨T, _, hT⟩ := exists_coeffForm hQ hI
    rw [inv_blk_apply hQ h2 rfl hm' hI hT h3]
    exact ite_eq_right fun k => hex ⟨P, h1, h3, k⟩
  obtain ⟨P₀, hP₀, hr₀, ht₀⟩ := hex
  have hcard := admissible_card hP₀
  have hm' : Fintype.card R = 2 * Q.rank := by omega
  have hs : 3 ≤ Q.rank := by omega
  have hD := selfDual_rowC hQ h2 rfl hm'
  have hI₀ := hD.compl ((admissible_iff hQ h2 rfl hm').1 hP₀)
  obtain ⟨T, hTs, hT⟩ := exists_coeffForm hQ hI₀
  have h1 : ∑ P : Finset R with (blk Q P).det ≠ 0 ∧ r ∈ P, (blk Q P)⁻¹ r t =
      ((univ.filter fun P : Finset R => (Info (rowC Q) P ∧ r ∈ P ∧ t ∈ P) ∧
        coeffForm T P₀ᶜ (cw (rowC Q) (P.erase t)) (cw (rowC Q) (P.erase r)) = 1).card :
          ZMod 2) := by
    rw [← Finset.sum_boole, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hP : (blk Q P).det ≠ 0 ∧ r ∈ P
    · have hI := (admissible_iff hQ h2 rfl hm').1 hP.1
      rw [ite_eq_left hP, inv_blk_apply hQ h2 rfl hm' hI hT hP.2]
      by_cases ht : t ∈ P
      · rw [ite_eq_left ht]
        rcases z2_cases (coeffForm T P₀ᶜ (cw (rowC Q) (P.erase t)) (cw (rowC Q) (P.erase r)))
          with k | k <;> simp [k, hI, hP.2, ht]
      · simp [ht]
    · rw [ite_eq_right hP, ite_eq_right]
      rintro ⟨⟨k1, k2, _⟩, _⟩
      exact hP ⟨(admissible_iff hQ h2 rfl hm').2 k1, k2⟩
  rw [h1, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
  by_cases hrt : r = t
  · subst hrt
    have : Even (univ.filter fun K : Finset R => K.card + 1 = Q.rank ∧ (cw (rowC Q) K r = 1 ∧
        coeffForm T P₀ᶜ (cw (rowC Q) K) (cw (rowC Q) K) = 1)).card := by
      convert even_card_words hD (by omega) (u := r)
        (fun c => c r = 1 ∧ coeffForm T P₀ᶜ c c = 1) fun c h => h.1
    convert this using 1
    refine Finset.card_nbij' (fun P => P.erase r) (fun K => insert r K) ?_ ?_ ?_ ?_
    · intro P hP
      obtain ⟨⟨k1, k2, _⟩, k3⟩ := (Finset.mem_filter.1 hP).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, k3⟩)
      · rw [Finset.card_erase_add_one k2, k1.1, hD.finrank]
      · exact cw_eq_one_iff.2 ⟨Finset.notMem_erase _ _, by rwa [Finset.insert_erase k2]⟩
    · intro K hK
      obtain ⟨_, k2, k3⟩ := (Finset.mem_filter.1 hK).2
      obtain ⟨k4, k5⟩ := cw_eq_one_iff.1 k2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ⟨k5, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩)
      rw [Finset.erase_insert k4]; exact k3
    · intro P hP
      exact Finset.insert_erase (Finset.mem_filter.1 hP).2.1.2.1
    · intro K hK
      exact Finset.erase_insert (cw_eq_one_iff.1 (Finset.mem_filter.1 hK).2.2.1).1
  · have := even_card_XX hD hs hrt hTs P₀ᶜ (by simpa using hr₀) (by simpa using ht₀)
    convert this using 1
    have hj : ∀ J : Finset R, r ∉ J → t ∉ J → (insert t (insert r J)).erase t = insert r J ∧
        (insert t (insert r J)).erase r = insert t J := by
      intro J h3 h4
      refine ⟨Finset.erase_insert (by simp [h4, Ne.symm hrt]), ?_⟩
      rw [Finset.insert_comm, Finset.erase_insert (by simp [h3, hrt])]
    refine Finset.card_nbij' (fun P => (P.erase t).erase r) (fun J => insert t (insert r J))
      ?_ ?_ ?_ ?_
    · intro P hP
      obtain ⟨⟨k1, k2, k4⟩, k3⟩ := (Finset.mem_filter.1 hP).2
      have hins : insert t (insert r ((P.erase t).erase r)) = P := by
        rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hrt, k2⟩), Finset.insert_erase k4]
      have n1 : r ∉ (P.erase t).erase r := Finset.notMem_erase _ _
      have n2 : t ∉ (P.erase t).erase r := fun k =>
        Finset.notMem_erase t P (Finset.mem_of_mem_erase k)
      obtain ⟨e1, e2⟩ := hj _ n1 n2
      rw [hins] at e1 e2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_pairSets.2 ⟨n1, n2, ?_, ?_⟩, ?_⟩)
      · have := k1.1
        rw [← hins, Finset.card_insert_of_notMem (by simp [Ne.symm hrt]),
          Finset.card_insert_of_notMem n1, hD.finrank] at this
        omega
      · rwa [hins]
      · rw [← e1, ← e2]; exact k3
    · intro J hJ
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hJ
      obtain ⟨n1, n2, _, k4⟩ := mem_pairSets.1 k1
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ⟨k4, by simp, by simp⟩, ?_⟩)
      rw [(hj J n1 n2).1, (hj J n1 n2).2]; exact k2
    · intro P hP
      obtain ⟨⟨_, k2, k4⟩, _⟩ := (Finset.mem_filter.1 hP).2
      change insert t (insert r ((P.erase t).erase r)) = P
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hrt, k2⟩), Finset.insert_erase k4]
    · intro J hJ
      obtain ⟨n1, n2, _⟩ := mem_pairSets.1 (Finset.mem_filter.1 hJ).1
      change ((insert t (insert r J)).erase t).erase r = J
      rw [(hj J n1 n2).1, Finset.erase_insert n1]

open Classical in
/-- The same for the admissible sets that do not contain `r`. -/
theorem sum_inv_notMem (hQ : Qᵀ = Q) (h2 : Q * Q = 0)
    (hm : Fintype.card R = 3 ∨ 5 ≤ Fintype.card R) (r t : R) :
    ∑ P : Finset R with (blk Q P).det ≠ 0 ∧ r ∉ P, (blk Q P)⁻¹ r t = 0 := by
  refine Eq.trans ?_ (sum_inv_mem hQ h2 hm r t)
  refine Finset.sum_nbij' (fun P => Pᶜ) (fun P => Pᶜ) ?_ ?_ (fun P _ => compl_compl P)
    (fun P _ => compl_compl P) (fun P _ => by rw [blk_compl])
  · intro P hP
    obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hP).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [blk_compl], Finset.mem_compl.2 h3⟩
  · intro P hP
    obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hP).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [blk_compl],
      fun k => Finset.mem_compl.1 k h3⟩

end Research.Projects.SymmetricHamiltonianPathsMod4
