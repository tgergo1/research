/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SquareZeroLaplacianParity.TreeCount

/-!
# Reduction of the sum of determinants when `L² = 0`

Let `L` be a matrix over `F_2` with `L² = 0` and `L 1 = 0`. For `u ∉ S`, the determinant of
`redLap L v S` vanishes unless `v ∈ S` and `L 1_S = 1` (`det_redLap_of_notMem`,
`mulVec_ind_eq_one`), and then it equals `det (1 + L diag(1_{S \ v}))` (`det_redLap_of_eq_one`).
`sum_det_redLap_eq` collects this; it corresponds to steps (ii) to (iv) of the written proof,
applied to the sets that contain `v` and not `u`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The indicator vector of `S` over `F_2`. -/
def ind (S : Finset V) : V → ZMod 2 := fun w => if w ∈ S then 1 else 0

lemma zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

lemma redLap_mulVec (L : Matrix V V (ZMod 2)) (v : V) (S : Finset V) (f : V → ZMod 2) (w : V) :
    (redLap L v S *ᵥ f) w =
      if w = v then f v else (L *ᵥ ind S) w * f w + (L *ᵥ (ind S * f)) w := by
  simp only [Matrix.mulVec, redLap]
  split_ifs with h
  · simp
  · rw [sum_dotProduct]
    simp only [smul_dotProduct, add_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    simp only [dotProduct, ind, Pi.mul_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]

lemma redLap_ker {L : Matrix V V (ZMod 2)} {v : V} {S : Finset V} (h : (redLap L v S).det ≠ 0)
    {f : V → ZMod 2} (hf : redLap L v S *ᵥ f = 0) : f = 0 := by
  by_contra h0
  exact h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨f, h0, hf⟩)

/-- If the root `v` is not in `S`, the determinant vanishes. -/
lemma det_redLap_of_notMem (L : Matrix V V (ZMod 2)) {u v : V} (huv : u ≠ v) {S : Finset V}
    (hv : v ∉ S) : (redLap L v S).det = 0 := by
  by_contra h
  have h1 : redLap L v S *ᵥ (fun w => if w = v then 0 else 1) = 0 := by
    funext w
    rw [redLap_mulVec]
    by_cases hw : w = v
    · simp [hw]
    · rw [ite_eq_right hw]
      have : ind S * (fun w => if w = v then 0 else 1) = ind S := by
        funext x
        by_cases hx : x = v
        · subst hx; simp [ind, hv]
        · simp [hx]
      rw [this]
      simp [hw, CharTwo.add_self_eq_zero]
  have := congrFun (redLap_ker h h1) u
  simp [huv] at this

/-- Step (ii) of the written proof: if `v ∈ S`, `u ∉ S` and the determinant is nonzero, then
`L 1_S = 1`. -/
lemma mulVec_ind_eq_one {L : Matrix V V (ZMod 2)} (hL : L * L = 0) (h1 : L *ᵥ 1 = 0)
    {u v : V} {S : Finset V} (hv : v ∈ S) (hu : u ∉ S)
    (h : (redLap L v S).det ≠ 0) : L *ᵥ ind S = 1 := by
  set s := L *ᵥ ind S with hs
  have hout : ∀ w, w ∉ S → s w = 1 := by
    intro w hw
    apply zmod_two_eq_one
    intro h0
    have hwv : w ≠ v := fun e => hw (e ▸ hv)
    have hk : redLap L v S *ᵥ Pi.single w 1 = 0 := by
      have : ind S * Pi.single w (1 : ZMod 2) = 0 := by
        funext x
        by_cases hx : x = w
        · subst hx; simp [ind, hw]
        · simp [hx]
      funext x
      rw [redLap_mulVec, this, mulVec_zero]
      split_ifs with hx
      · simp [hwv.symm]
      · by_cases hxw : x = w
        · subst hxw; rw [← hs, h0]; simp
        · simp [hxw]
    have := congrFun (redLap_ker h hk) w
    simp at this
  have hLs : L *ᵥ (ind S * s) = s := by
    have e1 : ind S * s = s + (1 + ind S) := by
      funext x
      by_cases hx : x ∈ S
      · simp [ind, hx, CharTwo.add_self_eq_zero]
      · simp [ind, hx, hout x hx, CharTwo.add_self_eq_zero]
    rw [e1, mulVec_add, mulVec_add, h1, zero_add, ← hs]
    rw [hs, mulVec_mulVec, hL, zero_mulVec, zero_add]
  have hk : redLap L v S *ᵥ (fun w => s w + s v) = 0 := by
    funext w
    rw [redLap_mulVec]
    split_ifs with hw
    · rw [CharTwo.add_self_eq_zero]; rfl
    · have : ind S * (fun w => s w + s v) = ind S * s + s v • ind S := by
        funext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, mulVec_add, hLs, mulVec_smul, ← hs]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [mul_add, zmod_two_mul_self, mul_comm (s w) (s v)]
      exact CharTwo.add_self_eq_zero _
  have h0 := redLap_ker h hk
  have hsv : s v = 1 := by
    have := congrFun h0 u
    simp only [Pi.zero_apply] at this
    rw [← CharTwo.add_eq_zero.1 this, hout u hu]
  funext w
  have := congrFun h0 w
  simp only [Pi.zero_apply] at this
  rw [CharTwo.add_eq_zero.1 this, hsv]; rfl

lemma one_add_mul_diagonal_mulVec (L : Matrix V V (ZMod 2)) (y f : V → ZMod 2) :
    (1 + L * diagonal y) *ᵥ f = f + L *ᵥ (y * f) := by
  rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
  congr 2
  funext w
  simp [mulVec_diagonal]

lemma det_redLap_of_eq_one (L : Matrix V V (ZMod 2)) {v : V} {S : Finset V}
    (h : L *ᵥ ind S = 1) :
    (redLap L v S).det = (1 + L * diagonal (fun w => if w = v then 0 else ind S w)).det := by
  set y : V → ZMod 2 := fun w => if w = v then 0 else ind S w
  have hy : ∀ f : V → ZMod 2, f v = 0 → y * f = ind S * f := by
    intro f hf
    funext x
    by_cases hx : x = v
    · subst hx; simp [hf]
    · simp [y, hx]
  have hys : ∀ c : ZMod 2, y * Pi.single v c = 0 := by
    intro c
    funext x
    by_cases hx : x = v
    · subst hx; simp [y]
    · simp [hx]
  have hN : ∀ f : V → ZMod 2, redLap L v S *ᵥ f = 0 ↔
      f v = 0 ∧ ∀ w, w ≠ v → f w + (L *ᵥ (ind S * f)) w = 0 := by
    intro f
    constructor
    · intro h0
      refine ⟨by simpa [redLap_mulVec] using congrFun h0 v, fun w hw => ?_⟩
      simpa [redLap_mulVec, hw, h] using congrFun h0 w
    · rintro ⟨h0, h2⟩
      funext w
      rw [redLap_mulVec, h]
      split_ifs with hw
      · exact h0
      · simpa using h2 w hw
  have hiff : (redLap L v S).det = 0 ↔ (1 + L * diagonal y).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨f, hf, hf0⟩
      obtain ⟨h0, h2⟩ := (hN f).1 hf0
      refine ⟨f + Pi.single v ((L *ᵥ (ind S * f)) v), ?_, ?_⟩
      · obtain ⟨w, hw⟩ := Function.ne_iff.1 hf
        refine Function.ne_iff.2 ⟨w, ?_⟩
        have hwv : w ≠ v := fun e => hw (by rw [e, h0]; rfl)
        simpa [hwv] using hw
      · rw [one_add_mul_diagonal_mulVec, mul_add, hys, add_zero, hy f h0]
        funext w
        by_cases hw : w = v
        · subst hw; simp [h0, CharTwo.add_self_eq_zero]
        · simpa [hw] using h2 w hw
    · rintro ⟨f, hf, hf0⟩
      rw [one_add_mul_diagonal_mulVec] at hf0
      have hd : y * f = y * (f + Pi.single v (f v)) := by rw [mul_add, hys, add_zero]
      have hg0 : (f + Pi.single v (f v) : V → ZMod 2) v = 0 := by simp [CharTwo.add_self_eq_zero]
      refine ⟨f + Pi.single v (f v), ?_, (hN _).2 ⟨hg0, ?_⟩⟩
      · intro e
        rw [hd, e, mul_zero, mulVec_zero, add_zero] at hf0
        exact hf hf0
      · intro w hw
        rw [← hy _ hg0, ← hd]
        simpa [hw] using congrFun hf0 w
  by_cases h0 : (redLap L v S).det = 0
  · rw [h0, hiff.1 h0]
  · rw [zmod_two_eq_one h0, zmod_two_eq_one (fun e => h0 (hiff.2 e))]

/-- The finsets of `V` and the vectors over `F_2`. -/
def indEquiv : Finset V ≃ (V → ZMod 2) where
  toFun := ind
  invFun x := univ.filter (x · = 1)
  left_inv S := by ext w; simp [ind]
  right_inv x := by
    funext w
    simp only [ind, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · by_contra h0
      exact h (zmod_two_eq_one (Ne.symm h0))

/-- The sum of determinants of `sum_det_redLap`, for `L² = 0` and `L 1 = 0`. -/
theorem sum_det_redLap_eq {L : Matrix V V (ZMod 2)} (hL : L * L = 0) (h1 : L *ᵥ 1 = 0)
    {u v : V} (huv : u ≠ v) :
    ∑ S ∈ (univ.erase u).powerset, (redLap L v S).det =
      ∑ x : V → ZMod 2 with L *ᵥ x = 1 ∧ x u = 0 ∧ x v = 1,
        (1 + L * diagonal (fun w => if w = v then 0 else x w)).det := by
  rw [Finset.sum_filter, ← Equiv.sum_comp indEquiv, ← Finset.sum_filter_add_sum_filter_not univ
    (· ∈ (univ.erase u).powerset)]
  rw [Finset.sum_eq_zero (s := univ.filter (¬ · ∈ (univ.erase u).powerset)), add_zero]
  · refine Finset.sum_congr (by ext; simp) fun S hS => ?_
    have hu : u ∉ S := fun h => by
      simpa using Finset.mem_powerset.1 (Finset.mem_filter.1 hS).2 h
    change _ = if L *ᵥ ind S = 1 ∧ ind S u = 0 ∧ ind S v = 1 then
      (1 + L * diagonal (fun w => if w = v then 0 else ind S w)).det else 0
    split_ifs with h
    · exact det_redLap_of_eq_one L h.1
    · by_cases hv : v ∈ S
      · by_contra h0
        exact h ⟨mulVec_ind_eq_one hL h1 hv hu h0, by simp [ind, hu], by simp [ind, hv]⟩
      · exact det_redLap_of_notMem L huv hv
  · intro S hS
    have hu : u ∈ S := by
      by_contra h
      exact (Finset.mem_filter.1 hS).2 (Finset.mem_powerset.2 fun x hx =>
        Finset.mem_erase.2 ⟨fun e => h (e ▸ hx), Finset.mem_univ _⟩)
    refine ite_eq_right fun h => ?_
    have := h.2.1
    simp [indEquiv, ind, hu] at this

end Research.Projects.SquareZeroLaplacianParity
