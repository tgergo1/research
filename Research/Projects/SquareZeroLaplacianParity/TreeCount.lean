/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# A sum of determinants that counts Hamiltonian paths modulo 2

First step of the proof of Theorem R1 of `projects/square-zero-laplacian-parity/results.md`. For
a matrix `a` over `F_2` and a root `v`, `redLap a v S` is the Laplacian of the weighted digraph
in which the arcs end in `S`, with the row of `v` replaced by a unit vector. Expanding its
determinant along the rows gives a sum over maps `p : V → V` (every `w ≠ v` chooses a target
`p w ∈ S`); a map contributes `1` if every vertex reaches `v` under iteration of `p`, and `0`
otherwise (`det_stepRow`). This is the matrix-tree theorem over `F_2` in the form needed here.

Summing over all `S ⊆ V \ {u}` leaves, modulo 2, the maps whose targets are exactly the vertices
other than `u` (`sum_det_redLap`). These are the "next vertex" maps of the Hamiltonian paths from
`u` to `v`; see `Walks`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row `w` of the matrix attached to a map `p` that fixes the root `v`. -/
def stepRow (v w b : V) : V → ZMod 2 :=
  if w = v then Pi.single v 1 else Pi.single w 1 + Pi.single b 1

/-- Row `w ≠ v` is `∑ b ∈ S, a w b • (e_w + e_b)`, the row of the Laplacian (modulo 2) of the
digraph with weights `a` and arcs ending in `S`; row `v` is `e_v`. The diagonal of `a` plays no
role, since `e_w + e_w = 0`. -/
def redLap (a : V → V → ZMod 2) (v : V) (S : Finset V) : Matrix V V (ZMod 2) :=
  fun w => if w = v then Pi.single v 1 else ∑ b ∈ S, a w b • (Pi.single w 1 + Pi.single b 1)

/-- `p` is the "next vertex" map of a Hamiltonian path from `u` to `v` along arcs of weight `1`:
`p` fixes `v`, moves every other vertex along an arc, leads every vertex to `v`, and its values
off `v` are exactly the vertices other than `u`. -/
def IsNext (a : V → V → ZMod 2) (u v : V) (p : V → V) : Prop :=
  p v = v ∧ (∀ w, w ≠ v → a w (p w) = 1) ∧ (∀ w, ∃ n : ℕ, p^[n] w = v) ∧
    (univ.erase v).image p = univ.erase u

lemma zmod_two_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x; decide

/-- The determinant attached to a map `p` that fixes `v` is `1` if every vertex reaches `v` under
iteration of `p`, and `0` otherwise. -/
lemma det_stepRow (v : V) (p : V → V) (hp : p v = v) [Decidable (∀ w, ∃ n : ℕ, p^[n] w = v)] :
    Matrix.det (fun w => stepRow v w (p w)) =
      if ∀ w, ∃ n : ℕ, p^[n] w = v then (1 : ZMod 2) else 0 := by
  have key : ∀ f : V → ZMod 2, (Matrix.of fun w => stepRow v w (p w)) *ᵥ f = 0 ↔
      f v = 0 ∧ ∀ w, f (p w) = f w := by
    intro f
    have hrow : ∀ w, ((Matrix.of fun w => stepRow v w (p w)) *ᵥ f) w =
        if w = v then f v else f w + f (p w) := by
      intro w
      simp only [Matrix.mulVec, Matrix.of_apply, stepRow]
      split_ifs with h
      · simp
      · exact (add_dotProduct _ _ _).trans (by simp)
    constructor
    · intro h
      have h0 : f v = 0 := by simpa [hrow] using congrFun h v
      refine ⟨h0, fun w => ?_⟩
      by_cases hw : w = v
      · rw [hw, hp]
      · have := congrFun h w
        rw [hrow, ite_eq_right hw] at this
        exact ((CharTwo.add_eq_zero).1 this).symm
    · rintro ⟨h0, h1⟩
      funext w
      rw [hrow]
      split_ifs with h
      · exact h0
      · rw [h1, CharTwo.add_self_eq_zero]; rfl
  split_ifs with h
  · apply zmod_two_eq_one
    intro hdet
    obtain ⟨f, hf, hf0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨h0, h1⟩ := (key f).1 hf0
    apply hf
    funext w
    obtain ⟨n, hn⟩ := h w
    have : ∀ m : ℕ, f (p^[m] w) = f w := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', h1, ih]
    rw [← this n, hn, h0]; rfl
  · classical
    apply Matrix.exists_mulVec_eq_zero_iff.1
    push Not at h
    obtain ⟨w0, hw0⟩ := h
    refine ⟨fun w => if ∃ n : ℕ, p^[n] w = v then 0 else 1, ?_, (key _).2 ⟨?_, ?_⟩⟩
    · intro h
      have := congrFun h w0
      simp [hw0] at this
    · exact ite_eq_left ⟨0, rfl⟩
    · intro w
      have : (∃ n : ℕ, p^[n] (p w) = v) ↔ ∃ n : ℕ, p^[n] w = v := by
        constructor
        · rintro ⟨n, hn⟩
          exact ⟨n + 1, hn⟩
        · rintro ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hn, hp]
      simp only [this]

lemma sum_powerset_indicator (I U : Finset V) :
    ∑ S ∈ U.powerset, (if I ⊆ S then (1 : ZMod 2) else 0) = if I = U then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : U.powerset.filter (I ⊆ ·) = Finset.Icc I U := by
    ext S; simp [and_comm]
  rw [this]
  by_cases h : I ⊆ U
  · rw [Finset.card_Icc_finset h]
    split_ifs with h2
    · simp [h2]
    · have hlt : I.card < U.card := Finset.card_lt_card (lt_of_le_of_ne h h2)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      have : U.card - I.card = k + 1 := by omega
      rw [this, pow_succ]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, mul_zero]
  · rw [Finset.Icc_eq_empty h, ite_eq_right (fun e => h e.subset)]
    simp

open Classical in
lemma det_redLap (a : V → V → ZMod 2) (v : V) (S : Finset V) :
    (redLap a v S).det = ∑ p : V → V,
      if (univ.erase v).image p ⊆ S then
        (if p v = v ∧ (∀ w, w ≠ v → a w (p w) = 1) ∧ ∀ w, ∃ n : ℕ, p^[n] w = v
          then (1 : ZMod 2) else 0) else 0 := by
  let T : V → Finset V := fun w => if w = v then {v} else S
  let c : V → V → ZMod 2 := fun w b => if w = v then 1 else a w b
  have h1 : redLap a v S = fun w => ∑ b ∈ T w, c w b • stepRow v w b := by
    funext w
    by_cases h : w = v
    · simp [redLap, T, c, stepRow, h]
    · simp only [redLap, T, c, stepRow, ite_eq_right h]
  have h2 : (redLap a v S).det = ∑ p ∈ Fintype.piFinset T,
      (∏ w, c w (p w)) * Matrix.det (fun w => stepRow v w (p w)) := by
    rw [h1]
    have := (Matrix.detRowAlternating (R := ZMod 2) (n := V)).toMultilinearMap.map_sum_finset
      (fun w b => c w b • stepRow v w b) T
    refine this.trans (Finset.sum_congr rfl fun p _ => ?_)
    exact (Matrix.detRowAlternating (R := ZMod 2) (n := V)).toMultilinearMap.map_smul_univ
      (fun w => c w (p w)) (fun w => stepRow v w (p w))
  rw [h2]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ Fintype.piFinset T)]
  have hT : ∀ p : V → V, p ∈ Fintype.piFinset T ↔ p v = v ∧ (univ.erase v).image p ⊆ S := by
    intro p
    rw [Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨by simpa [T] using h v, ?_⟩
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
      have := h w
      rwa [show T w = S from ite_eq_right (Finset.ne_of_mem_erase hw)] at this
    · rintro ⟨h0, h1⟩ w
      by_cases h : w = v
      · simp [T, h, h0]
      · rw [show T w = S from ite_eq_right h]
        exact h1 (Finset.mem_image_of_mem p (by simp [h]))
  rw [Finset.sum_eq_zero (s := univ.filter (¬ · ∈ Fintype.piFinset T)), add_zero]
  · refine Finset.sum_congr (by ext p; simp) fun p hp => ?_
    obtain ⟨h0, h1⟩ := (hT p).1 hp
    rw [ite_eq_left h1, det_stepRow v p h0]
    have hc : (∏ w, c w (p w)) = if ∀ w, w ≠ v → a w (p w) = 1 then 1 else 0 := by
      split_ifs with h
      · refine Finset.prod_eq_one fun w _ => ?_
        by_cases hw : w = v
        · simp [c, hw]
        · simp [c, hw, h w hw]
      · push Not at h
        obtain ⟨w, hw, hw1⟩ := h
        refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
        simp only [c, ite_eq_right hw]
        by_contra h0
        exact hw1 (zmod_two_eq_one h0)
    rw [hc]
    by_cases ha : ∀ w, w ≠ v → a w (p w) = 1 <;>
      by_cases hb : ∀ w, ∃ n : ℕ, p^[n] w = v <;> simp [h0, ha, hb]
  · intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    rw [hT] at hp'
    split_ifs with h1 h2
    · exact absurd ⟨h2.1, h1⟩ hp'
    · rfl
    · rfl

open Classical in
/-- Modulo 2, the determinants `det (redLap a v S)` over all `S ⊆ V \ {u}` add up to the number of
"next vertex" maps of Hamiltonian paths from `u` to `v`. -/
theorem sum_det_redLap (a : V → V → ZMod 2) (u v : V) :
    ∑ S ∈ (univ.erase u).powerset, (redLap a v S).det =
      ((univ.filter (IsNext a u v)).card : ZMod 2) := by
  simp_rw [det_redLap]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∀ (S : Finset V) (x : ZMod 2), (if (univ.erase v).image p ⊆ S then x else 0) =
      (if (univ.erase v).image p ⊆ S then 1 else 0) * x := by
    intro S x; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun S _ => this S _, ← Finset.sum_mul, sum_powerset_indicator]
  unfold IsNext
  by_cases h1 : (univ.erase v).image p = univ.erase u
  · simp only [h1, ite_true, one_mul, and_true]
    split_ifs <;> simp
  · simp [h1]

end Research.Projects.SquareZeroLaplacianParity
