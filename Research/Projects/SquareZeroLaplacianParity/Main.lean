/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SquareZeroLaplacianParity.Walks
public import Research.Projects.SquareZeroLaplacianParity.Reduction
public import Research.Projects.SquareZeroLaplacianParity.Core

/-!
# Theorem R1

`even_card_hamiltonian_paths`, assembled from the counting of Hamiltonian walks (`Walks`), the
sum of determinants (`TreeCount`, `Reduction`) and its vanishing (`Core`).
-/

set_option linter.unusedSectionVars false

public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- There are finitely many Hamiltonian walks from `u` to `v`, so the `Nat.card` in
`even_card_hamiltonian_paths` is the actual number of them. -/
theorem finite_hamiltonian_paths (G : SimpleGraph V) (u v : V) :
    Finite {q : G.Walk u v // q.IsHamiltonian} := by
  classical
  exact Finite.of_injective (fun q => nextOf q.1)
    fun q r h => Subtype.ext (nextOf_injective q.2 r.2 h)

/-- For the Laplacian modulo 2, `IsNext` is `IsPathMap`: off the diagonal, the entry is `1` exactly
for adjacent vertices. -/
lemma isNext_lapMatrix_iff (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (p : V → V) :
    IsNext (G.lapMatrix (ZMod 2)) u v p ↔ IsPathMap G u v p := by
  have hoff : ∀ w x, w ≠ x → (G.lapMatrix (ZMod 2) w x = 1 ↔ G.Adj w x) := by
    intro w x h
    have hn : (-1 : ZMod 2) = 1 := rfl
    by_cases ha : G.Adj w x <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h, ha, hn]
  unfold IsNext IsPathMap
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun w hw => ?_, h2, h3⟩
    have hne : w ≠ p w := by
      intro h
      obtain ⟨n, hn⟩ := h2 w
      rw [Function.iterate_fixed h.symm] at hn
      exact hw hn
    exact (hoff _ _ hne).1 (h1 w hw)
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, fun w hw => (hoff _ _ (h1 w hw).ne).2 (h1 w hw), h2, h3⟩

/-- **Theorem R1.** Let `G` be a simple graph on at least five vertices such that every entry of
the square of its Laplacian is even. Then the number of Hamiltonian paths from `u` to `v` is even
for any two distinct vertices `u`, `v`. -/
theorem even_card_hamiltonian_paths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK : 5 ≤ Fintype.card V)
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y)
    {u v : V} (huv : u ≠ v) :
    Even (Nat.card {q : G.Walk u v // q.IsHamiltonian}) := by
  classical
  have hmap : (G.lapMatrix ℤ).map (Int.castRingHom (ZMod 2)) = G.lapMatrix (ZMod 2) := by
    ext x y
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply]
  have hL2 : G.lapMatrix (ZMod 2) * G.lapMatrix (ZMod 2) = 0 := by
    rw [← hmap, ← Matrix.map_mul]
    ext x y
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast hL x y)
  have h1 : G.lapMatrix (ZMod 2) *ᵥ 1 = 0 := SimpleGraph.lapMatrix_mulVec_one_eq_zero (ZMod 2) G
  have hsum := sum_det_redLap (G.lapMatrix (ZMod 2)) u v
  rw [sum_det_redLap_eq hL2 h1 huv,
    sum_det_core (SimpleGraph.isSymm_lapMatrix (ZMod 2) G) hL2 hK] at hsum
  rw [card_hamiltonian_eq, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, hsum]
  congr 2
  ext p
  simp [isNext_lapMatrix_iff]

end Research.Projects.SquareZeroLaplacianParity

end
