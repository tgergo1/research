/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Main
public import Research.Projects.SquareZeroLaplacianParity.Main

/-!
# An example for the main theorem

`exGraph` is a graph on ten vertices that satisfies the hypotheses of
`four_dvd_card_hamiltonian_paths` with six moved vertices. The Laplacian modulo 2 has rank 5, so the
example is not covered by the low-rank case, and there is a Hamiltonian path between the two fixed
vertices, so the number that is divisible by 4 is not zero.
-/

public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

/-- The neighbourhoods of the example graph, as binary numbers. -/
def exRows : Fin 10 → ℕ := ![1012, 768, 1009, 768, 901, 837, 805, 789, 255, 255]

/-- A graph on ten vertices. -/
def exGraph : SimpleGraph (Fin 10) where
  Adj x y := (exRows x).testBit y.1 = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel exGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((exRows x).testBit y.1 = true))

/-- The automorphism that exchanges `4` and `5`, `6` and `7`, `8` and `9`. -/
def exAut : exGraph ≃g exGraph where
  toEquiv := swap 4 5 * swap 6 7 * swap 8 9
  map_rel_iff' := by
    have h : ∀ x y : Fin 10, exGraph.Adj ((swap 4 5 * swap 6 7 * swap 8 9 : Perm (Fin 10)) x)
        ((swap 4 5 * swap 6 7 * swap 8 9 : Perm (Fin 10)) y) ↔ exGraph.Adj x y := by decide
    exact @fun x y => h x y

/-- The hypothesis on the Laplacian. -/
theorem exGraph_lapMatrix_sq (x y : Fin 10) :
    (2 : ℤ) ∣ (exGraph.lapMatrix ℤ * exGraph.lapMatrix ℤ) x y := by
  revert x y; decide

/-- The hypotheses on the automorphism. -/
theorem exAut_spec : (∀ x, exAut (exAut x) = x) ∧ exAut 0 = 0 ∧ exAut 1 = 1 ∧
    (univ.filter fun x => exAut x ≠ x).card = 6 := by
  set_option maxRecDepth 4000 in decide

/-- The low-rank case does not apply to the Laplacian of the example. -/
theorem exGraph_rank : 5 ≤ (lap2 exGraph).rank := by
  let f : Fin 5 → Fin 10 := ![0, 1, 4, 5, 8]
  have h : ((lap2 exGraph).submatrix f f).det ≠ 0 := by
    rw [det_ne_zero_iff_mulVec]
    have h0 : ∀ a b c d e : ZMod 2, (lap2 exGraph).submatrix ![0, 1, 4, 5, 8] ![0, 1, 4, 5, 8] *ᵥ
        ![a, b, c, d, e] = 0 → ![a, b, c, d, e] = 0 := by
      set_option maxRecDepth 8000 in decide
    intro z
    have hz : z = ![z 0, z 1, z 2, z 3, z 4] := by
      funext i; fin_cases i <;> rfl
    rw [hz]
    exact h0 _ _ _ _ _
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

/-- A Hamiltonian path from `0` to `1` in the example. -/
def exPath : exGraph.Walk 0 1 :=
  .cons (v := 4) (by decide) <| .cons (v := 7) (by decide) <| .cons (v := 2) (by decide) <|
  .cons (v := 5) (by decide) <| .cons (v := 6) (by decide) <| .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <| .cons (v := 9) (by decide) <| .cons (v := 1) (by decide) .nil

theorem exPath_isHamiltonian : exPath.IsHamiltonian := by
  have h : ∀ a, exPath.support.count a = 1 := by decide
  exact h

/-- In the example the number of Hamiltonian paths from `0` to `1` is a positive multiple of 4. -/
theorem exGraph_card : 4 ∣ Nat.card {q : exGraph.Walk 0 1 // q.IsHamiltonian} ∧
    0 < Nat.card {q : exGraph.Walk 0 1 // q.IsHamiltonian} := by
  obtain ⟨h1, h2, h3, h4⟩ := exAut_spec
  refine ⟨four_dvd_card_hamiltonian_paths exGraph exGraph_lapMatrix_sq exAut h1 (by decide) h2 h3
    (by omega) (by omega) (by simp), ?_⟩
  rw [card_hamiltonian_eq_hamPerms, Finset.card_pos]
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h5 := card_hamiltonian_eq_hamPerms exGraph 0 1
  rw [hne, Finset.card_empty] at h5
  have hfin := SquareZeroLaplacianParity.finite_hamiltonian_paths exGraph 0 1
  rw [Nat.card_eq_zero] at h5
  rcases h5 with h5 | h5
  · exact h5.false ⟨exPath, exPath_isHamiltonian⟩
  · exact h5.not_finite hfin

end Research.Projects.SymmetricHamiltonianPathsMod4

end
