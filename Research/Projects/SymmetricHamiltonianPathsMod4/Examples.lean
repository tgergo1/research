/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Main
public import Research.Projects.SquareZeroLaplacianParity.Main

/-!
# Examples for the main theorems

`exGraph` is a graph on ten vertices that satisfies the hypotheses of
`four_dvd_card_hamiltonian_paths` with six moved vertices. The Laplacian modulo 2 has rank 5, so the
example is not covered by the low-rank case, and there is a Hamiltonian path between the two fixed
vertices, so the number that is divisible by 4 is not zero.

`exGraph12` (twelve vertices, rank at least 6, six moved vertices) and `exGraph11` (eleven vertices,
rank at least 5, four moved vertices) are examples of the same kind for
`four_dvd_of_card_mod_four_eq_zero` and `four_dvd_of_card_mod_four_eq_three`.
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

/-- A Hamiltonian path makes the number of Hamiltonian paths positive. -/
lemma card_pos_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {q : G.Walk u v} (hq : q.IsHamiltonian) :
    0 < Nat.card {q : G.Walk u v // q.IsHamiltonian} :=
  haveI := SquareZeroLaplacianParity.finite_hamiltonian_paths G u v
  haveI : Nonempty {q : G.Walk u v // q.IsHamiltonian} := ⟨⟨q, hq⟩⟩
  Nat.card_pos

/-- The neighbourhoods of the example graph on twelve vertices, as binary numbers. -/
def exRows12 : Fin 12 → ℕ :=
  ![4082, 61, 4058, 4054, 47, 4051, 173, 109, 557, 301, 2093, 1069]

/-- A graph on twelve vertices. -/
def exGraph12 : SimpleGraph (Fin 12) where
  Adj x y := (exRows12 x).testBit y.1 = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel exGraph12.Adj := fun x y =>
  inferInstanceAs (Decidable ((exRows12 x).testBit y.1 = true))

/-- The automorphism that exchanges `6` and `7`, `8` and `9`, `10` and `11`. -/
def exAut12 : exGraph12 ≃g exGraph12 where
  toEquiv := swap 6 7 * swap 8 9 * swap 10 11
  map_rel_iff' := by
    have h : ∀ x y : Fin 12, exGraph12.Adj ((swap 6 7 * swap 8 9 * swap 10 11 : Perm (Fin 12)) x)
        ((swap 6 7 * swap 8 9 * swap 10 11 : Perm (Fin 12)) y) ↔ exGraph12.Adj x y := by decide
    exact @fun x y => h x y

/-- The hypothesis on the Laplacian. -/
theorem exGraph12_lapMatrix_sq (x y : Fin 12) :
    (2 : ℤ) ∣ (exGraph12.lapMatrix ℤ * exGraph12.lapMatrix ℤ) x y := by
  revert x y; decide

/-- The hypotheses on the automorphism. -/
theorem exAut12_spec : (∀ x, exAut12 (exAut12 x) = x) ∧ exAut12 0 = 0 ∧ exAut12 1 = 1 ∧
    (univ.filter fun x => exAut12 x ≠ x).card = 6 := by
  set_option maxRecDepth 4000 in decide

/-- The low-rank case does not apply to the Laplacian of the example. -/
theorem exGraph12_rank : 6 ≤ (lap2 exGraph12).rank := by
  let g : Fin 6 → Fin 12 := ![0, 1, 2, 6, 8, 10]
  have h : ((lap2 exGraph12).submatrix g g).det ≠ 0 := by
    rw [det_ne_zero_iff_mulVec]
    have h0 : ∀ a b c d e f : ZMod 2, (lap2 exGraph12).submatrix ![0, 1, 2, 6, 8, 10]
        ![0, 1, 2, 6, 8, 10] *ᵥ ![a, b, c, d, e, f] = 0 → ![a, b, c, d, e, f] = 0 := by
      set_option maxRecDepth 8000 in decide
    intro z
    have hz : z = ![z 0, z 1, z 2, z 3, z 4, z 5] := by
      funext i; fin_cases i <;> rfl
    rw [hz]
    exact h0 _ _ _ _ _ _
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

/-- A Hamiltonian path from `0` to `1` in the example. -/
def exPath12 : exGraph12.Walk 0 1 :=
  .cons (v := 6) (by decide) <| .cons (v := 7) (by decide) <| .cons (v := 2) (by decide) <|
  .cons (v := 8) (by decide) <| .cons (v := 9) (by decide) <| .cons (v := 3) (by decide) <|
  .cons (v := 10) (by decide) <| .cons (v := 11) (by decide) <| .cons (v := 5) (by decide) <|
  .cons (v := 4) (by decide) <| .cons (v := 1) (by decide) .nil

theorem exPath12_isHamiltonian : exPath12.IsHamiltonian := by
  have h : ∀ a, exPath12.support.count a = 1 := by decide
  exact h

/-- In the example the number of Hamiltonian paths from `0` to `1` is a positive multiple of 4. -/
theorem exGraph12_card : 4 ∣ Nat.card {q : exGraph12.Walk 0 1 // q.IsHamiltonian} ∧
    0 < Nat.card {q : exGraph12.Walk 0 1 // q.IsHamiltonian} := by
  obtain ⟨h1, h2, h3, h4⟩ := exAut12_spec
  exact ⟨four_dvd_of_card_mod_four_eq_zero exGraph12 exGraph12_lapMatrix_sq exAut12 h1 (by decide) h2
    h3 (by omega) (by omega) (by simp) (by simp),
    card_pos_of_isHamiltonian exPath12_isHamiltonian⟩

/-- The neighbourhoods of the example graph on eleven vertices, as binary numbers. -/
def exRows11 : Fin 11 → ℕ :=
  ![1998, 1641, 409, 423, 2020, 26, 1555, 29, 29, 83, 83]

/-- A graph on eleven vertices. -/
def exGraph11 : SimpleGraph (Fin 11) where
  Adj x y := (exRows11 x).testBit y.1 = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel exGraph11.Adj := fun x y =>
  inferInstanceAs (Decidable ((exRows11 x).testBit y.1 = true))

/-- The automorphism that exchanges `7` and `8`, `9` and `10`. -/
def exAut11 : exGraph11 ≃g exGraph11 where
  toEquiv := swap 7 8 * swap 9 10
  map_rel_iff' := by
    have h : ∀ x y : Fin 11, exGraph11.Adj ((swap 7 8 * swap 9 10 : Perm (Fin 11)) x)
        ((swap 7 8 * swap 9 10 : Perm (Fin 11)) y) ↔ exGraph11.Adj x y := by decide
    exact @fun x y => h x y

/-- The hypothesis on the Laplacian. -/
theorem exGraph11_lapMatrix_sq (x y : Fin 11) :
    (2 : ℤ) ∣ (exGraph11.lapMatrix ℤ * exGraph11.lapMatrix ℤ) x y := by
  revert x y; decide

/-- The hypotheses on the automorphism. -/
theorem exAut11_spec : (∀ x, exAut11 (exAut11 x) = x) ∧ exAut11 0 = 0 ∧ exAut11 1 = 1 ∧
    (univ.filter fun x => exAut11 x ≠ x).card = 4 := by
  set_option maxRecDepth 4000 in decide

/-- The low-rank case does not apply to the Laplacian of the example. -/
theorem exGraph11_rank : 5 ≤ (lap2 exGraph11).rank := by
  let g : Fin 5 → Fin 11 := ![0, 1, 2, 7, 9]
  have h : ((lap2 exGraph11).submatrix g g).det ≠ 0 := by
    rw [det_ne_zero_iff_mulVec]
    have h0 : ∀ a b c d e : ZMod 2, (lap2 exGraph11).submatrix ![0, 1, 2, 7, 9]
        ![0, 1, 2, 7, 9] *ᵥ ![a, b, c, d, e] = 0 → ![a, b, c, d, e] = 0 := by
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
def exPath11 : exGraph11.Walk 0 1 :=
  .cons (v := 7) (by decide) <| .cons (v := 2) (by decide) <| .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <| .cons (v := 5) (by decide) <| .cons (v := 4) (by decide) <|
  .cons (v := 9) (by decide) <| .cons (v := 6) (by decide) <| .cons (v := 10) (by decide) <|
  .cons (v := 1) (by decide) .nil

theorem exPath11_isHamiltonian : exPath11.IsHamiltonian := by
  have h : ∀ a, exPath11.support.count a = 1 := by decide
  exact h

/-- In the example the number of Hamiltonian paths from `0` to `1` is a positive multiple of 4. -/
theorem exGraph11_card : 4 ∣ Nat.card {q : exGraph11.Walk 0 1 // q.IsHamiltonian} ∧
    0 < Nat.card {q : exGraph11.Walk 0 1 // q.IsHamiltonian} := by
  obtain ⟨h1, h2, h3, h4⟩ := exAut11_spec
  exact ⟨four_dvd_of_card_mod_four_eq_three exGraph11 exGraph11_lapMatrix_sq exAut11 h1 h2 h3
    (by omega) (by simp) (by simp),
    card_pos_of_isHamiltonian exPath11_isHamiltonian⟩

end Research.Projects.SymmetricHamiltonianPathsMod4

end
