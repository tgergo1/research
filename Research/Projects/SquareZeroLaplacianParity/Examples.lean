/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SquareZeroLaplacianParity.Walks

/-!
# Examples for Theorem R1

The hypotheses of `even_card_hamiltonian_paths` are satisfiable (complete graph on six vertices),
and the bound on the number of vertices is sharp (4-cycle).
-/

public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset Matrix

/-- The hypotheses of `even_card_hamiltonian_paths` are satisfiable: the complete graph on six
vertices has `L² ≡ 0 (mod 2)`. -/
theorem lapMatrix_top_six (x y : Fin 6) :
    (2 : ℤ) ∣ ((⊤ : SimpleGraph (Fin 6)).lapMatrix ℤ *
      (⊤ : SimpleGraph (Fin 6)).lapMatrix ℤ) x y := by
  revert x y; decide

/-- The 4-cycle satisfies `L² ≡ 0 (mod 2)`. -/
theorem lapMatrix_cycle_four (x y : Fin 4) :
    (2 : ℤ) ∣ ((SimpleGraph.cycleGraph 4).lapMatrix ℤ *
      (SimpleGraph.cycleGraph 4).lapMatrix ℤ) x y := by
  revert x y; decide

/-- The 4-cycle has exactly one Hamiltonian path between the adjacent vertices `0` and `3`. With
`lapMatrix_cycle_four`, this shows that `5 ≤ Fintype.card V` cannot be replaced by
`4 ≤ Fintype.card V` in `even_card_hamiltonian_paths`, and that the number counted there can be
odd. -/
theorem card_hamiltonian_cycle_four :
    Nat.card {q : (SimpleGraph.cycleGraph 4).Walk 0 3 // q.IsHamiltonian} = 1 := by
  classical
  have hdec : ∀ p : Fin 4 → Fin 4, p 3 = 3 →
      (∀ w, w ≠ 3 → (SimpleGraph.cycleGraph 4).Adj w (p w)) →
      (univ.erase 3).image p = univ.erase 0 → p = ![1, 2, 3, 3] ∨ p = ![3, 2, 1, 3] := by
    have h4 : ∀ a b c : Fin 4, (∀ w, w ≠ 3 → (SimpleGraph.cycleGraph 4).Adj w (![a, b, c, 3] w)) →
        (univ.erase 3).image ![a, b, c, 3] = univ.erase 0 →
        ![a, b, c, 3] = ![1, 2, 3, 3] ∨ ![a, b, c, 3] = ![3, 2, 1, 3] := by
      set_option maxRecDepth 4000 in decide
    intro p h0
    have hp : p = ![p 0, p 1, p 2, 3] := by
      funext w
      fin_cases w <;> first | rfl | exact h0
    rw [hp]
    exact h4 _ _ _
  rw [card_hamiltonian_eq, Finset.card_eq_one]
  refine ⟨![1, 2, 3, 3], ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rcases hdec p h0 h1 h3 with h | h
    · exact h
    · exfalso
      have hinv : ∀ n : ℕ, p^[n] 1 = 1 ∨ p^[n] 1 = 2 := by
        intro n
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', h]
          rw [h] at ih
          rcases ih with e | e <;> rw [e]
          · exact Or.inr rfl
          · exact Or.inl rfl
      obtain ⟨n, hn⟩ := h2 1
      rcases hinv n with e | e <;> rw [hn] at e <;> exact absurd e (by decide)
  · rintro rfl
    refine ⟨rfl, by decide, fun w => ⟨3, ?_⟩, by decide⟩
    revert w; decide

end Research.Projects.SquareZeroLaplacianParity

end
