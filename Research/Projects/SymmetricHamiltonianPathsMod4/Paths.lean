/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Theta
public import Research.Projects.SquareZeroLaplacianParity.Walks

/-!
# Hamiltonian walks and cyclic permutations; the low-rank case

* `card_hamiltonian_eq_hamPerms`: for `u ≠ v`, the Hamiltonian walks from `u` to `v` (Mathlib's
  `SimpleGraph.Walk.IsHamiltonian`) are counted by `hamPerms G.Adj u v`.
* `four_dvd_of_theta`: Theorem H for graphs, in the direction that is used.
* `four_dvd_card_hamiltonian_of_rank`: Corollary 11 (b) of the attempt record.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix
open Research.Projects.SquareZeroLaplacianParity (IsPathMap card_hamiltonian_eq)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The "next vertex" map of the path encoded by `π`. -/
def toMap (v : V) (π : Perm V) (x : V) : V := if x = v then v else π x

lemma toMap_of_ne {v x : V} (π : Perm V) (h : x ≠ v) : toMap v π x = π x := ite_eq_right h

lemma isPathMap_toMap {G : SimpleGraph V} {u v : V} {π : Perm V}
    (h : Good G.Adj u v π) (hc : ∀ x, π.SameCycle v x) : IsPathMap G u v (toMap v π) := by
  refine ⟨ite_eq_left rfl, fun w hw => ?_, fun w => ?_, ?_⟩
  · rw [toMap_of_ne π hw]; exact h.2 w hw
  · refine sc_invariant (π := π⁻¹) (T := fun w => ∃ n : ℕ, (toMap v π)^[n] w = v) ?_ ⟨0, rfl⟩
      (Perm.sameCycle_inv.2 (hc w))
    rintro x ⟨n, hn⟩
    by_cases hx : π⁻¹ x = v
    · exact ⟨0, hx⟩
    · refine ⟨n + 1, ?_⟩
      have e : π (π⁻¹ x) = x := π.apply_symm_apply _
      rw [Function.iterate_succ_apply, toMap_of_ne π hx, e, hn]
  · ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [toMap_of_ne π hx, ← h.1]
      exact fun e => hx (π.injective e)
    · intro hy
      have e : π (π⁻¹ y) = y := π.apply_symm_apply _
      have hne : π⁻¹ y ≠ v := by
        intro k; rw [k, h.1] at e; exact hy e.symm
      exact ⟨π⁻¹ y, hne, by rw [toMap_of_ne π hne, e]⟩

lemma exists_toMap {G : SimpleGraph V} {u v : V} {p : V → V} (hp : IsPathMap G u v p) :
    ∃ π : Perm V, (Good G.Adj u v π ∧ ∀ x, π.SameCycle v x) ∧ toMap v π = p := by
  obtain ⟨hv, hadj, hreach, himg⟩ := hp
  let f : V → V := fun x => if x = v then u else p x
  have hf : ∀ x, x ≠ v → f x = p x := fun x hx => ite_eq_right hx
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y = u
    · exact ⟨v, by rw [hy]; exact ite_eq_left rfl⟩
    · have : y ∈ (univ.erase v).image p := by rw [himg]; simp [hy]
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 this
      exact ⟨x, hf x (Finset.ne_of_mem_erase hx)⟩
  let π : Perm V := Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hsurj)
  have hπ : ∀ x, π x = f x := fun x => rfl
  refine ⟨π, ⟨⟨by rw [hπ]; exact ite_eq_left rfl, fun x hx => ?_⟩, fun x => ?_⟩, ?_⟩
  · rw [hπ, hf x hx]; exact hadj x hx
  · have key : ∀ n : ℕ, ∀ w, p^[n] w = v → π.SameCycle w v := by
      intro n
      induction n with
      | zero => intro w hw; exact hw ▸ Perm.SameCycle.refl _ _
      | succ n ih =>
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
        · rw [Function.iterate_succ_apply] at hw
          have := ih _ hw
          rw [← hf w hwv, ← hπ] at this
          exact Perm.sameCycle_apply_left.1 this
    obtain ⟨n, hn⟩ := hreach x
    exact (key n x hn).symm
  · funext x
    by_cases hx : x = v
    · rw [hx, hv]; exact ite_eq_left rfl
    · rw [toMap_of_ne π hx, hπ, hf x hx]

/-- The Hamiltonian walks from `u` to `v` are counted by the cyclic permutations `hamPerms`. -/
theorem card_hamiltonian_eq_hamPerms (G : SimpleGraph V) (u v : V) :
    Nat.card {q : G.Walk u v // q.IsHamiltonian} = (hamPerms G.Adj u v).card := by
  classical
  rw [card_hamiltonian_eq]
  symm
  refine Finset.card_bij (fun π _ => toMap v π) ?_ ?_ ?_
  · intro π hπ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, isPathMap_toMap h1 h2⟩
  · intro π hπ σ hσ h
    have h1 := (Finset.mem_filter.1 hπ).2.1.1
    have h2 := (Finset.mem_filter.1 hσ).2.1.1
    ext x
    by_cases hx : x = v
    · rw [hx, h1, h2]
    · have := congrFun h x
      rwa [toMap_of_ne π hx, toMap_of_ne σ hx] at this
  · intro p hp
    obtain ⟨π, h1, h2⟩ := exists_toMap (Finset.mem_filter.1 hp).2
    exact ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩

/-- The elements of `thetaSet` fix no vertex other than possibly `v`. -/
lemma thetaSet_ne {E : V → V → Prop} {u v a b : V} {π : Perm V}
    (h : π ∈ thetaSet E u v a b) {x : V} (hx : x ≠ v) : π x ≠ x := by
  classical
  obtain ⟨_, h1, h2, h3⟩ := (Finset.mem_filter.1 h).2
  intro e
  have h0 : (swap a b * π).SameCycle x ((swap a b * π) x) :=
    Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hσ : (swap a b * π) x = swap a b x := by rw [Perm.mul_apply, e]
  by_cases hxa : x = a
  · subst hxa
    rw [hσ, swap_apply_left] at h0
    exact h1 h0
  by_cases hxb : x = b
  · subst hxb
    rw [hσ, swap_apply_right] at h0
    exact h1 h0.symm
  rw [swap_apply_of_ne_of_ne hxa hxb] at hσ
  have key : ∀ y, (swap a b * π).SameCycle y x → x = y := by
    intro y hy
    obtain ⟨i, hi⟩ := hy.symm
    rw [← hi, Perm.zpow_apply_eq_self_of_apply_eq_self hσ]
  rcases h3 x with k | k | k
  · exact hxa (key _ k)
  · exact hxb (key _ k)
  · exact hx (key _ k)

/-- `thetaSet` depends on the relation outside the diagonal only. -/
lemma thetaSet_congr {E F : V → V → Prop} (h : ∀ x y, x ≠ y → (E x y ↔ F x y)) (u v a b : V) :
    thetaSet E u v a b = thetaSet F u v a b := by
  classical
  have key : ∀ {E F : V → V → Prop}, (∀ x y, x ≠ y → (E x y ↔ F x y)) →
      thetaSet E u v a b ⊆ thetaSet F u v a b := by
    intro E F h π hπ
    have h1 := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1.1.1, fun x hx =>
      (h _ _ (thetaSet_ne hπ hx).symm).1 (h1.1.2 x hx)⟩, h1.2⟩
  exact Finset.Subset.antisymm (key h) (key fun x y hxy => (h x y hxy).symm)

/-- Four moved vertices of an involution contain two that are not exchanged. -/
lemma exists_moved_pair {τ : Perm V} (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) :
    ∃ a c, τ a ≠ a ∧ τ c ≠ c ∧ c ≠ a ∧ c ≠ τ a := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (univ.filter fun x => τ x ≠ x).card)
  have : ∃ c ∈ univ.filter (fun x => τ x ≠ x), c ∉ ({a, τ a} : Finset V) := by
    by_contra k
    push Not at k
    have := (Finset.card_le_card k).trans Finset.card_le_two
    omega
  obtain ⟨c, hc, hca⟩ := this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hca
  exact ⟨a, c, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hc).2, hca.1, hca.2⟩

/-- **Theorem H** for graphs: if `Θ_M(a, τ a) = 0` for every moved vertex `a`, where the matrix `M`
over `F_2` is the adjacency matrix outside the diagonal, then the number of Hamiltonian paths is
divisible by 4. -/
theorem four_dvd_of_theta {G : SimpleGraph V} (τ : G ≃g G) (hτ : ∀ x, τ (τ x) = x)
    (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) {u v : V} (hu : τ u = u) (hv : τ v = v)
    (M : Matrix V V (ZMod 2)) (hM : ∀ x y, x ≠ y → (M x y = 1 ↔ G.Adj x y))
    (h : ∀ a, τ a ≠ a → theta M u v a (τ a) = 0) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  obtain ⟨a, c, ha, hc, hca, hca'⟩ := exists_moved_pair (τ := τ.toEquiv) hm
  rw [card_hamiltonian_eq_hamPerms]
  refine four_dvd_card_hamPerms (τ := τ.toEquiv) (fun x y k => k.symm) hτ
    (fun x y k => τ.map_adj_iff.2 k) hu hv ha hc hca hca' ?_
  have h1 := h a ha
  have hua : u ≠ a := by rintro rfl; exact ha hu
  have hub : u ≠ τ a := by
    intro k
    have := congrArg τ k
    rw [hτ, hu] at this
    exact hua this
  rw [theta_eq M hua hub, ZMod.natCast_eq_zero_iff, thetaSet_congr (F := G.Adj) hM] at h1
  exact even_iff_two_dvd.2 h1

/-- **The low-rank case** (Corollary 11 (b) of the attempt record). Let `τ` be an automorphism of
`G` of order 2 that moves at least four vertices and fixes `u` and `v`. If some matrix `M` over `F_2`
that agrees with the adjacency matrix outside the diagonal satisfies `2 · rank M < |V| - 1`, then the
number of Hamiltonian paths from `u` to `v` is divisible by 4. -/
theorem four_dvd_card_hamiltonian_of_rank {G : SimpleGraph V} (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) {u v : V}
    (hu : τ u = u) (hv : τ v = v) (M : Matrix V V (ZMod 2))
    (hM : ∀ x y, x ≠ y → (M x y = 1 ↔ G.Adj x y)) (hr : 2 * M.rank + 1 < Fintype.card V) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} :=
  four_dvd_of_theta τ hτ hm hu hv M hM fun a _ => theta_eq_zero_of_rank M u v a (τ a) hr

end Research.Projects.SymmetricHamiltonianPathsMod4
