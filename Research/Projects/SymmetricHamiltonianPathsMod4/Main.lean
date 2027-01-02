/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Paths
public import Research.Projects.SymmetricHamiltonianPathsMod4.OddOrder
public import Research.Projects.SymmetricHamiltonianPathsMod4.Reduction
public import Research.Projects.SymmetricHamiltonianPathsMod4.Count
public import Research.Projects.SymmetricHamiltonianPathsMod4.EvenOrder

/-!
# Divisibility by 4 of the number of Hamiltonian paths

Let `G` be a simple graph on `K` vertices such that every entry of the square of its Laplacian is
even, and let `τ` be an automorphism of `G` of order at most 2 that fixes `u ≠ v`.

* `four_dvd_of_card_mod_four_eq_one`: `K ≡ 1 (mod 4)`, and `τ` moves at least four vertices.
* `four_dvd_of_card_mod_four_eq_two`: `K ≡ 2 (mod 4)`, and `τ` moves 6 or at least 10 vertices.
* `four_dvd_of_card_mod_eight_eq_seven`: `K ≡ 7 (mod 8)`, and `τ` moves 6 or at least 10 vertices.
* `four_dvd_card_hamiltonian_paths`: the three cases together.
* `four_dvd_of_card_mod_four_eq_three`: `K ≡ 3 (mod 4)`, `K ≥ 11`, and `τ` moves at least four
  vertices.
* `four_dvd_of_card_mod_four_eq_zero`: `K ≡ 0 (mod 4)`, `K ≥ 12`, and `τ` moves 6 or at least 10
  vertices.
* `four_dvd_card_hamiltonian_paths_of_ne_eight`: every `K ≠ 8`, and `τ` moves 6 or at least 10
  vertices.
* `card_hamiltonian_eq_card_minors`: Theorem 6 of the attempt record, for every `K`.

In each case the number of Hamiltonian paths from `u` to `v` is divisible by 4. The low-rank case,
which needs no hypothesis on the square of the Laplacian, is `four_dvd_card_hamiltonian_of_rank`.
-/

set_option linter.unusedSectionVars false

public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian modulo 2. -/
abbrev lap2 (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) := G.lapMatrix (ZMod 2)

section

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma lap2_apply_of_ne {x y : V} (h : x ≠ y) : lap2 G x y = 1 ↔ G.Adj x y := by
  have hn : (-1 : ZMod 2) = 1 := rfl
  by_cases ha : G.Adj x y <;>
    simp [lap2, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h, ha, hn]

lemma lap2_transpose : (lap2 G)ᵀ = lap2 G := SimpleGraph.isSymm_lapMatrix (ZMod 2) G

lemma lap2_sq (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) :
    lap2 G * lap2 G = 0 := by
  have hmap : (G.lapMatrix ℤ).map (Int.castRingHom (ZMod 2)) = lap2 G := by
    ext x y
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply]
  rw [← hmap, ← Matrix.map_mul]
  ext x y
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast hL x y)

lemma lap2_map (τ : G ≃g G) (x y : V) : lap2 G (τ x) (τ y) = lap2 G x y := by
  have hadj : G.Adj (τ x) (τ y) ↔ G.Adj x y := τ.map_adj_iff
  have hdeg : G.degree (τ x) = G.degree x := SimpleGraph.Iso.degree_eq τ x
  simp only [lap2, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hadj, hdeg, τ.injective.eq_iff]

end

lemma hamPerms_congr {E F : V → V → Prop} (h : ∀ x y, x ≠ y → (E x y ↔ F x y))
    (u v : V) : hamPerms E u v = hamPerms F u v := by
  ext π
  simp only [hamPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_left fun hc => and_congr_right fun h1 => ?_
  refine forall₂_congr fun x hx => h _ _ fun e => hx ?_
  exact (Perm.SameCycle.eq_of_left (hc x).symm e.symm)

/-- **Theorem 6** of the attempt record. If `τ` fixes `u ≠ v` and moves 6 or at least 10 vertices,
then modulo 4 the number of Hamiltonian paths from `u` to `v` is, up to sign, the number of the sets
`I` for which two complementary minors of the Laplacian modulo 2 are both nonzero. -/
theorem card_hamiltonian_eq_card_minors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8) :
    -(-1) ^ Fintype.card V * (Nat.card {q : G.Walk u v // q.IsHamiltonian} : ZMod 4) =
      ((univ.filter fun I : Finset V =>
        v ∉ I ∧ (blk (twist (lap2 G) u v v v) I).det ≠ 0).card : ZMod 4) := by
  have hτ' : ∀ x, τ.toEquiv (τ.toEquiv x) = x := hτ
  have hcm := card_moved hτ'
  have hcm : (univ.filter fun x => τ x ≠ x).card = 2 * Fintype.card (Rep τ.toEquiv) := hcm
  obtain ⟨a, c, ha, hc, hca, hca'⟩ := exists_moved_pair (τ := τ.toEquiv)
    (show 4 ≤ (univ.filter fun x => τ x ≠ x).card by omega)
  rw [card_hamiltonian_eq_hamPerms,
    ← hamPerms_congr (fun x y h => lap2_apply_of_ne G h) u v]
  convert card_hamPerms_eq (lap2_transpose G) (lap2_sq G hL) hτ' (lap2_map G τ) huv hu hv ha hc hca
    hca' (by omega)

lemma four_dvd_of_card_minors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (h : 4 ∣ (univ.filter fun I : Finset V =>
      v ∉ I ∧ (blk (twist (lap2 G) u v v v) I).det ≠ 0).card) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h1 := card_hamiltonian_eq_card_minors G hL τ hτ huv hu hv hm hm8
  rw [(ZMod.natCast_eq_zero_iff _ 4).2 h] at h1
  rw [← ZMod.natCast_eq_zero_iff]
  rcases neg_one_pow_eq_or (ZMod 4) (Fintype.card V) with k | k <;> rw [k] at h1
  · simpa using h1
  · simpa using h1

/-- **The case `K ≡ 1 (mod 4)`**, with at least four moved vertices. -/
theorem four_dvd_of_card_mod_four_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (hu : τ u = u) (hv : τ v = v)
    (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) (hK : Fintype.card V % 4 = 1) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h2 := lap2_sq G hL
  have hle := two_mul_rank_le h2
  by_cases hr : 2 * (lap2 G).rank + 1 < Fintype.card V
  · exact four_dvd_card_hamiltonian_of_rank τ hτ hm hu hv (lap2 G)
      (fun x y h => lap2_apply_of_ne G h) hr
  refine four_dvd_of_theta τ hτ hm hu hv (lap2 G) (fun x y h => lap2_apply_of_ne G h)
    fun a ha => ?_
  have hmoved : ∀ x y, τ x = x → τ y ≠ y → x ≠ y := fun x y h1 h3 e => h3 (e ▸ h1)
  have ha' : τ (τ a) ≠ τ a := fun h => ha (τ.injective h)
  exact theta_eq_zero_of_odd (lap2_transpose G) h2 (ρ := (lap2 G).rank) rfl (by omega)
    (Nat.even_iff.2 (by omega)) (hmoved u a hu ha) (hmoved u _ hu ha') (hmoved v a hv ha) ha.symm

/-- **The case `K ≡ 2 (mod 4)`**, with 6 or at least 10 moved vertices. -/
theorem four_dvd_of_card_mod_four_eq_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V % 4 = 2) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h2 := lap2_sq G hL
  have hle := two_mul_rank_le h2
  by_cases hr : 2 * (lap2 G).rank + 1 < Fintype.card V
  · exact four_dvd_card_hamiltonian_of_rank τ hτ (by omega) hu hv (lap2 G)
      (fun x y h => lap2_apply_of_ne G h) hr
  have hfix : 2 ≤ (univ.filter fun x => τ x = x).card := by
    have : ({u, v} : Finset V) ⊆ univ.filter fun x => τ x = x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp [hu]
      · rw [Finset.mem_singleton.1 hx]; simp [hv]
    have h3 := Finset.card_le_card this
    rwa [Finset.card_pair huv] at h3
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => τ x = x)
  rw [Finset.card_univ] at htot
  have h3 : (univ.filter fun x => τ x ≠ x).card = (univ.filter fun x => ¬ τ x = x).card := rfl
  refine four_dvd_of_card_minors G hL τ hτ huv hu hv hm hm8 ?_
  convert four_dvd_card_terms_even (lap2_transpose G) h2 (ρ := (lap2 G).rank) rfl (by omega)
    (by omega) (Nat.odd_iff.2 (by omega)) huv

/-- **The case `K ≡ 7 (mod 8)`**, with 6 or at least 10 moved vertices. -/
theorem four_dvd_of_card_mod_eight_eq_seven (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V % 8 = 7) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h2 := lap2_sq G hL
  have hle := two_mul_rank_le h2
  by_cases hr : 2 * (lap2 G).rank + 1 < Fintype.card V
  · exact four_dvd_card_hamiltonian_of_rank τ hτ (by omega) hu hv (lap2 G)
      (fun x y h => lap2_apply_of_ne G h) hr
  refine four_dvd_of_card_minors G hL τ hτ huv hu hv hm hm8 ?_
  convert four_dvd_card_terms_odd (lap2_transpose G) h2 (ρ := (lap2 G).rank) rfl (by omega)
    (by omega) huv

/-- **Main theorem.** Let `G` be a simple graph on `K` vertices such that every entry of the square
of its Laplacian is even. Let `τ` be an automorphism of `G` of order at most 2 that fixes the
distinct vertices `u`, `v` and moves 6 or at least 10 vertices. If `K ≡ 1, 2 (mod 4)` or
`K ≡ 7 (mod 8)`, then the number of Hamiltonian paths from `u` to `v` is divisible by 4. -/
theorem four_dvd_card_hamiltonian_paths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V % 4 = 1 ∨ Fintype.card V % 4 = 2 ∨ Fintype.card V % 8 = 7) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  rcases hK with hK | hK | hK
  · exact four_dvd_of_card_mod_four_eq_one G hL τ hτ hu hv (by omega) hK
  · exact four_dvd_of_card_mod_four_eq_two G hL τ hτ huv hu hv hm hm8 hK
  · exact four_dvd_of_card_mod_eight_eq_seven G hL τ hτ huv hu hv hm hm8 hK

/-- **The case `K ≡ 3 (mod 4)`, `K ≥ 11`**, with at least four moved vertices. -/
theorem four_dvd_of_card_mod_four_eq_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (hu : τ u = u) (hv : τ v = v)
    (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) (hK : Fintype.card V % 4 = 3)
    (hK11 : 11 ≤ Fintype.card V) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h2 := lap2_sq G hL
  have hle := two_mul_rank_le h2
  by_cases hr : 2 * (lap2 G).rank + 1 < Fintype.card V
  · exact four_dvd_card_hamiltonian_of_rank τ hτ hm hu hv (lap2 G)
      (fun x y h => lap2_apply_of_ne G h) hr
  refine four_dvd_of_theta τ hτ hm hu hv (lap2 G) (fun x y h => lap2_apply_of_ne G h)
    fun a ha => ?_
  have hmoved : ∀ x y, τ x = x → τ y ≠ y → x ≠ y := fun x y h1 h3 e => h3 (e ▸ h1)
  have ha' : τ (τ a) ≠ τ a := fun h => ha (τ.injective h)
  exact theta_eq_zero_of_even (lap2_transpose G) h2 (ρ := (lap2 G).rank) rfl (by omega) (by omega)
    (Nat.odd_iff.2 (by omega)) (hmoved u a hu ha) (hmoved u _ hu ha') (hmoved v a hv ha) ha.symm

/-- **The case `K ≡ 0 (mod 4)`, `K ≥ 12`**, with 6 or at least 10 moved vertices. -/
theorem four_dvd_of_card_mod_four_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V % 4 = 0) (hK12 : 12 ≤ Fintype.card V) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h2 := lap2_sq G hL
  have hle := two_mul_rank_le h2
  by_cases hr : 2 * (lap2 G).rank + 1 < Fintype.card V
  · exact four_dvd_card_hamiltonian_of_rank τ hτ (by omega) hu hv (lap2 G)
      (fun x y h => lap2_apply_of_ne G h) hr
  refine four_dvd_of_card_minors G hL τ hτ huv hu hv hm hm8 ?_
  convert four_dvd_card_terms_four (lap2_transpose G) h2 (ρ := (lap2 G).rank) rfl (by omega)
    (by omega) (Nat.even_iff.2 (by omega)) huv

/-- **All orders except 8.** Let `G` be a simple graph on `K ≠ 8` vertices such that every entry of
the square of its Laplacian is even. Let `τ` be an automorphism of `G` of order at most 2 that fixes
the distinct vertices `u`, `v` and moves 6 or at least 10 vertices. Then the number of Hamiltonian
paths from `u` to `v` is divisible by 4. -/
theorem four_dvd_card_hamiltonian_paths_of_ne_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card) (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V ≠ 8) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian} := by
  have h8 : 8 ≤ Fintype.card V := by
    have h1 : 2 ≤ (univ.filter fun x => τ x = x).card := by
      have h3 : ({u, v} : Finset V) ⊆ univ.filter fun x => τ x = x := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simp [hu]
        · rw [Finset.mem_singleton.1 hx]; simp [hv]
      have h4 := Finset.card_le_card h3
      rwa [Finset.card_pair huv] at h4
    have h5 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => τ x = x)
    rw [Finset.card_univ] at h5
    have h6 : (univ.filter fun x => τ x ≠ x).card = (univ.filter fun x => ¬ τ x = x).card := rfl
    omega
  rcases (by omega : Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 ∨ Fintype.card V % 4 = 2 ∨
    Fintype.card V % 4 = 3) with h | h | h | h
  · exact four_dvd_of_card_mod_four_eq_zero G hL τ hτ huv hu hv hm hm8 h (by omega)
  · exact four_dvd_of_card_mod_four_eq_one G hL τ hτ hu hv (by omega) h
  · exact four_dvd_of_card_mod_four_eq_two G hL τ hτ huv hu hv hm hm8 h
  · exact four_dvd_of_card_mod_four_eq_three G hL τ hτ hu hv (by omega) h (by omega)

end Research.Projects.SymmetricHamiltonianPathsMod4

end
