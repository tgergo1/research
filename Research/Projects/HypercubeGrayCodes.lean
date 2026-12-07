/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finite.Perm
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Symmetric Hamiltonian cycles of the hypercube and the number of 7-bit Gray codes

Formalization of Theorem R1 of the project `hypercube-gray-codes`
(`projects/hypercube-gray-codes/results.md#r1`).

* `V n = Fin n → ZMod 2` is the vertex set of the hypercube `Q_n` and `cube n` its graph
  (Hamming distance 1).
* A Hamiltonian cycle is represented by its edge set. `hamCycles n` is the set of edge sets
  `{s(c i, c (i + 1)) | i}` of the bijections `c : ZMod (2 ^ n) ≃ V n` whose consecutive
  values are adjacent, and `a n` is its cardinality.
* `B n` is the group of the maps `x ↦ t + x ∘ π⁻¹` (translations and coordinate
  permutations); it acts on `hamCycles n` by mapping edges.

Main results:

* `card_stabilizer_dvd`: for `n ≥ 2`, the stabilizer of every Hamiltonian cycle in `B n` has
  order dividing `2 ^ (⌊log₂ n⌋ + 2)` (R1, parts 1 and 2, in the form of a divisibility).
* `two_pow_mul_factorial_dvd`: `2 ^ n * n! ∣ a n * 2 ^ (⌊log₂ n⌋ + 2)` (R1, part 3).
* `factorial_eight_dvd_a_seven`: `8! ∣ a 7`.
* `a_seven_pos` and `a_pos`: `0 < a 7` (checked by `decide +kernel`) and `0 < a n` for all
  `1 ≤ n` (by inductive reflected Gray-code doubling), establishing non-vacuity in all dimensions.
* `card_R_dvd_clog`, `card_stabilizer_dvd_sharp`, `two_pow_mul_factorial_dvd_sharp`: for `n ≥ 3`,
  the rotation subgroup has order dividing `2 ^ ⌈log₂ n⌉`, `|Stab(C)|` divides
  `2 ^ (⌈log₂ n⌉ + 1)`, and `2 ^ n * n! ∣ a n * 2 ^ (⌈log₂ n⌉ + 1)` (R1, part 4, with a
  self-contained bipartition proof; instances `forty_eight_dvd_a_four`,
  `sixteen_mul_factorial_eight_dvd_a_eight`, and `sixteen_mul_factorial_nine_dvd_a_nine`).
* `parityV_eq_zero_of_mem_R`, `rotation_ne_succ`, `refl_fixed_edges_card_eq_two`,
  `stabilizer_acts_freely`, and `card_normalizer_zpowers_eq`: for `n ≥ 3`, every rotation in the
  stabilizer has even translation Hamming weight and consecutive cycle vertices lie in distinct
  rotation orbits (R7, part 2), every reflection fixes exactly two edges of the cycle (Lemma Q2),
  every non-identity element of the stabilizer acts freely on `V n` (R7, part 1; via Lemma Q0
  `no_fixed_vertex_of_involution_mem_stabilizer`), and any element `h` of order `2 ^ r` conjugate
  to its odd powers satisfies `|N_G(⟨h⟩)| = 2 ^ (r - 1) * |C_G(h)|` (R7, part 4).
* `affine_involution_free_iff`, `involution_mem_stabilizer_negFixed_even_or_one`,
  `not_mem_stabilizer_of_odd_negFixed_ge_three`, and `antipodal_not_mem_stabilizer_of_odd`:
  constructive characterization of fixed-point-free involutions in `B n`, classification of active
  half-turn (`Even k`) and reflection (`k = 1`) involution classes, and elimination of all odd
  `k ≥ 3` involution classes including the antipodal map for odd `n ≥ 3` (R9, part 2).
* `consistent_cuts_card_mod_two` and `gluing_cut_bilinear_mod_two`: Cut-and-Count parity
  cancellation modulo 2 (R9, part 3) and bilinear `ZMod 2` Cut-and-Count factorization of
  single-cycle separator/matching gluing (R9, part 4).
* `a_seven_eq_orbit_sum`, `four_mul_factorial_eight_dvd_a_seven` (R3, conditional on R2),
  `eight_mul_factorial_eight_dvd_a_seven` (R5, conditional on R2 and R4),
  `a_seven_div_factorial_eight_mod_sixteen`, `card_B_seven_dvd_a_seven_iff` (R9, part 1,
  conditional on R2 and R4), `a_eight_eq_orbit_sum`, `thirty_two_mul_factorial_eight_dvd_a_eight`,
  `a_nine_eq_orbit_sum`, and `thirty_two_mul_factorial_nine_dvd_a_nine` (R11, conditional on R8).
* `parityV_end_eq_one_of_start_zero`, `dirPaths_eq_two_pow_mul_from_zero`,
  `dirPaths_eq_two_mul_undirPaths`, `dirPaths_eq_nonCycleDirPaths_add`,
  `mul_pred_dvd_dirPathsFromZero`, `two_pow_mul_pred_dvd_dirPaths`,
  `card_fixed_reflZero_eq_undirPaths`, `two_mul_card_fixed_reflZero_eq_dirPaths`,
  `same_negFixedCoord_imp_posFixed_of_mul`, `disjoint_orbit_of_ne_fixed_dihedral`, and
  `non_self_dual_maximal_dihedral`: exact path-cycle and prefix-divisibility identities for
  `OEIS A091299`, `A284673`, `A006070`, constructive bijection between `(1^+)^n(1^-)` reflection
  cycles of `Q_{n+1}` and undirected Hamiltonian paths of `Q_n`, and dihedral reflection dichotomy
  and non-self-duality across non-power-of-`2` dimensions (R12, parts 1–4).
* `thirty_two_mul_factorial_ten_dvd_a_ten`, `a_ten_eq_orbit_sum`,
  `sixty_four_mul_factorial_ten_dvd_a_ten_iff`, `sixty_four_mul_factorial_ten_dvd_a_ten`, and
  `a_ten_div_thirty_two_mul_factorial_ten_mod_four`: unconditional `32 * 10! ∣ a 10` bound, orbit
  sum, parity criterion, and `64 * 10! = 232243200 ∣ a 10` on `Q_10` (R1, part 4 and R14,
  conditional on R13).

Proof outline. An element of the stabilizer of the cycle `c` induces, by conjugation with `c`,
a permutation of `ZMod (2 ^ n)` whose steps are all `+1` or all `-1` (`Φ_step_const`). The
elements with steps `+1` (the rotations `R`) form a subgroup of index at most 2 that embeds
into `ZMod (2 ^ n)` and is therefore cyclic of 2-power order. A generator is an element of
`B n` of order `2 ^ k`, and an element `x ↦ t + x ∘ π⁻¹` of 2-power order `2 ^ k` satisfies
`2 ^ (k - 1) ≤ n` (`orderOf_affine_le`). The divisibility of `a n` is the class formula.
-/

@[expose] public noncomputable section

namespace Research.Projects.HypercubeGrayCodes

open Finset Function MulAction

/-! ### The hypercube and its Hamiltonian cycles -/

/-- The vertices of the hypercube `Q_n`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- The hypercube graph `Q_n`: two vertices are adjacent when they differ in one coordinate. -/
def cube (n : ℕ) : SimpleGraph (V n) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp [hammingDist_self] at h⟩

instance (n : ℕ) : NeZero (2 ^ n) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- A cyclic enumeration of the vertices in which consecutive vertices are adjacent. -/
def IsHamSeq (n : ℕ) (c : ZMod (2 ^ n) ≃ V n) : Prop :=
  ∀ i, (cube n).Adj (c i) (c (i + 1))

/-- The edge set of a cyclic enumeration of the vertices. -/
def edgesOf {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) : Finset (Sym2 (V n)) := by
  classical exact univ.image fun i => s(c i, c (i + 1))

/-- The Hamiltonian cycles of `Q_n`, as edge sets. -/
def hamCycles (n : ℕ) : Finset (Finset (Sym2 (V n))) := by
  classical exact (univ.filter (IsHamSeq n)).image edgesOf

/-- The number of Hamiltonian cycles of `Q_n` (OEIS A066037). -/
def a (n : ℕ) : ℕ := (hamCycles n).card

theorem mem_hamCycles {n : ℕ} {C : Finset (Sym2 (V n))} :
    C ∈ hamCycles n ↔ ∃ c, IsHamSeq n c ∧ edgesOf c = C := by
  classical
  simp [hamCycles]

theorem mem_edgesOf {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (i j : ZMod (2 ^ n)) :
    s(c i, c j) ∈ edgesOf c ↔ j = i + 1 ∨ i = j + 1 := by
  classical
  simp only [edgesOf, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [← c.injective h1, ← c.injective h2]
    · right
      rw [← c.injective h1, ← c.injective h2]
  · rintro (h | h)
    · exact ⟨i, by rw [h]⟩
    · exact ⟨j, by rw [h, Sym2.eq_swap]⟩

/-! ### The group `B n` -/

/-- The map `x ↦ t + x ∘ π⁻¹` of the vertices. -/
def affine {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (V n) where
  toFun x := t + x ∘ π.symm
  invFun y := (y - t) ∘ π
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp

@[simp] theorem affine_apply {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) (x : V n) :
    affine t π x = t + x ∘ π.symm := rfl

theorem affine_mul {n : ℕ} (t₁ t₂ : V n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    affine t₁ π₁ * affine t₂ π₂ = affine (t₁ + t₂ ∘ π₁.symm) (π₁ * π₂) := by
  ext x i
  simp [Equiv.Perm.mul_def, add_assoc]

theorem affine_zero_one {n : ℕ} : affine (0 : V n) 1 = 1 := by
  ext x i
  simp
  rfl

theorem add_self_V {n : ℕ} (t : V n) : t + t = 0 := by
  ext i
  show t i + t i = 0
  generalize t i = z
  revert z
  decide

theorem comp_perm_injective {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ x : V n, x ∘ σ = x ∘ τ) : σ = τ := by
  refine Equiv.ext fun i => ?_
  by_contra hne
  have h1 := congrFun (h (Pi.single (σ i) (1 : ZMod 2))) i
  simp only [comp_apply, Pi.single_eq_same] at h1
  rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

theorem affine_injective {n : ℕ} {t t' : V n} {π π' : Equiv.Perm (Fin n)}
    (h : affine t π = affine t' π') : t = t' ∧ π = π' := by
  have h0 := congrArg (fun g : Equiv.Perm (V n) => g 0) h
  simp only [affine_apply] at h0
  have ht : t = t' := by simpa using h0
  refine ⟨ht, ?_⟩
  have hs : π.symm = π'.symm := by
    apply comp_perm_injective
    intro x
    have := congrArg (fun g : Equiv.Perm (V n) => g x) h
    simp only [affine_apply, ht] at this
    exact add_left_cancel this
  rw [← Equiv.symm_symm π, hs, Equiv.symm_symm]

/-- The group of the maps `affine t π`: translations and coordinate permutations. -/
def B (n : ℕ) : Subgroup (Equiv.Perm (V n)) where
  carrier := {g | ∃ t π, g = affine t π}
  mul_mem' := by
    rintro _ _ ⟨t₁, π₁, rfl⟩ ⟨t₂, π₂, rfl⟩
    exact ⟨_, _, affine_mul t₁ t₂ π₁ π₂⟩
  one_mem' := ⟨0, 1, affine_zero_one.symm⟩
  inv_mem' := by
    rintro _ ⟨t, π, rfl⟩
    refine ⟨-(t ∘ π), π⁻¹, ?_⟩
    rw [inv_eq_iff_mul_eq_one, affine_mul, ← affine_zero_one]
    congr 1
    · ext i
      simpa using congrFun (add_self_V t) i
    · simp

theorem card_B (n : ℕ) : Nat.card (B n) = 2 ^ n * n.factorial := by
  classical
  have e : (V n × Equiv.Perm (Fin n)) ≃ B n :=
    Equiv.ofBijective (fun p => ⟨affine p.1 p.2, p.1, p.2, rfl⟩)
      ⟨fun p q h => by
          obtain ⟨h1, h2⟩ := affine_injective (congrArg Subtype.val h)
          exact Prod.ext h1 h2,
        fun ⟨g, t, π, hg⟩ => ⟨(t, π), Subtype.ext hg.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  simp [ZMod.card]

theorem hammingDist_affine {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) (x y : V n) :
    hammingDist (affine t π x) (affine t π y) = hammingDist x y := by
  classical
  simp only [hammingDist, affine_apply, Pi.add_apply, comp_apply, ne_eq, add_right_inj]
  exact Finset.card_equiv π.symm (by simp)

theorem adj_iff_of_mem_B {n : ℕ} {g : Equiv.Perm (V n)} (hg : g ∈ B n) (x y : V n) :
    (cube n).Adj (g x) (g y) ↔ (cube n).Adj x y := by
  obtain ⟨t, π, rfl⟩ := hg
  show hammingDist _ _ = 1 ↔ hammingDist _ _ = 1
  rw [hammingDist_affine]

/-! ### The action of `B n` on the Hamiltonian cycles -/

/-- The Hamiltonian cycles of `Q_n`, as a type. -/
abbrev HamCycle (n : ℕ) := {C : Finset (Sym2 (V n)) // C ∈ hamCycles n}

theorem edgesOf_trans {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (g : Equiv.Perm (V n)) :
    edgesOf (c.trans g) = (edgesOf c).image (Sym2.map g) := by
  classical
  simp only [edgesOf, image_image]
  apply image_congr
  intro i _
  simp

theorem image_mem_hamCycles {n : ℕ} {g : Equiv.Perm (V n)} (hg : g ∈ B n)
    {C : Finset (Sym2 (V n))} (hC : C ∈ hamCycles n) :
    C.image (Sym2.map g) ∈ hamCycles n := by
  classical
  obtain ⟨c, hc, rfl⟩ := mem_hamCycles.mp hC
  refine mem_hamCycles.mpr ⟨c.trans g, fun i => ?_, edgesOf_trans c g⟩
  simpa [adj_iff_of_mem_B hg] using hc i

instance (n : ℕ) : MulAction (B n) (HamCycle n) where
  smul g C := ⟨C.1.image (Sym2.map (g : Equiv.Perm (V n))), image_mem_hamCycles g.2 C.2⟩
  one_smul C := by
    apply Subtype.ext
    show C.1.image _ = C.1
    simp [Sym2.map_id]
  mul_smul g h C := by
    apply Subtype.ext
    show C.1.image _ = (C.1.image _).image _
    rw [image_image, ← Sym2.map_comp]
    rfl

theorem smul_val {n : ℕ} (g : B n) (C : HamCycle n) :
    (g • C).1 = C.1.image (Sym2.map (g : Equiv.Perm (V n))) := rfl

/-! ### Orders of elements of `B n` -/

theorem two_pow_le_of_orderOf_perm {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} {j : ℕ}
    (h : orderOf π = 2 ^ j) : 2 ^ j ≤ n := by
  rcases j with _ | j
  · simpa using hn
  have hl : π.cycleType.lcm = 2 ^ (j + 1) := by rw [Equiv.Perm.lcm_cycleType, h]
  have hex : ∃ c ∈ π.cycleType, ¬ c ∣ 2 ^ j := by
    by_contra hne
    push Not at hne
    have hd : π.cycleType.lcm ∣ 2 ^ j := Multiset.lcm_dvd.mpr hne
    rw [hl] at hd
    have := Nat.le_of_dvd (by positivity) hd
    rw [pow_succ] at this
    have := Nat.one_le_two_pow (n := j)
    omega
  obtain ⟨c, hc, hnd⟩ := hex
  have hcd : c ∣ 2 ^ (j + 1) := hl ▸ Multiset.dvd_lcm hc
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcd
  have hij : i = j + 1 := by
    by_contra hne
    exact hnd (Nat.pow_dvd_pow 2 (by omega))
  subst hij
  calc 2 ^ (j + 1) ≤ π.cycleType.sum := Multiset.le_sum_of_mem hc
    _ ≤ Fintype.card (Fin n) := Equiv.Perm.sum_cycleType_le π
    _ = n := Fintype.card_fin n

theorem affine_pow {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    ∃ t' : V n, affine t π ^ k = affine t' (π ^ k) := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero, pow_zero, affine_zero_one]⟩
  | succ k ih =>
    obtain ⟨t', ht'⟩ := ih
    exact ⟨_, by rw [pow_succ, ht', affine_mul, pow_succ]⟩

theorem orderOf_affine_le {n : ℕ} (hn : 1 ≤ n) (t : V n) (π : Equiv.Perm (Fin n)) {m : ℕ}
    (h : orderOf (affine t π) = 2 ^ m) : m ≤ Nat.log 2 n + 1 := by
  have hπ : orderOf π ∣ 2 ^ m := by
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ m)
    have : affine t' (π ^ 2 ^ m) = affine 0 1 := by
      rw [← ht', affine_zero_one, ← h, pow_orderOf_eq_one]
    exact (affine_injective this).2
  obtain ⟨j, hj, hπj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hπ
  have hjn : j ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le one_lt_two (two_pow_le_of_orderOf_perm hn hπj)
  have h2 : orderOf (affine t π) ∣ 2 ^ (j + 1) := by
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ j)
    rw [pow_succ, pow_mul, ht', ← hπj, pow_orderOf_eq_one, sq, affine_mul, mul_one,
      ← affine_zero_one]
    congr 1
    exact add_self_V t'
  rw [h] at h2
  have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h2
  omega

/-! ### Steps of a permutation of `ZMod N` -/

theorem steps_const {N : ℕ} [NeZero N] (hN : 3 ≤ N) (f : ZMod N → ZMod N) (hf : Injective f)
    (h : ∀ i, f (i + 1) - f i = 1 ∨ f (i + 1) - f i = -1) :
    ∀ i, f (i + 1) - f i = f 1 - f 0 := by
  have h2 : (2 : ZMod N) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have key : ∀ i, f (i + 1 + 1) - f (i + 1) = f (i + 1) - f i := by
    intro i
    have bad : f (i + 1 + 1) - f (i + 1) + (f (i + 1) - f i) ≠ 0 := by
      intro h0
      have he : f (i + 1 + 1) = f i := by linear_combination h0
      have := hf he
      exact h2 (by linear_combination this)
    rcases h i with h1 | h1 <;> rcases h (i + 1) with h3 | h3
    · rw [h1, h3]
    · exact absurd (by rw [h1, h3]; ring) bad
    · exact absurd (by rw [h1, h3]; ring) bad
    · rw [h1, h3]
  have hnat : ∀ k : ℕ, f ((k : ZMod N) + 1) - f (k : ZMod N) = f 1 - f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, key, ih]
  intro i
  have := hnat i.val
  rwa [ZMod.natCast_zmod_val] at this

theorem eq_of_steps {N : ℕ} [NeZero N] (f : ZMod N → ZMod N) (e : ZMod N)
    (h : ∀ i, f (i + 1) - f i = e) : ∀ i, f i = f 0 + e * i := by
  have hnat : ∀ k : ℕ, f (k : ZMod N) = f 0 + e * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h k
      rw [Nat.cast_succ]
      linear_combination this + ih
  intro i
  have := hnat i.val
  rwa [ZMod.natCast_zmod_val] at this

/-! ### The rotations of `ZMod N` -/

/-- The rotations `i ↦ i + k` of `ZMod N`. -/
def rot (N : ℕ) : Subgroup (Equiv.Perm (ZMod N)) where
  carrier := {f | ∀ i, f (i + 1) = f i + 1}
  mul_mem' := by
    intro f g hf hg i
    simp only [Set.mem_ofPred_eq] at hf hg
    simp [Equiv.Perm.mul_apply, hg i, hf (g i)]
  one_mem' := by intro i; simp
  inv_mem' := by
    intro f hf i
    simp only [Set.mem_ofPred_eq] at hf
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    simp

theorem rot_apply {N : ℕ} [NeZero N] {f : Equiv.Perm (ZMod N)} (hf : f ∈ rot N) (i : ZMod N) :
    f i = i + f 0 := by
  have := eq_of_steps f 1 (fun j => by rw [hf j]; ring) i
  rw [this]; ring

/-! ### The stabilizer of a Hamiltonian cycle -/

section Stab

variable {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c)

/-- The Hamiltonian cycle of the enumeration `c`. -/
def cyc : HamCycle n := ⟨edgesOf c, mem_hamCycles.mpr ⟨c, hc, rfl⟩⟩

/-- Conjugation by `c`: the permutation of positions induced by an element of the
stabilizer. -/
def Φ : stabilizer (B n) (cyc c hc) →* Equiv.Perm (ZMod (2 ^ n)) where
  toFun g := (c.trans (g.1.1)).trans c.symm
  map_one' := by ext i; simp
  map_mul' g h := by ext i; simp [Equiv.Perm.mul_apply]

theorem Φ_apply (g : stabilizer (B n) (cyc c hc)) (i : ZMod (2 ^ n)) :
    c (Φ c hc g i) = g.1.1 (c i) := by
  simp [Φ]

theorem Φ_injective : Injective (Φ c hc) := by
  intro g h hgh
  apply Subtype.ext; apply Subtype.ext
  ext x : 1
  obtain ⟨i, rfl⟩ := c.surjective x
  rw [← Φ_apply c hc g, ← Φ_apply c hc h, hgh]

theorem Φ_steps (g : stabilizer (B n) (cyc c hc)) (i : ZMod (2 ^ n)) :
    Φ c hc g (i + 1) - Φ c hc g i = 1 ∨ Φ c hc g (i + 1) - Φ c hc g i = -1 := by
  have hg : g.1 • cyc c hc = cyc c hc := g.2
  have hmem : s(c i, c (i + 1)) ∈ edgesOf c := (mem_edgesOf c _ _).mpr (Or.inl rfl)
  have : Sym2.map (g.1.1 : Equiv.Perm (V n)) s(c i, c (i + 1)) ∈ edgesOf c := by
    have h1 : Sym2.map (g.1.1 : Equiv.Perm (V n)) s(c i, c (i + 1)) ∈ (g.1 • cyc c hc).1 :=
      mem_image_of_mem _ hmem
    rw [hg] at h1
    exact h1
  rw [Sym2.map_mk, ← Φ_apply c hc g, ← Φ_apply c hc g, mem_edgesOf] at this
  rcases this with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

theorem Φ_step_const (hn : 2 ≤ n) (g : stabilizer (B n) (cyc c hc)) :
    (Φ c hc g ∈ rot (2 ^ n)) ∨ (∀ i, Φ c hc g (i + 1) = Φ c hc g i - 1) := by
  have h3 : 3 ≤ 2 ^ n := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hc' := steps_const h3 (Φ c hc g) (Φ c hc g).injective (Φ_steps c hc g)
  rcases Φ_steps c hc g 0 with h0 | h0
  · left
    intro i
    have := hc' i
    rw [zero_add] at h0
    rw [h0] at this
    linear_combination this
  · right
    intro i
    have := hc' i
    rw [zero_add] at h0
    rw [h0] at this
    linear_combination this

/-- The rotations in the stabilizer. -/
def R : Subgroup (stabilizer (B n) (cyc c hc)) := (rot (2 ^ n)).comap (Φ c hc)

/-- Position of `c 0` after a rotation, as an element of the cyclic group. -/
def θ : R c hc →* Multiplicative (ZMod (2 ^ n)) where
  toFun g := Multiplicative.ofAdd (Φ c hc g.1 0)
  map_one' := by simp
  map_mul' g h := by
    show Multiplicative.ofAdd (Φ c hc (g.1 * h.1) 0) = _
    rw [map_mul, Equiv.Perm.mul_apply, rot_apply g.2 , ← ofAdd_add, add_comm]

theorem θ_injective : Injective (θ c hc) := by
  intro g h hgh
  have h0 : Φ c hc g.1 0 = Φ c hc h.1 0 := by simpa [θ] using hgh
  apply Subtype.ext
  apply Φ_injective c hc
  ext i
  rw [rot_apply g.2, rot_apply h.2, h0]

theorem card_R_dvd : Nat.card (R c hc) ∣ 2 ^ n := by
  have e := MonoidHom.ofInjective (θ_injective c hc)
  rw [Nat.card_congr e.toEquiv]
  have := Subgroup.card_subgroup_dvd_card (θ c hc).range
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this

theorem card_stab_le (hn : 2 ≤ n) :
    Nat.card (stabilizer (B n) (cyc c hc)) ≤ 2 * Nat.card (R c hc) := by
  classical
  by_cases hall : ∀ g, g ∈ R c hc
  · have : Nat.card (stabilizer (B n) (cyc c hc)) ≤ Nat.card (R c hc) :=
      Nat.card_le_card_of_injective (fun g => (⟨g, hall g⟩ : R c hc))
        (fun g h hgh => congrArg Subtype.val hgh)
    omega
  push Not at hall
  obtain ⟨a₀, ha₀⟩ := hall
  have hrefl : ∀ g, g ∉ R c hc → ∀ i, Φ c hc g (i + 1) = Φ c hc g i - 1 := by
    intro g hg
    rcases Φ_step_const c hc hn g with h | h
    · exact absurd h hg
    · exact h
  have hprod : ∀ g, g ∉ R c hc → a₀⁻¹ * g ∈ R c hc := by
    intro g hg i
    have ha := hrefl a₀ ha₀
    have hg' := hrefl g hg
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg']
    rw [Equiv.Perm.inv_eq_iff_eq, ha]
    simp
  let F : stabilizer (B n) (cyc c hc) → R c hc ⊕ R c hc := fun g =>
    if hg : g ∈ R c hc then Sum.inl ⟨g, hg⟩ else Sum.inr ⟨a₀⁻¹ * g, hprod g hg⟩
  have hF : Injective F := by
    intro g h hgh
    simp only [F] at hgh
    split_ifs at hgh with h1 h2 h2
    · exact congrArg Subtype.val (Sum.inl_injective hgh)
    · have := congrArg Subtype.val (Sum.inr_injective hgh)
      exact mul_left_cancel this
  have := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sum] at this
  omega

/-- Every reflection `i ↦ i - 1` of `ZMod N` satisfies `f x = f 0 - x`. -/
theorem refl_apply {N : ℕ} [NeZero N] {f : Equiv.Perm (ZMod N)}
    (hf : ∀ i, f (i + 1) = f i - 1) (x : ZMod N) :
    f x = f 0 - x := by
  have h := eq_of_steps f (-1) (fun i => by rw [hf i]; ring) x
  rw [h]; ring

/-- Theorem R1(1), explicit dihedral embedding: for `n ≥ 2`, the stabilizer of `cyc c hc`
embeds injectively into `DihedralGroup (2 ^ n)`. -/
def toDihedral (hn : 2 ≤ n) :
    stabilizer (B n) (cyc c hc) →* DihedralGroup (2 ^ n) where
  toFun g := by
    classical
    exact if g ∈ R c hc then DihedralGroup.r (-(Φ c hc g 0)) else DihedralGroup.sr (Φ c hc g 0)
  map_one' := by
    classical
    have h1 : (1 : stabilizer (B n) (cyc c hc)) ∈ R c hc := (R c hc).one_mem
    simp [h1]
  map_mul' g h := by
    classical
    have hrefl : ∀ x : stabilizer (B n) (cyc c hc),
        x ∉ R c hc → ∀ i, Φ c hc x (i + 1) = Φ c hc x i - 1 := fun x hx =>
      (Φ_step_const c hc hn x).resolve_left hx
    have hnotR_mul : ∀ x y : stabilizer (B n) (cyc c hc),
        x ∉ R c hc → y ∉ R c hc → x * y ∈ R c hc := by
      intro x y hx hy i
      have hx' := hrefl x hx
      have hy' := hrefl y hy
      have hxy : Φ c hc (x * y) i = Φ c hc x (Φ c hc y i) := by
        rw [map_mul, Equiv.Perm.mul_apply]
      have hxy1 : Φ c hc (x * y) (i + 1) = Φ c hc x (Φ c hc y (i + 1)) := by
        rw [map_mul, Equiv.Perm.mul_apply]
      rw [hxy1, hxy, refl_apply hy' (i + 1), refl_apply hy' i,
        refl_apply hx' (((Φ c hc) y) 0 - (i + 1)), refl_apply hx' (((Φ c hc) y) 0 - i)]
      ring
    by_cases hg : g ∈ R c hc <;> by_cases hh : h ∈ R c hc
    · have hgh : g * h ∈ R c hc := (R c hc).mul_mem hg hh
      simp only [hg, hh, hgh, ↓reduceIte, DihedralGroup.r_mul_r]
      congr 1
      rw [map_mul, Equiv.Perm.mul_apply, rot_apply hg, rot_apply hh]
      ring
    · have hgh : g * h ∉ R c hc := fun hmem => hh (by
        have : g⁻¹ * (g * h) ∈ R c hc := (R c hc).mul_mem ((R c hc).inv_mem hg) hmem
        simpa using this)
      simp only [hg, hh, hgh, ↓reduceIte, DihedralGroup.r_mul_sr]
      congr 1
      rw [map_mul, Equiv.Perm.mul_apply, rot_apply hg]
      ring
    · have hgh : g * h ∉ R c hc := fun hmem => hg (by
        have : (g * h) * h⁻¹ ∈ R c hc := (R c hc).mul_mem hmem ((R c hc).inv_mem hh)
        simpa using this)
      simp only [hg, hh, hgh, ↓reduceIte, DihedralGroup.sr_mul_r]
      congr 1
      rw [map_mul, Equiv.Perm.mul_apply, refl_apply (hrefl g hg), rot_apply hh]
      ring
    · have hgh : g * h ∈ R c hc := hnotR_mul g h hg hh
      simp only [hg, hh, hgh, ↓reduceIte, DihedralGroup.sr_mul_sr]
      congr 1
      rw [map_mul, Equiv.Perm.mul_apply, refl_apply (hrefl g hg)]
      ring

theorem toDihedral_injective (hn : 2 ≤ n) : Injective (toDihedral c hc hn) := by
  classical
  have hrefl : ∀ x : stabilizer (B n) (cyc c hc),
      x ∉ R c hc → ∀ i, Φ c hc x (i + 1) = Φ c hc x i - 1 := fun x hx =>
    (Φ_step_const c hc hn x).resolve_left hx
  intro g h heq
  apply Φ_injective c hc
  ext i
  by_cases hg : g ∈ R c hc <;> by_cases hh : h ∈ R c hc
  · simp only [toDihedral, MonoidHom.coe_mk, OneHom.coe_mk, hg, hh, ↓reduceIte,
      DihedralGroup.r.injEq] at heq
    have h0 : Φ c hc g 0 = Φ c hc h 0 := neg_inj.mp heq
    rw [rot_apply hg, rot_apply hh, h0]
  · simp [toDihedral, hg, hh] at heq
  · simp [toDihedral, hg, hh] at heq
  · simp only [toDihedral, MonoidHom.coe_mk, OneHom.coe_mk, hg, hh, ↓reduceIte,
      DihedralGroup.sr.injEq] at heq
    rw [refl_apply (hrefl g hg), refl_apply (hrefl h hh), heq]

/-- Theorem R1(1), explicit dihedral embedding stated directly for any `C : HamCycle n`. -/
theorem stabilizer_embeds_dihedral {n : ℕ} (hn : 2 ≤ n) (C : HamCycle n) :
    ∃ φ : stabilizer (B n) C →* DihedralGroup (2 ^ n), Injective φ := by
  rcases C with ⟨C_val, hC⟩
  obtain ⟨c, hc, rfl⟩ := mem_hamCycles.mp hC
  exact ⟨toDihedral c hc hn, toDihedral_injective c hc hn⟩

/-- Theorem R1(2): The rotation subgroup `R c hc` of a cycle stabilizer is cyclic. -/
theorem isCyclic_R : IsCyclic (R c hc) :=
  isCyclic_of_injective (θ c hc) (θ_injective c hc)

/-- Theorem R1(2): The rotation subgroup `R c hc` has index at most `2` (and dividing `2`)
in `stabilizer (B n) (cyc c hc)`. -/
theorem index_R_le_two (hn : 2 ≤ n) : (R c hc).index ≤ 2 := by
  have hmul : (R c hc).index * Nat.card (R c hc) = Nat.card (stabilizer (B n) (cyc c hc)) :=
    Subgroup.index_mul_card (R c hc)
  have hle : Nat.card (stabilizer (B n) (cyc c hc)) ≤ 2 * Nat.card (R c hc) := card_stab_le c hc hn
  have hpos : 0 < Nat.card (R c hc) := Nat.card_pos
  nlinarith

theorem index_R_dvd_two (hn : 2 ≤ n) : (R c hc).index ∣ 2 := by
  have hle := index_R_le_two c hc hn
  have hpos : 0 < (R c hc).index := by
    by_contra h0
    have hz : (R c hc).index = 0 := by omega
    have hmul : (R c hc).index * Nat.card (R c hc) = Nat.card (stabilizer (B n) (cyc c hc)) :=
      Subgroup.index_mul_card (R c hc)
    rw [hz, zero_mul] at hmul
    have hspos : 0 < Nat.card (stabilizer (B n) (cyc c hc)) := Nat.card_pos
    omega
  rcases (by omega : (R c hc).index = 1 ∨ (R c hc).index = 2) with h1 | h2
  · rw [h1]; exact one_dvd 2
  · rw [h2]

theorem card_stab_dvd_aux (hn : 2 ≤ n) :
    Nat.card (stabilizer (B n) (cyc c hc)) ∣ 2 ^ (Nat.log 2 n + 2) := by
  have : Nonempty (stabilizer (B n) (cyc c hc)) := ⟨1⟩
  obtain ⟨k, hk, hRk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (card_R_dvd c hc)
  -- a generator of the rotations
  have : IsCyclic (R c hc) := isCyclic_of_injective (θ c hc) (θ_injective c hc)
  obtain ⟨r, hr⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := R c hc)
  obtain ⟨t, π, htπ⟩ := r.1.1.2
  have hord : orderOf (affine t π) = 2 ^ k := by
    rw [← htπ, Subgroup.orderOf_coe, Subgroup.orderOf_coe, Subgroup.orderOf_coe, hr, hRk]
  have hk' := orderOf_affine_le (by omega) t π hord
  -- the stabilizer has order |R| or 2 |R|
  obtain ⟨q, hq⟩ := Subgroup.card_subgroup_dvd_card (R c hc)
  have hle := card_stab_le c hc hn
  have hpos : 0 < Nat.card (R c hc) := Nat.card_pos
  have hspos : 0 < Nat.card (stabilizer (B n) (cyc c hc)) := Nat.card_pos
  have hq2 : q = 1 ∨ q = 2 := by
    rcases q with _ | _ | _ | q
    · rw [mul_zero] at hq; omega
    · left; rfl
    · right; rfl
    · exfalso
      rw [hq] at hle
      nlinarith
  have : Nat.card (stabilizer (B n) (cyc c hc)) ∣ 2 ^ (k + 1) := by
    rcases hq2 with rfl | rfl
    · rw [hq, hRk, mul_one]; exact pow_dvd_pow 2 (by omega)
    · rw [hq, hRk, pow_succ]
  exact this.trans (pow_dvd_pow 2 (by omega))

end Stab

theorem card_stabilizer_dvd {n : ℕ} (hn : 2 ≤ n) (C : HamCycle n) :
    Nat.card (stabilizer (B n) C) ∣ 2 ^ (Nat.log 2 n + 2) := by
  obtain ⟨c, hc, hcC⟩ := mem_hamCycles.mp C.2
  have : C = cyc c hc := Subtype.ext hcC.symm
  subst this
  exact card_stab_dvd_aux c hc hn

/-! ### Orbit counting -/

theorem card_dvd_card_mul_of_stabilizer {G X : Type*} [Group G] [MulAction G X] [Finite G]
    [Finite X] (d : ℕ) (h : ∀ x : X, Nat.card (stabilizer G x) ∣ d) :
    Nat.card G ∣ Nat.card X * d := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card (α := X), MulAction.card_eq_sum_card_group_div_card_stabilizer G X,
    Finset.sum_mul]
  apply Finset.dvd_sum
  intro ω _
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  obtain ⟨q, hq⟩ := Subgroup.card_subgroup_dvd_card (stabilizer G ω.out)
  obtain ⟨r, hr⟩ := h ω.out
  have hpos : 0 < Nat.card (stabilizer G ω.out) := Nat.card_pos
  rw [hr, hq, Nat.mul_div_cancel_left q hpos]
  exact ⟨r, by ring⟩

theorem card_B_dvd {n : ℕ} (hn : 2 ≤ n) : Nat.card (B n) ∣ a n * 2 ^ (Nat.log 2 n + 2) := by
  have := card_dvd_card_mul_of_stabilizer (G := B n) (X := HamCycle n) _
    (card_stabilizer_dvd hn)
  have hX : Nat.card (HamCycle n) = a n := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  rwa [hX] at this

theorem two_pow_mul_factorial_dvd {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n * n.factorial ∣ a n * 2 ^ (Nat.log 2 n + 2) :=
  card_B n ▸ card_B_dvd hn

theorem factorial_eight_dvd_a_seven : Nat.factorial 8 ∣ a 7 := by
  have h := two_pow_mul_factorial_dvd (n := 7) (by norm_num)
  have hlog : Nat.log 2 7 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rw [hlog] at h
  have h' : Nat.factorial 8 * 16 ∣ a 7 * 16 := by
    simpa [Nat.factorial, mul_comm] using h
  exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h'

/-! ### Non-vacuity for `n = 7` -/

/-- Bits of a natural number as a vertex. -/
def bitsV (n k : ℕ) : V n := fun j => if Nat.testBit k j then 1 else 0

/-- The vertex as a natural number. -/
def valV {n : ℕ} (v : V n) : ℕ := ∑ j : Fin n, (v j).val * 2 ^ (j : ℕ)

/-- The inverse of the binary reflected Gray code on 7 bits (prefix xor). -/
def ungray7 (g : ℕ) : ℕ := g ^^^ (g >>> 1) ^^^ (g >>> 2) ^^^ (g >>> 3) ^^^ (g >>> 4) ^^^ (g >>> 5) ^^^ (g >>> 6)

/-- The binary reflected Gray code of length 128 as an enumeration of the vertices of `Q_7`. -/
def gray7 : ZMod (2 ^ 7) ≃ V 7 where
  toFun i := bitsV 7 (i.val ^^^ (i.val >>> 1))
  invFun v := (ungray7 (valV v) : ZMod (2 ^ 7))
  left_inv := by
    intro i
    revert i
    decide +kernel
  right_inv := by
    intro v
    revert v
    decide +kernel

/-- The binary reflected Gray code is a Hamiltonian cycle (checked by kernel evaluation). -/
theorem gray7_isHamSeq : IsHamSeq 7 gray7 := by
  show ∀ i : ZMod (2 ^ 7), hammingDist (gray7 i) (gray7 (i + 1)) = 1
  decide +kernel

set_option maxRecDepth 100000 in
/-- Non-vacuity: `Q_7` has a Hamiltonian cycle. -/
theorem a_seven_pos : 0 < a 7 := by
  have h1 : edgesOf gray7 ∈ hamCycles 7 :=
    (mem_hamCycles (n := 7) (C := edgesOf gray7)).mpr ⟨gray7, gray7_isHamSeq, Eq.refl _⟩
  have h2 : (hamCycles 7).Nonempty := ⟨_, h1⟩
  exact Finset.card_pos.mpr h2

/-! ### Sharper rotation and stabilizer bounds for `n ≥ 3` (Theorem R1, part 4) -/

/-- Hamming-weight parity of a vertex `x : V n` in `ZMod 2`. -/
def parityV {n : ℕ} (x : V n) : ZMod 2 := ∑ i : Fin n, x i

theorem parityV_add {n : ℕ} (x y : V n) : parityV (x + y) = parityV x + parityV y := by
  simp [parityV, Finset.sum_add_distrib]

theorem parityV_comp_perm {n : ℕ} (x : V n) (σ : Equiv.Perm (Fin n)) :
    parityV (x ∘ σ) = parityV x :=
  Equiv.sum_comp σ x

theorem parityV_affine {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) (x : V n) :
    parityV (affine t π x) = parityV t + parityV x := by
  rw [affine_apply, parityV_add, parityV_comp_perm]

theorem zmod2_sub_eq_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a - b = 1 := by
  revert a b
  decide

theorem parityV_of_adj {n : ℕ} {x y : V n} (h : (cube n).Adj x y) :
    parityV y = parityV x + 1 := by
  classical
  have hd : #(univ.filter fun i : Fin n => x i ≠ y i) = 1 := h
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hd
  have hmem : i₀ ∈ univ.filter (fun i : Fin n => x i ≠ y i) := by rw [hi₀]; simp
  have hne : y i₀ ≠ x i₀ := (Finset.mem_filter.mp hmem).2.symm
  have heq : ∀ i : Fin n, i ≠ i₀ → y i = x i := by
    intro i hi
    by_contra hxy
    have : i ∈ univ.filter (fun j : Fin n => x j ≠ y j) :=
      Finset.mem_filter.mpr ⟨mem_univ i, Ne.symm hxy⟩
    rw [hi₀, mem_singleton] at this
    exact hi this
  have hdiff : parityV y - parityV x = ∑ i : Fin n, (y i - x i) := by
    simp [parityV, Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n, (y i - x i)) = y i₀ - x i₀ := by
    refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h0 => absurd (mem_univ i₀) h0)
    rw [heq i hi, sub_self]
  have h1 : y i₀ - x i₀ = 1 := zmod2_sub_eq_one_of_ne hne
  linear_combination hdiff + hsum + h1

theorem parityV_hamSeq_nat {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c) :
    ∀ k : ℕ, parityV (c (k : ZMod (2 ^ n))) = parityV (c 0) + (k : ZMod 2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, parityV_of_adj (hc k), ih, Nat.cast_succ, add_assoc]

theorem parityV_hamSeq {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c) (z : ZMod (2 ^ n)) :
    parityV (c z) = parityV (c 0) + (z.val : ZMod 2) := by
  have := parityV_hamSeq_nat c hc z.val
  rwa [ZMod.natCast_zmod_val] at this

theorem affine_pow_apply {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) (k : ℕ) (x : V n) (i : Fin n) :
    ((affine t π ^ k) x) i =
      (∑ m ∈ Finset.range k, t (((π⁻¹ ^ m) : Equiv.Perm (Fin n)) i)) +
        x (((π⁻¹ ^ k) : Equiv.Perm (Fin n)) i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, affine_apply, Pi.add_apply, comp_apply]
    change t i + ((affine t π ^ k) x) (π⁻¹ i) = _
    rw [ih (π⁻¹ i), Finset.sum_range_succ']
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
    have hpow : ∀ m : ℕ, ((π⁻¹ ^ m) : Equiv.Perm (Fin n)) (π⁻¹ i) =
        ((π⁻¹ ^ (m + 1)) : Equiv.Perm (Fin n)) i := by
      intro m
      rw [pow_succ, Equiv.Perm.mul_apply]
    simp_rw [hpow]
    ring

theorem perm_isCycle_full_of_orderOf_eq_two_pow {n j : ℕ} (hn : n = 2 ^ j) (hj : 1 ≤ j)
    {π : Equiv.Perm (Fin n)} (hord : orderOf π = 2 ^ j) :
    π.IsCycle ∧ ∀ x : Fin n, π x ≠ x := by
  classical
  rcases j with _ | j
  · omega
  have hl : π.cycleType.lcm = 2 ^ (j + 1) := by rw [Equiv.Perm.lcm_cycleType, hord]
  have hex : ∃ c ∈ π.cycleType, ¬ c ∣ 2 ^ j := by
    by_contra hne
    push Not at hne
    have hd : π.cycleType.lcm ∣ 2 ^ j := Multiset.lcm_dvd.mpr hne
    rw [hl] at hd
    have := Nat.le_of_dvd (by positivity) hd
    rw [pow_succ] at this
    have := Nat.one_le_two_pow (n := j)
    omega
  obtain ⟨len, hlen, hnd⟩ := hex
  have hcd : len ∣ 2 ^ (j + 1) := hl ▸ Multiset.dvd_lcm hlen
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcd
  have hij : i = j + 1 := by
    by_contra hne
    exact hnd (Nat.pow_dvd_pow 2 (by omega))
  subst hij
  obtain ⟨σ, τ, hστ, hdisj, hcyc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hlen
  have hsupp : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [hn] using hcard
  have hσ_ne : ∀ x : Fin n, σ x ≠ x := by
    intro x
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)
  have hτ : τ = 1 := by
    refine Equiv.ext fun x => ?_
    rcases hdisj x with h1 | h2
    · exact absurd h1 (hσ_ne x)
    · exact h2
  rw [hτ, mul_one] at hστ
  subst hστ
  exact ⟨hcyc, hσ_ne⟩

theorem affine_pow_two_pow_eq_one {n j : ℕ} (hn : n = 2 ^ j) (hj : 1 ≤ j)
    (t : V n) (π : Equiv.Perm (Fin n)) (hord : orderOf π = 2 ^ j) (hpar : parityV t = 0) :
    affine t π ^ (2 ^ j) = 1 := by
  let σ : Equiv.Perm (Fin n) := π⁻¹
  have hord_σ : orderOf σ = 2 ^ j := by
    dsimp [σ]
    rw [orderOf_inv, hord]
  obtain ⟨hcyc, hne⟩ := perm_isCycle_full_of_orderOf_eq_two_pow hn hj hord_σ
  refine Equiv.ext fun x => ?_
  ext i
  rw [Equiv.Perm.one_apply, affine_pow_apply]
  have hpow1 : σ ^ (2 ^ j) = 1 := by rw [← hord_σ, pow_orderOf_eq_one]
  change (∑ m ∈ Finset.range (2 ^ j), t ((σ ^ m) i)) + x ((σ ^ (2 ^ j)) i) = x i
  rw [hpow1, Equiv.Perm.one_apply]
  let orb : Fin (2 ^ j) → Fin n := fun m => (σ ^ (m : ℕ)) i
  have h_lt : ∀ {a b : Fin (2 ^ j)}, (a : ℕ) < (b : ℕ) → orb a ≠ orb b := by
    intro a b hlt hab
    have hd_pos : 0 < (b : ℕ) - (a : ℕ) := by omega
    have hd_lt : (b : ℕ) - (a : ℕ) < 2 ^ j := by omega
    have hfix_i : (σ ^ ((b : ℕ) - (a : ℕ))) i = i := by
      have h1 : (σ ^ (a : ℕ)) ((σ ^ ((b : ℕ) - (a : ℕ))) i) = (σ ^ (a : ℕ)) i := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hab.symm
      exact (σ ^ (a : ℕ)).injective h1
    have hall_fix : σ ^ ((b : ℕ) - (a : ℕ)) = 1 := by
      refine Equiv.ext fun y => ?_
      have hsame : σ.SameCycle i y := hcyc.sameCycle (hne i) (hne y)
      obtain ⟨r, -, -, rfl⟩ := hsame.exists_pow_eq
      rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
        Equiv.Perm.mul_apply, hfix_i]
    have hdvd : orderOf σ ∣ (b : ℕ) - (a : ℕ) := orderOf_dvd_of_pow_eq_one hall_fix
    rw [hord_σ] at hdvd
    have := Nat.le_of_dvd hd_pos hdvd
    omega
  have hinj : Injective orb := by
    intro a b hab
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
    · exact absurd hab (h_lt hlt)
    · exact Fin.ext heq
    · exact absurd hab.symm (h_lt hgt)
  have hbij : Bijective orb :=
    (Fintype.bijective_iff_injective_and_card orb).mpr ⟨hinj, by simp [hn]⟩
  let e : Fin (2 ^ j) ≃ Fin n := Equiv.ofBijective orb hbij
  have hsum : (∑ m ∈ Finset.range (2 ^ j), t ((σ ^ m) i)) = parityV t := by
    rw [Finset.sum_range]
    exact Equiv.sum_comp e t
  rw [hsum, hpar, zero_add]

theorem add_two_le_two_pow {j : ℕ} (hj : 2 ≤ j) : j + 2 ≤ 2 ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hj with h2 | hgt
    · have hk : k = 1 := by omega
      subst hk; norm_num
    · have hk : 2 ≤ k := by omega
      have := ih hk
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]
      omega

theorem parityV_eq_of_mem_R {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c)
    (r : R c hc) (t : V n) (π : Equiv.Perm (Fin n)) (hr : r.1.1 = affine t π) :
    parityV t = ((Φ c hc r.1 0).val : ZMod 2) := by
  have happ : c (Φ c hc r.1 0) = affine t π (c 0) := by
    rw [Φ_apply, hr]
  have h1 := congrArg parityV happ
  rw [parityV_hamSeq c hc, parityV_affine] at h1
  linear_combination -h1

theorem even_shift_of_pow_eq_one {n m : ℕ} (hmn : m + 1 ≤ n) (c : ZMod (2 ^ n) ≃ V n)
    (hc : IsHamSeq n c) (r : R c hc) (hpow : r ^ (2 ^ m) = 1) :
    (((Φ c hc r.1 0).val : ℕ) : ZMod 2) = 0 := by
  have hθ : θ c hc (r ^ (2 ^ m)) = 1 := by rw [hpow, map_one]
  rw [map_pow] at hθ
  have hadd : (2 ^ m : ℕ) • (Φ c hc r.1 0) = 0 := by
    have := congrArg Multiplicative.toAdd hθ
    simpa [θ] using this
  have hval : ((2 ^ m * (Φ c hc r.1 0).val : ℕ) : ZMod (2 ^ n)) = 0 := by
    simpa [nsmul_eq_mul] using hadd
  rw [ZMod.natCast_eq_zero_iff] at hval
  have h2dvd : 2 ^ m * 2 ∣ 2 ^ m * (Φ c hc r.1 0).val := by
    have : 2 ^ (m + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
    rw [pow_succ] at this
    exact this.trans hval
  have hd2 : 2 ∣ (Φ c hc r.1 0).val :=
    (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ m)).mp h2dvd
  rwa [ZMod.natCast_eq_zero_iff]

/-- Theorem R1(4), rotation bound: for `n ≥ 3`, the rotation subgroup of any Hamiltonian cycle
has order dividing `2 ^ ⌈log₂ n⌉`. -/
theorem card_R_dvd_clog {n : ℕ} (hn : 3 ≤ n) (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c) :
    Nat.card (R c hc) ∣ 2 ^ Nat.clog 2 n := by
  have : Nonempty (R c hc) := ⟨1⟩
  obtain ⟨k, _, hRk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (card_R_dvd c hc)
  have : IsCyclic (R c hc) := isCyclic_of_injective (θ c hc) (θ_injective c hc)
  obtain ⟨r, hr⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := R c hc)
  obtain ⟨t, π, htπ⟩ := r.1.1.2
  have hord : orderOf (affine t π) = 2 ^ k := by
    rw [← htπ, Subgroup.orderOf_coe, Subgroup.orderOf_coe, Subgroup.orderOf_coe, hr, hRk]
  have hπ : orderOf π ∣ 2 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ k)
    have : affine t' (π ^ 2 ^ k) = affine 0 1 := by
      rw [← ht', affine_zero_one, ← hord, pow_orderOf_eq_one]
    exact (affine_injective this).2
  obtain ⟨j, _, hπj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hπ
  have hj_le_n : 2 ^ j ≤ n := two_pow_le_of_orderOf_perm (by omega) hπj
  have hk_le_j1 : k ≤ j + 1 := by
    have h2 : orderOf (affine t π) ∣ 2 ^ (j + 1) := by
      apply orderOf_dvd_of_pow_eq_one
      obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ j)
      rw [pow_succ, pow_mul, ht', ← hπj, pow_orderOf_eq_one, sq, affine_mul, mul_one,
        ← affine_zero_one]
      congr 1
      exact add_self_V t'
    rw [hord] at h2
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h2
  rw [hRk]
  apply Nat.pow_dvd_pow 2
  rcases lt_or_eq_of_le hj_le_n with hlt | heq
  · have hlt_pow : 2 ^ j < 2 ^ Nat.clog 2 n :=
      lt_of_lt_of_le hlt (Nat.le_pow_clog (by norm_num) n)
    have hj_lt : j < Nat.clog 2 n :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
    omega
  · have hj2 : 2 ≤ j := by
      rcases j with _ | _ | j <;> omega
    have hclog : Nat.clog 2 n = j := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
      · by_contra hlt_c
        push Not at hlt_c
        have hle_c : Nat.clog 2 n ≤ j - 1 := by omega
        have h1 : n ≤ 2 ^ (j - 1) := (Nat.clog_le_iff_le_pow (by norm_num)).mp hle_c
        have h2 : 2 ^ (j - 1) < 2 ^ j :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr (by omega)
        omega
    rw [hclog]
    by_contra hgt
    have hk_eq : k = j + 1 := by omega
    have hjn : j + 2 ≤ n := by rw [← heq]; exact add_two_le_two_pow hj2
    have hr_pow : r ^ (2 ^ (j + 1)) = 1 := by
      rw [← hk_eq, ← hRk, ← hr, pow_orderOf_eq_one]
    have hshift0 := even_shift_of_pow_eq_one (by omega : (j + 1) + 1 ≤ n) c hc r hr_pow
    have hpar0 : parityV t = 0 := by
      rw [parityV_eq_of_mem_R c hc r t π htπ, hshift0]
    have hpow1 : affine t π ^ (2 ^ j) = 1 :=
      affine_pow_two_pow_eq_one heq.symm (by omega) t π hπj hpar0
    have hdvd_j : orderOf (affine t π) ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one hpow1
    rw [hord, hk_eq] at hdvd_j
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd_j
    omega

/-- Theorem R1(4), stabilizer bound: for `n ≥ 3`, `|Stab(C)|` divides `2 ^ (⌈log₂ n⌉ + 1)`. -/
theorem card_stabilizer_dvd_sharp {n : ℕ} (hn : 3 ≤ n) (C : HamCycle n) :
    Nat.card (stabilizer (B n) C) ∣ 2 ^ (Nat.clog 2 n + 1) := by
  obtain ⟨c, hc, hcC⟩ := mem_hamCycles.mp C.2
  have hC : C = cyc c hc := Subtype.ext hcC.symm
  subst hC
  have : Nonempty (stabilizer (B n) (cyc c hc)) := ⟨1⟩
  have hRdvd := card_R_dvd_clog hn c hc
  obtain ⟨q, hq⟩ := Subgroup.card_subgroup_dvd_card (R c hc)
  have hle := card_stab_le c hc (by omega)
  have hpos : 0 < Nat.card (R c hc) := Nat.card_pos
  have hspos : 0 < Nat.card (stabilizer (B n) (cyc c hc)) := Nat.card_pos
  have hq2 : q = 1 ∨ q = 2 := by
    rcases q with _ | _ | _ | q
    · rw [mul_zero] at hq; omega
    · left; rfl
    · right; rfl
    · exfalso; rw [hq] at hle; nlinarith
  rcases hq2 with rfl | rfl
  · rw [hq, mul_one]
    exact hRdvd.trans (Nat.pow_dvd_pow 2 (by omega))
  · rw [hq, pow_succ]
    exact Nat.mul_dvd_mul_right hRdvd 2

/-- Theorem R1(4), divisibility: for `n ≥ 3`, `2 ^ n * n! ∣ a n * 2 ^ (⌈log₂ n⌉ + 1)`. -/
theorem two_pow_mul_factorial_dvd_sharp {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n * n.factorial ∣ a n * 2 ^ (Nat.clog 2 n + 1) := by
  have hd := card_dvd_card_mul_of_stabilizer (G := B n) (X := HamCycle n) _
    (card_stabilizer_dvd_sharp hn)
  have hX : Nat.card (HamCycle n) = a n := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  rw [card_B n, hX] at hd
  exact hd

/-- Theorem R1(4) for `n = 4`: `48 ∣ a 4` (sharpening `24 ∣ a 4` of part 3). -/
theorem forty_eight_dvd_a_four : 48 ∣ a 4 := by
  have h := two_pow_mul_factorial_dvd_sharp (n := 4) (by norm_num)
  have hclog : Nat.clog 2 4 = 2 := by decide
  rw [hclog] at h
  have h' : 48 * 8 ∣ a 4 * 8 := by simpa [Nat.factorial] using h
  exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h'

/-- Theorem R1(4) for `n = 8`: `16 * 8! ∣ a 8` (sharpening `8 * 8! ∣ a 8` of part 3). -/
theorem sixteen_mul_factorial_eight_dvd_a_eight : 16 * Nat.factorial 8 ∣ a 8 := by
  have h := two_pow_mul_factorial_dvd_sharp (n := 8) (by norm_num)
  have hclog : Nat.clog 2 8 = 3 := by decide
  rw [hclog] at h
  have h1 : 2 ^ 8 * Nat.factorial 8 = (16 * Nat.factorial 8) * 16 := by ring
  have h2 : (2 : ℕ) ^ (3 + 1) = 16 := by norm_num
  rw [h1, h2] at h
  exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h

/-! ### Theorem R7, parts 1 & 2: Even-translation rotation law and free vertex action -/

theorem le_two_pow_sub_one {n : ℕ} (hn : 3 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h3 | hgt
    · have hk : k = 2 := by omega
      subst hk; norm_num
    · have hk : 3 ≤ k := by omega
      have h1 := ih hk
      simp only [Nat.add_sub_cancel]
      have h2 : 2 ^ (k - 1) * 2 = 2 ^ k := by
        rw [← pow_succ]
        congr 1; omega
      have := Nat.one_le_two_pow (n := k - 1)
      omega

theorem clog_two_add_one_le {n : ℕ} (hn : 3 ≤ n) : Nat.clog 2 n + 1 ≤ n := by
  have : Nat.clog 2 n ≤ n - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_two_pow_sub_one hn)
  omega

/-- Theorem R7(2), zero-count law: for `n ≥ 3`, every rotation in `R c hc` has even
translation Hamming weight (`parityV t = 0`). -/
theorem parityV_eq_zero_of_mem_R {n : ℕ} (hn : 3 ≤ n) (c : ZMod (2 ^ n) ≃ V n)
    (hc : IsHamSeq n c) (r : R c hc) (t : V n) (π : Equiv.Perm (Fin n))
    (hr : r.1.1 = affine t π) : parityV t = 0 := by
  have hRdvd : orderOf r ∣ 2 ^ (n - 1) :=
    (orderOf_dvd_natCard r).trans
      ((card_R_dvd_clog hn c hc).trans (Nat.pow_dvd_pow 2 (by have := clog_two_add_one_le hn; omega)))
  have hrpow : r ^ (2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hRdvd
  have hshift0 := even_shift_of_pow_eq_one (by omega : (n - 1) + 1 ≤ n) c hc r hrpow
  rw [parityV_eq_of_mem_R c hc r t π hr, hshift0]

theorem refl_three_fixed_imp_eq {n : ℕ} (f : Equiv.Perm (ZMod (2 ^ n)))
    (hf : ∀ i, f (i + 1) = f i - 1) {z₁ z₂ z₃ : ZMod (2 ^ n)}
    (h1 : f z₁ = z₁) (h2 : f z₂ = z₂) (h3 : f z₃ = z₃) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  have hform : ∀ z, f z = f 0 - z := by
    intro z
    have := eq_of_steps f (-1) (fun j => by rw [hf j]; ring) z
    linear_combination this
  have hdouble : ∀ w : ZMod (2 ^ n), (2 : ZMod (2 ^ n)) * w = 0 →
      2 * w.val = 0 ∨ 2 * w.val = 2 ^ n := by
    intro w hw
    have hcast : ((2 * w.val : ℕ) : ZMod (2 ^ n)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hw
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 * w.val) (2 ^ n)).mp hcast
    have hlt : w.val < 2 ^ n := w.val_lt
    rcases q with _ | _ | q
    · left; omega
    · right; omega
    · exfalso; nlinarith
  have hw1 : (2 : ZMod (2 ^ n)) * (z₂ - z₁) = 0 := by
    have a1 := hform z₁; have a2 := hform z₂
    linear_combination h1 - a1 - h2 + a2
  have hw2 : (2 : ZMod (2 ^ n)) * (z₃ - z₁) = 0 := by
    have a1 := hform z₁; have a3 := hform z₃
    linear_combination h1 - a1 - h3 + a3
  rcases hdouble (z₂ - z₁) hw1 with h01 | hN1
  · left
    have hv : (z₂ - z₁).val = 0 := by omega
    have hz : z₂ - z₁ = 0 := by
      rw [← ZMod.natCast_zmod_val (z₂ - z₁), hv]; simp
    linear_combination -hz
  · rcases hdouble (z₃ - z₁) hw2 with h02 | hN2
    · right; left
      have hv : (z₃ - z₁).val = 0 := by omega
      have hz : z₃ - z₁ = 0 := by
        rw [← ZMod.natCast_zmod_val (z₃ - z₁), hv]; simp
      linear_combination -hz
    · right; right
      have hv : (z₂ - z₁).val = (z₃ - z₁).val := by omega
      have hz : z₂ - z₁ = z₃ - z₁ := ZMod.val_injective (2 ^ n) hv
      linear_combination hz

theorem four_fixed_vertices_of_involution {n : ℕ} (hn : 3 ≤ n) (t : V n)
    (π : Equiv.Perm (Fin n)) (hπ2 : π * π = 1) (x₀ : V n) (hx₀ : affine t π x₀ = x₀) :
    ∃ y₁ y₂ y₃ y₄ : V n,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₁ ≠ y₄ ∧ y₂ ≠ y₃ ∧ y₂ ≠ y₄ ∧ y₃ ≠ y₄ ∧
      affine t π y₁ = y₁ ∧ affine t π y₂ = y₂ ∧ affine t π y₃ = y₃ ∧ affine t π y₄ = y₄ := by
  classical
  have hsymm : π.symm = π := by
    change π⁻¹ = π
    exact inv_eq_iff_mul_eq_one.mpr hπ2
  have hfix_add : ∀ u : V n, (∀ i, u (π i) = u i) → affine t π (x₀ + u) = x₀ + u := by
    intro u hu
    calc affine t π (x₀ + u)
        = t + (x₀ + u) ∘ π.symm := rfl
      _ = (t + x₀ ∘ π.symm) + u ∘ π := by
          ext i; simp [hsymm, add_assoc]
      _ = x₀ + u := by
          have h1 : t + x₀ ∘ π.symm = x₀ := hx₀
          have h2 : u ∘ π = u := by ext i; exact hu i
          rw [h1, h2]
  have hππ : ∀ i : Fin n, π (π i) = i := fun i => by
    change (π * π) i = i; rw [hπ2]; rfl
  let mkInv : Fin n → V n := fun a =>
    if π a = a then Pi.single a 1 else Pi.single a 1 + Pi.single (π a) 1
  have hmk_inv : ∀ a i, mkInv a (π i) = mkInv a i := by
    intro a i
    dsimp [mkInv]
    split_ifs with ha
    · by_cases hia : i = a
      · subst hia; rw [ha]
      · have hπia : π i ≠ a := fun h => hia (by rw [← hππ i, h, ha])
        rw [Pi.single_eq_of_ne hπia, Pi.single_eq_of_ne hia]
    · simp only [Pi.add_apply]
      by_cases h1 : i = a
      · subst h1
        simp [Pi.single_eq_same, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (Ne.symm ha)]
      · by_cases h2 : i = π a
        · subst h2; rw [hππ]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (Ne.symm ha)]
        · have h3 : π i ≠ a := fun h => h2 (by rw [← hππ i, h])
          have h4 : π i ≠ π a := fun h => h1 (π.injective h)
          rw [Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4,
            Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  have hmk_self : ∀ a, mkInv a a = 1 := by
    intro a; dsimp [mkInv]
    split_ifs with ha
    · simp
    · simp [Pi.single_eq_of_ne (Ne.symm ha)]
  have hmk_zero : ∀ a b, b ≠ a → b ≠ π a → mkInv a b = 0 := by
    intro a b h1 h2; dsimp [mkInv]
    split_ifs with ha
    · exact Pi.single_eq_of_ne h1 1
    · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  let i₀ : Fin n := ⟨0, by omega⟩
  have hex_i₁ : ∃ i₁ : Fin n, i₁ ≠ i₀ ∧ i₁ ≠ π i₀ := by
    have hcard : #(univ \ ({i₀, π i₀} : Finset (Fin n))) > 0 := by
      have hle : #({i₀, π i₀} : Finset (Fin n)) ≤ 2 := Finset.card_le_two
      have huniv : #(univ : Finset (Fin n)) = n := Finset.card_fin n
      rw [Finset.card_sdiff, Finset.inter_univ, huniv]
      omega
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi₁
    exact ⟨i₁, fun h => hi₁.2 (Or.inl h), fun h => hi₁.2 (Or.inr h)⟩
  obtain ⟨i₁, hi₁0, hi₁π⟩ := hex_i₁
  have hi₀1 : i₀ ≠ i₁ := Ne.symm hi₁0
  have hi₀π1 : i₀ ≠ π i₁ := fun h => hi₁π (by rw [← hππ i₁, ← h])
  let u₁ := mkInv i₀
  let u₂ := mkInv i₁
  refine ⟨x₀, x₀ + u₁, x₀ + u₂, x₀ + (u₁ + u₂), ?_, ?_, ?_, ?_, ?_, ?_,
    hx₀, hfix_add u₁ (hmk_inv i₀), hfix_add u₂ (hmk_inv i₁),
    hfix_add (u₁ + u₂) (fun i => by simp only [Pi.add_apply, u₁, u₂, hmk_inv])⟩
  · intro h
    have := congrFun (add_left_cancel (a := x₀) (b := 0) (c := u₁) (by simpa using h)) i₀
    simp [u₁, hmk_self] at this
  · intro h
    have := congrFun (add_left_cancel (a := x₀) (b := 0) (c := u₂) (by simpa using h)) i₁
    simp [u₂, hmk_self] at this
  · intro h
    have := congrFun (add_left_cancel (a := x₀) (b := 0) (c := u₁ + u₂) (by simpa using h)) i₀
    simp [u₁, u₂, hmk_self, hmk_zero i₁ i₀ hi₀1 hi₀π1] at this
  · intro h
    have := congrFun (add_left_cancel h) i₀
    simp [u₁, u₂, hmk_self, hmk_zero i₁ i₀ hi₀1 hi₀π1] at this
  · intro h
    have := congrFun (add_left_cancel h) i₁
    simp [u₁, u₂, hmk_self, hmk_zero i₀ i₁ hi₁0 hi₁π] at this
  · intro h
    have := congrFun (add_left_cancel h) i₀
    simp [u₁, u₂, hmk_self, hmk_zero i₁ i₀ hi₀1 hi₀π1] at this

/-- Lemma Q0: For `n ≥ 3`, no non-identity involution in `stabilizer (B n) C` fixes a vertex. -/
theorem no_fixed_vertex_of_involution_mem_stabilizer {n : ℕ} (hn : 3 ≤ n) (C : HamCycle n)
    (g : stabilizer (B n) C) (hg1 : g ≠ 1) (hg2 : g * g = 1) (x₀ : V n) :
    g.1.1 x₀ ≠ x₀ := by
  intro hfix
  obtain ⟨c, hc, hcC⟩ := mem_hamCycles.mp C.2
  have hC : C = cyc c hc := Subtype.ext hcC.symm
  subst hC
  obtain ⟨t, π, htπ⟩ := g.1.2
  have hπ2 : π * π = 1 := by
    have hg_sq : (g.1.1 : Equiv.Perm (V n)) * g.1.1 = 1 := by
      have := congrArg (fun s : stabilizer (B n) (cyc c hc) => (s.1.1 : Equiv.Perm (V n))) hg2
      simpa using this
    rw [htπ, affine_mul, ← affine_zero_one] at hg_sq
    exact (affine_injective hg_sq).2
  have hx₀' : affine t π x₀ = x₀ := htπ ▸ hfix
  obtain ⟨y₁, y₂, y₃, _, h12, h13, _, h23, _, _, hf1, hf2, hf3, _⟩ :=
    four_fixed_vertices_of_involution hn t π hπ2 x₀ hx₀'
  have hΦ_fix : ∀ y, affine t π y = y → Φ c hc g (c.symm y) = c.symm y := by
    intro y hy
    apply c.injective
    rw [Φ_apply, htπ, c.apply_symm_apply, hy]
  rcases Φ_step_const c hc (by omega) g with hrot | hrefl
  · have hz1 := hΦ_fix y₁ hf1
    have h0 : Φ c hc g 0 = 0 := by
      have := rot_apply hrot (c.symm y₁)
      linear_combination hz1 - this
    have hΦ1 : Φ c hc g = 1 := by
      ext i
      rw [rot_apply hrot i, h0, add_zero, Equiv.Perm.one_apply]
    exact hg1 (Φ_injective c hc (by simpa using hΦ1))
  · rcases refl_three_fixed_imp_eq (Φ c hc g) hrefl
      (hΦ_fix y₁ hf1) (hΦ_fix y₂ hf2) (hΦ_fix y₃ hf3) with he | he | he
    · exact h12 (c.symm.injective he)
    · exact h13 (c.symm.injective he)
    · exact h23 (c.symm.injective he)

/-- Theorem R7(1): For `n ≥ 3`, every non-identity element of `stabilizer (B n) C` acts freely
on `V n`. -/
theorem stabilizer_acts_freely {n : ℕ} (hn : 3 ≤ n) (C : HamCycle n)
    (g : stabilizer (B n) C) (hg : g ≠ 1) (x : V n) : g.1.1 x ≠ x := by
  intro hfix
  have hdvd : orderOf g ∣ 2 ^ (Nat.log 2 n + 2) :=
    (orderOf_dvd_natCard g).trans (card_stabilizer_dvd (by omega) C)
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases m with _ | m
  · simp only [pow_zero, orderOf_eq_one_iff] at hm
    exact hg hm
  let h : stabilizer (B n) C := g ^ (2 ^ m)
  have hh1 : h ≠ 1 := by
    intro hh
    have hle := orderOf_dvd_of_pow_eq_one hh
    rw [hm] at hle
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hle
    omega
  have hh2 : h * h = 1 := by
    dsimp [h]
    rw [← pow_add, ← two_mul, mul_comm, ← pow_succ, ← hm, pow_orderOf_eq_one]
  have hh_fix : h.1.1 x = x := by
    have hpow_fix : ∀ k : ℕ, ((g ^ k : stabilizer (B n) C).1.1 : Equiv.Perm (V n)) x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, hfix]
    exact hpow_fix (2 ^ m)
  exact no_fixed_vertex_of_involution_mem_stabilizer hn C h hh1 hh2 x hh_fix

/-! ### Theorem R9(3): Cut-and-Count parity cancellation -/

/-- For any finite set of components `K` containing the root component `r₀`, the number of
subsets `S ⊆ K` avoiding `r₀` is `2 ^ (#K - 1)`. -/
theorem consistent_cuts_card {α : Type*} [DecidableEq α] (K : Finset α) {r₀ : α} (hr₀ : r₀ ∈ K) :
    #(K.powerset.filter fun S => r₀ ∉ S) = 2 ^ (#K - 1) := by
  have hfilter : K.powerset.filter (fun S => r₀ ∉ S) = (K.erase r₀).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_erase]
  rw [hfilter, Finset.card_powerset, Finset.card_erase_of_mem hr₀]

/-- Theorem R9(3), Cut-and-Count parity cancellation: modulo `2`, the number of component-
consistent cuts `(K \ S, S)` with `r₀` on side `0` equals `1` if `#K = 1` (single connected
cycle) and `0` otherwise. -/
theorem consistent_cuts_card_mod_two {α : Type*} [DecidableEq α] (K : Finset α) {r₀ : α}
    (hr₀ : r₀ ∈ K) :
    ((#(K.powerset.filter fun S => r₀ ∉ S) : ℕ) : ZMod 2) = if #K = 1 then 1 else 0 := by
  rw [consistent_cuts_card K hr₀]
  have hpos : 1 ≤ #K := Finset.one_le_card.mpr ⟨r₀, hr₀⟩
  by_cases h1 : #K = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    obtain ⟨d, hd⟩ : ∃ d, #K - 1 = d + 1 := ⟨#K - 2, by omega⟩
    rw [hd, pow_succ]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, mul_zero]

/-! ### Corollaries R3, R5 and Theorem R9(1): Exact orbit-decomposition formula for `a 7` -/

/-- Number of `B n`-orbits on `HamCycle n` whose stabilizer has cardinality `s`. -/
def orbitsWithStabCard (n s : ℕ) : ℕ := by
  classical
  exact #(Finset.univ.filter fun ω : MulAction.orbitRel.Quotient (B n) (HamCycle n) =>
    Nat.card (stabilizer (B n) ω.out) = s)

/-- Exact orbit-stabilizer decomposition of `a 7` across the five possible stabilizer orders
`16, 8, 4, 2, 1`. -/
theorem a_seven_eq_orbit_sum :
    a 7 = Nat.factorial 8 *
      (orbitsWithStabCard 7 16 + 2 * orbitsWithStabCard 7 8 +
        4 * orbitsWithStabCard 7 4 + 8 * orbitsWithStabCard 7 2 +
        16 * orbitsWithStabCard 7 1) := by
  classical
  let Q := MulAction.orbitRel.Quotient (B 7) (HamCycle 7)
  let st : Q → ℕ := fun ω => Nat.card (stabilizer (B 7) ω.out)
  have hX : a 7 = Fintype.card (HamCycle 7) := by
    rw [Fintype.card_coe]; rfl
  rw [hX, MulAction.card_eq_sum_card_group_div_card_stabilizer (B 7) (HamCycle 7)]
  have hB7 : Fintype.card (B 7) = Nat.factorial 8 * 16 := by
    rw [← Nat.card_eq_fintype_card, card_B 7]
    decide
  have hcases : ∀ ω : Q, st ω = 1 ∨ st ω = 2 ∨ st ω = 4 ∨ st ω = 8 ∨ st ω = 16 := by
    intro ω
    have hd : st ω ∣ 2 ^ 4 := by
      have h := card_stabilizer_dvd (n := 7) (by norm_num) ω.out
      have hlog : Nat.log 2 7 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
      rwa [hlog] at h
    obtain ⟨k, hk, hst⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases k with _ | _ | _ | _ | _ | k
    · left; simpa using hst
    · right; left; simpa using hst
    · right; right; left; simpa using hst
    · right; right; right; left; simpa using hst
    · right; right; right; right; simpa using hst
    · omega
  have hterm : ∀ ω : Q, Fintype.card (B 7) / Fintype.card (stabilizer (B 7) ω.out) =
      Nat.factorial 8 *
        ((if st ω = 16 then 1 else 0) + 2 * (if st ω = 8 then 1 else 0) +
          4 * (if st ω = 4 then 1 else 0) + 8 * (if st ω = 2 then 1 else 0) +
          16 * (if st ω = 1 then 1 else 0)) := by
    intro ω
    rw [hB7, ← Nat.card_eq_fintype_card]
    change (Nat.factorial 8 * 16) / st ω = _
    have hfac8 : Nat.factorial 8 = 40320 := by decide
    rcases hcases ω with h | h | h | h | h <;> { rw [h, hfac8]; norm_num }
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcnt : ∀ s : ℕ, (∑ ω : Q, if st ω = s then (1 : ℕ) else 0) = orbitsWithStabCard 7 s := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  rw [hcnt 16, hcnt 8, hcnt 4, hcnt 2, hcnt 1]

/-- Corollary R3 (conditional on R2 for `n = 7`): `4 * 8! ∣ a 7`. -/
theorem four_mul_factorial_eight_dvd_a_seven
    (h16 : orbitsWithStabCard 7 16 = 1326) (h8 : orbitsWithStabCard 7 8 = 4166525) :
    4 * Nat.factorial 8 ∣ a 7 := by
  rw [a_seven_eq_orbit_sum, h16, h8]
  refine ⟨2083594 + orbitsWithStabCard 7 4 + 2 * orbitsWithStabCard 7 2 +
    4 * orbitsWithStabCard 7 1, ?_⟩
  ring

/-- Corollary R5 (conditional on R2 and R4 for `n = 7`): `8 * 8! ∣ a 7`. -/
theorem eight_mul_factorial_eight_dvd_a_seven
    (h16 : orbitsWithStabCard 7 16 = 1326) (h8 : orbitsWithStabCard 7 8 = 4166525)
    (h4 : orbitsWithStabCard 7 4 = 5524199587634) :
    8 * Nat.factorial 8 ∣ a 7 := by
  rw [a_seven_eq_orbit_sum, h16, h8, h4]
  refine ⟨2762100835614 + orbitsWithStabCard 7 2 + 2 * orbitsWithStabCard 7 1, ?_⟩
  ring

/-- Theorem R9(1) (conditional on R2 and R4 for `n = 7`): exact modulo-16 bifurcation
`(a 7 / 8!) % 16 = (8 * orbitsWithStabCard 7 2) % 16`. -/
theorem a_seven_div_factorial_eight_mod_sixteen
    (h16 : orbitsWithStabCard 7 16 = 1326) (h8 : orbitsWithStabCard 7 8 = 4166525)
    (h4 : orbitsWithStabCard 7 4 = 5524199587634) :
    (a 7 / Nat.factorial 8) % 16 = (8 * orbitsWithStabCard 7 2) % 16 := by
  rw [a_seven_eq_orbit_sum, Nat.mul_div_right _ (Nat.factorial_pos 8), h16, h8, h4]
  omega

/-- Theorem R9(1) divisibility bifurcation: `|B 7| = 16 * 8! ∣ a 7` holds if and only if
`orbitsWithStabCard 7 2` is even. -/
theorem card_B_seven_dvd_a_seven_iff
    (h16 : orbitsWithStabCard 7 16 = 1326) (h8 : orbitsWithStabCard 7 8 = 4166525)
    (h4 : orbitsWithStabCard 7 4 = 5524199587634) :
    Nat.card (B 7) ∣ a 7 ↔ Even (orbitsWithStabCard 7 2) := by
  have hB7 : Nat.card (B 7) = Nat.factorial 8 * 16 := by
    rw [card_B 7]; decide
  have hknown : 1326 + 2 * 4166525 + 4 * 5524199587634 = 16 * 1381050417807 := by norm_num
  rw [hB7, a_seven_eq_orbit_sum, h16, h8, h4, hknown]
  constructor
  · rintro ⟨q, hq⟩
    have hfac : 0 < Nat.factorial 8 := Nat.factorial_pos 8
    have hq' : 16 * 1381050417807 + 8 * orbitsWithStabCard 7 2 +
        16 * orbitsWithStabCard 7 1 = 16 * q := by
      apply Nat.eq_of_mul_eq_mul_left hfac
      linarith
    have h2dvd : 2 ∣ orbitsWithStabCard 7 2 := by
      generalize (1381050417807 : ℕ) = K at hq'
      omega
    exact even_iff_two_dvd.mpr h2dvd
  · intro hev
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev
    refine ⟨1381050417807 + m + orbitsWithStabCard 7 1, ?_⟩
    rw [hm]
    ring

/-- Corollary R3 (minimal modular hypothesis): `4 * 8! ∣ a 7` requires only
`O_16(7) % 4 = 2` and `O_8(7) % 2 = 1`. -/
theorem four_mul_factorial_eight_dvd_a_seven_of_mod
    (h16 : orbitsWithStabCard 7 16 % 4 = 2) (h8 : orbitsWithStabCard 7 8 % 2 = 1) :
    4 * Nat.factorial 8 ∣ a 7 := by
  have hx16 : orbitsWithStabCard 7 16 = 4 * (orbitsWithStabCard 7 16 / 4) + 2 := by omega
  have hx8 : orbitsWithStabCard 7 8 = 2 * (orbitsWithStabCard 7 8 / 2) + 1 := by omega
  refine ⟨orbitsWithStabCard 7 16 / 4 + orbitsWithStabCard 7 8 / 2 +
    orbitsWithStabCard 7 4 + 2 * orbitsWithStabCard 7 2 + 4 * orbitsWithStabCard 7 1 + 1, ?_⟩
  rw [a_seven_eq_orbit_sum]
  conv_lhs => rw [hx16, hx8]
  ring

/-- Corollary R5 (minimal modular hypothesis): `8 * 8! ∣ a 7` requires only
`O_16(7) % 8 = 6`, `O_8(7) % 4 = 1`, and `O_4(7) % 2 = 0`. -/
theorem eight_mul_factorial_eight_dvd_a_seven_of_mod
    (h16 : orbitsWithStabCard 7 16 % 8 = 6) (h8 : orbitsWithStabCard 7 8 % 4 = 1)
    (h4 : orbitsWithStabCard 7 4 % 2 = 0) :
    8 * Nat.factorial 8 ∣ a 7 := by
  have hx16 : orbitsWithStabCard 7 16 = 8 * (orbitsWithStabCard 7 16 / 8) + 6 := by omega
  have hx8 : orbitsWithStabCard 7 8 = 4 * (orbitsWithStabCard 7 8 / 4) + 1 := by omega
  have hx4 : orbitsWithStabCard 7 4 = 2 * (orbitsWithStabCard 7 4 / 2) := by omega
  refine ⟨orbitsWithStabCard 7 16 / 8 + orbitsWithStabCard 7 8 / 4 +
    orbitsWithStabCard 7 4 / 2 + orbitsWithStabCard 7 2 + 2 * orbitsWithStabCard 7 1 + 1, ?_⟩
  rw [a_seven_eq_orbit_sum]
  conv_lhs => rw [hx16, hx8, hx4]
  ring

/-- Theorem R9(1) (minimal modular hypothesis): `(a 7 / 8!) % 16 = (8 * O_2(7)) % 16` requires
only `O_16(7) % 16 = 14`, `O_8(7) % 8 = 5`, and `O_4(7) % 4 = 2`. -/
theorem a_seven_div_factorial_eight_mod_sixteen_of_mod
    (h16 : orbitsWithStabCard 7 16 % 16 = 14) (h8 : orbitsWithStabCard 7 8 % 8 = 5)
    (h4 : orbitsWithStabCard 7 4 % 4 = 2) :
    (a 7 / Nat.factorial 8) % 16 = (8 * orbitsWithStabCard 7 2) % 16 := by
  rw [a_seven_eq_orbit_sum, Nat.mul_div_right _ (Nat.factorial_pos 8)]
  generalize hx16 : orbitsWithStabCard 7 16 = x16 at h16 ⊢
  generalize hx8 : orbitsWithStabCard 7 8 = x8 at h8 ⊢
  generalize hx4 : orbitsWithStabCard 7 4 = x4 at h4 ⊢
  generalize hx2 : orbitsWithStabCard 7 2 = x2 at ⊢
  generalize hx1 : orbitsWithStabCard 7 1 = x1 at ⊢
  omega

/-- Theorem R9(1) divisibility bifurcation (minimal modular hypothesis): `|B 7| ∣ a 7 ↔ Even O_2(7)`. -/
theorem card_B_seven_dvd_a_seven_iff_of_mod
    (h16 : orbitsWithStabCard 7 16 % 16 = 14) (h8 : orbitsWithStabCard 7 8 % 8 = 5)
    (h4 : orbitsWithStabCard 7 4 % 4 = 2) :
    Nat.card (B 7) ∣ a 7 ↔ Even (orbitsWithStabCard 7 2) := by
  have hB7 : Nat.card (B 7) = Nat.factorial 8 * 16 := by
    rw [card_B 7]; decide
  rw [hB7, a_seven_eq_orbit_sum, Nat.mul_dvd_mul_iff_left (Nat.factorial_pos 8), Nat.even_iff,
    Nat.dvd_iff_mod_eq_zero]
  generalize hx16 : orbitsWithStabCard 7 16 = x16 at h16 ⊢
  generalize hx8 : orbitsWithStabCard 7 8 = x8 at h8 ⊢
  generalize hx4 : orbitsWithStabCard 7 4 = x4 at h4 ⊢
  generalize hx2 : orbitsWithStabCard 7 2 = x2 at ⊢
  generalize hx1 : orbitsWithStabCard 7 1 = x1 at ⊢
  omega

/-! ### General non-vacuity: `0 < a n` for all `n ≥ 1` -/

theorem hammingDist_cons {n : ℕ} (b₁ b₂ : ZMod 2) (x y : V n) :
    hammingDist (Fin.cons b₁ x : V (n + 1)) (Fin.cons b₂ y) =
      (if b₁ ≠ b₂ then 1 else 0) + hammingDist x y := by
  classical
  simp only [hammingDist]
  rw [Fin.univ_succ, Finset.filter_cons]
  have htail : #(Finset.map ⟨Fin.succ, Fin.succ_injective n⟩ (univ : Finset (Fin n)) |>.filter
      fun i => (Fin.cons b₁ x : V (n + 1)) i ≠ (Fin.cons b₂ y : V (n + 1)) i) =
      #(univ.filter fun j : Fin n => x j ≠ y j) := by
    rw [Finset.filter_map, Finset.card_map]
    simp
  simp only [Fin.cons_zero]
  split_ifs with hb
  · rw [Finset.card_cons, htail, add_comm]
  · rw [zero_add, htail]

/-- Reflected Gray-code doubling of a Hamiltonian sequence of `Q_n` to `Q_{n+1}`. -/
def doubleHamSeq {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) : ZMod (2 ^ (n + 1)) ≃ V (n + 1) where
  toFun k :=
    if k.val < 2 ^ n then
      Fin.cons 0 (c (k.val : ZMod (2 ^ n)))
    else
      Fin.cons 1 (c ((2 ^ (n + 1) - 1 - k.val : ℕ) : ZMod (2 ^ n)))
  invFun v :=
    if v 0 = 0 then
      ((c.symm (Fin.tail v)).val : ZMod (2 ^ (n + 1)))
    else
      ((2 ^ (n + 1) - 1 - (c.symm (Fin.tail v)).val : ℕ) : ZMod (2 ^ (n + 1)))
  left_inv k := by
    have hk_lt : k.val < 2 ^ (n + 1) := k.val_lt
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    by_cases h : k.val < 2 ^ n
    · simp only [h, ↓reduceIte, Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
      have hv : ((k.val : ZMod (2 ^ n))).val = k.val := ZMod.val_natCast_of_lt h
      rw [hv, ZMod.natCast_zmod_val]
    · simp only [h, ↓reduceIte, Fin.cons_zero, one_ne_zero, Fin.tail_cons,
        Equiv.symm_apply_apply]
      have hsub_lt : 2 ^ (n + 1) - 1 - k.val < 2 ^ n := by omega
      have hv : (((2 ^ (n + 1) - 1 - k.val : ℕ) : ZMod (2 ^ n))).val =
          2 ^ (n + 1) - 1 - k.val := ZMod.val_natCast_of_lt hsub_lt
      rw [hv]
      have hback : 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1 - k.val) = k.val := by omega
      rw [hback, ZMod.natCast_zmod_val]
  right_inv v := by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    let idx := (c.symm (Fin.tail v)).val
    have hidx_lt : idx < 2 ^ n := (c.symm (Fin.tail v)).val_lt
    by_cases hv0 : v 0 = 0
    · simp only [hv0, ↓reduceIte]
      have hval : (((c.symm (Fin.tail v)).val : ZMod (2 ^ (n + 1)))).val = idx :=
        ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      simp only [hidx_lt, ↓reduceIte]
      have htail : c (idx : ZMod (2 ^ n)) = Fin.tail v := by
        dsimp [idx]; rw [ZMod.natCast_zmod_val, c.apply_symm_apply]
      rw [htail, ← hv0, Fin.cons_self_tail]
    · have hv1 : v 0 = 1 := by
        revert hv0
        generalize v 0 = b
        revert b; decide
      simp only [hv0, ↓reduceIte]
      have hval : (((2 ^ (n + 1) - 1 - (c.symm (Fin.tail v)).val : ℕ) :
          ZMod (2 ^ (n + 1)))).val = 2 ^ (n + 1) - 1 - idx :=
        ZMod.val_natCast_of_lt (by omega)
      have hge : ¬ (2 ^ (n + 1) - 1 - idx < 2 ^ n) := by omega
      rw [hval]
      simp only [hge, ↓reduceIte]
      have hback : 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1 - idx) = idx := by omega
      rw [hback]
      have htail : c (idx : ZMod (2 ^ n)) = Fin.tail v := by
        dsimp [idx]; rw [ZMod.natCast_zmod_val, c.apply_symm_apply]
      rw [htail, ← hv1, Fin.cons_self_tail]

theorem doubleHamSeq_isHamSeq {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c) :
    IsHamSeq (n + 1) (doubleHamSeq c) := by
  intro k
  show hammingDist (doubleHamSeq c k) (doubleHamSeq c (k + 1)) = 1
  have hk_lt : k.val < 2 ^ (n + 1) := k.val_lt
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  by_cases hlast : k.val + 1 = 2 ^ (n + 1)
  · have hk1 : k + 1 = 0 := by
      apply ZMod.val_injective (2 ^ (n + 1))
      rw [ZMod.val_zero, ZMod.val_add, ZMod.val_one_eq_one_mod]
      have h1lt : 1 < 2 ^ (n + 1) := by omega
      rw [Nat.mod_eq_of_lt h1lt, hlast, Nat.mod_self]
    rw [hk1]
    have hnot : ¬ (k.val < 2 ^ n) := by omega
    have h0lt : 0 < 2 ^ n := by positivity
    simp only [doubleHamSeq, Equiv.coe_fn_mk, hnot, ↓reduceIte, ZMod.val_zero, h0lt]
    have hsub0 : 2 ^ (n + 1) - 1 - k.val = 0 := by omega
    rw [hsub0, hammingDist_cons]
    simp [hammingDist_self]
  · have hk1_val : (k + 1).val = k.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
      have h1lt : 1 < 2 ^ (n + 1) := by omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : k.val + 1 < 2 ^ n
    · have h0 : k.val < 2 ^ n := by omega
      simp only [doubleHamSeq, Equiv.coe_fn_mk, hk1_val, h0, h1, ↓reduceIte,
        hammingDist_cons, ne_self_iff_false, zero_add]
      rw [Nat.cast_add, Nat.cast_one]
      exact hc (k.val : ZMod (2 ^ n))
    · by_cases hmid : k.val = 2 ^ n - 1
      · have h0 : k.val < 2 ^ n := by omega
        have hnot1 : ¬ (k.val + 1 < 2 ^ n) := by omega
        simp only [doubleHamSeq, Equiv.coe_fn_mk, hk1_val, h0, hnot1, ↓reduceIte,
          hammingDist_cons]
        have hsub : 2 ^ (n + 1) - 1 - (k.val + 1) = k.val := by omega
        rw [hsub]
        simp [zero_ne_one, hammingDist_self]
      · have hnot0 : ¬ (k.val < 2 ^ n) := by omega
        have hnot1 : ¬ (k.val + 1 < 2 ^ n) := by omega
        simp only [doubleHamSeq, Equiv.coe_fn_mk, hk1_val, hnot0, hnot1, ↓reduceIte,
          hammingDist_cons, ne_self_iff_false, zero_add]
        let m := 2 ^ (n + 1) - 1 - (k.val + 1)
        have hm1 : 2 ^ (n + 1) - 1 - k.val = m + 1 := by omega
        rw [hm1, Nat.cast_add, Nat.cast_one, hammingDist_comm]
        exact hc (m : ZMod (2 ^ n))

theorem nonempty_isHamSeq : ∀ {n : ℕ}, 1 ≤ n → ∃ c : ZMod (2 ^ n) ≃ V n, IsHamSeq n c
  | 0, h => by omega
  | 1, _ => by
      let c₁ : ZMod (2 ^ 1) ≃ V 1 :=
        { toFun := fun i _ => i
          invFun := fun v => v 0
          left_inv := fun i => rfl
          right_inv := fun v => by ext j; fin_cases j; rfl }
      refine ⟨c₁, ?_⟩
      show ∀ i : ZMod 2, hammingDist (c₁ i) (c₁ (i + 1)) = 1
      decide
  | n + 2, _ => by
      obtain ⟨c, hc⟩ := nonempty_isHamSeq (n := n + 1) (by omega)
      exact ⟨doubleHamSeq c, doubleHamSeq_isHamSeq c hc⟩

/-- Non-vacuity in every dimension `n ≥ 1`: the `n`-cube `Q_n` has at least one Hamiltonian
cycle (`0 < a n`). -/
theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  classical
  obtain ⟨c, hc⟩ := nonempty_isHamSeq hn
  have h1 : edgesOf c ∈ hamCycles n := mem_hamCycles.mpr ⟨c, hc, rfl⟩
  exact Finset.card_pos.mpr ⟨_, h1⟩

/-! ### Theorem R9(2): Characterization of free involutions in `B n` and
elimination of inactive involution classes -/

/-- The set of negative fixed coordinates (`(1-)` cycles) of `affine t π`: coordinates `i`
fixed by `π` on which `t` flips the bit (`t i = 1`). -/
def negFixedCoords {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n => π i = i ∧ t i = 1

/-- `affine t π` satisfies `(affine t π)^2 = 1` iff `t ∘ π⁻¹ = t` and `π^2 = 1`. -/
theorem affine_mul_self_eq_one_iff {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) :
    affine t π * affine t π = 1 ↔ t ∘ π.symm = t ∧ π * π = 1 := by
  rw [affine_mul, ← affine_zero_one]
  constructor
  · intro h
    obtain ⟨ht, hπ⟩ := affine_injective h
    refine ⟨?_, hπ⟩
    ext i
    have hi : t i + (t ∘ π.symm) i = 0 := congrFun ht i
    have hself : t i + t i = 0 := congrFun (add_self_V t) i
    linear_combination hi - hself
  · rintro ⟨ht, hπ⟩
    rw [ht, hπ, add_self_V]

/-- Lemma Q0 (constructive iff): An involution `affine t π` (`(affine t π)^2 = 1`) acts freely
on `V n` if and only if `(negFixedCoords t π).Nonempty`. -/
theorem affine_involution_free_iff {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n))
    (h2 : affine t π * affine t π = 1) :
    (∀ x : V n, affine t π x ≠ x) ↔ (negFixedCoords t π).Nonempty := by
  classical
  obtain ⟨ht_symm, hπ2⟩ := (affine_mul_self_eq_one_iff t π).mp h2
  have hπ_inv : π.symm = π := by
    change π⁻¹ = π
    exact inv_eq_iff_mul_eq_one.mpr hπ2
  have hππ : ∀ i : Fin n, π (π i) = i := fun i => by
    change (π * π) i = i; rw [hπ2]; rfl
  have htπ : ∀ i : Fin n, t (π i) = t i := fun i => by
    have := congrFun ht_symm i
    simpa [hπ_inv] using this
  constructor
  · intro hfree
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let x₀ : V n := fun i => if (i : ℕ) < (π i : ℕ) then t i else 0
    have hfix : affine t π x₀ = x₀ := by
      ext i
      rw [affine_apply, Pi.add_apply, comp_apply, hπ_inv]
      dsimp [x₀]
      rcases lt_trichotomy (i : ℕ) (π i : ℕ) with hlt | heq | hgt
      · have hnot : ¬ ((π i : ℕ) < (π (π i) : ℕ)) := by rw [hππ]; omega
        simp [hlt, hnot]
      · have hfix_i : π i = i := Fin.ext heq.symm
        have ht0 : t i = 0 := by
          by_contra ht1
          have ht1' : t i = 1 := by
            revert ht1; generalize t i = b; revert b; decide
          have hmem : i ∈ negFixedCoords t π := by
            simp [negFixedCoords, hfix_i, ht1']
          rw [hempty] at hmem
          exact Finset.notMem_empty i hmem
        simp [hfix_i, ht0]
      · have hlt' : (π i : ℕ) < (π (π i) : ℕ) := by rw [hππ]; exact hgt
        have hnot : ¬ ((i : ℕ) < (π i : ℕ)) := by omega
        simp only [hlt', hnot, ↓reduceIte, htπ i]
        exact congrFun (add_self_V t) i
    exact hfree x₀ hfix
  · rintro ⟨i₀, hi₀⟩ x hx
    simp only [negFixedCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    have hxi := congrFun hx i₀
    rw [affine_apply, Pi.add_apply, comp_apply, hπ_inv, hi₀.1, hi₀.2] at hxi
    have : (1 : ZMod 2) = 0 := by linear_combination hxi
    exact one_ne_zero this

/-- For any involution `affine t π` (`(affine t π)^2 = 1`), the parity of the translation vector
`t` equals the parity of `#(negFixedCoords t π)`, because `t` is constant on every 2-cycle of `π`. -/
theorem parityV_eq_card_negFixedCoords {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n))
    (h2 : affine t π * affine t π = 1) :
    parityV t = (#(negFixedCoords t π) : ZMod 2) := by
  classical
  obtain ⟨ht_symm, hπ2⟩ := (affine_mul_self_eq_one_iff t π).mp h2
  have hπ_inv : π.symm = π := by
    change π⁻¹ = π
    exact inv_eq_iff_mul_eq_one.mpr hπ2
  have hππ : ∀ i : Fin n, π (π i) = i := fun i => by
    change (π * π) i = i; rw [hπ2]; rfl
  have htπ : ∀ i : Fin n, t (π i) = t i := fun i => by
    have := congrFun ht_symm i
    simpa [hπ_inv] using this
  let Sfix := Finset.univ.filter fun i : Fin n => π i = i
  let Smov := Finset.univ.filter fun i : Fin n => π i ≠ i
  have huniv : (Finset.univ : Finset (Fin n)) = Sfix ∪ Smov := by
    ext i; simp [Sfix, Smov]; tauto
  have hdisj : Disjoint Sfix Smov := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
  unfold parityV
  rw [huniv, Finset.sum_union hdisj]
  have hmov_zero : ∑ i ∈ Smov, t i = 0 := by
    let Slo := Smov.filter fun i : Fin n => (i : ℕ) < (π i : ℕ)
    let Shi := Smov.filter fun i : Fin n => (π i : ℕ) < (i : ℕ)
    have hSmov : Smov = Slo ∪ Shi := by
      ext i
      simp only [Slo, Shi, Smov, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne
        have hne_val : (i : ℕ) ≠ (π i : ℕ) := fun he => hne (Fin.ext he.symm)
        rcases lt_or_gt_of_ne hne_val with h1 | h2
        · exact Or.inl ⟨hne, h1⟩
        · exact Or.inr ⟨hne, h2⟩
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    have hdisj2 : Disjoint Slo Shi := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; omega
    rw [hSmov, Finset.sum_union hdisj2]
    have hbij : ∑ j ∈ Shi, t j = ∑ i ∈ Slo, t i := by
      symm
      refine Finset.sum_bij (fun i _ => π i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Slo, Smov, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Shi, Smov, Finset.mem_filter, Finset.mem_univ, true_and, hππ]
        refine ⟨fun he => hi.1 (by have := congrArg π he; rwa [hππ] at this), hi.2⟩
      · intro i₁ _ i₂ _ heq
        have := congrArg π heq
        rwa [hππ, hππ] at this
      · intro j hj
        refine ⟨π j, ?_, hππ j⟩
        simp only [Shi, Smov, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Slo, Smov, Finset.mem_filter, Finset.mem_univ, true_and, hππ]
        exact ⟨fun he => hj.1 (by have := congrArg π he; rwa [hππ] at this), hj.2⟩
      · intro i _
        exact (htπ i).symm
    rw [hbij]
    have hdouble : ∀ x : ZMod 2, x + x = 0 := by decide
    exact hdouble _
  rw [hmov_zero, add_zero]
  have hfix_sum : ∑ i ∈ Sfix, t i = ∑ _i ∈ negFixedCoords t π, (1 : ZMod 2) := by
    have hsub : negFixedCoords t π ⊆ Sfix := by
      intro i hi
      simp only [negFixedCoords, Finset.mem_filter] at hi
      simp [Sfix, hi.2.1]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [negFixedCoords, Finset.mem_filter] at hi
      exact hi.2.2
    · intro i hi hnot
      simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [negFixedCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
      have hne1 := hnot hi
      revert hne1; generalize t i = b; revert b; decide
  rw [hfix_sum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Half-turn involution criterion (R9, part 2): If an involution `affine t π` acts as a rotation
(`∈ R c hc`) on a Hamiltonian cycle of `Q_n` (`n ≥ 3`), then `#(negFixedCoords t π)` is even. -/
theorem even_negFixedCoords_of_mem_R {n : ℕ} (hn : 3 ≤ n) (c : ZMod (2 ^ n) ≃ V n)
    (hc : IsHamSeq n c) (r : R c hc) (t : V n) (π : Equiv.Perm (Fin n))
    (hr : r.1.1.1 = affine t π) (h2 : affine t π * affine t π = 1) :
    Even #(negFixedCoords t π) := by
  have hp0 : parityV t = 0 := parityV_eq_zero_of_mem_R hn c hc r t π hr
  rw [parityV_eq_card_negFixedCoords t π h2] at hp0
  have hmod : #(negFixedCoords t π) % 2 = 0 := by
    have hval := congrArg ZMod.val hp0
    simpa [ZMod.val_natCast] using hval
  exact Nat.even_iff.mpr hmod

/-- Reflection involution criterion (R9, part 2): If an involution `affine t π` fixes a Hamiltonian
cycle of `Q_n` (`n ≥ 3`) as a reflection (`∉ R c hc`), then `#(negFixedCoords t π) = 1`. -/
theorem card_negFixedCoords_eq_one_of_not_mem_R {n : ℕ} (hn : 3 ≤ n) (c : ZMod (2 ^ n) ≃ V n)
    (hc : IsHamSeq n c) (g : stabilizer (B n) (cyc c hc)) (hgR : g ∉ R c hc)
    (t : V n) (π : Equiv.Perm (Fin n)) (hgt : g.1.1 = affine t π)
    (h2 : affine t π * affine t π = 1) :
    #(negFixedCoords t π) = 1 := by
  classical
  obtain ⟨_, hπ2⟩ := (affine_mul_self_eq_one_iff t π).mp h2
  have hπ_inv : π.symm = π := by
    change π⁻¹ = π
    exact inv_eq_iff_mul_eq_one.mpr hπ2
  have hg1 : g ≠ 1 := fun h1 => hgR (h1 ▸ (R c hc).one_mem)
  have hfree : ∀ x : V n, affine t π x ≠ x := fun x =>
    hgt ▸ stabilizer_acts_freely hn (cyc c hc) g hg1 x
  have hrefl : ∀ i, Φ c hc g (i + 1) = Φ c hc g i - 1 := by
    rcases Φ_step_const c hc (by omega) g with hpos | hneg
    · exfalso; exact hgR hpos
    · exact hneg
  have hform : ∀ z, Φ c hc g z = Φ c hc g 0 - z := fun z => by
    have := eq_of_steps (Φ c hc g) (-1) (fun j => by rw [hrefl j]; ring) z
    linear_combination this
  have hex_k : ∃ k : ZMod (2 ^ n), Φ c hc g k = k + 1 := by
    let s := (Φ c hc g 0).val
    let m := s / 2
    rcases (by omega : s = 2 * m ∨ s = 2 * m + 1) with hev | hodd
    · exfalso
      have hs : Φ c hc g 0 = 2 * (m : ZMod (2 ^ n)) := by
        rw [← ZMod.natCast_zmod_val (Φ c hc g 0)]
        change (s : ZMod (2 ^ n)) = 2 * (m : ZMod (2 ^ n))
        rw [hev]; push_cast; ring
      have hfix_m : Φ c hc g (m : ZMod (2 ^ n)) = (m : ZMod (2 ^ n)) := by
        rw [hform]; linear_combination hs
      have hgc_m : affine t π (c (m : ZMod (2 ^ n))) = c (m : ZMod (2 ^ n)) := by
        rw [← hgt]
        have := congrArg c hfix_m
        simpa [Φ] using this
      exact hfree (c (m : ZMod (2 ^ n))) hgc_m
    · have hs : Φ c hc g 0 = 2 * (m : ZMod (2 ^ n)) + 1 := by
        rw [← ZMod.natCast_zmod_val (Φ c hc g 0)]
        change (s : ZMod (2 ^ n)) = 2 * (m : ZMod (2 ^ n)) + 1
        rw [hodd]; push_cast; ring
      refine ⟨(m : ZMod (2 ^ n)), ?_⟩
      rw [hform]; linear_combination hs
  obtain ⟨k, hk⟩ := hex_k
  have hadj_c : hammingDist (c k) (c (k + 1)) = 1 := hc k
  have hgc : g.1.1 (c k) = c (k + 1) := by
    have h := congrArg c hk
    simpa [Φ] using h
  rw [hgt] at hgc
  have hdist1 : hammingDist (c k) (affine t π (c k)) = 1 := by
    rwa [hgc]
  have hsub : negFixedCoords t π ⊆
      Finset.univ.filter (fun i : Fin n => c k i ≠ affine t π (c k) i) := by
    intro i hi
    simp only [negFixedCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, affine_apply, Pi.add_apply,
      comp_apply, hπ_inv, hi.1, hi.2]
    intro heq
    have : (1 : ZMod 2) = 0 := by linear_combination -heq
    exact one_ne_zero this
  have hle1 : #(negFixedCoords t π) ≤ 1 := by
    have hcard := Finset.card_le_card hsub
    simpa [hammingDist] using hcard.trans_eq hdist1
  have hge1 : 1 ≤ #(negFixedCoords t π) :=
    Finset.card_pos.mpr ((affine_involution_free_iff t π h2).mp hfree)
  omega

/-- Theorem R9(2), active involution classification: For `n ≥ 3`, if `g = affine t π` is a
non-identity involution in `stabilizer (B n) C`, then `1 ≤ #(negFixedCoords t π)` and either
`#(negFixedCoords t π)` is even (half-turn `C` job) or `#(negFixedCoords t π) = 1` (reflection `P` job). -/
theorem involution_mem_stabilizer_negFixed_even_or_one {n : ℕ} (hn : 3 ≤ n) (C : HamCycle n)
    (g : stabilizer (B n) C) (hg1 : g ≠ 1) (hg2 : g * g = 1)
    (t : V n) (π : Equiv.Perm (Fin n)) (hgt : g.1.1 = affine t π) :
    1 ≤ #(negFixedCoords t π) ∧ (Even #(negFixedCoords t π) ∨ #(negFixedCoords t π) = 1) := by
  obtain ⟨c, hc, hC⟩ := mem_hamCycles.mp C.2
  have hC' : C = cyc c hc := Subtype.ext hC.symm
  subst hC'
  have h2 : affine t π * affine t π = 1 := by
    have hg_sq : g.1.1 * g.1.1 = 1 := by
      have := congrArg (fun s : stabilizer (B n) (cyc c hc) => (s.1.1 : Equiv.Perm (V n))) hg2
      simpa using this
    rwa [hgt] at hg_sq
  have hfree : ∀ x : V n, affine t π x ≠ x := fun x =>
    hgt ▸ stabilizer_acts_freely hn (cyc c hc) g hg1 x
  have hge1 : 1 ≤ #(negFixedCoords t π) :=
    Finset.card_pos.mpr ((affine_involution_free_iff t π h2).mp hfree)
  refine ⟨hge1, ?_⟩
  by_cases hR : g ∈ R c hc
  · left
    exact even_negFixedCoords_of_mem_R hn c hc ⟨g, hR⟩ t π hgt h2
  · right
    exact card_negFixedCoords_eq_one_of_not_mem_R hn c hc g hR t π hgt h2

/-- Inactive involution elimination (R9, part 2): For `n ≥ 3`, any involution `affine t π ∈ B n`
whose `(1-)` count `k = #(negFixedCoords t π)` is odd and `≥ 3` fixes **no** Hamiltonian cycle
of `Q_n`. -/
theorem not_mem_stabilizer_of_odd_negFixed_ge_three {n : ℕ} (hn : 3 ≤ n) (C : HamCycle n)
    (t : V n) (π : Equiv.Perm (Fin n)) (h2 : affine t π * affine t π = 1)
    (hodd : Odd #(negFixedCoords t π)) (hk3 : 3 ≤ #(negFixedCoords t π)) :
    (⟨affine t π, t, π, rfl⟩ : B n) ∉ stabilizer (B n) C := by
  intro hmem
  let g : stabilizer (B n) C := ⟨⟨affine t π, t, π, rfl⟩, hmem⟩
  have hg1 : g ≠ 1 := by
    intro h1
    have haff : affine t π = affine 0 1 := by
      rw [affine_zero_one]
      exact congrArg (fun s : stabilizer (B n) C => (s.1.1 : Equiv.Perm (V n))) h1
    obtain ⟨rfl, rfl⟩ := affine_injective haff
    have hempty : negFixedCoords (0 : V n) 1 = ∅ := by
      ext i; simp [negFixedCoords]
    rw [hempty] at hk3
    simp at hk3
  have hg2 : g * g = 1 := by
    apply Subtype.ext; apply Subtype.ext
    exact h2
  obtain ⟨_, hev | heq1⟩ :=
    involution_mem_stabilizer_negFixed_even_or_one hn C g hg1 hg2 t π rfl
  · exact (Nat.not_even_iff_odd.mpr hodd) hev
  · omega

/-- Antipodal map corollary (R9, part 2): For every odd `n ≥ 3` (in particular `n = 7`), the
antipodal involution `x ↦ (fun _ => 1) + x` fixes no Hamiltonian cycle of `Q_n`. -/
theorem antipodal_not_mem_stabilizer_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (C : HamCycle n) :
    (⟨affine (fun _ => 1) 1, (fun _ => 1), 1, rfl⟩ : B n) ∉ stabilizer (B n) C := by
  have h2 : affine (fun _ : Fin n => (1 : ZMod 2)) 1 * affine (fun _ => 1) 1 = 1 := by
    rw [affine_mul_self_eq_one_iff]
    exact ⟨rfl, mul_one 1⟩
  have hcard : #(negFixedCoords (fun _ : Fin n => (1 : ZMod 2)) 1) = n := by
    have : negFixedCoords (fun _ : Fin n => (1 : ZMod 2)) 1 = Finset.univ := by
      ext i; simp [negFixedCoords]
    rw [this, Finset.card_fin]
  apply not_mem_stabilizer_of_odd_negFixed_ge_three hn C _ _ h2
  · rwa [hcard]
  · omega

/-! ### Theorem R7(2) and R7(4): Quotient non-loop property and wreath normalizer law -/

/-- Theorem R7(2), quotient non-loop property: For `n ≥ 3`, consecutive vertices `c i` and
`c (i + 1)` of any Hamiltonian cycle never lie in the same orbit of the rotation subgroup
`R c hc`. -/
theorem rotation_ne_succ {n : ℕ} (hn : 3 ≤ n) (c : ZMod (2 ^ n) ≃ V n) (hc : IsHamSeq n c)
    (r : R c hc) (i : ZMod (2 ^ n)) : (r.1.1.1 : Equiv.Perm (V n)) (c i) ≠ c (i + 1) := by
  intro heq
  obtain ⟨t, π, htπ⟩ := r.1.1.2
  have ht0 : parityV t = 0 := parityV_eq_zero_of_mem_R hn c hc r t π htπ
  have hp1 : parityV ((r.1.1.1 : Equiv.Perm (V n)) (c i)) = parityV (c i) := by
    rw [htπ, parityV_affine, ht0, zero_add]
  have hp2 : parityV (c (i + 1)) = parityV (c i) + 1 := parityV_of_adj (hc i)
  rw [heq, hp2] at hp1
  have : (1 : ZMod 2) = 0 := by linear_combination hp1
  exact one_ne_zero this

/-- Every `zpow` of an element `h` of order `2 ^ r` equals `h ^ a` for some `a < 2 ^ r`. -/
theorem zpow_eq_pow_mod_two_pow {G : Type*} [Group G] (h : G) {r : ℕ}
    (hord : orderOf h = 2 ^ r) (k : ℤ) :
    ∃ a : ℕ, a < 2 ^ r ∧ h ^ k = h ^ a := by
  have hpos : (0 : ℤ) < (2 ^ r : ℕ) := by positivity
  let m : ℤ := k % (2 ^ r : ℕ)
  have hm0 : 0 ≤ m := Int.emod_nonneg k (ne_of_gt hpos)
  have hmlt : m < (2 ^ r : ℕ) := Int.emod_lt_of_pos k hpos
  let a : ℕ := m.toNat
  have ha_cast : (a : ℤ) = m := Int.toNat_of_nonneg hm0
  have ha_lt : a < 2 ^ r := by exact_mod_cast (ha_cast ▸ hmlt)
  refine ⟨a, ha_lt, ?_⟩
  have hk_eq : k = (a : ℤ) + (2 ^ r : ℕ) * (k / (2 ^ r : ℕ)) := by
    rw [ha_cast]
    exact (Int.emod_add_mul_ediv k (2 ^ r : ℕ)).symm
  have hh0 : h ^ (2 ^ r) = 1 := hord ▸ pow_orderOf_eq_one h
  calc h ^ k
      = h ^ ((a : ℤ) + (2 ^ r : ℕ) * (k / (2 ^ r : ℕ))) := by rw [← hk_eq]
    _ = h ^ (a : ℤ) * h ^ ((2 ^ r : ℕ) * (k / (2 ^ r : ℕ))) := zpow_add h _ _
    _ = h ^ a * ((h ^ (2 ^ r : ℕ)) ^ (k / (2 ^ r : ℕ))) := by
          rw [zpow_natCast, zpow_mul, zpow_natCast]
    _ = h ^ a := by rw [hh0, one_zpow, mul_one]

theorem conj_odd_pow_mem_normalizer {G : Type*} [Group G] (h g : G) {r a : ℕ}
    (hr : 1 ≤ r) (hord : orderOf h = 2 ^ r) (ha_odd : a % 2 = 1)
    (hgh : g * h * g⁻¹ = h ^ a) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers h : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  have hcop : Nat.Coprime a (2 ^ r) :=
    (Nat.coprime_pow_right_iff (by omega : 0 < r) a 2).mpr
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha_odd))
  let x : ℤ := Nat.gcdA a (2 ^ r)
  let y : ℤ := Nat.gcdB a (2 ^ r)
  have hbez : (1 : ℤ) = (a : ℤ) * x + (2 ^ r : ℕ) * y := by
    have := Nat.gcd_eq_gcd_ab a (2 ^ r)
    rwa [hcop.gcd_eq_one, Nat.cast_one] at this
  have hconj_zpow : ∀ (u v : G), u * h * u⁻¹ = v → ∀ k : ℤ, u * (h ^ k) * u⁻¹ = v ^ k := by
    intro u v huv k
    let φ : G →* G :=
      { toFun := fun w => u * w * u⁻¹
        map_one' := by group
        map_mul' := fun w₁ w₂ => by group }
    change φ (h ^ k) = v ^ k
    rw [map_zpow]
    change (u * h * u⁻¹) ^ k = v ^ k
    rw [huv]
  have hh0 : h ^ (2 ^ r) = 1 := hord ▸ pow_orderOf_eq_one h
  have hgh_inv : g⁻¹ * h * g = h ^ x := by
    have hy0 : h ^ ((2 ^ r : ℕ) * y) = 1 := by
      rw [zpow_mul, zpow_natCast, hh0, one_zpow]
    have hx : g * (h ^ x) * g⁻¹ = h := by
      calc g * (h ^ x) * g⁻¹
          = (h ^ a) ^ x := hconj_zpow g (h ^ a) hgh x
        _ = h ^ ((a : ℤ) * x) := by rw [← zpow_natCast, ← zpow_mul]
        _ = h ^ ((a : ℤ) * x) * h ^ ((2 ^ r : ℕ) * y) := by rw [hy0, mul_one]
        _ = h ^ ((a : ℤ) * x + (2 ^ r : ℕ) * y) := (zpow_add h _ _).symm
        _ = h := by rw [← hbez, zpow_one]
    calc g⁻¹ * h * g
        = g⁻¹ * (g * (h ^ x) * g⁻¹) * g := by nth_rw 1 [← hx]
      _ = h ^ x := by group
  have hgh_inv' : g⁻¹ * h * (g⁻¹)⁻¹ = h ^ x := by simpa using hgh_inv
  intro w
  constructor
  · rintro ⟨k, rfl⟩
    rw [hconj_zpow g (h ^ a) hgh k, ← zpow_natCast, ← zpow_mul]
    exact ⟨_, rfl⟩
  · rintro ⟨k, hk⟩
    have hw : w = g⁻¹ * (h ^ k) * g := by
      calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
        _ = g⁻¹ * (h ^ k) * g := by rw [← hk]
    have hinv_k : g⁻¹ * (h ^ k) * g = (h ^ x) ^ k := by
      simpa using hconj_zpow g⁻¹ (h ^ x) hgh_inv' k
    rw [hw, hinv_k, ← zpow_mul]
    exact ⟨_, rfl⟩

/-- Theorem R7(4), wreath-product normalizer order formula: In any finite group `G` (in
particular `G = B n`), if `h ∈ G` has order `2 ^ r` (`1 ≤ r`) and is conjugate in `G` to every
odd power `h ^ a` (`a < 2 ^ r`, `a % 2 = 1`), then
`|N_G(⟨h⟩)| = 2 ^ (r - 1) * |C_G(h)|`. -/
theorem card_normalizer_zpowers_eq {G : Type*} [Group G] [Finite G] (h : G) {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf h = 2 ^ r)
    (hconj : ∀ a : ℕ, a < 2 ^ r → a % 2 = 1 → ∃ g : G, g * h * g⁻¹ = h ^ a) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers h : Set G)) =
      2 ^ (r - 1) * Nat.card (Subgroup.centralizer ({h} : Set G)) := by
  classical
  let H := Subgroup.zpowers h
  let N := Subgroup.normalizer (H : Set G)
  let Z := Subgroup.centralizer ({h} : Set G)
  let OddIdx := { i : Fin (2 ^ r) // (i : ℕ) % 2 = 1 }
  have hZ_comm : ∀ z : G, z ∈ Z ↔ h * z = z * h := by
    intro z; simp [Z, Subgroup.mem_centralizer_iff]
  have hZ_conj : ∀ z : Z, z.1 * h * z.1⁻¹ = h := fun z => by
    calc z.1 * h * z.1⁻¹
        = (h * z.1) * z.1⁻¹ := by rw [((hZ_comm z.1).mp z.2).symm]
      _ = h := by group
  have hZN : ∀ z : Z, z.1 ∈ N := fun z =>
    conj_odd_pow_mem_normalizer h z.1 (a := 1) hr hord (by norm_num)
      (by rw [pow_one]; exact hZ_conj z)
  have hconj' : ∀ u : OddIdx, ∃ g : G, g * h * g⁻¹ = h ^ (u.1 : ℕ) :=
    fun u => hconj u.1.val u.1.isLt u.2
  choose rep hrep using hconj'
  have hrepN : ∀ u : OddIdx, rep u ∈ N := fun u =>
    conj_odd_pow_mem_normalizer h (rep u) hr hord u.2 (hrep u)
  let F : OddIdx × Z → N := fun p => ⟨rep p.1 * p.2.1, N.mul_mem (hrepN p.1) (hZN p.2)⟩
  have hF_inj : Injective F := by
    rintro ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ heq
    have hg : rep u₁ * z₁.1 = rep u₂ * z₂.1 := congrArg Subtype.val heq
    have hz1 : z₁.1 * h * z₁.1⁻¹ = h := hZ_conj z₁
    have hz2 : z₂.1 * h * z₂.1⁻¹ = h := hZ_conj z₂
    have hpow_eq : h ^ (u₁.1 : ℕ) = h ^ (u₂.1 : ℕ) := by
      calc h ^ (u₁.1 : ℕ)
          = rep u₁ * (z₁.1 * h * z₁.1⁻¹) * (rep u₁)⁻¹ := by rw [hz1, hrep u₁]
        _ = (rep u₁ * z₁.1) * h * (rep u₁ * z₁.1)⁻¹ := by group
        _ = (rep u₂ * z₂.1) * h * (rep u₂ * z₂.1)⁻¹ := by rw [hg]
        _ = rep u₂ * (z₂.1 * h * z₂.1⁻¹) * (rep u₂)⁻¹ := by group
        _ = h ^ (u₂.1 : ℕ) := by rw [hz2, hrep u₂]
    have hu_eq : u₁ = u₂ := by
      apply Subtype.ext; apply Fin.ext
      have hmod := pow_eq_pow_iff_modEq.mp hpow_eq
      rw [hord] at hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt u₁.1.isLt, Nat.mod_eq_of_lt u₂.1.isLt] at hmod
    subst hu_eq
    have hz_eq : z₁ = z₂ := Subtype.ext (mul_left_cancel hg)
    rw [hz_eq]
  have hF_surj : Surjective F := by
    intro g
    have hg_mem : g.1 * h * g.1⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp g.2 h).mp (Subgroup.mem_zpowers h)
    have hginv_mem : g.1⁻¹ * h * g.1 ∈ H := by
      have := (Subgroup.mem_normalizer_iff.mp (N.inv_mem g.2) h).mp (Subgroup.mem_zpowers h)
      simpa using this
    obtain ⟨k₁, hk₁⟩ := hg_mem
    obtain ⟨k₂, hk₂⟩ := hginv_mem
    dsimp at hk₁ hk₂
    obtain ⟨a, ha_lt, ha_eq⟩ := zpow_eq_pow_mod_two_pow h hord k₁
    obtain ⟨b, _, hb_eq⟩ := zpow_eq_pow_mod_two_pow h hord k₂
    rw [ha_eq] at hk₁
    rw [hb_eq] at hk₂
    have hpow_g : ∀ m : ℕ, (g.1⁻¹ * h * g.1) ^ m = g.1⁻¹ * (h ^ m) * g.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, pow_succ]; group
    have hba : h ^ (b * a) = h ^ 1 := by
      rw [pow_mul, hk₂, hpow_g a, hk₁, pow_one]
      group
    have hmod : (b * a) % (2 ^ r) = 1 % (2 ^ r) := by
      have hm := pow_eq_pow_iff_modEq.mp hba
      rwa [hord] at hm
    have h1lt : 1 < 2 ^ r := Nat.one_lt_pow (by omega) (by norm_num)
    rw [Nat.mod_eq_of_lt h1lt] at hmod
    have ha_odd : a % 2 = 1 := by
      have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
      have hrem : ((b * a) % (2 ^ r)) % 2 = 1 := by rw [hmod]
      rw [h2pow, Nat.mod_mul_right_mod] at hrem
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases ha2 with ha0 | ha1
      · exfalso
        rw [Nat.mul_mod, ha0, mul_zero] at hrem
        simp at hrem
      · exact ha1
    let u : OddIdx := ⟨⟨a, ha_lt⟩, ha_odd⟩
    let z_elt : G := (rep u)⁻¹ * g.1
    have hz : z_elt ∈ Z := by
      rw [hZ_comm]
      have hru : rep u * h * (rep u)⁻¹ = g.1 * h * g.1⁻¹ := by
        dsimp [u] at hrep ⊢
        rw [hrep ⟨⟨a, ha_lt⟩, ha_odd⟩, ← hk₁]
      dsimp [z_elt]
      calc h * ((rep u)⁻¹ * g.1)
          = (rep u)⁻¹ * (rep u * h * (rep u)⁻¹) * g.1 := by group
        _ = (rep u)⁻¹ * (g.1 * h * g.1⁻¹) * g.1 := by rw [hru]
        _ = ((rep u)⁻¹ * g.1) * h := by group
    refine ⟨(u, ⟨z_elt, hz⟩), ?_⟩
    apply Subtype.ext
    dsimp [F, z_elt]
    group
  have hOdd_equiv : Fin (2 ^ (r - 1)) ≃ OddIdx :=
    { toFun := fun m =>
        ⟨⟨2 * m.val + 1, by
            have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
            omega⟩,
          by show (2 * m.val + 1) % 2 = 1; omega⟩
      invFun := fun u =>
        ⟨u.1.val / 2, by
          have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
          have := u.1.isLt
          omega⟩
      left_inv := fun m => by
        apply Fin.ext
        dsimp
        omega
      right_inv := fun u => by
        apply Subtype.ext; apply Fin.ext; dsimp
        have := u.2; omega }
  rw [Nat.card_congr (Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).symm,
    Nat.card_prod, Nat.card_congr hOdd_equiv.symm, Nat.card_fin]

/-! ### Theorem R9(4): Bilinear `F_2` Cut-and-Count factorization of separator gluing -/

/-- A permutation `m : Equiv.Perm α` (in particular a perfect matching involution on boundary
endpoints) respects a vertex cut `U : Finset α` if no orbit step crosses `U`. -/
def respectsCut {α : Type*} [DecidableEq α] (m : Equiv.Perm α) (U : Finset α) : Prop :=
  ∀ x : α, x ∈ U ↔ m x ∈ U

instance instDecidableRespectsCut {α : Type*} [Fintype α] [DecidableEq α]
    (m : Equiv.Perm α) (U : Finset α) : Decidable (respectsCut m U) :=
  Fintype.decidableForallFintype

/-- Theorem R9(4), `F_2` Cut-and-Count bilinear factorization of matching/separator gluing:
For any finite boundary vertex set `α` with root `r₀ : α` and any two boundary permutations
(in particular perfect-matching involutions) `m₁ m₂ : Equiv.Perm α`, the `ZMod 2` dot product over
cuts `U ⊆ α \ {r₀}` of `1_[respectsCut m₁ U]` and `1_[respectsCut m₂ U]` equals `1` if `⟨m₁, m₂⟩`
has a single orbit (single alternating cycle) and `0` otherwise. -/
theorem gluing_cut_bilinear_mod_two {α : Type*} [Fintype α] [DecidableEq α] (r₀ : α)
    (m₁ m₂ : Equiv.Perm α) :
    (∑ U ∈ (Finset.univ.erase r₀).powerset,
        (if respectsCut m₁ U then (1 : ZMod 2) else 0) *
          (if respectsCut m₂ U then 1 else 0)) =
      if Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({m₁, m₂} : Set (Equiv.Perm α))) α) = 1 then 1 else 0 := by
  classical
  let G := Subgroup.closure ({m₁, m₂} : Set (Equiv.Perm α))
  let Q := MulAction.orbitRel.Quotient G α
  let q : α → Q := Quotient.mk''
  let K : Finset Q := Finset.univ.image q
  have hmemK : ∀ ω : Q, ω ∈ K := fun ω =>
    Finset.mem_image.mpr ⟨Quotient.out ω, Finset.mem_univ _, Quotient.out_eq ω⟩
  have hinv_iff : ∀ U : Finset α,
      (respectsCut m₁ U ∧ respectsCut m₂ U) ↔ ∀ g : G, ∀ x : α, x ∈ U ↔ g • x ∈ U := by
    intro U
    constructor
    · rintro ⟨hm1, hm2⟩ ⟨g, hg⟩
      let StabU : Subgroup (Equiv.Perm α) :=
        { carrier := { p | ∀ x : α, x ∈ U ↔ p x ∈ U }
          one_mem' := fun x => Iff.rfl
          mul_mem' := fun {p₁ p₂} hp₁ hp₂ x => (hp₂ x).trans (hp₁ (p₂ x))
          inv_mem' := fun {p} hp x => by
            have := hp (p⁻¹ x)
            simpa using this.symm }
      have hsub : ({m₁, m₂} : Set (Equiv.Perm α)) ⊆ StabU := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hp2
        · exact hm1
        · rw [Set.mem_singleton_iff.mp hp2]; exact hm2
      exact (Subgroup.closure_le StabU).mpr hsub hg
    · intro hG
      refine ⟨fun x => hG ⟨m₁, Subgroup.subset_closure (by simp)⟩ x,
        fun x => hG ⟨m₂, Subgroup.subset_closure (by simp)⟩ x⟩
  have hsum_eq :
      (∑ U ∈ (Finset.univ.erase r₀).powerset,
        (if respectsCut m₁ U then (1 : ZMod 2) else 0) *
          (if respectsCut m₂ U then 1 else 0)) =
      ((#((Finset.univ.erase r₀).powerset.filter
        fun U => respectsCut m₁ U ∧ respectsCut m₂ U) : ℕ) : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h1 : respectsCut m₁ U <;> by_cases h2 : respectsCut m₂ U <;> simp [h1, h2]
  have hcard_bij :
      #((Finset.univ.erase r₀).powerset.filter fun U => respectsCut m₁ U ∧ respectsCut m₂ U) =
      #(K.powerset.filter fun S => q r₀ ∉ S) := by
    refine Finset.card_bij
      (fun U _ => K.filter fun ω : Q => Quotient.out ω ∈ U)
      ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase] at hU ⊢
      refine ⟨fun ω hω => (Finset.mem_filter.mp hω).1, ?_⟩
      have hG := (hinv_iff U).mp hU.2
      rintro ⟨_, hmem⟩
      have hout : q (Quotient.out (q r₀)) = q r₀ := Quotient.out_eq (q r₀)
      obtain ⟨g, hg⟩ : ∃ g : G, g • r₀ = Quotient.out (q r₀) := Quotient.exact hout
      have hr0_iff : r₀ ∈ U ↔ Quotient.out (q r₀) ∈ U := by
        have := hG g r₀
        rwa [hg] at this
      exact hU.1.2 (hr0_iff.mpr hmem)
    · intro U₁ hU₁ U₂ hU₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase] at hU₁ hU₂
      have hG₁ := (hinv_iff U₁).mp hU₁.2
      have hG₂ := (hinv_iff U₂).mp hU₂.2
      ext x
      have hx_out : q (Quotient.out (q x)) = q x := Quotient.out_eq (q x)
      obtain ⟨g, hg⟩ : ∃ g : G, g • x = Quotient.out (q x) := Quotient.exact hx_out
      have hx1 : x ∈ U₁ ↔ Quotient.out (q x) ∈ U₁ := by
        have := hG₁ g x
        rwa [hg] at this
      have hx2 : x ∈ U₂ ↔ Quotient.out (q x) ∈ U₂ := by
        have := hG₂ g x
        rwa [hg] at this
      have hfilt := Finset.ext_iff.mp heq (q x)
      simp only [Finset.mem_filter, hmemK (q x), true_and] at hfilt
      exact hx1.trans (hfilt.trans hx2.symm)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      let U : Finset α := Finset.univ.filter fun x : α => q x ∈ S
      have hU_G : ∀ g : G, ∀ x : α, x ∈ U ↔ g • x ∈ U := by
        intro g x
        have hqx : q (g • x) = q x := Quotient.sound ⟨g, rfl⟩
        simp [U, hqx]
      refine ⟨U, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
        refine ⟨⟨fun x _ => Finset.mem_univ x, ?_⟩, (hinv_iff U).mpr hU_G⟩
        simp [U, hS.2]
      · ext ω
        simp only [Finset.mem_filter, U, Finset.mem_univ, true_and]
        have hout : q (Quotient.out ω) = ω := Quotient.out_eq ω
        rw [hout]
        exact ⟨fun h => h.2, fun h => ⟨hmemK ω, h⟩⟩
  rw [hsum_eq, hcard_bij, consistent_cuts_card_mod_two K (hmemK (q r₀))]
  let eKQ : { ω // ω ∈ K } ≃ Q :=
    { toFun := Subtype.val
      invFun := fun ω => ⟨ω, hmemK ω⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hqcard : #K = Nat.card Q := by
    rw [Nat.card_congr eKQ.symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hqcard]

/-! ### Corollary R11 and Lemma Q2: Improved divisibility of `a 8` and `a 9` and reflection fixed edges -/

/-- Instance of Theorem R1(4) for `n = 9`: `16 * 9! ∣ a 9`. -/
theorem sixteen_mul_factorial_nine_dvd_a_nine : 16 * Nat.factorial 9 ∣ a 9 := by
  have h := two_pow_mul_factorial_dvd_sharp (n := 9) (by norm_num)
  have hclog : Nat.clog 2 9 = 4 := by decide
  have hfac9 : Nat.factorial 9 = 362880 := by decide
  rw [hclog] at h
  rw [hfac9] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

/-- Exact orbit-stabilizer decomposition of `a 8` across the five possible stabilizer orders
`16, 8, 4, 2, 1` (by Theorem R1, part 4). -/
theorem a_eight_eq_orbit_sum :
    a 8 = (16 * Nat.factorial 8) *
      (orbitsWithStabCard 8 16 + 2 * orbitsWithStabCard 8 8 +
        4 * orbitsWithStabCard 8 4 + 8 * orbitsWithStabCard 8 2 +
        16 * orbitsWithStabCard 8 1) := by
  classical
  let Q := MulAction.orbitRel.Quotient (B 8) (HamCycle 8)
  let st : Q → ℕ := fun ω => Nat.card (stabilizer (B 8) ω.out)
  have hX : a 8 = Fintype.card (HamCycle 8) := by
    rw [Fintype.card_coe]; rfl
  rw [hX, MulAction.card_eq_sum_card_group_div_card_stabilizer (B 8) (HamCycle 8)]
  have hB8 : Fintype.card (B 8) = (16 * Nat.factorial 8) * 16 := by
    rw [← Nat.card_eq_fintype_card, card_B 8]
    ring
  have hclog : Nat.clog 2 8 = 3 := by decide
  have hcases : ∀ ω : Q, st ω = 1 ∨ st ω = 2 ∨ st ω = 4 ∨ st ω = 8 ∨ st ω = 16 := by
    intro ω
    have hd : st ω ∣ 2 ^ 4 := by
      have h := card_stabilizer_dvd_sharp (n := 8) (by norm_num) ω.out
      rwa [hclog] at h
    obtain ⟨k, hk, hst⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases k with _ | _ | _ | _ | _ | k
    · left; simpa using hst
    · right; left; simpa using hst
    · right; right; left; simpa using hst
    · right; right; right; left; simpa using hst
    · right; right; right; right; simpa using hst
    · omega
  have hterm : ∀ ω : Q, Fintype.card (B 8) / Fintype.card (stabilizer (B 8) ω.out) =
      (16 * Nat.factorial 8) *
        ((if st ω = 16 then 1 else 0) + 2 * (if st ω = 8 then 1 else 0) +
          4 * (if st ω = 4 then 1 else 0) + 8 * (if st ω = 2 then 1 else 0) +
          16 * (if st ω = 1 then 1 else 0)) := by
    intro ω
    rw [hB8, ← Nat.card_eq_fintype_card]
    change ((16 * Nat.factorial 8) * 16) / st ω = _
    have hfac8 : Nat.factorial 8 = 40320 := by decide
    rcases hcases ω with h | h | h | h | h <;> { rw [h, hfac8]; norm_num }
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcnt : ∀ s : ℕ, (∑ ω : Q, if st ω = s then (1 : ℕ) else 0) = orbitsWithStabCard 8 s := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  rw [hcnt 16, hcnt 8, hcnt 4, hcnt 2, hcnt 1]

/-- Corollary R11(1) (conditional on R8 for `n = 8`): `32 * 8! = 1290240 ∣ a 8`. -/
theorem thirty_two_mul_factorial_eight_dvd_a_eight
    (h16 : orbitsWithStabCard 8 16 = 22122320) :
    32 * Nat.factorial 8 ∣ a 8 := by
  rw [a_eight_eq_orbit_sum, h16]
  refine ⟨11061160 + orbitsWithStabCard 8 8 + 2 * orbitsWithStabCard 8 4 +
    4 * orbitsWithStabCard 8 2 + 8 * orbitsWithStabCard 8 1, ?_⟩
  ring

/-- Corollary R11(1) residue form: `(a 8 / (16 * 8!)) % 4 = (2 * O_8(8)) % 4`. -/
theorem a_eight_div_sixteen_mul_factorial_eight_mod_four
    (h16 : orbitsWithStabCard 8 16 = 22122320) :
    (a 8 / (16 * Nat.factorial 8)) % 4 = (2 * orbitsWithStabCard 8 8) % 4 := by
  have hpos : 0 < 16 * Nat.factorial 8 := by positivity
  rw [a_eight_eq_orbit_sum, Nat.mul_div_right _ hpos, h16]
  omega

/-- Parity criterion on `Q_8`: `32 * 8! ∣ a 8` iff `O_16(8)` is even. -/
theorem thirty_two_mul_factorial_eight_dvd_a_eight_iff :
    32 * Nat.factorial 8 ∣ a 8 ↔ Even (orbitsWithStabCard 8 16) := by
  rw [a_eight_eq_orbit_sum, Nat.even_iff]
  have h32 : 32 * Nat.factorial 8 = (16 * Nat.factorial 8) * 2 := by ring
  have hpos : 0 < 16 * Nat.factorial 8 := by positivity
  rw [h32, Nat.mul_dvd_mul_iff_left hpos, Nat.dvd_iff_mod_eq_zero]
  generalize hx16 : orbitsWithStabCard 8 16 = x16
  omega

/-- Residue refinement on `Q_8` requiring only `4 ∣ O_16(8)`. -/
theorem a_eight_div_sixteen_mul_factorial_eight_mod_four_of_mod
    (h16 : 4 ∣ orbitsWithStabCard 8 16) :
    (a 8 / (16 * Nat.factorial 8)) % 4 = (2 * orbitsWithStabCard 8 8) % 4 := by
  have hpos : 0 < 16 * Nat.factorial 8 := by positivity
  rw [a_eight_eq_orbit_sum, Nat.mul_div_right _ hpos]
  obtain ⟨m, hm⟩ := h16
  rw [hm]
  generalize hx8 : orbitsWithStabCard 8 8 = x8 at ⊢
  omega

/-- Exact orbit-stabilizer decomposition of `a 9` across the six possible stabilizer orders
`32, 16, 8, 4, 2, 1` (by Theorem R1, part 4). -/
theorem a_nine_eq_orbit_sum :
    a 9 = (16 * Nat.factorial 9) *
      (orbitsWithStabCard 9 32 + 2 * orbitsWithStabCard 9 16 +
        4 * orbitsWithStabCard 9 8 + 8 * orbitsWithStabCard 9 4 +
        16 * orbitsWithStabCard 9 2 + 32 * orbitsWithStabCard 9 1) := by
  classical
  let Q := MulAction.orbitRel.Quotient (B 9) (HamCycle 9)
  let st : Q → ℕ := fun ω => Nat.card (stabilizer (B 9) ω.out)
  have hX : a 9 = Fintype.card (HamCycle 9) := by
    rw [Fintype.card_coe]; rfl
  rw [hX, MulAction.card_eq_sum_card_group_div_card_stabilizer (B 9) (HamCycle 9)]
  have hB9 : Fintype.card (B 9) = (16 * Nat.factorial 9) * 32 := by
    rw [← Nat.card_eq_fintype_card, card_B 9]
    ring
  have hclog : Nat.clog 2 9 = 4 := by decide
  have hcases : ∀ ω : Q, st ω = 1 ∨ st ω = 2 ∨ st ω = 4 ∨ st ω = 8 ∨ st ω = 16 ∨ st ω = 32 := by
    intro ω
    have hd : st ω ∣ 2 ^ 5 := by
      have h := card_stabilizer_dvd_sharp (n := 9) (by norm_num) ω.out
      rwa [hclog] at h
    obtain ⟨k, hk, hst⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases k with _ | _ | _ | _ | _ | _ | k
    · left; simpa using hst
    · right; left; simpa using hst
    · right; right; left; simpa using hst
    · right; right; right; left; simpa using hst
    · right; right; right; right; left; simpa using hst
    · right; right; right; right; right; simpa using hst
    · omega
  have hterm : ∀ ω : Q, Fintype.card (B 9) / Fintype.card (stabilizer (B 9) ω.out) =
      (16 * Nat.factorial 9) *
        ((if st ω = 32 then 1 else 0) + 2 * (if st ω = 16 then 1 else 0) +
          4 * (if st ω = 8 then 1 else 0) + 8 * (if st ω = 4 then 1 else 0) +
          16 * (if st ω = 2 then 1 else 0) + 32 * (if st ω = 1 then 0 else 0) +
          32 * (if st ω = 1 then 1 else 0)) := by
    intro ω
    rw [hB9, ← Nat.card_eq_fintype_card]
    change ((16 * Nat.factorial 9) * 32) / st ω = _
    have hfac9 : Nat.factorial 9 = 362880 := by decide
    rcases hcases ω with h | h | h | h | h | h <;> { rw [h, hfac9]; norm_num }
  have hterm' : ∀ ω : Q, Fintype.card (B 9) / Fintype.card (stabilizer (B 9) ω.out) =
      (16 * Nat.factorial 9) *
        ((if st ω = 32 then 1 else 0) + 2 * (if st ω = 16 then 1 else 0) +
          4 * (if st ω = 8 then 1 else 0) + 8 * (if st ω = 4 then 1 else 0) +
          16 * (if st ω = 2 then 1 else 0) + 32 * (if st ω = 1 then 1 else 0)) := by
    intro ω; simpa using hterm ω
  simp_rw [hterm', ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcnt : ∀ s : ℕ, (∑ ω : Q, if st ω = s then (1 : ℕ) else 0) = orbitsWithStabCard 9 s := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  rw [hcnt 32, hcnt 16, hcnt 8, hcnt 4, hcnt 2, hcnt 1]

/-- Corollary R11(2) (conditional on R8 for `n = 9`): `32 * 9! = 11612160 ∣ a 9`. -/
theorem thirty_two_mul_factorial_nine_dvd_a_nine
    (h32 : orbitsWithStabCard 9 32 = 36777920) :
    32 * Nat.factorial 9 ∣ a 9 := by
  rw [a_nine_eq_orbit_sum, h32]
  refine ⟨18388960 + orbitsWithStabCard 9 16 + 2 * orbitsWithStabCard 9 8 +
    4 * orbitsWithStabCard 9 4 + 8 * orbitsWithStabCard 9 2 + 16 * orbitsWithStabCard 9 1, ?_⟩
  ring

/-- Corollary R11(2) residue form: `(a 9 / (16 * 9!)) % 4 = (2 * O_16(9)) % 4`. -/
theorem a_nine_div_sixteen_mul_factorial_nine_mod_four
    (h32 : orbitsWithStabCard 9 32 = 36777920) :
    (a 9 / (16 * Nat.factorial 9)) % 4 = (2 * orbitsWithStabCard 9 16) % 4 := by
  have hpos : 0 < 16 * Nat.factorial 9 := by positivity
  rw [a_nine_eq_orbit_sum, Nat.mul_div_right _ hpos, h32]
  omega

/-- Parity criterion on `Q_9`: `32 * 9! ∣ a 9` iff `O_32(9)` is even. -/
theorem thirty_two_mul_factorial_nine_dvd_a_nine_iff :
    32 * Nat.factorial 9 ∣ a 9 ↔ Even (orbitsWithStabCard 9 32) := by
  rw [a_nine_eq_orbit_sum, Nat.even_iff]
  have h32 : 32 * Nat.factorial 9 = (16 * Nat.factorial 9) * 2 := by ring
  have hpos : 0 < 16 * Nat.factorial 9 := by positivity
  rw [h32, Nat.mul_dvd_mul_iff_left hpos, Nat.dvd_iff_mod_eq_zero]
  generalize hx32 : orbitsWithStabCard 9 32 = x32
  omega

/-- Residue refinement on `Q_9` requiring only `4 ∣ O_32(9)`. -/
theorem a_nine_div_sixteen_mul_factorial_nine_mod_four_of_mod
    (h32 : 4 ∣ orbitsWithStabCard 9 32) :
    (a 9 / (16 * Nat.factorial 9)) % 4 = (2 * orbitsWithStabCard 9 16) % 4 := by
  have hpos : 0 < 16 * Nat.factorial 9 := by positivity
  rw [a_nine_eq_orbit_sum, Nat.mul_div_right _ hpos]
  obtain ⟨m, hm⟩ := h32
  rw [hm]
  generalize hx16 : orbitsWithStabCard 9 16 = x16 at ⊢
  omega

/-- Lemma Q2 (fixed-edge count of a reflection): For `n ≥ 3`, every reflection
`g ∈ stabilizer (B n) (cyc c hc)` (`g ∉ R c hc`) fixes **exactly two** edges of the Hamiltonian
cycle `edgesOf c`. -/
theorem refl_fixed_edges_card_eq_two {n : ℕ} (hn : 3 ≤ n) (c : ZMod (2 ^ n) ≃ V n)
    (hc : IsHamSeq n c) (g : stabilizer (B n) (cyc c hc)) (hgR : g ∉ R c hc) :
    #((edgesOf c).filter fun e => Sym2.map (g.1.1 : Equiv.Perm (V n)) e = e) = 2 := by
  classical
  have h2ne0 : (2 : ZMod (2 ^ n)) ≠ 0 := by
    intro h0
    have hcast : ((2 : ℕ) : ZMod (2 ^ n)) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hcast
    have h8 : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
    omega
  have hg1 : g ≠ 1 := fun h1 => hgR (h1 ▸ (R c hc).one_mem)
  have hfree : ∀ x : V n, g.1.1 x ≠ x := stabilizer_acts_freely hn (cyc c hc) g hg1
  have hrefl : ∀ i, Φ c hc g (i + 1) = Φ c hc g i - 1 := by
    rcases Φ_step_const c hc (by omega) g with hpos | hneg
    · exfalso; exact hgR hpos
    · exact hneg
  have hform : ∀ z, Φ c hc g z = Φ c hc g 0 - z := fun z => by
    have := eq_of_steps (Φ c hc g) (-1) (fun j => by rw [hrefl j]; ring) z
    linear_combination this
  let s := (Φ c hc g 0).val
  let m := s / 2
  have hodd : s = 2 * m + 1 := by
    rcases (by omega : s = 2 * m ∨ s = 2 * m + 1) with hev | ho
    · exfalso
      have hs : Φ c hc g 0 = 2 * (m : ZMod (2 ^ n)) := by
        rw [← ZMod.natCast_zmod_val (Φ c hc g 0)]
        change (s : ZMod (2 ^ n)) = 2 * (m : ZMod (2 ^ n))
        rw [hev]; push_cast; ring
      have hfix_m : Φ c hc g (m : ZMod (2 ^ n)) = (m : ZMod (2 ^ n)) := by
        rw [hform]; linear_combination hs
      have hgc_m : g.1.1 (c (m : ZMod (2 ^ n))) = c (m : ZMod (2 ^ n)) := by
        have := congrArg c hfix_m
        simpa [Φ] using this
      exact hfree _ hgc_m
    · exact ho
  have hs_zmod : Φ c hc g 0 = 2 * (m : ZMod (2 ^ n)) + 1 := by
    rw [← ZMod.natCast_zmod_val (Φ c hc g 0)]
    change (s : ZMod (2 ^ n)) = 2 * (m : ZMod (2 ^ n)) + 1
    rw [hodd]; push_cast; ring
  have hm_lt : m < 2 ^ (n - 1) := by
    have hs_lt : s < 2 ^ n := (Φ c hc g 0).val_lt
    have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    omega
  let k₁ : ZMod (2 ^ n) := (m : ZMod (2 ^ n))
  let k₂ : ZMod (2 ^ n) := ((m + 2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
  have hk_ne : k₁ ≠ k₂ := by
    intro heq
    have hval := congrArg ZMod.val heq
    have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    have hv1 : k₁.val = m := ZMod.val_natCast_of_lt (by omega)
    have hv2 : k₂.val = m + 2 ^ (n - 1) := ZMod.val_natCast_of_lt (by omega)
    rw [hv1, hv2] at hval
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    omega
  let e₁ : Sym2 (V n) := s(c k₁, c (k₁ + 1))
  let e₂ : Sym2 (V n) := s(c k₂, c (k₂ + 1))
  have edge_inj : ∀ i j : ZMod (2 ^ n), s(c i, c (i + 1)) = s(c j, c (j + 1)) → i = j := by
    intro i j he
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact c.injective h1
    · exfalso
      have hi := c.injective h1
      have hj := c.injective h2
      rw [hi] at hj
      exact h2ne0 (by linear_combination hj)
  have he_ne : e₁ ≠ e₂ := fun h => hk_ne (edge_inj k₁ k₂ h)
  have hfilt_eq :
      ((edgesOf c).filter fun e => Sym2.map (g.1.1 : Equiv.Perm (V n)) e = e) = {e₁, e₂} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he_mem, he_fix⟩
      simp only [edgesOf, Finset.mem_image, Finset.mem_univ, true_and] at he_mem
      obtain ⟨k, rfl⟩ := he_mem
      have hgk : g.1.1 (c k) = c (Φ c hc g k) := (Φ_apply c hc g k).symm
      have hgk1 : g.1.1 (c (k + 1)) = c (Φ c hc g k - 1) := by
        rw [← Φ_apply c hc g (k + 1), hrefl k]
      change s(g.1.1 (c k), g.1.1 (c (k + 1))) = s(c k, c (k + 1)) at he_fix
      rw [hgk, hgk1] at he_fix
      have hfk : Φ c hc g k = k + 1 := by
        rcases Sym2.eq_iff.mp he_fix with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exfalso
          have a1 := c.injective h1
          have a2 := c.injective h2
          exact h2ne0 (by linear_combination a1 - a2)
        · exact c.injective h1
      rw [hform k, hs_zmod] at hfk
      have h2eq : (2 : ZMod (2 ^ n)) * (k - k₁) = 0 := by
        dsimp [k₁]
        linear_combination -hfk
      let d := k - k₁
      have hcast : ((2 * d.val : ℕ) : ZMod (2 ^ n)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact h2eq
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 * d.val) (2 ^ n)).mp hcast
      have hd_lt : d.val < 2 ^ n := d.val_lt
      have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      rcases q with _ | _ | q
      · left
        have hd0 : d = 0 := by
          rw [← ZMod.natCast_zmod_val d]
          have : d.val = 0 := by omega
          rw [this]; simp
        have hk_eq : k = k₁ := by
          dsimp [d] at hd0
          linear_combination hd0
        rw [hk_eq]
      · right
        have hd_half : d.val = 2 ^ (n - 1) := by omega
        have hd_eq : d = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by
          rw [← ZMod.natCast_zmod_val d, hd_half]
        have hk_eq : k = k₂ := by
          dsimp [d, k₁, k₂] at hd_eq ⊢
          push_cast at hd_eq ⊢
          linear_combination hd_eq
        rw [hk_eq]
      · exfalso; nlinarith
    · have hcheck : ∀ k : ZMod (2 ^ n), Φ c hc g k = k + 1 →
          s(c k, c (k + 1)) ∈ edgesOf c ∧
            Sym2.map (g.1.1 : Equiv.Perm (V n)) s(c k, c (k + 1)) = s(c k, c (k + 1)) := by
        intro k hfk
        refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, ?_⟩
        have hgk : g.1.1 (c k) = c (k + 1) := by rw [← Φ_apply c hc g k, hfk]
        have hgk1 : g.1.1 (c (k + 1)) = c k := by
          rw [← Φ_apply c hc g (k + 1), hrefl k, hfk]; ring_nf
        change s(g.1.1 (c k), g.1.1 (c (k + 1))) = s(c k, c (k + 1))
        rw [hgk, hgk1, Sym2.eq_swap]
      rintro (rfl | rfl)
      · apply hcheck k₁
        rw [hform, hs_zmod]; dsimp [k₁]; ring
      · apply hcheck k₂
        rw [hform, hs_zmod]
        dsimp [k₂]
        have h2pow_zero : ((2 : ZMod (2 ^ n)) * ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))) = 0 := by
          have : 2 * 2 ^ (n - 1) = 2 ^ n := by
            conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
          exact_mod_cast (by rw [this, ZMod.natCast_self] : ((2 * 2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) = 0)
        push_cast at h2pow_zero ⊢
        linear_combination -h2pow_zero
  rw [hfilt_eq, Finset.card_pair he_ne]

/-! ### Theorem R12(1)–(2): Directed and undirected Hamiltonian paths (`A091299`, `A284673`, `A006070`)
and universal `(1^+)^n(1^-)` coordinate-reflection bijection -/

/-- Canonical equivalence `ZMod N ≃ Fin N` via `.val`. -/
def zmodEquivFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun z := ⟨z.val, z.val_lt⟩
  invFun i := (i.val : ZMod N)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- A directed Hamiltonian path of `Q_n`: a bijection `p : Fin (2 ^ n) ≃ V n` in which
consecutive vertices `p k` and `p (k + 1)` (`k + 1 < 2 ^ n`) are adjacent in `cube n`. -/
def IsDirHamPath (n : ℕ) (p : Fin (2 ^ n) ≃ V n) : Prop :=
  ∀ k : ℕ, (hk : k + 1 < 2 ^ n) →
    (cube n).Adj (p ⟨k, Nat.lt_of_succ_lt hk⟩) (p ⟨k + 1, hk⟩)

/-- The finite set of directed Hamiltonian paths of `Q_n`. -/
def dirHamPaths (n : ℕ) : Finset (Fin (2 ^ n) ≃ V n) := by
  classical exact univ.filter (IsDirHamPath n)

/-- Number of directed Hamiltonian paths of `Q_n` (OEIS A091299 for `1 ≤ n`). -/
def dirPaths (n : ℕ) : ℕ := (dirHamPaths n).card

/-- Number of directed Hamiltonian paths of `Q_n` starting at `0 : V n`. -/
def dirPathsFromZero (n : ℕ) : ℕ := by
  classical exact #((dirHamPaths n).filter fun p => p 0 = 0)

/-- Last index `2 ^ n - 1` in `Fin (2 ^ n)`. -/
def lastFinTwoPow (n : ℕ) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1, Nat.sub_lt (by positivity) one_pos⟩

/-- Number of directed Hamiltonian paths of `Q_n` whose endpoints are not adjacent
(OEIS A006070 for `1 ≤ n`). -/
def nonCycleDirPaths (n : ℕ) : ℕ := by
  classical
  exact #((dirHamPaths n).filter fun p => ¬ (cube n).Adj (p (lastFinTwoPow n)) (p 0))

/-- Edge set of a vertex ordering `p : Fin (2 ^ n) ≃ V n` along consecutive path steps. -/
def pathEdgesOf {n : ℕ} (p : Fin (2 ^ n) ≃ V n) : Finset (Sym2 (V n)) := by
  classical
  exact (univ : Finset (Fin (2 ^ n - 1))).image fun i =>
    s(p ⟨i.val, by have := i.isLt; omega⟩, p ⟨i.val + 1, by have := i.isLt; omega⟩)

/-- Undirected Hamiltonian paths of `Q_n` as edge sets, and their count (OEIS A284673 for `1 ≤ n`). -/
def undirHamPaths (n : ℕ) : Finset (Finset (Sym2 (V n))) := by
  classical exact (dirHamPaths n).image pathEdgesOf

def undirPaths (n : ℕ) : ℕ := (undirHamPaths n).card

/-- Endpoint parity law: every directed Hamiltonian path of `Q_n` (`1 ≤ n`) flips vertex parity
between its start vertex `p 0` and its end vertex `p (lastFinTwoPow n)`. -/
theorem parityV_end_of_dirHamPath {n : ℕ} (hn : 1 ≤ n) {p : Fin (2 ^ n) ≃ V n}
    (hp : IsDirHamPath n p) :
    parityV (p (lastFinTwoPow n)) = parityV (p 0) + 1 := by
  have hstep : ∀ m : ℕ, (hm : m < 2 ^ n) →
      parityV (p ⟨m, hm⟩) = parityV (p 0) + (m : ZMod 2) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (2 ^ n)) = 0 := Fin.ext rfl
      rw [h0]; simp
    | succ m ih =>
      intro hm
      have hadj := hp m hm
      have hp_adj : parityV (p ⟨m + 1, hm⟩) = parityV (p ⟨m, Nat.lt_of_succ_lt hm⟩) + 1 :=
        parityV_of_adj hadj
      rw [hp_adj, ih (Nat.lt_of_succ_lt hm), Nat.cast_succ, add_assoc]
  rw [lastFinTwoPow, hstep (2 ^ n - 1) (Nat.sub_lt (by positivity) one_pos)]
  congr 1
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpos : 0 < 2 ^ (n - 1) := by positivity
  have hodd : (2 ^ n - 1) % 2 = 1 := by omega
  rw [← (ZMod.val_injective 2).eq_iff]
  have hv : ((2 ^ n - 1 : ℕ) : ZMod 2).val = (2 ^ n - 1) % 2 := ZMod.val_natCast _ _
  rw [hv, hodd]
  rfl

/-- Every directed Hamiltonian path of `Q_n` (`1 ≤ n`) starting at `0` ends at a vertex of odd
Hamming weight (`parityV = 1`). -/
theorem parityV_end_eq_one_of_start_zero {n : ℕ} (hn : 1 ≤ n) {p : Fin (2 ^ n) ≃ V n}
    (hp : IsDirHamPath n p) (hp0 : p 0 = 0) :
    parityV (p (lastFinTwoPow n)) = 1 := by
  have h0 : parityV (0 : V n) = 0 := by simp [parityV]
  rw [parityV_end_of_dirHamPath hn hp, hp0, h0, zero_add]

/-- Vertex-transitivity reduction: `dirPaths n = 2 ^ n * dirPathsFromZero n`
(`A091299(n) = 2^n * h_{0 → *}(Q_n)`). -/
theorem dirPaths_eq_two_pow_mul_from_zero (n : ℕ) :
    dirPaths n = 2 ^ n * dirPathsFromZero n := by
  classical
  let P0 := (dirHamPaths n).filter fun p => p 0 = 0
  have hbij : ((univ : Finset (V n)) ×ˢ P0).card = (dirHamPaths n).card := by
    refine Finset.card_bij (fun q _ => q.2.trans (affine q.1 1)) ?_ ?_ ?_
    · rintro ⟨v, p⟩ hq
      simp only [mem_product, mem_univ, true_and, P0, mem_filter, dirHamPaths] at hq ⊢
      intro k hk
      show (cube n).Adj (affine v 1 (p ⟨k, _⟩)) (affine v 1 (p ⟨k + 1, hk⟩))
      rw [adj_iff_of_mem_B ⟨v, 1, rfl⟩]
      exact hq.1 k hk
    · rintro ⟨v₁, p₁⟩ hq₁ ⟨v₂, p₂⟩ hq₂ heq
      simp only [mem_product, mem_univ, true_and, P0, mem_filter] at hq₁ hq₂
      have hv : v₁ = v₂ := by
        have h0 := Equiv.congr_fun heq 0
        change affine v₁ 1 (p₁ 0) = affine v₂ 1 (p₂ 0) at h0
        rw [hq₁.2, hq₂.2] at h0
        simpa [affine_apply] using h0
      subst hv
      refine Prod.ext rfl (Equiv.ext fun i => ?_)
      exact (affine v₁ 1).injective (Equiv.congr_fun heq i)
    · intro p hp
      simp only [dirHamPaths, mem_filter, mem_univ, true_and] at hp
      let v := p 0
      let p₀ := p.trans (affine v 1)
      refine ⟨(v, p₀), ?_, ?_⟩
      · simp only [mem_product, mem_univ, true_and, P0, mem_filter, dirHamPaths]
        refine ⟨fun k hk => ?_, ?_⟩
        · show (cube n).Adj (affine v 1 (p ⟨k, _⟩)) (affine v 1 (p ⟨k + 1, hk⟩))
          rw [adj_iff_of_mem_B ⟨v, 1, rfl⟩]
          exact hp k hk
        · show affine v 1 (p 0) = 0
          change v + v = 0
          exact add_self_V v
      · refine Equiv.ext fun i => ?_
        ext j
        show (v + (v + p i)) j = p i j
        have := congrFun (add_self_V v) j
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        linear_combination this
  have hP0 : P0.card = dirPathsFromZero n := rfl
  rw [dirPaths, ← hP0, ← hbij, card_product, card_univ, Fintype.card_pi]
  simp [ZMod.card]

/-- Reversal of a vertex ordering `Fin N ≃ α`. -/
def revFinEquiv {N : ℕ} {α : Type*} (p : Fin N ≃ α) : Fin N ≃ α :=
  (Fin.revPerm).trans p

theorem isDirHamPath_rev {n : ℕ} {p : Fin (2 ^ n) ≃ V n} (hp : IsDirHamPath n p) :
    IsDirHamPath n (revFinEquiv p) := by
  intro k hk
  dsimp [revFinEquiv]
  rw [Fin.revPerm_apply, Fin.revPerm_apply]
  let m := 2 ^ n - 1 - (k + 1)
  have hm1 : m + 1 < 2 ^ n := by omega
  have hr1 : Fin.rev (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (2 ^ n)) = ⟨m + 1, hm1⟩ := by
    ext; simp [Fin.rev]; omega
  have hr2 : Fin.rev (⟨k + 1, hk⟩ : Fin (2 ^ n)) = ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
    ext; simp [Fin.rev]; omega
  rw [hr1, hr2]
  exact (cube n).adj_symm (hp m hm1)

theorem pathEdgesOf_rev {n : ℕ} (p : Fin (2 ^ n) ≃ V n) :
    pathEdgesOf (revFinEquiv p) = pathEdgesOf p := by
  classical
  ext e
  simp only [pathEdgesOf, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    let j : Fin (2 ^ n - 1) := ⟨2 ^ n - 2 - i.val, by have := i.isLt; omega⟩
    refine ⟨j, ?_⟩
    dsimp [revFinEquiv, j]
    rw [Fin.revPerm_apply, Fin.revPerm_apply]
    have h1 : Fin.rev (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 ^ n)) =
        ⟨2 ^ n - 2 - i.val + 1, by have := i.isLt; omega⟩ := by
      ext; simp [Fin.rev]; have := i.isLt; omega
    have h2 : Fin.rev (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (2 ^ n)) =
        ⟨2 ^ n - 2 - i.val, by have := i.isLt; omega⟩ := by
      ext; simp [Fin.rev]; have := i.isLt; omega
    rw [h1, h2, Sym2.eq_swap]
  · rintro ⟨i, rfl⟩
    let j : Fin (2 ^ n - 1) := ⟨2 ^ n - 2 - i.val, by have := i.isLt; omega⟩
    refine ⟨j, ?_⟩
    dsimp [revFinEquiv, j]
    rw [Fin.revPerm_apply, Fin.revPerm_apply]
    have h1 : Fin.rev (⟨2 ^ n - 2 - i.val, by have := i.isLt; omega⟩ : Fin (2 ^ n)) =
        ⟨i.val + 1, by have := i.isLt; omega⟩ := by
      ext; simp [Fin.rev]; have := i.isLt; omega
    have h2 : Fin.rev (⟨2 ^ n - 2 - i.val + 1, by have := i.isLt; omega⟩ : Fin (2 ^ n)) =
        ⟨i.val, by have := i.isLt; omega⟩ := by
      ext; simp [Fin.rev]; have := i.isLt; omega
    rw [h1, h2, Sym2.eq_swap]

/-- Two bijections `p₁ p₂ : Fin (2 ^ n) ≃ V n` (`1 ≤ n`) have the same path edge set if and only if
`p₂ = p₁` or `p₂ = revFinEquiv p₁`. -/
theorem pathEdgesOf_eq_iff {n : ℕ} (hn : 1 ≤ n) (p₁ p₂ : Fin (2 ^ n) ≃ V n) :
    pathEdgesOf p₁ = pathEdgesOf p₂ ↔ p₂ = p₁ ∨ p₂ = revFinEquiv p₁ := by
  constructor
  · intro heq
    let N := 2 ^ n
    have hN : 2 ≤ N := by
      dsimp [N]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    let f : Fin N ≃ Fin N := p₂.trans p₁.symm
    have hpf : ∀ x : Fin N, p₁ (f x) = p₂ x := fun x => p₁.apply_symm_apply (p₂ x)
    have hmem1 : ∀ a b : Fin N, s(p₁ a, p₁ b) ∈ pathEdgesOf p₁ ↔
        a.val + 1 = b.val ∨ b.val + 1 = a.val := by
      classical
      intro a b
      simp only [pathEdgesOf, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have ha := congrArg Fin.val (p₁.injective h1)
          have hb := congrArg Fin.val (p₁.injective h2)
          dsimp at ha hb; omega
        · right
          have ha := congrArg Fin.val (p₁.injective h1)
          have hb := congrArg Fin.val (p₁.injective h2)
          dsimp at ha hb; omega
      · rintro (hab | hba)
        · refine ⟨⟨a.val, by have := b.isLt; omega⟩, ?_⟩
          have hb : (⟨a.val + 1, by have := b.isLt; omega⟩ : Fin (2 ^ n)) = b := Fin.ext hab
          rw [hb]
        · refine ⟨⟨b.val, by have := a.isLt; omega⟩, ?_⟩
          have ha : (⟨b.val + 1, by have := a.isLt; omega⟩ : Fin (2 ^ n)) = a := Fin.ext hba
          rw [ha, Sym2.eq_swap]
    let g : ℕ → ℤ := fun k =>
      if hk : k < N then ((f ⟨k, hk⟩).val : ℤ) else 0
    have hg_eq : ∀ k : ℕ, (hk : k < N) → g k = ((f ⟨k, hk⟩).val : ℤ) := by
      intro k hk; simp [g, hk]
    have hstep : ∀ k : ℕ, k + 1 < N → g (k + 1) - g k = 1 ∨ g (k + 1) - g k = -1 := by
      intro k hk
      rw [hg_eq (k + 1) hk, hg_eq k (Nat.lt_of_succ_lt hk)]
      have he : s(p₁ (f ⟨k, Nat.lt_of_succ_lt hk⟩), p₁ (f ⟨k + 1, hk⟩)) ∈ pathEdgesOf p₁ := by
        rw [hpf, hpf, heq]
        classical
        simp only [pathEdgesOf, mem_image, mem_univ, true_and]
        exact ⟨⟨k, by omega⟩, rfl⟩
      rcases (hmem1 _ _).mp he with h1 | h2
      · left; omega
      · right; omega
    have hconst : ∀ k : ℕ, k + 1 < N → g (k + 1) - g k = g 1 - g 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk0 : k + 1 < N := Nat.lt_of_succ_lt hk
        rw [← ih hk0]
        have h_no_sum : (g (k + 1 + 1) - g (k + 1)) + (g (k + 1) - g k) ≠ 0 := by
          intro hsum
          have hgk : g (k + 1 + 1) = g k := by linarith
          rw [hg_eq (k + 1 + 1) hk, hg_eq k (by omega)] at hgk
          have hv : (f ⟨k + 1 + 1, hk⟩).val = (f ⟨k, by omega⟩).val := Int.ofNat.inj hgk
          have hfeq := f.injective (Fin.ext hv)
          have hk_eq := congrArg Fin.val hfeq
          dsimp at hk_eq; omega
        rcases hstep (k + 1) hk with hA | hA <;> rcases hstep k hk0 with hB | hB
        · rw [hA, hB]
        · exact absurd (by linarith) h_no_sum
        · exact absurd (by linarith) h_no_sum
        · rw [hA, hB]
    have hlin : ∀ k : ℕ, k < N → g k = g 0 + (g 1 - g 0) * (k : ℤ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hc := hconst k hk
        have hi := ih (Nat.lt_of_succ_lt hk)
        push_cast
        linarith
    have h0_bounds : 0 ≤ g 0 ∧ g 0 < (N : ℤ) := by
      rw [hg_eq 0 (by omega)]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (f ⟨0, by omega⟩).isLt⟩
    have hlast_bounds : 0 ≤ g (N - 1) ∧ g (N - 1) < (N : ℤ) := by
      rw [hg_eq (N - 1) (by omega)]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (f ⟨N - 1, by omega⟩).isLt⟩
    have hlast_eq : g (N - 1) = g 0 + (g 1 - g 0) * ((N - 1 : ℕ) : ℤ) := hlin (N - 1) (by omega)
    have hN_cast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hstep0 : g 1 - g 0 = 1 ∨ g 1 - g 0 = -1 := hstep 0 hN
    rcases hstep0 with hpos | hneg
    · left
      have hg0 : g 0 = 0 := by
        rw [hpos, one_mul, hN_cast] at hlast_eq
        linarith
      refine Equiv.ext fun x => ?_
      rw [← hpf x]
      congr 1
      apply Fin.ext
      have hx := hlin x.val x.isLt
      rw [hpos, hg_eq x.val x.isLt, hg0] at hx
      have hfx : (f ⟨x.val, x.isLt⟩) = f x := rfl
      rw [hfx] at hx
      linarith
    · right
      have hg0 : g 0 = (N : ℤ) - 1 := by
        rw [hneg, hN_cast] at hlast_eq
        linarith
      refine Equiv.ext fun x => ?_
      rw [← hpf x]
      dsimp [revFinEquiv]
      rw [Fin.revPerm_apply]
      congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      have hx := hlin x.val x.isLt
      rw [hneg, hg_eq x.val x.isLt, hg0] at hx
      have hfx : (f ⟨x.val, x.isLt⟩) = f x := rfl
      rw [hfx] at hx
      have hx_lt : x.val < N := x.isLt
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact (pathEdgesOf_rev p₁).symm

/-- Exact factor-of-2 orientation relation (`1 ≤ n`):
`dirPaths n = 2 * undirPaths n` (`A091299(n) = 2 * A284673(n)`). -/
theorem dirPaths_eq_two_mul_undirPaths {n : ℕ} (hn : 1 ≤ n) :
    dirPaths n = 2 * undirPaths n := by
  classical
  have h2pow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hrev_ne : ∀ p : Fin (2 ^ n) ≃ V n, revFinEquiv p ≠ p := by
    intro p heq
    have h0 := Equiv.congr_fun heq ⟨0, by omega⟩
    dsimp [revFinEquiv] at h0
    rw [Fin.revPerm_apply] at h0
    have hfin := p.injective h0
    have hval := congrArg Fin.val hfin
    rw [Fin.val_rev] at hval
    dsimp at hval
    omega
  rw [dirPaths, undirPaths, undirHamPaths]
  have hcard : ∀ P ∈ (dirHamPaths n).image pathEdgesOf,
      #((dirHamPaths n).filter fun p => pathEdgesOf p = P) = 2 := by
    intro P hP
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hP
    simp only [dirHamPaths, mem_filter, mem_univ, true_and] at hp
    have hfilt : ((dirHamPaths n).filter fun q => pathEdgesOf q = pathEdgesOf p) =
        {p, revFinEquiv p} := by
      ext q
      simp only [mem_filter, dirHamPaths, mem_univ, true_and, mem_insert, mem_singleton]
      rw [@eq_comm _ (pathEdgesOf q) (pathEdgesOf p), pathEdgesOf_eq_iff hn p q]
      constructor
      · rintro ⟨_, hq⟩; exact hq
      · rintro (rfl | rfl)
        · exact ⟨hp, Or.inl rfl⟩
        · exact ⟨isDirHamPath_rev hp, Or.inr rfl⟩
    rw [hfilt, card_pair (hrev_ne p).symm]
  have hfib := card_eq_sum_card_image pathEdgesOf (dirHamPaths n)
  rw [hfib, sum_const_nat hcard, mul_comm]

/-- Explicit cyclic shift / reversal permutation `(i ↦ if rev then k - i else k + i)` on `ZMod N`. -/
def dihedralZMod (N : ℕ) (k : ZMod N) (rev : Bool) : Equiv.Perm (ZMod N) where
  toFun i := if rev then k - i else k + i
  invFun j := if rev then k - j else j - k
  left_inv i := by cases rev <;> simp
  right_inv j := by cases rev <;> simp

/-- For `2 ≤ n`, every undirected Hamiltonian cycle `C ∈ hamCycles n` corresponds to exactly
`2 ^ (n + 1)` cyclic sequences `c : ZMod (2 ^ n) ≃ V n` (`2 ^ n` starting vertices times `2`
orientations). -/
theorem card_isHamSeq_eq_two_pow_succ_mul_a {n : ℕ} (hn : 2 ≤ n) :
    haveI := Classical.decPred (IsHamSeq n)
    #((univ : Finset (ZMod (2 ^ n) ≃ V n)).filter (IsHamSeq n)) = 2 ^ (n + 1) * a n := by
  classical
  let S := (univ : Finset (ZMod (2 ^ n) ≃ V n)).filter (IsHamSeq n)
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2ne0 : (2 : ZMod (2 ^ n)) ≠ 0 := by
    intro h0
    have hc : ((2 : ℕ) : ZMod (2 ^ n)) = 0 := by exact_mod_cast h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 (2 ^ n)).mp hc)
    omega
  have hfib_card : ∀ C ∈ S.image edgesOf, #(S.filter fun c => edgesOf c = C) = 2 ^ (n + 1) := by
    intro C hC
    obtain ⟨c₀, hc₀_mem, rfl⟩ := mem_image.mp hC
    have hc₀ : IsHamSeq n c₀ := (mem_filter.mp hc₀_mem).2
    let mkSeq : ZMod (2 ^ n) × Bool → (ZMod (2 ^ n) ≃ V n) :=
      fun kb => (dihedralZMod (2 ^ n) kb.1 kb.2).trans c₀
    have hbij : (univ : Finset (ZMod (2 ^ n) × Bool)).card =
        #(S.filter fun c => edgesOf c = edgesOf c₀) := by
      refine Finset.card_bij (fun kb _ => mkSeq kb) ?_ ?_ ?_
      · rintro ⟨k, b⟩ _
        simp only [S, mem_filter, mem_univ, true_and]
        cases b
        · refine ⟨fun i => ?_, ?_⟩
          · show (cube n).Adj (c₀ (k + i)) (c₀ (k + (i + 1)))
            have : k + (i + 1) = (k + i) + 1 := by ring
            rw [this]; exact hc₀ (k + i)
          · ext e
            simp only [edgesOf, mem_image, mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              refine ⟨k + i, ?_⟩
              dsimp [mkSeq, dihedralZMod]
              have : k + (i + 1) = k + i + 1 := by ring
              rw [this]
            · rintro ⟨j, rfl⟩
              refine ⟨j - k, ?_⟩
              dsimp [mkSeq, dihedralZMod]
              have h1 : k + (j - k) = j := by ring
              have h2 : k + (j - k + 1) = j + 1 := by ring
              rw [h1, h2]
        · refine ⟨fun i => ?_, ?_⟩
          · show (cube n).Adj (c₀ (k - i)) (c₀ (k - (i + 1)))
            have : k - i = (k - (i + 1)) + 1 := by ring
            rw [this]
            exact (cube n).adj_symm (hc₀ (k - (i + 1)))
          · ext e
            simp only [edgesOf, mem_image, mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              refine ⟨k - (i + 1), ?_⟩
              dsimp [mkSeq, dihedralZMod]
              have : k - (i + 1) + 1 = k - i := by ring
              rw [this, Sym2.eq_swap]
            · rintro ⟨j, rfl⟩
              refine ⟨k - (j + 1), ?_⟩
              dsimp [mkSeq, dihedralZMod]
              have h1 : k - (k - (j + 1)) = j + 1 := by ring
              have h2 : k - (k - (j + 1) + 1) = j := by ring
              rw [h1, h2, Sym2.eq_swap]
      · rintro ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ heq
        have h0 := Equiv.congr_fun heq 0
        have h1 := Equiv.congr_fun heq 1
        cases b₁ <;> cases b₂ <;> dsimp [mkSeq, dihedralZMod] at h0 h1
        · have hk := c₀.injective h0; simp at hk; exact Prod.ext hk rfl
        · exfalso
          have hk0 := c₀.injective h0
          have hk1 := c₀.injective h1
          exact h2ne0 (by linear_combination hk1 - hk0)
        · exfalso
          have hk0 := c₀.injective h0
          have hk1 := c₀.injective h1
          exact h2ne0 (by linear_combination hk0 - hk1)
        · have hk := c₀.injective h0; simp at hk; exact Prod.ext hk rfl
      · intro c hc_mem
        simp only [S, mem_filter, mem_univ, true_and] at hc_mem
        let f : ZMod (2 ^ n) ≃ ZMod (2 ^ n) := c.trans c₀.symm
        have hcf : ∀ i, c₀ (f i) = c i := fun i => c₀.apply_symm_apply (c i)
        have hstep : ∀ i, f (i + 1) - f i = 1 ∨ f (i + 1) - f i = -1 := by
          intro i
          have he : s(c₀ (f i), c₀ (f (i + 1))) ∈ edgesOf c₀ := by
            rw [hcf, hcf, ← hc_mem.2]
            exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
          rcases (mem_edgesOf c₀ (f i) (f (i + 1))).mp he with hpos | hneg
          · left; linear_combination hpos
          · right; linear_combination -hneg
        have hconst := steps_const (by omega : 3 ≤ 2 ^ n) f f.injective hstep
        have hlin := eq_of_steps f (f 1 - f 0) hconst
        have hstep0 : f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 := by simpa using hstep 0
        rcases hstep0 with hp | hn_step
        · refine ⟨(f 0, false), mem_univ _, Equiv.ext fun i => ?_⟩
          dsimp [mkSeq, dihedralZMod]
          rw [← hcf i]
          congr 1
          have hi := hlin i
          rw [hp] at hi
          linear_combination -hi
        · refine ⟨(f 0, true), mem_univ _, Equiv.ext fun i => ?_⟩
          dsimp [mkSeq, dihedralZMod]
          rw [← hcf i]
          congr 1
          have hi := hlin i
          rw [hn_step] at hi
          linear_combination -hi
    rw [← hbij, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool, pow_succ]
  have hfib := card_eq_sum_card_image edgesOf S
  have himg : S.image edgesOf = hamCycles n := rfl
  rw [hfib, sum_const_nat hfib_card, himg, a, mul_comm]

/-- Bijection between directed Hamiltonian paths of `Q_n` with adjacent endpoints and cyclic
Hamiltonian sequences `IsHamSeq n`: for `2 ≤ n`,
`dirPaths n = nonCycleDirPaths n + 2 ^ (n + 1) * a n` (`A091299(n) = A006070(n) + 2^{n+1} a(n)`). -/
theorem dirPaths_eq_nonCycleDirPaths_add {n : ℕ} (hn : 2 ≤ n) :
    dirPaths n = nonCycleDirPaths n + 2 ^ (n + 1) * a n := by
  classical
  let AdjEnd : (Fin (2 ^ n) ≃ V n) → Prop :=
    fun p => (cube n).Adj (p (lastFinTwoPow n)) (p 0)
  have hsplit : (dirHamPaths n).card =
      #((dirHamPaths n).filter fun p => ¬ AdjEnd p) +
      #((dirHamPaths n).filter AdjEnd) := by
    rw [add_comm, card_filter_add_card_filter_not]
  rw [dirPaths, hsplit]
  congr 1
  have hbij : #((dirHamPaths n).filter AdjEnd) =
      #((univ : Finset (ZMod (2 ^ n) ≃ V n)).filter (IsHamSeq n)) := by
    refine Finset.card_bij (fun p _ => (zmodEquivFin (2 ^ n)).trans p) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, dirHamPaths, mem_univ, true_and, AdjEnd] at hp ⊢
      intro i
      dsimp [zmodEquivFin]
      have hi_lt : i.val < 2 ^ n := i.val_lt
      have h1lt : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
      by_cases hlast : i.val + 1 = 2 ^ n
      · have hi1 : i + 1 = 0 := by
          apply ZMod.val_injective (2 ^ n)
          rw [ZMod.val_zero, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt,
            hlast, Nat.mod_self]
        rw [hi1]
        have hfin_last : (⟨i.val, hi_lt⟩ : Fin (2 ^ n)) = lastFinTwoPow n := by
          ext; dsimp [lastFinTwoPow]; omega
        have hfin_zero : (⟨(0 : ZMod (2 ^ n)).val, (0 : ZMod (2 ^ n)).val_lt⟩ : Fin (2 ^ n)) = 0 :=
          Fin.ext ZMod.val_zero
        rw [hfin_last, hfin_zero]
        exact hp.2
      · have hi1_val : (i + 1).val = i.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt,
            Nat.mod_eq_of_lt (by omega)]
        have hfin1 : (⟨(i + 1).val, (i + 1).val_lt⟩ : Fin (2 ^ n)) =
            ⟨i.val + 1, by omega⟩ := Fin.ext hi1_val
        rw [hfin1]
        exact hp.1 i.val (by omega)
    · intro p₁ _ p₂ _ heq
      refine Equiv.ext fun k => ?_
      have hk := Equiv.congr_fun heq ((zmodEquivFin (2 ^ n)).symm k)
      simpa using hk
    · intro c hc_mem
      simp only [mem_filter, mem_univ, true_and] at hc_mem
      let p : Fin (2 ^ n) ≃ V n := (zmodEquivFin (2 ^ n)).symm.trans c
      refine ⟨p, ?_, ?_⟩
      · simp only [mem_filter, dirHamPaths, mem_univ, true_and, AdjEnd, p]
        refine ⟨fun k hk => ?_, ?_⟩
        · dsimp [zmodEquivFin]
          rw [Nat.cast_add, Nat.cast_one]
          exact hc_mem (k : ZMod (2 ^ n))
        · dsimp [zmodEquivFin, lastFinTwoPow]
          simp only [Nat.cast_zero]
          have hlast_add : (((2 ^ n - 1 : ℕ) : ZMod (2 ^ n))) + 1 = 0 := by
            have : (2 ^ n - 1) + 1 = 2 ^ n := by
              have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
              omega
            exact_mod_cast (by rw [this, ZMod.natCast_self] :
              (((2 ^ n - 1 + 1 : ℕ) : ZMod (2 ^ n))) = 0)
          rw [← hlast_add]
          exact hc_mem ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n))
      · refine Equiv.ext fun z => ?_
        dsimp [p]
        simp
  rw [hbij, card_isHamSeq_eq_two_pow_succ_mul_a hn]

/-- Total function returning the unique differing coordinate when `hammingDist x y = 1`
(and `0` otherwise, for `1 ≤ n`). -/
def firstDiffCoord {n : ℕ} (hn : 1 ≤ n) (x y : V n) : Fin n :=
  if h : (univ.filter fun i : Fin n => x i ≠ y i).Nonempty then h.choose else ⟨0, hn⟩

theorem firstDiffCoord_spec {n : ℕ} (hn : 1 ≤ n) {x y : V n} (hadj : (cube n).Adj x y) :
    (univ.filter fun i : Fin n => x i ≠ y i) = ({firstDiffCoord hn x y} : Finset (Fin n)) := by
  have h1 : #(univ.filter fun i : Fin n => x i ≠ y i) = 1 := hadj
  have hne : (univ.filter fun i : Fin n => x i ≠ y i).Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  rw [firstDiffCoord]
  have hdite : (if h : (univ.filter fun i : Fin n => x i ≠ y i).Nonempty then h.choose else ⟨0, hn⟩) =
      hne.choose := dite_eq_left_of_eq_true (eq_true hne)
  rw [hdite]
  have hchoose : hne.choose = a := mem_singleton.mp (ha ▸ hne.choose_spec)
  exact ha.trans (congrArg singleton hchoose.symm)

theorem firstDiffCoord_ne {n : ℕ} (hn : 1 ≤ n) {x y : V n} (hadj : (cube n).Adj x y) :
    x (firstDiffCoord hn x y) ≠ y (firstDiffCoord hn x y) := by
  have hm : firstDiffCoord hn x y ∈ univ.filter (fun i : Fin n => x i ≠ y i) := by
    rw [firstDiffCoord_spec hn hadj]; simp
  exact (mem_filter.mp hm).2

theorem eq_firstDiffCoord_of_ne {n : ℕ} (hn : 1 ≤ n) {x y : V n} (hadj : (cube n).Adj x y)
    {i : Fin n} (hi : x i ≠ y i) : i = firstDiffCoord hn x y := by
  have hm : i ∈ univ.filter (fun j : Fin n => x j ≠ y j) := mem_filter.mpr ⟨mem_univ i, hi⟩
  rwa [firstDiffCoord_spec hn hadj, mem_singleton] at hm

theorem firstDiffCoord_affine_zero {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) {x y : V n}
    (hadj : (cube n).Adj x y) :
    firstDiffCoord hn (affine 0 π x) (affine 0 π y) = π (firstDiffCoord hn x y) := by
  have hadj' : (cube n).Adj (affine 0 π x) (affine 0 π y) :=
    (adj_iff_of_mem_B ⟨0, π, rfl⟩ x y).mpr hadj
  symm
  apply eq_firstDiffCoord_of_ne hn hadj'
  simp only [affine_apply, Pi.add_apply, Pi.zero_apply, zero_add, comp_apply,
    Equiv.symm_apply_apply]
  exact firstDiffCoord_ne hn hadj

/-- Prefix divisibility for directed Hamiltonian paths: for `2 ≤ n`,
`n * (n - 1) ∣ dirPathsFromZero n` and `2 ^ n * (n * (n - 1)) ∣ dirPaths n`. -/
theorem mul_pred_dvd_dirPathsFromZero {n : ℕ} (hn : 2 ≤ n) :
    n * (n - 1) ∣ dirPathsFromZero n := by
  classical
  have hn1 : 1 ≤ n := by omega
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let P0 := (dirHamPaths n).filter fun p => p 0 = 0
  let f0 : Fin (2 ^ n) := ⟨0, by omega⟩
  let f1 : Fin (2 ^ n) := ⟨1, by omega⟩
  let f2 : Fin (2 ^ n) := ⟨2, by omega⟩
  let Pairs := (univ : Finset (Fin n × Fin n)).filter fun q => q.1 ≠ q.2
  let pref : (Fin (2 ^ n) ≃ V n) → Fin n × Fin n := fun p =>
    (firstDiffCoord hn1 (p f0) (p f1), firstDiffCoord hn1 (p f1) (p f2))
  have hpref_mem : ∀ p ∈ P0, pref p ∈ Pairs := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hpath : IsDirHamPath n p := (mem_filter.mp hp'.1).2
    have hadj0 : (cube n).Adj (p f0) (p f1) := hpath 0 (by omega)
    have hadj1 : (cube n).Adj (p f1) (p f2) := hpath 1 (by omega)
    simp only [Pairs, mem_filter, mem_univ, true_and, pref]
    intro heq
    let i₁ := firstDiffCoord hn1 (p f0) (p f1)
    change i₁ = firstDiffCoord hn1 (p f1) (p f2) at heq
    have h02_ne : p f0 ≠ p f2 := fun h => by
      have := congrArg Fin.val (p.injective h)
      dsimp [f0, f2] at this; omega
    apply h02_ne
    ext k
    by_cases hk : k = i₁
    · subst hk
      have h1diff : p f0 i₁ ≠ p f1 i₁ := firstDiffCoord_ne hn1 hadj0
      have h2diff : p f1 i₁ ≠ p f2 i₁ := heq ▸ firstDiffCoord_ne hn1 hadj1
      revert h1diff h2diff
      generalize p f0 i₁ = a; generalize p f1 i₁ = b; generalize p f2 i₁ = c
      revert a b c; decide
    · have h1eq : p f0 k = p f1 k := by
        by_contra hne
        exact hk (eq_firstDiffCoord_of_ne hn1 hadj0 hne)
      have h2eq : p f1 k = p f2 k := by
        by_contra hne
        exact hk ((eq_firstDiffCoord_of_ne hn1 hadj1 hne).trans heq.symm)
      exact h1eq.trans h2eq
  let a₀ : Fin n := ⟨0, by omega⟩
  let b₀ : Fin n := ⟨1, by omega⟩
  let q₀ : Fin n × Fin n := (a₀, b₀)
  let Fib₀ := P0.filter fun p => pref p = q₀
  have hfib_eq : ∀ q ∈ Pairs, #(P0.filter fun p => pref p = q) = #Fib₀ := by
    intro q hq
    have hq_ne : q.1 ≠ q.2 := (mem_filter.mp hq).2
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a₀ q.1
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ b₀) q.2
    let π : Equiv.Perm (Fin n) := σ₂ * σ₁
    have hπ_a₀ : π a₀ = q.1 := by
      dsimp [π, σ₂, σ₁]
      rw [Equiv.swap_apply_left]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro heq
        have hb : Equiv.swap a₀ q.1 b₀ = Equiv.swap a₀ q.1 a₀ := by
          rw [Equiv.swap_apply_left, ← heq]
        have hab := (Equiv.swap a₀ q.1).injective hb
        have := congrArg Fin.val hab; dsimp [a₀, b₀] at this; omega
      · exact hq_ne
    have hπ_b₀ : π b₀ = q.2 := by
      dsimp [π, σ₂]
      exact Equiv.swap_apply_left (σ₁ b₀) q.2
    symm
    refine Finset.card_bij (fun p _ => p.trans (affine 0 π)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP0, hp_pref⟩ := mem_filter.mp hp
      obtain ⟨hp_dir, hp0⟩ := mem_filter.mp hpP0
      have hpath : IsDirHamPath n p := (mem_filter.mp hp_dir).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun k hk => ?_⟩, ?_⟩, ?_⟩
      · show (cube n).Adj (affine 0 π (p ⟨k, _⟩)) (affine 0 π (p ⟨k + 1, hk⟩))
        rw [adj_iff_of_mem_B ⟨0, π, rfl⟩]
        exact hpath k hk
      · show affine 0 π (p 0) = 0
        rw [hp0]; simp [affine_apply]
      · change (firstDiffCoord hn1 (affine 0 π (p f0)) (affine 0 π (p f1)),
            firstDiffCoord hn1 (affine 0 π (p f1)) (affine 0 π (p f2))) = q
        rw [firstDiffCoord_affine_zero hn1 π (hpath 0 (by omega)),
          firstDiffCoord_affine_zero hn1 π (hpath 1 (by omega))]
        have hp1 : (pref p).1 = a₀ := congrArg Prod.fst hp_pref
        have hp2 : (pref p).2 = b₀ := congrArg Prod.snd hp_pref
        dsimp [pref] at hp1 hp2
        rw [hp1, hp2, hπ_a₀, hπ_b₀]
    · intro p₁ _ p₂ _ heq
      refine Equiv.ext fun k => ?_
      exact (affine 0 π).injective (Equiv.congr_fun heq k)
    · intro r hr
      obtain ⟨hrP0, hr_pref⟩ := mem_filter.mp hr
      obtain ⟨hr_dir, hr0⟩ := mem_filter.mp hrP0
      have hr_path : IsDirHamPath n r := (mem_filter.mp hr_dir).2
      let p_back : Fin (2 ^ n) ≃ V n := r.trans (affine 0 π⁻¹)
      refine ⟨p_back, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun k hk => ?_⟩, ?_⟩, ?_⟩
        · show (cube n).Adj (affine 0 π⁻¹ (r ⟨k, _⟩)) (affine 0 π⁻¹ (r ⟨k + 1, hk⟩))
          rw [adj_iff_of_mem_B ⟨0, π⁻¹, rfl⟩]
          exact hr_path k hk
        · show affine 0 π⁻¹ (r 0) = 0
          rw [hr0]; simp [affine_apply]
        · change (firstDiffCoord hn1 (affine 0 π⁻¹ (r f0)) (affine 0 π⁻¹ (r f1)),
              firstDiffCoord hn1 (affine 0 π⁻¹ (r f1)) (affine 0 π⁻¹ (r f2))) = q₀
          rw [firstDiffCoord_affine_zero hn1 π⁻¹ (hr_path 0 (by omega)),
            firstDiffCoord_affine_zero hn1 π⁻¹ (hr_path 1 (by omega))]
          have hr1 : (pref r).1 = q.1 := congrArg Prod.fst hr_pref
          have hr2 : (pref r).2 = q.2 := congrArg Prod.snd hr_pref
          dsimp [pref] at hr1 hr2
          rw [hr1, hr2, ← hπ_a₀, ← hπ_b₀]
          simp [q₀]
      · refine Equiv.ext fun k => ?_
        show affine 0 π (affine 0 π⁻¹ (r k)) = r k
        change (affine (0 : V n) π * affine 0 π⁻¹) (r k) = r k
        rw [affine_mul, mul_inv_cancel]
        simp [affine_zero_one]
  have hpart : P0.card = ∑ q ∈ Pairs, #(P0.filter fun p => pref p = q) :=
    card_eq_sum_card_fiberwise hpref_mem
  have hpairs_card : Pairs.card = n * (n - 1) := by
    have hcompl : (univ : Finset (Fin n × Fin n)).card =
        Pairs.card + ((univ : Finset (Fin n × Fin n)).filter fun q => ¬ (q.1 ≠ q.2)).card := by
      dsimp [Pairs]
      exact (card_filter_add_card_filter_not _).symm
    have hdiag : ((univ : Finset (Fin n × Fin n)).filter fun q => ¬ (q.1 ≠ q.2)).card = n := by
      have : ((univ : Finset (Fin n × Fin n)).filter fun q => ¬ (q.1 ≠ q.2)) =
          (univ : Finset (Fin n)).image (fun i => (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [this, card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_fin]
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at hcompl
    zify [hn1] at hcompl ⊢
    linarith
  have hsum : dirPathsFromZero n = Pairs.card * #Fib₀ := by
    change P0.card = _
    rw [hpart, sum_congr rfl hfib_eq, sum_const, smul_eq_mul]
  rw [hpairs_card] at hsum
  exact ⟨#Fib₀, hsum⟩

theorem two_pow_mul_pred_dvd_dirPaths {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n * (n * (n - 1)) ∣ dirPaths n := by
  rw [dirPaths_eq_two_pow_mul_from_zero]
  exact mul_dvd_mul_left (2 ^ n) (mul_pred_dvd_dirPathsFromZero hn)

/-! ### Theorem R12(3)–(4): Dihedral reflection dichotomy and universal non-self-duality -/

/-- Case II of the dihedral reflection dichotomy: if two involutions `s = affine t_s π_s` and
`h * s = affine t_h π_h * affine t_s π_s` share a common `(1-)` coordinate `i₀`, then `i₀` is a
`(1+)` fixed coordinate of `h` (`π_h i₀ = i₀` and `t_h i₀ = 0`). -/
theorem same_negFixedCoord_imp_posFixed_of_mul {n : ℕ}
    (t_h t_s : V n) (π_h π_s : Equiv.Perm (Fin n)) (i₀ : Fin n)
    (hs : i₀ ∈ negFixedCoords t_s π_s)
    (hhs : i₀ ∈ negFixedCoords (t_h + t_s ∘ π_h.symm) (π_h * π_s)) :
    π_h i₀ = i₀ ∧ t_h i₀ = 0 := by
  simp only [negFixedCoords, mem_filter, mem_univ, true_and] at hs hhs
  have hπh : π_h i₀ = i₀ := by
    have := hhs.1
    rwa [Equiv.Perm.mul_apply, hs.1] at this
  have hsymm : π_h.symm i₀ = i₀ := (Equiv.symm_apply_eq π_h).mpr hπh.symm
  refine ⟨hπh, ?_⟩
  have ht := hhs.2
  simp only [Pi.add_apply, comp_apply, hsymm, hs.2] at ht
  linear_combination ht

/-- Case I of the dihedral reflection dichotomy: if `orderOf π_h = 2 ^ a`, `π_s ^ 2 = 1`,
`(π_h * π_s) ^ 2 = 1`, `π_s i₀ = i₀`, `(π_h * π_s) i₁ = i₁`, and `i₀ ≠ i₁`, then `i₀` and `i₁`
lie in disjoint `⟨π_h⟩`-orbits (`i₁ ∉ MulAction.orbit (Subgroup.zpowers π_h) i₀`). -/
theorem disjoint_orbit_of_ne_fixed_dihedral {n a : ℕ}
    (π_h π_s : Equiv.Perm (Fin n)) (hord : orderOf π_h = 2 ^ a)
    (hs2 : π_s * π_s = 1) (hhs2 : (π_h * π_s) * (π_h * π_s) = 1)
    {i₀ i₁ : Fin n} (hi₀ : π_s i₀ = i₀) (hi₁ : (π_h * π_s) i₁ = i₁) (hne : i₀ ≠ i₁) :
    i₁ ∉ MulAction.orbit (Subgroup.zpowers π_h) i₀ := by
  rintro ⟨⟨_, ⟨k, rfl⟩⟩, hk_eq⟩
  change (π_h ^ k) i₀ = i₁ at hk_eq
  have hinv_s : π_s⁻¹ = π_s := inv_eq_iff_mul_eq_one.mpr hs2
  have hconj : π_s * π_h * π_s⁻¹ = π_h⁻¹ := by
    rw [hinv_s]
    apply mul_right_cancel (b := π_h * π_s)
    calc (π_s * π_h * π_s) * (π_h * π_s)
        = π_s * ((π_h * π_s) * (π_h * π_s)) := by group
      _ = π_s := by rw [hhs2, mul_one]
      _ = π_h⁻¹ * (π_h * π_s) := by group
  have hconj_zpow : ∀ m : ℤ, π_s * (π_h ^ m) * π_s⁻¹ = π_h ^ (-m) := by
    intro m
    let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) :=
      { toFun := fun w => π_s * w * π_s⁻¹
        map_one' := by group
        map_mul' := fun w₁ w₂ => by group }
    change φ (π_h ^ m) = π_h ^ (-m)
    rw [map_zpow]
    change (π_s * π_h * π_s⁻¹) ^ m = π_h ^ (-m)
    rw [hconj, inv_zpow, zpow_neg]
  have hs_act : π_s ((π_h ^ k) i₀) = (π_h ^ (-k)) i₀ := by
    have h1 := Equiv.Perm.congr_fun (hconj_zpow k) i₀
    simp only [Equiv.Perm.mul_apply, hinv_s, hi₀] at h1
    exact h1
  have hhs_act : (π_h * π_s) i₁ = (π_h ^ (1 - k)) i₀ := by
    rw [← hk_eq, Equiv.Perm.mul_apply, hs_act]
    change (π_h ^ (1 : ℤ) * π_h ^ (-k)) i₀ = (π_h ^ (1 - k)) i₀
    rw [← zpow_add, sub_eq_add_neg]
  rw [hi₁, ← hk_eq] at hhs_act
  have hodd_fix : (π_h ^ (2 * k - 1)) i₀ = i₀ := by
    have h := congrArg (π_h ^ (k - 1)) hhs_act
    change (π_h ^ (k - 1) * π_h ^ k) i₀ = (π_h ^ (k - 1) * π_h ^ (1 - k)) i₀ at h
    rw [← zpow_add, ← zpow_add] at h
    have hk1 : k - 1 + k = 2 * k - 1 := by ring
    have hk2 : k - 1 + (1 - k) = 0 := by ring
    rw [hk1, hk2, zpow_zero] at h
    exact h
  have hzpow_fix : ∀ (g : Equiv.Perm (Fin n)), g i₀ = i₀ → ∀ m : ℤ, (g ^ m) i₀ = i₀ := by
    intro g hg m
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hg]
    | pred m ih =>
      have hginv : g⁻¹ i₀ = i₀ := Equiv.Perm.inv_eq_iff_eq.mpr hg.symm
      rw [sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply,
        ih, hginv]
  have hfix1 : π_h i₀ = i₀ := by
    let u : ℕ := (2 * k - 1).natAbs
    have hu_odd : u % 2 = 1 := by dsimp [u]; omega
    have hu_fix : (π_h ^ u) i₀ = i₀ := by
      rcases Int.natAbs_eq (2 * k - 1) with hpos | hneg
      · have : (π_h ^ (u : ℤ)) i₀ = i₀ := by rwa [← hpos]
        simpa using this
      · have hneg' : (u : ℤ) = -(2 * k - 1) := by omega
        have : (π_h ^ (u : ℤ)) i₀ = i₀ := by
          rw [hneg', zpow_neg]
          exact Equiv.Perm.inv_eq_iff_eq.mpr hodd_fix.symm
        simpa using this
    rcases a with _ | a'
    · rw [pow_zero] at hord
      rw [orderOf_eq_one_iff.mp hord]; rfl
    · have hcop : Nat.Coprime u (2 ^ (a' + 1)) :=
        (Nat.coprime_pow_right_iff (by omega) u 2).mpr
          (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hu_odd))
      let x : ℤ := Nat.gcdA u (2 ^ (a' + 1))
      let y : ℤ := Nat.gcdB u (2 ^ (a' + 1))
      have hbez : (1 : ℤ) = (u : ℤ) * x + (2 ^ (a' + 1) : ℕ) * y := by
        have := Nat.gcd_eq_gcd_ab u (2 ^ (a' + 1))
        rwa [hcop.gcd_eq_one, Nat.cast_one] at this
      have hu_zpow : ((π_h ^ u) ^ x) i₀ = i₀ := hzpow_fix (π_h ^ u) hu_fix x
      have hord_pow : π_h ^ (2 ^ (a' + 1)) = 1 := hord ▸ pow_orderOf_eq_one π_h
      calc π_h i₀
          = (π_h ^ (1 : ℤ)) i₀ := by simp
        _ = (π_h ^ ((u : ℤ) * x + (2 ^ (a' + 1) : ℕ) * y)) i₀ := by rw [← hbez]
        _ = ((π_h ^ u) ^ x * (π_h ^ (2 ^ (a' + 1))) ^ y) i₀ := by
              rw [zpow_add, zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
        _ = ((π_h ^ u) ^ x) i₀ := by rw [hord_pow, one_zpow, mul_one]
        _ = i₀ := hu_zpow
  exact hne (hk_eq.symm.trans (hzpow_fix π_h hfix1 k)).symm

/-- Conjugating `affine t_s π_s` by `affine t_g π_g` in `Equiv.Perm (V n)` acts on
`negFixedCoords t_s π_s` by applying `π_g` to coordinates. -/
theorem negFixedCoords_conj_affine {n : ℕ} (t_g t_s : V n) (π_g π_s : Equiv.Perm (Fin n)) :
    ∀ t' π', affine t_g π_g * affine t_s π_s * (affine t_g π_g)⁻¹ = affine t' π' →
      negFixedCoords t' π' = (negFixedCoords t_s π_s).image π_g := by
  classical
  intro t' π' hconj
  have hginv : (affine t_g π_g)⁻¹ = affine (t_g ∘ π_g) π_g⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, affine_mul, mul_inv_cancel, ← affine_zero_one]
    congr 1
    ext i
    change t_g i + t_g (π_g (π_g.symm i)) = 0
    rw [Equiv.apply_symm_apply]
    exact congrFun (add_self_V t_g) i
  rw [hginv, affine_mul, affine_mul] at hconj
  obtain ⟨ht', hπ'⟩ := affine_injective hconj
  subst ht'; subst hπ'
  ext j
  simp only [negFixedCoords, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hfix_j, ht_j⟩
    refine ⟨π_g.symm j, ⟨?_, ?_⟩, Equiv.apply_symm_apply π_g j⟩
    · have : (π_g * π_s * π_g⁻¹) j = j := hfix_j
      have h1 := congrArg π_g.symm this
      simpa [Equiv.Perm.mul_apply] using h1
    · have hfix_symm : π_s (π_g.symm j) = π_g.symm j := by
        have h1 := congrArg π_g.symm hfix_j
        simpa [Equiv.Perm.mul_apply] using h1
      have hps_symm : π_s.symm (π_g.symm j) = π_g.symm j :=
        (Equiv.symm_apply_eq π_s).mpr hfix_symm.symm
      simp only [Pi.add_apply, comp_apply] at ht_j
      change (t_g j + t_s (π_g.symm j)) + t_g (π_g (π_s.symm (π_g.symm j))) = 1 at ht_j
      rw [hps_symm, Equiv.apply_symm_apply] at ht_j
      have hcancel : t_g j + t_g j = 0 := congrFun (add_self_V t_g) j
      linear_combination ht_j - hcancel
  · rintro ⟨i, ⟨hfix_i, ht_i⟩, rfl⟩
    have hps_symm : π_s.symm i = i := (Equiv.symm_apply_eq π_s).mpr hfix_i.symm
    refine ⟨?_, ?_⟩
    · simp [Equiv.Perm.mul_apply, hfix_i]
    · change (t_g (π_g i) + t_s (π_g.symm (π_g i))) +
        t_g (π_g (π_s.symm (π_g.symm (π_g i)))) = 1
      rw [Equiv.symm_apply_apply, hps_symm, ht_i]
      have hcancel : t_g (π_g i) + t_g (π_g i) = 0 := congrFun (add_self_V t_g) (π_g i)
      linear_combination hcancel

/-- Projection homomorphism `B n →* Equiv.Perm (Fin n)` mapping `affine t π ↦ π`. -/
def coordPermHom (n : ℕ) : B n →* Equiv.Perm (Fin n) where
  toFun g := by
    classical exact g.2.choose_spec.choose
  map_one' := by
    classical
    have hspec := (1 : B n).2.choose_spec.choose_spec
    change (1 : Equiv.Perm (V n)) = affine _ _ at hspec
    rw [← affine_zero_one] at hspec
    exact (affine_injective hspec.symm).2
  map_mul' g₁ g₂ := by
    classical
    have h1 := g₁.2.choose_spec.choose_spec
    have h2 := g₂.2.choose_spec.choose_spec
    have h12 := (g₁ * g₂).2.choose_spec.choose_spec
    change (g₁.1 * g₂.1 : Equiv.Perm (V n)) = affine _ _ at h12
    rw [h1, h2, affine_mul] at h12
    exact (affine_injective h12.symm).2

theorem coordPermHom_affine {n : ℕ} (t : V n) (π : Equiv.Perm (Fin n)) :
    coordPermHom n ⟨affine t π, t, π, rfl⟩ = π := by
  classical
  have hspec := (⟨affine t π, t, π, rfl⟩ : B n).2.choose_spec.choose_spec
  exact (affine_injective hspec.symm).2

/-- If `g ∈ normalizer_{B n}(⟨h⟩)` conjugates `s` to `h * s`, where `s` and `h * s` have unique
`(1-)` coordinates `i₀` and `i₁`, then the `⟨π_h⟩`-orbits of `i₀` and `i₁` have equal size. -/
theorem orbit_card_eq_of_conj_dihedral {n : ℕ}
    (t_h t_s : V n) (π_h π_s : Equiv.Perm (Fin n)) (i₀ i₁ : Fin n)
    (hs_uniq : negFixedCoords t_s π_s = {i₀})
    (hhs_uniq : negFixedCoords (t_h + t_s ∘ π_h.symm) (π_h * π_s) = {i₁})
    (g : B n)
    (hnorm : g ∈ Subgroup.normalizer
      (Subgroup.zpowers (⟨affine t_h π_h, t_h, π_h, rfl⟩ : B n) : Set (B n)))
    (hconj : g * ⟨affine t_s π_s, t_s, π_s, rfl⟩ * g⁻¹ =
      ⟨affine (t_h + t_s ∘ π_h.symm) (π_h * π_s), _, _, rfl⟩) :
    Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₀) =
      Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₁) := by
  classical
  obtain ⟨t_g, π_g, hgt⟩ := g.2
  have hg_eq : g = ⟨affine t_g π_g, t_g, π_g, rfl⟩ := Subtype.ext hgt
  have hconj_val : affine t_g π_g * affine t_s π_s * (affine t_g π_g)⁻¹ =
      affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) := by
    have := congrArg Subtype.val hconj
    simpa [hg_eq] using this
  have himg := negFixedCoords_conj_affine t_g t_s π_g π_s _ _ hconj_val
  rw [hs_uniq, hhs_uniq, image_singleton] at himg
  have hπg_i0 : π_g i₀ = i₁ := singleton_injective himg.symm
  let hB : B n := ⟨affine t_h π_h, t_h, π_h, rfl⟩
  have hπg_norm : ∀ k : ℤ, ∃ m : ℤ, π_g * (π_h ^ k) * π_g⁻¹ = π_h ^ m := by
    intro k
    have hmem : g * (hB ^ k) * g⁻¹ ∈ Subgroup.zpowers hB :=
      (Subgroup.mem_normalizer_iff.mp hnorm (hB ^ k)).mp ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    refine ⟨m, ?_⟩
    have hhom := congrArg (coordPermHom n) hm.symm
    simpa [hg_eq, hB, map_mul, map_inv, map_zpow, coordPermHom_affine] using hhom
  have hπginv_norm : ∀ k : ℤ, ∃ m : ℤ, π_g⁻¹ * (π_h ^ k) * π_g = π_h ^ m := by
    intro k
    have hnorm_inv := (Subgroup.normalizer (Subgroup.zpowers hB : Set (B n))).inv_mem hnorm
    have hmem : g⁻¹ * (hB ^ k) * g ∈ Subgroup.zpowers hB := by
      have := (Subgroup.mem_normalizer_iff.mp hnorm_inv (hB ^ k)).mp ⟨k, rfl⟩
      simpa using this
    obtain ⟨m, hm⟩ := hmem
    refine ⟨m, ?_⟩
    have hhom := congrArg (coordPermHom n) hm.symm
    simpa [hg_eq, hB, map_mul, map_inv, map_zpow, coordPermHom_affine] using hhom
  refine Nat.card_congr
    { toFun := fun x => ⟨π_g x.1, by
        obtain ⟨⟨_, ⟨k, rfl⟩⟩, hx_eq⟩ := x.2
        change (π_h ^ k) i₀ = x.1 at hx_eq
        obtain ⟨m, hm⟩ := hπg_norm k
        refine ⟨⟨π_h ^ m, ⟨m, rfl⟩⟩, ?_⟩
        change (π_h ^ m) i₁ = π_g x.1
        rw [← hx_eq, ← hπg_i0, ← hm]
        simp [Equiv.Perm.mul_apply]⟩
      invFun := fun y => ⟨π_g⁻¹ y.1, by
        obtain ⟨⟨_, ⟨k, rfl⟩⟩, hy_eq⟩ := y.2
        change (π_h ^ k) i₁ = y.1 at hy_eq
        obtain ⟨m, hm⟩ := hπginv_norm k
        refine ⟨⟨π_h ^ m, ⟨m, rfl⟩⟩, ?_⟩
        change (π_h ^ m) i₀ = π_g⁻¹ y.1
        rw [← hy_eq, ← hπg_i0, ← hm]
        simp [Equiv.Perm.mul_apply]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }

/-- Universal non-self-duality for maximal dihedral reflection pairs in non-power-of-`2`
dimensions: if `2 ^ (r - 1) < n ∧ n < 2 ^ r` (`1 ≤ r`), `orderOf π_h = 2 ^ a`, `s = affine t_s π_s`
and `h * s = affine t_h π_h * affine t_s π_s` are involutions with unique `(1-)` coordinates `i₀`
and `i₁`, and either `i₀` or `i₁` lies in a `⟨π_h⟩`-orbit of cardinality `2 ^ (r - 1)`, then no
`g ∈ normalizer_{B n}(⟨h⟩)` conjugates `s` to `h * s`. -/
theorem non_self_dual_maximal_dihedral {n r a : ℕ}
    (hr : 1 ≤ r) (hn_lo : 2 ^ (r - 1) < n) (hn_hi : n < 2 ^ r)
    (t_h t_s : V n) (π_h π_s : Equiv.Perm (Fin n)) (hord : orderOf π_h = 2 ^ a)
    (hs2 : affine t_s π_s * affine t_s π_s = 1)
    (hhs2 : affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) *
      affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) = 1)
    (i₀ i₁ : Fin n)
    (hs_uniq : negFixedCoords t_s π_s = {i₀})
    (hhs_uniq : negFixedCoords (t_h + t_s ∘ π_h.symm) (π_h * π_s) = {i₁})
    (horb_max : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₀) = 2 ^ (r - 1) ∨
      Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₁) = 2 ^ (r - 1))
    (g : B n)
    (hnorm : g ∈ Subgroup.normalizer
      (Subgroup.zpowers (⟨affine t_h π_h, t_h, π_h, rfl⟩ : B n) : Set (B n))) :
    g * ⟨affine t_s π_s, t_s, π_s, rfl⟩ * g⁻¹ ≠
      ⟨affine (t_h + t_s ∘ π_h.symm) (π_h * π_s), _, _, rfl⟩ := by
  classical
  intro hconj
  have hcard_eq := orbit_card_eq_of_conj_dihedral t_h t_s π_h π_s i₀ i₁
    hs_uniq hhs_uniq g hnorm hconj
  have hc0 : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₀) = 2 ^ (r - 1) := by
    rcases horb_max with h0 | h1
    · exact h0
    · exact hcard_eq.trans h1
  have hc1 : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₁) = 2 ^ (r - 1) :=
    hcard_eq.symm.trans hc0
  have hi₀_mem : i₀ ∈ negFixedCoords t_s π_s := by rw [hs_uniq]; simp
  have hi₁_mem : i₁ ∈ negFixedCoords (t_h + t_s ∘ π_h.symm) (π_h * π_s) := by rw [hhs_uniq]; simp
  have hi₀_fix : π_s i₀ = i₀ := (mem_filter.mp hi₀_mem).2.1
  have hi₁_fix : (π_h * π_s) i₁ = i₁ := (mem_filter.mp hi₁_mem).2.1
  have h2pow_eq : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    omega
  have hr2 : 2 ≤ 2 ^ (r - 1) := by omega
  have hne : i₀ ≠ i₁ := by
    intro heq
    subst heq
    have hπh_fix : π_h i₀ = i₀ := by
      have h := hi₁_fix
      rwa [Equiv.Perm.mul_apply, hi₀_fix] at h
    have hzpow_fix : ∀ m : ℤ, (π_h ^ m) i₀ = i₀ := by
      intro m
      induction m using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hπh_fix]
      | pred m ih =>
        have hinv : π_h⁻¹ i₀ = i₀ := Equiv.Perm.inv_eq_iff_eq.mpr hπh_fix.symm
        rw [sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply,
          ih, hinv]
    have horb_sub : ∀ x : MulAction.orbit (Subgroup.zpowers π_h) i₀, x.1 = i₀ := by
      rintro ⟨x, ⟨_, ⟨m, rfl⟩⟩, hx_eq⟩
      change (π_h ^ m) i₀ = x at hx_eq
      exact hx_eq.symm.trans (hzpow_fix m)
    have : Unique (MulAction.orbit (Subgroup.zpowers π_h) i₀) :=
      { default := ⟨i₀, MulAction.mem_orbit_self i₀⟩
        uniq := fun a => Subtype.ext (horb_sub a) }
    have h1 : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₀) = 1 := Nat.card_unique
    omega
  have hπs2 : π_s * π_s = 1 := ((affine_mul_self_eq_one_iff t_s π_s).mp hs2).2
  have hπhs2 : (π_h * π_s) * (π_h * π_s) = 1 :=
    ((affine_mul_self_eq_one_iff _ (π_h * π_s)).mp hhs2).2
  let S₀ : Finset (Fin n) := univ.filter fun x => x ∈ MulAction.orbit (Subgroup.zpowers π_h) i₀
  let S₁ : Finset (Fin n) := univ.filter fun x => x ∈ MulAction.orbit (Subgroup.zpowers π_h) i₁
  have hS0_card : #S₀ = 2 ^ (r - 1) := by
    have e0 : {x // x ∈ S₀} ≃ MulAction.orbit (Subgroup.zpowers π_h) i₀ :=
      { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hc0, ← Nat.card_congr e0, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hS1_card : #S₁ = 2 ^ (r - 1) := by
    have e1 : {x // x ∈ S₁} ≃ MulAction.orbit (Subgroup.zpowers π_h) i₁ :=
      { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hc1, ← Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hdisj : Disjoint S₀ S₁ := by
    rw [disjoint_filter]
    intro x _ hx0 hx1
    obtain ⟨g0, rfl⟩ := hx0
    obtain ⟨g1, hg1⟩ := hx1
    have hi1_in : i₁ ∈ MulAction.orbit (Subgroup.zpowers π_h) i₀ :=
      ⟨g1⁻¹ * g0, by simp [mul_smul, ← hg1]⟩
    exact disjoint_orbit_of_ne_fixed_dihedral π_h π_s hord hπs2 hπhs2 hi₀_fix hi₁_fix hne hi1_in
  have hunion_le : #(S₀ ∪ S₁) ≤ n := by
    calc #(S₀ ∪ S₁) ≤ #(univ : Finset (Fin n)) := card_le_univ _
      _ = n := card_fin n
  rw [card_union_of_disjoint hdisj, hS0_card, hS1_card] at hunion_le
  omega

theorem zmodEquivFin_natCast {N : ℕ} [NeZero N] {m : ℕ} (hm : m < N) :
    zmodEquivFin N (m : ZMod N) = ⟨m, hm⟩ :=
  Fin.ext (ZMod.val_natCast_of_lt hm)

theorem edgesOf_dihedralZMod {n : ℕ} (c₀ : ZMod (2 ^ n) ≃ V n) (k : ZMod (2 ^ n)) (b : Bool) :
    edgesOf ((dihedralZMod (2 ^ n) k b).trans c₀) = edgesOf c₀ := by
  classical
  cases b
  · ext e
    simp only [edgesOf, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨k + i, ?_⟩
      dsimp [dihedralZMod]
      have : k + (i + 1) = k + i + 1 := by ring
      rw [this]
    · rintro ⟨j, rfl⟩
      refine ⟨j - k, ?_⟩
      dsimp [dihedralZMod]
      have h1 : k + (j - k) = j := by ring
      have h2 : k + (j - k + 1) = j + 1 := by ring
      rw [h1, h2]
  · ext e
    simp only [edgesOf, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨k - (i + 1), ?_⟩
      dsimp [dihedralZMod]
      have : k - (i + 1) + 1 = k - i := by ring
      rw [this, Sym2.eq_swap]
    · rintro ⟨j, rfl⟩
      refine ⟨k - (j + 1), ?_⟩
      dsimp [dihedralZMod]
      have h1 : k - (k - (j + 1)) = j + 1 := by ring
      have h2 : k - (k - (j + 1) + 1) = j := by ring
      rw [h1, h2, Sym2.eq_swap]

theorem isHamSeq_dihedralZMod_false {n : ℕ} {c₀ : ZMod (2 ^ n) ≃ V n} (hc₀ : IsHamSeq n c₀)
    (k : ZMod (2 ^ n)) : IsHamSeq n ((dihedralZMod (2 ^ n) k false).trans c₀) := by
  intro i
  show (cube n).Adj (c₀ (k + i)) (c₀ (k + (i + 1)))
  have : k + (i + 1) = (k + i) + 1 := by ring
  rw [this]; exact hc₀ (k + i)

/-- Canonical `(1^+)^n(1^-)` coordinate reflection on `Q_{n+1}`, flipping coordinate `0`. -/
def reflZero (n : ℕ) : Equiv.Perm (V (n + 1)) :=
  affine (Pi.single 0 1) 1

theorem reflZero_cons {n : ℕ} (b : ZMod 2) (x : V n) :
    reflZero n (Fin.cons b x) = Fin.cons (1 + b) x := by
  ext i
  have h1 : reflZero n (Fin.cons b x) i =
      (Pi.single (0 : Fin (n + 1)) (1 : ZMod 2) : V (n + 1)) i + (Fin.cons b x : V (n + 1)) i := rfl
  rw [h1]
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

theorem val_neg_one_sub {N : ℕ} [NeZero N] (k : ZMod N) :
    (-1 - k).val = N - 1 - k.val := by
  have hk_lt : k.val < N := k.val_lt
  have hsub_lt : N - 1 - k.val < N := by omega
  have heq : ((N - 1 - k.val : ℕ) : ZMod N) = -1 - k := by
    apply add_right_cancel (b := 1 + k)
    calc ((N - 1 - k.val : ℕ) : ZMod N) + (1 + k)
        = ((N - 1 - k.val : ℕ) : ZMod N) + 1 + (k.val : ZMod N) := by
            rw [ZMod.natCast_zmod_val]; ring
      _ = ((N - 1 - k.val + 1 + k.val : ℕ) : ZMod N) := by push_cast; ring
      _ = ((N : ℕ) : ZMod N) := by congr 1; omega
      _ = 0 := ZMod.natCast_self N
      _ = (-1 - k) + (1 + k) := by ring
  rw [← heq, ZMod.val_natCast_of_lt hsub_lt]

theorem reflZero_doubleHamSeq {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) (k : ZMod (2 ^ (n + 1))) :
    reflZero n (doubleHamSeq c k) = doubleHamSeq c (-1 - k) := by
  have hk_lt : k.val < 2 ^ (n + 1) := k.val_lt
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have hv := val_neg_one_sub k
  by_cases hk : k.val < 2 ^ n
  · have hnot : ¬ ((-1 - k).val < 2 ^ n) := by omega
    have hback : 2 ^ (n + 1) - 1 - (-1 - k).val = k.val := by omega
    simp only [doubleHamSeq, Equiv.coe_fn_mk, hk, hnot, ↓reduceIte, reflZero_cons, add_zero, hback]
  · have hlt : 2 ^ (n + 1) - 1 - k.val < 2 ^ n := by omega
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [doubleHamSeq, Equiv.coe_fn_mk, hk, hv, hlt, ↓reduceIte, reflZero_cons, h11]

theorem doubleDirHamPath_isHamSeq {n : ℕ} {p : Fin (2 ^ n) ≃ V n} (hp : IsDirHamPath n p) :
    IsHamSeq (n + 1) (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p)) := by
  let c := (zmodEquivFin (2 ^ n)).trans p
  intro k
  show hammingDist (doubleHamSeq c k) (doubleHamSeq c (k + 1)) = 1
  have hk_lt : k.val < 2 ^ (n + 1) := k.val_lt
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  by_cases hlast : k.val + 1 = 2 ^ (n + 1)
  · have hk1 : k + 1 = 0 := by
      apply ZMod.val_injective (2 ^ (n + 1))
      rw [ZMod.val_zero, ZMod.val_add, ZMod.val_one_eq_one_mod]
      have h1lt : 1 < 2 ^ (n + 1) := by omega
      rw [Nat.mod_eq_of_lt h1lt, hlast, Nat.mod_self]
    rw [hk1]
    have hnot : ¬ (k.val < 2 ^ n) := by omega
    have h0lt : 0 < 2 ^ n := by positivity
    simp only [doubleHamSeq, Equiv.coe_fn_mk, hnot, ↓reduceIte, ZMod.val_zero, h0lt]
    have hsub0 : 2 ^ (n + 1) - 1 - k.val = 0 := by omega
    rw [hsub0, hammingDist_cons]
    simp [hammingDist_self]
  · have hk1_val : (k + 1).val = k.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
      have h1lt : 1 < 2 ^ (n + 1) := by omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : k.val + 1 < 2 ^ n
    · have h0 : k.val < 2 ^ n := by omega
      simp only [doubleHamSeq, Equiv.coe_fn_mk, hk1_val, h0, h1, ↓reduceIte,
        hammingDist_cons, ne_self_iff_false, zero_add]
      change hammingDist (p (zmodEquivFin (2 ^ n) (k.val : ZMod (2 ^ n))))
        (p (zmodEquivFin (2 ^ n) ((k.val + 1 : ℕ) : ZMod (2 ^ n)))) = 1
      rw [zmodEquivFin_natCast h0, zmodEquivFin_natCast h1]
      exact hp k.val h1
    · by_cases hmid : k.val = 2 ^ n - 1
      · have h0 : k.val < 2 ^ n := by omega
        have hnot1 : ¬ (k.val + 1 < 2 ^ n) := by omega
        simp only [doubleHamSeq, Equiv.coe_fn_mk, hk1_val, h0, hnot1, ↓reduceIte,
          hammingDist_cons]
        have hsub : 2 ^ (n + 1) - 1 - (k.val + 1) = k.val := by omega
        rw [hsub]
        simp [zero_ne_one, hammingDist_self]
      · have hnot0 : ¬ (k.val < 2 ^ n) := by omega
        have hnot1 : ¬ (k.val + 1 < 2 ^ n) := by omega
        simp only [doubleHamSeq, Equiv.coe_fn_mk, hk1_val, hnot0, hnot1, ↓reduceIte,
          hammingDist_cons, ne_self_iff_false, zero_add]
        let m := 2 ^ (n + 1) - 1 - (k.val + 1)
        have hm1 : m + 1 < 2 ^ n := by omega
        have hsub_eq : 2 ^ (n + 1) - 1 - k.val = m + 1 := by omega
        rw [hsub_eq, hammingDist_comm]
        change hammingDist (p (zmodEquivFin (2 ^ n) (m : ZMod (2 ^ n))))
          (p (zmodEquivFin (2 ^ n) ((m + 1 : ℕ) : ZMod (2 ^ n)))) = 1
        rw [zmodEquivFin_natCast (Nat.lt_of_succ_lt hm1), zmodEquivFin_natCast hm1]
        exact hp m hm1

/-- Embedded zero-facet vertex `(0, x) ∈ V (n + 1)` for `x ∈ V n`. -/
def consZero {n : ℕ} (x : V n) : V (n + 1) :=
  Fin.cons 0 x

theorem consZero_injective (n : ℕ) : Injective (@consZero n) :=
  fun u v huv => by
    have := congrArg Fin.tail huv
    simpa [consZero, Fin.tail_cons] using this

/-- Projection of an edge set on `Q_{n+1}` to its `x_0 = 0` facet on `Q_n`. -/
def zeroFacetEdges {n : ℕ} (C : Finset (Sym2 (V (n + 1)))) : Finset (Sym2 (V n)) := by
  classical exact univ.filter fun e => Sym2.map consZero e ∈ C

theorem zeroFacetEdges_doubleHamSeq {n : ℕ} (hn : 1 ≤ n) (p : Fin (2 ^ n) ≃ V n) :
    zeroFacetEdges (edgesOf (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p))) = pathEdgesOf p := by
  classical
  let c := (zmodEquivFin (2 ^ n)).trans p
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have h1lt : 1 < 2 ^ (n + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  ext e
  simp only [zeroFacetEdges, mem_filter, mem_univ, true_and, edgesOf, pathEdgesOf, mem_image]
  constructor
  · rintro ⟨k, hk_eq⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change s(doubleHamSeq c k, doubleHamSeq c (k + 1)) = s(consZero x, consZero y) at hk_eq
      have h0_k : (doubleHamSeq c k) 0 = 0 := by
        rcases Sym2.eq_iff.mp hk_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          { have := congrFun h1 0; simpa [consZero] using this }
      have h0_k1 : (doubleHamSeq c (k + 1)) 0 = 0 := by
        rcases Sym2.eq_iff.mp hk_eq with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;>
          { have := congrFun h2' 0; simpa [consZero] using this }
      have hk_lt : k.val < 2 ^ n := by
        by_contra hge
        simp [doubleHamSeq, hge] at h0_k
      have hk1_lt : (k + 1).val < 2 ^ n := by
        by_contra hge
        simp [doubleHamSeq, hge] at h0_k1
      have hk_lt2 : k.val < 2 ^ (n + 1) := k.val_lt
      have hk_not_last : k.val + 1 < 2 ^ (n + 1) := by omega
      have hk1_val : (k + 1).val = k.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt hk_not_last]
      have hk_bound : k.val < 2 ^ n - 1 := by omega
      refine ⟨⟨k.val, hk_bound⟩, ?_⟩
      have hk1_lt' : k.val + 1 < 2 ^ n := by omega
      simp only [doubleHamSeq, Equiv.coe_fn_mk, hk_lt, hk1_val, hk1_lt', ↓reduceIte] at hk_eq
      change Sym2.map consZero s(c (k.val : ZMod (2 ^ n)), c ((k.val + 1 : ℕ) : ZMod (2 ^ n))) =
        Sym2.map consZero s(x, y) at hk_eq
      have hsym_inj := (Sym2.map.injective (consZero_injective n)) hk_eq
      dsimp [c] at hsym_inj
      rwa [zmodEquivFin_natCast hk_lt, zmodEquivFin_natCast hk1_lt'] at hsym_inj
  · rintro ⟨i, rfl⟩
    have hi_lt : i.val < 2 ^ n - 1 := i.isLt
    have hpos : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    let k : ZMod (2 ^ (n + 1)) := (i.val : ZMod (2 ^ (n + 1)))
    have hk_val : k.val = i.val := ZMod.val_natCast_of_lt (by omega)
    have hk1_val : (k + 1).val = i.val + 1 := by
      rw [ZMod.val_add, hk_val, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨k, ?_⟩
    have h0 : i.val < 2 ^ n := by omega
    have h1 : i.val + 1 < 2 ^ n := by omega
    simp only [doubleHamSeq, Equiv.coe_fn_mk, hk_val, hk1_val, h0, h1, ↓reduceIte]
    change s(consZero (p (zmodEquivFin (2 ^ n) (i.val : ZMod (2 ^ n)))),
        consZero (p (zmodEquivFin (2 ^ n) ((i.val + 1 : ℕ) : ZMod (2 ^ n))))) =
      Sym2.map consZero _
    rw [zmodEquivFin_natCast h0, zmodEquivFin_natCast h1]
    rfl

theorem edgesOf_doubleHamSeq_rev {n : ℕ} (p : Fin (2 ^ n) ≃ V n) :
    edgesOf (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans (revFinEquiv p))) =
      edgesOf (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p)) := by
  let c := (zmodEquivFin (2 ^ n)).trans p
  let crev := (zmodEquivFin (2 ^ n)).trans (revFinEquiv p)
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let s : ZMod (2 ^ (n + 1)) := ((2 ^ n - 1 : ℕ) : ZMod (2 ^ (n + 1)))
  have hseq : doubleHamSeq crev = (dihedralZMod (2 ^ (n + 1)) s true).trans (doubleHamSeq c) := by
    refine Equiv.ext fun k => ?_
    dsimp [dihedralZMod]
    have hk_lt : k.val < 2 ^ (n + 1) := k.val_lt
    have hk_cast : (k.val : ZMod (2 ^ (n + 1))) = k := ZMod.natCast_zmod_val k
    by_cases hk : k.val < 2 ^ n
    · have hs_sub_val : (s - k).val = 2 ^ n - 1 - k.val := by
        have h_eq : s - k = ((2 ^ n - 1 - k.val : ℕ) : ZMod (2 ^ (n + 1))) := by
          apply add_right_cancel (b := k)
          dsimp [s]
          rw [sub_add_cancel]
          have hnat : 2 ^ n - 1 = (2 ^ n - 1 - k.val) + k.val := by omega
          calc (((2 ^ n - 1 : ℕ) : ZMod (2 ^ (n + 1))))
              = (((2 ^ n - 1 - k.val + k.val : ℕ) : ZMod (2 ^ (n + 1)))) := by rw [← hnat]
            _ = (((2 ^ n - 1 - k.val : ℕ) : ZMod (2 ^ (n + 1)))) + (k.val : ZMod (2 ^ (n + 1))) := by
                  push_cast; ring
            _ = (((2 ^ n - 1 - k.val : ℕ) : ZMod (2 ^ (n + 1)))) + k := by rw [hk_cast]
        rw [h_eq, ZMod.val_natCast_of_lt (by omega)]
      have hlt' : 2 ^ n - 1 - k.val < 2 ^ n := by omega
      simp only [doubleHamSeq, Equiv.coe_fn_mk, hk, hs_sub_val, hlt', ↓reduceIte]
      congr 1
      change p (Fin.revPerm (zmodEquivFin (2 ^ n) (k.val : ZMod (2 ^ n)))) =
        p (zmodEquivFin (2 ^ n) ((2 ^ n - 1 - k.val : ℕ) : ZMod (2 ^ n)))
      rw [Fin.revPerm_apply, zmodEquivFin_natCast hk, zmodEquivFin_natCast hlt']
      congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp
      omega
    · have hs_sub_val : (s - k).val = 2 ^ (n + 1) + (2 ^ n - 1) - k.val := by
        have h_eq : s - k = ((2 ^ (n + 1) + (2 ^ n - 1) - k.val : ℕ) : ZMod (2 ^ (n + 1))) := by
          apply add_right_cancel (b := k)
          dsimp [s]
          rw [sub_add_cancel]
          have hnat : (2 ^ (n + 1) + (2 ^ n - 1) - k.val) + k.val = 2 ^ (n + 1) + (2 ^ n - 1) := by
            omega
          calc (((2 ^ n - 1 : ℕ) : ZMod (2 ^ (n + 1))))
              = 0 + ((2 ^ n - 1 : ℕ) : ZMod (2 ^ (n + 1))) := (zero_add _).symm
            _ = ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n - 1 : ℕ) : ZMod (2 ^ (n + 1))) := by
                  rw [ZMod.natCast_self]
            _ = (((2 ^ (n + 1) + (2 ^ n - 1) : ℕ) : ZMod (2 ^ (n + 1)))) := by push_cast; ring
            _ = (((2 ^ (n + 1) + (2 ^ n - 1) - k.val + k.val : ℕ) : ZMod (2 ^ (n + 1)))) := by
                  rw [hnat]
            _ = (((2 ^ (n + 1) + (2 ^ n - 1) - k.val : ℕ) : ZMod (2 ^ (n + 1)))) +
                  (k.val : ZMod (2 ^ (n + 1))) := by push_cast; ring
            _ = (((2 ^ (n + 1) + (2 ^ n - 1) - k.val : ℕ) : ZMod (2 ^ (n + 1)))) + k := by
                  rw [hk_cast]
        rw [h_eq, ZMod.val_natCast_of_lt (by omega)]
      have hnot' : ¬ (2 ^ (n + 1) + (2 ^ n - 1) - k.val < 2 ^ n) := by omega
      simp only [doubleHamSeq, Equiv.coe_fn_mk, hk, hs_sub_val, hnot', ↓reduceIte]
      congr 1
      have ha : 2 ^ (n + 1) - 1 - k.val < 2 ^ n := by omega
      have hb : 2 ^ (n + 1) - 1 - (2 ^ (n + 1) + (2 ^ n - 1) - k.val) < 2 ^ n := by omega
      change p (Fin.revPerm (zmodEquivFin (2 ^ n) ((2 ^ (n + 1) - 1 - k.val : ℕ) : ZMod (2 ^ n)))) =
        p (zmodEquivFin (2 ^ n) ((2 ^ (n + 1) - 1 - (2 ^ (n + 1) + (2 ^ n - 1) - k.val) : ℕ) : ZMod (2 ^ n)))
      rw [Fin.revPerm_apply, zmodEquivFin_natCast ha, zmodEquivFin_natCast hb]
      congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp
      omega
  rw [hseq, edgesOf_dihedralZMod]

theorem edgesOf_doubleHamSeq_fixed_reflZero {n : ℕ} (c : ZMod (2 ^ n) ≃ V n) :
    (by classical exact (edgesOf (doubleHamSeq c)).image (Sym2.map (reflZero n))) =
      edgesOf (doubleHamSeq c) := by
  classical
  have htr_edges := (edgesOf_trans (doubleHamSeq c) (reflZero n)).symm
  have htr : (doubleHamSeq c).trans (reflZero n) =
      (dihedralZMod (2 ^ (n + 1)) (-1) true).trans (doubleHamSeq c) := by
    refine Equiv.ext fun k => ?_
    dsimp [dihedralZMod]
    exact reflZero_doubleHamSeq c k
  exact htr_edges.trans (by rw [htr, edgesOf_dihedralZMod])

/-- Every Hamiltonian cycle `C` of `Q_{n+1}` (`2 ≤ n`) fixed by `reflZero n` arises as
`edgesOf (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p))` for some `p ∈ dirHamPaths n`. -/
theorem exists_dirHamPath_of_fixed_reflZero {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Sym2 (V (n + 1)))} (hC : C ∈ hamCycles (n + 1))
    (hfix : (by classical exact C.image (Sym2.map (reflZero n))) = C) :
    ∃ p ∈ dirHamPaths n, C = edgesOf (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p)) := by
  classical
  have hn3 : 3 ≤ n + 1 := by omega
  have h2pow_eq : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  obtain ⟨c, hc, rfl⟩ := mem_hamCycles.mp hC
  let gB : B (n + 1) := ⟨reflZero n, Pi.single 0 1, 1, rfl⟩
  have hg_stab : gB ∈ stabilizer (B (n + 1)) (cyc c hc) := by
    rw [mem_stabilizer_iff]
    exact Subtype.ext hfix
  let g : stabilizer (B (n + 1)) (cyc c hc) := ⟨gB, hg_stab⟩
  have hgR : g ∉ R c hc := by
    intro hR
    have hp0 := parityV_eq_zero_of_mem_R hn3 c hc ⟨g, hR⟩ (Pi.single 0 1) 1 rfl
    have hp1 : parityV (Pi.single (0 : Fin (n + 1)) (1 : ZMod 2)) = 1 := by
      simp [parityV]
    rw [hp1] at hp0
    exact one_ne_zero hp0
  have hg1 : g ≠ 1 := fun h1 => hgR (h1 ▸ (R c hc).one_mem)
  have hfree : ∀ x : V (n + 1), g.1.1 x ≠ x := stabilizer_acts_freely hn3 (cyc c hc) g hg1
  have hrefl : ∀ i, Φ c hc g (i + 1) = Φ c hc g i - 1 := by
    rcases Φ_step_const c hc (by omega) g with hpos | hneg
    · exfalso; exact hgR hpos
    · exact hneg
  have hform : ∀ z, Φ c hc g z = Φ c hc g 0 - z := fun z => by
    have := eq_of_steps (Φ c hc g) (-1) (fun j => by rw [hrefl j]; ring) z
    linear_combination this
  let s := (Φ c hc g 0).val
  let m := s / 2
  have hodd : s = 2 * m + 1 := by
    rcases (by omega : s = 2 * m ∨ s = 2 * m + 1) with hev | ho
    · exfalso
      have hs : Φ c hc g 0 = 2 * (m : ZMod (2 ^ (n + 1))) := by
        rw [← ZMod.natCast_zmod_val (Φ c hc g 0)]
        change (s : ZMod (2 ^ (n + 1))) = 2 * (m : ZMod (2 ^ (n + 1)))
        rw [hev]; push_cast; ring
      have hfix_m : Φ c hc g (m : ZMod (2 ^ (n + 1))) = (m : ZMod (2 ^ (n + 1))) := by
        rw [hform]; linear_combination hs
      have hgc_m : g.1.1 (c (m : ZMod (2 ^ (n + 1)))) = c (m : ZMod (2 ^ (n + 1))) := by
        have := congrArg c hfix_m
        simpa [Φ] using this
      exact hfree _ hgc_m
    · exact ho
  have hs_zmod : Φ c hc g 0 = 2 * (m : ZMod (2 ^ (n + 1))) + 1 := by
    rw [← ZMod.natCast_zmod_val (Φ c hc g 0)]
    change (s : ZMod (2 ^ (n + 1))) = 2 * (m : ZMod (2 ^ (n + 1))) + 1
    rw [hodd]; push_cast; ring
  let c₁ : ZMod (2 ^ (n + 1)) ≃ V (n + 1) :=
    (dihedralZMod (2 ^ (n + 1)) ((m + 1 : ℕ) : ZMod (2 ^ (n + 1))) false).trans c
  have hc₁ : IsHamSeq (n + 1) c₁ := isHamSeq_dihedralZMod_false hc _
  have hedges₁ : edgesOf c₁ = edgesOf c := edgesOf_dihedralZMod c _ false
  have hrefl_c₁ : ∀ z, reflZero n (c₁ z) = c₁ (-1 - z) := by
    intro z
    dsimp [c₁, dihedralZMod]
    change g.1.1 (c (((m + 1 : ℕ) : ZMod (2 ^ (n + 1))) + z)) =
      c (((m + 1 : ℕ) : ZMod (2 ^ (n + 1))) + (-1 - z))
    rw [← Φ_apply c hc g, hform, hs_zmod]
    congr 1
    push_cast; ring
  have hconst_half : ∀ (c' : ZMod (2 ^ (n + 1)) ≃ V (n + 1)),
      IsHamSeq (n + 1) c' → (∀ z, reflZero n (c' z) = c' (-1 - z)) →
      ∀ j : ℕ, j < 2 ^ n → (c' (j : ZMod (2 ^ (n + 1)))) 0 = (c' 0) 0 := by
    intro c' hc' hr' j
    induction j with
    | zero => intro _; rw [Nat.cast_zero]
    | succ j ih =>
      intro hj1
      rw [← ih (Nat.lt_of_succ_lt hj1)]
      by_contra hne0
      let z : ZMod (2 ^ (n + 1)) := (j : ZMod (2 ^ (n + 1)))
      have hz1 : ((j + 1 : ℕ) : ZMod (2 ^ (n + 1))) = z + 1 := by push_cast; rfl
      rw [hz1] at hne0
      have hadj : hammingDist (c' z) (c' (z + 1)) = 1 := hc' z
      have hcons_eq : ∀ v : V (n + 1), v = Fin.cons (v 0) (Fin.tail v) :=
        fun v => (Fin.cons_self_tail v).symm
      rw [hcons_eq (c' z), hcons_eq (c' (z + 1)), hammingDist_cons] at hadj
      have hne_sym : (c' z) 0 ≠ (c' (z + 1)) 0 := Ne.symm hne0
      have hite : (if (c' z) 0 ≠ (c' (z + 1)) 0 then 1 else 0) = 1 := by split_ifs; rfl
      rw [hite] at hadj
      have htail_eq : Fin.tail (c' z) = Fin.tail (c' (z + 1)) :=
        hammingDist_eq_zero.mp (by omega)
      have h0_flip : (c' (z + 1)) 0 = 1 + (c' z) 0 := by
        revert hne0; generalize (c' (z + 1)) 0 = a; generalize (c' z) 0 = b
        revert a b; decide
      have hy_eq : c' (z + 1) = reflZero n (c' z) := by
        rw [hcons_eq (c' z), reflZero_cons, ← h0_flip, htail_eq, Fin.cons_self_tail]
      rw [hr' z] at hy_eq
      have hz_eq := c'.injective hy_eq
      have h2z : ((2 * (j + 1) : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
        push_cast
        change 2 * (z + 1) = 0
        linear_combination hz_eq
      have hdvd := (ZMod.natCast_eq_zero_iff (2 * (j + 1)) (2 ^ (n + 1))).mp h2z
      have hle := Nat.le_of_dvd (by omega : 0 < 2 * (j + 1)) hdvd
      omega
  let half : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  have h2half : (2 : ZMod (2 ^ (n + 1))) * half = 0 := by
    dsimp [half]
    exact_mod_cast (by rw [← h2pow_eq, ZMod.natCast_self] :
      (((2 * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) = 0)
  let c₁_shift : ZMod (2 ^ (n + 1)) ≃ V (n + 1) :=
    (dihedralZMod (2 ^ (n + 1)) half false).trans c₁
  let c₂ : ZMod (2 ^ (n + 1)) ≃ V (n + 1) :=
    if (c₁ 0) 0 = 0 then c₁ else c₁_shift
  have hc₂ : IsHamSeq (n + 1) c₂ := by
    change IsHamSeq (n + 1) (if (c₁ 0) 0 = 0 then c₁ else c₁_shift)
    split_ifs
    · exact hc₁
    · exact isHamSeq_dihedralZMod_false hc₁ half
  have hedges₂ : edgesOf c₂ = edgesOf c := by
    change edgesOf (if (c₁ 0) 0 = 0 then c₁ else c₁_shift) = edgesOf c
    split_ifs
    · exact hedges₁
    · exact (edgesOf_dihedralZMod c₁ half false).trans hedges₁
  have hrefl_c₂ : ∀ z, reflZero n (c₂ z) = c₂ (-1 - z) := by
    intro z
    change reflZero n ((if (c₁ 0) 0 = 0 then c₁ else c₁_shift) z) =
      (if (c₁ 0) 0 = 0 then c₁ else c₁_shift) (-1 - z)
    split_ifs with h0
    · exact hrefl_c₁ z
    · dsimp [c₁_shift, dihedralZMod]
      rw [hrefl_c₁]
      congr 1
      linear_combination -h2half
  have hc₂_zero : (c₂ 0) 0 = 0 := by
    change ((if (c₁ 0) 0 = 0 then c₁ else c₁_shift) 0) 0 = 0
    split_ifs with h0
    · exact h0
    · dsimp [c₁_shift, dihedralZMod]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      let j₀ : ℕ := 2 ^ n - 1
      have hj₀_lt : j₀ < 2 ^ n := by omega
      have hhalf_eq : half + 0 = -1 - (j₀ : ZMod (2 ^ (n + 1))) := by
        have hnat_eq : j₀ + 1 = 2 ^ n := by dsimp [j₀]; omega
        have hnat : (j₀ : ZMod (2 ^ (n + 1))) + 1 = half := by
          dsimp [half]
          rw [← hnat_eq]
          push_cast; rfl
        linear_combination hnat + h2half
      rw [hhalf_eq, ← hrefl_c₁]
      have hcj := hconst_half c₁ hc₁ hrefl_c₁ j₀ hj₀_lt
      have hcons_j : c₁ (j₀ : ZMod (2 ^ (n + 1))) =
          Fin.cons ((c₁ (j₀ : ZMod (2 ^ (n + 1)))) 0) (Fin.tail (c₁ (j₀ : ZMod (2 ^ (n + 1))))) :=
        (Fin.cons_self_tail _).symm
      rw [hcons_j, reflZero_cons, Fin.cons_zero, hcj]
      revert h0; generalize (c₁ 0) 0 = b; revert b; decide
  have hc₂_half : ∀ j : ℕ, j < 2 ^ n → (c₂ (j : ZMod (2 ^ (n + 1)))) 0 = 0 := fun j hj =>
    (hconst_half c₂ hc₂ hrefl_c₂ j hj).trans hc₂_zero
  let p_fun : Fin (2 ^ n) → V n := fun i => Fin.tail (c₂ (i.val : ZMod (2 ^ (n + 1))))
  have hp_inj : Injective p_fun := by
    intro i₁ i₂ heq
    have hcons1 : c₂ (i₁.val : ZMod (2 ^ (n + 1))) = Fin.cons 0 (p_fun i₁) := by
      rw [← hc₂_half i₁.val i₁.isLt]; exact (Fin.cons_self_tail _).symm
    have hcons2 : c₂ (i₂.val : ZMod (2 ^ (n + 1))) = Fin.cons 0 (p_fun i₂) := by
      rw [← hc₂_half i₂.val i₂.isLt]; exact (Fin.cons_self_tail _).symm
    have hc2_eq : c₂ (i₁.val : ZMod (2 ^ (n + 1))) = c₂ (i₂.val : ZMod (2 ^ (n + 1))) := by
      rw [hcons1, hcons2, heq]
    have hz_eq := c₂.injective hc2_eq
    have hv1 : ((i₁.val : ZMod (2 ^ (n + 1)))).val = i₁.val :=
      ZMod.val_natCast_of_lt (by have := i₁.isLt; omega)
    have hv2 : ((i₂.val : ZMod (2 ^ (n + 1)))).val = i₂.val :=
      ZMod.val_natCast_of_lt (by have := i₂.isLt; omega)
    apply Fin.ext
    rw [← hv1, ← hv2, hz_eq]
  have hcard_eq : Fintype.card (Fin (2 ^ n)) = Fintype.card (V n) := by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp [ZMod.card]
  let p : Fin (2 ^ n) ≃ V n :=
    Equiv.ofBijective p_fun ((Fintype.bijective_iff_injective_and_card p_fun).mpr ⟨hp_inj, hcard_eq⟩)
  have hp_dir : IsDirHamPath n p := by
    intro k hk
    show hammingDist (p ⟨k, Nat.lt_of_succ_lt hk⟩) (p ⟨k + 1, hk⟩) = 1
    have hadj : hammingDist (c₂ (k : ZMod (2 ^ (n + 1)))) (c₂ ((k + 1 : ℕ) : ZMod (2 ^ (n + 1)))) = 1 := by
      rw [Nat.cast_add, Nat.cast_one]; exact hc₂ (k : ZMod (2 ^ (n + 1)))
    have hcons0 : c₂ (k : ZMod (2 ^ (n + 1))) = Fin.cons 0 (p ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      rw [← hc₂_half k (Nat.lt_of_succ_lt hk)]; exact (Fin.cons_self_tail _).symm
    have hcons1 : c₂ ((k + 1 : ℕ) : ZMod (2 ^ (n + 1))) = Fin.cons 0 (p ⟨k + 1, hk⟩) := by
      rw [← hc₂_half (k + 1) hk]; exact (Fin.cons_self_tail _).symm
    rw [hcons0, hcons1, hammingDist_cons] at hadj
    simpa using hadj
  have hdouble_eq : doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) = c₂ := by
    refine Equiv.ext fun z => ?_
    have hz_lt : z.val < 2 ^ (n + 1) := z.val_lt
    by_cases hz : z.val < 2 ^ n
    · simp only [doubleHamSeq, Equiv.coe_fn_mk, hz, ↓reduceIte]
      change Fin.cons 0 (p (zmodEquivFin (2 ^ n) (z.val : ZMod (2 ^ n)))) = c₂ z
      rw [zmodEquivFin_natCast hz]
      change Fin.cons 0 (Fin.tail (c₂ (z.val : ZMod (2 ^ (n + 1))))) = c₂ z
      rw [← hc₂_half z.val hz, ZMod.natCast_zmod_val, Fin.cons_self_tail]
    · simp only [doubleHamSeq, Equiv.coe_fn_mk, hz, ↓reduceIte]
      let u := 2 ^ (n + 1) - 1 - z.val
      have hu_lt : u < 2 ^ n := by omega
      change Fin.cons 1 (p (zmodEquivFin (2 ^ n) (u : ZMod (2 ^ n)))) = c₂ z
      rw [zmodEquivFin_natCast hu_lt]
      change Fin.cons 1 (Fin.tail (c₂ (u : ZMod (2 ^ (n + 1))))) = c₂ z
      have hcons_u : Fin.cons 1 (Fin.tail (c₂ (u : ZMod (2 ^ (n + 1))))) =
          reflZero n (c₂ (u : ZMod (2 ^ (n + 1)))) := by
        have h0_u : c₂ (u : ZMod (2 ^ (n + 1))) =
            Fin.cons 0 (Fin.tail (c₂ (u : ZMod (2 ^ (n + 1))))) := by
          rw [← hc₂_half u hu_lt]; exact (Fin.cons_self_tail _).symm
        nth_rw 2 [h0_u]
        rw [reflZero_cons, add_zero]
      rw [hcons_u, hrefl_c₂]
      congr 1
      have hu_zmod : (u : ZMod (2 ^ (n + 1))) = -1 - z := by
        apply ZMod.val_injective (2 ^ (n + 1))
        rw [val_neg_one_sub, ZMod.val_natCast_of_lt (by omega)]
      rw [hu_zmod]
      ring
  refine ⟨p, mem_filter.mpr ⟨mem_univ p, hp_dir⟩, ?_⟩
  rw [hdouble_eq, hedges₂]

/-- Theorem R12(2) / R9(2) exact reflection-to-path bijection: for `2 ≤ n`, the number of
Hamiltonian cycles of `Q_{n+1}` stabilized by `reflZero n` (`(1^+)^n(1^-)`) equals `undirPaths n`
(`OEIS A284673(n)`). -/
theorem card_fixed_reflZero_eq_undirPaths {n : ℕ} (hn : 2 ≤ n) :
    #((hamCycles (n + 1)).filter fun C => C.image (Sym2.map (reflZero n)) = C) = undirPaths n := by
  classical
  have hn1 : 1 ≤ n := by omega
  rw [undirPaths]
  refine Finset.card_bij (fun C _ => zeroFacetEdges C) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hC_ham, hC_fix⟩ := mem_filter.mp hC
    obtain ⟨p, hp_mem, rfl⟩ := exists_dirHamPath_of_fixed_reflZero hn hC_ham hC_fix
    rw [zeroFacetEdges_doubleHamSeq hn1 p]
    exact mem_image.mpr ⟨p, hp_mem, rfl⟩
  · intro C₁ hC₁ C₂ hC₂ heq
    obtain ⟨hC₁_ham, hC₁_fix⟩ := mem_filter.mp hC₁
    obtain ⟨hC₂_ham, hC₂_fix⟩ := mem_filter.mp hC₂
    obtain ⟨p₁, hp₁_mem, rfl⟩ := exists_dirHamPath_of_fixed_reflZero hn hC₁_ham hC₁_fix
    obtain ⟨p₂, hp₂_mem, rfl⟩ := exists_dirHamPath_of_fixed_reflZero hn hC₂_ham hC₂_fix
    rw [zeroFacetEdges_doubleHamSeq hn1 p₁, zeroFacetEdges_doubleHamSeq hn1 p₂] at heq
    rcases (pathEdgesOf_eq_iff hn1 p₁ p₂).mp heq with rfl | rfl
    · rfl
    · exact (edgesOf_doubleHamSeq_rev p₁).symm
  · intro P hP
    obtain ⟨p, hp_mem, rfl⟩ := mem_image.mp hP
    have hp : IsDirHamPath n p := (mem_filter.mp hp_mem).2
    let C := edgesOf (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p))
    refine ⟨C, mem_filter.mpr ⟨mem_hamCycles.mpr ⟨_, doubleDirHamPath_isHamSeq hp, rfl⟩,
      edgesOf_doubleHamSeq_fixed_reflZero _⟩, zeroFacetEdges_doubleHamSeq hn1 p⟩

/-- Twice the number of Hamiltonian cycles of `Q_{n+1}` (`2 ≤ n`) fixed by `reflZero n` equals
`dirPaths n` (`OEIS A091299(n)`). -/
theorem two_mul_card_fixed_reflZero_eq_dirPaths {n : ℕ} (hn : 2 ≤ n) :
    2 * #((hamCycles (n + 1)).filter fun C => C.image (Sym2.map (reflZero n)) = C) = dirPaths n := by
  rw [card_fixed_reflZero_eq_undirPaths hn, ← dirPaths_eq_two_mul_undirPaths (by omega)]

/-! ### Corollary R14: `Q_10` unconditional divisibility and orbit-stabilizer expansion -/

/-- Instance of Theorem R1(4) for `n = 10`: `32 * 10! ∣ a 10`. -/
theorem thirty_two_mul_factorial_ten_dvd_a_ten : 32 * Nat.factorial 10 ∣ a 10 := by
  have h := two_pow_mul_factorial_dvd_sharp (n := 10) (by norm_num)
  have hclog : Nat.clog 2 10 = 4 := by decide
  have hfac10 : Nat.factorial 10 = 3628800 := by decide
  rw [hclog] at h
  rw [hfac10] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

/-- Exact orbit-stabilizer decomposition of `a 10` across the six possible stabilizer orders
`32, 16, 8, 4, 2, 1` (by Theorem R1, part 4). -/
theorem a_ten_eq_orbit_sum :
    a 10 = (32 * Nat.factorial 10) *
      (orbitsWithStabCard 10 32 + 2 * orbitsWithStabCard 10 16 +
        4 * orbitsWithStabCard 10 8 + 8 * orbitsWithStabCard 10 4 +
        16 * orbitsWithStabCard 10 2 + 32 * orbitsWithStabCard 10 1) := by
  classical
  let Q := MulAction.orbitRel.Quotient (B 10) (HamCycle 10)
  let st : Q → ℕ := fun ω => Nat.card (stabilizer (B 10) ω.out)
  have hX : a 10 = Fintype.card (HamCycle 10) := by
    rw [Fintype.card_coe]; rfl
  rw [hX, MulAction.card_eq_sum_card_group_div_card_stabilizer (B 10) (HamCycle 10)]
  have hB10 : Fintype.card (B 10) = (32 * Nat.factorial 10) * 32 := by
    rw [← Nat.card_eq_fintype_card, card_B 10]
    ring
  have hclog : Nat.clog 2 10 = 4 := by decide
  have hcases : ∀ ω : Q, st ω = 1 ∨ st ω = 2 ∨ st ω = 4 ∨ st ω = 8 ∨ st ω = 16 ∨ st ω = 32 := by
    intro ω
    have hd : st ω ∣ 2 ^ 5 := by
      have h := card_stabilizer_dvd_sharp (n := 10) (by norm_num) ω.out
      rwa [hclog] at h
    obtain ⟨k, hk, hst⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases k with _ | _ | _ | _ | _ | _ | k
    · left; simpa using hst
    · right; left; simpa using hst
    · right; right; left; simpa using hst
    · right; right; right; left; simpa using hst
    · right; right; right; right; left; simpa using hst
    · right; right; right; right; right; simpa using hst
    · omega
  have hterm : ∀ ω : Q, Fintype.card (B 10) / Fintype.card (stabilizer (B 10) ω.out) =
      (32 * Nat.factorial 10) *
        ((if st ω = 32 then 1 else 0) + 2 * (if st ω = 16 then 1 else 0) +
          4 * (if st ω = 8 then 1 else 0) + 8 * (if st ω = 4 then 1 else 0) +
          16 * (if st ω = 2 then 1 else 0) + 32 * (if st ω = 1 then 1 else 0)) := by
    intro ω
    rw [hB10, ← Nat.card_eq_fintype_card]
    change ((32 * Nat.factorial 10) * 32) / st ω = _
    have hfac10 : Nat.factorial 10 = 3628800 := by decide
    rcases hcases ω with h | h | h | h | h | h <;> { rw [h, hfac10]; norm_num }
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcnt : ∀ s : ℕ, (∑ ω : Q, if st ω = s then (1 : ℕ) else 0) = orbitsWithStabCard 10 s := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  rw [hcnt 32, hcnt 16, hcnt 8, hcnt 4, hcnt 2, hcnt 1]

/-- Parity criterion on `Q_10`: `64 * 10! ∣ a 10` iff `O_32(10)` is even. -/
theorem sixty_four_mul_factorial_ten_dvd_a_ten_iff :
    64 * Nat.factorial 10 ∣ a 10 ↔ Even (orbitsWithStabCard 10 32) := by
  rw [a_ten_eq_orbit_sum, Nat.even_iff]
  have hfac10 : Nat.factorial 10 = 3628800 := by decide
  constructor
  · rintro ⟨k, hk⟩
    rw [hfac10] at hk
    omega
  · intro hev
    obtain ⟨m, hm⟩ : ∃ m, orbitsWithStabCard 10 32 = 2 * m := ⟨orbitsWithStabCard 10 32 / 2, by omega⟩
    rw [hm]
    refine ⟨m + orbitsWithStabCard 10 16 + 2 * orbitsWithStabCard 10 8 +
      4 * orbitsWithStabCard 10 4 + 8 * orbitsWithStabCard 10 2 + 16 * orbitsWithStabCard 10 1, ?_⟩
    ring

/-- Corollary R14 (conditional on Computation R13 for `n = 10`):
`64 * 10! = 232243200 ∣ a 10`. -/
theorem sixty_four_mul_factorial_ten_dvd_a_ten
    (h32 : orbitsWithStabCard 10 32 = 186477274069155456) :
    64 * Nat.factorial 10 ∣ a 10 := by
  rw [sixty_four_mul_factorial_ten_dvd_a_ten_iff, h32]
  exact ⟨93238637034577728, by norm_num⟩

/-- Corollary R14 residue form: `(a 10 / (32 * 10!)) % 4 = (2 * O_16(10)) % 4`. -/
theorem a_ten_div_thirty_two_mul_factorial_ten_mod_four
    (h32 : orbitsWithStabCard 10 32 = 186477274069155456) :
    (a 10 / (32 * Nat.factorial 10)) % 4 = (2 * orbitsWithStabCard 10 16) % 4 := by
  have hpos : 0 < 32 * Nat.factorial 10 := by positivity
  rw [a_ten_eq_orbit_sum, Nat.mul_div_right _ hpos, h32]
  omega

/-- Corollary R14 residue refinement requiring only `4 ∣ O_32(10)`. -/
theorem a_ten_div_thirty_two_mul_factorial_ten_mod_four_of_mod
    (h32 : 4 ∣ orbitsWithStabCard 10 32) :
    (a 10 / (32 * Nat.factorial 10)) % 4 = (2 * orbitsWithStabCard 10 16) % 4 := by
  have hpos : 0 < 32 * Nat.factorial 10 := by positivity
  rw [a_ten_eq_orbit_sum, Nat.mul_div_right _ hpos]
  obtain ⟨m, hm⟩ := h32
  rw [hm]
  generalize hx16 : orbitsWithStabCard 10 16 = x16 at ⊢
  omega

/-! ### Unconditional Theorem R12(4): removing the orbit-size hypothesis -/

theorem zmod2_sum_range_add_half {N : ℕ} (f : ℕ → ZMod 2)
    (hper : ∀ m, m < N → f (m + N) = f m) :
    (∑ m ∈ Finset.range (2 * N), f m) = 0 := by
  have hsplit : ∑ m ∈ Finset.range (2 * N), f m =
      (∑ m ∈ Finset.range N, f m) + (∑ m ∈ Finset.range N, f (m + N)) := by
    rw [two_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [add_comm]
  rw [hsplit, Finset.sum_congr rfl fun m hm => hper m (Finset.mem_range.mp hm)]
  generalize ∑ m ∈ Finset.range N, f m = s
  revert s; decide

theorem zmod2_sum_range_telescope (f : ℕ → ZMod 2) (N : ℕ) :
    (∑ m ∈ Finset.range N, (f (m + 1) + f m)) = f N + f 0 := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    generalize f 0 = b
    revert b; decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hself : f k + f k = 0 := by generalize f k = b; revert b; decide
    linear_combination hself

theorem perm_zpowers_inv_eq {α : Type*} [Group α] (π : α) :
    Subgroup.zpowers π⁻¹ = Subgroup.zpowers π := by
  ext g
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨-k, by rw [inv_zpow, zpow_neg]⟩
  · rintro ⟨k, rfl⟩; exact ⟨-k, by rw [zpow_neg, inv_zpow, inv_inv]⟩

theorem mem_orbit_zpowers_iff_nat {n : ℕ} (σ : Equiv.Perm (Fin n)) (hfin : orderOf σ ≠ 0)
    (x y : Fin n) :
    y ∈ MulAction.orbit (Subgroup.zpowers σ) x ↔ ∃ k : ℕ, k < orderOf σ ∧ (σ ^ k) x = y := by
  constructor
  · rintro ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩
    change (σ ^ m) x = y at hm
    have hpos : (0 : ℤ) < orderOf σ := by positivity
    let r : ℤ := m % (orderOf σ : ℕ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hpos)
    have hr_lt : r < orderOf σ := Int.emod_lt_of_pos m hpos
    let k : ℕ := r.toNat
    have hk_cast : (k : ℤ) = r := Int.toNat_of_nonneg hr0
    have hk_lt : k < orderOf σ := by exact_mod_cast (hk_cast ▸ hr_lt)
    refine ⟨k, hk_lt, ?_⟩
    have hm_eq : m = (k : ℤ) + (orderOf σ : ℕ) * (m / (orderOf σ : ℕ)) := by
      rw [hk_cast]
      exact (Int.emod_add_mul_ediv m (orderOf σ : ℕ)).symm
    have hpow_m : σ ^ m = σ ^ k := by
      rw [hm_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        mul_one]
    rwa [← hpow_m]
  · rintro ⟨k, _, rfl⟩
    exact ⟨⟨σ ^ (k : ℤ), ⟨k, rfl⟩⟩, by simp⟩

theorem orderOf_perm_eq_half_of_maximal_affine {n r : ℕ} (hr : 2 ≤ r)
    (hn_lo : 2 ^ (r - 1) < n) (hn_hi : n < 2 ^ r)
    (t : V n) (π : Equiv.Perm (Fin n)) (hord : orderOf (affine t π) = 2 ^ r) :
    orderOf π = 2 ^ (r - 1) := by
  have hπ : orderOf π ∣ 2 ^ r := by
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ r)
    have : affine t' (π ^ 2 ^ r) = affine 0 1 := by
      rw [← ht', affine_zero_one, ← hord, pow_orderOf_eq_one]
    exact (affine_injective this).2
  obtain ⟨j, hj, hπj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hπ
  have h1n : 1 ≤ n := lt_of_le_of_lt (Nat.one_le_two_pow) hn_lo |>.le
  have hj_le_n : 2 ^ j ≤ n := two_pow_le_of_orderOf_perm h1n hπj
  have hr_le_j1 : r ≤ j + 1 := by
    have h2 : orderOf (affine t π) ∣ 2 ^ (j + 1) := by
      apply orderOf_dvd_of_pow_eq_one
      obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ j)
      rw [pow_succ, pow_mul, ht', ← hπj, pow_orderOf_eq_one, sq, affine_mul, mul_one,
        ← affine_zero_one]
      congr 1
      exact add_self_V t'
    rw [hord] at h2
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h2
  have hj_lt_r : 2 ^ j < 2 ^ r := lt_of_le_of_lt hj_le_n hn_hi
  have hj_lt : j < r := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hj_lt_r
  have hj_eq : j = r - 1 := by omega
  rwa [hj_eq] at hπj

theorem card_orbit_zpowers_eq_half_of_odd_sum {n m : ℕ} (hm : 1 ≤ m)
    (t : V n) (π : Equiv.Perm (Fin n)) (hordπ : orderOf π = 2 ^ m) (i : Fin n)
    (hsum : (∑ k ∈ Finset.range (2 ^ m), t (((π⁻¹ ^ k) : Equiv.Perm (Fin n)) i)) = 1) :
    Nat.card (MulAction.orbit (Subgroup.zpowers π) i) = 2 ^ m := by
  classical
  let σ : Equiv.Perm (Fin n) := π⁻¹
  have hordσ : orderOf σ = 2 ^ m := by dsimp [σ]; rwa [orderOf_inv]
  have hσpow : σ ^ (2 ^ m) = 1 := hordσ ▸ pow_orderOf_eq_one σ
  have hex_pos : ∃ d : ℕ, 0 < d ∧ (σ ^ d) i = i := ⟨2 ^ m, by positivity, by simp [hσpow]⟩
  let d₀ : ℕ := Nat.find hex_pos
  have hd₀_spec : 0 < d₀ ∧ (σ ^ d₀) i = i := Nat.find_spec hex_pos
  have hd₀_min : ∀ d, 0 < d → (σ ^ d) i = i → d₀ ≤ d := fun d h1 h2 => Nat.find_min' hex_pos ⟨h1, h2⟩
  have hd₀_dvd_iff : ∀ k : ℕ, (σ ^ k) i = i ↔ d₀ ∣ k := by
    intro k
    constructor
    · intro hk
      let q := k / d₀
      let r := k % d₀
      have hkr : r < d₀ := Nat.mod_lt k hd₀_spec.1
      have hkeq : d₀ * q + r = k := Nat.div_add_mod k d₀
      have hqd : (σ ^ (d₀ * q)) i = i := by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hd₀_spec.2, ih]
      have hrfix : (σ ^ r) i = i := by
        have h1 : (σ ^ (d₀ * q)) ((σ ^ r) i) = i := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, hkeq, hk]
        calc (σ ^ r) i = (σ ^ (d₀ * q))⁻¹ ((σ ^ (d₀ * q)) ((σ ^ r) i)) := by simp
          _ = (σ ^ (d₀ * q))⁻¹ i := by rw [h1]
          _ = i := (Equiv.Perm.inv_eq_iff_eq.mpr hqd.symm)
      have hr0 : r = 0 := by
        by_contra hrne
        have := hd₀_min r (Nat.pos_of_ne_zero hrne) hrfix
        omega
      exact Nat.dvd_of_mod_eq_zero hr0
    · rintro ⟨q, rfl⟩
      induction q with
      | zero => simp
      | succ q ih =>
        rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hd₀_spec.2, ih]
  have hd₀_dvd_pow : d₀ ∣ 2 ^ m := (hd₀_dvd_iff (2 ^ m)).mp (by simp [hσpow])
  let S : Finset (Fin n) := univ.filter fun j => j ∈ MulAction.orbit (Subgroup.zpowers σ) i
  have hS_bij : (univ : Finset (Fin d₀)).card = #S := by
    refine Finset.card_bij (fun a _ => (σ ^ a.val) i) ?_ ?_ ?_
    · intro a _
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨⟨σ ^ (a.val : ℤ), ⟨a.val, rfl⟩⟩, by simp⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have hsub : ∀ x y : Fin d₀, x.val ≤ y.val → (σ ^ x.val) i = (σ ^ y.val) i → x = y := by
        intro x y hle hxy
        have hfix : (σ ^ (y.val - x.val)) i = i := by
          have h1 : (σ ^ x.val) ((σ ^ (y.val - x.val)) i) = (σ ^ x.val) i := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, ← hxy]
          exact (σ ^ x.val).injective h1
        obtain ⟨q, hq⟩ := (hd₀_dvd_iff (y.val - x.val)).mp hfix
        have h1lt : x.val < d₀ := x.isLt
        have h2lt : y.val < d₀ := y.isLt
        rcases q with _ | q
        · apply Fin.ext; omega
        · have hlt : y.val - x.val < d₀ := by omega
          have hge : d₀ ≤ y.val - x.val := by rw [hq]; exact Nat.le_mul_of_pos_right d₀ (by omega)
          omega
      rcases Nat.le_total a₁.val a₂.val with hle | hle
      · exact hsub a₁ a₂ hle heq
      · exact (hsub a₂ a₁ hle heq.symm).symm
    · intro y hy
      simp only [S, mem_filter, mem_univ, true_and] at hy
      obtain ⟨k, _, rfl⟩ := (mem_orbit_zpowers_iff_nat σ (by rw [hordσ]; positivity) i y).mp hy
      let a : Fin d₀ := ⟨k % d₀, Nat.mod_lt k hd₀_spec.1⟩
      refine ⟨a, mem_univ a, ?_⟩
      have hkeq : d₀ * (k / d₀) + k % d₀ = k := Nat.div_add_mod k d₀
      have hqd : (σ ^ (d₀ * (k / d₀))) i = i := (hd₀_dvd_iff _).mpr ⟨_, rfl⟩
      dsimp [a]
      calc (σ ^ (k % d₀)) i = (σ ^ (k % d₀)) ((σ ^ (d₀ * (k / d₀))) i) := by rw [hqd]
        _ = (σ ^ k) i := by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, hkeq]
  have hS_eq : #S = d₀ := by rw [← hS_bij, Finset.card_fin]
  have hcard_S : Nat.card (MulAction.orbit (Subgroup.zpowers π) i) = #S := by
    have e : MulAction.orbit (Subgroup.zpowers π) i ≃ {j // j ∈ S} :=
      { toFun := fun x => ⟨x.1, by
          simp only [S, mem_filter, mem_univ, true_and]
          obtain ⟨⟨w, hw⟩, hwx⟩ := x.2
          have hsub := perm_zpowers_inv_eq π
          exact ⟨⟨w, hsub.symm ▸ hw⟩, hwx⟩⟩
        invFun := fun x => ⟨x.1, by
          have hx := (mem_filter.mp x.2).2
          change x.1 ∈ MulAction.orbit (Subgroup.zpowers π⁻¹) i at hx
          rwa [perm_zpowers_inv_eq] at hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  obtain ⟨b, hb, hb_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₀_dvd_pow
  rw [hcard_S, hS_eq, hb_eq]
  have hbm : b = m := by
    by_contra hne
    have hble : b ≤ m - 1 := by omega
    have h2m1_fix : (σ ^ (2 ^ (m - 1))) i = i :=
      (hd₀_dvd_iff (2 ^ (m - 1))).mpr (hb_eq ▸ Nat.pow_dvd_pow 2 hble)
    have h2pow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hzero : (∑ k ∈ Finset.range (2 ^ m), t ((σ ^ k) i)) = 0 := by
      rw [h2pow]
      refine zmod2_sum_range_add_half (fun k => t ((σ ^ k) i)) fun k _ => ?_
      rw [pow_add, Equiv.Perm.mul_apply, h2m1_fix]
    have hzero' : (∑ k ∈ Finset.range (2 ^ m), t (((π⁻¹ ^ k) : Equiv.Perm (Fin n)) i)) = 0 := hzero
    rw [hsum] at hzero'
    exact one_ne_zero hzero'
  subst hbm
  rfl

theorem dihedral_perm_conj_inv {n : ℕ} (π_h π_s : Equiv.Perm (Fin n))
    (hs2 : π_s * π_s = 1) (hhs2 : (π_h * π_s) * (π_h * π_s) = 1) :
    ∀ k : ℤ, π_s * (π_h ^ k) * π_s⁻¹ = π_h ^ (-k) := by
  have hinv_s : π_s⁻¹ = π_s := inv_eq_iff_mul_eq_one.mpr hs2
  have hconj : π_s * π_h * π_s⁻¹ = π_h⁻¹ := by
    rw [hinv_s]
    apply mul_right_cancel (b := π_h * π_s)
    calc (π_s * π_h * π_s) * (π_h * π_s)
        = π_s * ((π_h * π_s) * (π_h * π_s)) := by group
      _ = π_s := by rw [hhs2, mul_one]
      _ = π_h⁻¹ * (π_h * π_s) := by group
  intro k
  let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) :=
    { toFun := fun w => π_s * w * π_s⁻¹
      map_one' := by group
      map_mul' := fun w₁ w₂ => by group }
  change φ (π_h ^ k) = π_h ^ (-k)
  rw [map_zpow]
  change (π_s * π_h * π_s⁻¹) ^ k = π_h ^ (-k)
  rw [hconj, inv_zpow, zpow_neg]

theorem negFixed_in_max_orbit_of_dihedral_even {n b d : ℕ} (hb : 1 ≤ b)
    (t_h t_u : V n) (π_h π_u : Equiv.Perm (Fin n)) (hordπ : orderOf π_h = 2 ^ b)
    (hu2 : affine t_u π_u * affine t_u π_u = 1)
    (hconj_aff : affine t_h π_h * affine t_u π_u * affine t_h π_h = affine t_u π_u)
    (i_max i_u : Fin n)
    (horb_sum : (∑ k ∈ Finset.range (2 ^ b), t_h (((π_h⁻¹ ^ k) : Equiv.Perm (Fin n)) i_max)) = 1)
    (hpiu_even : π_u i_max = (π_h ^ (2 * d : ℕ)) i_max)
    (hu_uniq : negFixedCoords t_u π_u = {i_u}) :
    i_u ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max := by
  classical
  obtain ⟨_, hπu2⟩ := (affine_mul_self_eq_one_iff t_u π_u).mp hu2
  have hinv_u : π_u⁻¹ = π_u := inv_eq_iff_mul_eq_one.mpr hπu2
  have hπhu2 : (π_h * π_u) * (π_h * π_u) = 1 := by
    have hmult : π_h * π_u * π_h = π_u := by
      have h1 := congrArg (fun g : Equiv.Perm (V n) => g) hconj_aff
      rw [affine_mul, affine_mul] at h1
      exact (affine_injective h1).2
    calc (π_h * π_u) * (π_h * π_u) = (π_h * π_u * π_h) * π_u := by group
      _ = π_u * π_u := by rw [hmult]
      _ = 1 := hπu2
  have hconj_k := dihedral_perm_conj_inv π_h π_u hπu2 hπhu2
  have hπu_sq : ∀ z : Fin n, π_u (π_u z) = z := fun z => by
    change (π_u * π_u) z = z; rw [hπu2]; rfl
  let i_star : Fin n := (π_h ^ d) i_max
  have hi_star_mem : i_star ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max :=
    ⟨⟨π_h ^ (d : ℤ), ⟨d, rfl⟩⟩, by simp [i_star]⟩
  have hπu_star : π_u i_star = i_star := by
    have h1 : π_u ((π_h ^ (d : ℤ)) i_max) = (π_h ^ (-(d : ℤ))) (π_u i_max) := by
      have h := Equiv.Perm.congr_fun (hconj_k d) (π_u i_max)
      simp only [Equiv.Perm.mul_apply, hinv_u, hπu_sq] at h
      exact h
    have hexp : -(d : ℤ) + ((2 * d : ℕ) : ℤ) = (d : ℤ) := by omega
    calc π_u i_star = π_u ((π_h ^ (d : ℤ)) i_max) := by simp [i_star]
      _ = (π_h ^ (-(d : ℤ))) (π_u i_max) := h1
      _ = (π_h ^ (-(d : ℤ))) ((π_h ^ ((2 * d : ℕ) : ℤ)) i_max) := by rw [hpiu_even, zpow_natCast]
      _ = (π_h ^ (-(d : ℤ) + ((2 * d : ℕ) : ℤ))) i_max := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
      _ = i_star := by rw [hexp, zpow_natCast]
  let half : ℕ := 2 ^ (b - 1)
  have h2half : 2 * half = 2 ^ b := by
    dsimp [half]
    conv_rhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  let i_opp : Fin n := (π_h ^ half) i_star
  have hi_opp_mem : i_opp ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max :=
    ⟨⟨π_h ^ (half : ℤ) * π_h ^ (d : ℤ),
      Subgroup.mul_mem _ ⟨half, rfl⟩ ⟨d, rfl⟩⟩, by
      change (π_h ^ (half : ℤ) * π_h ^ (d : ℤ)) i_max = i_opp
      simp [Equiv.Perm.mul_apply, i_opp, i_star]⟩
  have hπu_opp : π_u i_opp = i_opp := by
    have h1 := Equiv.Perm.congr_fun (hconj_k half) i_star
    simp only [Equiv.Perm.mul_apply, hinv_u, hπu_star] at h1
    have hh2 : π_h ^ (half : ℤ) = π_h ^ (-(half : ℤ)) := by
      rw [eq_comm, zpow_neg, inv_eq_iff_mul_eq_one, zpow_natCast, ← pow_add, ← two_mul, h2half,
        ← hordπ, pow_orderOf_eq_one]
    change π_u i_opp = (π_h ^ (-(half : ℤ))) i_star at h1
    rwa [← hh2] at h1
  -- Translation equation from h * u = u * h⁻¹
  have hhu_eq : affine t_h π_h * affine t_u π_u = affine t_u π_u * (affine t_h π_h)⁻¹ :=
    eq_mul_inv_of_mul_eq hconj_aff
  have hginv : (affine t_h π_h)⁻¹ = affine (t_h ∘ π_h) π_h⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, affine_mul, mul_inv_cancel, ← affine_zero_one]
    congr 1
    ext k
    change t_h k + t_h (π_h (π_h.symm k)) = 0
    rw [Equiv.apply_symm_apply]
    exact congrFun (add_self_V t_h) k
  rw [hginv, affine_mul, affine_mul] at hhu_eq
  obtain ⟨ht_eq, _⟩ := affine_injective hhu_eq
  have ht_k : ∀ k : Fin n, t_u (π_h k) + t_u k = t_h (π_h k) + t_h (π_u k) := by
    intro k
    have hk1 := congrFun ht_eq (π_h k)
    simp only [Pi.add_apply, comp_apply] at hk1
    have hsymm : π_h.symm (π_h k) = k := Equiv.symm_apply_apply π_h k
    have husymm : π_u.symm (π_h k) = π_u (π_h k) := by
      have : π_u.symm = π_u := hinv_u
      rw [this]
    have hπu_step : π_u (π_h k) = π_h⁻¹ (π_u k) := by
      have h1 := Equiv.Perm.congr_fun (hconj_k 1) (π_u k)
      simp only [Equiv.Perm.mul_apply, hinv_u, hπu_sq, zpow_neg, zpow_one] at h1
      exact h1
    have hcancel : π_h (π_h⁻¹ (π_u k)) = π_u k := Equiv.apply_symm_apply π_h (π_u k)
    change t_h (π_h k) + t_u (π_h.symm (π_h k)) =
        t_u (π_h k) + t_h (π_h (π_u.symm (π_h k))) at hk1
    rw [hsymm, husymm, hπu_step, hcancel] at hk1
    revert hk1
    generalize t_h (π_h k) = x₁; generalize t_u k = x₂
    generalize t_u (π_h k) = x₃; generalize t_h (π_u k) = x₄
    revert x₁ x₂ x₃ x₄; decide
  have htel : t_u i_opp + t_u i_star =
      (∑ m ∈ Finset.range half, (t_h ((π_h ^ (m + 1)) i_star) + t_h ((π_h ^ (- (m : ℤ))) i_star))) := by
    have htel0 := zmod2_sum_range_telescope (fun m => t_u ((π_h ^ m) i_star)) half
    change (∑ m ∈ Finset.range half, (t_u ((π_h ^ (m + 1)) i_star) + t_u ((π_h ^ m) i_star))) =
        t_u i_opp + t_u i_star at htel0
    rw [← htel0]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (π_h ^ (m + 1)) i_star = π_h ((π_h ^ m) i_star) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have h2 : π_u ((π_h ^ m) i_star) = (π_h ^ (-(m : ℤ))) i_star := by
      have hm1 := Equiv.Perm.congr_fun (hconj_k m) i_star
      simp only [Equiv.Perm.mul_apply, hinv_u, hπu_star, zpow_natCast] at hm1
      exact hm1
    rw [h1, ← h2]
    exact ht_k ((π_h ^ m) i_star)
  let σ : Equiv.Perm (Fin n) := π_h⁻¹
  let S_max : Finset (Fin n) := univ.filter fun j => j ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max
  have hS_max_card : #S_max = 2 ^ b := by
    have hc := card_orbit_zpowers_eq_half_of_odd_sum hb t_h π_h hordπ i_max horb_sum
    have e : {j // j ∈ S_max} ≃ MulAction.orbit (Subgroup.zpowers π_h) i_max :=
      { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hc, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have horb_inj_pow : ∀ (x : Fin n), x ∈ S_max →
      Injective (fun q : Fin (2 ^ b) => (π_h ^ q.val) x) := by
    have hinj_le : ∀ (x : Fin n), x ∈ S_max → ∀ (q₁ q₂ : Fin (2 ^ b)), q₁.val ≤ q₂.val →
        (π_h ^ q₁.val) x = (π_h ^ q₂.val) x → q₁ = q₂ := by
      intro x hx q₁ q₂ hle heq
      by_contra hne
      let step := q₂.val - q₁.val
      have hstep_pos : 0 < step := by omega
      have hstep_lt : step < 2 ^ b := by have := q₂.isLt; omega
      have hstep_fix : (π_h ^ step) x = x := by
        have h1 : (π_h ^ q₁.val) ((π_h ^ step) x) = (π_h ^ q₁.val) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, heq]
        exact (π_h ^ q₁.val).injective h1
      have hsurj : ∀ y ∈ S_max, ∃ m ∈ Finset.range step, (π_h ^ m) x = y := by
        intro y hy
        have hx' : x ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max := (mem_filter.mp hx).2
        have hy' : y ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max := (mem_filter.mp hy).2
        have hxy : y ∈ MulAction.orbit (Subgroup.zpowers π_h) x := by
          obtain ⟨gx, hgx⟩ := hx'
          obtain ⟨gy, hgy⟩ := hy'
          refine ⟨gy * gx⁻¹, ?_⟩
          change (gy.1 * gx⁻¹.1) x = y
          have hgx1 : gx.1 i_max = x := hgx
          have hgy1 : gy.1 i_max = y := hgy
          have hinv1 : gx⁻¹.1 x = i_max := by
            show (gx.1)⁻¹ x = i_max
            rw [← hgx1, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          rw [Equiv.Perm.mul_apply, hinv1, hgy1]
        obtain ⟨k, _, rfl⟩ := (mem_orbit_zpowers_iff_nat π_h (by rw [hordπ]; positivity) x y).mp hxy
        refine ⟨k % step, Finset.mem_range.mpr (Nat.mod_lt k hstep_pos), ?_⟩
        have hdiv : (π_h ^ (step * (k / step))) x = x := by
          induction (k / step) with
          | zero => simp
          | succ q ih => rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hstep_fix, ih]
        calc (π_h ^ (k % step)) x
            = (π_h ^ (k % step)) ((π_h ^ (step * (k / step))) x) := by rw [hdiv]
          _ = (π_h ^ (step * (k / step) + k % step)) x := by
                rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
          _ = (π_h ^ k) x := by rw [Nat.div_add_mod]
      have hcard_le : #S_max ≤ #(Finset.range step) := by
        have hsub : S_max ⊆ (Finset.range step).image (fun m => (π_h ^ m) x) := by
          intro y hy
          obtain ⟨m, hm, rfl⟩ := hsurj y hy
          exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [hS_max_card, Finset.card_range] at hcard_le
      omega
    intro x hx q₁ q₂ heq
    rcases Nat.le_total q₁.val q₂.val with hle | hle
    · exact hinj_le x hx q₁ q₂ hle heq
    · exact (hinj_le x hx q₂ q₁ hle heq.symm).symm
  have hsum_star_eq : (∑ q : Fin (2 ^ b), t_h ((π_h ^ q.val) i_star)) =
      ∑ k ∈ Finset.range (2 ^ b), t_h ((σ ^ k) i_max) := by
    have hinj1 := horb_inj_pow i_star (mem_filter.mpr ⟨mem_univ _, hi_star_mem⟩)
    have hmaps1 : ∀ q : Fin (2 ^ b), (π_h ^ q.val) i_star ∈ S_max := fun q => by
      simp only [S_max, mem_filter, mem_univ, true_and]
      obtain ⟨g_s, hg_s⟩ := hi_star_mem
      have hmem : π_h ^ (q.val : ℤ) ∈ Subgroup.zpowers π_h := ⟨(q.val : ℤ), rfl⟩
      refine ⟨⟨π_h ^ (q.val : ℤ), hmem⟩ * g_s, ?_⟩
      change ((π_h ^ (q.val : ℤ)) * g_s.1) i_max = (π_h ^ q.val) i_star
      have hgs1 : g_s.1 i_max = i_star := hg_s
      rw [Equiv.Perm.mul_apply, hgs1, zpow_natCast]
    have hbij1 : Bijective (fun q : Fin (2 ^ b) => (⟨(π_h ^ q.val) i_star, hmaps1 q⟩ : {j // j ∈ S_max})) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h => hinj1 (congrArg Subtype.val h), by simp [hS_max_card]⟩
    have hinj2 : Injective (fun k : Fin (2 ^ b) => (σ ^ k.val) i_max) := by
      intro k₁ k₂ heq
      have hπ_eq : ∀ q : ℕ, (σ ^ q) i_max = (π_h ^ ((2 ^ b - q % 2 ^ b) % 2 ^ b)) i_max := by
        intro q
        have hord_pow : π_h ^ (2 ^ b) = 1 := hordπ ▸ pow_orderOf_eq_one π_h
        have hq : σ ^ q = (π_h⁻¹ ^ q) := rfl
        have hlt : q % 2 ^ b < 2 ^ b := Nat.mod_lt q (by positivity)
        have hmod : (q + (2 ^ b - q % 2 ^ b) % 2 ^ b) % 2 ^ b = 0 := by
          rw [Nat.add_mod]
          by_cases h0 : q % 2 ^ b = 0
          · simp [h0]
          · have hlt2 : 2 ^ b - q % 2 ^ b < 2 ^ b := by omega
            rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2]
            have hsum_eq : q % 2 ^ b + (2 ^ b - q % 2 ^ b) = 2 ^ b := by omega
            rw [hsum_eq, Nat.mod_self]
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hmul : π_h ^ q * π_h ^ ((2 ^ b - q % 2 ^ b) % 2 ^ b) = 1 := by
          rw [← pow_add, hm, pow_mul, hord_pow, one_pow]
        have hinv_eq : π_h ^ ((2 ^ b - q % 2 ^ b) % 2 ^ b) = (π_h ^ q)⁻¹ :=
          (inv_eq_iff_mul_eq_one.mpr hmul).symm
        rw [hinv_eq, hq, ← inv_pow]
      have hmax_mem : i_max ∈ S_max := mem_filter.mpr ⟨mem_univ _, MulAction.mem_orbit_self i_max⟩
      have h1 := hπ_eq k₁.val
      have h2 := hπ_eq k₂.val
      change (σ ^ k₁.val) i_max = (σ ^ k₂.val) i_max at heq
      rw [h1, h2] at heq
      have hfin_eq := horb_inj_pow i_max hmax_mem
        (a₁ := ⟨(2 ^ b - k₁.val % 2 ^ b) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
        (a₂ := ⟨(2 ^ b - k₂.val % 2 ^ b) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩) heq
      have hval := congrArg Fin.val hfin_eq
      dsimp at hval
      have hk1 := k₁.isLt; have hk2 := k₂.isLt
      rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hval
      apply Fin.ext
      by_cases h01 : k₁.val = 0 <;> by_cases h02 : k₂.val = 0
      · omega
      · simp [h01] at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · simp [h02] at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hmaps2 : ∀ k : Fin (2 ^ b), (σ ^ k.val) i_max ∈ S_max := fun k => by
      simp only [S_max, mem_filter, mem_univ, true_and]
      have hmem : (σ ^ k.val) i_max ∈ MulAction.orbit (Subgroup.zpowers σ) i_max :=
        ⟨⟨σ ^ (k.val : ℤ), ⟨k.val, rfl⟩⟩, by simp⟩
      rwa [perm_zpowers_inv_eq] at hmem
    have hbij2 : Bijective (fun k : Fin (2 ^ b) => (⟨(σ ^ k.val) i_max, hmaps2 k⟩ : {j // j ∈ S_max})) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h => hinj2 (congrArg Subtype.val h), by simp [hS_max_card]⟩
    have hs1 : (∑ q : Fin (2 ^ b), t_h ((π_h ^ q.val) i_star)) = ∑ j : {j // j ∈ S_max}, t_h j.1 :=
      Equiv.sum_comp (Equiv.ofBijective _ hbij1) (fun j : {j // j ∈ S_max} => t_h j.1)
    have hs2 : (∑ k : Fin (2 ^ b), t_h ((σ ^ k.val) i_max)) = ∑ j : {j // j ∈ S_max}, t_h j.1 :=
      Equiv.sum_comp (Equiv.ofBijective _ hbij2) (fun j : {j // j ∈ S_max} => t_h j.1)
    rw [hs1, ← hs2, Fin.sum_univ_eq_sum_range (fun k => t_h ((σ ^ k) i_max))]
  let splitMap : Fin 2 × Fin half → Fin (2 ^ b) := fun p =>
    if p.1 = 0 then ⟨p.2.val + 1, by have := p.2.isLt; omega⟩
    else ⟨if p.2.val = 0 then 0 else 2 ^ b - p.2.val, by
      have := p.2.isLt
      split_ifs <;> omega⟩
  have hsplit_bij : Bijective splitMap := by
    refine (Fintype.bijective_iff_injective_and_card splitMap).mpr ⟨?_, ?_⟩
    · rintro ⟨a₁, m₁⟩ ⟨a₂, m₂⟩ heq
      have hv := congrArg Fin.val heq
      have hm1v := m₁.isLt; have hm2v := m₂.isLt; have hpow2 : 2 * half = 2 ^ b := h2half
      have ha1 : a₁.val = 0 ∨ a₁.val = 1 := by have := a₁.isLt; omega
      have ha2 : a₂.val = 0 ∨ a₂.val = 1 := by have := a₂.isLt; omega
      have hfin0 : ∀ x : Fin 2, x.val = 0 → x = 0 := fun x hx => Fin.ext hx
      have hfin1 : ∀ x : Fin 2, x.val = 1 → x = 1 := fun x hx => Fin.ext hx
      rcases ha1 with h10 | h11 <;> rcases ha2 with h20 | h21
      · rw [hfin0 a₁ h10, hfin0 a₂ h20] at hv ⊢
        change m₁.val + 1 = m₂.val + 1 at hv
        exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
      · rw [hfin0 a₁ h10, hfin1 a₂ h21] at hv
        change m₁.val + 1 = (if m₂.val = 0 then 0 else 2 ^ b - m₂.val) at hv
        rw [← h2half] at hv
        split_ifs at hv; omega
      · rw [hfin1 a₁ h11, hfin0 a₂ h20] at hv
        change (if m₁.val = 0 then 0 else 2 ^ b - m₁.val) = m₂.val + 1 at hv
        rw [← h2half] at hv
        split_ifs at hv; omega
      · rw [hfin1 a₁ h11, hfin1 a₂ h21] at hv ⊢
        change (if m₁.val = 0 then 0 else 2 ^ b - m₁.val) =
          (if m₂.val = 0 then 0 else 2 ^ b - m₂.val) at hv
        rw [← h2half] at hv
        refine Prod.ext rfl (Fin.ext ?_)
        dsimp only
        split_ifs at hv <;> omega
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, h2half]
  have hrhs_eq : (∑ m ∈ Finset.range half, (t_h ((π_h ^ (m + 1)) i_star) +
        t_h ((π_h ^ (-(m : ℤ))) i_star))) =
      ∑ q : Fin (2 ^ b), t_h ((π_h ^ q.val) i_star) := by
    rw [Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun m => t_h ((π_h ^ (m + 1)) i_star)),
      ← Fin.sum_univ_eq_sum_range (fun m => t_h ((π_h ^ (-(m : ℤ))) i_star))]
    have heq_neg : ∀ m : Fin half,
        (π_h ^ (-(m.val : ℤ))) i_star = (π_h ^ (if m.val = 0 then 0 else 2 ^ b - m.val)) i_star := by
      intro m
      split_ifs with hm0
      · simp [hm0]
      · have hm_lt : m.val < 2 ^ b := by have := m.isLt; omega
        have hord_pow : π_h ^ (2 ^ b) = 1 := hordπ ▸ pow_orderOf_eq_one π_h
        have h1 : (π_h ^ (-(m.val : ℤ)) * π_h ^ (m.val : ℤ)) = 1 := by
          rw [← zpow_add, neg_add_cancel, zpow_zero]
        have h2 : (π_h ^ ((2 ^ b - m.val : ℕ) : ℤ) * π_h ^ (m.val : ℤ)) = 1 := by
          rw [← zpow_add]
          have hadd : ((2 ^ b - m.val : ℕ) : ℤ) + (m.val : ℤ) = (2 ^ b : ℕ) := by omega
          rw [hadd, zpow_natCast, hord_pow]
        rw [zpow_natCast] at h2
        have heq_p : π_h ^ (-(m.val : ℤ)) = π_h ^ (2 ^ b - m.val) :=
          mul_right_cancel (h1.trans h2.symm)
        rw [heq_p]
    have hsum_neg : (∑ m : Fin half, t_h ((π_h ^ (-(m.val : ℤ))) i_star)) =
        ∑ m : Fin half, t_h ((π_h ^ (if m.val = 0 then 0 else 2 ^ b - m.val)) i_star) :=
      Finset.sum_congr rfl fun m _ => by rw [heq_neg m]
    rw [hsum_neg]
    symm
    have hcomp := Equiv.sum_comp (Equiv.ofBijective splitMap hsplit_bij)
      (fun q : Fin (2 ^ b) => t_h ((π_h ^ q.val) i_star))
    rw [← hcomp, Fintype.sum_prod_type, Fin.sum_univ_two]
    dsimp [splitMap]
  have h1_sum : t_u i_opp + t_u i_star = 1 := by
    rw [htel, hrhs_eq, hsum_star_eq, horb_sum]
  have hne01 : t_u i_opp = 1 ∨ t_u i_star = 1 := by
    revert h1_sum
    generalize t_u i_opp = a; generalize t_u i_star = c
    revert a c; decide
  rcases hne01 with hopp1 | hstar1
  · have hmem : i_opp ∈ negFixedCoords t_u π_u :=
      mem_filter.mpr ⟨mem_univ _, hπu_opp, hopp1⟩
    rw [hu_uniq, mem_singleton] at hmem
    rwa [← hmem]
  · have hmem : i_star ∈ negFixedCoords t_u π_u :=
      mem_filter.mpr ⟨mem_univ _, hπu_star, hstar1⟩
    rw [hu_uniq, mem_singleton] at hmem
    rwa [← hmem]

/-- Unconditional Theorem R12(4): In every non-power-of-`2` dimension `2 ^ (r - 1) < n < 2 ^ r`
(`2 ≤ r`), if `h = affine t_h π_h` and `s = affine t_s π_s` generate an active maximal dihedral
subgroup (`orderOf h = 2 ^ r`, `s ^ 2 = (h * s) ^ 2 = 1`, `negFixedCoords s = {i₀}`,
`negFixedCoords (h * s) = {i₁}`), then no `g ∈ normalizer_{B n}(⟨h⟩)` conjugates `s` to `h * s`. -/
theorem non_self_dual_maximal_dihedral_unconditional {n r : ℕ}
    (hr : 2 ≤ r) (hn_lo : 2 ^ (r - 1) < n) (hn_hi : n < 2 ^ r)
    (t_h t_s : V n) (π_h π_s : Equiv.Perm (Fin n))
    (hord_h : orderOf (affine t_h π_h) = 2 ^ r)
    (hs2 : affine t_s π_s * affine t_s π_s = 1)
    (hhs2 : affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) *
      affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) = 1)
    (i₀ i₁ : Fin n)
    (hs_uniq : negFixedCoords t_s π_s = {i₀})
    (hhs_uniq : negFixedCoords (t_h + t_s ∘ π_h.symm) (π_h * π_s) = {i₁})
    (g : B n)
    (hnorm : g ∈ Subgroup.normalizer
      (Subgroup.zpowers (⟨affine t_h π_h, t_h, π_h, rfl⟩ : B n) : Set (B n))) :
    g * ⟨affine t_s π_s, t_s, π_s, rfl⟩ * g⁻¹ ≠
      ⟨affine (t_h + t_s ∘ π_h.symm) (π_h * π_s), _, _, rfl⟩ := by
  classical
  have hordπ : orderOf π_h = 2 ^ (r - 1) :=
    orderOf_perm_eq_half_of_maximal_affine hr hn_lo hn_hi t_h π_h hord_h
  have hr1 : 1 ≤ r - 1 := by omega
  have hnot1 : (affine t_h π_h) ^ (2 ^ (r - 1)) ≠ 1 := by
    intro hpow
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [hord_h] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd
    omega
  have hex_i : ∃ i_max : Fin n,
      (∑ k ∈ Finset.range (2 ^ (r - 1)), t_h (((π_h⁻¹ ^ k) : Equiv.Perm (Fin n)) i_max)) = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin n,
        (∑ k ∈ Finset.range (2 ^ (r - 1)), t_h (((π_h⁻¹ ^ k) : Equiv.Perm (Fin n)) i)) = 0 := by
      intro i
      have hne := hnone i
      revert hne
      generalize (∑ k ∈ Finset.range (2 ^ (r - 1)), t_h (((π_h⁻¹ ^ k) : Equiv.Perm (Fin n)) i)) = b
      revert b; decide
    apply hnot1
    refine Equiv.ext fun x => ?_
    ext i
    rw [Equiv.Perm.one_apply, affine_pow_apply, hzero i, zero_add]
    have hinv_pow : π_h⁻¹ ^ (2 ^ (r - 1)) = 1 := by
      rw [← orderOf_inv π_h] at hordπ
      exact hordπ ▸ pow_orderOf_eq_one π_h⁻¹
    rw [hinv_pow, Equiv.Perm.one_apply]
  obtain ⟨i_max, hi_max_sum⟩ := hex_i
  have horb_max_card : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i_max) = 2 ^ (r - 1) :=
    card_orbit_zpowers_eq_half_of_odd_sum hr1 t_h π_h hordπ i_max hi_max_sum
  have hπs2 : π_s * π_s = 1 := ((affine_mul_self_eq_one_iff t_s π_s).mp hs2).2
  have hπhs2 : (π_h * π_s) * (π_h * π_s) = 1 :=
    ((affine_mul_self_eq_one_iff _ (π_h * π_s)).mp hhs2).2
  have hπs_id : ∀ z, π_s (π_s z) = z := fun z => by
    change (π_s * π_s) z = z; rw [hπs2]; rfl
  have hinv_s : π_s⁻¹ = π_s := inv_eq_iff_mul_eq_one.mpr hπs2
  have hconj_step : ∀ k : ℤ, ∀ z : Fin n, π_s ((π_h ^ k) z) = (π_h ^ (-k)) (π_s z) := by
    intro k z
    have hconj_perm := dihedral_perm_conj_inv π_h π_s hπs2 hπhs2
    have h1 := Equiv.Perm.congr_fun (hconj_perm k) (π_s z)
    simp only [Equiv.Perm.mul_apply, hinv_s, hπs_id] at h1
    exact h1
  have hπs_card : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) (π_s i_max)) = 2 ^ (r - 1) := by
    have e : MulAction.orbit (Subgroup.zpowers π_h) i_max ≃
        MulAction.orbit (Subgroup.zpowers π_h) (π_s i_max) :=
      { toFun := fun x => ⟨π_s x.1, by
          obtain ⟨⟨_, ⟨k, rfl⟩⟩, hx_eq⟩ := x.2
          change (π_h ^ k) i_max = x.1 at hx_eq
          refine ⟨⟨π_h ^ (-k), ⟨-k, rfl⟩⟩, ?_⟩
          change (π_h ^ (-k)) (π_s i_max) = π_s x.1
          rw [← hx_eq, hconj_step k i_max]⟩
        invFun := fun y => ⟨π_s y.1, by
          obtain ⟨⟨_, ⟨k, rfl⟩⟩, hy_eq⟩ := y.2
          change (π_h ^ k) (π_s i_max) = y.1 at hy_eq
          refine ⟨⟨π_h ^ (-k), ⟨-k, rfl⟩⟩, ?_⟩
          change (π_h ^ (-k)) i_max = π_s y.1
          rw [← hy_eq, hconj_step k (π_s i_max), hπs_id]⟩
        left_inv := fun x => Subtype.ext (hπs_id x.1)
        right_inv := fun y => Subtype.ext (hπs_id y.1) }
    rw [← horb_max_card, Nat.card_congr e.symm]
  have hπs_orb : π_s i_max ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max := by
    by_contra hnot
    let S0 : Finset (Fin n) := univ.filter fun j => j ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max
    let S1 : Finset (Fin n) := univ.filter fun j => j ∈ MulAction.orbit (Subgroup.zpowers π_h) (π_s i_max)
    have hS0 : #S0 = 2 ^ (r - 1) := by
      have e : {j // j ∈ S0} ≃ MulAction.orbit (Subgroup.zpowers π_h) i_max :=
        { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← horb_max_card, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hS1 : #S1 = 2 ^ (r - 1) := by
      have e : {j // j ∈ S1} ≃ MulAction.orbit (Subgroup.zpowers π_h) (π_s i_max) :=
        { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← hπs_card, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]
      intro j _ hj0 hj1
      obtain ⟨g₀, hg₀⟩ := hj0
      obtain ⟨g₁, hg₁⟩ := hj1
      refine hnot ⟨g₁⁻¹ * g₀, ?_⟩
      change (g₁⁻¹.1 * g₀.1) i_max = π_s i_max
      have h0 : g₀.1 i_max = j := hg₀
      have h1 : g₁.1 (π_s i_max) = j := hg₁
      have hinv1 : g₁⁻¹.1 j = π_s i_max := by
        show (g₁.1)⁻¹ j = π_s i_max
        rw [← h1, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      rw [Equiv.Perm.mul_apply, h0, hinv1]
    have hle : #(S0 ∪ S1) ≤ n := (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
    rw [Finset.card_union_of_disjoint hdisj, hS0, hS1] at hle
    have h2pow : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
      omega
    omega
  obtain ⟨c, _, hc_eq⟩ :=
    (mem_orbit_zpowers_iff_nat π_h (by rw [hordπ]; positivity) i_max (π_s i_max)).mp hπs_orb
  have hshs : affine t_h π_h * affine t_s π_s * affine t_h π_h = affine t_s π_s := by
    have hhs_aff : affine t_h π_h * affine t_s π_s = affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) :=
      affine_mul t_h t_s π_h π_s
    rw [← hhs_aff] at hhs2
    calc affine t_h π_h * affine t_s π_s * affine t_h π_h
        = affine t_h π_h * affine t_s π_s * affine t_h π_h * (affine t_s π_s * affine t_s π_s) := by
            rw [hs2, mul_one]
      _ = (affine t_h π_h * affine t_s π_s) * (affine t_h π_h * affine t_s π_s) * affine t_s π_s := by
            simp only [mul_assoc]
      _ = affine t_s π_s := by rw [hhs2, one_mul]
  have horb_max : Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₀) = 2 ^ (r - 1) ∨
      Nat.card (MulAction.orbit (Subgroup.zpowers π_h) i₁) = 2 ^ (r - 1) := by
    have hcard_mem : ∀ x, x ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max →
        Nat.card (MulAction.orbit (Subgroup.zpowers π_h) x) = 2 ^ (r - 1) := by
      intro x hx
      rw [← horb_max_card]
      have horb_eq : MulAction.orbit (Subgroup.zpowers π_h) x =
          MulAction.orbit (Subgroup.zpowers π_h) i_max := MulAction.orbit_eq_iff.mpr hx
      exact Nat.card_congr
        { toFun := fun y => ⟨y.1, horb_eq ▸ y.2⟩
          invFun := fun y => ⟨y.1, horb_eq.symm ▸ y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hev | hodd
    · left
      let d := c / 2
      have hc2 : 2 * d = c := by omega
      have hi₀_orb : i₀ ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max :=
        negFixed_in_max_orbit_of_dihedral_even hr1 t_h t_s π_h π_s hordπ hs2 hshs i_max i₀
          hi_max_sum (by rw [hc2, hc_eq]) hs_uniq
      exact hcard_mem i₀ hi₀_orb
    · right
      let d := (c + 1) / 2
      have hc2 : 2 * d = c + 1 := by omega
      have hhs_even : (π_h * π_s) i_max = (π_h ^ (2 * d : ℕ)) i_max := by
        rw [Equiv.Perm.mul_apply, ← hc_eq, hc2, pow_succ', Equiv.Perm.mul_apply]
      have hconj_hs : affine t_h π_h * affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) * affine t_h π_h =
          affine (t_h + t_s ∘ π_h.symm) (π_h * π_s) := by
        rw [← affine_mul t_h t_s π_h π_s]
        calc affine t_h π_h * (affine t_h π_h * affine t_s π_s) * affine t_h π_h
            = affine t_h π_h * (affine t_h π_h * affine t_s π_s * affine t_h π_h) := by group
          _ = affine t_h π_h * affine t_s π_s := by rw [hshs]
      have hi₁_orb : i₁ ∈ MulAction.orbit (Subgroup.zpowers π_h) i_max :=
        negFixed_in_max_orbit_of_dihedral_even hr1 t_h (t_h + t_s ∘ π_h.symm) π_h (π_h * π_s)
          hordπ hhs2 hconj_hs i_max i₁ hi_max_sum hhs_even hhs_uniq
      exact hcard_mem i₁ hi₁_orb
  exact non_self_dual_maximal_dihedral (by omega) hn_lo hn_hi t_h t_s π_h π_s hordπ hs2 hhs2
    i₀ i₁ hs_uniq hhs_uniq horb_max g hnorm

/-! ### Theorem R15: Automorphisms, divisibility, and recursive facet bijection for Hamiltonian paths -/

/-- The undirected Hamiltonian paths of `Q_n`, as a type. -/
abbrev UndirHamPath (n : ℕ) := {P : Finset (Sym2 (V n)) // P ∈ undirHamPaths n}

theorem pathEdgesOf_trans {n : ℕ} (p : Fin (2 ^ n) ≃ V n) (g : Equiv.Perm (V n)) :
    pathEdgesOf (p.trans g) = (pathEdgesOf p).image (Sym2.map g) := by
  classical
  simp only [pathEdgesOf, image_image]
  apply image_congr
  intro i _
  simp

theorem isDirHamPath_trans {n : ℕ} {p : Fin (2 ^ n) ≃ V n} (hp : IsDirHamPath n p)
    {g : Equiv.Perm (V n)} (hg : g ∈ B n) : IsDirHamPath n (p.trans g) := by
  intro k hk
  change (cube n).Adj (g (p ⟨k, Nat.lt_of_succ_lt hk⟩)) (g (p ⟨k + 1, hk⟩))
  exact (adj_iff_of_mem_B hg _ _).mpr (hp k hk)

theorem image_mem_undirHamPaths {n : ℕ} {g : Equiv.Perm (V n)} (hg : g ∈ B n)
    {P : Finset (Sym2 (V n))} (hP : P ∈ undirHamPaths n) :
    P.image (Sym2.map g) ∈ undirHamPaths n := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hP
  have hp' : IsDirHamPath n p := (mem_filter.mp hp).2
  rw [← pathEdgesOf_trans p g]
  exact mem_image.mpr ⟨p.trans g, mem_filter.mpr ⟨mem_univ _, isDirHamPath_trans hp' hg⟩, rfl⟩

instance (n : ℕ) : MulAction (B n) (UndirHamPath n) where
  smul g P := ⟨P.1.image (Sym2.map (g : Equiv.Perm (V n))), image_mem_undirHamPaths g.2 P.2⟩
  one_smul P := by
    apply Subtype.ext
    show P.1.image _ = P.1
    simp [Sym2.map_id]
  mul_smul g h P := by
    apply Subtype.ext
    show P.1.image _ = (P.1.image _).image _
    rw [image_image, ← Sym2.map_comp]
    rfl

/-- Number of `B n`-orbits on undirected Hamiltonian paths `UndirHamPath n` with stabilizer order `s`. -/
def pathOrbitsWithStabCard (n s : ℕ) : ℕ := by
  classical
  exact #(Finset.univ.filter fun ω : MulAction.orbitRel.Quotient (B n) (UndirHamPath n) =>
    Nat.card (stabilizer (B n) ω.out) = s)

/-- Theorem R15(1): For `1 ≤ n`, every undirected Hamiltonian path `P` has stabilizer order
dividing `2`, and any non-identity `g ∈ stabilizer (B n) P` reverses `P` (`p.trans g.1 = revFinEquiv p`),
is an involution acting freely on `V n`, and has `#(negFixedCoords t π) = 1`. -/
theorem card_stabilizer_undirHamPath_dvd_two {n : ℕ} (hn : 1 ≤ n) (P : UndirHamPath n) :
    Nat.card (stabilizer (B n) P) ∣ 2 := by
  classical
  obtain ⟨p, _, hp_eq⟩ := mem_image.mp P.2
  let S := stabilizer (B n) P
  let idx : S → Fin 2 := fun g =>
    if (p.trans (g.1.1 : Equiv.Perm (V n)) = p) then 0 else 1
  have hinj : Injective idx := by
    intro g₁ g₂ heq
    have hcase : ∀ g : S, p.trans (g.1.1 : Equiv.Perm (V n)) = p ∨
        p.trans (g.1.1 : Equiv.Perm (V n)) = revFinEquiv p := by
      intro g
      have hgP : (pathEdgesOf (p.trans (g.1.1 : Equiv.Perm (V n)))) = pathEdgesOf p := by
        rw [pathEdgesOf_trans, hp_eq]
        exact congrArg Subtype.val g.2
      exact (pathEdgesOf_eq_iff hn p (p.trans (g.1.1 : Equiv.Perm (V n)))).mp hgP.symm
    have hperm_eq : ∀ g₁ g₂ : S,
        p.trans (g₁.1.1 : Equiv.Perm (V n)) = p.trans (g₂.1.1 : Equiv.Perm (V n)) → g₁ = g₂ := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      refine Equiv.ext fun x => ?_
      obtain ⟨k, rfl⟩ := p.surjective x
      exact Equiv.congr_fun hab k
    rcases hcase g₁ with h1 | h1 <;> rcases hcase g₂ with h2 | h2
    · exact hperm_eq g₁ g₂ (h1.trans h2.symm)
    · exfalso
      simp only [idx, h1, ↓reduceIte] at heq
      by_cases h2p : p.trans (g₂.1.1 : Equiv.Perm (V n)) = p
      · exact absurd (hperm_eq g₁ g₂ (h1.trans h2p.symm)) (by
          rw [h2p] at h2
          have h0 := Equiv.congr_fun h2 ⟨0, by positivity⟩
          dsimp [revFinEquiv] at h0
          rw [Fin.revPerm_apply] at h0
          have hv := congrArg Fin.val (p.injective h0)
          rw [Fin.val_rev] at hv
          have h2n : 2 ≤ 2 ^ n :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          dsimp at hv; omega)
      · simp [h2p] at heq
    · exfalso
      by_cases h1p : p.trans (g₁.1.1 : Equiv.Perm (V n)) = p
      · rw [h1p] at h1
        have h0 := Equiv.congr_fun h1 ⟨0, by positivity⟩
        dsimp [revFinEquiv] at h0
        rw [Fin.revPerm_apply] at h0
        have hv := congrArg Fin.val (p.injective h0)
        rw [Fin.val_rev] at hv
        have h2n : 2 ≤ 2 ^ n :=
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        dsimp at hv; omega
      · simp only [idx, h1p, ↓reduceIte, h2] at heq
        simp at heq
    · exact hperm_eq g₁ g₂ (h1.trans h2.symm)
  have hle : Nat.card S ≤ 2 := by
    have := Nat.card_le_card_of_injective idx hinj
    simpa [Nat.card_fin] using this
  have hpos : 0 < Nat.card S := Nat.card_pos
  rcases (by omega : Nat.card S = 1 ∨ Nat.card S = 2) with h1 | h2
  · rw [h1]; exact one_dvd 2
  · rw [h2]

theorem path_stabilizer_involution_negFixed_eq_one {n : ℕ} (hn : 1 ≤ n) (P : UndirHamPath n)
    (g : stabilizer (B n) P) (hg1 : g ≠ 1) (t : V n) (π : Equiv.Perm (Fin n))
    (hgt : g.1.1 = affine t π) :
    g * g = 1 ∧ (∀ x : V n, g.1.1 x ≠ x) ∧ #(negFixedCoords t π) = 1 := by
  classical
  obtain ⟨p, hp_mem, hp_eq⟩ := mem_image.mp P.2
  have hp : IsDirHamPath n p := (mem_filter.mp hp_mem).2
  have htr : pathEdgesOf (p.trans (g.1.1 : Equiv.Perm (V n))) = pathEdgesOf p := by
    rw [pathEdgesOf_trans, hp_eq]
    exact congrArg Subtype.val g.2
  have hrev : p.trans (g.1.1 : Equiv.Perm (V n)) = revFinEquiv p := by
    rcases (pathEdgesOf_eq_iff hn p (p.trans (g.1.1 : Equiv.Perm (V n)))).mp htr.symm with hid | hr
    · exfalso; apply hg1
      apply Subtype.ext; apply Subtype.ext
      refine Equiv.ext fun x => ?_
      obtain ⟨k, rfl⟩ := p.surjective x
      exact Equiv.congr_fun hid k
    · exact hr
  have hg_apply : ∀ k : Fin (2 ^ n), g.1.1 (p k) = p (Fin.revPerm k) := fun k =>
    Equiv.congr_fun hrev k
  have hg2 : g * g = 1 := by
    apply Subtype.ext; apply Subtype.ext
    refine Equiv.ext fun x => ?_
    obtain ⟨k, rfl⟩ := p.surjective x
    change g.1.1 (g.1.1 (p k)) = p k
    rw [hg_apply k, hg_apply (Fin.revPerm k)]
    simp
  have h2pow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hfree : ∀ x : V n, g.1.1 x ≠ x := by
    intro x hfix
    obtain ⟨k, rfl⟩ := p.surjective x
    rw [hg_apply k] at hfix
    have hk := congrArg Fin.val (p.injective hfix)
    rw [Fin.revPerm_apply, Fin.val_rev] at hk
    omega
  have h2 : affine t π * affine t π = 1 := by
    have hsq : g.1.1 * g.1.1 = 1 := by
      have := congrArg (fun s : stabilizer (B n) P => (s.1.1 : Equiv.Perm (V n))) hg2
      simpa using this
    rwa [hgt] at hsq
  obtain ⟨_, hπ2⟩ := (affine_mul_self_eq_one_iff t π).mp h2
  have hπ_inv : π.symm = π := inv_eq_iff_mul_eq_one.mpr hπ2
  have hfree' : ∀ x : V n, affine t π x ≠ x := fun x => hgt ▸ hfree x
  have hge1 : 1 ≤ #(negFixedCoords t π) :=
    Finset.card_pos.mpr ((affine_involution_free_iff t π h2).mp hfree')
  have hpos_half : 0 < 2 ^ (n - 1) := by positivity
  let k₀ : ℕ := 2 ^ (n - 1) - 1
  have hk₀1 : k₀ + 1 < 2 ^ n := by omega
  have hadj : hammingDist (p ⟨k₀, Nat.lt_of_succ_lt hk₀1⟩) (p ⟨k₀ + 1, hk₀1⟩) = 1 := hp k₀ hk₀1
  have hrev_k₀ : Fin.revPerm ⟨k₀, Nat.lt_of_succ_lt hk₀1⟩ = ⟨k₀ + 1, hk₀1⟩ := by
    ext; rw [Fin.revPerm_apply, Fin.val_rev]; dsimp [k₀]; omega
  have hg_k₀ : affine t π (p ⟨k₀, Nat.lt_of_succ_lt hk₀1⟩) = p ⟨k₀ + 1, hk₀1⟩ := by
    rw [← hgt, hg_apply, hrev_k₀]
  rw [← hg_k₀] at hadj
  have hsub : negFixedCoords t π ⊆
      Finset.univ.filter (fun i : Fin n =>
        p ⟨k₀, Nat.lt_of_succ_lt hk₀1⟩ i ≠ affine t π (p ⟨k₀, Nat.lt_of_succ_lt hk₀1⟩) i) := by
    intro i hi
    simp only [negFixedCoords, mem_filter, mem_univ, true_and] at hi
    simp only [mem_filter, mem_univ, true_and, affine_apply, Pi.add_apply, comp_apply, hπ_inv,
      hi.1, hi.2]
    intro heq
    have : (1 : ZMod 2) = 0 := by linear_combination -heq
    exact one_ne_zero this
  have hle1 : #(negFixedCoords t π) ≤ 1 := by
    have hcard := Finset.card_le_card hsub
    simpa [hammingDist] using hcard.trans_eq hadj
  exact ⟨hg2, hfree, by omega⟩

/-- Theorem R15(2), orbit decomposition for undirected Hamiltonian paths (`1 ≤ n`). -/
theorem undirPaths_eq_orbit_sum {n : ℕ} (hn : 1 ≤ n) :
    undirPaths n = 2 ^ (n - 1) * Nat.factorial n *
      (pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1) := by
  classical
  let Q := MulAction.orbitRel.Quotient (B n) (UndirHamPath n)
  let st : Q → ℕ := fun ω => Nat.card (stabilizer (B n) ω.out)
  have hX : undirPaths n = Fintype.card (UndirHamPath n) := by
    rw [Fintype.card_coe]; rfl
  rw [hX, MulAction.card_eq_sum_card_group_div_card_stabilizer (B n) (UndirHamPath n)]
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hBn : Fintype.card (B n) = (2 ^ (n - 1) * Nat.factorial n) * 2 := by
    rw [← Nat.card_eq_fintype_card, card_B n, h2pow]
    ring
  have hcases : ∀ ω : Q, st ω = 1 ∨ st ω = 2 := by
    intro ω
    have hd : st ω ∣ 2 := card_stabilizer_undirHamPath_dvd_two hn ω.out
    have hpos : 0 < st ω := Nat.card_pos
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega
  have hterm : ∀ ω : Q, Fintype.card (B n) / Fintype.card (stabilizer (B n) ω.out) =
      (2 ^ (n - 1) * Nat.factorial n) *
        ((if st ω = 2 then 1 else 0) + 2 * (if st ω = 1 then 1 else 0)) := by
    intro ω
    rw [hBn, ← Nat.card_eq_fintype_card]
    change ((2 ^ (n - 1) * Nat.factorial n) * 2) / st ω = _
    rcases hcases ω with h1 | h2
    · rw [h1]; simp
    · rw [h2]; simp [Nat.mul_div_left _ (by norm_num : 0 < 2)]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcnt : ∀ s : ℕ, (∑ ω : Q, if st ω = s then (1 : ℕ) else 0) = pathOrbitsWithStabCard n s := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  rw [hcnt 2, hcnt 1]

/-- Theorem R15(2), orbit decomposition for directed Hamiltonian paths (`1 ≤ n`). -/
theorem dirPaths_eq_orbit_sum {n : ℕ} (hn : 1 ≤ n) :
    dirPaths n = 2 ^ n * Nat.factorial n *
      (pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1) := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [dirPaths_eq_two_mul_undirPaths hn, undirPaths_eq_orbit_sum hn]
  rw [h2pow]; ring

/-- Theorem R15(3): Universal divisibilities for undirected, directed, zero-rooted, and
non-cycle Hamiltonian paths of `Q_n`. -/
theorem two_pow_pred_mul_factorial_dvd_undirPaths {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) * Nat.factorial n ∣ undirPaths n :=
  ⟨pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1, undirPaths_eq_orbit_sum hn⟩

theorem two_pow_mul_factorial_dvd_dirPaths {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n * Nat.factorial n ∣ dirPaths n :=
  ⟨pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1, dirPaths_eq_orbit_sum hn⟩

theorem factorial_dvd_dirPathsFromZero {n : ℕ} (hn : 1 ≤ n) :
    Nat.factorial n ∣ dirPathsFromZero n := by
  obtain ⟨k, hk⟩ := two_pow_mul_factorial_dvd_dirPaths hn
  rw [dirPaths_eq_two_pow_mul_from_zero] at hk
  have h2pos : 0 < 2 ^ n := by positivity
  refine ⟨k, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left h2pos (by linear_combination hk)

theorem two_pow_mul_factorial_dvd_nonCycleDirPaths {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n * Nat.factorial n ∣ nonCycleDirPaths n := by
  have hdir := two_pow_mul_factorial_dvd_dirPaths (by omega : 1 ≤ n)
  have hcyc : 2 ^ n * Nat.factorial n ∣ 2 ^ (n + 1) * a n := by
    obtain ⟨k, hk⟩ := two_pow_mul_factorial_dvd_sharp hn
    have hclog : Nat.clog 2 n + 1 ≤ n := clog_two_add_one_le hn
    have hdvd_pow : 2 ^ (Nat.clog 2 n + 1) ∣ 2 ^ (n + 1) := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hdvd_pow
    refine ⟨k * m, ?_⟩
    calc 2 ^ (n + 1) * a n = a n * (2 ^ (Nat.clog 2 n + 1) * m) := by rw [hm, mul_comm]
      _ = (a n * 2 ^ (Nat.clog 2 n + 1)) * m := by ring
      _ = ((2 ^ n * Nat.factorial n) * k) * m := by rw [hk]
      _ = (2 ^ n * Nat.factorial n) * (k * m) := by ring
  rw [dirPaths_eq_nonCycleDirPaths_add (by omega : 2 ≤ n)] at hdir
  exact (Nat.dvd_add_left hcyc).mp hdir

/-- Theorem R15(4): Parity criterion `2^n n! ∣ A284673(n) ↔ Even P_2(n)` and
`2^(n+1) n! ∣ A091299(n) ↔ Even P_2(n)` for all `1 ≤ n`. -/
theorem two_pow_mul_factorial_dvd_undirPaths_iff {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n * Nat.factorial n ∣ undirPaths n ↔ Even (pathOrbitsWithStabCard n 2) := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpos : 0 < 2 ^ (n - 1) * Nat.factorial n := by positivity
  rw [undirPaths_eq_orbit_sum hn, h2pow, Nat.even_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : 2 ^ (n - 1) * Nat.factorial n * (pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1) =
        2 ^ (n - 1) * Nat.factorial n * (2 * k) := by
      calc 2 ^ (n - 1) * Nat.factorial n * (pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1)
          = 2 * 2 ^ (n - 1) * Nat.factorial n * k := hk
        _ = 2 ^ (n - 1) * Nat.factorial n * (2 * k) := by ring
    have hdiv : 2 * k = pathOrbitsWithStabCard n 2 + 2 * pathOrbitsWithStabCard n 1 :=
      (Nat.eq_of_mul_eq_mul_left hpos hk').symm
    omega
  · intro hev
    obtain ⟨m, hm⟩ : ∃ m, pathOrbitsWithStabCard n 2 = 2 * m :=
      ⟨pathOrbitsWithStabCard n 2 / 2, by omega⟩
    rw [hm]
    refine ⟨m + pathOrbitsWithStabCard n 1, ?_⟩
    ring

theorem two_pow_succ_mul_factorial_dvd_dirPaths_iff {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n + 1) * Nat.factorial n ∣ dirPaths n ↔ Even (pathOrbitsWithStabCard n 2) := by
  rw [dirPaths_eq_two_mul_undirPaths hn, pow_succ']
  have h2pow : 2 * 2 ^ n * Nat.factorial n = 2 * (2 ^ n * Nat.factorial n) := by ring
  rw [h2pow, Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)]
  exact two_pow_mul_factorial_dvd_undirPaths_iff hn

/-- Reflected Gray-code doubling for directed paths: sends `p : Fin (2 ^ n) ≃ V n` to the
Hamiltonian path of `Q_{n+1}` traversing `(0, p 0), ..., (0, p (2^n - 1)), (1, p (2^n - 1)), ...,
(1, p 0)`. -/
def doubleDirPath {n : ℕ} (p : Fin (2 ^ n) ≃ V n) : Fin (2 ^ (n + 1)) ≃ V (n + 1) :=
  (zmodEquivFin (2 ^ (n + 1))).symm.trans (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p))

theorem doubleDirPath_isDirHamPath {n : ℕ} {p : Fin (2 ^ n) ≃ V n} (hp : IsDirHamPath n p) :
    IsDirHamPath (n + 1) (doubleDirPath p) := by
  have hcyc := doubleDirHamPath_isHamSeq hp
  intro k hk
  change (cube (n + 1)).Adj
    (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) ((zmodEquivFin (2 ^ (n + 1))).symm ⟨k, _⟩))
    (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) ((zmodEquivFin (2 ^ (n + 1))).symm ⟨k + 1, hk⟩))
  have hcast : ((k + 1 : ℕ) : ZMod (2 ^ (n + 1))) = ((k : ℕ) : ZMod (2 ^ (n + 1))) + 1 := by
    push_cast; rfl
  change (cube (n + 1)).Adj
    (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) ((k : ℕ) : ZMod (2 ^ (n + 1))))
    (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) (((k + 1 : ℕ) : ZMod (2 ^ (n + 1)))))
  rw [hcast]
  exact hcyc (k : ZMod (2 ^ (n + 1)))

theorem pathEdgesOf_doubleDirPath_fixed_reflZero {n : ℕ} (p : Fin (2 ^ n) ≃ V n) :
    (by classical exact (pathEdgesOf (doubleDirPath p)).image (Sym2.map (reflZero n))) =
      pathEdgesOf (doubleDirPath p) := by
  classical
  have htr : (doubleDirPath p).trans (reflZero n) = revFinEquiv (doubleDirPath p) := by
    refine Equiv.ext fun k => ?_
    dsimp [doubleDirPath, revFinEquiv]
    change reflZero n (doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) (k.val : ZMod (2 ^ (n + 1)))) =
      doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) ((k.rev.val : ℕ) : ZMod (2 ^ (n + 1)))
    rw [reflZero_doubleHamSeq]
    congr 1
    apply ZMod.val_injective (2 ^ (n + 1))
    rw [val_neg_one_sub, ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt k.rev.isLt,
      Fin.val_rev]
    have hlt := k.isLt
    omega
  rw [← pathEdgesOf_trans, htr, pathEdgesOf_rev]

theorem doubleDirPath_zero_head {n : ℕ} (p : Fin (2 ^ n) ≃ V n) {k : ℕ} (hk : k < 2 ^ n) :
    doubleDirPath p ⟨k, by rw [pow_succ]; omega⟩ = Fin.cons 0 (p ⟨k, hk⟩) := by
  have hk2 : k < 2 ^ (n + 1) := by rw [pow_succ]; omega
  change doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) (k : ZMod (2 ^ (n + 1))) =
    (Fin.cons 0 (p ⟨k, hk⟩) : V (n + 1))
  have hval : (k : ZMod (2 ^ (n + 1))).val = k := ZMod.val_natCast_of_lt hk2
  simp only [doubleHamSeq, Equiv.coe_fn_mk, hval, hk, ↓reduceIte]
  change (Fin.cons 0 (p (zmodEquivFin (2 ^ n) (k : ZMod (2 ^ n)))) : V (n + 1)) =
    (Fin.cons 0 (p ⟨k, hk⟩) : V (n + 1))
  rw [zmodEquivFin_natCast hk]

theorem doubleDirPath_rev_head {n : ℕ} (p : Fin (2 ^ n) ≃ V n) {k : ℕ}
    (hk0 : ¬ (k < 2 ^ n)) (hk : k < 2 ^ (n + 1)) :
    doubleDirPath p ⟨k, hk⟩ =
      Fin.cons 1 (p ⟨2 ^ (n + 1) - 1 - k, by rw [pow_succ] at hk; omega⟩) := by
  change doubleHamSeq ((zmodEquivFin (2 ^ n)).trans p) (k : ZMod (2 ^ (n + 1))) = _
  have hval : (k : ZMod (2 ^ (n + 1))).val = k := ZMod.val_natCast_of_lt hk
  simp only [doubleHamSeq, Equiv.coe_fn_mk, hval, hk0, ↓reduceIte]
  have hu : 2 ^ (n + 1) - 1 - k < 2 ^ n := by rw [pow_succ] at hk; omega
  change (Fin.cons 1 (p (zmodEquivFin (2 ^ n) ((2 ^ (n + 1) - 1 - k : ℕ) : ZMod (2 ^ n)))) : V (n + 1)) =
    (Fin.cons 1 (p ⟨2 ^ (n + 1) - 1 - k, hu⟩) : V (n + 1))
  rw [zmodEquivFin_natCast hu]

theorem exists_doubleDirPath_of_fixed_reflZero {n : ℕ} (hn : 1 ≤ n)
    {P : Finset (Sym2 (V (n + 1)))} (hP : P ∈ undirHamPaths (n + 1))
    (hfix : (by classical exact P.image (Sym2.map (reflZero n))) = P) :
    ∃ p ∈ dirHamPaths n, P = pathEdgesOf (doubleDirPath p) := by
  classical
  obtain ⟨q, hq_mem, rfl⟩ := mem_image.mp hP
  have hq : IsDirHamPath (n + 1) q := (mem_filter.mp hq_mem).2
  have hq_tr : pathEdgesOf (q.trans (reflZero n)) = pathEdgesOf q := by
    rw [pathEdgesOf_trans, hfix]
  have hq_rev : q.trans (reflZero n) = revFinEquiv q := by
    rcases (pathEdgesOf_eq_iff (by omega : 1 ≤ n + 1) q (q.trans (reflZero n))).mp hq_tr.symm with
      hid | hr
    · exfalso
      have h0 := Equiv.congr_fun hid 0
      change reflZero n (q 0) = q 0 at h0
      have hcons : q 0 = Fin.cons ((q 0) 0) (Fin.tail (q 0)) := (Fin.cons_self_tail _).symm
      rw [hcons, reflZero_cons] at h0
      have h0' := congrFun h0 0
      simp only [Fin.cons_zero] at h0'
      revert h0'; generalize (q 0) 0 = b; revert b; decide
    · exact hr
  have hrefl_q : ∀ k : Fin (2 ^ (n + 1)), reflZero n (q k) = q (Fin.revPerm k) :=
    fun k => Equiv.congr_fun hq_rev k
  have hconst_half : ∀ (q' : Fin (2 ^ (n + 1)) ≃ V (n + 1)),
      IsDirHamPath (n + 1) q' → (∀ k, reflZero n (q' k) = q' (Fin.revPerm k)) →
      ∀ j : ℕ, (hj : j < 2 ^ n) → (q' ⟨j, by rw [pow_succ]; omega⟩) 0 = (q' 0) 0 := by
    intro q' hq' hr' j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj1
      have hj : j < 2 ^ n := Nat.lt_of_succ_lt hj1
      rw [← ih hj]
      by_contra hne0
      have hj1_lt : j + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have hadj : hammingDist (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) (q' ⟨j + 1, hj1_lt⟩) = 1 :=
        hq' j hj1_lt
      have hcons_eq : ∀ v : V (n + 1), v = Fin.cons (v 0) (Fin.tail v) :=
        fun v => (Fin.cons_self_tail v).symm
      rw [hcons_eq (q' ⟨j, _⟩), hcons_eq (q' ⟨j + 1, _⟩), hammingDist_cons] at hadj
      have hne_sym : (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) 0 ≠ (q' ⟨j + 1, hj1_lt⟩) 0 := Ne.symm hne0
      have hite : (if (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) 0 ≠
          (q' ⟨j + 1, hj1_lt⟩) 0 then 1 else 0) = 1 := by split_ifs; rfl
      rw [hite] at hadj
      have htail_eq : Fin.tail (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) = Fin.tail (q' ⟨j + 1, hj1_lt⟩) :=
        hammingDist_eq_zero.mp (by omega)
      have h0_flip : (q' ⟨j + 1, hj1_lt⟩) 0 = 1 + (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) 0 := by
        revert hne0
        generalize (q' ⟨j + 1, hj1_lt⟩) 0 = a
        generalize (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) 0 = b
        revert a b; decide
      have hy_eq : q' ⟨j + 1, hj1_lt⟩ = reflZero n (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩) := by
        rw [hcons_eq (q' ⟨j, Nat.lt_of_succ_lt hj1_lt⟩), reflZero_cons, ← h0_flip, htail_eq,
          Fin.cons_self_tail]
      rw [hr'] at hy_eq
      have hfin := q'.injective hy_eq
      have hv := congrArg Fin.val hfin
      rw [Fin.revPerm_apply, Fin.val_rev] at hv
      dsimp at hv
      have h2pow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      omega
  let q₂ : Fin (2 ^ (n + 1)) ≃ V (n + 1) := if (q 0) 0 = 0 then q else revFinEquiv q
  have hq₂ : IsDirHamPath (n + 1) q₂ := by
    change IsDirHamPath (n + 1) (if (q 0) 0 = 0 then q else revFinEquiv q)
    split_ifs
    · exact hq
    · exact isDirHamPath_rev hq
  have hedges₂ : pathEdgesOf q₂ = pathEdgesOf q := by
    change pathEdgesOf (if (q 0) 0 = 0 then q else revFinEquiv q) = pathEdgesOf q
    split_ifs
    · rfl
    · exact pathEdgesOf_rev q
  have hrefl_q₂ : ∀ k : Fin (2 ^ (n + 1)), reflZero n (q₂ k) = q₂ (Fin.revPerm k) := by
    intro k
    change reflZero n ((if (q 0) 0 = 0 then q else revFinEquiv q) k) =
      (if (q 0) 0 = 0 then q else revFinEquiv q) (Fin.revPerm k)
    split_ifs
    · exact hrefl_q k
    · dsimp [revFinEquiv]
      rw [Fin.revPerm_apply, Fin.revPerm_apply, hrefl_q]
      simp
  have hq₂_zero : (q₂ 0) 0 = 0 := by
    change ((if (q 0) 0 = 0 then q else revFinEquiv q) 0) 0 = 0
    split_ifs with h0
    · exact h0
    · dsimp [revFinEquiv]
      have hrev0 : Fin.revPerm (0 : Fin (2 ^ (n + 1))) =
          ⟨2 ^ (n + 1) - 1, Nat.sub_lt (by positivity) one_pos⟩ := by
        ext; rw [Fin.revPerm_apply, Fin.val_rev]; rfl
      have hpos : 0 < 2 ^ (n + 1) := by positivity
      have hlast : q (Fin.revPerm 0) = reflZero n (q 0) := by
        rw [hrefl_q 0]
      rw [hlast]
      have hcons : q 0 = Fin.cons ((q 0) 0) (Fin.tail (q 0)) := (Fin.cons_self_tail _).symm
      rw [hcons, reflZero_cons, Fin.cons_zero]
      revert h0; generalize (q 0) 0 = b; revert b; decide
  have hq₂_half : ∀ j : ℕ, (hj : j < 2 ^ n) → (q₂ ⟨j, by rw [pow_succ]; omega⟩) 0 = 0 :=
    fun j hj => (hconst_half q₂ hq₂ hrefl_q₂ j hj).trans hq₂_zero
  let p_fun : Fin (2 ^ n) → V n :=
    fun i => Fin.tail (q₂ ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩)
  have hp_inj : Injective p_fun := by
    intro i₁ i₂ heq
    have hc1 : q₂ ⟨i₁.val, by have := i₁.isLt; rw [pow_succ]; omega⟩ = Fin.cons 0 (p_fun i₁) := by
      rw [← hq₂_half i₁.val i₁.isLt]; exact (Fin.cons_self_tail _).symm
    have hc2 : q₂ ⟨i₂.val, by have := i₂.isLt; rw [pow_succ]; omega⟩ = Fin.cons 0 (p_fun i₂) := by
      rw [← hq₂_half i₂.val i₂.isLt]; exact (Fin.cons_self_tail _).symm
    have hqeq : q₂ ⟨i₁.val, by have := i₁.isLt; rw [pow_succ]; omega⟩ =
        q₂ ⟨i₂.val, by have := i₂.isLt; rw [pow_succ]; omega⟩ := by
      rw [hc1, hc2, heq]
    have hv := congrArg Fin.val (q₂.injective hqeq)
    exact Fin.ext hv
  have hcard_eq : Fintype.card (Fin (2 ^ n)) = Fintype.card (V n) := by
    rw [Fintype.card_fin, Fintype.card_pi]; simp [ZMod.card]
  let p : Fin (2 ^ n) ≃ V n :=
    Equiv.ofBijective p_fun ((Fintype.bijective_iff_injective_and_card p_fun).mpr ⟨hp_inj, hcard_eq⟩)
  have hp_dir : IsDirHamPath n p := by
    intro k hk
    show hammingDist (p ⟨k, Nat.lt_of_succ_lt hk⟩) (p ⟨k + 1, hk⟩) = 1
    have hk_lt2 : k + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
    have hadj : hammingDist (q₂ ⟨k, Nat.lt_of_succ_lt hk_lt2⟩) (q₂ ⟨k + 1, hk_lt2⟩) = 1 :=
      hq₂ k hk_lt2
    have hc0 : q₂ ⟨k, Nat.lt_of_succ_lt hk_lt2⟩ = Fin.cons 0 (p ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      rw [← hq₂_half k (Nat.lt_of_succ_lt hk)]; exact (Fin.cons_self_tail _).symm
    have hc1 : q₂ ⟨k + 1, hk_lt2⟩ = Fin.cons 0 (p ⟨k + 1, hk⟩) := by
      rw [← hq₂_half (k + 1) hk]; exact (Fin.cons_self_tail _).symm
    rw [hc0, hc1, hammingDist_cons] at hadj
    simpa using hadj
  have hdouble_eq : doubleDirPath p = q₂ := by
    refine Equiv.ext fun k => ?_
    have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    by_cases hk : k.val < 2 ^ n
    · have hk' : k = ⟨k.val, by omega⟩ := Fin.ext rfl
      conv_lhs => rw [hk', doubleDirPath_zero_head p hk]
      dsimp [p, p_fun]
      rw [← hq₂_half k.val hk, Fin.cons_self_tail]
    · have hk_lt : k.val < 2 ^ (n + 1) := k.isLt
      have hk' : k = ⟨k.val, hk_lt⟩ := Fin.ext rfl
      conv_lhs => rw [hk', doubleDirPath_rev_head p hk hk_lt]
      let u : ℕ := 2 ^ (n + 1) - 1 - k.val
      have hu : u < 2 ^ n := by omega
      have hrev_u : Fin.revPerm ⟨u, by omega⟩ = k := by
        ext; rw [Fin.revPerm_apply, Fin.val_rev]; dsimp [u]; omega
      have hcons_u : q₂ ⟨u, by omega⟩ = Fin.cons 0 (p ⟨u, hu⟩) := by
        rw [← hq₂_half u hu]; exact (Fin.cons_self_tail _).symm
      calc Fin.cons 1 (p ⟨u, hu⟩)
          = reflZero n (Fin.cons 0 (p ⟨u, hu⟩)) := by rw [reflZero_cons, add_zero]
        _ = reflZero n (q₂ ⟨u, by omega⟩) := by rw [← hcons_u]
        _ = q₂ k := by rw [hrefl_q₂, hrev_u]
  refine ⟨p, mem_filter.mpr ⟨mem_univ p, hp_dir⟩, ?_⟩
  rw [hdouble_eq, hedges₂]

/-- Theorem R15(5), path-level recursive reflection bijection: for every `n ≥ 1`, the number
of undirected Hamiltonian paths of `Q_{n+1}` stabilized by `reflZero n` (`(1^+)^n(1^-)`) equals
`dirPaths n` (`OEIS A091299(n)`). -/
theorem card_fixed_path_reflZero_eq_dirPaths {n : ℕ} (hn : 1 ≤ n) :
    #((undirHamPaths (n + 1)).filter fun P => P.image (Sym2.map (reflZero n)) = P) = dirPaths n := by
  classical
  rw [dirPaths]
  symm
  refine Finset.card_bij (fun p _ => pathEdgesOf (doubleDirPath p)) ?_ ?_ ?_
  · intro p hp
    have hp_dir : IsDirHamPath n p := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨doubleDirPath p,
      mem_filter.mpr ⟨mem_univ _, doubleDirPath_isDirHamPath hp_dir⟩, rfl⟩,
      pathEdgesOf_doubleDirPath_fixed_reflZero p⟩
  · intro p₁ _ p₂ _ heq
    have h1 : 1 ≤ n + 1 := by omega
    rcases (pathEdgesOf_eq_iff h1 (doubleDirPath p₁) (doubleDirPath p₂)).mp heq with hsame | hrev
    · refine Equiv.ext fun i => ?_
      have h0 := Equiv.congr_fun hsame ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
      rw [doubleDirPath_zero_head p₁ i.isLt, doubleDirPath_zero_head p₂ i.isLt] at h0
      have h0' := congrArg Fin.tail h0
      simp only [Fin.tail_cons] at h0'
      exact h0'.symm
    · exfalso
      have hpos : 0 < 2 ^ n := by positivity
      have h2pos : 0 < 2 ^ (n + 1) := by positivity
      have h0 : (doubleDirPath p₂) ⟨0, h2pos⟩ = (doubleDirPath p₁) (Fin.revPerm ⟨0, h2pos⟩) :=
        Equiv.congr_fun hrev ⟨0, h2pos⟩
      have hrev0 : Fin.revPerm (⟨0, h2pos⟩ : Fin (2 ^ (n + 1))) =
          ⟨2 ^ (n + 1) - 1, by omega⟩ := by
        ext; rw [Fin.revPerm_apply, Fin.val_rev]
      have hnot : ¬ (2 ^ (n + 1) - 1 < 2 ^ n) := by rw [pow_succ]; omega
      rw [hrev0, doubleDirPath_zero_head p₂ hpos,
        doubleDirPath_rev_head p₁ hnot (by omega)] at h0
      have hhead := congrFun h0 0
      simp only [Fin.cons_zero] at hhead
      exact zero_ne_one hhead
  · intro P hP
    obtain ⟨hP_mem, hP_fix⟩ := mem_filter.mp hP
    obtain ⟨p, hp_mem, hp_eq⟩ := exists_doubleDirPath_of_fixed_reflZero hn hP_mem hP_fix
    exact ⟨p, hp_mem, hp_eq.symm⟩


/-! ### Corollary R17: Improved divisibility for Q_6 Hamiltonian paths from P_2(6) = 28739648360 -/

/-- Corollary R17(1): Conditional on `pathOrbitsWithStabCard 6 2 = 28739648360` (even),
`64 * 6! = 46080` divides `undirPaths 6` (`OEIS A284673(6)`). -/
theorem sixty_four_mul_factorial_six_dvd_undirPaths_six
    (hP2 : pathOrbitsWithStabCard 6 2 = 28739648360) :
    46080 ∣ undirPaths 6 := by
  have hdvd : 2 ^ 6 * Nat.factorial 6 ∣ undirPaths 6 :=
    (two_pow_mul_factorial_dvd_undirPaths_iff (n := 6) (by omega)).mpr
      ⟨14369824180, by rw [hP2]⟩
  have hval : 2 ^ 6 * Nat.factorial 6 = 46080 := by norm_num [Nat.factorial]
  rwa [← hval]

/-- Corollary R17(2): Conditional on `pathOrbitsWithStabCard 6 2 = 28739648360`,
`128 * 6! = 92160` divides `dirPaths 6` (`OEIS A091299(6)`). -/
theorem one_twenty_eight_mul_factorial_six_dvd_dirPaths_six
    (hP2 : pathOrbitsWithStabCard 6 2 = 28739648360) :
    92160 ∣ dirPaths 6 := by
  have hdvd : 2 ^ (6 + 1) * Nat.factorial 6 ∣ dirPaths 6 :=
    (two_pow_succ_mul_factorial_dvd_dirPaths_iff (n := 6) (by omega)).mpr
      ⟨14369824180, by rw [hP2]⟩
  have hval : 2 ^ (6 + 1) * Nat.factorial 6 = 92160 := by norm_num [Nat.factorial]
  rwa [← hval]

/-- Corollary R17(3): Conditional on `pathOrbitsWithStabCard 6 2 = 28739648360`,
`128 * 6! = 92160` divides `nonCycleDirPaths 6` (`OEIS A006070(6)`). -/
theorem one_twenty_eight_mul_factorial_six_dvd_nonCycleDirPaths_six
    (hP2 : pathOrbitsWithStabCard 6 2 = 28739648360) :
    92160 ∣ nonCycleDirPaths 6 := by
  have hdir := one_twenty_eight_mul_factorial_six_dvd_dirPaths_six hP2
  have hcyc : 92160 ∣ 2 ^ (6 + 1) * a 6 := by
    obtain ⟨k, hk⟩ := two_pow_mul_factorial_dvd_sharp (n := 6) (by omega)
    have hclog : Nat.clog 2 6 = 3 := by decide
    rw [hclog] at hk
    refine ⟨4 * k, ?_⟩
    have hpow : (2 ^ (6 + 1) * a 6) = 8 * (a 6 * 2 ^ (3 + 1)) := by ring
    rw [hpow, hk]
    norm_num [Nat.factorial]
    ring
  rw [dirPaths_eq_nonCycleDirPaths_add (n := 6) (by omega)] at hdir
  exact (Nat.dvd_add_left hcyc).mp hdir

/-- Corollary R17(4): Conditional on `pathOrbitsWithStabCard 6 2 = 28739648360`,
`2 ∣ dirPathsFromZero 6 / Nat.factorial 6` (i.e., `2 ∣ OEIS A342631(6)` and
`1440 ∣ OEIS A003043(6)`). -/
theorem two_dvd_dirPathsFromZero_six_div_factorial_six
    (hP2 : pathOrbitsWithStabCard 6 2 = 28739648360) :
    2 ∣ dirPathsFromZero 6 / Nat.factorial 6 := by
  obtain ⟨k, hk⟩ := one_twenty_eight_mul_factorial_six_dvd_dirPaths_six hP2
  rw [dirPaths_eq_two_pow_mul_from_zero 6] at hk
  have hf6 : Nat.factorial 6 = 720 := by norm_num [Nat.factorial]
  have hdiv_eq : dirPathsFromZero 6 = Nat.factorial 6 * (2 * k) := by
    have h64 : (2 ^ 6 : ℕ) = 64 := by norm_num
    rw [h64] at hk
    rw [hf6]
    omega
  rw [hdiv_eq, Nat.mul_div_cancel_left _ (Nat.factorial_pos 6)]
  exact ⟨k, rfl⟩

/-- Corollary R17(5): Conditional on `pathOrbitsWithStabCard 6 2 = 28739648360`,
`1024 = 2^10` divides the number of Hamiltonian cycles of `Q_7` fixed by `reflZero 6`
(`(1^+)^6(1^-)`), leaving a single parity bit (`Even (pathOrbitsWithStabCard 6 1)`)
to determine the `2^11` divisibility required by Job 1 of `O_2(7)`. -/
theorem ten_twenty_four_dvd_card_fixed_reflZero_six
    (hP2 : pathOrbitsWithStabCard 6 2 = 28739648360) :
    1024 ∣ #((hamCycles (6 + 1)).filter fun C => C.image (Sym2.map (reflZero 6)) = C) := by
  rw [card_fixed_reflZero_eq_undirPaths (n := 6) (by omega)]
  exact dvd_trans (⟨45, by norm_num⟩ : 1024 ∣ 46080)
    (sixty_four_mul_factorial_six_dvd_undirPaths_six hP2)

theorem two_pow_eleven_dvd_card_fixed_reflZero_six_iff
    (hP2 : pathOrbitsWithStabCard 6 2 = 28739648360) :
    2 ^ 11 ∣ #((hamCycles (6 + 1)).filter fun C => C.image (Sym2.map (reflZero 6)) = C) ↔
      Even (pathOrbitsWithStabCard 6 1) := by
  rw [card_fixed_reflZero_eq_undirPaths (n := 6) (by omega),
    undirPaths_eq_orbit_sum (n := 6) (by omega), hP2]
  have hval : 2 ^ (6 - 1) * Nat.factorial 6 * (28739648360 + 2 * pathOrbitsWithStabCard 6 1) =
      2 ^ 10 * (45 * (14369824180 + pathOrbitsWithStabCard 6 1)) := by
    norm_num [Nat.factorial]; ring
  rw [hval, show (2 ^ 11 : ℕ) = 2 ^ 10 * 2 by norm_num,
    Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2 ^ 10), Nat.even_iff]
  omega

/-- Corollary R17(5), minimal parity premise: `Even P_2(6)` suffices for `1024 ∣ Fix(reflZero 6)`. -/
theorem ten_twenty_four_dvd_card_fixed_reflZero_six_of_even
    (hP2 : Even (pathOrbitsWithStabCard 6 2)) :
    1024 ∣ #((hamCycles (6 + 1)).filter fun C => C.image (Sym2.map (reflZero 6)) = C) := by
  rw [card_fixed_reflZero_eq_undirPaths (n := 6) (by omega)]
  have hdvd : 2 ^ 6 * Nat.factorial 6 ∣ undirPaths 6 :=
    (two_pow_mul_factorial_dvd_undirPaths_iff (n := 6) (by omega)).mpr hP2
  have hval : 2 ^ 6 * Nat.factorial 6 = 46080 := by norm_num [Nat.factorial]
  rw [hval] at hdvd
  exact dvd_trans (⟨45, by norm_num⟩ : 1024 ∣ 46080) hdvd

/-- Corollary R17(5), minimal `mod 4` premise: `4 ∣ P_2(6)` suffices for the `2^11` parity criterion. -/
theorem two_pow_eleven_dvd_card_fixed_reflZero_six_iff_of_mod
    (hP2 : 4 ∣ pathOrbitsWithStabCard 6 2) :
    2 ^ 11 ∣ #((hamCycles (6 + 1)).filter fun C => C.image (Sym2.map (reflZero 6)) = C) ↔
      Even (pathOrbitsWithStabCard 6 1) := by
  rw [card_fixed_reflZero_eq_undirPaths (n := 6) (by omega),
    undirPaths_eq_orbit_sum (n := 6) (by omega)]
  obtain ⟨m, hm⟩ := hP2
  rw [hm]
  have hval : 2 ^ (6 - 1) * Nat.factorial 6 * (4 * m + 2 * pathOrbitsWithStabCard 6 1) =
      2 ^ 10 * (45 * (2 * m + pathOrbitsWithStabCard 6 1)) := by
    norm_num [Nat.factorial]; ring
  rw [hval, show (2 ^ 11 : ℕ) = 2 ^ 10 * 2 by norm_num,
    Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2 ^ 10), Nat.even_iff]
  omega


/-! ### Theorem R7(4) unconditional in B_n: conjugacy of odd powers and normalizer order -/

section NormalizerB

/-- Orbit length of `x : Fin n` under a permutation `π : Equiv.Perm (Fin n)`. -/
def orbLen {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : ℕ := by
  classical
  exact Nat.find (⟨orderOf π, orderOf_pos π, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ d : ℕ, 0 < d ∧ (π ^ d) x = x)

theorem orbLen_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < orbLen π x := by
  classical exact (Nat.find_spec (⟨orderOf π, orderOf_pos π, by
    rw [pow_orderOf_eq_one]; rfl⟩ : ∃ d : ℕ, 0 < d ∧ (π ^ d) x = x)).1

theorem pow_orbLen_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    (π ^ orbLen π x) x = x := by
  classical exact (Nat.find_spec (⟨orderOf π, orderOf_pos π, by
    rw [pow_orderOf_eq_one]; rfl⟩ : ∃ d : ℕ, 0 < d ∧ (π ^ d) x = x)).2

theorem pow_mul_add_apply_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (q r : ℕ) :
    (π ^ (orbLen π x * q + r)) x = (π ^ r) x := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : orbLen π x * (q + 1) + r = (orbLen π x * q + r) + orbLen π x := by ring
    rw [hmul, pow_add, Equiv.Perm.mul_apply, pow_orbLen_apply, ih]

theorem pow_apply_eq_pow_mod {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (π ^ k) x = (π ^ (k % orbLen π x)) x := by
  conv_lhs => rw [← Nat.div_add_mod k (orbLen π x)]
  exact pow_mul_add_apply_eq π x (k / orbLen π x) (k % orbLen π x)

theorem orbLen_dvd_of_pow_apply_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) {k : ℕ}
    (hk : (π ^ k) x = x) : orbLen π x ∣ k := by
  classical
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hne
  have hpos : 0 < k % orbLen π x := Nat.pos_of_ne_zero hne
  have hlt : k % orbLen π x < orbLen π x := Nat.mod_lt k (orbLen_pos π x)
  have hfix : (π ^ (k % orbLen π x)) x = x := by rw [← pow_apply_eq_pow_mod, hk]
  exact Nat.find_min (⟨orderOf π, orderOf_pos π, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ d : ℕ, 0 < d ∧ (π ^ d) x = x) hlt ⟨hpos, hfix⟩

theorem orbLen_dvd_orderOf {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    orbLen π x ∣ orderOf π :=
  orbLen_dvd_of_pow_apply_eq π x (by rw [pow_orderOf_eq_one]; rfl)

theorem pow_apply_eq_iff_modEq {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (u v : ℕ) :
    (π ^ u) x = (π ^ v) x ↔ u ≡ v [MOD orbLen π x] := by
  have hpow : ∀ {a b : ℕ}, a ≤ b → (π ^ a) x = (π ^ b) x → a ≡ b [MOD orbLen π x] := by
    intro a b hab heq
    have hdiff : (π ^ (b - a)) x = x := by
      apply (π ^ a).injective
      calc (π ^ a) ((π ^ (b - a)) x)
          = (π ^ a * π ^ (b - a)) x := rfl
        _ = (π ^ (a + (b - a))) x := by rw [← pow_add]
        _ = (π ^ b) x := by rw [Nat.add_sub_cancel' hab]
        _ = (π ^ a) x := heq.symm
    have hd := orbLen_dvd_of_pow_apply_eq π x hdiff
    exact (Nat.modEq_iff_dvd' hab).mpr hd
  constructor
  · intro heq
    rcases le_total u v with huv | hvu
    · exact hpow huv heq
    · exact (hpow hvu heq.symm).symm
  · intro hmod
    rw [pow_apply_eq_pow_mod π x u, pow_apply_eq_pow_mod π x v, hmod]

theorem orbLen_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    orbLen π (π x) = orbLen π x := by
  apply Nat.dvd_antisymm
  · refine orbLen_dvd_of_pow_apply_eq π (π x) ?_
    calc (π ^ orbLen π x) (π x)
        = (π ^ orbLen π x * π) x := rfl
      _ = (π * π ^ orbLen π x) x := by rw [pow_mul_comm']
      _ = π ((π ^ orbLen π x) x) := rfl
      _ = π x := by rw [pow_orbLen_apply]
  · refine orbLen_dvd_of_pow_apply_eq π x ?_
    apply π.injective
    calc π ((π ^ orbLen π (π x)) x)
        = (π * π ^ orbLen π (π x)) x := rfl
      _ = (π ^ orbLen π (π x) * π) x := by rw [← pow_mul_comm']
      _ = (π ^ orbLen π (π x)) (π x) := rfl
      _ = π x := pow_orbLen_apply π (π x)

theorem mem_orbit_iff_lt_orbLen {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ MulAction.orbit (Subgroup.zpowers π) x ↔ ∃ k : ℕ, k < orbLen π x ∧ (π ^ k) x = y := by
  rw [mem_orbit_zpowers_iff_nat π (orderOf_pos π).ne']
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨k % orbLen π x, Nat.mod_lt k (orbLen_pos π x), (pow_apply_eq_pow_mod π x k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k % orderOf π, Nat.mod_lt k (orderOf_pos π), ?_⟩
    conv_rhs => rw [← Nat.div_add_mod k (orderOf π), pow_add, pow_mul, pow_orderOf_eq_one,
      one_pow, one_mul]

/-- Canonical orbit representative and minimum nonnegative step index from it. -/
noncomputable def orbBase {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := by
  classical exact (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) i).out

theorem orbBase_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    orbBase π (π i) = orbBase π i := by
  classical
  have hrel : MulAction.orbitRel (Subgroup.zpowers π) (Fin n) (π i) i :=
    MulAction.orbitRel_apply.mpr ⟨⟨π, Subgroup.mem_zpowers π⟩, rfl⟩
  have hq : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) (π i) =
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) i :=
    Quotient.sound hrel
  simp only [orbBase, hq]

theorem orbBase_idem {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    orbBase π (orbBase π i) = orbBase π i := by
  classical
  have hq : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) (orbBase π i) =
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) i :=
    Quotient.out_eq _
  exact congrArg Quotient.out hq

theorem mem_orbit_orbBase_exact {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ MulAction.orbit (Subgroup.zpowers π) (orbBase π i) := by
  classical
  have hq : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) (orbBase π i) =
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)) i :=
    Quotient.out_eq _
  exact MulAction.orbitRel_apply.mp (Quotient.exact hq.symm)

noncomputable def orbIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := by
  classical exact Nat.find ((mem_orbit_iff_lt_orbLen π (orbBase π i) i).mp
    (mem_orbit_orbBase_exact π i))

theorem orbIdx_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    orbIdx π i < orbLen π (orbBase π i) := by
  classical exact (Nat.find_spec ((mem_orbit_iff_lt_orbLen π (orbBase π i) i).mp
    (mem_orbit_orbBase_exact π i))).1

theorem pow_orbIdx_orbBase {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π ^ orbIdx π i) (orbBase π i) = i := by
  classical exact (Nat.find_spec ((mem_orbit_iff_lt_orbLen π (orbBase π i) i).mp
    (mem_orbit_orbBase_exact π i))).2

theorem exists_perm_conj_pow_of_coprime {n a : ℕ} (π : Equiv.Perm (Fin n))
    (hcop : ∀ x : Fin n, Nat.Coprime a (orbLen π x)) :
    ∃ σ : Equiv.Perm (Fin n),
      σ * π * σ⁻¹ = π ^ a ∧
      ∀ i : Fin n, σ i ∈ MulAction.orbit (Subgroup.zpowers π) i := by
  classical
  let f : Fin n → Fin n := fun i => (π ^ (a * orbIdx π i)) (orbBase π i)
  have hf_base : ∀ i : Fin n, orbBase π (f i) = orbBase π i := by
    intro i
    dsimp [f]
    have hpow : ∀ k : ℕ, orbBase π ((π ^ k) (orbBase π i)) = orbBase π (orbBase π i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, orbBase_apply, ih]
    rw [hpow, orbBase_idem]
  have hf_inj : Injective f := by
    intro i j heq
    have hbase : orbBase π i = orbBase π j := by
      rw [← hf_base i, heq, hf_base j]
    have hmod : a * orbIdx π i ≡ a * orbIdx π j [MOD orbLen π (orbBase π i)] := by
      apply (pow_apply_eq_iff_modEq π (orbBase π i) _ _).mp
      dsimp [f] at heq
      conv_rhs => rw [hbase]
      exact heq
    have hmod' : orbIdx π i ≡ orbIdx π j [MOD orbLen π (orbBase π i)] :=
      Nat.ModEq.cancel_left_of_coprime (hcop (orbBase π i)).symm hmod
    have hlt_i : orbIdx π i < orbLen π (orbBase π i) := orbIdx_lt π i
    have hlt_j : orbIdx π j < orbLen π (orbBase π i) := hbase ▸ orbIdx_lt π j
    have hidx : orbIdx π i = orbIdx π j := by
      have := hmod'
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at this
      exact this
    rw [← pow_orbIdx_orbBase π i, ← pow_orbIdx_orbBase π j, hbase, hidx]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hσ_coe : ∀ y : Fin n, σ y = f y := fun _ => rfl
  have hstep : ∀ i : Fin n, f (π i) = (π ^ a) (f i) := by
    intro i
    have hbase : orbBase π (π i) = orbBase π i := orbBase_apply π i
    have heq_pi : (π ^ orbIdx π (π i)) (orbBase π i) = (π ^ (orbIdx π i + 1)) (orbBase π i) := by
      calc (π ^ orbIdx π (π i)) (orbBase π i)
          = (π ^ orbIdx π (π i)) (orbBase π (π i)) := by rw [hbase]
        _ = π i := pow_orbIdx_orbBase π (π i)
        _ = π ((π ^ orbIdx π i) (orbBase π i)) := by rw [pow_orbIdx_orbBase]
        _ = (π ^ (orbIdx π i + 1)) (orbBase π i) := by rw [pow_succ', Equiv.Perm.mul_apply]
    have hmod : orbIdx π (π i) ≡ orbIdx π i + 1 [MOD orbLen π (orbBase π i)] :=
      (pow_apply_eq_iff_modEq π (orbBase π i) _ _).mp heq_pi
    have hmul : a * orbIdx π (π i) ≡ a * orbIdx π i + a [MOD orbLen π (orbBase π i)] := by
      simpa [mul_add, mul_one] using hmod.mul_left a
    dsimp [f]
    rw [hbase]
    calc (π ^ (a * orbIdx π (π i))) (orbBase π i)
        = (π ^ (a * orbIdx π i + a)) (orbBase π i) :=
          (pow_apply_eq_iff_modEq π (orbBase π i) _ _).mpr hmul
      _ = (π ^ a) ((π ^ (a * orbIdx π i)) (orbBase π i)) := by
          rw [add_comm, pow_add, Equiv.Perm.mul_apply]
  refine ⟨σ, ?_, ?_⟩
  · apply Equiv.Perm.ext
    intro x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    calc σ (π (σ⁻¹ x))
        = f (π (σ⁻¹ x)) := hσ_coe _
      _ = (π ^ a) (f (σ⁻¹ x)) := hstep _
      _ = (π ^ a) (σ (σ⁻¹ x)) := by rw [← hσ_coe]
      _ = (π ^ a) x := by simp
  · intro i
    rw [hσ_coe]
    have hfi_base : f i ∈ MulAction.orbit (Subgroup.zpowers π) (orbBase π i) :=
      ⟨⟨π ^ ((a * orbIdx π i : ℕ) : ℤ), ⟨_, rfl⟩⟩, rfl⟩
    have horb_eq : MulAction.orbit (Subgroup.zpowers π) i =
        MulAction.orbit (Subgroup.zpowers π) (orbBase π i) :=
      MulAction.orbit_eq_iff.mpr (mem_orbit_orbBase_exact π i)
    exact horb_eq ▸ hfi_base

theorem exists_trans_conj_of_same_orbit_sum {n : ℕ} (τ : Equiv.Perm (Fin n)) (t₁ t₂ : V n)
    (hsum : ∀ x₀ : Fin n,
      (∑ s ∈ Finset.range (orbLen τ x₀), t₁ ((τ ^ s) x₀)) =
        (∑ s ∈ Finset.range (orbLen τ x₀), t₂ ((τ ^ s) x₀))) :
    ∃ u : V n, affine u 1 * affine t₁ τ * (affine u 1)⁻¹ = affine t₂ τ := by
  classical
  let d : V n := t₁ + t₂
  let u : V n := fun i => ∑ s ∈ Finset.range (orbIdx τ i), d ((τ ^ (s + 1)) (orbBase τ i))
  have h1symm : ((1 : Equiv.Perm (Fin n)).symm) = (1 : Equiv.Perm (Fin n)) := rfl
  have hinv_u : (affine u 1)⁻¹ = affine u 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [affine_mul, mul_one, h1symm, Equiv.Perm.coe_one,
      Function.comp_id, add_self_V, affine_zero_one]
  have hd_sum : ∀ x₀ : Fin n,
      (∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ (s + 1)) x₀)) = 0 := by
    intro x₀
    have h0 : (∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ s) x₀)) = 0 := by
      have h1 := hsum x₀
      have hsum_add : (∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ s) x₀)) =
          (∑ s ∈ Finset.range (orbLen τ x₀), t₁ ((τ ^ s) x₀)) +
            (∑ s ∈ Finset.range (orbLen τ x₀), t₂ ((τ ^ s) x₀)) := by
        rw [← Finset.sum_add_distrib]
        rfl
      rw [hsum_add, h1, ← two_mul]
      have hz2 : (2 : ZMod 2) = 0 := by decide
      rw [hz2, zero_mul]
    have hshift : (∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ (s + 1)) x₀)) =
        ∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ s) x₀) := by
      cases hL : orbLen τ x₀ with
      | zero =>
        have hpos := orbLen_pos τ x₀
        omega
      | succ m =>
        have hpowL : (τ ^ (m + 1)) x₀ = x₀ := by rw [← hL, pow_orbLen_apply]
        rw [Finset.sum_range_succ, Finset.sum_range_succ', hpowL, pow_zero,
          Equiv.Perm.coe_one, id_eq, add_comm]
    rw [hshift, h0]
  have hu_step : ∀ i : Fin n, u (τ i) + u i = d (τ i) := by
    intro i
    let x₀ := orbBase τ i
    let k := orbIdx τ i
    have hk_lt : k < orbLen τ x₀ := orbIdx_lt τ i
    have hbase : orbBase τ (τ i) = x₀ := orbBase_apply τ i
    have hτi : (τ ^ (k + 1)) x₀ = τ i := by
      rw [pow_succ', Equiv.Perm.mul_apply, pow_orbIdx_orbBase]
    by_cases hlt : k + 1 < orbLen τ x₀
    · have hidx_eq : orbIdx τ (τ i) = k + 1 := by
        have hmod : orbIdx τ (τ i) ≡ k + 1 [MOD orbLen τ x₀] := by
          apply (pow_apply_eq_iff_modEq τ x₀ _ _).mp
          calc (τ ^ orbIdx τ (τ i)) x₀
              = (τ ^ orbIdx τ (τ i)) (orbBase τ (τ i)) := by rw [hbase]
            _ = τ i := pow_orbIdx_orbBase τ (τ i)
            _ = (τ ^ (k + 1)) x₀ := hτi.symm
        have hlt2 : orbIdx τ (τ i) < orbLen τ x₀ := by
          rw [← hbase]; exact orbIdx_lt τ (τ i)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt] at hmod
        exact hmod
      have hu_succ : u (τ i) = u i + d (τ i) := by
        dsimp [u]
        rw [hbase, hidx_eq, Finset.sum_range_succ, hτi]
      rw [hu_succ]
      have h2 : u i + u i = 0 := by generalize u i = z; revert z; decide
      linear_combination h2
    · have hk1 : k + 1 = orbLen τ x₀ := by omega
      have hτ_eq_x0 : τ i = x₀ := by
        rw [← hτi, hk1, pow_orbLen_apply]
      have hidx_zero : orbIdx τ (τ i) = 0 := by
        have hmod : orbIdx τ (τ i) ≡ 0 [MOD orbLen τ x₀] := by
          apply (pow_apply_eq_iff_modEq τ x₀ _ _).mp
          calc (τ ^ orbIdx τ (τ i)) x₀
              = (τ ^ orbIdx τ (τ i)) (orbBase τ (τ i)) := by rw [hbase]
            _ = τ i := pow_orbIdx_orbBase τ (τ i)
            _ = x₀ := hτ_eq_x0
            _ = (τ ^ 0) x₀ := by simp
        have hlt2 : orbIdx τ (τ i) < orbLen τ x₀ := by
          rw [← hbase]; exact orbIdx_lt τ (τ i)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2, Nat.zero_mod] at hmod
        exact hmod
      have hu_succ : u (τ i) = 0 := by
        dsimp [u]
        rw [hbase, hidx_zero, Finset.range_zero, Finset.sum_empty]
      have hsumL := hd_sum x₀
      have hsplit : (∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ (s + 1)) x₀)) =
          u i + d (τ i) := by
        calc (∑ s ∈ Finset.range (orbLen τ x₀), d ((τ ^ (s + 1)) x₀))
            = ∑ s ∈ Finset.range (k + 1), d ((τ ^ (s + 1)) x₀) := by rw [hk1]
          _ = (∑ s ∈ Finset.range k, d ((τ ^ (s + 1)) x₀)) + d ((τ ^ (k + 1)) x₀) :=
              Finset.sum_range_succ _ _
          _ = u i + d (τ i) := by rw [hτi]
      have hz : u i + d (τ i) = 0 := hsplit.symm.trans hsumL
      have hh : d (τ i) + d (τ i) = 0 := by generalize d (τ i) = z; revert z; decide
      rw [hu_succ, zero_add]
      calc u i
          = u i + (d (τ i) + d (τ i)) := by rw [hh, add_zero]
        _ = (u i + d (τ i)) + d (τ i) := by ring
        _ = d (τ i) := by rw [hz, zero_add]
  refine ⟨u, ?_⟩
  rw [hinv_u, affine_mul, affine_mul, mul_one, one_mul, h1symm, Equiv.Perm.coe_one,
    Function.comp_id]
  congr 1
  ext j
  have hi := hu_step (τ⁻¹ j)
  have hτ_inv : τ (τ⁻¹ j) = j := by
    change (τ * τ⁻¹) j = j
    rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  rw [hτ_inv] at hi
  simp only [Pi.add_apply, Function.comp_apply]
  change u j + u (τ⁻¹ j) = t₁ j + t₂ j at hi
  have hj1 : t₁ j + t₁ j = 0 := by generalize t₁ j = z; revert z; decide
  linear_combination hi + hj1

/-- In `B n`, every element `h` of order `2 ^ r` is conjugate in `B n` to every odd
power `h ^ a` (`a % 2 = 1`). -/
theorem isConj_pow_of_odd_B {n r a : ℕ} (ha : a % 2 = 1) (h : B n)
    (hord : orderOf h = 2 ^ r) :
    ∃ g : B n, g * h * g⁻¹ = h ^ a := by
  classical
  obtain ⟨t, π, htπ⟩ := h.2
  have htπ' : (h : Equiv.Perm (V n)) = affine t π := htπ
  have hπ_dvd : orderOf π ∣ 2 ^ r := by
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨t', ht'⟩ := affine_pow t π (2 ^ r)
    have hpow1 : ((h : Equiv.Perm (V n)) ^ 2 ^ r) = 1 := by
      have : h ^ 2 ^ r = 1 := by rw [← hord, pow_orderOf_eq_one]
      exact congrArg Subtype.val this
    have : affine t' (π ^ 2 ^ r) = affine (0 : V n) 1 := by
      rw [← ht', ← htπ', hpow1, affine_zero_one]
    exact (affine_injective this).2
  have hcop_π : ∀ x : Fin n, Nat.Coprime a (orbLen π x) := by
    intro x
    have hdvd : orbLen π x ∣ 2 ^ r := (orbLen_dvd_orderOf π x).trans hπ_dvd
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [hm]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)).pow_right m
  obtain ⟨σ, hσ_conj, hσ_orb⟩ := exists_perm_conj_pow_of_coprime π hcop_π
  let τ : Equiv.Perm (Fin n) := π ^ a
  have hzpow : Subgroup.zpowers τ = Subgroup.zpowers π := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers π) a
    · rw [Subgroup.zpowers_le]
      have hcop_ord : Nat.Coprime a (orderOf π) := by
        obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hπ_dvd
        rw [hm]
        exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)).pow_right m
      have hordπ_pos : 0 < orderOf π := orderOf_pos π
      let mulA : Fin (orderOf π) → Fin (orderOf π) :=
        fun k => ⟨(a * k.val) % orderOf π, Nat.mod_lt _ hordπ_pos⟩
      have hmulA_inj : Injective mulA := by
        intro k₁ k₂ heq
        have hmod : a * k₁.val ≡ a * k₂.val [MOD orderOf π] := by
          have hv := congrArg Fin.val heq
          simpa [mulA, Nat.ModEq] using hv
        have hmod' := Nat.ModEq.cancel_left_of_coprime hcop_ord.symm hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod'
        exact Fin.ext hmod'
      have hmulA_surj : Surjective mulA := (Finite.injective_iff_surjective).mp hmulA_inj
      obtain ⟨u, hu⟩ := hmulA_surj ⟨1 % orderOf π, Nat.mod_lt 1 hordπ_pos⟩
      have hmod1 : (a * u.val) % orderOf π = 1 % orderOf π := congrArg Fin.val hu
      have hpow_mod : ∀ m : ℕ, π ^ m = π ^ (m % orderOf π) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m (orderOf π), pow_add, pow_mul, pow_orderOf_eq_one,
          one_pow, one_mul]
      have hpow_au : π ^ (a * u.val) = π := by
        calc π ^ (a * u.val)
            = π ^ ((a * u.val) % orderOf π) := hpow_mod _
          _ = π ^ (1 % orderOf π) := by rw [hmod1]
          _ = π ^ 1 := (hpow_mod 1).symm
          _ = π := pow_one π
      rw [← hpow_au, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers τ) u.val
  let t' : V n := fun j => t (σ⁻¹ j)
  let t_a : V n := fun i => ∑ m ∈ Finset.range a, t (((π⁻¹ ^ m : Equiv.Perm (Fin n))) i)
  have hpow_a : (affine t π) ^ a = affine t_a τ := by
    ext x i
    rw [affine_pow_apply, affine_apply]
    simp only [τ, t_a, Pi.add_apply, Function.comp_apply]
    change _ + x ((π⁻¹ ^ a) i) = _ + x ((π ^ a)⁻¹ i)
    rw [inv_pow]
  have hsum : ∀ x₀ : Fin n,
      (∑ s ∈ Finset.range (orbLen τ x₀), t' ((τ ^ s) x₀)) =
        (∑ s ∈ Finset.range (orbLen τ x₀), t_a ((τ ^ s) x₀)) := by
    intro x₀
    let O : Finset (Fin n) := Finset.univ.filter fun v => v ∈ MulAction.orbit (Subgroup.zpowers τ) x₀
    have hsum_O : ∀ f : Fin n → ZMod 2,
        (∑ s ∈ Finset.range (orbLen τ x₀), f ((τ ^ s) x₀)) = ∑ v ∈ O, f v := by
      intro f
      refine Finset.sum_bij (fun s _ => (τ ^ s) x₀) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨⟨τ ^ (s : ℤ), ⟨s, rfl⟩⟩, by simp⟩⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_range] at hs₁ hs₂
        have hmod := (pow_apply_eq_iff_modEq τ x₀ s₁ s₂).mp heq
        rw [Nat.ModEq, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hmod
        exact hmod
      · intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨k, hk, hvk⟩ := (mem_orbit_iff_lt_orbLen τ x₀ v).mp hv.2
        exact ⟨k, Finset.mem_range.mpr hk, hvk⟩
      · intro s _; rfl
    rw [hsum_O t', hsum_O t_a]
    have hO_perm : ∀ p : Equiv.Perm (Fin n),
        (∀ v ∈ O, p v ∈ O) → (∑ v ∈ O, t (p v)) = ∑ v ∈ O, t v := by
      intro p hp
      exact Finset.sum_bij (fun v _ => p v) hp
        (fun _ _ _ _ h => p.injective h)
        (fun w hw => by
          have hinj : Injective (fun v : O => (⟨p v.1, hp v.1 v.2⟩ : O)) := fun a b hab =>
            Subtype.ext (p.injective (congrArg Subtype.val hab))
          have hsurj : Surjective (fun v : O => (⟨p v.1, hp v.1 v.2⟩ : O)) :=
            (Finite.injective_iff_surjective).mp hinj
          obtain ⟨v, hv⟩ := hsurj ⟨w, hw⟩
          exact ⟨v.1, v.2, congrArg Subtype.val hv⟩)
        (fun _ _ => rfl)
    have hσ_inv_O : ∀ v ∈ O, σ⁻¹ v ∈ O := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : v ∈ MulAction.orbit (Subgroup.zpowers π) (σ⁻¹ v) := by
        have hσv : σ (σ⁻¹ v) = v := by
          change (σ * σ⁻¹) v = v
          rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
        simpa [hσv] using hσ_orb (σ⁻¹ v)
      have hmemπ : v ∈ MulAction.orbit (Subgroup.zpowers π) x₀ := by
        rw [← hzpow]; exact hv.2
      have hmem2 : σ⁻¹ v ∈ MulAction.orbit (Subgroup.zpowers π) v :=
        (MulAction.orbit_eq_iff.mpr h1) ▸ MulAction.mem_orbit_self (σ⁻¹ v)
      have hmem3 : σ⁻¹ v ∈ MulAction.orbit (Subgroup.zpowers π) x₀ :=
        (MulAction.orbit_eq_iff.mpr hmemπ) ▸ hmem2
      rwa [hzpow]
    have hπinv_O : ∀ m : ℕ, ∀ v ∈ O, ((π⁻¹ ^ m : Equiv.Perm (Fin n)) v) ∈ O := by
      intro m v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmemπ : v ∈ MulAction.orbit (Subgroup.zpowers π) x₀ := by
        rw [← hzpow]; exact hv.2
      have hm1 : (π⁻¹ ^ m : Equiv.Perm (Fin n)) v ∈ MulAction.orbit (Subgroup.zpowers π) v :=
        ⟨⟨(π⁻¹ : Equiv.Perm (Fin n)) ^ (m : ℤ), by
          rw [inv_zpow]
          exact (Subgroup.zpowers π).inv_mem
            ((Subgroup.zpowers π).zpow_mem (Subgroup.mem_zpowers π) (m : ℤ))⟩, by simp⟩
      have hmem3 : (π⁻¹ ^ m : Equiv.Perm (Fin n)) v ∈ MulAction.orbit (Subgroup.zpowers π) x₀ :=
        (MulAction.orbit_eq_iff.mpr hmemπ) ▸ hm1
      rwa [hzpow]
    dsimp [t_a]
    rw [Finset.sum_comm]
    have hsum_m : ∀ m ∈ Finset.range a,
        (∑ v ∈ O, t (((π⁻¹ ^ m : Equiv.Perm (Fin n)) v))) = ∑ v ∈ O, t v := fun m _ =>
      hO_perm (π⁻¹ ^ m) (hπinv_O m)
    rw [Finset.sum_congr rfl hsum_m, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ha_z2 : (a : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod a 2, ha]; rfl
    rw [ha_z2, one_mul]
    exact hO_perm σ⁻¹ hσ_inv_O
  obtain ⟨u, hu⟩ := exists_trans_conj_of_same_orbit_sum τ t' t_a hsum
  let g₁ : B n := ⟨affine 0 σ, 0, σ, rfl⟩
  let g₂ : B n := ⟨affine u 1, u, 1, rfl⟩
  refine ⟨g₂ * g₁, ?_⟩
  apply Subtype.ext
  have hg1_inv : (affine (0 : V n) σ)⁻¹ = affine 0 σ⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [affine_mul, mul_inv_cancel]
    have h0 : (0 : V n) + (0 : V n) ∘ ⇑(Equiv.symm σ) = 0 := by ext j; simp
    rw [h0, affine_zero_one]
  have hconj1 : affine 0 σ * affine t π * (affine 0 σ)⁻¹ = affine t' τ := by
    rw [hg1_inv, affine_mul, affine_mul, hσ_conj]
    ext x i
    simp [affine_apply, t', τ]
  have hcoe1 : (g₁ : Equiv.Perm (V n)) = affine 0 σ := rfl
  have hcoe2 : (g₂ : Equiv.Perm (V n)) = affine u 1 := rfl
  calc ((g₂ * g₁ * h * (g₂ * g₁)⁻¹ : B n) : Equiv.Perm (V n))
      = affine u 1 * (affine 0 σ * affine t π * (affine 0 σ)⁻¹) * (affine u 1)⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hcoe1, hcoe2, htπ']
        group
    _ = affine u 1 * affine t' τ * (affine u 1)⁻¹ := by rw [hconj1]
    _ = affine t_a τ := hu
    _ = (affine t π) ^ a := hpow_a.symm
    _ = ((h ^ a : B n) : Equiv.Perm (V n)) := by rw [← htπ']; rfl

/-- Theorem R7(4), unconditional normalizer order formula in `B n`:
for every element `h ∈ B n` of order `2 ^ r` (`1 ≤ r`),
`|N_{B n}(⟨h⟩)| = 2 ^ (r - 1) * |C_{B n}(h)|`. -/
theorem card_normalizer_zpowers_B_eq {n r : ℕ} (hr : 1 ≤ r) (h : B n) (hord : orderOf h = 2 ^ r) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers h : Set (B n))) =
      2 ^ (r - 1) * Nat.card (Subgroup.centralizer ({h} : Set (B n))) :=
  card_normalizer_zpowers_eq h hr hord fun _ _ ha => isConj_pow_of_odd_B ha h hord

end NormalizerB

end Research.Projects.HypercubeGrayCodes

end
