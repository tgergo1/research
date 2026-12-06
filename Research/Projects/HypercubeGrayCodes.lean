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
  self-contained bipartition proof; instances `forty_eight_dvd_a_four` and
  `sixteen_mul_factorial_eight_dvd_a_eight`).
* `parityV_eq_zero_of_mem_R` and `stabilizer_acts_freely`: for `n ≥ 3`, every rotation in the
  stabilizer has even translation Hamming weight (R7, part 2 zero-count law) and every
  non-identity element of the stabilizer acts freely on `V n` (R7, part 1; via Lemma Q0
  `no_fixed_vertex_of_involution_mem_stabilizer`).
* `consistent_cuts_card_mod_two`: Cut-and-Count parity cancellation modulo 2 (R9, part 3).
* `a_seven_eq_orbit_sum`, `four_mul_factorial_eight_dvd_a_seven` (R3, conditional on R2),
  `eight_mul_factorial_eight_dvd_a_seven` (R5, conditional on R2 and R4),
  `a_seven_div_factorial_eight_mod_sixteen`, and `card_B_seven_dvd_a_seven_iff` (R9, part 1,
  conditional on R2 and R4).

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

end Research.Projects.HypercubeGrayCodes

end
