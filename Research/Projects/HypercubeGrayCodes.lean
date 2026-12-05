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
* `a_seven_pos`: `0 < a 7` (the binary reflected Gray code, checked by `decide +kernel`), so
  that the statements for `n = 7` are not vacuous.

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

end Research.Projects.HypercubeGrayCodes

end
