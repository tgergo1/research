/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Theta
public import Research.Projects.SymmetricHamiltonianPathsMod4.Code

/-!
# The minor-product identity modulo 4

Let `M` be a symmetric matrix over `F_2`, and let `N` be its lift to `ℤ/4` with entries `0`, `1`.
For a set `I` of vertices, `det4 M u v I` is the product of the minor of `N` on `I` and of the minor
on the complement of `I` after row `v` is replaced by the unit vector at `u`.

* `sum_det4`: if an involution preserves `M`, fixes `u ≠ v` and moves at least four vertices, then
  the sum of `det4 M u v I` over the sets `I` that do not contain `v` is `± |hamPerms|` in `ℤ/4`
  (Corollary 1′ of the attempt record).
* `sum_det4_eq_card`: the same sum equals the number of its odd terms plus a correction that comes
  from the sets `I` that are invariant under the involution.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix `N` with row `v` replaced by the unit vector at `u`, over `ℤ/4`. -/
def hat4 (M : Matrix V V (ZMod 2)) (u v : V) : Matrix V V (ZMod 4) :=
  (twist M u v v v).map lift4

/-- The product of two complementary minors that belongs to `I`, over `ℤ/4`. -/
def det4 (M : Matrix V V (ZMod 2)) (u v : V) (I : Finset V) : ZMod 4 := (blk (hat4 M u v) I).det

lemma red2_det4 (M : Matrix V V (ZMod 2)) (u v : V) (I : Finset V) :
    red2 (det4 M u v I) = (blk (twist M u v v v) I).det := by
  rw [det4, RingHom.map_det]
  congr 1
  ext x y
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, blk, Matrix.of_apply, hat4]
  split_ifs
  · rw [red2_lift4]
  · rw [map_zero]

lemma even_cast_four {n : ℕ} (h : Even n) : (2 : ZMod 4) * n = 0 := by
  obtain ⟨k, rfl⟩ := h
  have : ((2 * (k + k) : ℕ) : ZMod 4) = 0 := by rw [ZMod.natCast_eq_zero_iff]; omega
  rwa [Nat.cast_mul] at this

open Classical in
/-- Modulo 4, the number of the sets invariant under `σ` that do not contain `v`. -/
lemma card_invariant_four (σ : Perm V) (v : V) :
    ((univ.filter fun I : Finset V => v ∉ I ∧ ∀ x, x ∈ I ↔ σ x ∈ I).card : ZMod 4) =
      if ∀ x, σ.SameCycle v x then 1
      else if ∀ x y, ¬ σ.SameCycle v x → ¬ σ.SameCycle v y → σ.SameCycle x y then 2 else 0 := by
  have hinv : ∀ S : Finset V, (∀ x, x ∈ S ↔ σ x ∈ S) → ∀ x y, σ.SameCycle x y →
      (x ∈ S ↔ y ∈ S) := by
    intro S hS x y h
    constructor
    · intro hx
      exact sc_invariant (T := fun z => z ∈ S) (fun z => (hS z).1) hx h
    · intro hy
      exact sc_invariant (T := fun z => z ∈ S) (fun z => (hS z).1) hy h.symm
  by_cases h1 : ∀ x, σ.SameCycle v x
  · rw [ite_eq_left h1]
    have : (univ.filter fun I : Finset V => v ∉ I ∧ ∀ x, x ∈ I ↔ σ x ∈ I) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨k1, k2⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        exact fun x hx => k1 ((hinv S k2 _ _ (h1 x)).2 hx)
      · rintro rfl; simp
    rw [this, Finset.card_singleton, Nat.cast_one]
  rw [ite_eq_right h1]
  push Not at h1
  obtain ⟨z, hz⟩ := h1
  have toggle : ∀ w, ¬ σ.SameCycle v w → ∀ S : Finset V, (v ∉ S ∧ ∀ x, x ∈ S ↔ σ x ∈ S) →
      (v ∉ symmDiff S (univ.filter fun x => σ.SameCycle w x) ∧
        ∀ x, x ∈ symmDiff S (univ.filter fun x => σ.SameCycle w x) ↔
          σ x ∈ symmDiff S (univ.filter fun x => σ.SameCycle w x)) := by
    rintro w hw S ⟨k1, k2⟩
    have hv : v ∉ univ.filter fun x => σ.SameCycle w x := by simpa using fun k => hw k.symm
    refine ⟨by simp only [Finset.mem_symmDiff]; tauto, fun x => ?_⟩
    simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Perm.sameCycle_apply_right, ← k2 x]
  have hself : ∀ w, w ∈ univ.filter fun x => σ.SameCycle w x := fun w => by
    simp [Perm.SameCycle.refl]
  set X := univ.filter fun I : Finset V => v ∉ I ∧ ∀ x, x ∈ I ↔ σ x ∈ I with hX
  have hmX : ∀ S, S ∈ X ↔ (v ∉ S ∧ ∀ x, x ∈ S ↔ σ x ∈ S) := by simp [hX]
  have hhalf : (X.filter fun S => ¬ z ∉ S).card = (X.filter fun S => z ∉ S).card := by
    refine Finset.card_nbij' (fun S => symmDiff S (univ.filter fun x => σ.SameCycle z x))
      (fun S => symmDiff S (univ.filter fun x => σ.SameCycle z x)) ?_ ?_
      (fun S _ => symmDiff_symmDiff_cancel_right _ _)
      (fun S _ => symmDiff_symmDiff_cancel_right _ _)
    · intro S hS
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hS
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hmX _).2 (toggle z hz S ((hmX S).1 k1)), ?_⟩)
      have := hself z
      rw [Finset.mem_symmDiff]; tauto
    · intro S hS
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hS
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hmX _).2 (toggle z hz S ((hmX S).1 k1)), ?_⟩)
      have := hself z
      rw [Finset.mem_symmDiff]; tauto
  have htot : X.card = 2 * (X.filter fun S => z ∉ S).card := by
    have := Finset.card_filter_add_card_filter_not (s := X) (fun S => z ∉ S)
    omega
  rw [htot, Nat.cast_mul, Nat.cast_ofNat]
  split_ifs with h2
  · have : (X.filter fun S => z ∉ S) = {∅} := by
      ext S
      rw [Finset.mem_filter, hmX, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k1, k2⟩, k3⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        by_cases hvx : σ.SameCycle v x
        · exact k1 ((hinv S k2 _ _ hvx).2 hx)
        · exact k3 ((hinv S k2 _ _ (h2 z x hz hvx)).2 hx)
      · rintro rfl; simp
    rw [this, Finset.card_singleton, Nat.cast_one, mul_one]
  · push Not at h2
    obtain ⟨x, y, hx, hy, hxy⟩ := h2
    obtain ⟨w, hw, hzw⟩ : ∃ w, ¬ σ.SameCycle v w ∧ ¬ σ.SameCycle z w := by
      by_cases k : σ.SameCycle z x
      · exact ⟨y, hy, fun k' => hxy (k.symm.trans k')⟩
      · exact ⟨x, hx, k⟩
    refine even_cast_four (even_card_of_invol _
      (fun S => symmDiff S (univ.filter fun x => σ.SameCycle w x)) ?_
      (fun S _ => symmDiff_symmDiff_cancel_right _ _) ?_)
    · intro S hS
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hS
      refine Finset.mem_filter.2 ⟨(hmX _).2 (toggle w hw S ((hmX S).1 k1)), ?_⟩
      have : z ∉ univ.filter fun x => σ.SameCycle w x := by simpa using fun k => hzw k.symm
      rw [Finset.mem_symmDiff]; tauto
    · intro S _ h
      have h' := Finset.ext_iff.1 h w
      have := hself w
      simp only [Finset.mem_symmDiff] at h'
      tauto

lemma prod_hat4 (M : Matrix V V (ZMod 2)) (u v : V) (σ : Perm V)
    [Decidable (Good (fun x y => M x y = 1) u v σ)] :
    ∏ x, hat4 M u v x (σ x) = if Good (fun x y => M x y = 1) u v σ then 1 else 0 := by
  have hterm : ∀ x, hat4 M u v x (σ x) =
      if x = v then (if σ x = u then 1 else 0) else (if M x (σ x) = 1 then 1 else 0) := by
    intro x
    simp only [hat4, twist, Matrix.map_apply, Matrix.of_apply, swap_self, Equiv.refl_apply, lift4]
    by_cases hx : x = v
    · simp only [hx, ite_true]; split_ifs <;> simp_all
    · simp [hx]
  simp_rw [hterm]
  split_ifs with h
  · refine Finset.prod_eq_one fun x _ => ?_
    by_cases hx : x = v
    · subst hx; simp [h.1]
    · simp [hx, h.2 x hx]
  · by_cases h1 : σ v = u
    · have : ∃ x, x ≠ v ∧ M x (σ x) ≠ 1 := by
        by_contra k; push Not at k; exact h ⟨h1, k⟩
      obtain ⟨x, hx, hne⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx, hne])
    · exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [h1])

lemma two_mul_sign (σ : Perm V) : ((Perm.sign σ : ℤ) : ZMod 4) * 2 = 2 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> rw [h] <;> rfl

open Classical in
/-- The minor-product identity modulo 4, for a matrix that is preserved by an involution with at
least four moved points. -/
theorem sum_det4 {M : Matrix V V (ZMod 2)} (hM : Mᵀ = M) {τ : Perm V} (hτ : ∀ x, τ (τ x) = x)
    (hτM : ∀ x y, M (τ x) (τ y) = M x y) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    {a c : V} (ha : τ a ≠ a) (hc : τ c ≠ c) (hca : c ≠ a) (hca' : c ≠ τ a) :
    ∑ I : Finset V with v ∉ I, det4 M u v I =
      -(-1) ^ Fintype.card V * ((hamPerms (fun x y => M x y = 1) u v).card : ZMod 4) := by
  set E : V → V → Prop := fun x y => M x y = 1 with hE
  have hsymm : ∀ x y, E x y → E y x := fun x y h => by
    have : Mᵀ y x = M y x := by rw [hM]
    rw [Matrix.transpose_apply] at this
    exact this.symm.trans h
  let P : Perm V → Prop := fun π => (∃ x, ¬ π.SameCycle v x) ∧
    ∀ x y, ¬ π.SameCycle v x → ¬ π.SameCycle v y → π.SameCycle x y
  have htwo : Even (univ.filter fun π => Good E u v π ∧ P π).card := by
    refine even_card_two_cycles hsymm hτ (fun x y h => by rw [hE]; exact (hτM x y).trans h) hu hv
      ha hc hca hca' P ?_ ?_ (fun π h => h.2) _ (by simp)
    · rintro π ⟨h1, h2⟩
      simp only [P, sc_rev_iff]
      exact ⟨h1, h2⟩
    · rintro π ⟨⟨x, hx⟩, h2⟩
      simp only [P, Perm.sameCycle_conj, inv_eq_of_invol hτ, hv]
      exact ⟨⟨τ x, by rwa [hτ]⟩, fun x y k1 k2 => h2 _ _ k1 k2⟩
  have h1 : ∑ I : Finset V with v ∉ I, det4 M u v I = ∑ σ : Perm V,
      ((if Good E u v σ ∧ ∀ x, σ.SameCycle v x then -(-1) ^ Fintype.card V else 0) +
        2 * if Good E u v σ ∧ P σ then 1 else 0) := by
    unfold det4
    simp_rw [det_blk_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
      card_invariant_four, prod_hat4]
    by_cases hg : Good E u v σ
    · by_cases k1 : ∀ x, σ.SameCycle v x
      · have hnP : ¬ P σ := fun h => by obtain ⟨x, hx⟩ := h.1; exact hx (k1 x)
        have hmove : ∀ x, σ x ≠ x := by
          intro x hx
          have h3 : ∀ y, σ.SameCycle x y → y = x := fun y hy =>
            (Perm.SameCycle.eq_of_left hy hx).symm
          have := h3 v (k1 x).symm
          have h4 := h3 u ((k1 x).symm.trans (k1 u))
          exact huv (h4.trans this.symm)
        have hcyc : σ.IsCycle := ⟨v, hmove v, fun y _ => k1 y⟩
        have hsupp : σ.support = univ := by
          ext x; simp [Perm.mem_support, hmove x]
        have hsign : ((Perm.sign σ : ℤ) : ZMod 4) = -(-1) ^ Fintype.card V := by
          rw [hcyc.sign, hsupp, Finset.card_univ]; push_cast; ring
        have n1 : ¬ (Good E u v σ ∧ P σ) := fun h => hnP h.2
        rw [ite_eq_left k1, ite_eq_left hg, ite_eq_left ⟨hg, k1⟩, ite_eq_right n1, hsign]
        ring
      · have n1 : ¬ (Good E u v σ ∧ ∀ x, σ.SameCycle v x) := fun h => k1 h.2
        rw [ite_eq_right k1, ite_eq_left hg, ite_eq_right n1]
        by_cases k2 : ∀ x y, ¬ σ.SameCycle v x → ¬ σ.SameCycle v y → σ.SameCycle x y
        · have hP : P σ := ⟨by push Not at k1; exact k1, k2⟩
          rw [ite_eq_left k2, ite_eq_left ⟨hg, hP⟩, mul_one, mul_comm, two_mul_sign]; ring
        · have n2 : ¬ (Good E u v σ ∧ P σ) := fun h => k2 h.2.2
          rw [ite_eq_right k2, ite_eq_right n2]; ring
    · have n1 : ¬ (Good E u v σ ∧ ∀ x, σ.SameCycle v x) := fun h => hg h.1
      have n2 : ¬ (Good E u v σ ∧ P σ) := fun h => hg h.1
      rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right hg]; ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, even_cast_four htwo, add_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2

/-! ### Cancellation under the involution -/

lemma det4_map {M : Matrix V V (ZMod 2)} {τ : Perm V} (hτM : ∀ x y, M (τ x) (τ y) = M x y)
    {u v : V} (hu : τ u = u) (hv : τ v = v) (I : Finset V) :
    det4 M u v (I.map τ.toEmbedding) = det4 M u v I := by
  rw [det4, det4, ← Matrix.det_submatrix_equiv_self τ (blk (hat4 M u v) (I.map τ.toEmbedding))]
  congr 1
  ext x y
  have h1 : ∀ x, τ x ∈ I.map τ.toEmbedding ↔ x ∈ I := fun x => by
    rw [Finset.mem_map_equiv, symm_apply_apply]
  have hv' : τ x = v ↔ x = v := by rw [← τ.injective.eq_iff (a := x), hv]
  have hu' : τ y = u ↔ y = u := by rw [← τ.injective.eq_iff (a := y), hu]
  simp only [Matrix.submatrix_apply, blk, Matrix.of_apply, h1, hat4, Matrix.map_apply, twist,
    swap_self, Equiv.refl_apply, hv', hu', hτM]

/-- `x - [x odd]` in `ℤ/4`. -/
def corr4 (x : ZMod 4) : ZMod 4 := x - if red2 x = 1 then 1 else 0

lemma corr4_add_self (x : ZMod 4) : corr4 x + corr4 x = 0 := by
  unfold corr4; revert x; decide

/-- The sum of the minor products, expressed by the number of odd terms and the invariant sets. -/
theorem sum_det4_eq_card {M : Matrix V V (ZMod 2)} {τ : Perm V} (hτ : ∀ x, τ (τ x) = x)
    (hτM : ∀ x y, M (τ x) (τ y) = M x y) {u v : V} (hu : τ u = u) (hv : τ v = v) :
    ∑ I : Finset V with v ∉ I, det4 M u v I =
      ((univ.filter fun I : Finset V => v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0).card : ZMod 4) +
        ∑ I : Finset V with v ∉ I ∧ I.map τ.toEmbedding = I, corr4 (det4 M u v I) := by
  have hz : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
  have h1 : ∀ I, det4 M u v I = (if (blk (twist M u v v v) I).det ≠ 0 then 1 else 0) +
      corr4 (det4 M u v I) := by
    intro I
    rw [corr4, red2_det4]
    simp only [hz]
    ring
  rw [Finset.sum_congr rfl fun I _ => h1 I, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.filter_filter]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun I : Finset V => v ∉ I)
    (fun I => I.map τ.toEmbedding = I), Finset.filter_filter]
  convert add_zero _
  have hmm : ∀ I : Finset V, (I.map τ.toEmbedding).map τ.toEmbedding = I := fun I => by
    ext x
    have hs : ∀ x, τ.symm x = τ x := fun x => by rw [Equiv.symm_apply_eq, hτ]
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, hs, hs, hτ]
  refine Finset.sum_involution (fun I _ => I.map τ.toEmbedding) ?_ ?_ ?_ (fun I _ => hmm I)
  · intro I _; rw [det4_map hτM hu hv, corr4_add_self]
  · intro I hI _; exact (Finset.mem_filter.1 hI).2
  · intro I hI
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hI
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => ?_⟩, fun k => ?_⟩
    · rw [Finset.mem_map_equiv] at k
      have : τ.symm v = v := by rw [Equiv.symm_apply_eq, hv]
      rw [this] at k
      exact (Finset.mem_filter.1 h2).2 k
    · exact h3 (by rw [hmm] at k; exact k.symm)

end Research.Projects.SymmetricHamiltonianPathsMod4
