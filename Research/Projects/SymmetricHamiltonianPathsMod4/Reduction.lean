/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.BlockDet

/-!
# The reduction to minors modulo 2 (Theorem 6)

Let `M` be a symmetric matrix over `F_2` with `M² = 0`, preserved by an involution `τ` that fixes
`u ≠ v` and moves `6` or at least `10` points. Then, up to sign, `|hamPerms|` is congruent modulo 4
to the number of the sets `I` for which both complementary minors of the minor-product identity are
nonzero modulo 2 (`card_hamPerms_eq`, Theorem 6 of the attempt record).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The fixed points of `τ`. -/
abbrev Fix (τ : Perm V) := {x : V // τ x = x}

/-- One representative of every moved pair of `τ`. -/
abbrev Rep (τ : Perm V) := {x : V // Fintype.equivFin V x < Fintype.equivFin V (τ x)}

lemma Rep.moved {τ : Perm V} (r : Rep τ) : τ r.1 ≠ r.1 := fun h => by
  have := r.2
  rw [h] at this
  exact lt_irrefl _ this

/-- Fixed points, representatives, and the images of the representatives. -/
def parts (τ : Perm V) : (Fix τ ⊕ Rep τ) ⊕ Rep τ → V :=
  Sum.elim (Sum.elim (fun f => f.1) fun r => r.1) fun r => τ r.1

lemma parts_bijective {τ : Perm V} (hτ : ∀ x, τ (τ x) = x) : Function.Bijective (parts τ) := by
  constructor
  · rintro ((f | r) | r) ((g | t) | t) h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
    · have h : f.1 = t.1 := h
      exact absurd (by rw [← h, f.2]) t.moved
    · have h : f.1 = τ t.1 := h
      exact absurd (by rw [← h, ← f.2, h, hτ]) t.moved
    · have h : r.1 = g.1 := h
      exact absurd (by rw [h, g.2]) r.moved
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)
    · have h : r.1 = τ t.1 := h
      have h1 := r.2
      have h2 := t.2
      rw [h, hτ] at h1
      exact absurd (h1.trans h2) (lt_irrefl _)
    · have h : τ r.1 = g.1 := h
      exact absurd (by rw [h, ← g.2, ← h, hτ]) r.moved
    · have h : τ r.1 = t.1 := h
      have h1 := r.2
      have h2 := t.2
      rw [← h, hτ] at h2
      exact absurd (h1.trans h2) (lt_irrefl _)
    · exact congrArg Sum.inr (Subtype.ext (τ.injective h))
  · intro x
    rcases lt_trichotomy (Fintype.equivFin V x) (Fintype.equivFin V (τ x)) with h | h | h
    · exact ⟨Sum.inl (Sum.inr ⟨x, h⟩), rfl⟩
    · exact ⟨Sum.inl (Sum.inl ⟨x, ((Fintype.equivFin V).injective h).symm⟩), rfl⟩
    · exact ⟨Sum.inr ⟨τ x, by rwa [hτ]⟩, hτ x⟩

/-- `parts` as an equivalence. -/
noncomputable def partsEquiv {τ : Perm V} (hτ : ∀ x, τ (τ x) = x) :
    (Fix τ ⊕ Rep τ) ⊕ Rep τ ≃ V := Equiv.ofBijective _ (parts_bijective hτ)

lemma card_moved {τ : Perm V} (hτ : ∀ x, τ (τ x) = x) :
    (univ.filter fun x => τ x ≠ x).card = 2 * Fintype.card (Rep τ) := by
  have h1 := Fintype.card_congr (partsEquiv hτ)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_subtype (fun x => τ x = x)] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => τ x = x)
  rw [Finset.card_univ] at h2
  have h3 : (univ.filter fun x => τ x ≠ x).card = (univ.filter fun x => ¬ τ x = x).card := rfl
  omega

/-- The side of an element, for a set of fixed points and a set of representatives. -/
def side {τ : Perm V} (I : Finset (Fix τ)) (P : Finset (Rep τ)) :
    (Fix τ ⊕ Rep τ) ⊕ Rep τ → Prop :=
  Sum.elim (Sum.elim (fun f => f ∈ I) fun r => r ∈ P) fun r => r ∈ P

open Classical in
/-- The `τ`-invariant set with the given fixed points and moved pairs. -/
noncomputable def comb {τ : Perm V} (hτ : ∀ x, τ (τ x) = x) (I : Finset (Fix τ))
    (P : Finset (Rep τ)) : Finset V :=
  univ.filter fun x => side I P ((partsEquiv hτ).symm x)

lemma mem_comb {τ : Perm V} (hτ : ∀ x, τ (τ x) = x) {I : Finset (Fix τ)} {P : Finset (Rep τ)}
    (w : (Fix τ ⊕ Rep τ) ⊕ Rep τ) : parts τ w ∈ comb hτ I P ↔ side I P w := by
  classical
  have : (partsEquiv hτ).symm (parts τ w) = w := (partsEquiv hτ).symm_apply_apply w
  simp only [comb, Finset.mem_filter, Finset.mem_univ, true_and, this]

lemma hat4_tau {M : Matrix V V (ZMod 2)} {τ : Perm V} (hτM : ∀ x y, M (τ x) (τ y) = M x y)
    {u v : V} (hu : τ u = u) (hv : τ v = v) (x y : V) :
    hat4 M u v (τ x) (τ y) = hat4 M u v x y := by
  have hv' : τ x = v ↔ x = v := by rw [← τ.injective.eq_iff (a := x), hv]
  have hu' : τ y = u ↔ y = u := by rw [← τ.injective.eq_iff (a := y), hu]
  simp only [hat4, Matrix.map_apply, twist, Matrix.of_apply, swap_self, Equiv.refl_apply, hv', hu',
    hτM]

/-- The product of complementary minors of an invariant set, in blocks. -/
lemma det4_comb {M : Matrix V V (ZMod 2)} {τ : Perm V} (hτ : ∀ x, τ (τ x) = x)
    (hτM : ∀ x y, M (τ x) (τ y) = M x y) {u v : V} (hu : τ u = u) (hv : τ v = v)
    (I : Finset (Fix τ)) (P : Finset (Rep τ)) :
    det4 M u v (comb hτ I P) =
      (bigM (blk (Matrix.of fun f g : Fix τ => hat4 M u v f.1 g.1) I)
        (blkR (Matrix.of fun (f : Fix τ) (r : Rep τ) => hat4 M u v f.1 r.1) I P)
        (blkC (Matrix.of fun (r : Rep τ) (f : Fix τ) => hat4 M u v r.1 f.1) I P)
        (blk (Matrix.of fun r t : Rep τ => hat4 M u v r.1 t.1) P)
        (blk (Matrix.of fun r t : Rep τ => hat4 M u v r.1 (τ t.1)) P)).det := by
  rw [det4, ← Matrix.det_submatrix_equiv_self (partsEquiv hτ)]
  congr 1
  have hinv := hat4_tau hτM hu hv
  have hcol : ∀ x y, hat4 M u v (τ x) y = hat4 M u v x (τ y) := fun x y => by
    rw [← hinv x (τ y), hτ]
  have hblk : ∀ w w', (blk (hat4 M u v) (comb hτ I P)).submatrix (partsEquiv hτ) (partsEquiv hτ)
      w w' = @ite _ (side I P w ↔ side I P w') (Classical.propDecidable _)
        (hat4 M u v (parts τ w) (parts τ w')) 0 := by
    intro w w'
    have h1 : partsEquiv hτ w ∈ comb hτ I P ↔ side I P w := mem_comb hτ w
    have h2 : partsEquiv hτ w' ∈ comb hτ I P ↔ side I P w' := mem_comb hτ w'
    rw [Matrix.submatrix_apply, blk, Matrix.of_apply]
    by_cases h : side I P w ↔ side I P w'
    · rw [ite_eq_left h, ite_eq_left (by rw [h1, h2]; exact h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (by rw [h1, h2]; exact h)]
  ext w w'
  rw [hblk]
  rcases w with (f | r) | r <;> rcases w' with (g | t) | t <;>
    simp only [side, parts, bigM, blk, blkR, blkC, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl,
      fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr, Matrix.of_apply, hinv, hcol]
  all_goals congr 1
  · rw [← hinv, f.2, hτ]
  · rw [g.2]

/-- The matrix of the moved pairs, `Q(r, t) = M(r, t) + M(r, τ t)`. -/
def pairQ (M : Matrix V V (ZMod 2)) (τ : Perm V) : Matrix (Rep τ) (Rep τ) (ZMod 2) :=
  Matrix.of fun r t => M r.1 t.1 + M r.1 (τ t.1)

lemma pairQ_symm {M : Matrix V V (ZMod 2)} (hM : Mᵀ = M) {τ : Perm V} (hτ : ∀ x, τ (τ x) = x)
    (hτM : ∀ x y, M (τ x) (τ y) = M x y) : (pairQ M τ)ᵀ = pairQ M τ := by
  have hs : ∀ x y, M x y = M y x := fun x y => by
    conv_lhs => rw [← hM]
    rfl
  ext r t
  simp only [pairQ, Matrix.transpose_apply, Matrix.of_apply]
  rw [hs t.1 r.1, hs t.1 (τ r.1), ← hτM (τ r.1) t.1, hτ]

lemma pairQ_sq {M : Matrix V V (ZMod 2)} (h2 : M * M = 0) {τ : Perm V} (hτ : ∀ x, τ (τ x) = x)
    (hτM : ∀ x y, M (τ x) (τ y) = M x y) : pairQ M τ * pairQ M τ = 0 := by
  ext r t
  have h3 : ∑ x, M r.1 x * (M x t.1 + M x (τ t.1)) = 0 := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have := congrFun (congrFun h2 r.1) t.1
    have h' := congrFun (congrFun h2 r.1) (τ t.1)
    rw [Matrix.mul_apply] at this h'
    rw [this, h']; rfl
  rw [← Equiv.sum_comp (partsEquiv hτ), Fintype.sum_sum_type, Fintype.sum_sum_type] at h3
  have h4 : ∀ f : Fix τ, M f.1 t.1 + M f.1 (τ t.1) = 0 := fun f => by
    rw [← hτM f.1 t.1, f.2, CharTwo.add_self_eq_zero]
  have e1 : ∀ f : Fix τ, partsEquiv hτ (Sum.inl (Sum.inl f)) = f.1 := fun f => rfl
  have e2 : ∀ f : Rep τ, partsEquiv hτ (Sum.inl (Sum.inr f)) = f.1 := fun f => rfl
  have e3 : ∀ f : Rep τ, partsEquiv hτ (Sum.inr f) = τ f.1 := fun f => rfl
  simp_rw [e1, e2, e3, h4, mul_zero] at h3
  rw [Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib] at h3
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h3]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h5 : M (τ s.1) t.1 = M s.1 (τ t.1) := by rw [← hτM s.1 (τ t.1), hτ]
  have h6 : M (τ s.1) (τ t.1) = M s.1 t.1 := hτM _ _
  rw [h5, h6]
  simp only [pairQ, Matrix.of_apply]
  ring

open Classical in
/-- The invariant sets contribute nothing if the number of moved pairs is `3` or at least `5`. -/
theorem sum_corr4_invariant {M : Matrix V V (ZMod 2)} (hM : Mᵀ = M) (h2 : M * M = 0) {τ : Perm V}
    (hτ : ∀ x, τ (τ x) = x) (hτM : ∀ x y, M (τ x) (τ y) = M x y) {u v : V} (hu : τ u = u)
    (hv : τ v = v) (hm : Fintype.card (Rep τ) = 3 ∨ 5 ≤ Fintype.card (Rep τ)) :
    ∑ I : Finset V with v ∉ I ∧ I.map τ.toEmbedding = I, corr4 (det4 M u v I) = 0 := by
  let v' : Fix τ := ⟨v, hv⟩
  have hs : ∀ x, τ.symm x = τ x := fun x => by rw [Equiv.symm_apply_eq, hτ]
  have h1 : ∑ I : Finset V with v ∉ I ∧ I.map τ.toEmbedding = I, corr4 (det4 M u v I) =
      ∑ q ∈ (univ.filter fun I : Finset (Fix τ) => v' ∉ I) ×ˢ (univ : Finset (Finset (Rep τ))),
        corr4 (det4 M u v (comb hτ q.1 q.2)) := by
    symm
    have mc : ∀ (I : Finset (Fix τ)) (P : Finset (Rep τ)) (w : (Fix τ ⊕ Rep τ) ⊕ Rep τ),
        parts τ w ∈ comb hτ I P ↔ side I P w := fun I P w => mem_comb hτ w
    refine Finset.sum_nbij' (fun q => comb hτ q.1 q.2)
      (fun I => (univ.filter fun f : Fix τ => f.1 ∈ I, univ.filter fun r : Rep τ => r.1 ∈ I))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨I, P⟩ hq
      have hq := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => hq ?_, ?_⟩
      · exact (mc I P (Sum.inl (Sum.inl v'))).1 k
      · ext x
        obtain ⟨w, rfl⟩ := (parts_bijective hτ).2 x
        rw [Finset.mem_map_equiv, hs]
        rcases w with (f | r) | r
        · have : τ (parts τ (Sum.inl (Sum.inl f))) = parts τ (Sum.inl (Sum.inl f)) := f.2
          rw [this]
        · have : τ (parts τ (Sum.inl (Sum.inr r))) = parts τ (Sum.inr r) := rfl
          rw [this, mc, mc]; rfl
        · have : τ (parts τ (Sum.inr r)) = parts τ (Sum.inl (Sum.inr r)) := hτ r.1
          rw [this, mc, mc]; rfl
    · intro I hI
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => ?_⟩,
        Finset.mem_univ _⟩
      exact (Finset.mem_filter.1 hI).2.1 (Finset.mem_filter.1 k).2
    · rintro ⟨I, P⟩ _
      refine Prod.ext ?_ ?_
      · ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mc I P (Sum.inl (Sum.inl f))
      · ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mc I P (Sum.inl (Sum.inr r))
    · intro I hI
      have hI := (Finset.mem_filter.1 hI).2.2
      have hI' : ∀ x, τ x ∈ I ↔ x ∈ I := fun x => by
        conv_rhs => rw [← hI, Finset.mem_map_equiv, hs]
      ext x
      obtain ⟨w, rfl⟩ := (parts_bijective hτ).2 x
      rw [mc]
      rcases w with (f | r) | r
      · simp [side, parts]
      · simp [side, parts]
      · simp [side, parts, hI']
  rw [h1, Finset.sum_product]
  refine Finset.sum_eq_zero fun I _ => ?_
  simp_rw [det4_comb hτ hτM hu hv]
  have hQ : (((Matrix.of fun r t : Rep τ => hat4 M u v r.1 t.1) +
      Matrix.of fun r t : Rep τ => hat4 M u v r.1 (τ t.1)).map red2) = pairQ M τ := by
    ext r t
    have hr : r.1 ≠ v := fun k => r.moved (by rw [k, hv])
    rw [Matrix.map_apply, Matrix.add_apply, map_add]
    simp only [Matrix.of_apply, hat4, Matrix.map_apply, red2_lift4, twist, swap_self,
      Equiv.refl_apply, pairQ, ite_eq_right hr]
  exact sum_corr4_bigM _ _ _ _ _ I (by rw [hQ]; exact pairQ_symm hM hτ hτM)
    (by rw [hQ]; exact pairQ_sq h2 hτ hτM) hm

open Classical in
/-- **Theorem 6** (combinatorial form). -/
theorem card_hamPerms_eq {M : Matrix V V (ZMod 2)} (hM : Mᵀ = M) (h2 : M * M = 0) {τ : Perm V}
    (hτ : ∀ x, τ (τ x) = x) (hτM : ∀ x y, M (τ x) (τ y) = M x y) {u v : V} (huv : u ≠ v)
    (hu : τ u = u) (hv : τ v = v) {a c : V} (ha : τ a ≠ a) (hc : τ c ≠ c) (hca : c ≠ a)
    (hca' : c ≠ τ a) (hm : Fintype.card (Rep τ) = 3 ∨ 5 ≤ Fintype.card (Rep τ)) :
    -(-1) ^ Fintype.card V * ((hamPerms (fun x y => M x y = 1) u v).card : ZMod 4) =
      ((univ.filter fun I : Finset V => v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0).card :
        ZMod 4) := by
  rw [← sum_det4 hM hτ hτM huv hu hv ha hc hca hca', sum_det4_eq_card hτ hτM hu hv]
  have := sum_corr4_invariant hM h2 hτ hτM hu hv hm
  rw [add_eq_left]
  convert this

end Research.Projects.SymmetricHamiltonianPathsMod4
