/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Forms
public import Research.Projects.SymmetricHamiltonianPathsMod4.Theta

/-!
# Products of three brackets

For a self-dual code `C` of length `2 s` and three pairs of coordinates `u ≠ v`, `x ≠ y`, `z ≠ w`,
the number of the sets `J` of `s - 2` coordinates such that `J ∪ {u, v}`, `J ∪ {x, y}` and
`J ∪ {z, w}` are all information sets is even if `s ≥ 6` (`even_card_triple`). The three pairs may
have common elements.

The proof uses the trilinear form `tri a b c = ∑ x, a x * b x * c x` on `C`. By a count of words and
the Cauchy–Binet formula, the number is modulo 2 the sum, over the words `a` of `C` that vanish at
`u` and `v`, of the determinant of `tri a` between the words vanishing at `x`, `y` and the words
vanishing at `z`, `w`. That determinant is `a z + a w` times the determinant of an alternating
matrix of order `s - 2` (`det_tri_eq`), whose expansion modulo 2 is a sum of products of
`(s - 2) / 2` linear functions of `a`. So the sum is one of products of `s / 2` linear functions
over a space of dimension `s - 2`, and it vanishes if `s / 2 < s - 2`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {C : Code Ω} {s : ℕ}

/-! ### Sums of products of few linear functions -/

section Sums

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

/-- A function on a space over `F_2` that depends on fewer linear functions than the dimension has
sum zero. -/
lemma sum_eq_zero_of_invariant {κ : Type*} [Fintype κ] (L : W →ₗ[ZMod 2] (κ → ZMod 2))
    (f : W → ZMod 2) (hf : ∀ w w₀, L w₀ = 0 → f (w + w₀) = f w)
    (h : Fintype.card κ < Module.finrank (ZMod 2) W) : ∑ w, f w = 0 := by
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rwa [Module.finrank_fintype_fun_eq_card])
  obtain ⟨w₀, h0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h2 : w₀ + w₀ = 0 := by
    have : (2 : ZMod 2) • w₀ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rwa [two_smul] at this
  refine Finset.sum_involution (fun w _ => w + w₀) (fun w _ => ?_) (fun w _ _ => ?_)
    (fun w _ => Finset.mem_univ _) fun w _ => ?_
  · rw [hf w w₀ h0, CharTwo.add_self_eq_zero]
  · exact fun k => hne (by simpa using k)
  · rw [add_assoc, h2, add_zero]

/-- The sum over a space `W` over `F_2` of a linear function times the determinant of an alternating
matrix of order `n` with linear entries is zero if `n + 2 < 2 dim W`. -/
lemma sum_mul_det_alternating {ι : Type*} [Fintype ι] [LinearOrder ι] (l : W →ₗ[ZMod 2] ZMod 2)
    (A : ι → ι → W →ₗ[ZMod 2] ZMod 2) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (h : Fintype.card ι + 2 < 2 * Module.finrank (ZMod 2) W) :
    ∑ w, l w * (Matrix.of fun i j => A i j w).det = 0 := by
  have h1 : ∀ w, l w * (Matrix.of fun i j => A i j w).det =
      ∑ σ : Perm ι, l w * ∏ i, A i (σ i) w := fun w => by
    rw [det_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [sign_zmod_two, one_mul]; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinv : ∀ σ : Perm ι, ∀ w, ∏ i, A i (σ⁻¹ i) w = ∏ i, A i (σ i) w := fun σ w => by
    rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun i _ => by
      rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, hs]
  refine Finset.sum_involution (fun σ _ => σ⁻¹) (fun σ _ => ?_) (fun σ _ hne h2 => hne ?_)
    (fun σ _ => Finset.mem_univ _) fun σ _ => inv_inv σ
  · simp_rw [hinv]; rw [CharTwo.add_self_eq_zero]
  have hσ : ∀ i, σ (σ i) = i := fun i => by
    conv_lhs => arg 1; rw [← h2]
    exact σ.symm_apply_apply i
  by_cases hfix : ∃ i, σ i = i
  · obtain ⟨i, hi⟩ := hfix
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hd]; rfl), mul_zero]
  push Not at hfix
  let R := {i : ι // i < σ i}
  have hR : 2 * Fintype.card R = Fintype.card ι := by
    have e1 : (univ.filter fun i : ι => ¬ i < σ i).card = (univ.filter fun i : ι => i < σ i).card := by
      refine Finset.card_nbij' σ σ ?_ ?_ (fun i _ => hσ i) fun i _ => hσ i
      · intro i hi
        have := (Finset.mem_filter.1 hi).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        rw [hσ]
        exact lt_of_le_of_ne (not_lt.1 this) (hfix i)
      · intro i hi
        have := (Finset.mem_filter.1 hi).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        rw [hσ]
        exact not_lt.2 this.le
    have e2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => i < σ i)
    rw [Finset.card_univ] at e2
    rw [Fintype.card_subtype]
    omega
  let L : W →ₗ[ZMod 2] (Option R → ZMod 2) :=
    LinearMap.pi fun o => o.elim l fun r => A r.1 (σ r.1)
  refine sum_eq_zero_of_invariant L _ (fun w w₀ h0 => ?_) (by rw [Fintype.card_option]; omega)
  have hl : l w₀ = 0 := congrFun h0 none
  have hr : ∀ i, A i (σ i) w₀ = 0 := fun i => by
    rcases lt_or_gt_of_ne (hfix i) with k | k
    · have := congrFun h0 (some ⟨σ i, by rw [hσ]; exact k⟩)
      change A (σ i) (σ (σ i)) w₀ = 0 at this
      rwa [hσ, hs] at this
    · exact congrFun h0 (some ⟨i, k⟩)
  rw [map_add, hl, add_zero]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [map_add, hr, add_zero]

end Sums

/-! ### The trilinear form -/

/-- The trilinear form `∑ x, a x * b x * c x`. -/
def tri (a b c : Ω → ZMod 2) : ZMod 2 := ∑ x, a x * (b x * c x)

lemma tri_comm (a b c : Ω → ZMod 2) : tri a b c = tri a c b :=
  Finset.sum_congr rfl fun x _ => by ring

lemma tri_add_left (a a' b c : Ω → ZMod 2) : tri (a + a') b c = tri a b c + tri a' b c := by
  rw [tri, tri, tri, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply]; ring

lemma tri_add_right (a b c c' : Ω → ZMod 2) : tri a b (c + c') = tri a b c + tri a b c' := by
  rw [tri, tri, tri, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply]; ring

lemma tri_smul_left (t : ZMod 2) (a b c : Ω → ZMod 2) : tri (t • a) b c = t * tri a b c := by
  rw [tri, tri, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

lemma tri_smul_right (t : ZMod 2) (a b c : Ω → ZMod 2) : tri a b (t • c) = t * tri a b c := by
  rw [tri, tri, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

lemma tri_zero_left (b c : Ω → ZMod 2) : tri 0 b c = 0 :=
  Finset.sum_eq_zero fun x _ => by rw [Pi.zero_apply, zero_mul]

lemma tri_one_left (hC : Orth C) {b c : Ω → ZMod 2} (hb : b ∈ C) (hc : c ∈ C) : tri 1 b c = 0 := by
  refine Eq.trans ?_ (hC b hb c hc)
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.one_apply, one_mul]

lemma tri_one_right (hC : Orth C) {a b : Ω → ZMod 2} (ha : a ∈ C) (hb : b ∈ C) :
    tri a b 1 = 0 := by
  refine Eq.trans ?_ (hC a ha b hb)
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.one_apply, mul_one]

lemma tri_self_right (hC : Orth C) {a b : Ω → ZMod 2} (ha : a ∈ C) (hb : b ∈ C) :
    tri a b a = 0 := by
  have h0 : ∀ p q : ZMod 2, p * (q * p) = p * q := by decide
  refine Eq.trans ?_ (hC a ha b hb)
  exact Finset.sum_congr rfl fun x _ => h0 _ _

lemma tri_diag (hC : Orth C) {a b : Ω → ZMod 2} (ha : a ∈ C) (hb : b ∈ C) : tri a b b = 0 := by
  have h0 : ∀ p q : ZMod 2, p * (q * q) = p * q := by decide
  refine Eq.trans ?_ (hC a ha b hb)
  exact Finset.sum_congr rfl fun x _ => h0 _ _

section Det

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N₁ N₂ : Code Ω}

/-- The matrix of `tri a` between the words of two bases. -/
noncomputable def triM (b₁ : Module.Basis ι (ZMod 2) N₁) (b₂ : Module.Basis ι (ZMod 2) N₂) (a : Ω → ZMod 2) :
    Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j => tri a (b₁ i).1 (b₂ j).1

lemma tri_sum_left (b₁ : Module.Basis ι (ZMod 2) N₁) (v : ι → ZMod 2) (a c : Ω → ZMod 2) :
    ∑ i, v i * tri a (b₁ i).1 c = tri a (∑ i, v i • b₁ i : N₁).1 c := by
  simp only [tri, Finset.mul_sum, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

lemma det_triM_ne_zero_iff (b₁ : Module.Basis ι (ZMod 2) N₁) (b₂ : Module.Basis ι (ZMod 2) N₂)
    (a : Ω → ZMod 2) :
    (triM b₁ b₂ a).det ≠ 0 ↔ ∀ b ∈ N₁, (∀ c ∈ N₂, tri a b c = 0) → b = 0 := by
  rw [ne_eq, ← Matrix.exists_vecMul_eq_zero_iff]
  have hv : ∀ v : ι → ZMod 2, ∀ j, (v ᵥ* triM b₁ b₂ a) j = tri a (∑ i, v i • b₁ i : N₁).1 (b₂ j).1 :=
    fun v j => by rw [← tri_sum_left]; rfl
  constructor
  · intro h b hb h0
    by_contra hne
    refine h ⟨b₁.repr ⟨b, hb⟩, fun k => hne ?_, funext fun j => ?_⟩
    · have := b₁.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => congrFun k i)
      exact congrArg Subtype.val this
    · rw [hv, b₁.sum_repr]; exact h0 _ (b₂ j).2
  · rintro h ⟨v, hne, h0⟩
    have h1 : (∑ i, v i • b₁ i : N₁) = 0 := by
      refine Subtype.ext (h _ (∑ i, v i • b₁ i : N₁).2 fun c hc => ?_)
      have h2 := tri_sum_left b₂ (b₂.repr ⟨c, hc⟩) a (∑ i, v i • b₁ i : N₁).1
      rw [b₂.sum_repr] at h2
      rw [tri_comm, ← h2]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [tri_comm, ← hv, h0, Pi.zero_apply, mul_zero]
    exact hne (funext fun i => Fintype.linearIndependent_iff.1 b₁.linearIndependent v h1 i)

lemma det_triM_swap (b₁ : Module.Basis ι (ZMod 2) N₁) (b₂ : Module.Basis ι (ZMod 2) N₂)
    (a : Ω → ZMod 2) : (triM b₁ b₂ a).det = (triM b₂ b₁ a).det := by
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact tri_comm _ _ _

end Det

/-- If a word `a` separates `p` and `q`, a word orthogonal under `tri a` to the words that vanish at
`p` and `q` is orthogonal to all words. -/
lemma tri_eq_zero_of_separates (hC : Orth C) (h1 : 1 ∈ C) {a b : Ω → ZMod 2} (ha : a ∈ C)
    (hb : b ∈ C) {p q : Ω} (hpq : a p + a q = 1) (h : ∀ c ∈ sub2 C p q, tri a b c = 0) :
    ∀ c ∈ C, tri a b c = 0 := by
  intro c hc
  let m := c p + c q
  let l := c p + m * a p
  have hmem : c + (l • 1 + m • a) ∈ sub2 C p q := by
    refine ⟨C.add_mem hc (C.add_mem (C.smul_mem _ h1) (C.smul_mem _ ha)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, l, m]
      generalize c p = x; generalize c q = y; generalize a p = z
      revert x y z; decide
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, l, m]
      revert hpq
      generalize c p = x; generalize c q = y; generalize a p = z; generalize a q = t
      revert x y z t; decide
  have := h _ hmem
  rwa [tri_add_right, tri_add_right, tri_smul_right, tri_smul_right, tri_one_right hC ha hb,
    tri_self_right hC ha hb, mul_zero, mul_zero, add_zero, add_zero] at this

/-- If a word `a ≠ 0, 1` does not separate `p` and `q`, some nonzero word vanishing at `p` and `q`
is orthogonal under `tri a` to all words. -/
lemma exists_radical (hC : Orth C) (h1 : 1 ∈ C) {a : Ω → ZMod 2} (ha : a ∈ C) (h0 : a ≠ 0)
    (h01 : a ≠ 1) {p q : Ω} (hpq : a p + a q ≠ 1) :
    ∃ r ∈ sub2 C p q, r ≠ 0 ∧ ∀ c ∈ C, tri a r c = 0 := by
  have hpq := z2_ne_one hpq
  rcases z2_cases (a p) with k | k
  · refine ⟨a, ⟨ha, k, by rwa [k, zero_add] at hpq⟩, h0, fun c hc => ?_⟩
    rw [tri_comm, tri_self_right hC ha hc]
  · refine ⟨1 + a, ⟨C.add_mem h1 ha, by rw [Pi.add_apply, k]; rfl, ?_⟩, fun k' => h01 ?_,
      fun c hc => ?_⟩
    · rw [k] at hpq; rw [Pi.add_apply, Pi.one_apply]; exact hpq
    · funext x
      have := congrFun k' x
      rw [Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero] at this
      exact this.symm
    · rw [tri_comm, tri_add_right, tri_one_right hC ha hc, tri_self_right hC ha hc, add_zero]

/-- The determinant of `tri a` between the words vanishing at `x`, `y` and those vanishing at `z`,
`w` is the alternating determinant for `x`, `y` if `a` separates `z` and `w`, and zero otherwise. -/
lemma det_tri_eq (hC : Orth C) (h1 : 1 ∈ C) {n : ℕ} (hn : 0 < n) {x y z w : Ω}
    (b₁ : Module.Basis (Fin n) (ZMod 2) (sub2 C x y))
    (b₂ : Module.Basis (Fin n) (ZMod 2) (sub2 C z w)) {a : Ω → ZMod 2} (ha : a ∈ C) :
    (triM b₁ b₂ a).det = (a z + a w) * (triM b₁ b₁ a).det := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hzw : a z + a w = 1
  · have key : (triM b₁ b₂ a).det ≠ 0 ↔ (triM b₁ b₁ a).det ≠ 0 := by
      rw [det_triM_ne_zero_iff, det_triM_ne_zero_iff]
      constructor
      · intro h b hb h0
        by_cases hxy : a x + a y = 1
        · exact h b hb fun c hc => tri_eq_zero_of_separates hC h1 ha hb.1 hxy h0 c hc.1
        · have ha0 : a ≠ 0 := fun k => by
            rw [k] at hzw; exact absurd hzw (show ¬ (0 + 0 : ZMod 2) = 1 by decide)
          have ha1 : a ≠ 1 := fun k => by
            rw [k] at hzw; exact absurd hzw (show ¬ (1 + 1 : ZMod 2) = 1 by decide)
          obtain ⟨r, hr, hr0, hr1⟩ := exists_radical hC h1 ha ha0 ha1 hxy
          exact absurd (h r hr fun c hc => hr1 c hc.1) hr0
      · intro h b hb h0
        exact h b hb fun c hc => tri_eq_zero_of_separates hC h1 ha hb.1 hzw h0 c hc.1
    rw [hzw, one_mul]
    by_cases k : (triM b₁ b₁ a).det = 0
    · rw [k]; by_contra k'; exact key.1 k' k
    · rw [z2_ne_zero k, z2_ne_zero (key.2 k)]
  · rw [z2_ne_one hzw, zero_mul]
    by_cases h01 : a = 0 ∨ a = 1
    · have : triM b₁ b₂ a = 0 := by
        ext i j
        rcases h01 with rfl | rfl
        · exact tri_zero_left _ _
        · exact tri_one_left hC (b₁ i).2.1 (b₂ j).2.1
      rw [this, Matrix.det_zero]
    · push Not at h01
      obtain ⟨r, hr, hr0, hr1⟩ := exists_radical hC h1 ha h01.1 h01.2 hzw
      rw [det_triM_swap]
      by_contra k
      exact hr0 ((det_triM_ne_zero_iff b₂ b₁ a).1 k r hr fun c hc => hr1 c hc.1)

/-! ### The count -/

open Classical in
/-- The number of words of a code that vanish on a set of `dim` coordinates is odd exactly when the
set is an information set. -/
lemma card_vanishing (N : Code Ω) {J : Finset Ω} (hJ : J.card = Module.finrank (ZMod 2) N) :
    (((univ : Finset N).filter fun a => ∀ j ∈ J, a.1 j = 0).card : ZMod 2) =
      if Info N J then 1 else 0 := by
  split_ifs with h
  · have : ((univ : Finset N).filter fun a => ∀ j ∈ J, a.1 j = 0) = {0} := by
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun k => Subtype.ext (h.2 a.1 a.2 k.2), fun k => ⟨Finset.mem_univ _, fun j _ => by
        rw [k]; rfl⟩⟩
    rw [this, Finset.card_singleton, Nat.cast_one]
  · have : ∃ d : N, (∀ j ∈ J, d.1 j = 0) ∧ d ≠ 0 := by
      by_contra k
      push Not at k
      exact h ⟨hJ, fun c hc h0 => congrArg Subtype.val (k ⟨c, hc⟩ h0)⟩
    obtain ⟨d, hd, hd0⟩ := this
    have h2 : d + d = 0 := Subtype.ext (funext fun x => CharTwo.add_self_eq_zero (d.1 x))
    rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    refine even_card_of_invol _ (fun a => a + d) (fun a ha => ?_) (fun a _ => ?_) fun a _ k => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => ?_⟩
      change a.1 j + d.1 j = 0
      rw [(Finset.mem_filter.1 ha).2 j hj, hd j hj, add_zero]
    · rw [add_assoc, h2, add_zero]
    · exact hd0 (by simpa using k)

lemma Info.not_mem_sub2 {p q : Ω} {J : Finset Ω} (h : Info (sub2 C p q) J) : p ∉ J ∧ q ∉ J := by
  constructor <;> intro k
  · obtain ⟨d, hd, h1, _⟩ := h.exists_word k
    rw [hd.2.1] at h1; exact zero_ne_one h1
  · obtain ⟨d, hd, h1, _⟩ := h.exists_word k
    rw [hd.2.2] at h1; exact zero_ne_one h1

lemma mem_pairSets_iff_info (hC : Module.finrank (ZMod 2) C = s) {p q : Ω} (hpq : p ≠ q)
    (hr : Module.finrank (ZMod 2) (sub2 C p q) + 2 = s) {J : Finset Ω} :
    J ∈ pairSets C s p q ↔ Info (sub2 C p q) J := by
  constructor
  · intro h
    exact (mem_pairSets_iff_sub2 hC hpq hr (mem_pairSets.1 h).1 (mem_pairSets.1 h).2.1).1 h
  · intro h
    exact (mem_pairSets_iff_sub2 hC hpq hr h.not_mem_sub2.1 h.not_mem_sub2.2).2 h

/-- **Three brackets.** For `s ≥ 6` the number of sets `J` of `s - 2` coordinates such that `J`
together with each of three given pairs is an information set is even. -/
theorem even_card_triple (hC : SelfDual C s) (hs : 6 ≤ s) {u v x y z w : Ω} (huv : u ≠ v)
    (hxy : x ≠ y) (hzw : z ≠ w) :
    Even (pairSets C s u v ∩ (pairSets C s x y ∩ pairSets C s z w)).card := by
  classical
  rcases (pairSets C s u v ∩ (pairSets C s x y ∩ pairSets C s z w)).eq_empty_or_nonempty with
    h | ⟨J₀, h₀⟩
  · rw [h]; exact even_two_mul 0
  obtain ⟨k1, k2⟩ := Finset.mem_inter.1 h₀
  obtain ⟨k2, k3⟩ := Finset.mem_inter.1 k2
  have hc := (mem_pairSets.1 k1).2.2.1
  have h1 : (1 : Ω → ZMod 2) ∈ C := hC.one_mem (mem_pairSets.1 k1).2.2.2
  have r1 := finrank_sub2 k1
  have r2 := finrank_sub2 k2
  have r3 := finrank_sub2 k3
  let b₁ := Module.finBasisOfFinrankEq (ZMod 2) (sub2 C x y) r2
  let b₂ := Module.finBasisOfFinrankEq (ZMod 2) (sub2 C z w) r3
  have e1 : ((pairSets C s u v ∩ (pairSets C s x y ∩ pairSets C s z w)).card : ZMod 2) =
      ∑ a : sub2 C u v, (triM b₁ b₂ a.1).det := by
    have h3 : pairSets C s u v ∩ (pairSets C s x y ∩ pairSets C s z w) =
        (univ.filter fun J => Info (sub2 C x y) J ∧ Info (sub2 C z w) J).filter
          fun J => Info (sub2 C u v) J := by
      ext J
      rw [Finset.mem_inter, Finset.mem_inter, mem_pairSets_iff_info hC.finrank huv (by omega),
        mem_pairSets_iff_info hC.finrank hxy (by omega),
        mem_pairSets_iff_info hC.finrank hzw (by omega), Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨Finset.mem_univ _, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [h3, ← Finset.sum_boole]
    have h4 : ∀ J ∈ univ.filter fun J => Info (sub2 C x y) J ∧ Info (sub2 C z w) J,
        (if Info (sub2 C u v) J then (1 : ZMod 2) else 0) =
          ∑ a : sub2 C u v, if ∀ j ∈ J, a.1 j = 0 then 1 else 0 := fun J hJ => by
      rw [← card_vanishing _ (by rw [(Finset.mem_filter.1 hJ).2.1.1, r1, r2]), Finset.sum_boole]
    rw [Finset.sum_congr rfl h4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h5 := card_info_inter b₁ b₂ (zeros a.1)
    have h6 : (Matrix.of fun i j => ∑ t ∈ zeros a.1, (b₁ i).1 t * (b₂ j).1 t) = triM b₁ b₂ a.1 := by
      ext i j
      have h7 := hC.orth _ (b₁ i).2.1 _ (b₂ j).2.1
      have h8 : ∀ p q : ZMod 2, (if p = 0 then q else 0) = q + p * q := by decide
      simp only [Matrix.of_apply, zeros, triM, tri]
      rw [Finset.sum_filter, Finset.sum_congr rfl fun t _ => h8 (a.1 t) _, Finset.sum_add_distrib]
      rw [show ∑ t, (b₁ i).1 t * (b₂ j).1 t = 0 from h7, zero_add]
    rw [h6] at h5
    rw [← h5, Finset.sum_boole, Finset.filter_filter]
    congr 2
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    rw [and_comm]
    exact and_congr_left fun _ => ⟨fun h j hj => mem_zeros.2 (h j hj), fun h j hj =>
      mem_zeros.1 (h hj)⟩
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, e1]
  let l : sub2 C u v →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => a.1 z + a.1 w
      map_add' := fun a b => by
        change a.1 z + b.1 z + (a.1 w + b.1 w) = _; ring
      map_smul' := fun t a => by
        change t * a.1 z + t * a.1 w = t * (a.1 z + a.1 w); ring }
  let A : Fin J₀.card → Fin J₀.card → sub2 C u v →ₗ[ZMod 2] ZMod 2 := fun i j =>
    { toFun := fun a => tri a.1 (b₁ i).1 (b₁ j).1
      map_add' := fun a b => tri_add_left _ _ _ _
      map_smul' := fun t a => tri_smul_left _ _ _ _ }
  rw [Finset.sum_congr rfl fun a _ => det_tri_eq hC.orth h1 (by omega) b₁ b₂ a.2.1]
  exact sum_mul_det_alternating l A (fun i j => LinearMap.ext fun a => tri_comm _ _ _)
    (fun i => LinearMap.ext fun a => tri_diag hC.orth a.2.1 (b₁ i).2.1)
    (by rw [Fintype.card_fin, r1]; omega)

end Research.Projects.SymmetricHamiltonianPathsMod4
