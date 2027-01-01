/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.CauchyBinet
public import Research.Projects.SymmetricHamiltonianPathsMod4.Cycles

/-!
# Information sets of binary codes

A binary code is a subspace `C` of `Ω → ZMod 2`. `Info C J` says that `J` is an information set of
`C`: `|J| = dim C` and no nonzero word of `C` vanishes on `J`. `SelfDual C s` says that `C` is
self-orthogonal of dimension `s` and length `2 s`.

* `card_info_inter`, `four_dvd_card_info`, `even_card_info`: numbers of information sets contained
  in a set `A`, modulo 2 and 4, by the Cauchy–Binet formula.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A binary code of length `|Ω|`. -/
abbrev Code (Ω : Type*) := Submodule (ZMod 2) (Ω → ZMod 2)

/-- `J` is an information set of `C`. -/
def Info (C : Code Ω) (J : Finset Ω) : Prop :=
  J.card = Module.finrank (ZMod 2) C ∧ ∀ c ∈ C, (∀ j ∈ J, c j = 0) → c = 0

lemma z2_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by revert h; revert x; decide

lemma z2_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by revert h; revert x; decide

lemma z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma Info.exists_eq {C : Code Ω} {J : Finset Ω} (h : Info C J) (f : Ω → ZMod 2) :
    ∃ c ∈ C, ∀ j ∈ J, c j = f j := by
  let r : C →ₗ[ZMod 2] (J → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : J => j.1)) ∘ₗ C.subtype
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact Subtype.ext (h.2 c.1 c.2 fun j hj => congrFun hc ⟨j, hj⟩)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, h.1])).1 hinj
  obtain ⟨c, hc⟩ := hsurj fun j => f j.1
  exact ⟨c.1, c.2, fun j hj => congrFun hc ⟨j, hj⟩⟩

/-- The word of `C` that is the unit vector at `z` on the information set `J`. -/
lemma Info.exists_word {C : Code Ω} {J : Finset Ω} (h : Info C J) {z : Ω} (hz : z ∈ J) :
    ∃ d ∈ C, d z = 1 ∧ ∀ x ∈ J, x ≠ z → d x = 0 := by
  obtain ⟨d, hd, h1⟩ := h.exists_eq (Pi.single z 1)
  exact ⟨d, hd, by rw [h1 z hz, Pi.single_eq_same],
    fun x hx hne => by rw [h1 x hx, Pi.single_eq_of_ne hne]⟩

/-! ### Counting information sets -/

section Counting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma basis_det_ne_zero_iff {C : Code Ω} (b : Module.Basis ι (ZMod 2) C) {T : Finset Ω}
    (e : ι ≃ T) :
    (Matrix.of fun i j => (b i).1 (e j).1 : Matrix ι ι (ZMod 2)).det ≠ 0 ↔ Info C T := by
  have hval : ∀ v : ι → ZMod 2, ∀ x, (∑ i, v i • b i : C).1 x = ∑ i, v i * (b i).1 x := by
    intro v x
    simp
  have hcard : T.card = Module.finrank (ZMod 2) C := by
    rw [Module.finrank_eq_card_basis b, ← Fintype.card_coe]
    exact (Fintype.card_congr e).symm
  rw [ne_eq, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · intro h
    refine ⟨hcard, fun c hc hT => ?_⟩
    by_contra hne
    apply h
    refine ⟨b.repr ⟨c, hc⟩, fun k => hne ?_, ?_⟩
    · have := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => congrFun k i)
      exact congrArg Subtype.val this
    · funext j
      have := hval (b.repr ⟨c, hc⟩) (e j).1
      rw [b.sum_repr] at this
      rw [Pi.zero_apply, ← hT _ (e j).2]
      exact this.symm
  · rintro h ⟨v, hv, h0⟩
    apply hv
    have h1 : (∑ i, v i • b i : C) = 0 := by
      apply Subtype.ext
      refine h.2 _ (∑ i, v i • b i : C).2 fun j hj => ?_
      rw [hval]
      have := congrFun h0 (e.symm ⟨j, hj⟩)
      simpa [Matrix.vecMul, dotProduct] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 b.linearIndependent) v h1 i

open Classical in
/-- The number of common information sets of `C₁` and `C₂` inside `A`, modulo 2. -/
lemma card_info_inter {C₁ C₂ : Code Ω} (b₁ : Module.Basis ι (ZMod 2) C₁)
    (b₂ : Module.Basis ι (ZMod 2) C₂) (A : Finset Ω) :
    ((A.powerset.filter fun T => Info C₁ T ∧ Info C₂ T).card : ZMod 2) =
      (Matrix.of fun i j => ∑ x ∈ A, (b₁ i).1 x * (b₂ j).1 x).det := by
  let P : Matrix ι Ω (ZMod 2) := Matrix.of fun i x => if x ∈ A then (b₁ i).1 x else 0
  let Q : Matrix ι Ω (ZMod 2) := Matrix.of fun i x => (b₂ i).1 x
  have h1 : (Matrix.of fun i j => ∑ x ∈ A, (b₁ i).1 x * (b₂ j).1 x) = P * Qᵀ := by
    ext i j
    simp [P, Q, Matrix.mul_apply, Finset.sum_ite_mem]
  rw [h1, det_mul_transpose_eq_sum, ← Finset.sum_boole, ← Finset.sum_filter_add_sum_filter_not
    (univ : Finset (Finset Ω)) (fun T => T ⊆ A)]
  have h2 : ∑ T : Finset Ω with ¬ T ⊆ A, cbTerm P Q T = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    have hT := (Finset.mem_filter.1 hT).2
    unfold cbTerm
    split_ifs with h
    · obtain ⟨x, hx, hxA⟩ := Finset.not_subset.1 hT
      rw [Matrix.det_eq_zero_of_column_eq_zero ((Fintype.equivOfCardEq h).symm ⟨x, hx⟩)
        (fun i => by simp [P, hxA]), zero_mul]
    · rfl
  rw [h2, add_zero]
  have h3 : A.powerset = univ.filter fun T => T ⊆ A := by ext; simp
  rw [h3]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT := (Finset.mem_filter.1 hT).2
  unfold cbTerm
  split_ifs with h k k
  · have e := basis_det_ne_zero_iff b₁ (Fintype.equivOfCardEq k)
    have e' := basis_det_ne_zero_iff b₂ (Fintype.equivOfCardEq k)
    have hP : (P.submatrix id fun i => (Fintype.equivOfCardEq k i).1) =
        Matrix.of fun i j => (b₁ i).1 (Fintype.equivOfCardEq k j).1 := by
      ext i j
      simp [P, hT (Fintype.equivOfCardEq k j).2]
    rw [hP, z2_ne_zero (e.2 h.1)]
    exact (by rw [one_mul]; exact (z2_ne_zero (e'.2 h.2)).symm)
  · exact absurd (by rw [Fintype.card_coe, h.1.1, Module.finrank_eq_card_basis b₁]) k
  · have e := basis_det_ne_zero_iff b₁ (Fintype.equivOfCardEq k)
    have e' := basis_det_ne_zero_iff b₂ (Fintype.equivOfCardEq k)
    have hP : (P.submatrix id fun i => (Fintype.equivOfCardEq k i).1) =
        Matrix.of fun i j => (b₁ i).1 (Fintype.equivOfCardEq k j).1 := by
      ext i j
      simp [P, hT (Fintype.equivOfCardEq k j).2]
    rw [hP]
    symm
    by_contra hne
    obtain ⟨k1, k2⟩ := mul_ne_zero_iff.1 hne
    exact h ⟨e.1 k1, e'.1 k2⟩
  · rfl

/-- The lift of an element of `F_2` to `0` or `1` in `ZMod 4`. -/
def lift4 (x : ZMod 2) : ZMod 4 := if x = 1 then 1 else 0

/-- Reduction modulo 2. -/
def red2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

lemma red2_lift4 (x : ZMod 2) : red2 (lift4 x) = x := by revert x; decide

lemma z4_sq (x : ZMod 4) : x * x = if red2 x = 1 then 1 else 0 := by revert x; decide

lemma z4_mul_eq_zero {x y : ZMod 4} (hx : red2 x = 0) (hy : red2 y = 0) : x * y = 0 := by
  revert hx hy; revert x y; decide

open Classical in
/-- The number of information sets inside `A`, modulo 4. -/
lemma card_info_mod_four {C : Code Ω} (b : Module.Basis ι (ZMod 2) C) (A : Finset Ω) :
    ((A.powerset.filter fun T => Info C T).card : ZMod 4) =
      (Matrix.of fun i j => ∑ x ∈ A, lift4 ((b i).1 x) * lift4 ((b j).1 x)).det := by
  let P : Matrix ι Ω (ZMod 4) := Matrix.of fun i x => if x ∈ A then lift4 ((b i).1 x) else 0
  have h1 : (Matrix.of fun i j => ∑ x ∈ A, lift4 ((b i).1 x) * lift4 ((b j).1 x)) = P * Pᵀ := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, ite_mul, zero_mul,
      mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  rw [h1, det_mul_transpose_eq_sum, ← Finset.sum_boole, ← Finset.sum_filter_add_sum_filter_not
    (univ : Finset (Finset Ω)) (fun T => T ⊆ A)]
  have h2 : ∑ T : Finset Ω with ¬ T ⊆ A, cbTerm P P T = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    have hT := (Finset.mem_filter.1 hT).2
    unfold cbTerm
    split_ifs with h
    · obtain ⟨x, hx, hxA⟩ := Finset.not_subset.1 hT
      rw [Matrix.det_eq_zero_of_column_eq_zero ((Fintype.equivOfCardEq h).symm ⟨x, hx⟩)
        (fun i => by simp [P, hxA]), zero_mul]
    · rfl
  rw [h2, add_zero]
  have h3 : A.powerset = univ.filter fun T => T ⊆ A := by ext; simp
  rw [h3]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT := (Finset.mem_filter.1 hT).2
  unfold cbTerm
  split_ifs with h k k
  · have e := basis_det_ne_zero_iff b (Fintype.equivOfCardEq k)
    rw [z4_sq, RingHom.map_det]
    have hP : red2.mapMatrix (P.submatrix id fun i => (Fintype.equivOfCardEq k i).1) =
        Matrix.of fun i j => (b i).1 (Fintype.equivOfCardEq k j).1 := by
      ext i j
      simp [P, hT (Fintype.equivOfCardEq k j).2, red2_lift4]
    rw [hP, ite_eq_left (z2_ne_zero (e.2 h))]
  · exact absurd (by rw [Fintype.card_coe, h.1, Module.finrank_eq_card_basis b]) k
  · have e := basis_det_ne_zero_iff b (Fintype.equivOfCardEq k)
    rw [z4_sq, RingHom.map_det]
    have hP : red2.mapMatrix (P.submatrix id fun i => (Fintype.equivOfCardEq k i).1) =
        Matrix.of fun i j => (b i).1 (Fintype.equivOfCardEq k j).1 := by
      ext i j
      simp [P, hT (Fintype.equivOfCardEq k j).2, red2_lift4]
    rw [hP, ite_eq_right]
    intro h'
    exact h (e.1 (by rw [h']; decide))
  · rfl

end Counting

/-- `C` is self-orthogonal. -/
def Orth (C : Code Ω) : Prop := ∀ c ∈ C, ∀ d ∈ C, c ⬝ᵥ d = 0

lemma sum_eq_dotProduct_of_supp {c d : Ω → ZMod 2} {A : Finset Ω} (h : ∀ x, x ∉ A → c x = 0) :
    ∑ x ∈ A, c x * d x = c ⬝ᵥ d := by
  refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
  rw [h x hx, zero_mul]

open Classical in
/-- If two different nonzero words of a self-orthogonal code are supported in `A`, the number of
information sets inside `A` is divisible by 4. -/
lemma four_dvd_card_info {C : Code Ω} (hC : Orth C) {A : Finset Ω} {d₁ d₂ : Ω → ZMod 2}
    (h₁ : d₁ ∈ C) (h₂ : d₂ ∈ C) (hA₁ : ∀ x, x ∉ A → d₁ x = 0) (hA₂ : ∀ x, x ∉ A → d₂ x = 0)
    (hn₁ : d₁ ≠ 0) (hn₂ : d₂ ≠ 0) (hne : d₁ ≠ d₂) :
    4 ∣ (A.powerset.filter fun T => Info C T).card := by
  let w₁ : C := ⟨d₁, h₁⟩
  let w₂ : C := ⟨d₂, h₂⟩
  have hw₁ : w₁ ≠ 0 := fun h => hn₁ (congrArg Subtype.val h)
  have hw₂ : w₂ ≠ 0 := fun h => hn₂ (congrArg Subtype.val h)
  have hw : w₁ ≠ w₂ := fun h => hne (congrArg Subtype.val h)
  have hs : LinearIndepOn (ZMod 2) id ({w₁, w₂} : Set C) := by
    refine linearIndepOn_id_pair hw₁ fun t h => ?_
    rcases z2_cases t with rfl | rfl
    · rw [zero_smul] at h; exact hw₂ h.symm
    · rw [one_smul] at h; exact hw h
  let B := Module.Basis.extend hs
  let ι := hs.extend (Set.subset_univ ({w₁, w₂} : Set C))
  have hfin : Finite ι := Module.Finite.finite_basis B
  let _ : Fintype ι := Fintype.ofFinite ι
  have hB : ∀ i : ι, B i = (i : C) := Module.Basis.extend_apply_self hs
  let i₁ : ι := ⟨w₁, Module.Basis.subset_extend hs (by simp)⟩
  let i₂ : ι := ⟨w₂, Module.Basis.subset_extend hs (by simp)⟩
  have hi : i₁ ≠ i₂ := fun h => hw (congrArg Subtype.val h)
  rw [← ZMod.natCast_eq_zero_iff, card_info_mod_four B A, Matrix.det_apply']
  have hrow : ∀ i : ι, (∀ x, x ∉ A → (B i).1 x = 0) → ∀ j,
      red2 (∑ x ∈ A, lift4 ((B i).1 x) * lift4 ((B j).1 x)) = 0 := by
    intro i hiA j
    simp only [map_sum, map_mul, red2_lift4]
    rw [sum_eq_dotProduct_of_supp hiA]
    exact hC _ (B i).2 _ (B j).2
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h0 : ∏ i, (Matrix.of fun i j => ∑ x ∈ A, lift4 ((B i).1 x) * lift4 ((B j).1 x)) (σ i) i
      = 0 := by
    rw [← Equiv.prod_comp σ⁻¹, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ i₂⟩),
      ← mul_assoc]
    have e : ∀ i, σ (σ⁻¹ i) = i := fun i => σ.apply_symm_apply i
    rw [e, e]
    simp only [Matrix.of_apply]
    rw [z4_mul_eq_zero (hrow i₁ (by rw [hB]; exact hA₁) _) (hrow i₂ (by rw [hB]; exact hA₂) _),
      zero_mul]
  rw [h0, mul_zero]

open Classical in
/-- If a nonzero word of a self-orthogonal code is supported in `A`, the number of information sets
inside `A` is even. -/
lemma even_card_info {C : Code Ω} (hC : Orth C) {A : Finset Ω} {d : Ω → ZMod 2}
    (h : d ∈ C) (hA : ∀ x, x ∉ A → d x = 0) (hn : d ≠ 0) :
    Even (A.powerset.filter fun T => Info C T).card := by
  let b := Module.finBasis (ZMod 2) C
  have h1 := card_info_inter b b A
  simp only [and_self] at h1
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, h1, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨b.repr ⟨d, h⟩, fun k => hn ?_, ?_⟩
  · have := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => congrFun k i)
    exact congrArg Subtype.val this
  · funext j
    have hval : ∀ x, ∑ i, b.repr ⟨d, h⟩ i * (b i).1 x = d x := by
      intro x
      have := congrArg (fun c : C => c.1 x) (b.sum_repr ⟨d, h⟩)
      rw [← show _ = d x from this]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hval]
    rw [sum_eq_dotProduct_of_supp hA]
    exact hC _ h _ (b j).2

end Research.Projects.SymmetricHamiltonianPathsMod4
