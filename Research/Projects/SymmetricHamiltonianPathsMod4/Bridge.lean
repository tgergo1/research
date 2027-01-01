/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Theta
public import Research.Projects.SymmetricHamiltonianPathsMod4.Forms

/-!
# Minors of a symmetric matrix with square zero, and its code

Let `M` be a symmetric matrix over `F_2` with `M² = 0`, and let `rowC M` be its column space, which
is also its row space. The file expresses the minors of `M` that occur in `Θ_M` and in the
minor-product identity by information sets of `rowC M`.

* `Nons M R T`: no nonzero vector supported in `T` is mapped by `M` to a vector that vanishes on
  `R`. For `|R| = |T|` this says that the minor with rows `R` and columns `T` is nonzero.
* `det_blk_twist_iff`: the terms of `Θ_M` and of the minor-product identity.
* `nons_iff_info`: a minor of size `rank M` is nonzero if and only if both index sets are
  information sets.
* `nons_iff_form`: a minor of size `rank M - 1` is the value of the form `σ(M x, M y) = x · M y` on
  the two words of its index sets.
* `exists_coeffForm`: this form, in coordinates.
* `extC`: for odd length, the extension of the code by one coordinate; it is self-dual.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V (ZMod 2)}

/-- No nonzero vector supported in `T` is mapped by `M` to a vector that vanishes on `R`. -/
def Nons (M : Matrix V V (ZMod 2)) (R T : Finset V) : Prop :=
  ∀ x : V → ZMod 2, (∀ t, t ∉ T → x t = 0) → (∀ r ∈ R, (M *ᵥ x) r = 0) → x = 0

lemma mem_map_swap {a b y : V} {S : Finset V} :
    y ∈ S.map (swap a b).toEmbedding ↔ swap a b y ∈ S := by
  rw [Finset.mem_map_equiv, symm_swap]

/-- The product of a row of `M` with a vector, restricted to a set, after the exchange of two
columns. -/
lemma sum_twist (M : Matrix V V (ZMod 2)) (a b : V) (P : V → Prop) [DecidablePred P]
    (z : V → ZMod 2) (x : V) :
    ∑ y, (if P y then M x (swap a b y) else 0) * z y =
      (M *ᵥ fun y => if P (swap a b y) then z (swap a b y) else 0) x := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp (swap a b)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [swap_apply_self]
  split_ifs <;> ring

lemma det_blk_twist_iff {u v a b : V} {S : Finset V} (hv : v ∉ S) (hua : u ≠ a) (hub : u ≠ b) :
    (blk (twist M u v a b) S).det ≠ 0 ↔ Nons M S (S.map (swap a b).toEmbedding) ∧ u ∉ S ∧
      Nons M (Sᶜ.erase v) ((Sᶜ.map (swap a b).toEmbedding).erase u) := by
  have hsu : swap a b u = u := swap_apply_of_ne_of_ne hua hub
  have r1 : ∀ z : V → ZMod 2, ∀ x ∈ S, (blk (twist M u v a b) S *ᵥ z) x =
      (M *ᵥ fun y => if swap a b y ∈ S then z (swap a b y) else 0) x := by
    intro z x hx
    have hxv : x ≠ v := fun k => hv (k ▸ hx)
    rw [← sum_twist M a b (fun y => y ∈ S), mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [blk, twist, hx, hxv]
  have r2 : ∀ z : V → ZMod 2, ∀ x, x ∉ S → x ≠ v → (blk (twist M u v a b) S *ᵥ z) x =
      (M *ᵥ fun y => if swap a b y ∉ S then z (swap a b y) else 0) x := by
    intro z x hx hxv
    rw [← sum_twist M a b (fun y => y ∉ S), mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [blk, twist, hx, hxv]
  have r3 : ∀ z : V → ZMod 2, (blk (twist M u v a b) S *ᵥ z) v = if u ∈ S then 0 else z u := by
    intro z
    rw [mulVec, dotProduct, Finset.sum_eq_single u]
    · by_cases h : u ∈ S <;> simp [blk, twist, hv, h]
    · intro y _ hy; simp [blk, twist, hy]
    · intro k; exact absurd (Finset.mem_univ _) k
  have hdet : (blk (twist M u v a b) S).det ≠ 0 ↔
      ∀ z, blk (twist M u v a b) S *ᵥ z = 0 → z = 0 := by
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    push Not
    exact ⟨fun h z k => by by_contra k'; exact h z k' k, fun h z k k' => k (h z k')⟩
  constructor
  · intro h
    have huS : u ∉ S := by
      intro k
      refine h (Matrix.det_eq_zero_of_row_eq_zero v fun y => ?_)
      by_cases hy : y = u
      · subst hy; simp [blk, hv, k]
      · simp [blk, twist, hy]
    rw [hdet] at h
    refine ⟨fun x hx h0 => ?_, huS, fun x hx h0 => ?_⟩
    · have hz := h (fun y => if y ∈ S then x (swap a b y) else 0) ?_
      · funext y
        by_cases hy : swap a b y ∈ S
        · have := congrFun hz (swap a b y)
          simpa [hy] using this
        · exact hx y fun k => hy (mem_map_swap.1 k)
      · funext y
        by_cases hy : y ∈ S
        · rw [r1 _ y hy]
          refine Eq.trans ?_ (h0 y hy)
          congr 2
          funext t
          by_cases ht : swap a b t ∈ S
          · simp [ht]
          · simp [ht, hx t fun k => ht (mem_map_swap.1 k)]
        · by_cases hyv : y = v
          · subst hyv; rw [r3]; simp [huS]
          · rw [r2 _ y hy hyv]
            have : (fun t => if swap a b t ∉ S then (if swap a b t ∈ S then
                x (swap a b (swap a b t)) else 0) else 0) = (0 : V → ZMod 2) := by
              funext t; by_cases ht : swap a b t ∈ S <;> simp [ht]
            rw [this, mulVec_zero]
    · have hxu : x u = 0 := hx u (Finset.notMem_erase _ _)
      have hx' : ∀ t, swap a b t ∈ S → x t = 0 := fun t ht => hx t fun k => by
        have := mem_map_swap.1 (Finset.mem_of_mem_erase k)
        exact (Finset.mem_compl.1 this) ht
      have hz := h (fun y => if y ∉ S then x (swap a b y) else 0) ?_
      · funext y
        by_cases hy : swap a b y ∈ S
        · exact hx' y hy
        · have := congrFun hz (swap a b y)
          simpa [hy] using this
      · funext y
        by_cases hy : y ∈ S
        · rw [r1 _ y hy]
          have : (fun t => if swap a b t ∈ S then (if swap a b t ∉ S then
              x (swap a b (swap a b t)) else 0) else 0) = (0 : V → ZMod 2) := by
            funext t; by_cases ht : swap a b t ∈ S <;> simp [ht]
          rw [this, mulVec_zero]
        · by_cases hyv : y = v
          · subst hyv; rw [r3]; simp [huS, hsu, hxu]
          · rw [r2 _ y hy hyv]
            refine Eq.trans ?_ (h0 y (Finset.mem_erase.2 ⟨hyv, Finset.mem_compl.2 hy⟩))
            congr 2
            funext t
            by_cases ht : swap a b t ∈ S
            · simp [ht, hx' t ht]
            · simp [ht]
  · rintro ⟨h1, huS, h2⟩
    rw [hdet]
    intro z hz
    have hzu : z u = 0 := by
      have := congrFun hz v
      rwa [r3, ite_eq_right huS] at this
    have k1 := h1 (fun y => if swap a b y ∈ S then z (swap a b y) else 0)
      (fun t ht => ite_eq_right fun k => ht (mem_map_swap.2 k))
      fun r hr => by rw [← r1 z r hr, hz]; rfl
    have k2 := h2 (fun y => if swap a b y ∉ S then z (swap a b y) else 0)
      (fun t ht => by
        by_cases k : swap a b t ∈ S
        · simp [k]
        · by_cases hu : t = u
          · subst hu; simp [hsu, hzu]
          · exact absurd (Finset.mem_erase.2 ⟨hu, mem_map_swap.2 (Finset.mem_compl.2 k)⟩) ht)
      fun r hr => by
        obtain ⟨hr1, hr2⟩ := Finset.mem_erase.1 hr
        rw [← r2 z r (Finset.mem_compl.1 hr2) hr1, hz]; rfl
    funext y
    by_cases hy : y ∈ S
    · have := congrFun k1 (swap a b y)
      simpa [hy] using this
    · have := congrFun k2 (swap a b y)
      simpa [hy] using this

/-! ### The code of `M` -/

/-- The column space of `M`. -/
def rowC (M : Matrix V V (ZMod 2)) : Code V := LinearMap.range M.mulVecLin

lemma mem_rowC {c : V → ZMod 2} : c ∈ rowC M ↔ ∃ x, M *ᵥ x = c := Iff.rfl

lemma finrank_rowC : Module.finrank (ZMod 2) (rowC M) = M.rank := rfl

lemma dot_symm (hM : Mᵀ = M) (x z : V → ZMod 2) : x ⬝ᵥ (M *ᵥ z) = (M *ᵥ x) ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

lemma orth_rowC (hM : Mᵀ = M) (h2 : M * M = 0) : Orth (rowC M) := by
  rintro c ⟨x, rfl⟩ d ⟨z, rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply, dot_symm hM, mulVec_mulVec, h2, zero_mulVec,
    zero_dotProduct]

lemma mulVec_eq_zero_iff_orth (hM : Mᵀ = M) {x : V → ZMod 2} :
    M *ᵥ x = 0 ↔ ∀ c ∈ rowC M, x ⬝ᵥ c = 0 := by
  constructor
  · rintro h c ⟨z, rfl⟩
    rw [mulVecLin_apply, dot_symm hM, h, zero_dotProduct]
  · intro h
    funext i
    have := h _ ⟨Pi.single i 1, rfl⟩
    rw [mulVecLin_apply, dot_symm hM, dotProduct_single, mul_one] at this
    exact this

/-- `M` is injective on the vectors supported in an information set. -/
lemma Info.inj (hM : Mᵀ = M) {T : Finset V} (h : Info (rowC M) T) {x : V → ZMod 2}
    (hx : ∀ t, t ∉ T → x t = 0) (h0 : M *ᵥ x = 0) : x = 0 := by
  rw [mulVec_eq_zero_iff_orth hM] at h0
  funext t
  by_cases ht : t ∈ T
  · obtain ⟨d, hd, h1, h2⟩ := h.exists_word ht
    have := h0 d hd
    rw [dotProduct, Finset.sum_eq_single t, h1, mul_one] at this
    · exact this
    · intro y _ hy
      by_cases hyT : y ∈ T
      · rw [h2 y hyT hy, mul_zero]
      · rw [hx y hyT, zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  · exact hx t ht

lemma exists_preimage {T : Finset V} (hT : T.card = Module.finrank (ZMod 2) (rowC M))
    (hinj : ∀ x : V → ZMod 2, (∀ t, t ∉ T → x t = 0) → M *ᵥ x = 0 → x = 0) {c : V → ZMod 2}
    (hc : c ∈ rowC M) : ∃ x : V → ZMod 2, (∀ t, t ∉ T → x t = 0) ∧ M *ᵥ x = c := by
  let e : (T → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun f y => if h : y ∈ T then f ⟨y, h⟩ else 0
      map_add' := fun f g => by funext y; by_cases h : y ∈ T <;> simp [h]
      map_smul' := fun r f => by funext y; by_cases h : y ∈ T <;> simp [h] }
  have he : ∀ f t, t ∉ T → e f t = 0 := fun f t ht => dite_eq_right ht
  let g : (T → ZMod 2) →ₗ[ZMod 2] rowC M :=
    (M.mulVecLin ∘ₗ e).codRestrict (rowC M) fun f => ⟨e f, rfl⟩
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 := hinj (e f) (he f) (congrArg Subtype.val hf)
    funext t
    have h2 := congrFun h1 t.1
    have h3 : e f t.1 = f t := dite_eq_left t.2
    rwa [h3] at h2
  have hs : Function.Surjective g := by
    rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hT]
  obtain ⟨f, hf⟩ := hs ⟨c, hc⟩
  exact ⟨e f, he f, congrArg Subtype.val hf⟩

/-- A minor of size `rank M` is nonzero if and only if both index sets are information sets. -/
lemma nons_iff_info (hM : Mᵀ = M) {R T : Finset V}
    (hR : R.card = Module.finrank (ZMod 2) (rowC M))
    (hT : T.card = Module.finrank (ZMod 2) (rowC M)) :
    Nons M R T ↔ Info (rowC M) R ∧ Info (rowC M) T := by
  constructor
  · intro h
    have hs : ∀ c ∈ rowC M, ∃ x : V → ZMod 2, (∀ t, t ∉ T → x t = 0) ∧ M *ᵥ x = c :=
      fun c hc => exists_preimage hT
        (fun x hx h0 => h x hx fun r _ => by rw [h0]; rfl) hc
    refine ⟨⟨hR, fun c hc h0 => ?_⟩, hT, fun c hc h0 => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hs c hc
      rw [h x hx h0, mulVec_zero]
    · obtain ⟨z, rfl⟩ := hc
      rw [mulVecLin_apply] at h0 ⊢
      rw [mulVec_eq_zero_iff_orth hM]
      intro d hd
      obtain ⟨x, hx, rfl⟩ := hs d hd
      rw [dot_symm hM, dotProduct]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t ∈ T
      · rw [h0 t ht, zero_mul]
      · rw [hx t ht, mul_zero]
  · rintro ⟨h1, h2⟩ x hx h0
    exact h2.inj hM hx (h1.2 _ ⟨x, rfl⟩ h0)

/-- A minor of size `rank M - 1`, for index sets that are contained in a common information set. -/
lemma nons_iff_form (hM : Mᵀ = M) {J : Finset V} (hJ : Info (rowC M) J) {r t : V}
    {c d y : V → ZMod 2} (hc : c ∈ rowC M) (hc0 : ∀ j ∈ J.erase r, c j = 0)
    (hc1 : c r = 1) (hd : d ∈ rowC M) (hd0 : ∀ j ∈ J.erase t, d j = 0) (hd1 : d t = 1)
    (hy : M *ᵥ y = c) :
    Nons M (J.erase r) (J.erase t) ↔ y ⬝ᵥ d = 1 := by
  obtain ⟨x, hx, hxc⟩ := exists_preimage hJ.1 (fun x hx h0 => hJ.inj hM hx h0) hc
  have hyx : ∀ z : V → ZMod 2, M *ᵥ z = c → z ⬝ᵥ d = y ⬝ᵥ d := by
    intro z hz
    rw [← sub_eq_zero, ← sub_dotProduct]
    exact (mulVec_eq_zero_iff_orth hM).1 (by rw [mulVec_sub, hz, hy, sub_self]) d hd
  have hdot : ∀ z : V → ZMod 2, (∀ j, j ∉ J → z j = 0) → z ⬝ᵥ d = z t := by
    intro z hz
    rw [dotProduct, Finset.sum_eq_single t, hd1, mul_one]
    · intro j _ hj
      by_cases hjJ : j ∈ J
      · rw [hd0 j (Finset.mem_erase.2 ⟨hj, hjJ⟩), mul_zero]
      · rw [hz j hjJ, zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  constructor
  · intro h
    by_contra hne
    have h0 := z2_ne_one hne
    rw [← hyx x hxc, hdot x hx] at h0
    have := h x (fun j hj => by
      by_cases hjt : j = t
      · rw [hjt, h0]
      · exact hx j fun k => hj (Finset.mem_erase.2 ⟨hjt, k⟩)) fun j hj => by rw [hxc, hc0 j hj]
    rw [← hxc, this, mulVec_zero] at hc1
    exact zero_ne_one hc1
  · intro h z hz h0
    have hzJ : ∀ j, j ∉ J → z j = 0 := fun j hj => hz j fun k => hj (Finset.mem_of_mem_erase k)
    refine hJ.inj hM hzJ ?_
    rcases z2_cases ((M *ᵥ z) r) with k | k
    · refine hJ.2 _ ⟨z, rfl⟩ fun j hj => ?_
      by_cases hjr : j = r
      · rw [hjr]; exact k
      · exact h0 j (Finset.mem_erase.2 ⟨hjr, hj⟩)
    · exfalso
      have h1 : M *ᵥ z = c := by
        rw [← sub_eq_zero]
        refine hJ.2 _ ((rowC M).sub_mem ⟨z, rfl⟩ hc) fun j hj => ?_
        rw [Pi.sub_apply]
        by_cases hjr : j = r
        · rw [hjr, k, hc1, sub_self]
        · have hj' := Finset.mem_erase.2 ⟨hjr, hj⟩
          rw [h0 j hj', hc0 j hj', sub_self]
      have h2 := hyx z h1
      rw [hdot z hzJ, h, hz t (Finset.notMem_erase _ _)] at h2
      exact zero_ne_one h2

/-- The form `σ(M x, c') = x · c'` on the code of `M`, in the coordinates of an information set. -/
lemma exists_coeffForm (hM : Mᵀ = M) {Y : Finset V} (hY : Info (rowC M) Y) :
    ∃ T : V → V → ZMod 2, (∀ p q, T p q = T q p) ∧
      ∀ x : V → ZMod 2, ∀ c ∈ rowC M, x ⬝ᵥ c = coeffForm T Y (M *ᵥ x) c := by
  have hex : ∀ p, ∃ x : V → ZMod 2, p ∈ Y → (M *ᵥ x) p = 1 ∧ ∀ q ∈ Y, q ≠ p → (M *ᵥ x) q = 0 := by
    intro p
    by_cases hp : p ∈ Y
    · obtain ⟨d, ⟨x, rfl⟩, h1, h2⟩ := hY.exists_word hp
      exact ⟨x, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun k => absurd k hp⟩
  choose X hX using hex
  have hexp : ∀ c ∈ rowC M, ∑ p ∈ Y, c p • (M *ᵥ X p) = c := by
    intro c hc
    rw [← sub_eq_zero]
    refine hY.2 _ ((rowC M).sub_mem ((rowC M).sum_mem fun p _ =>
      (rowC M).smul_mem _ ⟨X p, rfl⟩) hc) fun q hq => ?_
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single q, Pi.smul_apply, (hX q hq).1,
      smul_eq_mul, mul_one, sub_self]
    · intro p hp hpq
      rw [Pi.smul_apply, (hX p hp).2 q hq hpq.symm, smul_zero]
    · intro k; exact absurd hq k
  refine ⟨fun p q => X p ⬝ᵥ (M *ᵥ X q), fun p q => ?_, fun x c hc => ?_⟩
  · change X p ⬝ᵥ (M *ᵥ X q) = X q ⬝ᵥ (M *ᵥ X p)
    rw [dot_symm hM, dotProduct_comm]
  · have h1 : x ⬝ᵥ c = (∑ p ∈ Y, (M *ᵥ x) p • X p) ⬝ᵥ c := by
      rw [← sub_eq_zero, ← sub_dotProduct]
      refine (mulVec_eq_zero_iff_orth hM).1 ?_ c hc
      rw [mulVec_sub, mulVec_sum]
      simp_rw [mulVec_smul]
      rw [hexp (M *ᵥ x) ⟨x, rfl⟩, sub_self]
    rw [h1]
    conv_lhs => rw [← hexp c hc]
    rw [sum_dotProduct, coeffForm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring

lemma two_mul_rank_le (h2 : M * M = 0) : 2 * M.rank ≤ Fintype.card V := by
  have h1 : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h2, zero_mulVec]
  have h3 := Submodule.finrank_mono h1
  have h4 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h4
  have h5 : M.rank = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := rfl
  omega

lemma selfDual_rowC (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) : SelfDual (rowC M) ρ :=
  ⟨orth_rowC hM h2, hr, hK⟩

/-! ### The extension by one coordinate -/

/-- The words `(c + α 1, α)` with `c` in the code `C`. -/
def extC (C : Code V) : Code (Option V) where
  carrier := {d | (fun x => d (some x) + d none) ∈ C}
  add_mem' := fun {d e} hd he => by
    have := C.add_mem hd he
    refine (congrArg (· ∈ C) (funext fun x => ?_)).mp this
    simp only [Pi.add_apply]; ring
  zero_mem' := by
    refine (congrArg (· ∈ C) (funext fun x => ?_)).mp C.zero_mem
    simp
  smul_mem' := fun a d hd => by
    have := C.smul_mem a hd
    refine (congrArg (· ∈ C) (funext fun x => ?_)).mp this
    simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma mem_extC {C : Code V} {d : Option V → ZMod 2} :
    d ∈ extC C ↔ (fun x => d (some x) + d none) ∈ C := Iff.rfl

lemma finrank_extC (C : Code V) :
    Module.finrank (ZMod 2) (extC C) = Module.finrank (ZMod 2) C + 1 := by
  have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
  let e : (C × ZMod 2) ≃ₗ[ZMod 2] extC C :=
    { toFun := fun p => ⟨fun o => o.elim p.2 fun x => p.1.1 x + p.2, by
        rw [mem_extC]
        refine (congrArg (· ∈ C) (funext fun x => ?_)).mp p.1.2
        exact (h2 _ _).symm⟩
      map_add' := fun p q => by
        refine Subtype.ext (funext fun o => ?_)
        cases o with
        | none => rfl
        | some x =>
          change p.1.1 x + q.1.1 x + (p.2 + q.2) = p.1.1 x + p.2 + (q.1.1 x + q.2); ring
      map_smul' := fun a p => by
        refine Subtype.ext (funext fun o => ?_)
        cases o with
        | none => rfl
        | some x => change a * p.1.1 x + a * p.2 = a * (p.1.1 x + p.2); ring
      invFun := fun d => (⟨_, d.2⟩, d.1 none)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext (funext fun x => ?_)) rfl
        exact h2 _ _
      right_inv := fun d => by
        refine Subtype.ext (funext fun o => ?_)
        cases o with
        | none => rfl
        | some x => exact h2 _ _ }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

lemma selfDual_extC {C : Code V} (hC : Orth C) {ρ : ℕ} (hr : Module.finrank (ZMod 2) C = ρ)
    (hK : Fintype.card V = 2 * ρ + 1) : SelfDual (extC C) (ρ + 1) := by
  refine ⟨fun d hd e he => ?_, by rw [finrank_extC, hr], by rw [Fintype.card_option, hK]; ring⟩
  rw [mem_extC] at hd he
  have h1 := hC _ hd _ he
  have h2 := hC _ hd _ hd
  have h3 := hC _ he _ he
  rw [← dot_one_eq] at h2 h3
  have hV : ((Fintype.card V : ℕ) : ZMod 2) = 1 := by
    rw [hK]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  have key : ∀ x, d (some x) * e (some x) =
      (d (some x) + d none) * (e (some x) + e none) + e none * (d (some x) + d none) +
        d none * (e (some x) + e none) + d none * e none := by
    intro x
    generalize d (some x) = a
    generalize e (some x) = b
    generalize d none = α
    generalize e none = β
    revert a b α β; decide
  simp only [dotProduct, Pi.one_apply, mul_one] at h1 h2 h3 ⊢
  rw [Fintype.sum_option]
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1,
    ← Finset.mul_sum, h2, ← Finset.mul_sum, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hV]
  generalize d none = α
  generalize e none = β
  revert α β; decide

/-- A set of old coordinates, as a set of coordinates of the extended code. -/
def up (S : Finset V) : Finset (Option V) := S.map Function.Embedding.some

lemma some_mem_up {S : Finset V} {x : V} : some x ∈ up S ↔ x ∈ S := by simp [up]

lemma none_notMem_up {S : Finset V} : none ∉ up S := by simp [up]

lemma card_up {S : Finset V} : (up S).card = S.card := by simp [up]

lemma info_up {C : Code V} {S : Finset V} : Info (extC C) (insert none (up S)) ↔ Info C S := by
  unfold Info
  rw [Finset.card_insert_of_notMem none_notMem_up, card_up, finrank_extC, Nat.add_right_cancel_iff]
  refine and_congr_right fun _ => ⟨fun h c hc h0 => ?_, fun h d hd h0 => ?_⟩
  · have := h (fun o => o.elim 0 c) (by
      rw [mem_extC]
      refine (congrArg (· ∈ C) (funext fun x => ?_)).mp hc
      exact (add_zero _).symm) fun j hj => by
        cases j with
        | none => rfl
        | some x =>
          exact h0 x (some_mem_up.1 ((Finset.mem_insert.1 hj).resolve_left (by simp)))
    funext x
    exact congrFun this (some x)
  · have hn := h0 none (Finset.mem_insert_self _ _)
    rw [mem_extC] at hd
    have := h _ hd fun j hj => by
      rw [hn, h0 (some j) (Finset.mem_insert_of_mem (some_mem_up.2 hj)), add_zero]
    funext o
    cases o with
    | none => exact hn
    | some x =>
      have h1 := congrFun this x
      simp only [hn, add_zero] at h1
      exact h1

lemma compl_up (R : Finset V) : (insert none (up R))ᶜ = up Rᶜ := by
  ext o
  cases o with
  | none => simp [up]
  | some x => simp [up]

/-- Information sets of `C` and the complements of the corresponding sets of the extended code. -/
lemma info_compl_up {C : Code V} {s : ℕ} (hD : SelfDual (extC C) s) {R : Finset V} :
    Info C R ↔ Info (extC C) (up Rᶜ) := by
  rw [← info_up, ← compl_up, hD.compl_iff]

end Research.Projects.SymmetricHamiltonianPathsMod4
