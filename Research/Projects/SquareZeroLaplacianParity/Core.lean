/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SquareZeroLaplacianParity.Degree

/-!
# The reduced sum vanishes on at least five vertices

`sum_det_core`: for a symmetric `L` over `F_2` with `L² = 0` on `K ≥ 5` vertices, the sum of
`det (1 + L diag(x with x_v replaced by 0))` over all `x` with `L x = 1`, `x_u = 0`, `x_v = 1` is
zero. The solutions form an affine space of dimension `d ≥ K - ρ - 2` over `F_2`, where
`ρ = rank L ≤ K / 2`, and the summand is the determinant of a `ρ × ρ` matrix
(`det_one_add_eq`), to which `sum_det_eq_zero` applies when `ρ - 1 < 2 d`. The only other case is
`K = 6`, `ρ = 3`; there the image and the kernel of `L` coincide and the summand is constant
(`gram_eq_zero_of_card_three`), as in the remark after the written proof.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset Matrix

universe w
variable {V : Type w} [Fintype V] [DecidableEq V]

/-- `Uᵀ diag(y) U`. -/
def gram {ι : Type*} (U : Matrix V ι (ZMod 2)) (y : V → ZMod 2) : Matrix ι ι (ZMod 2) :=
  fun i j => ∑ w, y w * (U w i * U w j)

lemma gram_symm {ι : Type*} (U : Matrix V ι (ZMod 2)) (y : V → ZMod 2) : (gram U y).IsSymm := by
  ext i j
  exact Finset.sum_congr rfl fun w _ => by rw [mul_comm (U w j)]

lemma gram_diag {ι : Type*} (U : Matrix V ι (ZMod 2)) (y : V → ZMod 2)
    (hy : Uᵀ *ᵥ y = 0) (i : ι) : gram U y i i = 0 := by
  refine Eq.trans ?_ (congrFun hy i)
  refine Finset.sum_congr rfl fun w _ => ?_
  have : ∀ a b : ZMod 2, a * (b * b) = b * a := by decide
  exact this _ _

lemma gram_one {ι : Type*} (U : Matrix V ι (ZMod 2)) (y : V → ZMod 2)
    (hy : Uᵀ *ᵥ y = 0) (i₀ : ι) (h₀ : ∀ w, U w i₀ = 1) (j : ι) : gram U y i₀ j = 0 := by
  refine Eq.trans ?_ (congrFun hy j)
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h₀, one_mul, mul_comm]; rfl

lemma det_one_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix V ι (ZMod 2))
    (S : Matrix ι ι (ZMod 2)) (hS : S.det = 1) (y : V → ZMod 2) :
    (1 + U * S * Uᵀ * diagonal y).det = (S⁻¹ + gram U y).det := by
  have hg : Uᵀ * diagonal y * U = gram U y := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have h1 : U * S * Uᵀ * diagonal y = U * (S * Uᵀ * diagonal y) := by
    simp only [Matrix.mul_assoc]
  have h2 : 1 + S * Uᵀ * diagonal y * U = S * (S⁻¹ + gram U y) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv S (by rw [hS]; exact isUnit_one), ← hg]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.det_one_add_mul_comm, h2, Matrix.det_mul, hS, one_mul]

/-- The exceptional case: if `U` has three columns, one of them all ones, and `Uᵀ U = 0`, then
`Uᵀ diag(y) U = 0` for every `y` in the image of `U`. -/
lemma gram_eq_zero_of_card_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix V ι (ZMod 2)) (hUU : ∀ i, Uᵀ *ᵥ (fun w => U w i) = 0) (i₀ : ι)
    (h₀ : ∀ w, U w i₀ = 1) (hcard : Fintype.card ι = 3) (c : ι → ZMod 2) :
    gram U (U *ᵥ c) = 0 := by
  have hUU' : ∀ i j, ∑ w, U w i * U w j = 0 := fun i j => congrFun (hUU j) i
  have htri : ∀ m i j, ∑ w, U w m * (U w i * U w j) = 0 := by
    intro m i j
    have hsq : ∀ a b : ZMod 2, a * (a * b) = a * b := by decide
    have hsq2 : ∀ a b : ZMod 2, a * (b * a) = a * b := by decide
    have hsq3 : ∀ a b : ZMod 2, a * (b * b) = a * b := by decide
    by_cases h1 : m = i
    · subst h1; simp_rw [hsq]; exact hUU' _ _
    by_cases h2 : m = j
    · subst h2; simp_rw [hsq2]; exact hUU' _ _
    by_cases h3 : i = j
    · subst h3; simp_rw [hsq3]; exact hUU' _ _
    have hall : ({m, i, j} : Finset ι) = univ := by
      apply Finset.eq_univ_of_card
      rw [hcard, Finset.card_eq_three]
      exact ⟨m, i, j, h1, h2, h3, rfl⟩
    have := Finset.mem_univ i₀
    rw [← hall] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> subst h <;> simp only [h₀, one_mul, mul_one] <;>
      exact hUU' _ _
  ext i j
  simp only [gram, Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← mul_zero (c m), ← htri m i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The reduced sum vanishes when `L² = 0` and `|V| ≥ 5`. -/
theorem sum_det_core {L : Matrix V V (ZMod 2)} (hsymm : L.IsSymm) (hL : L * L = 0)
    (hK : 5 ≤ Fintype.card V) (u v : V) :
    ∑ x : V → ZMod 2 with L *ᵥ x = 1 ∧ x u = 0 ∧ x v = 1,
        (1 + L * diagonal (fun w => if w = v then 0 else x w)).det = 0 := by
  classical
  by_cases hex : ∃ x₀, L *ᵥ x₀ = 1 ∧ x₀ u = 0 ∧ x₀ v = 1
  swap
  · refine Finset.sum_eq_zero fun x hx => ?_
    exact absurd ⟨x, (Finset.mem_filter.1 hx).2⟩ hex
  obtain ⟨x₀, hx₀, hx₀u, hx₀v⟩ := hex
  have : Nonempty V := ⟨u⟩
  obtain ⟨ι, _, _, i₀, U, S, hS, hSdet, hfac, hU₀, hUker, hUrange, hUcol, hcard⟩ :=
    exists_factor hsymm ⟨x₀, hx₀⟩
  let C := LinearMap.ker L.mulVecLin
  let Ψ : C →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    ((LinearMap.proj u).prod (LinearMap.proj v)) ∘ₗ C.subtype
  let N := LinearMap.ker Ψ
  have : Module.Free (ZMod 2) N := Module.Free.of_divisionRing (ZMod 2) N
  let c := Module.finBasis (ZMod 2) N
  let φ : (Fin (Module.finrank (ZMod 2) N) → ZMod 2) → V → ZMod 2 :=
    fun t => ((∑ i, t i • c i : N) : C)
  let g : Fin (Module.finrank (ZMod 2) N) → V → ZMod 2 := fun i => ((c i : N) : C)
  have hφ : ∀ t w, φ t w = ∑ i, t i * g i w := by
    intro t w
    simp [φ, g]
  have hgker : ∀ i, L *ᵥ g i = 0 := fun i => ((c i : N) : C).2
  have hgv : ∀ i, g i v = 0 := fun i => (Prod.ext_iff.1 (LinearMap.mem_ker.1 (c i).2)).2
  have hφker : ∀ t, L *ᵥ φ t = 0 := fun t => ((∑ i, t i • c i : N) : C).2
  have hφuv : ∀ t, φ t u = 0 ∧ φ t v = 0 := fun t =>
    Prod.ext_iff.1 (LinearMap.mem_ker.1 (∑ i, t i • c i : N).2)
  have himage : (univ.filter fun x : V → ZMod 2 => L *ᵥ x = 1 ∧ x u = 0 ∧ x v = 1) =
      univ.image fun t => x₀ + φ t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      let k : C := ⟨x - x₀, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sub, h1, hx₀, sub_self]⟩
      let n : N := ⟨k, by
        rw [LinearMap.mem_ker]
        exact Prod.ext (by simp [Ψ, k, h2, hx₀u]) (by simp [Ψ, k, h3, hx₀v])⟩
      refine ⟨c.repr n, ?_⟩
      have : φ (c.repr n) = x - x₀ := by
        change (((∑ i, c.repr n i • c i : N) : C) : V → ZMod 2) = _
        rw [c.sum_repr]
      rw [this, add_sub_cancel]
    · rintro ⟨t, rfl⟩
      refine ⟨by rw [mulVec_add, hx₀, hφker, add_zero], ?_, ?_⟩
      · simp [hx₀u, (hφuv t).1]
      · simp [hx₀v, (hφuv t).2]
  have hinj : Function.Injective fun t => x₀ + φ t := by
    intro s t h
    have h1 : φ s = φ t := add_left_cancel h
    have h2 : (∑ i, s i • c i : N) = ∑ i, t i • c i := Subtype.ext (Subtype.ext h1)
    have h3 := congrArg c.equivFun h2
    rwa [← c.equivFun_symm_apply, ← c.equivFun_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] at h3
  let y₀ : V → ZMod 2 := fun w => if w = v then 0 else x₀ w
  have hdet : ∀ t, (1 + L * diagonal (fun w => if w = v then 0 else (x₀ + φ t) w)).det =
      ((S⁻¹ + gram U y₀) + ∑ i, t i • gram U (g i)).det := by
    intro t
    have hy : (fun w => if w = v then 0 else (x₀ + φ t) w) = y₀ + φ t := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [y₀, (hφuv t).2]
      · simp [y₀, hw]
    rw [hy]
    conv_lhs => rw [hfac]
    rw [det_one_add_eq U S hSdet, add_assoc]
    congr 2
    ext i j
    simp only [gram, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, hφ, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring
  rw [himage, Finset.sum_image fun _ _ _ _ h => hinj h, Finset.sum_congr rfl fun t _ => hdet t]
  -- dimensions
  have hRC : LinearMap.range L.mulVecLin ≤ C := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, mulVec_mulVec, hL,
      zero_mulVec]
  have hrn : Module.finrank (ZMod 2) (LinearMap.range L.mulVecLin) + Module.finrank (ZMod 2) C =
      Fintype.card V := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  have hle := Submodule.finrank_mono hRC
  have hrn2 : Module.finrank (ZMod 2) (LinearMap.range Ψ) + Module.finrank (ZMod 2) N =
      Module.finrank (ZMod 2) C := LinearMap.finrank_range_add_finrank_ker Ψ
  have hr2 : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤ 2 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  by_cases hbig : Fintype.card ι - 1 < 2 * Module.finrank (ZMod 2) N
  · refine sum_det_eq_zero _ _ ?_ (fun i => gram_symm U _)
      (fun i => gram_diag U _ (hUker _ (hgker i))) i₀
      (fun i => gram_one U _ (hUker _ (hgker i)) i₀ hU₀) (by simpa using hbig)
    have hSi : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]
    exact hSi.add (gram_symm U _)
  · have h3 : Fintype.card ι = 3 := by omega
    have hN : 0 < Module.finrank (ZMod 2) N := by omega
    have hRCeq : LinearMap.range L.mulVecLin = C :=
      Submodule.eq_of_le_of_finrank_le hRC (by omega)
    have hzero : ∀ i, gram U (g i) = 0 := by
      intro i
      have : g i ∈ LinearMap.range L.mulVecLin := by rw [hRCeq]; exact ((c i : N) : C).2
      obtain ⟨x, hx⟩ := this
      obtain ⟨q, hq⟩ := hUrange x
      rw [← hx, Matrix.mulVecLin_apply, hq]
      refine gram_eq_zero_of_card_three U (fun i => ?_) i₀ hU₀ h3 q
      obtain ⟨z, hz⟩ := hUcol i
      rw [← hz]
      exact hUker _ (by rw [mulVec_mulVec, hL, zero_mulVec])
    simp_rw [hzero, smul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [this, zero_pow hN.ne', zero_mul]

end Research.Projects.SquareZeroLaplacianParity
