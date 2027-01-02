/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.TripleSum

/-!
# Products of four brackets along a path

For a self-dual code `C` of length `2 s` with `s ≥ 6` even and five distinct coordinates `v`, `a`,
`w`, `b`, `u`, the number of the sets `J` of `s - 2` coordinates such that `J ∪ {v, a}`,
`J ∪ {a, w}`, `J ∪ {w, b}` and `J ∪ {b, u}` are all information sets is even (`even_card_path`).

Among the sets `J` for which `J ∪ {a, v}` and `J ∪ {b, u}` are information sets, the two other
conditions can be replaced modulo 2 by their sum and by the negations of both. The first part is
`even_card_triple`. The sets `J` not containing `w` for which both `J ∪ {a, w}` and `J ∪ {b, w}` are
dependent are grouped by the two words that express the dependence; each group is even by the
Cauchy–Binet formula (`even_card_dependent`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {C : Code Ω} {s : ℕ}

/-! ### Contraction -/

/-- The words of `N` that vanish on `Y`. -/
def subOn (N : Code Ω) (Y : Finset Ω) : Code Ω where
  carrier := {c | c ∈ N ∧ ∀ y ∈ Y, c y = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨k1, k2⟩ =>
    ⟨N.add_mem h1 k1, fun y hy => by rw [Pi.add_apply, h2 y hy, k2 y hy, add_zero]⟩
  zero_mem' := ⟨N.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun a _ ⟨h1, h2⟩ =>
    ⟨N.smul_mem a h1, fun y hy => by rw [Pi.smul_apply, h2 y hy, smul_zero]⟩

lemma finrank_subOn {N : Code Ω} {J Y : Finset Ω} (h : Info N J) (hY : Y ⊆ J) :
    Module.finrank (ZMod 2) (subOn N Y) = (J \ Y).card := by
  let r : subOn N Y →ₗ[ZMod 2] ((J \ Y : Finset Ω) → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : (J \ Y : Finset Ω) => j.1)) ∘ₗ
      (subOn N Y).subtype
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    refine Subtype.ext (h.2 c.1 c.2.1 fun j hj => ?_)
    by_cases hjY : j ∈ Y
    · exact c.2.2 j hjY
    · exact congrFun hc ⟨j, Finset.mem_sdiff.2 ⟨hj, hjY⟩⟩
  have hsurj : Function.Surjective r := by
    intro f
    obtain ⟨c, hc, h5⟩ := h.exists_eq fun x => if hx : x ∈ J \ Y then f ⟨x, hx⟩ else 0
    refine ⟨⟨c, hc, fun y hy => ?_⟩, funext fun j => ?_⟩
    · rw [h5 y (hY hy), dite_eq_right (by simp [hy])]
    · have := h5 j.1 (Finset.mem_sdiff.1 j.2).1
      rw [dite_eq_left j.2] at this
      exact this
  rw [(LinearEquiv.ofBijective r ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

lemma info_subOn_iff {N : Code Ω} {J₀ J Y : Finset Ω} (h : Info N J₀) (hY₀ : Y ⊆ J₀) (hY : Y ⊆ J) :
    Info (subOn N Y) (J \ Y) ↔ Info N J := by
  have h1 := finrank_subOn h hY₀
  have h2 := Finset.card_sdiff_add_card_eq_card hY₀
  have h3 := Finset.card_sdiff_add_card_eq_card hY
  have h4 := h.1
  constructor
  · intro k
    have := k.1
    refine ⟨by omega, fun c hc h0 => k.2 c ⟨hc, fun y hy => h0 y (hY hy)⟩ fun j hj =>
      h0 j (Finset.mem_sdiff.1 hj).1⟩
  · intro k
    have := k.1
    refine ⟨by omega, fun c hc h0 => k.2 c hc.1 fun j hj => ?_⟩
    by_cases hjY : j ∈ Y
    · exact hc.2 j hjY
    · exact h0 j (Finset.mem_sdiff.2 ⟨hj, hjY⟩)

/-! ### Dependent sets -/

/-- The word `d` contains `w` and is supported in `J ∪ {a, w}`. -/
def Dep (J : Finset Ω) (a w : Ω) (d : Ω → ZMod 2) : Prop :=
  d w = 1 ∧ ∀ x, x ∉ J → x ≠ a → x ≠ w → d x = 0

lemma exists_dep (hC : SelfDual C s) {J : Finset Ω} {a v w : Ω} (hav : a ≠ v) (hwa : w ≠ a)
    (hwv : w ≠ v) (hJ : J ∈ pairSets C s a v) (hwJ : w ∉ J) (h : J ∉ pairSets C s a w) :
    ∃ d ∈ C, Dep J a w d := by
  obtain ⟨⟨ra, rv, rJ⟩, _⟩ := pair_words hav hJ
  obtain ⟨h1, h2, h3, h4⟩ := mem_pairSets.1 hJ
  have rw0 : cw C (insert a J) w = 0 := z2_ne_one fun k =>
    h (mem_pairSets.2 ⟨h1, hwJ, h3, (cw_eq_one_iff.1 k).2⟩)
  obtain ⟨d, hd, hd1, hd2⟩ := (hC.compl h4).exists_word (z := w) (by simp [hwa, hwv, hwJ])
  have hd3 : ∀ x, x ∉ J → x ≠ a → x ≠ v → x ≠ w → d x = 0 := fun x k1 k2 k3 k4 =>
    hd2 x (by simp [k1, k2, k3]) k4
  have hdv : d v = 0 := by
    have := hC.orth d hd _ (cw_mem C (insert a J))
    rw [dotProduct, Finset.sum_eq_single v, rv, mul_one] at this
    · exact this
    · intro x _ hx
      by_cases k1 : x ∈ J
      · rw [rJ x k1, mul_zero]
      by_cases k2 : x = a
      · rw [k2, ra, mul_zero]
      by_cases k3 : x = w
      · rw [k3, rw0, mul_zero]
      rw [hd3 x k1 k2 hx k3, zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  refine ⟨d, hd, hd1, fun x k1 k2 k3 => ?_⟩
  by_cases k : x = v
  · rw [k, hdv]
  · exact hd3 x k1 k2 k k3

lemma Dep.unique (hC : SelfDual C s) {J : Finset Ω} {a v w : Ω} (hJ : J ∈ pairSets C s a v)
    {d e : Ω → ZMod 2} (hd : d ∈ C) (he : e ∈ C) (h : Dep J a w d) (h' : Dep J a w e) : d = e := by
  have : d + e = 0 := hC.eq_zero_of_supp (mem_pairSets.1 hJ).2.2.2 (C.add_mem hd he) fun x hx => by
    simp only [Finset.mem_insert, not_or] at hx
    by_cases k : x = w
    · rw [k, Pi.add_apply, h.1, h'.1]; rfl
    · rw [Pi.add_apply, h.2 x hx.2.2 hx.2.1 k, h'.2 x hx.2.2 hx.2.1 k, add_zero]
  funext x
  have := congrFun this x
  rwa [Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero] at this

lemma Dep.not_mem (hC : SelfDual C s) {J : Finset Ω} {a w : Ω} {d : Ω → ZMod 2} (hd : d ∈ C)
    (h : Dep J a w d) : J ∉ pairSets C s a w := fun hJ => by
  have : d = 0 := hC.eq_zero_of_supp (mem_pairSets.1 hJ).2.2.2 hd fun x hx => by
    simp only [Finset.mem_insert, not_or] at hx
    exact h.2 x hx.2.2 hx.2.1 hx.1
  have h1 := h.1
  rw [this] at h1; exact zero_ne_one h1

open Classical in
/-- The sets `J` with two given words of dependence. -/
lemma even_card_dep_fiber (hC : SelfDual C s) (hs : Even s) {a b u v w : Ω} (hav : a ≠ v)
    (hbu : b ≠ u) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hwu : w ≠ u) (hwv : w ≠ v) {d e : Ω → ZMod 2} (hd : d ∈ C) (he : e ∈ C) :
    Even ((pairSets₂ C s a v b u).filter fun J => w ∉ J ∧ Dep J a w d ∧ Dep J b w e).card := by
  rcases ((pairSets₂ C s a v b u).filter fun J =>
    w ∉ J ∧ Dep J a w d ∧ Dep J b w e).eq_empty_or_nonempty with h | ⟨J₀, h₀⟩
  · rw [h]; exact even_two_mul 0
  obtain ⟨h₀, hwJ, hdJ, heJ⟩ := Finset.mem_filter.1 h₀
  obtain ⟨k1, k2⟩ := Finset.mem_inter.1 h₀
  obtain ⟨aJ, vJ, cJ, iJ⟩ := mem_pairSets.1 k1
  obtain ⟨bJ, uJ, _, iJ'⟩ := mem_pairSets.1 k2
  have r1 := finrank_sub2 k1
  have r2 := finrank_sub2 k2
  have db : d b = 0 := hdJ.2 b bJ hab.symm hwb.symm
  have ea : e a = 0 := heJ.2 a aJ hab hwa.symm
  let Y : Finset Ω := univ.filter fun x => (d x = 1 ∨ e x = 1) ∧ x ≠ a ∧ x ≠ b ∧ x ≠ w
  have hY : ∀ x, x ∈ Y ↔ (d x = 1 ∨ e x = 1) ∧ x ≠ a ∧ x ≠ b ∧ x ≠ w := fun x => by simp [Y]
  have hdep : ∀ J, (Dep J a w d ∧ Dep J b w e) ↔ Y ⊆ J := by
    intro J
    constructor
    · rintro ⟨m1, m2⟩ x hx
      obtain ⟨m3, m4, m5, m6⟩ := (hY x).1 hx
      by_contra m
      rcases m3 with m3 | m3
      · rw [m1.2 x m m4 m6] at m3; exact zero_ne_one m3
      · rw [m2.2 x m m5 m6] at m3; exact zero_ne_one m3
    · intro m
      refine ⟨⟨hdJ.1, fun x m1 m2 m3 => z2_ne_one fun m4 => ?_⟩,
        ⟨heJ.1, fun x m1 m2 m3 => z2_ne_one fun m4 => ?_⟩⟩
      · by_cases m5 : x = b
        · rw [m5, db] at m4; exact zero_ne_one m4
        · exact m1 (m ((hY x).2 ⟨Or.inl m4, m2, m5, m3⟩))
      · by_cases m5 : x = a
        · rw [m5, ea] at m4; exact zero_ne_one m4
        · exact m1 (m ((hY x).2 ⟨Or.inr m4, m5, m2, m3⟩))
  have hY₀ : Y ⊆ J₀ := (hdep J₀).1 ⟨hdJ, heJ⟩
  -- the two words contain `a` and `b`, respectively, or neither does
  have hde : d a = e b := by
    have hsum : d + e ∈ C := C.add_mem hd he
    have hout : ∀ x, x ∉ J₀ → x ≠ a → x ≠ b → (d + e) x = 0 := fun x m1 m2 m3 => by
      by_cases m4 : x = w
      · rw [m4, Pi.add_apply, hdJ.1, heJ.1]; rfl
      · rw [Pi.add_apply, hdJ.2 x m1 m2 m4, heJ.2 x m1 m3 m4, add_zero]
    rcases z2_cases (d a) with m | m
    · have : d + e = 0 := hC.eq_zero_of_supp iJ' hsum fun x hx => by
        simp only [Finset.mem_insert, not_or] at hx
        by_cases m1 : x = a
        · rw [m1, Pi.add_apply, m, ea, add_zero]
        · exact hout x hx.2.2 m1 hx.2.1
      have := congrFun this b
      rw [Pi.add_apply, db, zero_add, Pi.zero_apply] at this
      rw [m, this]
    · by_contra m1
      have m1 : e b = 0 := z2_ne_one fun k => m1 (by rw [m, k])
      have : d + e = 0 := hC.eq_zero_of_supp iJ hsum fun x hx => by
        simp only [Finset.mem_insert, not_or] at hx
        by_cases m2 : x = b
        · rw [m2, Pi.add_apply, m1, db, add_zero]
        · exact hout x hx.2.2 hx.2.1 m2
      have := congrFun this a
      rw [Pi.add_apply, m, ea, Pi.zero_apply] at this
      exact absurd this (by decide)
  have hpar : ((Y.card : ℕ) : ZMod 2) = 1 := by
    have h0 : ∀ p q : ZMod 2, p * 1 + q * 1 + p * q = if p = 1 ∨ q = 1 then 1 else 0 := by decide
    have m1 : ∑ x, (d x * 1 + e x * 1 + d x * e x) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [show ∑ x, d x * 1 = 0 from (dot_one_eq d).trans (hC.orth d hd d hd),
        show ∑ x, e x * 1 = 0 from (dot_one_eq e).trans (hC.orth e he e he),
        show ∑ x, d x * e x = 0 from hC.orth d hd e he]
      rfl
    have m2 : ∀ x, d x * 1 + e x * 1 + d x * e x = (if x ∈ Y then 1 else 0) +
        ((if x = a then d a else 0) + ((if x = b then e b else 0) + if x = w then 1 else 0)) := by
      intro x
      by_cases n1 : x = a
      · subst n1
        rw [ite_eq_right (fun k => ((hY x).1 k).2.1 rfl), ite_eq_left rfl, ite_eq_right hab,
          ite_eq_right hwa.symm, ea]
        ring
      by_cases n2 : x = b
      · subst n2
        rw [ite_eq_right (fun k => ((hY x).1 k).2.2.1 rfl), ite_eq_right n1, ite_eq_left rfl,
          ite_eq_right hwb.symm, db]
        ring
      by_cases n3 : x = w
      · subst n3
        rw [ite_eq_right (fun k => ((hY x).1 k).2.2.2 rfl), ite_eq_right n1, ite_eq_right n2,
          ite_eq_left rfl, hdJ.1, heJ.1]
        decide
      rw [h0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, add_zero, add_zero, add_zero]
      exact if_congr (by rw [hY]; tauto) rfl rfl
    rw [Finset.sum_congr rfl fun x _ => m2 x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hde] at m1
    revert m1
    generalize ((Y.card : ℕ) : ZMod 2) = p
    generalize e b = q
    revert p q; decide
  have hpos : 0 < (J₀ \ Y).card := by
    rw [Finset.card_pos]
    by_contra m
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at m
    have m1 := Finset.Subset.antisymm hY₀ m
    rw [m1] at hpar
    have : ((J₀.card : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      obtain ⟨t, ht⟩ := hs
      omega
    rw [this] at hpar; exact zero_ne_one hpar
  have i1 := (mem_pairSets_iff_info hC.finrank hav (by omega)).1 k1
  have i2 := (mem_pairSets_iff_info hC.finrank hbu (by omega)).1 k2
  let b₁ := Module.finBasisOfFinrankEq (ZMod 2) (subOn (sub2 C a v) Y) (finrank_subOn i1 hY₀)
  let b₂ := Module.finBasisOfFinrankEq (ZMod 2) (subOn (sub2 C b u) Y) (finrank_subOn i2 hY₀)
  let A : Finset Ω := univ.filter fun x => x ∉ Y ∧ x ≠ w
  have hA : ∀ x, x ∈ A ↔ x ∉ Y ∧ x ≠ w := fun x => by simp [A]
  have hcount : ((pairSets₂ C s a v b u).filter fun J => w ∉ J ∧ Dep J a w d ∧ Dep J b w e).card =
      (A.powerset.filter fun T => Info (subOn (sub2 C a v) Y) T ∧
        Info (subOn (sub2 C b u) Y) T).card := by
    have hmem : ∀ J, J ∈ ((pairSets₂ C s a v b u).filter fun J =>
        w ∉ J ∧ Dep J a w d ∧ Dep J b w e) ↔
        (Info (sub2 C a v) J ∧ Info (sub2 C b u) J) ∧ w ∉ J ∧ Y ⊆ J := fun J => by
      rw [Finset.mem_filter, pairSets₂, Finset.mem_inter,
        mem_pairSets_iff_info hC.finrank hav (by omega),
        mem_pairSets_iff_info hC.finrank hbu (by omega), hdep]
    refine Finset.card_nbij' (fun J => J \ Y) (fun T => T ∪ Y) ?_ ?_ ?_ ?_
    · intro J hJ
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := (hmem J).1 hJ
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ?_,
        (info_subOn_iff i1 hY₀ m4).2 m1, (info_subOn_iff i2 hY₀ m4).2 m2⟩)
      obtain ⟨m5, m6⟩ := Finset.mem_sdiff.1 hx
      exact (hA x).2 ⟨m6, fun k => m3 (k ▸ m5)⟩
    · intro T hT
      obtain ⟨m1, m2, m3⟩ := Finset.mem_filter.1 hT
      have m1 := Finset.mem_powerset.1 m1
      have m4 : (T ∪ Y) \ Y = T := by
        rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
        exact fun x hx => ((hA x).1 (m1 hx)).1
      have m5 : Y ⊆ T ∪ Y := Finset.subset_union_right
      refine Finset.mem_coe.2 ((hmem _).2 ⟨⟨(info_subOn_iff i1 hY₀ m5).1 (by rwa [m4]),
        (info_subOn_iff i2 hY₀ m5).1 (by rwa [m4])⟩, fun k => ?_, m5⟩)
      rcases Finset.mem_union.1 k with k | k
      · exact ((hA w).1 (m1 k)).2 rfl
      · exact ((hY w).1 k).2.2.2 rfl
    · intro J hJ
      exact Finset.sdiff_union_of_subset ((hmem J).1 hJ).2.2
    · intro T hT
      have m1 := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
      change (T ∪ Y) \ Y = T
      rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      exact fun x hx => ((hA x).1 (m1 hx)).1
  rw [hcount, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, card_info_inter b₁ b₂ A]
  have hM : (Matrix.of fun i j => ∑ x ∈ A, (b₁ i).1 x * (b₂ j).1 x) = 0 := by
    ext i j
    have hb₁ := (b₁ i).2
    have hb₂ := (b₂ j).2
    have hw0 : (b₁ i).1 w = 0 := by
      have := hC.orth _ hb₁.1.1 d hd
      rw [dotProduct, Finset.sum_eq_single w, hdJ.1, mul_one] at this
      · exact this
      · intro x _ hx
        by_cases m1 : x = a
        · rw [m1, hb₁.1.2.1, zero_mul]
        by_cases m2 : x = b
        · rw [m2, db, mul_zero]
        rcases z2_cases (d x) with m3 | m3
        · rw [m3, mul_zero]
        · rw [hb₁.2 x ((hY x).2 ⟨Or.inl m3, m1, m2, hx⟩), zero_mul]
      · intro k; exact absurd (Finset.mem_univ _) k
    refine Eq.trans ?_ (hC.orth _ hb₁.1.1 _ hb₂.1.1)
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    rw [hA, not_and_or, not_not, not_not] at hx
    rcases hx with hx | rfl
    · rw [hb₁.2 x hx, zero_mul]
    · rw [hw0, zero_mul]
  rw [hM]
  have : Nonempty (Fin (J₀ \ Y).card) := ⟨⟨0, hpos⟩⟩
  exact Matrix.det_zero

open Classical in
/-- The number of sets `J`, not containing `w`, for which `J ∪ {a, v}` and `J ∪ {b, u}` are
information sets and `J ∪ {a, w}` and `J ∪ {b, w}` are not, is even. -/
lemma even_card_dependent (hC : SelfDual C s) (hs : Even s) {a b u v w : Ω} (hav : a ≠ v)
    (hbu : b ≠ u) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hwu : w ≠ u) (hwv : w ≠ v) :
    Even ((pairSets₂ C s a v b u).filter fun J =>
      w ∉ J ∧ J ∉ pairSets C s a w ∧ J ∉ pairSets C s b w).card := by
  let D : Ω → Finset Ω → Ω → ZMod 2 := fun q J =>
    if h : ∃ d ∈ C, Dep J q w d then h.choose else 0
  have hD : ∀ q J, (∃ d ∈ C, Dep J q w d) → D q J ∈ C ∧ Dep J q w (D q J) := fun q J h => by
    simp only [D, h, ↓reduceDIte]
    exact h.choose_spec
  rw [Finset.card_eq_sum_card_image (fun J => (D a J, D b J))]
  refine Finset.even_sum _ fun p hp => ?_
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hp
  have key : ∀ J, J ∈ ((pairSets₂ C s a v b u).filter fun J =>
      w ∉ J ∧ J ∉ pairSets C s a w ∧ J ∉ pairSets C s b w) →
      (D a J ∈ C ∧ Dep J a w (D a J)) ∧ (D b J ∈ C ∧ Dep J b w (D b J)) := by
    intro J hJ
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hJ
    obtain ⟨k1, k2⟩ := Finset.mem_inter.1 h1
    exact ⟨hD a J (exists_dep hC hav hwa hwv k1 h2 h3), hD b J (exists_dep hC hbu hwb hwu k2 h2 h4)⟩
  obtain ⟨⟨j1, j2⟩, j3, j4⟩ := key J hJ
  convert even_card_dep_fiber hC hs hav hbu hab hwa hwb hwu hwv j1 j3 using 2
  ext K
  rw [Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := key K h1
    obtain ⟨n1, n2, _⟩ := Finset.mem_filter.1 h1
    exact Finset.mem_filter.2 ⟨n1, n2, h2 ▸ m2, h3 ▸ m4⟩
  · intro h
    obtain ⟨n1, n2, n3, n4⟩ := Finset.mem_filter.1 h
    obtain ⟨k1, k2⟩ := Finset.mem_inter.1 n1
    have h1 : K ∈ ((pairSets₂ C s a v b u).filter fun J =>
        w ∉ J ∧ J ∉ pairSets C s a w ∧ J ∉ pairSets C s b w) :=
      Finset.mem_filter.2 ⟨n1, n2, n3.not_mem hC j1, n4.not_mem hC j3⟩
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := key K h1
    exact ⟨h1, Dep.unique hC k1 m1 j1 m2 n3, Dep.unique hC k2 m3 j3 m4 n4⟩

/-- **Four brackets along a path.** For even `s ≥ 6` and distinct `v`, `a`, `w`, `b`, `u`, the number
of sets `J` of `s - 2` coordinates such that `J` together with each of the pairs `{a, v}`, `{b, u}`,
`{a, w}`, `{b, w}` is an information set is even. -/
theorem even_card_path (hC : SelfDual C s) (hs6 : 6 ≤ s) (hs : Even s) {a b u v w : Ω}
    (hav : a ≠ v) (hbu : b ≠ u) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hwu : w ≠ u)
    (hwv : w ≠ v) :
    Even (pairSets₂ C s a v b u ∩ (pairSets C s a w ∩ pairSets C s b w)).card := by
  classical
  have e1 := even_card_triple hC hs6 hav hbu hwa.symm
  have e2 := even_card_triple hC hs6 hav hbu hwb.symm
  have e3 := even_card_avoid hC (by omega) hav hbu w hwa hwv hwb hwu
  have e4 := even_card_dependent hC hs hav hbu hab hwa hwb hwu hwv
  rw [← Finset.inter_assoc] at e1 e2
  change Even (pairSets₂ C s a v b u ∩ pairSets C s a w).card at e1
  change Even (pairSets₂ C s a v b u ∩ pairSets C s b w).card at e2
  rw [← Finset.filter_mem_eq_inter] at e1 e2 ⊢
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, ← Finset.sum_boole] at e1 e2 e3 e4 ⊢
  have h0 : ∀ J : Finset Ω, (if J ∈ pairSets C s a w ∩ pairSets C s b w then (1 : ZMod 2) else 0) =
      (if J ∈ pairSets C s a w then 1 else 0) + (if J ∈ pairSets C s b w then 1 else 0) +
      (if w ∉ J then 1 else 0) +
      if w ∉ J ∧ J ∉ pairSets C s a w ∧ J ∉ pairSets C s b w then 1 else 0 := by
    intro J
    by_cases h1 : w ∈ J
    · have n1 : J ∉ pairSets C s a w := fun k => (mem_pairSets.1 k).2.1 h1
      have n2 : J ∉ pairSets C s b w := fun k => (mem_pairSets.1 k).2.1 h1
      simp [h1, n1, n2]
    · by_cases n1 : J ∈ pairSets C s a w <;> by_cases n2 : J ∈ pairSets C s b w <;>
        simp [h1, n1, n2] <;> decide
  rw [Finset.sum_congr rfl fun J _ => h0 J, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, e1, e2, e3, e4]
  rfl

end Research.Projects.SymmetricHamiltonianPathsMod4
