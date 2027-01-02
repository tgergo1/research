/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.PathSum
public import Research.Projects.SymmetricHamiltonianPathsMod4.Count

/-!
# Self-dual codes of length divisible by 4

Let `C` be a self-dual code of length `2 s` with `s ≥ 6` even.

* `sum_forms_eq_zero`: for two symmetric forms `β`, `β'` the number of the sets `J` in the
  intersection `X_ρ(β) ∩ X_ρ(β')` is even (observation (15.11) of the attempt record of 2026-12-31).
* `four_dvd_card_terms_four`: for a symmetric matrix `M` over `F_2` with `M² = 0`, of order
  `2 · rank M` and with `rank M ≥ 6` even, the number of nonzero terms of the minor-product identity
  is divisible by 4. No automorphism is used.
* `theta_eq_zero_of_even`: for order `2 · rank M + 1` and `rank M ≥ 5` odd, the sum `Θ_M(a, b)` is
  zero (observation (12.6) of the attempt record of 2026-12-31).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

section Codes

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {C : Code Ω} {s : ℕ} {u v : Ω}

/-! ### Brackets as elements of `F_2` -/

open Classical in
/-- The bracket `[J x y]`: it is `1` if `J ∪ {x, y}` is an information set, where `|J| = s - 2`. -/
noncomputable def br (C : Code Ω) (s : ℕ) (J : Finset Ω) (x y : Ω) : ZMod 2 :=
  if J ∈ pairSets C s x y then 1 else 0

lemma br_eq_one_iff {J : Finset Ω} {x y : Ω} : br C s J x y = 1 ↔ J ∈ pairSets C s x y := by
  unfold br; split_ifs with h <;> simp [h]

lemma z2_ext {p q : ZMod 2} (h : p = 1 ↔ q = 1) : p = q := by
  revert h; revert p q; decide

lemma br_comm (J : Finset Ω) (x y : Ω) : br C s J x y = br C s J y x := by
  refine z2_ext ?_
  rw [br_eq_one_iff, br_eq_one_iff, mem_pairSets, mem_pairSets, Finset.insert_comm]
  tauto

/-- The value of the word of `J ∪ {u}` at `x` is the bracket `[J u x]`. -/
lemma cw_eq_br (hC : SelfDual C s) {J : Finset Ω} (hJ : J.card + 2 = s) (hu : u ∉ J) (x : Ω) :
    cw C (insert u J) x = br C s J u x := by
  refine z2_ext ?_
  rw [cw_eq_one_iff, br_eq_one_iff, mem_pairSets]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hu, fun k => h1 (Finset.mem_insert_of_mem k), hJ, h2⟩
  · rintro ⟨_, h2, _, h4⟩
    refine ⟨fun k => ?_, h4⟩
    have h5 := h4.1
    rw [Finset.insert_eq_of_mem k, hC.finrank, Finset.card_insert_of_notMem hu] at h5
    omega

lemma bracket_eq_br (huv : u ≠ v) {J : Finset Ω} (hJ : J ∈ pairSets C s u v) {x y : Ω}
    (hxy : x ≠ y) : cw C (insert u J) x * cw C (insert v J) y +
      cw C (insert u J) y * cw C (insert v J) x = br C s J x y := by
  have h1 : (crossForm x y (cw C (insert u J)) (cw C (insert v J)) = 1) ↔
      J ∈ pairSets C s x y := by
    have h2 : J ∈ XX C s u v (crossForm x y) ↔ J ∈ pairSets₂ C s u v x y := by
      rw [card_XX_cross huv hxy]
    rw [XX, Finset.mem_filter, pairSets₂, Finset.mem_inter] at h2
    exact ⟨fun k => (h2.1 ⟨hJ, k⟩).2, fun k => (h2.2 ⟨hJ, k⟩).2⟩
  exact z2_ext (h1.trans br_eq_one_iff.symm)

lemma br_self (J : Finset Ω) (x : Ω) (hC : SelfDual C s) : br C s J x x = 0 := by
  refine z2_ne_one fun h => ?_
  obtain ⟨h1, _, h3, h4⟩ := mem_pairSets.1 (br_eq_one_iff.1 h)
  have h5 := h4.1
  rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _), hC.finrank,
    Finset.card_insert_of_notMem h1] at h5
  omega

lemma mul_eq_one_iff_z2 (p q : ZMod 2) : p * q = 1 ↔ p = 1 ∧ q = 1 := by revert p q; decide

lemma sum_eq_zero_of_even {f : Finset Ω → ZMod 2} {S : Finset (Finset Ω)}
    (h : ∀ J, f J = 1 ↔ J ∈ S) (hS : Even S.card) : ∑ J, f J = 0 := by
  have h1 : ∀ J, f J = if J ∈ S then 1 else 0 := fun J => z2_ext (by
    rw [h]; split_ifs with k <;> simp [k])
  rw [Finset.sum_congr rfl fun J _ => h1 J, Finset.sum_boole, ZMod.natCast_eq_zero_iff,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact even_iff_two_dvd.1 hS

lemma sum_br_triple (hC : SelfDual C s) (hs : 6 ≤ s) {x y z w : Ω} (huv : u ≠ v) (hxy : x ≠ y)
    (hzw : z ≠ w) : ∑ J, br C s J u v * (br C s J x y * br C s J z w) = 0 :=
  sum_eq_zero_of_even (fun J => by
    rw [mul_eq_one_iff_z2, mul_eq_one_iff_z2, br_eq_one_iff, br_eq_one_iff, br_eq_one_iff,
      Finset.mem_inter, Finset.mem_inter]) (even_card_triple hC hs huv hxy hzw)

lemma sum_br_path (hC : SelfDual C s) (hs6 : 6 ≤ s) (hs : Even s) {a b w t r : Ω}
    (hat : a ≠ t) (hbr : b ≠ r) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hwr : w ≠ r)
    (hwt : w ≠ t) :
    ∑ J, br C s J a t * br C s J b r * (br C s J a w * br C s J b w) = 0 :=
  sum_eq_zero_of_even (fun J => by
    rw [mul_eq_one_iff_z2, mul_eq_one_iff_z2, mul_eq_one_iff_z2, br_eq_one_iff, br_eq_one_iff,
      br_eq_one_iff, br_eq_one_iff, Finset.mem_inter, Finset.mem_inter, pairSets₂,
      Finset.mem_inter]) (even_card_path hC hs6 hs hat hbr hab hwa hwb hwr hwt)

/-- Four brackets along a cycle: the sets `J` are paired by complements. -/
lemma sum_br_cycle (hC : SelfDual C s) (hs : 3 ≤ s) {x y : Ω} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    ∑ J, br C s J u v * br C s J x y * (br C s J u x * br C s J v y) = 0 := by
  refine sum_eq_zero_of_even (S := pairSets₂ C s u v x y ∩ pairSets₂ C s u x v y) (fun J => by
    rw [mul_eq_one_iff_z2, mul_eq_one_iff_z2, mul_eq_one_iff_z2, br_eq_one_iff, br_eq_one_iff,
      br_eq_one_iff, br_eq_one_iff, Finset.mem_inter, pairSets₂, pairSets₂, Finset.mem_inter,
      Finset.mem_inter]) ?_
  have hswap : ∀ J, compl4 u v x y J = compl4 u x v y J := fun J => by
    ext t; rw [mem_compl4, mem_compl4]; tauto
  refine even_card_of_invol _ (compl4 u v x y) (fun J hJ => ?_) (fun J hJ => ?_) (fun J hJ h => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hJ
    refine Finset.mem_inter.2 ⟨compl4_mem hC huv hxy hux huy hvx hvy h1, ?_⟩
    rw [hswap]
    exact compl4_mem hC hux hvy huv huy hvx.symm hxy h2
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (Finset.mem_inter.1 hJ).1
    obtain ⟨u1, v1, _⟩ := mem_pairSets.1 h1
    obtain ⟨p1, q1, _⟩ := mem_pairSets.1 h2
    exact compl4_compl4 u1 v1 p1 q1
  · have h1 := (mem_pairSets.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hJ).1).1).2.2.1
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
    have ht' := ht
    rw [← h] at ht'
    exact (mem_compl4.1 ht').2.2.2.2 ht

/-! ### Pairs of forms -/

/-- The parity of the number of common elements of `X_ρ(β)` and `X_ρ(β')`, as a linear function of
`β'`. -/
noncomputable def qq (C : Code Ω) (s : ℕ) (u v : Ω) (β : WordForm Ω) :
    WordForm Ω →ₗ[ZMod 2] ZMod 2 where
  toFun β' := ∑ J ∈ pairSets C s u v, β (cw C (insert u J)) (cw C (insert v J)) *
    β' (cw C (insert u J)) (cw C (insert v J))
  map_add' β' β'' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun J _ => by rw [Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' t β' := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma qq_apply (β β' : WordForm Ω) : qq C s u v β β' = ∑ J ∈ pairSets C s u v,
    β (cw C (insert u J)) (cw C (insert v J)) * β' (cw C (insert u J)) (cw C (insert v J)) := rfl

lemma qq_comm (β β' : WordForm Ω) : qq C s u v β β' = qq C s u v β' β :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A sum over `pairSets C s u v`, written with the bracket `[J u v]`. -/
lemma sum_pairSets_eq (f g : Finset Ω → ZMod 2) (h : ∀ J ∈ pairSets C s u v, f J = g J) :
    ∑ J ∈ pairSets C s u v, f J = ∑ J, br C s J u v * g J := by
  classical
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter_add_sum_filter_not univ
    (fun J => J ∈ pairSets C s u v) (fun J => br C s J u v * g J), Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_eq_zero (s := univ.filter fun J => J ∉ pairSets C s u v), add_zero]
  · exact Finset.sum_congr rfl fun J hJ => by rw [br_eq_one_iff.2 hJ, one_mul]
  · intro J hJ
    rw [z2_ne_one fun k => (Finset.mem_filter.1 hJ).2 (br_eq_one_iff.1 k), zero_mul]

/-- The forms `σ_q` and `σ_pq` for coordinates different from `u` and `v`. -/
def gens (u v : Ω) : Set (WordForm Ω) :=
  {β | (∃ q, u ≠ q ∧ v ≠ q ∧ β = sqForm q) ∨
    ∃ p q, p ≠ q ∧ u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q ∧ β = crossForm p q}

lemma crossForm_comm (p q : Ω) : crossForm p q = crossForm q p := by
  funext c c'; simp only [crossForm]; ring

lemma qq_cross_cross (hC : SelfDual C s) (hs : 6 ≤ s) (huv : u ≠ v) {x y z w : Ω} (hxy : x ≠ y)
    (hzw : z ≠ w) : qq C s u v (crossForm x y) (crossForm z w) = 0 := by
  rw [qq_apply, sum_pairSets_eq _ (fun J => br C s J x y * br C s J z w) fun J hJ => by
    rw [crossForm, crossForm, bracket_eq_br huv hJ hxy, bracket_eq_br huv hJ hzw]]
  exact sum_br_triple hC hs huv hxy hzw

/-- The two words of an element of `pairSets C s u v`, as brackets. -/
lemma words_eq_br (hC : SelfDual C s) {J : Finset Ω} (hJ : J ∈ pairSets C s u v) (x : Ω) :
    cw C (insert u J) x = br C s J u x ∧ cw C (insert v J) x = br C s J v x := by
  obtain ⟨h1, h2, h3, _⟩ := mem_pairSets.1 hJ
  exact ⟨cw_eq_br hC h3 h1 x, cw_eq_br hC h3 h2 x⟩

/-- The three-term relation for brackets. -/
lemma br_relation (hC : SelfDual C s) (huv : u ≠ v) {J : Finset Ω} (hJ : J ∈ pairSets C s u v)
    {x y : Ω} (hxy : x ≠ y) :
    br C s J x y = br C s J u x * br C s J v y + br C s J u y * br C s J v x := by
  rw [← bracket_eq_br huv hJ hxy, (words_eq_br hC hJ x).1, (words_eq_br hC hJ x).2,
    (words_eq_br hC hJ y).1, (words_eq_br hC hJ y).2]

lemma qq_sq_sq (hC : SelfDual C s) (hs : 6 ≤ s) (huv : u ≠ v) {x y : Ω} (hux : u ≠ x)
    (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y) : qq C s u v (sqForm x) (sqForm y) = 0 := by
  have h0 : ∀ p q r t : ZMod 2, p * q * (r * t) = p * t + (p * r * 0 + (p * t + r * q) * (p * t)) := by
    decide
  by_cases hxy : x = y
  · subst hxy
    have h1 : ∀ p q : ZMod 2, p * q * (p * q) = p * q := by decide
    rw [qq_apply, sum_pairSets_eq _ (fun J => br C s J u x * br C s J v x) fun J hJ => by
      rw [sqForm, h1, (words_eq_br hC hJ x).1, (words_eq_br hC hJ x).2]]
    exact sum_br_triple hC hs huv hux hvx
  · rw [qq_apply, sum_pairSets_eq _ (fun J => br C s J u x * br C s J v y +
      br C s J x y * (br C s J u x * br C s J v y)) fun J hJ => by
        rw [br_relation hC huv hJ hxy, sqForm, sqForm, (words_eq_br hC hJ x).1,
          (words_eq_br hC hJ x).2, (words_eq_br hC hJ y).1, (words_eq_br hC hJ y).2, h0, mul_zero,
          zero_add]]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, sum_br_triple hC hs huv hux hvy, zero_add]
    simp_rw [← mul_assoc (br C s _ u v) (br C s _ x y)]
    exact sum_br_cycle hC (by omega) huv hxy hux huy hvx hvy

lemma qq_sq_cross_aux (hC : SelfDual C s) (hs : 6 ≤ s) (huv : u ≠ v) {x z : Ω} (hux : u ≠ x)
    (hvx : v ≠ x) (huz : u ≠ z) (hvz : v ≠ z) (hxz : x ≠ z) :
    qq C s u v (sqForm x) (crossForm x z) = 0 := by
  have h0 : ∀ p q r t : ZMod 2, p * q * (p * t + r * q) =
      (q * (p * t + r * q) + q * r) + (p * (p * t + r * q) + p * t) := by decide
  rw [qq_apply, sum_pairSets_eq _ (fun J =>
    (br C s J v x * br C s J x z + br C s J v x * br C s J u z) +
      (br C s J u x * br C s J x z + br C s J u x * br C s J v z)) fun J hJ => by
        rw [br_relation hC huv hJ hxz, sqForm, crossForm, (words_eq_br hC hJ x).1,
          (words_eq_br hC hJ x).2, (words_eq_br hC hJ z).1, (words_eq_br hC hJ z).2, h0]]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_br_triple hC hs huv hvx hxz, sum_br_triple hC hs huv hvx huz,
    sum_br_triple hC hs huv hux hxz, sum_br_triple hC hs huv hux hvz]
  rfl

lemma qq_sq_cross (hC : SelfDual C s) (hs6 : 6 ≤ s) (hs : Even s) (huv : u ≠ v) {x y z : Ω}
    (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y) (huz : u ≠ z) (hvz : v ≠ z)
    (hyz : y ≠ z) : qq C s u v (sqForm x) (crossForm y z) = 0 := by
  by_cases hxy : x = y
  · subst hxy; exact qq_sq_cross_aux hC hs6 huv hux hvx huz hvz hyz
  by_cases hxz : x = z
  · subst hxz; rw [crossForm_comm]; exact qq_sq_cross_aux hC hs6 huv hux hvx huy hvy hyz.symm
  have h0 : ∀ p q r t m n : ZMod 2, p * q * (r * n + m * t) =
      p * (t * (p * n + m * q)) + p * (n * (p * t + r * q)) := by decide
  rw [qq_apply, sum_pairSets_eq _ (fun J =>
    br C s J u x * (br C s J v y * br C s J x z) + br C s J u x * (br C s J v z * br C s J x y))
      fun J hJ => by
        rw [br_relation hC huv hJ hxz, br_relation hC huv hJ hxy, sqForm, crossForm,
          (words_eq_br hC hJ x).1, (words_eq_br hC hJ x).2, (words_eq_br hC hJ y).1,
          (words_eq_br hC hJ y).2, (words_eq_br hC hJ z).1, (words_eq_br hC hJ z).2, h0]]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have e1 := sum_br_path hC hs6 hs (a := v) (t := y) (b := x) (r := z) (w := u) hvy hxz hvx huv
    hux huz huy
  have e2 := sum_br_path hC hs6 hs (a := v) (t := z) (b := x) (r := y) (w := u) hvz hxy hvx huv
    hux huy huz
  rw [← add_zero (0 : ZMod 2)]
  congr 1
  · rw [← e1]
    exact Finset.sum_congr rfl fun J _ => by rw [br_comm J v u, br_comm J x u]; ring
  · rw [← e2]
    exact Finset.sum_congr rfl fun J _ => by rw [br_comm J v u, br_comm J x u]; ring

/-- Observation (15.11): the intersections of the sets `X_ρ` of two forms have an even number of
elements, for forms in the span of the forms `σ_q`, `σ_pq`. -/
theorem sum_forms_eq_zero (hC : SelfDual C s) (hs6 : 6 ≤ s) (hs : Even s) (huv : u ≠ v)
    {β β' : WordForm Ω} (hβ : β ∈ Submodule.span (ZMod 2) (gens u v))
    (hβ' : β' ∈ Submodule.span (ZMod 2) (gens u v)) : qq C s u v β β' = 0 := by
  have h1 : ∀ g ∈ gens u v, ∀ g' ∈ gens u v, qq C s u v g g' = 0 := by
    rintro g (⟨x, hux, hvx, rfl⟩ | ⟨x, y, hxy, hux, huy, hvx, hvy, rfl⟩) g'
      (⟨z, huz, hvz, rfl⟩ | ⟨z, w, hzw, huz, huw, hvz, hvw, rfl⟩)
    · exact qq_sq_sq hC hs6 huv hux hvx huz hvz
    · exact qq_sq_cross hC hs6 hs huv hux hvx huz hvz huw hvw hzw
    · rw [qq_comm]; exact qq_sq_cross hC hs6 hs huv huz hvz hux hvx huy hvy hxy
    · exact qq_cross_cross hC hs6 huv hxy hzw
  have h2 : ∀ g ∈ gens u v, ∀ β ∈ Submodule.span (ZMod 2) (gens u v), qq C s u v g β = 0 :=
    fun g hg β hβ => (Submodule.span_le (p := LinearMap.ker (qq C s u v g))).2
      (fun g' hg' => h1 g hg g' hg') hβ
  exact (Submodule.span_le (p := LinearMap.ker (qq C s u v β))).2
    (fun g hg => by
      change qq C s u v β g = 0
      rw [qq_comm]; exact h2 g hg β hβ) hβ'

/-! ### Both kinds of terms together -/

open Classical in
/-- The sets `T` of `s - 1` coordinates with `c_T(u) = c_T(v) = 1` and `β(c_T, c_T) = 1`. -/
noncomputable def YY (C : Code Ω) (s : ℕ) (u v : Ω) (β : WordForm Ω) : Finset (Finset Ω) :=
  univ.filter fun T => T.card + 1 = s ∧ (cw C T u = 1 ∧ cw C T v = 1 ∧ β (cw C T) (cw C T) = 1)

lemma YY_add (hC : SelfDual C s) (hs : 2 ≤ s) (β β' : WordForm Ω) :
    ∃ m, (YY C s u v (β + β')).card + 4 * m = (YY C s u v β).card + (YY C s u v β').card := by
  classical
  obtain ⟨m, hm⟩ := even_card_words hC hs (u := u)
    (fun c => c u = 1 ∧ c v = 1 ∧ β c c = 1 ∧ β' c c = 1) fun c h => h.1
  refine ⟨m, ?_⟩
  rw [show 4 * m = 2 * (m + m) by ring, ← hm]
  unfold YY
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h1 : T.card + 1 = s <;> by_cases h2 : cw C T u = 1 <;> by_cases h3 : cw C T v = 1 <;>
    simp only [h1, h2, h3, true_and, false_and, ite_false, mul_zero, add_zero]
  have key : ∀ a b : ZMod 2, ((if a + b = 1 then 1 else 0) + 2 * if a = 1 ∧ b = 1 then 1 else 0) =
      (if a = 1 then 1 else 0) + if b = 1 then 1 else 0 := by decide
  exact key _ _

/-- The sets `X_ρ(β)` and `X_{ρ-1}(β)` together have a number of elements divisible by 4, if `β` is a
symmetric form given by its coefficients on coordinates other than `u`, `v`. -/
theorem four_dvd_card_XX_add_YY (hC : SelfDual C s) (hs6 : 6 ≤ s) (hs : Even s) (huv : u ≠ v)
    {T : Ω → Ω → ZMod 2} (hT : ∀ p q, T p q = T q p) (Y : Finset Ω) (hu : u ∉ Y) (hv : v ∉ Y) :
    4 ∣ (XX C s u v (coeffForm T Y)).card + (YY C s u v (coeffForm T Y)).card := by
  classical
  refine (coeffForm_induction (u := u) (v := v) (fun β => β ∈ Submodule.span (ZMod 2) (gens u v) ∧
    4 ∣ (XX C s u v β).card + (YY C s u v β).card) ?_ ?_ ?_ ?_ hT Y hu hv).2
  · refine ⟨Submodule.zero_mem _, ?_⟩
    have : YY C s u v 0 = ∅ := by
      rw [YY, Finset.filter_eq_empty_iff]
      rintro J - ⟨_, _, _, h⟩
      exact zero_ne_one h
    rw [XX_zero, this]; exact dvd_zero 4
  · rintro β β' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨Submodule.add_mem _ h1 h1', ?_⟩
    have h3 := XX_add (C := C) (s := s) (u := u) (v := v) β β'
    obtain ⟨m, hm⟩ := YY_add (u := u) (v := v) hC (by omega) β β'
    have h4 := sum_forms_eq_zero hC hs6 hs huv h1 h1'
    have h5 : ∀ p q : ZMod 2, p * q = if p = 1 ∧ q = 1 then 1 else 0 := by decide
    rw [qq_apply, Finset.sum_congr rfl fun J _ => h5 _ _, Finset.sum_boole,
      ZMod.natCast_eq_zero_iff] at h4
    obtain ⟨n, hn⟩ := h4
    have h6 : ((pairSets C s u v).filter fun J =>
        β (cw C (insert u J)) (cw C (insert v J)) = 1 ∧
          β' (cw C (insert u J)) (cw C (insert v J)) = 1).card = 2 * n := by
      rw [← hn]
    omega
  · intro q h1 h2
    refine ⟨Submodule.subset_span (Or.inl ⟨q, h1, h2, rfl⟩), ?_⟩
    have h3 : (YY C s u v (sqForm q)).card = (XX C s u v (sqForm q)).card := by
      rw [card_XX_sq hC huv h1 h2, YY]
      congr 1
      ext T
      have h0 : ∀ p : ZMod 2, p * p = 1 ↔ p = 1 := by decide
      rw [Finset.mem_filter, Finset.mem_filter, sqForm, h0]
    obtain ⟨m, hm⟩ : Even (XX C s u v (sqForm q)).card := by
      rw [card_XX_sq hC huv h1 h2]
      convert even_card_words hC (by omega) (fun c => c u = 1 ∧ c v = 1 ∧ c q = 1) fun c h => h.1
    rw [h3, hm]
    exact ⟨m, by ring⟩
  · intro p q h1 h2 h3 h4 h5
    refine ⟨Submodule.subset_span (Or.inr ⟨p, q, h1, h2, h3, h4, h5, rfl⟩), ?_⟩
    have h6 : YY C s u v (crossForm p q) = ∅ := by
      rw [YY, Finset.filter_eq_empty_iff]
      rintro J - ⟨_, _, _, h⟩
      have h0 : ∀ p q : ZMod 2, p * q + q * p ≠ 1 := by decide
      exact h0 _ _ h
    rw [h6, Finset.card_empty, add_zero, card_XX_cross huv h1]
    exact four_dvd_card_compl hC (by omega) huv h1 h2 h3 h4 h5

/-- If every information set contains `u` or `v`, the sets `T` selected by a property of the word
`c_T` that forces `c_T(u) = c_T(v) = 1` have a number divisible by 4. -/
lemma four_dvd_card_words_of_meets (hC : SelfDual C s) (hs : 4 ≤ s) (huv : u ≠ v)
    (h : ∀ Y, Info C Y → u ∈ Y ∨ v ∈ Y) (f : (Ω → ZMod 2) → Prop) [DecidablePred f]
    (hf : ∀ c, f c → c u = 1 ∧ c v = 1) :
    4 ∣ (univ.filter fun T : Finset Ω => T.card + 1 = s ∧ f (cw C T)).card := by
  classical
  rw [Finset.card_eq_sum_card_image (fun T => cw C T)]
  refine Finset.dvd_sum fun c hc => ?_
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hTc, hfT⟩ := (Finset.mem_filter.1 hT).2
  obtain ⟨cu, cv⟩ := hf _ hfT
  obtain ⟨uT, iT⟩ := cw_eq_one_iff.1 cu
  have vT := (cw_eq_one_iff.1 cv).1
  have h1C := hC.one_mem iT
  obtain ⟨_, c0, _⟩ := cw_spec uT iT
  -- the word `e` with support `{u, v}`
  have iK := hC.compl iT
  have vK : v ∈ (insert u T)ᶜ := by simp [vT, huv.symm]
  obtain ⟨e, he, ev, e0⟩ := iK.exists_word vK
  have hKe : cw C ((insert u T)ᶜ.erase v) = e :=
    cw_eq_of_info (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase vK]) he
      (fun t ht => e0 t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)) ev
  have eT : ∀ t ∈ T, e t = 0 := fun t ht => z2_ne_one fun k => by
    rw [← hKe] at k
    rcases h _ (cw_eq_one_iff.1 k).2 with m | m
    · rcases Finset.mem_insert.1 m with m | m
      · exact uT (m ▸ ht)
      · have := Finset.mem_of_mem_erase m
        simp at this
    · rcases Finset.mem_insert.1 m with m | m
      · exact vT (m ▸ ht)
      · exact Finset.notMem_erase _ _ m
  have eout : ∀ x, x ≠ u → x ≠ v → e x = 0 := fun x m1 m2 => by
    by_cases m3 : x ∈ T
    · exact eT x m3
    · exact e0 x (by simp [m1, m3]) m2
  have epair : ∀ d ∈ C, d u * e u + d v * e v = 0 := fun d hd => by
    have h2 := hC.orth d hd e he
    have h3 : ∑ x ∈ ({u, v} : Finset Ω), d x * e x = ∑ x, d x * e x :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [eout x hx.1 hx.2, mul_zero]
    rw [Finset.sum_pair huv] at h3
    rw [h3]; exact h2
  have eu : e u = 1 := by
    have := epair 1 h1C
    rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul, ev, CharTwo.add_eq_zero] at this
    exact this
  have hce : cw C T = e := cw_eq_of_info uT iT he eT eu
  have hcount : ((univ.filter fun T : Finset Ω => T.card + 1 = s ∧ f (cw C T)).filter
      fun T' => cw C T' = cw C T) = fiber C s (cw C T) := by
    ext K
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k1, _⟩, k3⟩; exact ⟨k1, k3⟩
    · rintro ⟨k1, k2⟩; exact ⟨⟨k1, by rw [k2]; exact hfT⟩, k2⟩
  rw [hcount, card_fiber_eq hC.finrank (cw_mem C T) cu]
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  obtain ⟨d, hd, d1, d2⟩ := iT.exists_word (Finset.mem_insert_of_mem ht₁)
  have du : d u = 0 := d2 u (Finset.mem_insert_self _ _) fun k => uT (k ▸ ht₁)
  have dv : d v = 0 := by
    have := epair d hd
    rwa [du, zero_mul, zero_add, ev, mul_one] at this
  have dt : d t₂ = 0 := d2 t₂ (Finset.mem_insert_of_mem ht₂) hne.symm
  have hA : ∀ x, x ∉ insert u (zeros (cw C T)) → x = v := fun x hx => by
    by_contra k
    simp only [Finset.mem_insert, not_or, mem_zeros] at hx
    exact hx.2 (by rw [hce]; exact eout x hx.1 k)
  refine four_dvd_card_info hC.orth (C.add_mem h1C he) hd (fun x hx => ?_) (fun x hx => ?_)
    (fun k => ?_) (fun k => ?_) (fun k => ?_)
  · rw [hA x hx, Pi.add_apply, ev]; rfl
  · rw [hA x hx, dv]
  · have := congrFun k t₁
    rw [Pi.add_apply, eT t₁ ht₁] at this
    exact absurd this (show ¬ (1 + 0 : ZMod 2) = 0 by decide)
  · rw [k] at d1; exact zero_ne_one d1
  · have := congrFun k t₂
    rw [Pi.add_apply, eT t₂ ht₂, dt] at this
    exact absurd this (show ¬ (1 + 0 : ZMod 2) = 0 by decide)

/-- The condition `thetaCond` holds for an even number of sets. -/
lemma even_card_thetaCond {V : Type*} [Fintype V] [DecidableEq V] {D : Code (Option V)}
    (hD : SelfDual D s) (hs6 : 6 ≤ s) (hs : Even s) {u v a b : V} (hub : u ≠ b) (hva : v ≠ a)
    (hab : a ≠ b) [DecidablePred fun J => thetaCond u v b (cw D (insert (some a) J))
      (cw D (insert none J))] :
    Even ((pairSets D s (some a) none).filter fun J =>
      thetaCond u v b (cw D (insert (some a) J)) (cw D (insert none J))).card := by
  have h1 := even_card_path hD hs6 hs (a := some a) (b := some b) (u := some u) (v := some v)
    (w := none) (by simpa using hva.symm) (by simpa using hub.symm) (by simpa using hab) (by simp)
    (by simp) (by simp) (by simp)
  convert h1 using 2
  ext J
  rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_inter, pairSets₂, Finset.mem_inter]
  by_cases hJ : J ∈ pairSets D s (some a) none
  · have w1 := (words_eq_br hD hJ (some v)).1
    have w2 := (words_eq_br hD hJ (some b)).2
    have w3 := bracket_eq_br (by simp) hJ (x := some b) (y := some u) (by simpa using hub.symm)
    rw [thetaCond, w3, w1, w2, br_comm J none, br_eq_one_iff, br_eq_one_iff, br_eq_one_iff]
    tauto
  · tauto

end Codes

/-! ### Matrices -/

section Matrices

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V (ZMod 2)}

open Classical in
/-- The order is `2 · rank M`, and `rank M ≥ 6` is even: the number of nonzero terms of the
minor-product identity is divisible by 4. -/
theorem four_dvd_card_terms_four (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) (hρ : 6 ≤ ρ) (heven : Even ρ) {u v : V} (huv : u ≠ v) :
    4 ∣ (univ.filter fun I : Finset V => v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0).card := by
  have hD := selfDual_rowC hM h2 hr hK
  rw [← Finset.card_filter_add_card_filter_not (fun I : Finset V => I.card = ρ),
    Finset.filter_filter, Finset.filter_filter]
  by_cases hY : ∃ Y, Info (rowC M) Y ∧ u ∉ Y ∧ v ∉ Y
  · obtain ⟨Y, hIY, huY, hvY⟩ := hY
    obtain ⟨T, hTs, hT⟩ := exists_coeffForm hM hIY
    rw [card_terms_full hM h2 hr hK huv hT, card_terms_short hM h2 hr hK huv hT]
    convert four_dvd_card_XX_add_YY hD hρ heven huv hTs Y huY hvY using 3
    unfold YY
    congr
  · push Not at hY
    have hmeets : ∀ Y, Info (rowC M) Y → u ∈ Y ∨ v ∈ Y := fun Y h => by
      by_cases k : u ∈ Y
      · exact Or.inl k
      · exact Or.inr (hY Y h k)
    have hfull : (univ.filter fun I : Finset V => (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ∧
        I.card = ρ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro I - ⟨⟨hv, hd⟩, hc⟩
      obtain ⟨n1, hu, _⟩ := (term_iff huv hv).1 hd
      rcases hmeets I ((nons_iff_info hM (hc.trans hD.finrank.symm)
        (hc.trans hD.finrank.symm)).1 n1).1 with k | k
      · exact hu k
      · exact hv k
    rw [hfull, Finset.card_empty, zero_add]
    rcases (univ.filter fun I : Finset V => (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ∧
      ¬ I.card = ρ).eq_empty_or_nonempty with h | ⟨Y, hY⟩
    · rw [h]; exact dvd_zero 4
    obtain ⟨⟨hvY, hdY⟩, hcY⟩ := (Finset.mem_filter.1 hY).2
    have hcY := (card_of_term hr hK ⟨hvY, hdY⟩).resolve_left hcY
    obtain ⟨_, huY, n1⟩ := (term_iff huv hvY).1 hdY
    have c1 : (Yᶜ.erase v).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hvY), Finset.card_compl]; omega
    have c2 : (Yᶜ.erase u).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 huY), Finset.card_compl]; omega
    have hIY := ((nons_iff_info hM (c1.trans hD.finrank.symm) (c2.trans hD.finrank.symm)).1 n1).1
    obtain ⟨T, _, hT⟩ := exists_coeffForm hM hIY
    rw [card_terms_short hM h2 hr hK huv hT]
    exact four_dvd_card_words_of_meets hD (by omega) huv hmeets
      (fun c => c u = 1 ∧ c v = 1 ∧ coeffForm T (Yᶜ.erase v) c c = 1) fun c h => ⟨h.1, h.2.1⟩

/-- `Θ_M(a, b) = 0` if `M² = 0`, the order of `M` is `2 · rank M + 1`, and `rank M ≥ 5` is odd. -/
theorem theta_eq_zero_of_even (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ + 1) (hρ : 5 ≤ ρ) (hodd : Odd ρ) {u v a b : V} (hua : u ≠ a)
    (hub : u ≠ b) (hva : v ≠ a) (hab : a ≠ b) : theta M u v a b = 0 := by
  classical
  exact theta_eq_zero_of_even_card hM h2 hr hK hua hub hva hab
    (even_card_thetaCond (selfDual_extC (orth_rowC hM h2) hr hK) (by omega) hodd.add_one hub hva hab)

end Matrices

end Research.Projects.SymmetricHamiltonianPathsMod4
