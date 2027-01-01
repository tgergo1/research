/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Words

/-!
# Symmetric forms on a self-dual code

For a self-dual code `C` of length `2 s`, two coordinates `u ≠ v` and a function `β` of two words,
`XX C s u v β` is the set of the sets `J` of `s - 2` coordinates such that `J ∪ {u, v}` is an
information set and `β(c_{J ∪ u}, c_{J ∪ v}) = 1` (the set `X_ρ(β)` of section 15 of the attempt
record).

* `even_card_pairSets_filter`: for odd `s`, any condition on the two words holds for an even number
  of sets `J` (Step 2 of the proof of Theorem 15.8).
* `info_iff_bracket`: the three-term relation (P3), in the form in which it is used.
* `even_card_compl`, `four_dvd_card_compl`: Lemma 15.7 (c). The proof differs from the one in the
  attempt record: the parity of the number of sets that avoid a given coordinate follows from the
  Cauchy–Binet formula modulo 2, without an expansion over the integers.
* `even_card_XX`, `four_dvd_card_XX`: for a symmetric bilinear form given by its coefficients on
  coordinates other than `u`, `v`, the number `|X_ρ|` is even if `s ≥ 3`, and divisible by 4 if
  `s ≥ 5` is odd (Theorem 15.8).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {C : Code Ω} {s : ℕ} {u v : Ω}

open Classical in
/-- The sets `J` of `s - 2` coordinates such that `J ∪ {u, v}` is an information set. -/
noncomputable def pairSets (C : Code Ω) (s : ℕ) (u v : Ω) : Finset (Finset Ω) :=
  univ.filter fun J => u ∉ J ∧ v ∉ J ∧ J.card + 2 = s ∧ Info C (insert v (insert u J))

lemma mem_pairSets {J : Finset Ω} : J ∈ pairSets C s u v ↔
    u ∉ J ∧ v ∉ J ∧ J.card + 2 = s ∧ Info C (insert v (insert u J)) := by
  simp [pairSets]

/-- The two words that belong to an element of `pairSets`. -/
lemma pair_words (huv : u ≠ v) {J : Finset Ω} (h : J ∈ pairSets C s u v) :
    (cw C (insert u J) u = 0 ∧ cw C (insert u J) v = 1 ∧ ∀ j ∈ J, cw C (insert u J) j = 0) ∧
    (cw C (insert v J) u = 1 ∧ cw C (insert v J) v = 0 ∧ ∀ j ∈ J, cw C (insert v J) j = 0) := by
  obtain ⟨h1, h2, _, h4⟩ := mem_pairSets.1 h
  have k1 := cw_spec (by simp [h2, huv.symm] : v ∉ insert u J) h4
  have k2 := cw_spec (by simp [h1, huv] : u ∉ insert v J) (by rwa [Finset.insert_comm])
  exact ⟨⟨k1.2.1 u (Finset.mem_insert_self _ _), k1.2.2,
    fun j hj => k1.2.1 j (Finset.mem_insert_of_mem hj)⟩, k2.2.2,
    k2.2.1 v (Finset.mem_insert_self _ _), fun j hj => k2.2.1 j (Finset.mem_insert_of_mem hj)⟩

open Classical in
lemma even_card_pair_fiber (hC : SelfDual C s) (hs : Odd s) (huv : u ≠ v)
    (c c' : Ω → ZMod 2) :
    Even ((pairSets C s u v).filter fun J =>
      cw C (insert u J) = c ∧ cw C (insert v J) = c').card := by
  rcases ((pairSets C s u v).filter fun J =>
      cw C (insert u J) = c ∧ cw C (insert v J) = c').eq_empty_or_nonempty with h | ⟨J, hJ⟩
  · rw [h]; exact even_two_mul 0
  obtain ⟨hJ1, hc1, hc2⟩ := Finset.mem_filter.1 hJ
  have hc : c ∈ C := hc1 ▸ cw_mem C _
  have hc' : c' ∈ C := hc2 ▸ cw_mem C _
  obtain ⟨⟨cu, cv, cJ⟩, cu', cv', cJ'⟩ := pair_words huv hJ1
  rw [hc1] at cu cv cJ
  rw [hc2] at cu' cv' cJ'
  obtain ⟨huJ, hvJ, hJcard, hJinfo⟩ := mem_pairSets.1 hJ1
  let Z : Finset Ω := univ.filter fun x => c x = 0 ∧ c' x = 0
  have hZ : ∀ x, x ∈ Z ↔ c x = 0 ∧ c' x = 0 := fun x => by simp [Z]
  have huZ : u ∉ Z := fun k => by rw [hZ, cu'] at k; exact one_ne_zero k.2
  have hvZ : v ∉ Z := fun k => by rw [hZ, cv] at k; exact one_ne_zero k.1
  have hJZ : J ⊆ Z := fun j hj => (hZ j).2 ⟨cJ j hj, cJ' j hj⟩
  have hcount : ((pairSets C s u v).filter fun J =>
      cw C (insert u J) = c ∧ cw C (insert v J) = c').card =
      ((insert v (insert u Z)).powerset.filter fun T => Info C T).card := by
    refine Finset.card_bij (fun T _ => insert v (insert u T)) ?_ ?_ ?_
    · intro T hT
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hT
      obtain ⟨⟨_, _, k1⟩, _, _, k2⟩ := pair_words huv h1
      rw [h2] at k1
      rw [h3] at k2
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, (mem_pairSets.1 h1).2.2.2⟩
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _
        fun j hj => (hZ j).2 ⟨k1 j hj, k2 j hj⟩)
    · intro T hT T' hT' h
      obtain ⟨h1, h2, _⟩ := mem_pairSets.1 (Finset.mem_filter.1 hT).1
      obtain ⟨h1', h2', _⟩ := mem_pairSets.1 (Finset.mem_filter.1 hT').1
      have e1 : v ∉ insert u T := by simp [h2, huv.symm]
      have e2 : v ∉ insert u T' := by simp [h2', huv.symm]
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h1', ← Finset.erase_insert e1,
        ← Finset.erase_insert e2, h]
    · intro T hT
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
      have h1 := Finset.mem_powerset.1 h1
      have hmem : ∀ x ∈ T, x = v ∨ x = u ∨ x ∈ Z := fun x hx => by
        simpa only [Finset.mem_insert] using h1 hx
      have hvT : v ∈ T := by
        by_contra k
        have : c = 0 := h2.2 c hc fun j hj => by
          rcases hmem j hj with rfl | rfl | h
          · exact absurd hj k
          · exact cu
          · exact ((hZ j).1 h).1
        rw [this] at cv; exact zero_ne_one cv
      have huT : u ∈ T := by
        by_contra k
        have : c' = 0 := h2.2 c' hc' fun j hj => by
          rcases hmem j hj with rfl | rfl | h
          · exact cv'
          · exact absurd hj k
          · exact ((hZ j).1 h).2
        rw [this] at cu'; exact zero_ne_one cu'
      have e : insert v (insert u ((T.erase v).erase u)) = T := by
        rw [Finset.insert_erase (Finset.mem_erase.2 ⟨huv, huT⟩), Finset.insert_erase hvT]
      have hsub : ∀ j ∈ (T.erase v).erase u, j ∈ Z := by
        intro j hj
        obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hj
        obtain ⟨k2, k3⟩ := Finset.mem_erase.1 k2
        exact ((hmem j k3).resolve_left k2).resolve_left k1
      have n1 : u ∉ (T.erase v).erase u := Finset.notMem_erase _ _
      have n2 : v ∉ (T.erase v).erase u := fun k =>
        Finset.notMem_erase v T (Finset.mem_of_mem_erase k)
      have n3 : v ∉ insert u ((T.erase v).erase u) := by simp [huv.symm]
      have n4 : u ∉ insert v ((T.erase v).erase u) := by simp [huv]
      refine ⟨(T.erase v).erase u, Finset.mem_filter.2 ⟨mem_pairSets.2 ⟨n1, n2, ?_, ?_⟩,
        ?_, ?_⟩, e⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv, huT⟩),
          Finset.card_erase_of_mem hvT, h2.1, hC.finrank]
        omega
      · rw [e]; exact h2
      · refine cw_eq_of_info n3 (by rw [e]; exact h2) hc (fun t ht => ?_) cv
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact cu
        · exact ((hZ t).1 (hsub t ht)).1
      · refine cw_eq_of_info n4 (by rw [Finset.insert_comm, e]; exact h2) hc' (fun t ht => ?_) cu'
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact cv'
        · exact ((hZ t).1 (hsub t ht)).2
  rw [hcount]
  -- a coordinate of `Z` outside `J`
  have hZeven : ((Z.card : ℕ) : ZMod 2) = 0 := by
    have h0 : ∀ a b : ZMod 2, (if a = 0 ∧ b = 0 then (1 : ZMod 2) else 0) =
        1 + a * 1 + b * 1 + a * b := by decide
    have h1 : ((Z.card : ℕ) : ZMod 2) = ∑ x, (1 + c x * 1 + c' x * 1 + c x * c' x) := by
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun x _ => h0 (c x) (c' x)
    have h2 : ∑ x, c x * 1 = 0 := (dot_one_eq c).trans (hC.orth c hc c hc)
    have h3 : ∑ x, c' x * 1 = 0 := (dot_one_eq c').trans (hC.orth c' hc' c' hc')
    have h4 : ∑ x, c x * c' x = 0 := hC.orth c hc c' hc'
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3, h4,
      Finset.sum_const, Finset.card_univ, hC.card, nsmul_eq_mul, Nat.cast_mul]
    have : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [this]; simp
  rw [ZMod.natCast_eq_zero_iff] at hZeven
  obtain ⟨z, hz, hzJ⟩ : ∃ z ∈ Z, z ∉ J := by
    by_contra k
    push Not at k
    have : Z = J := Finset.Subset.antisymm k hJZ
    rw [this] at hZeven
    obtain ⟨m, hm⟩ := hs
    omega
  have hzu : z ≠ u := fun k => huZ (k ▸ hz)
  have hzv : z ≠ v := fun k => hvZ (k ▸ hz)
  obtain ⟨d, hd, hd1, hd2⟩ := (hC.compl hJinfo).exists_word (z := z) (by simp [hzu, hzv, hzJ])
  have hd3 : ∀ x, x ∉ J → x ≠ u → x ≠ v → x ≠ z → d x = 0 := fun x k1 k2 k3 k4 =>
    hd2 x (by simp [k1, k2, k3]) k4
  have hdv : d v = 0 := by
    have := hC.orth d hd c hc
    rw [dotProduct, Finset.sum_eq_single v, cv, mul_one] at this
    · exact this
    · intro x _ hx
      by_cases k1 : x ∈ J
      · rw [cJ x k1, mul_zero]
      by_cases k2 : x = u
      · rw [k2, cu, mul_zero]
      by_cases k3 : x = z
      · rw [k3, ((hZ z).1 hz).1, mul_zero]
      rw [hd3 x k1 k2 hx k3, zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  have hdu : d u = 0 := by
    have := hC.orth d hd c' hc'
    rw [dotProduct, Finset.sum_eq_single u, cu', mul_one] at this
    · exact this
    · intro x _ hx
      by_cases k1 : x ∈ J
      · rw [cJ' x k1, mul_zero]
      by_cases k2 : x = v
      · rw [k2, cv', mul_zero]
      by_cases k3 : x = z
      · rw [k3, ((hZ z).1 hz).2, mul_zero]
      rw [hd3 x k1 hx k2 k3, zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  refine even_card_info hC.orth hd (fun x hx => ?_)
    (fun k => by rw [k] at hd1; exact zero_ne_one hd1)
  simp only [Finset.mem_insert, not_or] at hx
  exact hd3 x (fun k => hx.2.2 (hJZ k)) hx.2.1 hx.1 (fun k => hx.2.2 (k ▸ hz))

open Classical in
/-- For odd `s`, any condition on the two words `c_{J ∪ u}`, `c_{J ∪ v}` holds for an even number of
elements `J` of `pairSets C s u v`. -/
lemma even_card_pairSets_filter (hC : SelfDual C s) (hs : Odd s) (huv : u ≠ v)
    (f : (Ω → ZMod 2) → (Ω → ZMod 2) → Prop) :
    Even ((pairSets C s u v).filter fun J =>
      f (cw C (insert u J)) (cw C (insert v J))).card := by
  rw [Finset.card_eq_sum_card_image (fun J => (cw C (insert u J), cw C (insert v J)))]
  refine Finset.even_sum _ fun p hp => ?_
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hp
  have hf := (Finset.mem_filter.1 hJ).2
  convert even_card_pair_fiber hC hs huv (cw C (insert u J)) (cw C (insert v J)) using 2
  ext K
  simp only [Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by rw [h2, h3]; exact hf⟩, h2, h3⟩

/-- The three-term relation: for `J` in `pairSets C s u v` and `x ≠ y` outside `J`, the set
`J ∪ {x, y}` is an information set if and only if the two words, restricted to `{x, y}`, are
linearly independent. -/
lemma info_iff_bracket (huv : u ≠ v) {J : Finset Ω} (hJ : J ∈ pairSets C s u v) {x y : Ω}
    (hx : x ∉ J) (hy : y ∉ J) (hxy : x ≠ y) :
    Info C (insert x (insert y J)) ↔ cw C (insert u J) x * cw C (insert v J) y +
      cw C (insert u J) y * cw C (insert v J) x = 1 := by
  obtain ⟨⟨cu, cv, cJ⟩, cu', cv', cJ'⟩ := pair_words huv hJ
  have hr := cw_mem C (insert u J)
  have hr' := cw_mem C (insert v J)
  generalize cw C (insert u J) = r at *
  generalize cw C (insert v J) = r' at *
  obtain ⟨h1, h2, h3, h4⟩ := mem_pairSets.1 hJ
  constructor
  · intro h
    have key : ∀ d ∈ C, (∀ j ∈ J, d j = 0) → d x = 0 → d y = 0 → d = 0 := fun d hd k1 k2 k3 =>
      h.2 d hd fun j hj => by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact k2
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact k3
        · exact k1 j hj
    have n1 : ¬ (r x = 0 ∧ r y = 0) := fun k => by
      have := key r hr cJ k.1 k.2
      rw [this] at cv; exact zero_ne_one cv
    have n2 : ¬ (r' x = 0 ∧ r' y = 0) := fun k => by
      have := key r' hr' cJ' k.1 k.2
      rw [this] at cu'; exact zero_ne_one cu'
    have n3 : ¬ (r x + r' x = 0 ∧ r y + r' y = 0) := fun k => by
      have := congrFun (key (r + r') (C.add_mem hr hr')
        (fun j hj => by rw [Pi.add_apply, cJ j hj, cJ' j hj, add_zero]) k.1 k.2) u
      rw [Pi.add_apply, cu, cu', Pi.zero_apply] at this
      exact absurd this (by decide)
    revert n1 n2 n3
    generalize r x = a
    generalize r y = b
    generalize r' x = a'
    generalize r' y = b'
    revert a b a' b'; decide
  · intro h
    refine ⟨?_, fun d hd k => ?_⟩
    · rw [← h4.1, Finset.card_insert_of_notMem (by simp [hx, hxy] : x ∉ insert y J),
        Finset.card_insert_of_notMem hy,
        Finset.card_insert_of_notMem (by simp [h2, huv.symm] : v ∉ insert u J),
        Finset.card_insert_of_notMem h1]
    · have hdJ : ∀ j ∈ J, d j = 0 := fun j hj =>
        k j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
      have hdx : d x = 0 := k x (Finset.mem_insert_self _ _)
      have hdy : d y = 0 := k y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h5 : d - (d v • r + d u • r') = 0 := by
        refine h4.2 _ (C.sub_mem hd (C.add_mem (C.smul_mem _ hr) (C.smul_mem _ hr')))
          fun j hj => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [cv, cv']; ring
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [cu, cu']; ring
        · rw [hdJ j hj, cJ j hj, cJ' j hj]; ring
      have h6 := sub_eq_zero.1 h5
      have ex := congrFun h6 x
      have ey := congrFun h6 y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ex ey
      rw [hdx] at ex
      rw [hdy] at ey
      have : d v = 0 ∧ d u = 0 := by
        revert h ex ey
        generalize r x = a
        generalize r y = b
        generalize r' x = a'
        generalize r' y = b'
        generalize d v = α
        generalize d u = β
        revert a b a' b' α β; decide
      rw [h6, this.1, this.2, zero_smul, zero_smul, add_zero]

/-! ### Complementary information sets -/

/-- The words of `C` that vanish at `u` and `v`. -/
def sub2 (C : Code Ω) (u v : Ω) : Code Ω where
  carrier := {c | c ∈ C ∧ c u = 0 ∧ c v = 0}
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
    ⟨C.add_mem h1 k1, by rw [Pi.add_apply, h2, k2, add_zero], by rw [Pi.add_apply, h3, k3, add_zero]⟩
  zero_mem' := ⟨C.zero_mem, rfl, rfl⟩
  smul_mem' := fun a _ ⟨h1, h2, h3⟩ =>
    ⟨C.smul_mem a h1, by rw [Pi.smul_apply, h2, smul_zero], by rw [Pi.smul_apply, h3, smul_zero]⟩

lemma mem_sub2 {c : Ω → ZMod 2} : c ∈ sub2 C u v ↔ c ∈ C ∧ c u = 0 ∧ c v = 0 := Iff.rfl

lemma finrank_sub2 {J : Finset Ω} (h : J ∈ pairSets C s u v) :
    Module.finrank (ZMod 2) (sub2 C u v) = J.card := by
  obtain ⟨h1, h2, _, h4⟩ := mem_pairSets.1 h
  let r : sub2 C u v →ₗ[ZMod 2] (J → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : J => j.1)) ∘ₗ (sub2 C u v).subtype
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    refine Subtype.ext (h4.2 c.1 c.2.1 fun j hj => ?_)
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact c.2.2.2
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact c.2.2.1
    · exact congrFun hc ⟨j, hj⟩
  have hsurj : Function.Surjective r := by
    intro f
    obtain ⟨c, hc, h5⟩ := h4.exists_eq fun x => if hx : x ∈ J then f ⟨x, hx⟩ else 0
    refine ⟨⟨c, hc, ?_, ?_⟩, funext fun j => ?_⟩
    · rw [h5 u (by simp), dite_eq_right h1]
    · rw [h5 v (by simp), dite_eq_right h2]
    · have := h5 j.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem j.2))
      rw [dite_eq_left j.2] at this
      exact this
  rw [(LinearEquiv.ofBijective r ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

lemma mem_pairSets_iff_sub2 (hC : Module.finrank (ZMod 2) C = s)
    (huv : u ≠ v) (hr : Module.finrank (ZMod 2) (sub2 C u v) + 2 = s)
    {J : Finset Ω} (h1 : u ∉ J) (h2 : v ∉ J) :
    J ∈ pairSets C s u v ↔ Info (sub2 C u v) J := by
  rw [mem_pairSets]
  constructor
  · rintro ⟨_, _, h3, h4⟩
    refine ⟨by omega, fun c hc h0 => h4.2 c hc.1 fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hc.2.2
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hc.2.1
    · exact h0 j hj
  · intro h
    have h3 : J.card + 2 = s := by rw [h.1, hr]
    refine ⟨h1, h2, h3, ?_, fun c hc h0 => h.2 c ⟨hc, h0 u (by simp), h0 v (by simp)⟩
      fun j hj => h0 j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))⟩
    rw [Finset.card_insert_of_notMem (by simp [h2, huv.symm]), Finset.card_insert_of_notMem h1, hC,
      ← h3]

/-- The sets `J` that are in `pairSets` for `{u, v}` and for `{p, q}`. -/
noncomputable def pairSets₂ (C : Code Ω) (s : ℕ) (u v p q : Ω) : Finset (Finset Ω) :=
  pairSets C s u v ∩ pairSets C s p q

/-- The complement of `J` in the set of the coordinates other than `u`, `v`, `p`, `q`. -/
def compl4 (u v p q : Ω) (J : Finset Ω) : Finset Ω :=
  (insert u (insert v (insert p (insert q J))))ᶜ

lemma mem_compl4 {p q x : Ω} {J : Finset Ω} :
    x ∈ compl4 u v p q J ↔ x ≠ u ∧ x ≠ v ∧ x ≠ p ∧ x ≠ q ∧ x ∉ J := by
  simp [compl4]

lemma compl4_compl4 {p q : Ω} {J : Finset Ω} (hu : u ∉ J) (hv : v ∉ J) (hp : p ∉ J)
    (hq : q ∉ J) : compl4 u v p q (compl4 u v p q J) = J := by
  ext x
  simp only [mem_compl4]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    by_contra k
    exact h5 ⟨h1, h2, h3, h4, k⟩
  · intro h
    exact ⟨fun k => hu (k ▸ h), fun k => hv (k ▸ h), fun k => hp (k ▸ h), fun k => hq (k ▸ h),
      fun k => k.2.2.2.2 h⟩

lemma compl4_mem (hC : SelfDual C s) (huv : u ≠ v) {p q : Ω} (hpq : p ≠ q) (hup : u ≠ p)
    (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) {J : Finset Ω} (h : J ∈ pairSets₂ C s u v p q) :
    compl4 u v p q J ∈ pairSets₂ C s u v p q := by
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h
  obtain ⟨u1, v1, c1, i1⟩ := mem_pairSets.1 h1
  obtain ⟨p1, q1, _, i2⟩ := mem_pairSets.1 h2
  have e1 : insert v (insert u (compl4 u v p q J)) = (insert q (insert p J))ᶜ := by
    ext x
    simp only [Finset.mem_insert, mem_compl4, Finset.mem_compl]
    constructor
    · rintro (rfl | rfl | ⟨_, _, k3, k4, k5⟩)
      · simp [hvq, hvp, v1]
      · simp [huq, hup, u1]
      · simp [k3, k4, k5]
    · intro k
      push Not at k
      by_cases k1 : x = v
      · exact Or.inl k1
      by_cases k2 : x = u
      · exact Or.inr (Or.inl k2)
      exact Or.inr (Or.inr ⟨k2, k1, k.2.1, k.1, k.2.2⟩)
  have e2 : insert q (insert p (compl4 u v p q J)) = (insert v (insert u J))ᶜ := by
    ext x
    simp only [Finset.mem_insert, mem_compl4, Finset.mem_compl]
    constructor
    · rintro (rfl | rfl | ⟨k1, k2, _, _, k5⟩)
      · simp [hvq.symm, huq.symm, q1]
      · simp [hvp.symm, hup.symm, p1]
      · simp [k1, k2, k5]
    · intro k
      push Not at k
      by_cases k1 : x = q
      · exact Or.inl k1
      by_cases k2 : x = p
      · exact Or.inr (Or.inl k2)
      exact Or.inr (Or.inr ⟨k.2.1, k.1, k2, k1, k.2.2⟩)
  have nu : u ∉ compl4 u v p q J := by simp [mem_compl4]
  have nv : v ∉ compl4 u v p q J := by simp [mem_compl4]
  have np : p ∉ compl4 u v p q J := by simp [mem_compl4]
  have nq : q ∉ compl4 u v p q J := by simp [mem_compl4]
  have j1 : Info C (insert v (insert u (compl4 u v p q J))) := by rw [e1]; exact hC.compl i2
  have j2 : Info C (insert q (insert p (compl4 u v p q J))) := by rw [e2]; exact hC.compl i1
  have hc : (compl4 u v p q J).card + 2 = s := by
    have := j1.1
    rw [Finset.card_insert_of_notMem (by simp [nv, huv.symm]), Finset.card_insert_of_notMem nu,
      hC.finrank] at this
    omega
  exact Finset.mem_inter.2 ⟨mem_pairSets.2 ⟨nu, nv, hc, j1⟩, mem_pairSets.2 ⟨np, nq, hc, j2⟩⟩

/-- Lemma 15.7 (c) modulo 2. -/
lemma even_card_compl (hC : SelfDual C s) (hs : 3 ≤ s) (huv : u ≠ v) {p q : Ω} (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) :
    Even (pairSets₂ C s u v p q).card := by
  refine even_card_of_invol _ (compl4 u v p q)
    (fun J hJ => compl4_mem hC huv hpq hup huq hvp hvq hJ) (fun J hJ => ?_) (fun J hJ h => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hJ
    obtain ⟨u1, v1, _⟩ := mem_pairSets.1 h1
    obtain ⟨p1, q1, _⟩ := mem_pairSets.1 h2
    exact compl4_compl4 u1 v1 p1 q1
  · have h1 := (mem_pairSets.1 (Finset.mem_inter.1 hJ).1).2.2.1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
    have hx' := hx
    rw [← h] at hx'
    exact (mem_compl4.1 hx').2.2.2.2 hx

open Classical in
/-- The number of elements of `pairSets₂` that avoid a coordinate `e` is even for `s ≥ 4`. -/
lemma even_card_avoid (hC : SelfDual C s) (hs : 4 ≤ s) (huv : u ≠ v) {p q : Ω} (hpq : p ≠ q)
    (e : Ω) (heu : e ≠ u) (hev : e ≠ v) (hep : e ≠ p) (heq : e ≠ q) :
    Even ((pairSets₂ C s u v p q).filter fun J => e ∉ J).card := by
  rcases (pairSets₂ C s u v p q).eq_empty_or_nonempty with h | ⟨J₀, h₀⟩
  · rw [h]; exact even_two_mul 0
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h₀
  have c1 := (mem_pairSets.1 h1).2.2.1
  have r1 := finrank_sub2 h1
  have r2 := finrank_sub2 h2
  let A : Finset Ω := (insert e (insert u (insert v (insert p (insert q ∅)))))ᶜ
  have hA : ∀ x, x ∈ A ↔ x ≠ e ∧ x ≠ u ∧ x ≠ v ∧ x ≠ p ∧ x ≠ q := fun x => by simp [A]
  have hset : ((pairSets₂ C s u v p q).filter fun J => e ∉ J) =
      A.powerset.filter fun T => Info (sub2 C u v) T ∧ Info (sub2 C p q) T := by
    ext J
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, pairSets₂, Finset.mem_inter]
    constructor
    · rintro ⟨⟨k1, k2⟩, k3⟩
      obtain ⟨u1, v1, _⟩ := mem_pairSets.1 k1
      obtain ⟨p1, q1, _⟩ := mem_pairSets.1 k2
      refine ⟨fun x hx => (hA x).2 ⟨?_, ?_, ?_, ?_, ?_⟩,
        (mem_pairSets_iff_sub2 hC.finrank huv (by omega) u1 v1).1 k1,
        (mem_pairSets_iff_sub2 hC.finrank hpq (by omega) p1 q1).1 k2⟩ <;> rintro rfl <;>
        contradiction
    · rintro ⟨k1, k2, k3⟩
      have hn : ∀ x, x ∉ A → x ∉ J := fun x hx k => hx (k1 k)
      refine ⟨⟨(mem_pairSets_iff_sub2 hC.finrank huv (by omega) (hn u ?_) (hn v ?_)).2 k2,
        (mem_pairSets_iff_sub2 hC.finrank hpq (by omega) (hn p ?_) (hn q ?_)).2 k3⟩, hn e ?_⟩ <;>
        simp [hA]
  let b₁ := Module.finBasisOfFinrankEq (ZMod 2) (sub2 C u v) r1
  let b₂ := Module.finBasisOfFinrankEq (ZMod 2) (sub2 C p q) r2
  rw [hset, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, card_info_inter b₁ b₂ A]
  have hM : (Matrix.of fun i j => ∑ x ∈ A, (b₁ i).1 x * (b₂ j).1 x) =
      vecMulVec (fun i => (b₁ i).1 e) fun j => (b₂ j).1 e := by
    ext i j
    have hb₁ := (b₁ i).2
    have hb₂ := (b₂ j).2
    have h3 : ∑ x ∈ insert e A, (b₁ i).1 x * (b₂ j).1 x = 0 := by
      refine Eq.trans ?_ (hC.orth _ hb₁.1 _ hb₂.1)
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      rw [Finset.mem_insert, hA] at hx
      by_cases k1 : x = u
      · rw [k1, hb₁.2.1, zero_mul]
      by_cases k2 : x = v
      · rw [k2, hb₁.2.2, zero_mul]
      by_cases k3 : x = p
      · rw [k3, hb₂.2.1, mul_zero]
      by_cases k4 : x = q
      · rw [k4, hb₂.2.2, mul_zero]
      exact absurd (Classical.em (x = e)) (by tauto)
    rw [Finset.sum_insert (by simp [hA]), CharTwo.add_eq_zero] at h3
    exact h3.symm
  rw [hM]
  by_contra hne
  have h4 := Matrix.rank_of_det_ne_zero hne
  have h5 := Matrix.rank_vecMulVec_le (fun i => (b₁ i).1 e) fun j => (b₂ j).1 e
  rw [h4, Fintype.card_fin] at h5
  omega

/-- Lemma 15.7 (c) modulo 4. -/
lemma four_dvd_card_compl (hC : SelfDual C s) (hs : 4 ≤ s) (huv : u ≠ v) {p q : Ω} (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) :
    4 ∣ (pairSets₂ C s u v p q).card := by
  classical
  rcases (pairSets₂ C s u v p q).eq_empty_or_nonempty with h | ⟨J₀, h₀⟩
  · rw [h]; exact dvd_zero 4
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h₀
  obtain ⟨u1, v1, c1, _⟩ := mem_pairSets.1 h1
  obtain ⟨p1, q1, _⟩ := mem_pairSets.1 h2
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < J₀.card)
  have heu : e ≠ u := fun k => u1 (k ▸ he)
  have hev : e ≠ v := fun k => v1 (k ▸ he)
  have hep : e ≠ p := fun k => p1 (k ▸ he)
  have heq : e ≠ q := fun k => q1 (k ▸ he)
  obtain ⟨k, hk⟩ := even_card_avoid hC hs huv hpq e heu hev hep heq
  have hhalf : ((pairSets₂ C s u v p q).filter fun J => ¬ e ∉ J).card =
      ((pairSets₂ C s u v p q).filter fun J => e ∉ J).card := by
    have hinv : ∀ J ∈ pairSets₂ C s u v p q, compl4 u v p q (compl4 u v p q J) = J := by
      intro J hJ
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hJ
      obtain ⟨u1, v1, _⟩ := mem_pairSets.1 h1
      obtain ⟨p1, q1, _⟩ := mem_pairSets.1 h2
      exact compl4_compl4 u1 v1 p1 q1
    refine Finset.card_nbij' (compl4 u v p q) (compl4 u v p q) ?_ ?_
      (fun J hJ => hinv J (Finset.mem_filter.1 hJ).1)
      (fun J hJ => hinv J (Finset.mem_filter.1 hJ).1)
    · intro J hJ
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hJ
      refine Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨compl4_mem hC huv hpq hup huq hvp hvq k1, fun k => k2 (mem_compl4.1 k).2.2.2.2⟩)
    · intro J hJ
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hJ
      refine Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨compl4_mem hC huv hpq hup huq hvp hvq k1, fun k => k ?_⟩)
      exact mem_compl4.2 ⟨heu, hev, hep, heq, k2⟩
  have htot := Finset.card_filter_add_card_filter_not (s := pairSets₂ C s u v p q)
    (fun J => e ∉ J)
  exact ⟨k, by omega⟩

/-! ### The sets `X_ρ(β)` -/

/-- A function of two words with values in `F_2`. -/
abbrev WordForm (Ω : Type*) := (Ω → ZMod 2) → (Ω → ZMod 2) → ZMod 2

/-- The set `X_ρ(β)` of section 15 of the attempt record. -/
noncomputable def XX (C : Code Ω) (s : ℕ) (u v : Ω) (β : WordForm Ω) : Finset (Finset Ω) :=
  (pairSets C s u v).filter fun J => β (cw C (insert u J)) (cw C (insert v J)) = 1

lemma XX_add (β β' : WordForm Ω) :
    (XX C s u v (β + β')).card + 2 * ((pairSets C s u v).filter fun J =>
      β (cw C (insert u J)) (cw C (insert v J)) = 1 ∧
        β' (cw C (insert u J)) (cw C (insert v J)) = 1).card =
      (XX C s u v β).card + (XX C s u v β').card := by
  unfold XX
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  have key : ∀ a b : ZMod 2, ((if a + b = 1 then 1 else 0) + 2 * if a = 1 ∧ b = 1 then 1 else 0) =
      (if a = 1 then 1 else 0) + if b = 1 then 1 else 0 := by decide
  convert key (β (cw C (insert u J)) (cw C (insert v J)))
    (β' (cw C (insert u J)) (cw C (insert v J)))

/-- The form `σ_q`. -/
def sqForm (q : Ω) : WordForm Ω := fun c c' => c q * c' q

/-- The form `σ_pq`. -/
def crossForm (p q : Ω) : WordForm Ω := fun c c' => c p * c' q + c q * c' p

lemma card_XX_cross (huv : u ≠ v) {p q : Ω} (hpq : p ≠ q) :
    XX C s u v (crossForm p q) = pairSets₂ C s u v p q := by
  ext J
  rw [XX, Finset.mem_filter, pairSets₂, Finset.mem_inter]
  refine and_congr_right fun hJ => ?_
  obtain ⟨⟨_, _, c3⟩, _, _, c3'⟩ := pair_words huv hJ
  by_cases hp : p ∈ J
  · rw [crossForm, c3 p hp, c3' p hp, mem_pairSets]
    simp [hp]
  by_cases hq : q ∈ J
  · rw [crossForm, c3 q hq, c3' q hq, mem_pairSets]
    simp [hq]
  rw [crossForm, ← info_iff_bracket huv hJ hp hq hpq, mem_pairSets, Finset.insert_comm]
  exact ⟨fun h => ⟨hp, hq, (mem_pairSets.1 hJ).2.2.1, h⟩, fun h => h.2.2.2⟩

open Classical in
/-- The sets `X(σ_q)` correspond, by complements, to the sets `T` with
`c_T(q) = c_T(u) = c_T(v) = 1`. -/
lemma card_XX_sq (hC : SelfDual C s) (huv : u ≠ v) {q : Ω} (huq : u ≠ q) (hvq : v ≠ q) :
    (XX C s u v (sqForm q)).card = (univ.filter fun T : Finset Ω => T.card + 1 = s ∧
      cw C T u = 1 ∧ cw C T v = 1 ∧ cw C T q = 1).card := by
  let f : Finset Ω → Finset Ω := fun J => (insert q (insert v (insert u J)))ᶜ
  have hf : ∀ J x, x ∈ f J ↔ x ≠ q ∧ x ≠ v ∧ x ≠ u ∧ x ∉ J := fun J x => by simp [f]
  have hff : ∀ J, q ∉ J → v ∉ J → u ∉ J → f (f J) = J := by
    intro J h1 h2 h3
    ext x
    simp only [hf]
    constructor
    · rintro ⟨k1, k2, k3, k4⟩
      by_contra k
      exact k4 ⟨k1, k2, k3, k⟩
    · intro h
      exact ⟨fun k => h1 (k ▸ h), fun k => h2 (k ▸ h), fun k => h3 (k ▸ h), fun k => k.2.2.2 h⟩
  have e1 : ∀ J, q ∉ J → insert q (f J) = (insert v (insert u J))ᶜ := by
    intro J h
    ext x
    simp only [Finset.mem_insert, hf, Finset.mem_compl]
    by_cases k : x = q
    · subst k; simp [h, hvq.symm, huq.symm]
    · simp [k]
  have e2 : ∀ J, u ∉ J → insert u (f J) = (insert q (insert v J))ᶜ := by
    intro J h
    ext x
    simp only [Finset.mem_insert, hf, Finset.mem_compl]
    by_cases k : x = u
    · subst k; simp [h, huv, huq]
    · simp [k]
  have e3 : ∀ J, v ∉ J → insert v (f J) = (insert q (insert u J))ᶜ := by
    intro J h
    ext x
    simp only [Finset.mem_insert, hf, Finset.mem_compl]
    by_cases k : x = v
    · subst k; simp [h, huv.symm, hvq]
    · simp [k]
  have hXX : ∀ J, J ∈ XX C s u v (sqForm q) ↔ q ∉ J ∧ v ∉ J ∧ u ∉ J ∧ J.card + 2 = s ∧
      Info C (insert v (insert u J)) ∧ Info C (insert q (insert v J)) ∧
      Info C (insert q (insert u J)) := by
    intro J
    have h0 : ∀ a b : ZMod 2, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
    rw [XX, Finset.mem_filter, mem_pairSets, sqForm, h0, cw_eq_one_iff, cw_eq_one_iff]
    simp only [Finset.mem_insert, not_or]
    have n1 : ¬ q = u := huq.symm
    have n2 : ¬ q = v := hvq.symm
    tauto
  have hR : ∀ T : Finset Ω, (T.card + 1 = s ∧ cw C T u = 1 ∧ cw C T v = 1 ∧ cw C T q = 1) ↔
      q ∉ T ∧ v ∉ T ∧ u ∉ T ∧ T.card + 1 = s ∧ Info C (insert q T) ∧ Info C (insert u T) ∧
        Info C (insert v T) := by
    intro T
    rw [cw_eq_one_iff, cw_eq_one_iff, cw_eq_one_iff]
    tauto
  have nq : ∀ J, q ∉ f J := fun J => by simp [hf]
  have nv : ∀ J, v ∉ f J := fun J => by simp [hf]
  have nu : ∀ J, u ∉ f J := fun J => by simp [hf]
  have hcard : ∀ J, q ∉ J → v ∉ J → u ∉ J → (f J).card + (J.card + 3) = 2 * s := by
    intro J h1 h2 h3
    have h4 : (insert q (insert v (insert u J))).card = J.card + 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1, hvq.symm, huq.symm]),
        Finset.card_insert_of_notMem (by simp [h2, huv.symm]), Finset.card_insert_of_notMem h3]
    have h5 := Finset.card_add_card_compl (insert q (insert v (insert u J)))
    rw [h4, hC.card] at h5
    change J.card + 3 + (f J).card = 2 * s at h5
    omega
  refine Finset.card_nbij' f f ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (hXX J).1 hJ
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hR _).2
      ⟨nq J, nv J, nu J, ?_, ?_, ?_, ?_⟩⟩)
    · have := hcard J h1 h2 h3; omega
    · rw [e1 J h1]; exact hC.compl h5
    · rw [e2 J h3]; exact hC.compl h6
    · rw [e3 J h2]; exact hC.compl h7
  · intro T hT
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (hR T).1 (Finset.mem_filter.1 hT).2
    refine Finset.mem_coe.2 ((hXX _).2 ⟨nq T, nv T, nu T, ?_, ?_, ?_, ?_⟩)
    · have := hcard T h1 h2 h3; omega
    · have := e1 (f T) (nq T)
      rw [hff T h1 h2 h3] at this
      rw [← compl_compl (insert v (insert u (f T))), ← this]
      exact hC.compl h5
    · have := e2 (f T) (nu T)
      rw [hff T h1 h2 h3] at this
      rw [← compl_compl (insert q (insert v (f T))), ← this]
      exact hC.compl h6
    · have := e3 (f T) (nv T)
      rw [hff T h1 h2 h3] at this
      rw [← compl_compl (insert q (insert u (f T))), ← this]
      exact hC.compl h7
  · intro J hJ
    obtain ⟨h1, h2, h3, _⟩ := (hXX J).1 hJ
    exact hff J h1 h2 h3
  · intro T hT
    obtain ⟨h1, h2, h3, _⟩ := (hR T).1 (Finset.mem_filter.1 hT).2
    exact hff T h1 h2 h3

open Classical in
/-- Sets `T` selected by a property of the word `c_T` that forces `c_T(u) = 1`, modulo 4. -/
lemma four_dvd_card_words (hC : SelfDual C s) (hs : 2 ≤ s) (hs4 : Odd s ∨ 4 ∣ s)
    (f : (Ω → ZMod 2) → Prop) (hf : ∀ c, f c → c u = 1) :
    4 ∣ (univ.filter fun T : Finset Ω => T.card + 1 = s ∧ f (cw C T)).card := by
  rw [Finset.card_eq_sum_card_image (fun T => cw C T)]
  refine Finset.dvd_sum fun c hc => ?_
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hc
  have h1 := (Finset.mem_filter.1 hT).2.2
  convert four_dvd_card_fiber hC hs hs4 (cw_mem C T) (hf _ h1) using 2
  ext K
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k1, _⟩, k3⟩; exact ⟨k1, k3⟩
  · rintro ⟨k1, k2⟩; exact ⟨⟨k1, by rw [k2]; exact h1⟩, k2⟩

open Classical in
/-- Sets `T` selected by a property of the word `c_T` that forces `c_T(u) = 1`, modulo 2. -/
lemma even_card_words (hC : SelfDual C s) (hs : 2 ≤ s)
    (f : (Ω → ZMod 2) → Prop) (hf : ∀ c, f c → c u = 1) :
    Even (univ.filter fun T : Finset Ω => T.card + 1 = s ∧ f (cw C T)).card := by
  rw [Finset.card_eq_sum_card_image (fun T => cw C T)]
  refine Finset.even_sum _ fun c hc => ?_
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hc
  have h1 := (Finset.mem_filter.1 hT).2.2
  convert even_card_fiber hC hs (cw_mem C T) (hf _ h1) using 2
  ext K
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k1, _⟩, k3⟩; exact ⟨k1, k3⟩
  · rintro ⟨k1, k2⟩; exact ⟨⟨k1, by rw [k2]; exact h1⟩, k2⟩

/-- The symmetric form with coefficients `T p q`, `p, q ∈ Y`. -/
def coeffForm (T : Ω → Ω → ZMod 2) (Y : Finset Ω) : WordForm Ω :=
  fun c c' => ∑ p ∈ Y, ∑ q ∈ Y, T p q * (c p * c' q)

lemma coeffForm_induction (P : WordForm Ω → Prop) (h0 : P 0) (hadd : ∀ β β', P β → P β' → P (β + β'))
    (hsq : ∀ q, u ≠ q → v ≠ q → P (sqForm q))
    (hcr : ∀ p q, p ≠ q → u ≠ p → u ≠ q → v ≠ p → v ≠ q → P (crossForm p q))
    {T : Ω → Ω → ZMod 2} (hT : ∀ p q, T p q = T q p) (Y : Finset Ω) (hu : u ∉ Y) (hv : v ∉ Y) :
    P (coeffForm T Y) := by
  have hsmul : ∀ (t : ZMod 2) β, P β → P (t • β) := by
    intro t β hβ
    rcases z2_cases t with rfl | rfl
    · rw [zero_smul]; exact h0
    · rw [one_smul]; exact hβ
  induction Y using Finset.induction_on with
  | empty =>
    have : coeffForm T (∅ : Finset Ω) = 0 := by ext; simp [coeffForm]
    rw [this]; exact h0
  | insert q Y hq ih =>
    rw [Finset.mem_insert, not_or] at hu hv
    have h1 : P (∑ p ∈ Y, T p q • crossForm p q) := by
      refine Finset.sum_induction _ P hadd h0 fun p hp => hsmul _ _ (hcr p q ?_ ?_ hu.1 ?_ hv.1)
      · exact fun k => hq (k ▸ hp)
      · exact fun k => hu.2 (k ▸ hp)
      · exact fun k => hv.2 (k ▸ hp)
    have h2 : coeffForm T (insert q Y) =
        (coeffForm T Y + T q q • sqForm q) + ∑ p ∈ Y, T p q • crossForm p q := by
      funext c c'
      simp only [coeffForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sqForm,
        crossForm, Finset.sum_insert hq, Finset.sum_add_distrib, mul_add]
      have : ∑ x ∈ Y, T q x * (c q * c' x) = ∑ x ∈ Y, T x q * (c q * c' x) :=
        Finset.sum_congr rfl fun x _ => by rw [hT q x]
      rw [this]; ring
    rw [h2]
    exact hadd _ _ (hadd _ _ (ih hu.2 hv.2) (hsmul _ _ (hsq q hu.1 hv.1))) h1

lemma XX_zero : XX C s u v 0 = ∅ := by
  rw [XX, Finset.filter_eq_empty_iff]
  intro J _ h
  exact zero_ne_one h

/-- For `s ≥ 3`, the number of elements of `X_ρ` is even. -/
theorem even_card_XX (hC : SelfDual C s) (hs : 3 ≤ s) (huv : u ≠ v) {T : Ω → Ω → ZMod 2}
    (hT : ∀ p q, T p q = T q p) (Y : Finset Ω) (hu : u ∉ Y) (hv : v ∉ Y) :
    Even (XX C s u v (coeffForm T Y)).card := by
  refine coeffForm_induction (u := u) (v := v) (fun β => Even (XX C s u v β).card) ?_ ?_ ?_ ?_
    hT Y hu hv
  · rw [XX_zero]; exact even_two_mul 0
  · intro β β' h h'
    have h1 := XX_add (C := C) (s := s) (u := u) (v := v) β β'
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    rw [even_iff_two_dvd]
    omega
  · intro q h1 h2
    rw [card_XX_sq hC huv h1 h2]
    convert even_card_words hC (by omega) (fun c => c u = 1 ∧ c v = 1 ∧ c q = 1) fun c h => h.1
  · intro p q h1 h2 h3 h4 h5
    rw [card_XX_cross huv h1]
    exact even_card_compl hC hs huv h1 h2 h3 h4 h5

/-- **Theorem 15.8** for `X_ρ`: if `s ≥ 5` is odd, the number of elements of `X_ρ` is divisible by
4. -/
theorem four_dvd_card_XX (hC : SelfDual C s) (hs : 5 ≤ s) (hodd : Odd s) (huv : u ≠ v)
    {T : Ω → Ω → ZMod 2} (hT : ∀ p q, T p q = T q p) (Y : Finset Ω) (hu : u ∉ Y) (hv : v ∉ Y) :
    4 ∣ (XX C s u v (coeffForm T Y)).card := by
  refine coeffForm_induction (u := u) (v := v) (fun β => 4 ∣ (XX C s u v β).card) ?_ ?_ ?_ ?_
    hT Y hu hv
  · rw [XX_zero]; exact dvd_zero 4
  · intro β β' h h'
    have h1 := XX_add (C := C) (s := s) (u := u) (v := v) β β'
    obtain ⟨m, hm⟩ := even_card_pairSets_filter hC hodd huv fun c c' => β c c' = 1 ∧ β' c c' = 1
    have h2 : ((pairSets C s u v).filter fun J =>
        β (cw C (insert u J)) (cw C (insert v J)) = 1 ∧
          β' (cw C (insert u J)) (cw C (insert v J)) = 1).card = m + m := by
      rw [← hm]; congr
    omega
  · intro q h1 h2
    rw [card_XX_sq hC huv h1 h2]
    convert four_dvd_card_words hC (by omega) (Or.inl hodd)
      (fun c => c u = 1 ∧ c v = 1 ∧ c q = 1) fun c h => h.1
  · intro p q h1 h2 h3 h4 h5
    rw [card_XX_cross huv h1]
    exact four_dvd_card_compl hC (by omega) huv h1 h2 h3 h4 h5

end Research.Projects.SymmetricHamiltonianPathsMod4
