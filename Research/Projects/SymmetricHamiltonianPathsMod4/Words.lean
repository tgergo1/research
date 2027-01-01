/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Code

/-!
# Self-dual codes and the words `c_T`

* `SelfDual C s`: `C` is self-orthogonal of dimension `s` and length `2 s`.
* `SelfDual.compl`: the complement of an information set is an information set (fact (F1) of the
  attempt record).
* `cw C T`: for `|T| = dim C - 1`, the word of `C` that vanishes on `T` if it is unique, and `0`
  otherwise (`c_T` in the attempt record).
* `four_dvd_card_fiber`, `even_card_fiber`: the numbers of sets `T` with the same word `c_T`
  (Remark 15.6 of the attempt record, in the cases that are used).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `C` is self-orthogonal of dimension `s` and length `2 s`. -/
structure SelfDual (C : Code Ω) (s : ℕ) : Prop where
  orth : Orth C
  finrank : Module.finrank (ZMod 2) C = s
  card : Fintype.card Ω = 2 * s

variable {C : Code Ω} {s : ℕ}

lemma SelfDual.compl (hC : SelfDual C s) {J : Finset Ω} (h : Info C J) : Info C Jᶜ := by
  refine ⟨by rw [Finset.card_compl, h.1, hC.card, hC.finrank]; omega, fun c hc h0 => ?_⟩
  refine h.2 c hc fun j hj => ?_
  obtain ⟨d, hd, hd1, hd2⟩ := h.exists_word hj
  have := hC.orth d hd c hc
  rw [dotProduct, Finset.sum_eq_single j, hd1, one_mul] at this
  · exact this
  · intro x _ hx
    by_cases hxJ : x ∈ J
    · rw [hd2 x hxJ hx, zero_mul]
    · rw [h0 x (Finset.mem_compl.2 hxJ), mul_zero]
  · intro k; exact absurd (Finset.mem_univ _) k

lemma SelfDual.compl_iff (hC : SelfDual C s) {J : Finset Ω} : Info C Jᶜ ↔ Info C J :=
  ⟨fun h => by have := hC.compl h; rwa [compl_compl] at this, hC.compl⟩

/-- `C` contains every vector orthogonal to it. -/
lemma SelfDual.mem_of_orth (hC : SelfDual C s) {J : Finset Ω} (h : Info C J) {x : Ω → ZMod 2}
    (hx : ∀ c ∈ C, c ⬝ᵥ x = 0) : x ∈ C := by
  obtain ⟨d, hd, h1⟩ := (hC.compl h).exists_eq x
  have : x = d := by
    funext j
    by_cases hj : j ∈ J
    · obtain ⟨e, he, he1, he2⟩ := h.exists_word hj
      have h2 : e ⬝ᵥ (x - d) = 0 := by rw [dotProduct_sub, hx e he, hC.orth e he d hd, sub_zero]
      rw [dotProduct, Finset.sum_eq_single j, he1, one_mul] at h2
      · exact sub_eq_zero.1 h2
      · intro y _ hy
        by_cases hyJ : y ∈ J
        · rw [he2 y hyJ hy, zero_mul]
        · rw [Pi.sub_apply, h1 y (Finset.mem_compl.2 hyJ), sub_self, mul_zero]
      · intro k; exact absurd (Finset.mem_univ _) k
    · exact (h1 j (Finset.mem_compl.2 hj)).symm
  rw [this]; exact hd

lemma dot_one_eq (c : Ω → ZMod 2) : c ⬝ᵥ 1 = c ⬝ᵥ c := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.one_apply]
  generalize c x = y
  revert y; decide

lemma SelfDual.one_mem (hC : SelfDual C s) {J : Finset Ω} (h : Info C J) : 1 ∈ C :=
  hC.mem_of_orth h fun c hc => by rw [dot_one_eq, hC.orth c hc c hc]

/-! ### The word `c_T` -/

open Classical in
/-- For `|T| = dim C - 1`: the word of `C` that vanishes on `T` if there is exactly one such nonzero
word, and `0` otherwise. Its value at `x` is `1` when `T ∪ {x}` is an information set. -/
noncomputable def cw (C : Code Ω) (T : Finset Ω) : Ω → ZMod 2 :=
  fun x => if x ∉ T ∧ Info C (insert x T) then 1 else 0

lemma cw_eq_one_iff {T : Finset Ω} {x : Ω} : cw C T x = 1 ↔ x ∉ T ∧ Info C (insert x T) := by
  unfold cw
  split_ifs with h
  · simpa using h
  · simpa using h

lemma cw_eq_of_info {T : Finset Ω} {x : Ω} (hx : x ∉ T) (h : Info C (insert x T))
    {c : Ω → ZMod 2} (hc : c ∈ C) (h0 : ∀ t ∈ T, c t = 0) (h1 : c x = 1) : cw C T = c := by
  have huniq : ∀ d ∈ C, (∀ t ∈ T, d t = 0) → d x = 0 → d = 0 := fun d hd h2 h3 =>
    h.2 d hd fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h3
      · exact h2 j hj
  funext y
  rcases z2_cases (c y) with hy | hy
  · rw [hy]
    apply z2_ne_one
    intro k
    have := (cw_eq_one_iff.1 k).2.2 c hc fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hy
      · exact h0 j hj
    rw [this] at h1; exact zero_ne_one h1
  · rw [hy, cw_eq_one_iff]
    have hyT : y ∉ T := fun k => by rw [h0 y k] at hy; exact zero_ne_one hy
    refine ⟨hyT, ?_, fun d hd h2 => ?_⟩
    · rw [Finset.card_insert_of_notMem hyT, ← h.1, Finset.card_insert_of_notMem hx]
    · have h3 : ∀ t ∈ T, d t = 0 := fun t ht => h2 t (Finset.mem_insert_of_mem ht)
      rcases z2_cases (d x) with k | k
      · exact huniq d hd h3 k
      · have h4 := huniq (d - c) (C.sub_mem hd hc)
          (fun t ht => by rw [Pi.sub_apply, h3 t ht, h0 t ht, sub_zero])
          (by rw [Pi.sub_apply, k, h1, sub_self])
        have h5 := congrFun h4 y
        rw [Pi.sub_apply, h2 y (Finset.mem_insert_self _ _), hy, Pi.zero_apply] at h5
        exact absurd h5 (by decide)

/-- If `T ∪ {x}` is an information set, then `c_T` is the word of `C` that vanishes on `T` and is
`1` at `x`. -/
lemma cw_spec {T : Finset Ω} {x : Ω} (hx : x ∉ T) (h : Info C (insert x T)) :
    cw C T ∈ C ∧ (∀ t ∈ T, cw C T t = 0) ∧ cw C T x = 1 := by
  obtain ⟨c, hc, h1, h2⟩ := h.exists_word (Finset.mem_insert_self x T)
  have h3 : ∀ t ∈ T, c t = 0 := fun t ht =>
    h2 t (Finset.mem_insert_of_mem ht) fun k => hx (k ▸ ht)
  rw [cw_eq_of_info hx h hc h3 h1]
  exact ⟨hc, h3, h1⟩

lemma cw_mem (C : Code Ω) (T : Finset Ω) : cw C T ∈ C := by
  by_cases h : ∃ x, cw C T x = 1
  · obtain ⟨x, hx⟩ := h
    obtain ⟨h1, h2⟩ := cw_eq_one_iff.1 hx
    exact (cw_spec h1 h2).1
  · push Not at h
    have : cw C T = 0 := funext fun x => z2_ne_one (h x)
    rw [this]; exact C.zero_mem

/-! ### The sets `T` with a given word -/

open Classical in
/-- The sets `T` of `s - 1` coordinates with `c_T = c`. -/
noncomputable def fiber (C : Code Ω) (s : ℕ) (c : Ω → ZMod 2) : Finset (Finset Ω) :=
  univ.filter fun T => T.card + 1 = s ∧ cw C T = c

/-- The zero set of a word. -/
def zeros (c : Ω → ZMod 2) : Finset Ω := univ.filter fun x => c x = 0

lemma mem_zeros {c : Ω → ZMod 2} {x : Ω} : x ∈ zeros c ↔ c x = 0 := by simp [zeros]

lemma mem_fiber_iff (hs : Module.finrank (ZMod 2) C = s) {c : Ω → ZMod 2} (hc : c ∈ C) {u : Ω}
    (hu : c u = 1) {T : Finset Ω} :
    T ∈ fiber C s c ↔ T ⊆ zeros c ∧ Info C (insert u T) := by
  unfold fiber
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    rw [← h2] at hu
    obtain ⟨h3, h4⟩ := cw_eq_one_iff.1 hu
    refine ⟨fun t ht => mem_zeros.2 ?_, h4⟩
    rw [← h2]; exact (cw_spec h3 h4).2.1 t ht
  · rintro ⟨h1, h2⟩
    have h3 : u ∉ T := fun k => by
      have := mem_zeros.1 (h1 k)
      rw [hu] at this; exact one_ne_zero this
    refine ⟨Finset.mem_univ _, ?_, cw_eq_of_info h3 h2 hc (fun t ht => mem_zeros.1 (h1 ht)) hu⟩
    rw [← Finset.card_insert_of_notMem h3, h2.1, hs]

open Classical in
lemma card_fiber_eq (hs : Module.finrank (ZMod 2) C = s) {c : Ω → ZMod 2} (hc : c ∈ C) {u : Ω}
    (hu : c u = 1) :
    (fiber C s c).card = ((insert u (zeros c)).powerset.filter fun T => Info C T).card := by
  have huZ : u ∉ zeros c := fun k => by
    rw [mem_zeros, hu] at k; exact one_ne_zero k
  have hc0 : c ≠ 0 := fun k => by rw [k] at hu; exact zero_ne_one hu
  refine Finset.card_bij (fun T _ => insert u T) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := (mem_fiber_iff hs hc hu).1 hT
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset_insert _ h1), h2⟩
  · intro T hT T' hT' h
    have h1 : u ∉ T := fun k => huZ (((mem_fiber_iff hs hc hu).1 hT).1 k)
    have h2 : u ∉ T' := fun k => huZ (((mem_fiber_iff hs hc hu).1 hT').1 k)
    rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h]
  · intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    have h1 := Finset.mem_powerset.1 h1
    have huT : u ∈ T := by
      by_contra k
      refine hc0 (h2.2 c hc fun j hj => ?_)
      rcases Finset.mem_insert.1 (h1 hj) with rfl | h
      · exact absurd hj k
      · exact mem_zeros.1 h
    refine ⟨T.erase u, (mem_fiber_iff hs hc hu).2 ⟨fun t ht => ?_, ?_⟩, Finset.insert_erase huT⟩
    · exact (Finset.mem_insert.1 (h1 (Finset.mem_of_mem_erase ht))).resolve_left
        (Finset.ne_of_mem_erase ht)
    · rwa [Finset.insert_erase huT]

/-- A word of `C` that vanishes on the complement of `insert u T` vanishes, if `insert u T` is an
information set. -/
lemma SelfDual.eq_zero_of_supp (hC : SelfDual C s) {J : Finset Ω} (h : Info C J)
    {d : Ω → ZMod 2} (hd : d ∈ C) (h0 : ∀ x, x ∉ J → d x = 0) : d = 0 :=
  (hC.compl h).2 d hd fun x hx => h0 x (Finset.mem_compl.1 hx)

lemma one_add_mem_supp {c : Ω → ZMod 2} {x : Ω} (h : x ∉ zeros c) : (1 + c) x = 0 := by
  have := z2_ne_zero fun k => h (mem_zeros.2 k)
  rw [Pi.add_apply, this]; rfl

lemma one_add_ne_zero (hs : 2 ≤ s) {c : Ω → ZMod 2} {T : Finset Ω}
    (hT : T ∈ fiber C s c) (hTz : T ⊆ zeros c) : 1 + c ≠ 0 := by
  intro h
  have h1 := (Finset.mem_filter.1 hT).2.1
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  have := congrFun h t
  rw [Pi.add_apply, mem_zeros.1 (hTz ht), Pi.one_apply, Pi.zero_apply] at this
  exact absurd this (by decide)

lemma even_card_fiber (hC : SelfDual C s) (hs : 2 ≤ s) {c : Ω → ZMod 2} (hc : c ∈ C) {u : Ω}
    (hu : c u = 1) : Even (fiber C s c).card := by
  classical
  rcases (fiber C s c).eq_empty_or_nonempty with h | ⟨T, hT⟩
  · rw [h]; exact even_two_mul 0
  obtain ⟨h1, h2⟩ := (mem_fiber_iff hC.finrank hc hu).1 hT
  rw [card_fiber_eq hC.finrank hc hu]
  exact even_card_info hC.orth (C.add_mem (hC.one_mem h2) hc)
    (fun x hx => one_add_mem_supp fun k => hx (Finset.mem_insert_of_mem k))
    (one_add_ne_zero hs hT h1)

/-- If `s` is odd or divisible by 4, the number of sets `T` with `c_T = c` is divisible by 4. -/
lemma four_dvd_card_fiber (hC : SelfDual C s) (hs : 2 ≤ s) (hs4 : Odd s ∨ 4 ∣ s)
    {c : Ω → ZMod 2} (hc : c ∈ C) {u : Ω} (hu : c u = 1) : 4 ∣ (fiber C s c).card := by
  classical
  rcases (fiber C s c).eq_empty_or_nonempty with h | ⟨T, hT⟩
  · rw [h]; exact dvd_zero 4
  obtain ⟨h1, h2⟩ := (mem_fiber_iff hC.finrank hc hu).1 hT
  have huZ : u ∉ zeros c := fun k => by
    rw [mem_zeros, hu] at k; exact one_ne_zero k
  have huT : u ∉ T := fun k => huZ (h1 k)
  have h1c : 1 + c ∈ C := C.add_mem (hC.one_mem h2) hc
  have h1c0 := one_add_ne_zero hs hT h1
  have hTcard := (Finset.mem_filter.1 hT).2.1
  by_cases hex : ∃ d ∈ C, d ≠ 0 ∧ d ≠ 1 + c ∧ ∀ x, x ∉ zeros c → d x = 0
  · obtain ⟨d, hd, hd0, hd1, hd2⟩ := hex
    rw [card_fiber_eq hC.finrank hc hu]
    exact four_dvd_card_info hC.orth h1c hd
      (fun x hx => one_add_mem_supp fun k => hx (Finset.mem_insert_of_mem k))
      (fun x hx => hd2 x fun k => hx (Finset.mem_insert_of_mem k)) h1c0 hd0 hd1.symm
  · push Not at hex
    obtain ⟨z, hz, hzT⟩ : ∃ z ∈ zeros c, z ∉ T := by
      by_contra k
      push Not at k
      refine h1c0 (hC.eq_zero_of_supp h2 h1c fun x hx => ?_)
      exact one_add_mem_supp fun k' => hx (Finset.mem_insert_of_mem (k x k'))
    have hzu : z ≠ u := fun k => huZ (k ▸ hz)
    have hZ : zeros c = insert z T := by
      refine Finset.Subset.antisymm (fun y hy => ?_)
        (Finset.insert_subset hz h1)
      by_contra hyT
      rw [Finset.mem_insert, not_or] at hyT
      have hzc : z ∈ (insert u T)ᶜ := by simp [hzu, hzT]
      obtain ⟨d, hd, hd1, hd2⟩ := (hC.compl h2).exists_word hzc
      have hdu : d u = 0 := by
        have := hC.orth d hd c hc
        rw [dotProduct, Finset.sum_eq_single u, hu, mul_one] at this
        · exact this
        · intro x _ hx
          by_cases hxT : x ∈ T
          · rw [mem_zeros.1 (h1 hxT), mul_zero]
          · by_cases hxz : x = z
            · rw [hxz, mem_zeros.1 hz, mul_zero]
            · rw [hd2 x (by simp [hx, hxT]) hxz, zero_mul]
        · intro k; exact absurd (Finset.mem_univ _) k
      obtain ⟨x, hx1, hx2⟩ := hex d hd (fun k => by rw [k] at hd1; exact zero_ne_one hd1)
        (fun k => by
          have h3 := congrFun k y
          have hyu : y ≠ u := fun k => huZ (k ▸ hy)
          rw [hd2 y (by simp [hyu, hyT.2]) hyT.1, Pi.add_apply, mem_zeros.1 hy, Pi.one_apply] at h3
          exact absurd h3 (by decide))
      apply hx2
      by_cases hxu : x = u
      · rw [hxu, hdu]
      · exact hd2 x (by simp only [Finset.mem_compl, Finset.mem_insert, not_or]
                        exact ⟨hxu, fun k => hx1 (h1 k)⟩) fun k => hx1 (k ▸ hz)
    have hZcard : (zeros c).card = s := by
      rw [hZ, Finset.card_insert_of_notMem hzT, hTcard]
    rcases hs4 with hs4 | hs4
    · exfalso
      have h3 : ((univ.filter fun x => ¬ c x = 0).card : ZMod 2) = 0 := by
        have h0 : ∀ y : ZMod 2, (if ¬ y = 0 then (1 : ZMod 2) else 0) = y * y := by decide
        rw [← Finset.sum_boole]
        exact (Finset.sum_congr rfl fun x _ => h0 (c x)).trans (hC.orth c hc c hc)
      have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω))
        (fun x => c x = 0)
      rw [ZMod.natCast_eq_zero_iff] at h3
      rw [Finset.card_univ, hC.card] at h4
      have h5 : (univ.filter fun x => c x = 0).card = s := hZcard
      obtain ⟨k, hk⟩ := hs4
      omega
    · have h3 : ((insert u (zeros c)).powerset.filter fun T => Info C T) =
          (zeros c).image fun y => (insert u (zeros c)).erase y := by
        ext T'
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨k1, k2⟩
          have hc' : (insert u (zeros c)).card = T'.card + 1 := by
            rw [Finset.card_insert_of_notMem huZ, hZcard, k2.1, hC.finrank]
          obtain ⟨y, hy1, hy2⟩ := (Finset.exists_eq_insert_iff (s := T') (t := insert u (zeros c))).2
            ⟨k1, hc'.symm⟩
          refine ⟨y, ?_, by rw [← hy2, Finset.erase_insert hy1]⟩
          have hy3 : y ∈ insert u (zeros c) := hy2 ▸ Finset.mem_insert_self y T'
          refine (Finset.mem_insert.1 hy3).resolve_left fun hyu => ?_
          have hc0 : c ≠ 0 := fun k => by rw [k] at hu; exact zero_ne_one hu
          refine hc0 (k2.2 c hc fun j hj => mem_zeros.1 ?_)
          exact (Finset.mem_insert.1 (k1 hj)).resolve_left fun k => hy1 (by rw [hyu, ← k]; exact hj)
        · rintro ⟨y, hy, rfl⟩
          have hyi : y ∈ insert u (zeros c) := Finset.mem_insert_of_mem hy
          refine ⟨Finset.erase_subset _ _, ?_, fun d hd hd0 => ?_⟩
          · rw [Finset.card_erase_of_mem hyi, Finset.card_insert_of_notMem huZ, hZcard,
              hC.finrank]; rfl
          · have hdy : d y = 0 := by
              have := hC.orth d hd _ h1c
              rw [dotProduct, Finset.sum_eq_single y, Pi.add_apply, mem_zeros.1 hy] at this
              · simpa using this
              · intro x _ hx
                by_cases hxz : x ∈ zeros c
                · rw [hd0 x (Finset.mem_erase.2 ⟨hx, Finset.mem_insert_of_mem hxz⟩), zero_mul]
                · rw [one_add_mem_supp hxz, mul_zero]
              · intro k; exact absurd (Finset.mem_univ _) k
            refine h2.2 d hd fun j hj => ?_
            by_cases hjy : j = y
            · rw [hjy, hdy]
            · exact hd0 j (Finset.mem_erase.2 ⟨hjy, Finset.insert_subset_insert _ h1 hj⟩)
      rw [card_fiber_eq hC.finrank hc hu, h3, Finset.card_image_of_injOn, hZcard]
      · exact hs4
      · intro y hy y' hy' h
        by_contra hne
        have : y ∈ (insert u (zeros c)).erase y' :=
          Finset.mem_erase.2 ⟨hne, Finset.mem_insert_of_mem hy⟩
        have h' : (insert u (zeros c)).erase y = (insert u (zeros c)).erase y' := h
        rw [← h'] at this
        exact Finset.notMem_erase _ _ this

end Research.Projects.SymmetricHamiltonianPathsMod4
