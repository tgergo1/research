/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.OddOrder

/-!
# The number of nonzero terms of the minor-product identity

Let `M` be a symmetric matrix over `F_2` with `M² = 0` and rank `ρ`. The number of the sets `I` with
`v ∉ I` for which both complementary minors are nonzero is divisible by 4

* if the order of `M` is `2 ρ` and `ρ ≥ 5` is odd (`four_dvd_card_terms_even`, Theorem 15.8 of the
  attempt record);
* if the order of `M` is `2 ρ + 1` and `ρ + 1` is divisible by 4 (`four_dvd_card_terms_odd`).

No automorphism is used here.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V (ZMod 2)}

lemma term_iff {u v : V} (huv : u ≠ v) {I : Finset V} (hv : v ∉ I) :
    (blk (twist M u v v v) I).det ≠ 0 ↔
      Nons M I I ∧ u ∉ I ∧ Nons M (Iᶜ.erase v) (Iᶜ.erase u) := by
  have h : ∀ S : Finset V, S.map (swap v v).toEmbedding = S := fun S => by
    ext x; rw [mem_map_swap, swap_self, Equiv.refl_apply]
  rw [det_blk_twist_iff hv huv huv, h, h]

/-- The terms with `|I| = rank M`. -/
lemma term_iff_full (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) {u v : V} (huv : u ≠ v) {T : V → V → ZMod 2} {Y : Finset V}
    (hT : ∀ x : V → ZMod 2, ∀ c ∈ rowC M, x ⬝ᵥ c = coeffForm T Y (M *ᵥ x) c) {I : Finset V}
    (hv : v ∉ I) (hu : u ∉ I) (hI : I.card = ρ) :
    (blk (twist M u v v v) I).det ≠ 0 ↔ Info (rowC M) Iᶜ ∧
      coeffForm T Y (cw (rowC M) (Iᶜ.erase v)) (cw (rowC M) (Iᶜ.erase u)) = 1 := by
  have hD := selfDual_rowC hM h2 hr hK
  rw [term_iff huv hv, nons_iff_info hM (hI.trans hD.finrank.symm) (hI.trans hD.finrank.symm),
    and_self, ← hD.compl_iff]
  refine and_congr_right fun h => ?_
  have hv' := Finset.mem_compl.2 hv
  have hu' := Finset.mem_compl.2 hu
  obtain ⟨c1, c2, c3⟩ := cw_spec (Finset.notMem_erase v Iᶜ) (by rwa [Finset.insert_erase hv'])
  obtain ⟨d1, d2, d3⟩ := cw_spec (Finset.notMem_erase u Iᶜ) (by rwa [Finset.insert_erase hu'])
  obtain ⟨y, hy⟩ := id c1
  rw [mulVecLin_apply] at hy
  rw [nons_iff_form hM h c1 c2 c3 d1 d2 d3 hy, hT y _ d1, hy]
  exact ⟨fun k => k.2, fun k => ⟨hu, k⟩⟩

/-- The terms with `|I| = rank M - 1`. -/
lemma term_iff_short (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) {u v : V} (huv : u ≠ v) {T : V → V → ZMod 2} {Y : Finset V}
    (hT : ∀ x : V → ZMod 2, ∀ c ∈ rowC M, x ⬝ᵥ c = coeffForm T Y (M *ᵥ x) c) {I : Finset V}
    (hI : I.card + 1 = ρ) :
    (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ↔ cw (rowC M) I u = 1 ∧ cw (rowC M) I v = 1 ∧
      coeffForm T Y (cw (rowC M) I) (cw (rowC M) I) = 1 := by
  have hD := selfDual_rowC hM h2 hr hK
  have key : v ∉ I → u ∉ I → (Nons M (Iᶜ.erase v) (Iᶜ.erase u) ↔
      Info (rowC M) (insert v I) ∧ Info (rowC M) (insert u I)) := by
    intro hv hu
    have c1 : (Iᶜ.erase v).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hv), Finset.card_compl]; omega
    have c2 : (Iᶜ.erase u).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hu), Finset.card_compl]; omega
    rw [nons_iff_info hM (c1.trans hD.finrank.symm) (c2.trans hD.finrank.symm),
      ← hD.compl_iff (J := Iᶜ.erase v), ← hD.compl_iff (J := Iᶜ.erase u), Finset.compl_erase,
      Finset.compl_erase, compl_compl]
  have key2 : u ∉ I → Info (rowC M) (insert u I) → (Nons M I I ↔
      coeffForm T Y (cw (rowC M) I) (cw (rowC M) I) = 1) := by
    intro hu h
    obtain ⟨c1, c2, c3⟩ := cw_spec hu h
    obtain ⟨y, hy⟩ := id c1
    rw [mulVecLin_apply] at hy
    have he := Finset.erase_insert hu
    have := nons_iff_form hM h (r := u) (t := u) c1 (by rwa [he]) c3 c1 (by rwa [he]) c3 hy
    rw [he] at this
    rw [this, hT y _ c1, hy]
  rw [cw_eq_one_iff, cw_eq_one_iff]
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨h1, hu, h3⟩ := (term_iff huv hv).1 h
    obtain ⟨k1, k2⟩ := (key hv hu).1 h3
    exact ⟨⟨hu, k2⟩, ⟨hv, k1⟩, (key2 hu k2).1 h1⟩
  · rintro ⟨⟨hu, k2⟩, ⟨hv, k1⟩, h1⟩
    exact ⟨hv, (term_iff huv hv).2 ⟨(key2 hu k2).2 h1, hu, (key hv hu).2 ⟨k1, k2⟩⟩⟩

open Classical in
/-- The terms with `|I| = rank M` correspond to the elements of `X_ρ`. -/
lemma card_terms_full (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) {u v : V} (huv : u ≠ v) {T : V → V → ZMod 2} {Y : Finset V}
    (hT : ∀ x : V → ZMod 2, ∀ c ∈ rowC M, x ⬝ᵥ c = coeffForm T Y (M *ᵥ x) c) :
    (univ.filter fun I : Finset V => (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ∧
      I.card = ρ).card = (XX (rowC M) ρ u v (coeffForm T Y)).card := by
  have hD := selfDual_rowC hM h2 hr hK
  let f : Finset V → Finset V := fun I => (Iᶜ.erase u).erase v
  let g : Finset V → Finset V := fun J => (insert v (insert u J))ᶜ
  have e1 : ∀ I, u ∉ I → v ∉ I → insert v (insert u (f I)) = Iᶜ := by
    intro I hu hv
    have hv' : v ∈ Iᶜ.erase u := Finset.mem_erase.2 ⟨huv.symm, Finset.mem_compl.2 hv⟩
    rw [Finset.insert_comm, Finset.insert_erase hv', Finset.insert_erase (Finset.mem_compl.2 hu)]
  have e2 : ∀ J, u ∉ J → v ∉ J → f (g J) = J := by
    intro J hu hv
    change ((insert v (insert u J))ᶜᶜ.erase u).erase v = J
    rw [compl_compl, Finset.insert_comm, Finset.erase_insert (by simp [hu, huv]),
      Finset.erase_insert hv]
  have e3 : ∀ J, u ∉ J → v ∉ J → (insert v (insert u J) : Finset V).erase v = insert u J ∧
      (insert v (insert u J) : Finset V).erase u = insert v J := by
    intro J hu hv
    refine ⟨Finset.erase_insert (by simp [hv, huv.symm]), ?_⟩
    rw [Finset.insert_comm, Finset.erase_insert (by simp [hu, huv])]
  have nf : ∀ I, u ∉ f I ∧ v ∉ f I := fun I => by simp [f]
  refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨⟨hv, hd⟩, hc⟩ := (Finset.mem_filter.1 hI).2
    have hu := ((term_iff huv hv).1 hd).2.1
    obtain ⟨k1, k2⟩ := (term_iff_full hM h2 hr hK huv hT hv hu hc).1 hd
    obtain ⟨nu, nv⟩ := nf I
    obtain ⟨w1, w2⟩ := e3 (f I) nu nv
    rw [e1 I hu hv] at w1 w2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_pairSets.2 ⟨nu, nv, ?_, ?_⟩, ?_⟩)
    · have h5 := congrArg Finset.card (e1 I hu hv)
      rw [Finset.card_insert_of_notMem (by simp [nv, huv.symm]),
        Finset.card_insert_of_notMem nu, Finset.card_compl, hK, hc] at h5
      omega
    · rwa [e1 I hu hv]
    · rw [← w1, ← w2]; exact k2
  · intro J hJ
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hJ
    obtain ⟨nu, nv, kc, ki⟩ := mem_pairSets.1 k1
    have hv : v ∉ g J := by simp [g]
    have hu : u ∉ g J := by simp [g]
    have hc : (g J).card = ρ := by
      change (insert v (insert u J))ᶜ.card = ρ
      rw [Finset.card_compl, Finset.card_insert_of_notMem (by simp [nv, huv.symm]),
        Finset.card_insert_of_notMem nu]; omega
    have hg : (g J)ᶜ = insert v (insert u J) := compl_compl _
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hv, ?_⟩, hc⟩)
    refine (term_iff_full hM h2 hr hK huv hT hv hu hc).2 ?_
    rw [hg, (e3 J nu nv).1, (e3 J nu nv).2]
    exact ⟨ki, k2⟩
  · intro I hI
    obtain ⟨⟨hv, hd⟩, hc⟩ := (Finset.mem_filter.1 hI).2
    have hu := ((term_iff huv hv).1 hd).2.1
    change (insert v (insert u (f I)))ᶜ = I
    rw [e1 I hu hv, compl_compl]
  · intro J hJ
    obtain ⟨nu, nv, _⟩ := mem_pairSets.1 (Finset.mem_filter.1 hJ).1
    exact e2 J nu nv

/-- The terms have `|I| = rank M` or `|I| = rank M - 1`. -/
lemma card_of_term {ρ : ℕ} (hr : M.rank = ρ) (hK : Fintype.card V = 2 * ρ) {u v : V} {I : Finset V}
    (h : v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) : I.card = ρ ∨ I.card + 1 = ρ := by
  have := theta_term_rank M h.1 h.2
  omega

open Classical in
/-- The terms with `|I| = rank M - 1` correspond to the sets selected by a condition on `c_I`. -/
lemma card_terms_short (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) {u v : V} (huv : u ≠ v) {T : V → V → ZMod 2} {Y : Finset V}
    (hT : ∀ x : V → ZMod 2, ∀ c ∈ rowC M, x ⬝ᵥ c = coeffForm T Y (M *ᵥ x) c) :
    (univ.filter fun I : Finset V => (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ∧
      ¬ I.card = ρ).card = (univ.filter fun I : Finset V => I.card + 1 = ρ ∧
        (cw (rowC M) I u = 1 ∧ cw (rowC M) I v = 1 ∧
          coeffForm T Y (cw (rowC M) I) (cw (rowC M) I) = 1)).card := by
  congr 1
  ext I
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hc⟩
    have hc := (card_of_term hr hK h).resolve_left hc
    exact ⟨hc, (term_iff_short hM h2 hr hK huv hT hc).1 h⟩
  · rintro ⟨hc, h⟩
    exact ⟨(term_iff_short hM h2 hr hK huv hT hc).2 h, by omega⟩

open Classical in
/-- **Theorem 15.8**: the order is `2 · rank M`, and `rank M ≥ 5` is odd. -/
theorem four_dvd_card_terms_even (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ) (hρ : 5 ≤ ρ) (hodd : Odd ρ) {u v : V} (huv : u ≠ v) :
    4 ∣ (univ.filter fun I : Finset V => v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0).card := by
  have hD := selfDual_rowC hM h2 hr hK
  rw [← Finset.card_filter_add_card_filter_not (fun I : Finset V => I.card = ρ),
    Finset.filter_filter, Finset.filter_filter]
  refine dvd_add ?_ ?_
  · rcases (univ.filter fun I : Finset V => (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ∧
      I.card = ρ).eq_empty_or_nonempty with h | ⟨Y, hY⟩
    · rw [h]; exact dvd_zero 4
    obtain ⟨⟨hvY, hdY⟩, hcY⟩ := (Finset.mem_filter.1 hY).2
    obtain ⟨n1, huY, _⟩ := (term_iff huv hvY).1 hdY
    have hIY := ((nons_iff_info hM (hcY.trans hD.finrank.symm) (hcY.trans hD.finrank.symm)).1 n1).1
    obtain ⟨T, hTs, hT⟩ := exists_coeffForm hM hIY
    rw [card_terms_full hM h2 hr hK huv hT]
    exact four_dvd_card_XX hD hρ hodd huv hTs Y huY hvY
  · rcases (univ.filter fun I : Finset V => (v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0) ∧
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
    convert four_dvd_card_words hD (by omega) (Or.inl hodd) (u := u)
      (fun c => c u = 1 ∧ c v = 1 ∧ coeffForm T (Yᶜ.erase v) c c = 1) fun c h => h.1

open Classical in
/-- The order is `2 · rank M + 1`, and `rank M + 1` is divisible by 4. -/
theorem four_dvd_card_terms_odd (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ + 1) (hρ : 4 ∣ ρ + 1) {u v : V} (huv : u ≠ v) :
    4 ∣ (univ.filter fun I : Finset V => v ∉ I ∧ (blk (twist M u v v v) I).det ≠ 0).card := by
  have hD : SelfDual (extC (rowC M)) (ρ + 1) := selfDual_extC (orth_rowC hM h2) hr hK
  have hfr : Module.finrank (ZMod 2) (rowC M) = ρ := hr
  have key : ∀ I : Finset V, I.card = ρ → v ∉ I → ((blk (twist M u v v v) I).det ≠ 0 ↔
      cw (extC (rowC M)) (up I) none = 1 ∧ cw (extC (rowC M)) (up I) (some u) = 1 ∧
        cw (extC (rowC M)) (up I) (some v) = 1) := by
    intro I hc hv
    rw [term_iff huv hv, nons_iff_info hM (hc.trans hfr.symm) (hc.trans hfr.symm), and_self,
      cw_eq_one_iff, cw_eq_one_iff, cw_eq_one_iff, info_up, some_mem_up, some_mem_up]
    by_cases hu : u ∈ I
    · simp [hu]
    have c1 : (Iᶜ.erase v).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hv), Finset.card_compl]; omega
    have c2 : (Iᶜ.erase u).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hu), Finset.card_compl]; omega
    rw [nons_iff_info hM (c1.trans hfr.symm) (c2.trans hfr.symm),
      info_compl_up hD (R := Iᶜ.erase v), info_compl_up hD (R := Iᶜ.erase u), Finset.compl_erase,
      Finset.compl_erase, compl_compl, up_insert, up_insert]
    exact ⟨fun ⟨k1, _, k2, k3⟩ => ⟨⟨none_notMem_up, k1⟩, ⟨hu, k3⟩, hv, k2⟩,
      fun ⟨⟨_, k1⟩, ⟨_, k3⟩, _, k2⟩ => ⟨k1, hu, k2, k3⟩⟩
  have h4 : 4 ∣ (univ.filter fun K : Finset (Option V) => K.card + 1 = ρ + 1 ∧
      (cw (extC (rowC M)) K none = 1 ∧ cw (extC (rowC M)) K (some u) = 1 ∧
        cw (extC (rowC M)) K (some v) = 1)).card := by
    convert four_dvd_card_words hD (by omega) (Or.inr hρ) (u := (none : Option V))
      (fun c => c none = 1 ∧ c (some u) = 1 ∧ c (some v) = 1) fun c h => h.1
  convert h4 using 1
  refine Finset.card_nbij' up Finset.eraseNone ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hv, hd⟩ := (Finset.mem_filter.1 hI).2
    have hc : I.card = ρ := by have := theta_term_rank M hv hd; omega
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [card_up, hc],
      (key I hc hv).1 hd⟩)
  · intro K hK
    obtain ⟨hc, h⟩ := (Finset.mem_filter.1 hK).2
    have hn := (cw_eq_one_iff.1 h.1).1
    have hup : up (Finset.eraseNone K) = K := by
      ext o
      cases o with
      | none => simp [up, hn]
      | some x => simp [some_mem_up]
    have hv : v ∉ Finset.eraseNone K := by simpa using (cw_eq_one_iff.1 h.2.2).1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, (key _ ?_ hv).2 ?_⟩)
    · rw [← card_up, hup]; omega
    · rwa [hup]
  · intro I _
    ext x; simp [some_mem_up]
  · intro K hK
    have hn := (cw_eq_one_iff.1 (Finset.mem_filter.1 hK).2.2.1).1
    ext o
    cases o with
    | none => simp [up, hn]
    | some x => simp [some_mem_up]

end Research.Projects.SymmetricHamiltonianPathsMod4
