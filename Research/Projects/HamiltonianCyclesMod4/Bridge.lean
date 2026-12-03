/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Kempe

/-!
# From edge colourings to Hamiltonian paths and two-path covers (for Lemma R11)

The fixed points of the Kempe involutions of the module `Kempe` are counted by lists: a colouring
whose last two matchings form one cycle is a Hamiltonian path of `G − u − v`, and a colouring
whose first two matchings form two cycles, one through `u` and one through `v`, is a pair of
paths that cover `G − u − v`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {col : V → Bool}
  {u v w x z t a b a1 a2 b1 b2 x1 x2 y1 y2 : V} {p q r : V → V} {l : List V}

/-! ### Lists and their cyclic permutations -/

lemma formPerm_adj {R : V → V → Prop} (L : List V) (hn : L.Nodup) (hc : L.IsChain R)
    (hclose : ∀ a b, L.head? = some a → L.getLast? = some b → R b a) (hw : w ∈ L) :
    R w (L.formPerm w) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [List.formPerm_apply_getElem L hn i hi]
  by_cases hlt : i + 1 < L.length
  · have e : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [e]
    exact List.isChain_iff_getElem.1 hc i hlt
  · have e1 : i + 1 = L.length := by omega
    have e : (i + 1) % L.length = 0 := by rw [e1, Nat.mod_self]
    simp only [e]
    apply hclose
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 2
      omega

lemma formPerm_mid (xs ys : List V) (e f : V) (hn : (xs ++ e :: f :: ys).Nodup) :
    (xs ++ e :: f :: ys).formPerm e = f := by
  have h1 := List.formPerm_apply_lt_getElem (xs ++ e :: f :: ys) hn xs.length (by simp)
  simpa using h1

lemma formPerm_sq_ne (L : List V) (hn : L.Nodup) (h3 : 3 ≤ L.length) (hw : w ∈ L) :
    L.formPerm (L.formPerm w) ≠ w := by
  intro e
  have hc := List.isCycle_formPerm hn (by omega : 2 ≤ L.length)
  have hs : L.formPerm.support = L.toFinset :=
    List.support_formPerm_of_nodup L hn (by rintro x rfl; simp at h3)
  have hx : L.formPerm w ≠ w := by
    rw [← Equiv.Perm.mem_support, hs]; simpa using hw
  have h1 : L.formPerm ^ 2 = 1 :=
    (hc.pow_eq_one_iff' hx).2 (by rw [pow_two, Equiv.Perm.mul_apply]; exact e)
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hc.orderOf, hs, List.toFinset_card_of_nodup hn] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- The cycle of `x`, written as a list from `x`. -/
lemma cyc_struct (g : Equiv.Perm V) (x : V) (hx : g x ≠ x) :
    ∃ l, g.toList x = x :: l ∧ l.head? = some (g x) ∧ l.getLast? = some (g⁻¹ x) := by
  have hxs : x ∈ g.support := Equiv.Perm.mem_support.2 hx
  have hpos := Equiv.Perm.length_toList_pos_of_mem_support g x hxs
  have h0 : (g.toList x).head? = some x := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Equiv.Perm.toList_getElem_zero g x hxs]
  have hnd := Equiv.Perm.nodup_toList g x
  have hfp := Equiv.Perm.formPerm_toList g x
  rcases hL : g.toList x with _ | ⟨x', l⟩
  · rw [hL] at hpos; simp at hpos
  · rw [hL] at h0 hnd hfp
    have hx' : x' = x := by simpa using h0
    subst hx'
    have hl : l ≠ [] := by
      rintro rfl
      have := congrFun (congrArg DFunLike.coe hfp) x'
      simp at this
      exact hx this.symm
    refine ⟨l, rfl, ?_, ?_⟩
    · rcases l with _ | ⟨c, l'⟩
      · exact absurd rfl hl
      · have := List.formPerm_apply_head x' c l' hnd
        rw [hfp, Equiv.Perm.cycleOf_apply_self] at this
        simp [this]
    · have h1 := List.formPerm_apply_getLast x' l
      have hmem : (x' :: l).getLast (List.cons_ne_nil x' l) ∈ g.toList x' := by
        rw [hL]; exact List.getLast_mem _
      have hs := (Equiv.Perm.mem_toList_iff.1 hmem).1
      rw [hfp, Equiv.Perm.cycleOf_apply, ite_eq_left hs] at h1
      have e : (x' :: l).getLast (List.cons_ne_nil x' l) = g⁻¹ x' :=
        Equiv.Perm.eq_inv_iff_eq.2 h1
      rw [List.getLast_cons hl] at e
      rw [← e]
      exact List.getLast?_eq_some_getLast hl

lemma toList_chain (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hx : x ∈ B) :
    ((gamP col p q).toList x).IsChain H.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList, pow_succ', Equiv.Perm.mul_apply]
  exact gamP_adj h hp hq (sameCycle_mem h hp hq hx ⟨i, by simp⟩)

lemma mem_toList (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hx : x ∈ B) :
    z ∈ (gamP col p q).toList x ↔ (gamP col p q).SameCycle x z := by
  rw [Equiv.Perm.mem_toList_iff, gamP_support h hp hq]
  simp [hx]

/-! ### Colourings and their alternating permutations -/

lemma gam_true (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : col w = true) :
    gamP col p q w = p w ∧ (gamP col p q)⁻¹ w = q w := by
  rw [gamP_apply h hp hq, gamP_inv_apply h hp hq]; simp [gam, hw]

lemma gam_false (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : col w = false) :
    gamP col p q w = q w ∧ (gamP col p q)⁻¹ w = p w := by
  rw [gamP_apply h hp hq, gamP_inv_apply h hp hq]; simp [gam, hw]

lemma ec_third {φ : Tri V} (hφ : EC H B φ) (hw : w ∈ B) (hN : nb H B w = {a, b, t})
    (hb : φ.2.1 w = a) (hc : φ.2.2 w = b) : φ.1 w = t := by
  obtain ⟨ha', hb', hc', hd⟩ := hφ
  have hm : φ.1 w ∈ nb H B w := mem_nb.2 ⟨ha'.mem w hw, ha'.adj w hw⟩
  rw [hN] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  obtain ⟨d1, d2, d3⟩ := hd w hw
  rcases hm with e | e | e
  · exact absurd (e.trans hb.symm) d1
  · exact absurd (e.trans hc.symm) d2
  · exact e

lemma ec_ext {φ φ' : Tri V} (h : CB H B col) (hφ : EC H B φ) (hφ' : EC H B φ')
    (hg : gamP col φ.2.1 φ.2.2 = gamP col φ'.2.1 φ'.2.2) : φ = φ' := by
  obtain ⟨fa, fb, fc⟩ := φ
  obtain ⟨fa', fb', fc'⟩ := φ'
  have hφ0 := hφ
  have hφ0' := hφ'
  obtain ⟨ha, hb, hc, hd⟩ := hφ
  obtain ⟨ha', hb', hc', hd'⟩ := hφ'
  dsimp only at *
  have e : ∀ w, fb w = fb' w ∧ fc w = fc' w := by
    intro w
    have k1 := gamP_apply h hb hc w
    have k2 := gamP_inv_apply h hb hc w
    have k1' := gamP_apply h hb' hc' w
    have k2' := gamP_inv_apply h hb' hc' w
    rw [hg] at k1 k2
    unfold gam at k1 k2 k1' k2'
    cases hcw : col w
    · simp only [hcw, Bool.false_eq_true, ite_false] at k1 k2 k1' k2'
      exact ⟨k2.symm.trans k2', k1.symm.trans k1'⟩
    · simp only [hcw, ite_true] at k1 k2 k1' k2'
      exact ⟨k1.symm.trans k1', k2.symm.trans k2'⟩
  have eb : fb = fb' := funext fun w => (e w).1
  have ec : fc = fc' := funext fun w => (e w).2
  have ea : fa = fa' := by
    funext w
    by_cases hw : w ∈ B
    · obtain ⟨t, ht1, ht2, hN⟩ := card_three_of_two (h.cubic w hw)
        (mem_nb.2 ⟨hb.mem w hw, hb.adj w hw⟩) (mem_nb.2 ⟨hc.mem w hw, hc.adj w hw⟩)
        (hd w hw).2.2
      have r1 : fa w = t := ec_third (φ := (fa, fb, fc)) hφ0 hw hN rfl rfl
      have r2 : fa' w = t := ec_third (φ := (fa', fb', fc')) hφ0' hw hN (e w).1.symm (e w).2.symm
      rw [r1, r2]
    · rw [ha.out w hw, ha'.out w hw]
  rw [ea, eb, ec]

/-- A permutation that moves every vertex of `B` to a neighbour and has no 2-cycle is the
alternating permutation of the last two matchings of an edge colouring. -/
lemma ec_of_perm (h : CB H B col) (π : Equiv.Perm V) (hadj : ∀ w ∈ B, H.Adj w (π w))
    (hmem : ∀ w ∈ B, π w ∈ B) (hout : ∀ w, w ∉ B → π w = w) (hsq : ∀ w ∈ B, π (π w) ≠ w) :
    ∃ φ : Tri V, EC H B φ ∧ gamP col φ.2.1 φ.2.2 = π := by
  have api : ∀ w, π (π⁻¹ w) = w := fun w => π.apply_symm_apply w
  have ipa : ∀ w, π⁻¹ (π w) = w := fun w => π.symm_apply_apply w
  have imem : ∀ w ∈ B, π⁻¹ w ∈ B := by
    intro w hw
    by_contra hc
    have := hout _ hc
    rw [api] at this
    rw [← this] at hc
    exact hc hw
  have iadj : ∀ w ∈ B, H.Adj w (π⁻¹ w) := by
    intro w hw
    have := hadj _ (imem w hw)
    rw [api] at this
    exact this.symm
  have iout : ∀ w, w ∉ B → π⁻¹ w = w := by
    intro w hw
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (hout w hw).symm
  have ine : ∀ w ∈ B, π w ≠ π⁻¹ w := by
    intro w hw e
    have := hsq _ (imem w hw)
    rw [api] at this
    exact this e
  have cπ : ∀ w ∈ B, col (π w) = !col w := by
    intro w hw
    have := h.bip w hw _ (hmem w hw) (hadj w hw)
    cases h1 : col w <;> cases h2 : col (π w) <;> simp_all
  have cι : ∀ w ∈ B, col (π⁻¹ w) = !col w := by
    intro w hw
    have := h.bip w hw _ (imem w hw) (iadj w hw)
    cases h1 : col w <;> cases h2 : col (π⁻¹ w) <;> simp_all
  let p : V → V := fun w => if col w then π w else π⁻¹ w
  let q : V → V := fun w => if col w then π⁻¹ w else π w
  have hp : MF H B p := by
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun w => ?_, fun w hw => ?_⟩
    · simp only [p]; split_ifs
      exacts [hmem w hw, imem w hw]
    · simp only [p]; split_ifs
      exacts [hadj w hw, iadj w hw]
    · by_cases hw : w ∈ B
      · cases hc : col w
        · have e1 : p w = π⁻¹ w := by
            show (if col w then π w else π⁻¹ w) = π⁻¹ w
            rw [hc]; rfl
          have e2 : p (π⁻¹ w) = π (π⁻¹ w) := by
            show (if col (π⁻¹ w) then π (π⁻¹ w) else π⁻¹ (π⁻¹ w)) = π (π⁻¹ w)
            rw [cι w hw, hc]; rfl
          rw [e1, e2, api]
        · have e1 : p w = π w := by
            show (if col w then π w else π⁻¹ w) = π w
            rw [hc]; rfl
          have e2 : p (π w) = π⁻¹ (π w) := by
            show (if col (π w) then π (π w) else π⁻¹ (π w)) = π⁻¹ (π w)
            rw [cπ w hw, hc]; rfl
          rw [e1, e2, ipa]
      · have e1 : p w = w := by
          show (if col w then π w else π⁻¹ w) = w
          split_ifs
          exacts [hout w hw, iout w hw]
        rw [e1, e1]
    · simp only [p]; split_ifs
      exacts [hout w hw, iout w hw]
  have hq : MF H B q := by
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun w => ?_, fun w hw => ?_⟩
    · simp only [q]; split_ifs
      exacts [imem w hw, hmem w hw]
    · simp only [q]; split_ifs
      exacts [iadj w hw, hadj w hw]
    · by_cases hw : w ∈ B
      · cases hc : col w
        · have e1 : q w = π w := by
            show (if col w then π⁻¹ w else π w) = π w
            rw [hc]; rfl
          have e2 : q (π w) = π⁻¹ (π w) := by
            show (if col (π w) then π⁻¹ (π w) else π (π w)) = π⁻¹ (π w)
            rw [cπ w hw, hc]; rfl
          rw [e1, e2, ipa]
        · have e1 : q w = π⁻¹ w := by
            show (if col w then π⁻¹ w else π w) = π⁻¹ w
            rw [hc]; rfl
          have e2 : q (π⁻¹ w) = π (π⁻¹ w) := by
            show (if col (π⁻¹ w) then π⁻¹ (π⁻¹ w) else π (π⁻¹ w)) = π (π⁻¹ w)
            rw [cι w hw, hc]; rfl
          rw [e1, e2, api]
      · have e1 : q w = w := by
          show (if col w then π⁻¹ w else π w) = w
          split_ifs
          exacts [iout w hw, hout w hw]
        rw [e1, e1]
    · simp only [q]; split_ifs
      exacts [iout w hw, hout w hw]
  have ex : ∀ w ∈ B, ∃ t, t ≠ π w ∧ t ≠ π⁻¹ w ∧ nb H B w = {π w, π⁻¹ w, t} := fun w hw =>
    card_three_of_two (h.cubic w hw) (mem_nb.2 ⟨hmem w hw, hadj w hw⟩)
      (mem_nb.2 ⟨imem w hw, iadj w hw⟩) (ine w hw)
  let r : V → V := fun w => if hw : w ∈ B then (ex w hw).choose else w
  have hr : ∀ w (hw : w ∈ B), r w ≠ π w ∧ r w ≠ π⁻¹ w ∧ nb H B w = {π w, π⁻¹ w, r w} := by
    intro w hw
    simp only [r, dite_eq_left hw]
    exact (ex w hw).choose_spec
  have hrm : ∀ w ∈ B, r w ∈ nb H B w := by
    intro w hw
    rw [(hr w hw).2.2]
    simp
  have hrMF : MF H B r := by
    refine ⟨fun w hw => nb_mem (hrm w hw), fun w hw => nb_adj (hrm w hw), fun w => ?_,
      fun w hw => by simp [r, hw]⟩
    by_cases hw : w ∈ B
    · have ht := nb_mem (hrm w hw)
      have hwt : w ∈ nb H B (r w) := mem_nb.2 ⟨hw, (nb_adj (hrm w hw)).symm⟩
      rw [(hr _ ht).2.2] at hwt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
      rcases hwt with e | e | e
      · exact absurd (Equiv.Perm.eq_inv_iff_eq.2 e.symm) (hr w hw).2.1
      · exact absurd (Equiv.Perm.inv_eq_iff_eq.1 e.symm) (hr w hw).1
      · exact e.symm
    · simp [r, hw]
  refine ⟨(r, p, q), ⟨hrMF, hp, hq, fun w hw => ?_⟩, ?_⟩
  · have hpq : (p w = π w ∧ q w = π⁻¹ w) ∨ (p w = π⁻¹ w ∧ q w = π w) := by
      simp only [p, q]; split_ifs
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
    obtain ⟨r1, r2, -⟩ := hr w hw
    rcases hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only; rw [e1, e2]; exact ⟨r1, r2, ine w hw⟩
    · dsimp only; rw [e1, e2]; exact ⟨r2, r1, (ine w hw).symm⟩
  · ext w
    rw [gamP_apply h hp hq]
    simp only [gam, p, q]
    split_ifs <;> rfl

/-! ### One cycle: Hamiltonian paths -/

lemma ncard_eq_of_rel' {α β : Type*} (S : Set α) (T : Set β) (R : α → β → Prop)
    (h1 : ∀ a ∈ S, ∃ b ∈ T, R a b) (h2 : ∀ b ∈ T, ∃ a ∈ S, R a b)
    (h3 : ∀ a ∈ S, ∀ b ∈ T, ∀ b' ∈ T, R a b → R a b' → b = b')
    (h4 : ∀ b ∈ T, ∀ a ∈ S, ∀ a' ∈ S, R a b → R a' b → a = a') : S.ncard = T.ncard := by
  apply ncard_eq_of_rel S T (fun a b => a ∈ S ∧ b ∈ T ∧ R a b)
  · intro a ha
    obtain ⟨b, hb, hab⟩ := h1 a ha
    exact ⟨b, hb, ha, hb, hab⟩
  · intro b hb
    obtain ⟨a, ha, hab⟩ := h2 b hb
    exact ⟨a, ha, ha, hb, hab⟩
  · rintro a ha b b' ⟨-, hb, r1⟩ ⟨-, hb', r2⟩
    exact h3 a ha b hb b' hb' r1 r2
  · rintro b hb a a' ⟨ha, -, r1⟩ ⟨ha', -, r2⟩
    exact h4 b hb a ha a' ha' r1 r2

lemma isCycle_of_Fx (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hu : u ∈ B)
    (hF : Fx B u v (gamP col p q)) (huv : (gamP col p q).SameCycle u v) :
    (gamP col p q).IsCycle := by
  refine ⟨u, gamP_ne h hp hq hu, fun y hy => ?_⟩
  have hyB : y ∈ B := by
    by_contra hyB
    exact hy (gamP_out h hp hq hyB)
  rcases hF y hyB with h1 | h1
  · exact h1
  · exact huv.trans h1

lemma cyc_nodup (hl : IsPath H ((B.erase u).erase v) l) (huv : u ≠ v) :
    (u :: (l ++ [v])).Nodup := by
  have hu' : u ∉ l := by rw [hl.mem]; simp
  have hv' : v ∉ l := by rw [hl.mem]; simp
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, hl.nodup, List.nodup_singleton _, ?_⟩
  · simp [hu', huv]
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hv' ha

lemma cyc_cover (hl : IsPath H ((B.erase u).erase v) l) (hu : u ∈ B) (hv : v ∈ B) (z : V) :
    z ∈ u :: (l ++ [v]) ↔ z ∈ B := by
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, hl.mem, Finset.mem_erase,
    List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | ⟨-, -, h3⟩ | rfl)
    exacts [hu, h3, hv]
  · intro hz
    by_cases h1 : z = u
    · exact Or.inl h1
    · by_cases h2 : z = v
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl ⟨h2, h1, hz⟩)

/-- **Bridge A.** The colourings whose last two matchings form a Hamiltonian cycle are the
Hamiltonian paths of `G − u − v` between the two neighbours that the second matching gives
to `u` and `v`. -/
theorem bridge_A (h : CB H B col) (hu : u ∈ B) (hv : v ∈ B) (hcu : col u = true)
    (hcv : col v = false) (hNu : nb H B u = {v, a1, a2}) (hNv : nb H B v = {u, b1, b2})
    (huv : u ≠ v) (hva2 : v ≠ a2) :
    {φ : Tri V | φ ∈ NN H B u v a1 a2 v b1 b2 u ∧ Fx B u v (gamP col φ.2.1 φ.2.2)}.ncard =
      P H ((B.erase u).erase v) a2 b2 := by
  have adj_uv : H.Adj u v := nb_adj (show v ∈ nb H B u by rw [hNu]; simp)
  have adj_ua2 : H.Adj u a2 := nb_adj (show a2 ∈ nb H B u by rw [hNu]; simp)
  have adj_vb2 : H.Adj v b2 := nb_adj (show b2 ∈ nb H B v by rw [hNv]; simp)
  have h6 := h.six_le hu
  unfold P
  apply ncard_eq_of_rel' _ _
    (fun (φ : Tri V) (l : List V) => gamP col φ.2.1 φ.2.2 = (u :: (l ++ [v])).formPerm)
  · -- from a colouring to a path
    rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hF⟩
    dsimp only at *
    have gu := gam_true h hb hc hcu
    have gv := gam_false h hb hc hcv
    rw [e2, e3] at gu
    rw [e6, e5] at gv
    have hgu : gamP col fb fc u ≠ u := gamP_ne h hb hc hu
    have huvS : (gamP col fb fc).SameCycle u v := by
      have := Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl (gamP col fb fc) v)
      rw [gv.1] at this
      exact this.symm
    have hcyc := isCycle_of_Fx h hb hc hu hF huvS
    obtain ⟨l0, hL, hh, hlast⟩ := cyc_struct (gamP col fb fc) u hgu
    rw [gu.1] at hh
    rw [gu.2] at hlast
    obtain ⟨l, e, rfl⟩ := exists_concat (ne_nil_of_head? hh)
    have he : e = v := by simpa using hlast
    subst he
    have hfp : (u :: (l ++ [e])).formPerm = gamP col fb fc := by
      rw [← hL, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq hgu]
    have hnd : (u :: (l ++ [e])).Nodup := hL ▸ Equiv.Perm.nodup_toList (gamP col fb fc) u
    have hcov : ∀ z, z ∈ u :: (l ++ [e]) ↔ z ∈ B := by
      intro z
      rw [← hL, mem_toList h hb hc hu]
      constructor
      · exact sameCycle_mem h hb hc hu
      · intro hz
        rcases hF z hz with k | k
        · exact k
        · exact huvS.trans k
    have hch : (u :: (l ++ [e])).IsChain H.Adj := hL ▸ toList_chain h hb hc hu
    have hnd2 := (List.nodup_cons.1 hnd)
    have hnd3 := List.nodup_append.1 hnd2.2
    have hlne : l ≠ [] := by
      rintro rfl
      simp at hh
      exact hva2 hh
    refine ⟨l, ⟨⟨hnd3.1, ?_, ?_⟩, ?_, ?_⟩, hfp.symm⟩
    · ext z
      rw [List.mem_toFinset]
      simp only [Finset.mem_erase]
      constructor
      · intro hz
        refine ⟨?_, ?_, (hcov z).1 (by simp [hz])⟩
        · rintro rfl
          exact hnd3.2.2 z hz z (by simp) rfl
        · rintro rfl
          exact hnd2.1 (by simp [hz])
      · rintro ⟨k1, k2, k3⟩
        have := (hcov z).2 k3
        simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
          or_false] at this
        rcases this with k | k | k
        · exact absurd k k2
        · exact k
        · exact absurd k k1
    · exact (List.isChain_append.1 (List.isChain_cons.1 hch).2).1
    · rw [List.head?_append_of_ne_nil _ hlne] at hh
      exact hh
    · obtain ⟨l', e', rfl⟩ := exists_concat hlne
      have k := formPerm_mid (u :: l') [] e' e (by simpa using hnd)
      have k' : (u :: (l' ++ [e'] ++ [e])).formPerm e' = e := by simpa using k
      rw [hfp] at k'
      have : e' = b2 := by
        rw [← gv.2]; exact Equiv.Perm.eq_inv_iff_eq.2 k'
      rw [this]; simp
  · -- from a path to a colouring
    rintro l ⟨hl, hh, hlast⟩
    have hnd := cyc_nodup hl huv
    have hcov := cyc_cover hl hu hv
    have hlne : l ≠ [] := ne_nil_of_head? hh
    have hlen : 3 ≤ (u :: (l ++ [v])).length := by
      have : (u :: (l ++ [v])).toFinset = B := by
        ext z; rw [List.mem_toFinset]; exact hcov z
      rw [← List.toFinset_card_of_nodup hnd, this]
      omega
    have hch : (u :: (l ++ [v])).IsChain H.Adj := by
      rw [List.isChain_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [List.head?_append_of_ne_nil _ hlne, hh] at hy
        simp at hy
        subst hy
        exact adj_ua2
      · rw [List.isChain_append]
        refine ⟨hl.chain, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [hlast] at hx
        simp at hx hy
        subst hx hy
        exact adj_vb2.symm
    have hadj : ∀ w ∈ B, H.Adj w ((u :: (l ++ [v])).formPerm w) := fun w hw =>
      formPerm_adj _ hnd hch (by
        intro a b ka kb
        have ka' : a = u := by simpa using ka.symm
        have kb' : b = v := by
          rw [show u :: (l ++ [v]) = (u :: l) ++ [v] from rfl, List.getLast?_concat] at kb
          exact (Option.some.inj kb).symm
        rw [ka', kb']
        exact adj_uv.symm) ((hcov w).2 hw)
    obtain ⟨⟨r, p, q⟩, hEC, hπ⟩ := ec_of_perm h (u :: (l ++ [v])).formPerm hadj
      (fun w hw => (hcov _).1 (List.formPerm_apply_mem_of_mem ((hcov w).2 hw)))
      (fun w hw => List.formPerm_apply_of_notMem fun hm => hw ((hcov w).1 hm))
      (fun w hw => formPerm_sq_ne _ hnd hlen ((hcov w).2 hw))
    dsimp only at hπ
    have hEC0 := hEC
    obtain ⟨hr, hp, hq, hd⟩ := hEC
    dsimp only at hr hp hq hd
    have gu := gam_true h hp hq hcu
    have gv := gam_false h hp hq hcv
    rw [hπ] at gu gv
    have πu : (u :: (l ++ [v])).formPerm u = a2 := by
      obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hlne
      have hc : c = a2 := by simpa using hh
      subst hc
      exact List.formPerm_apply_head u c _ hnd
    have πv : (u :: (l ++ [v])).formPerm v = u := by
      simp
    have πb : (u :: (l ++ [v])).formPerm b2 = v := by
      obtain ⟨l', e', rfl⟩ := exists_concat hlne
      have he : e' = b2 := by simpa using hlast
      subst he
      have k := formPerm_mid (u :: l') [] e' v (by simpa using hnd)
      simpa using k
    have pu : p u = a2 := gu.1.symm.trans πu
    have qu : q u = v := by
      rw [← gu.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πv.symm
    have qv : q v = u := gv.1.symm.trans πv
    have pv : p v = b2 := by
      rw [← gv.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πb.symm
    have ru : r u = a1 := ec_third (φ := (r, p, q)) hEC0 hu
      (by rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pu qu
    have rv : r v = b1 := ec_third (φ := (r, p, q)) hEC0 hv
      (by rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pv qv
    refine ⟨(r, p, q), ⟨⟨hEC0, ru, pu, qu, rv, pv, qv⟩, fun z hz => Or.inl ?_⟩, hπ⟩
    rw [hπ]
    exact (List.isCycle_formPerm hnd (by omega)).sameCycle (hadj u hu).ne' (hadj z hz).ne'
  · -- the path is determined
    rintro φ - l ⟨hl, -, -⟩ l' ⟨hl', -, -⟩ r1 r2
    have t1 := Equiv.Perm.toList_formPerm_nontrivial _ (by simp) (cyc_nodup hl huv)
    have t2 := Equiv.Perm.toList_formPerm_nontrivial _ (by simp) (cyc_nodup hl' huv)
    rw [← r1] at t1
    rw [← r2] at t2
    simp only [List.get_eq_getElem, List.getElem_cons_zero] at t1 t2
    have := t1.symm.trans t2
    simpa using this
  · -- the colouring is determined
    rintro l - φ hφ φ' hφ' r1 r2
    exact ec_ext h hφ.1.1 hφ'.1.1 (r1.trans r2.symm)

/-! ### Two cycles: two-path covers -/

lemma two_le_of_ends (hh : l.head? = some a) (hl : l.getLast? = some b) (hab : a ≠ b) :
    2 ≤ l.length := by
  rcases l with _ | ⟨c, _ | ⟨d, l'⟩⟩
  · simp at hh
  · simp at hh hl
    exact absurd (hh.symm.trans hl) hab
  · simp

lemma formPerm_inj_cons {l' : List V} (n1 : (u :: l).Nodup) (n2 : (u :: l').Nodup)
    (hl : l ≠ []) (hl' : l' ≠ []) (e : (u :: l).formPerm = (u :: l').formPerm) : l = l' := by
  have t1 := Equiv.Perm.toList_formPerm_nontrivial (u :: l) (by
    rcases l with _ | ⟨c, l⟩
    · exact absurd rfl hl
    · simp) n1
  have t2 := Equiv.Perm.toList_formPerm_nontrivial (u :: l') (by
    rcases l' with _ | ⟨c, l'⟩
    · exact absurd rfl hl'
    · simp) n2
  rw [e] at t1
  simp only [List.get_eq_getElem, List.getElem_cons_zero] at t1 t2
  have := t1.symm.trans t2
  simpa using this

/-- **Bridge C.** The colourings whose first two matchings form two cycles, one through `u`
and one through `v`, are the pairs of paths that cover `G − u − v` and join the two other
neighbours of `u` and the two other neighbours of `v`. -/
theorem bridge_C (h : CB H B col) (hu : u ∈ B) (hv : v ∈ B) (hcu : col u = true)
    (hcv : col v = false) (hNu : nb H B u = {v, y1, y2}) (hNv : nb H B v = {u, x1, x2})
    (huv : u ≠ v) (hy : y1 ≠ y2) (hx : x1 ≠ x2) :
    {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        ¬ (gamP col φ.1 φ.2.1).SameCycle u v}.ncard =
      Cv H ((B.erase u).erase v) y1 y2 x2 x1 := by
  have adj_uy1 : H.Adj u y1 := nb_adj (show y1 ∈ nb H B u by rw [hNu]; simp)
  have adj_uy2 : H.Adj u y2 := nb_adj (show y2 ∈ nb H B u by rw [hNu]; simp)
  have adj_vx1 : H.Adj v x1 := nb_adj (show x1 ∈ nb H B v by rw [hNv]; simp)
  have adj_vx2 : H.Adj v x2 := nb_adj (show x2 ∈ nb H B v by rw [hNv]; simp)
  unfold Cv
  apply ncard_eq_of_rel' _ _ (fun (φ : Tri V) (pr : List V × List V) =>
    (gamP col φ.1 φ.2.1).cycleOf u = (u :: pr.1).formPerm ∧
    (gamP col φ.1 φ.2.1).cycleOf v = (v :: pr.2).formPerm)
  · -- from a colouring to a pair of paths
    rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hF, hnS⟩
    dsimp only at *
    have gu := gam_true h ha hb hcu
    have gv := gam_false h ha hb hcv
    rw [e1, e2] at gu
    rw [e5, e4] at gv
    obtain ⟨l1, hL1, hh1, hlast1⟩ := cyc_struct (gamP col fa fb) u (gamP_ne h ha hb hu)
    obtain ⟨l2, hL2, hh2, hlast2⟩ := cyc_struct (gamP col fa fb) v (gamP_ne h ha hb hv)
    rw [gu.1] at hh1
    rw [gu.2] at hlast1
    rw [gv.1] at hh2
    rw [gv.2] at hlast2
    have m1 : ∀ z, z ∈ u :: l1 ↔ (gamP col fa fb).SameCycle u z := fun z => by
      rw [← hL1, mem_toList h ha hb hu]
    have m2 : ∀ z, z ∈ v :: l2 ↔ (gamP col fa fb).SameCycle v z := fun z => by
      rw [← hL2, mem_toList h ha hb hv]
    have n1 : (u :: l1).Nodup := hL1 ▸ Equiv.Perm.nodup_toList (gamP col fa fb) u
    have n2 : (v :: l2).Nodup := hL2 ▸ Equiv.Perm.nodup_toList (gamP col fa fb) v
    have c1 : (u :: l1).IsChain H.Adj := hL1 ▸ toList_chain h ha hb hu
    have c2 : (v :: l2).IsChain H.Adj := hL2 ▸ toList_chain h ha hb hv
    refine ⟨(l1, l2), ⟨?_, ?_, (List.isChain_cons.1 c1).2, (List.isChain_cons.1 c2).2, hh1,
      hlast1, hh2, hlast2⟩, ?_, ?_⟩
    · refine List.nodup_append.2 ⟨(List.nodup_cons.1 n1).2, (List.nodup_cons.1 n2).2,
        fun a ha' b hb' e => ?_⟩
      subst e
      exact hnS (((m1 a).1 (List.mem_cons_of_mem _ ha')).trans
        ((m2 a).1 (List.mem_cons_of_mem _ hb')).symm)
    · ext z
      rw [List.mem_toFinset, List.mem_append]
      simp only [Finset.mem_erase]
      constructor
      · rintro (hz | hz)
        · have s := (m1 z).1 (List.mem_cons_of_mem _ hz)
          refine ⟨?_, ?_, sameCycle_mem h ha hb hu s⟩
          · rintro rfl; exact hnS s
          · rintro rfl; exact (List.nodup_cons.1 n1).1 hz
        · have s := (m2 z).1 (List.mem_cons_of_mem _ hz)
          refine ⟨?_, ?_, sameCycle_mem h ha hb hv s⟩
          · rintro rfl; exact (List.nodup_cons.1 n2).1 hz
          · rintro rfl; exact hnS s.symm
      · rintro ⟨k1, k2, k3⟩
        rcases hF z k3 with s | s
        · left
          have := (m1 z).2 s
          rw [List.mem_cons] at this
          exact this.resolve_left k2
        · right
          have := (m2 z).2 s
          rw [List.mem_cons] at this
          exact this.resolve_left k1
    · rw [← hL1]; exact (Equiv.Perm.formPerm_toList _ u).symm
    · rw [← hL2]; exact (Equiv.Perm.formPerm_toList _ v).symm
  · -- from a pair of paths to a colouring
    rintro ⟨l1, l2⟩ hT
    have hT0 := hT
    obtain ⟨hnd, hcov, ch1, ch2, hh1, hlast1, hh2, hlast2⟩ := hT
    dsimp only at *
    have memW : ∀ z, z ∈ l1 ++ l2 ↔ z ∈ (B.erase u).erase v := fun z => by
      rw [← hcov, List.mem_toFinset]
    have hnd' := List.nodup_append.1 hnd
    have hl1 : l1 ≠ [] := ne_nil_of_head? hh1
    have hl2 : l2 ≠ [] := ne_nil_of_head? hh2
    have n1 : (u :: l1).Nodup := List.nodup_cons.2 ⟨fun hm => by
      have := (memW u).1 (List.mem_append_left _ hm); simp at this, hnd'.1⟩
    have n2 : (v :: l2).Nodup := List.nodup_cons.2 ⟨fun hm => by
      have := (memW v).1 (List.mem_append_right _ hm); simp at this, hnd'.2.1⟩
    have sub1 : ∀ z, z ∈ u :: l1 → z ∈ B := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hu
      · have := (memW z).1 (List.mem_append_left _ hz)
        simp only [Finset.mem_erase] at this
        exact this.2.2
    have sub2 : ∀ z, z ∈ v :: l2 → z ∈ B := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hv
      · have := (memW z).1 (List.mem_append_right _ hz)
        simp only [Finset.mem_erase] at this
        exact this.2.2
    have dj : ∀ z, z ∈ u :: l1 → z ∉ v :: l2 := by
      intro z hz hz'
      rcases List.mem_cons.1 hz with rfl | hz
      · rcases List.mem_cons.1 hz' with e | hz'
        · exact huv e
        · have := (memW z).1 (List.mem_append_right _ hz'); simp at this
      · rcases List.mem_cons.1 hz' with rfl | hz'
        · have := (memW z).1 (List.mem_append_left _ hz); simp at this
        · exact hnd'.2.2 z hz z hz' rfl
    have cov : ∀ z ∈ B, z ∈ u :: l1 ∨ z ∈ v :: l2 := by
      intro z hz
      by_cases k1 : z = u
      · exact Or.inl (by simp [k1])
      · by_cases k2 : z = v
        · exact Or.inr (by simp [k2])
        · have := (memW z).2 (Finset.mem_erase.2 ⟨k2, Finset.mem_erase.2 ⟨k1, hz⟩⟩)
          rcases List.mem_append.1 this with k | k
          · exact Or.inl (List.mem_cons_of_mem _ k)
          · exact Or.inr (List.mem_cons_of_mem _ k)
    have len1 : 3 ≤ (u :: l1).length := by
      have := two_le_of_ends hh1 hlast1 hy
      simp only [List.length_cons]; omega
    have len2 : 3 ≤ (v :: l2).length := by
      have := two_le_of_ends hh2 hlast2 hx.symm
      simp only [List.length_cons]; omega
    have ad1 : ∀ w ∈ u :: l1, H.Adj w ((u :: l1).formPerm w) := fun w hw =>
      formPerm_adj _ n1 (List.isChain_cons.2 ⟨fun y hy => by
          rw [hh1] at hy; simp at hy; subst hy; exact adj_uy1, ch1⟩) (by
        intro a b ka kb
        have ka' : a = u := by simpa using ka.symm
        rw [List.getLast?_cons_of_ne_nil hl1, hlast1] at kb
        rw [ka', ← Option.some.inj kb]
        exact adj_uy2.symm) hw
    have ad2 : ∀ w ∈ v :: l2, H.Adj w ((v :: l2).formPerm w) := fun w hw =>
      formPerm_adj _ n2 (List.isChain_cons.2 ⟨fun y hy => by
          rw [hh2] at hy; simp at hy; subst hy; exact adj_vx2, ch2⟩) (by
        intro a b ka kb
        have ka' : a = v := by simpa using ka.symm
        rw [List.getLast?_cons_of_ne_nil hl2, hlast2] at kb
        rw [ka', ← Option.some.inj kb]
        exact adj_vx1.symm) hw
    have π1 : ∀ w ∈ u :: l1, ((u :: l1).formPerm * (v :: l2).formPerm) w =
        (u :: l1).formPerm w := fun w hw => by
      rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem (dj w hw)]
    have π2 : ∀ w ∈ v :: l2, ((u :: l1).formPerm * (v :: l2).formPerm) w =
        (v :: l2).formPerm w := fun w hw => by
      rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem
        (fun hm => dj _ hm (List.formPerm_apply_mem_of_mem hw))]
    obtain ⟨⟨r, p, q⟩, hEC, hπ⟩ := ec_of_perm h ((u :: l1).formPerm * (v :: l2).formPerm)
      (fun w hw => by
        rcases cov w hw with k | k
        · rw [π1 w k]; exact ad1 w k
        · rw [π2 w k]; exact ad2 w k)
      (fun w hw => by
        rcases cov w hw with k | k
        · rw [π1 w k]; exact sub1 _ (List.formPerm_apply_mem_of_mem k)
        · rw [π2 w k]; exact sub2 _ (List.formPerm_apply_mem_of_mem k))
      (fun w hw => by
        rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem fun hm => hw (sub2 w hm),
          List.formPerm_apply_of_notMem fun hm => hw (sub1 w hm)])
      (fun w hw => by
        rcases cov w hw with k | k
        · rw [π1 w k, π1 _ (List.formPerm_apply_mem_of_mem k)]
          exact formPerm_sq_ne _ n1 len1 k
        · rw [π2 w k, π2 _ (List.formPerm_apply_mem_of_mem k)]
          exact formPerm_sq_ne _ n2 len2 k)
    dsimp only at hπ
    have hEC0 := hEC
    obtain ⟨hr, hp, hq, hd⟩ := hEC
    dsimp only at hr hp hq hd
    have gu := gam_true h hp hq hcu
    have gv := gam_false h hp hq hcv
    rw [hπ] at gu gv
    have hu1 : u ∈ u :: l1 := by simp
    have hv2 : v ∈ v :: l2 := by simp
    have πu : ((u :: l1).formPerm * (v :: l2).formPerm) u = y1 := by
      rw [π1 u hu1]
      obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl1
      have hc : c = y1 := by simpa using hh1
      subst hc
      exact List.formPerm_apply_head u c _ n1
    have πv : ((u :: l1).formPerm * (v :: l2).formPerm) v = x2 := by
      rw [π2 v hv2]
      obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl2
      have hc : c = x2 := by simpa using hh2
      subst hc
      exact List.formPerm_apply_head v c _ n2
    have last1 : (u :: l1).getLast (List.cons_ne_nil u l1) = y2 := by
      have := List.getLast?_eq_some_getLast (List.cons_ne_nil u l1)
      rw [List.getLast?_cons_of_ne_nil hl1, hlast1] at this
      exact (Option.some.inj this).symm
    have last2 : (v :: l2).getLast (List.cons_ne_nil v l2) = x1 := by
      have := List.getLast?_eq_some_getLast (List.cons_ne_nil v l2)
      rw [List.getLast?_cons_of_ne_nil hl2, hlast2] at this
      exact (Option.some.inj this).symm
    have πy2 : ((u :: l1).formPerm * (v :: l2).formPerm) y2 = u := by
      have hm : y2 ∈ u :: l1 := by rw [← last1]; exact List.getLast_mem _
      rw [π1 y2 hm]
      have := List.formPerm_apply_getLast u l1
      rwa [last1] at this
    have πx1 : ((u :: l1).formPerm * (v :: l2).formPerm) x1 = v := by
      have hm : x1 ∈ v :: l2 := by rw [← last2]; exact List.getLast_mem _
      rw [π2 x1 hm]
      have := List.formPerm_apply_getLast v l2
      rwa [last2] at this
    have pu : p u = y1 := gu.1.symm.trans πu
    have qu : q u = y2 := by
      rw [← gu.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πy2.symm
    have qv : q v = x2 := gv.1.symm.trans πv
    have pv : p v = x1 := by
      rw [← gv.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πx1.symm
    have ru : r u = v := ec_third (φ := (r, p, q)) hEC0 hu
      (by rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pu qu
    have rv : r v = u := ec_third (φ := (r, p, q)) hEC0 hv
      (by rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pv qv
    have hdis : ((u :: l1).formPerm).Disjoint ((v :: l2).formPerm) := by
      intro w
      by_cases hw : w ∈ u :: l1
      · exact Or.inr (List.formPerm_apply_of_notMem (dj w hw))
      · exact Or.inl (List.formPerm_apply_of_notMem hw)
    have hcomm := hdis.commute
    have cy1 : ((u :: l1).formPerm * (v :: l2).formPerm).cycleOf u = (u :: l1).formPerm := by
      rw [Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hcomm u
        (List.formPerm_apply_of_notMem (dj u hu1)),
        (List.isCycle_formPerm n1 (by omega)).cycleOf_eq (ad1 u hu1).ne']
    have cy2 : ((u :: l1).formPerm * (v :: l2).formPerm).cycleOf v = (v :: l2).formPerm := by
      rw [hcomm.eq, Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hcomm.symm v
        (List.formPerm_apply_of_notMem fun hm => dj v hm hv2),
        (List.isCycle_formPerm n2 (by omega)).cycleOf_eq (ad2 v hv2).ne']
    refine ⟨(p, q, r), ⟨⟨⟨hp, hq, hr, fun w hw => ⟨(hd w hw).2.2, (hd w hw).1.symm,
      (hd w hw).2.1.symm⟩⟩, pu, qu, ru, pv, qv, rv⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      rw [hπ]
      rcases cov z hz with k | k
      · left
        by_contra hs
        have := Equiv.Perm.cycleOf_apply ((u :: l1).formPerm * (v :: l2).formPerm) u z
        rw [ite_eq_right hs, cy1] at this
        exact (ad1 z k).ne' this
      · right
        by_contra hs
        have := Equiv.Perm.cycleOf_apply ((u :: l1).formPerm * (v :: l2).formPerm) v z
        rw [ite_eq_right hs, cy2] at this
        exact (ad2 z k).ne' this
    · rw [hπ]
      intro hs
      have := Equiv.Perm.cycleOf_apply ((u :: l1).formPerm * (v :: l2).formPerm) u v
      rw [ite_eq_left hs, cy1, List.formPerm_apply_of_notMem (fun hm => dj v hm hv2), πv] at this
      exact adj_vx2.ne this
    · rw [hπ]; exact cy1
    · rw [hπ]; exact cy2
  · -- the pair of paths is determined
    rintro φ - ⟨l1, l2⟩ hT ⟨l1', l2'⟩ hT' r1 r2
    obtain ⟨hnd, hcov, -, -, hh1, -, hh2, -⟩ := hT
    obtain ⟨hnd', hcov', -, -, hh1', -, hh2', -⟩ := hT'
    dsimp only at *
    have nu : ∀ {k1 k2 : List V}, (k1 ++ k2).toFinset = (B.erase u).erase v →
        (k1 ++ k2).Nodup → (u :: k1).Nodup ∧ (v :: k2).Nodup := by
      intro k1 k2 hc hn
      have memW : ∀ z, z ∈ k1 ++ k2 ↔ z ∈ (B.erase u).erase v := fun z => by
        rw [← hc, List.mem_toFinset]
      have hn' := List.nodup_append.1 hn
      exact ⟨List.nodup_cons.2 ⟨fun hm => by
          have := (memW u).1 (List.mem_append_left _ hm); simp at this, hn'.1⟩,
        List.nodup_cons.2 ⟨fun hm => by
          have := (memW v).1 (List.mem_append_right _ hm); simp at this, hn'.2.1⟩⟩
    have e1 := formPerm_inj_cons (nu hcov hnd).1 (nu hcov' hnd').1 (ne_nil_of_head? hh1)
      (ne_nil_of_head? hh1') (r1.1.symm.trans r2.1)
    have e2 := formPerm_inj_cons (nu hcov hnd).2 (nu hcov' hnd').2 (ne_nil_of_head? hh2)
      (ne_nil_of_head? hh2') (r1.2.symm.trans r2.2)
    rw [e1, e2]
  · -- the colouring is determined
    rintro ⟨l1, l2⟩ - ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, -⟩, hF, hnS⟩ ⟨fa', fb', fc'⟩
      ⟨⟨⟨ha', hb', hc', hd'⟩, -⟩, hF', hnS'⟩ r1 r2
    dsimp only at *
    have hg : gamP col fa fb = gamP col fa' fb' := by
      rw [two_cycles h ha hb hF hnS, two_cycles h ha' hb' hF' hnS', r1.1, r1.2, r2.1, r2.2]
    have := ec_ext (φ := (fc, fa, fb)) (φ' := (fc', fa', fb')) h
      ⟨hc, ha, hb, fun w hw => ⟨(hd w hw).2.1.symm, (hd w hw).2.2.symm, (hd w hw).1⟩⟩
      ⟨hc', ha', hb', fun w hw => ⟨(hd' w hw).2.1.symm, (hd' w hw).2.2.symm, (hd' w hw).1⟩⟩ hg
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, this.2.2, this.1⟩

/-! ### Lemma R11 -/

lemma lemma9_aux {m : ℕ} (h : CB H B col) (hu : u ∈ B) (hv : v ∈ B) (hcu : col u = true)
    (hNu : nb H B u = {v, y1, y2}) (hNv : nb H B v = {u, x1, x2}) (hvy1 : v ≠ y1)
    (hvy2 : v ≠ y2) (hy : y1 ≠ y2) (hx : x1 ≠ x2) (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) x1 x2 y1 y2 ≡
      m * P H ((B.erase u).erase v) x2 y2 + P H ((B.erase u).erase v) x1 y1 [MOD 2] := by
  have adj_uv : H.Adj u v := nb_adj (show v ∈ nb H B u by rw [hNu]; simp)
  have hcv : col v = false := by
    have := h.bip u hu v hv adj_uv
    rw [hcu] at this
    cases hc : col v
    · rfl
    · exact absurd hc.symm this
  have key := colour_count (u := u) (v := v) (x1 := x1) (x2 := x2) (y1 := y1) (y2 := y2)
    h hm hu hv hcv
  rw [bridge_C h hu hv hcu hcv hNu hNv adj_uv.ne hy hx,
    bridge_A h hu hv hcu hcv hNu hNv adj_uv.ne hvy2,
    ncard_rotB (fun g => Fx B u v g),
    bridge_A h hu hv hcu hcv (by rw [hNu, Finset.pair_comm y1 y2])
      (by rw [hNv, Finset.pair_comm x1 x2]) adj_uv.ne hvy1] at key
  rw [Cv_swap H _ y1 y2 x2 x1, Cv_rev1 H _ x2 x1 y1 y2, P_comm H _ y2 x2, P_comm H _ y1 x1] at key
  exact key

/-- **Lemma R11.** For an edge `uv` of a cubic bipartite graph with `2m` vertices, the number
`D = R_=` of pairs of paths that cover `G − u − v` and join `x1` to `x2` and `y1` to `y2`
satisfies `D ≡ m · P(x2, y2) + P(x1, y1)` modulo 2, where `P` counts Hamiltonian paths of
`G − u − v`. -/
theorem lemma9 {m : ℕ} (h : CB H B col) (c : Cfg (col := col) H B u v x1 x2 y1 y2)
    (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) x1 x2 y1 y2 ≡
      m * P H ((B.erase u).erase v) x2 y2 + P H ((B.erase u).erase v) x1 y1 [MOD 2] := by
  have h' : CB H B (fun w => col w == col u) := by
    refine ⟨h.cubic, fun a ha b hb hab => ?_⟩
    have := h.bip a ha b hb hab
    cases h1 : col a <;> cases h2 : col b <;> cases h3 : col u <;> simp_all
  exact lemma9_aux h' c.mu c.mv (by simp) c.hu c.hv c.vy1 c.vy2 c.y12 c.x12 hm

end Research.Projects.HamiltonianCyclesMod4

end
