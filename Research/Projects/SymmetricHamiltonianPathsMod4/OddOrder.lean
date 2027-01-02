/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Bridge

/-!
# The sum `Θ_M` for a symmetric matrix of odd order with square zero

If `M² = 0`, the order of `M` is `2 ρ + 1` with `ρ = rank M`, and `ρ` is even, then
`Θ_M(a, b) = 0` for all distinct `u`, `v`, `a`, `b` (Theorem 12.3 of the attempt record). The
terms of `Θ_M` are expressed by information sets of the extended code, which is self-dual of length
`2 (ρ + 1)`, and the statement is then a case of `even_card_pairSets_filter`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SymmetricHamiltonianPathsMod4

open Equiv Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V (ZMod 2)}

lemma up_insert (x : V) (S : Finset V) : up (insert x S) = insert (some x) (up S) := by
  simp [up, Finset.map_insert]

/-- The condition on the two words of `I ∪ {a}` and `I ∪ {w}` that selects the terms of `Θ_M`. -/
def thetaCond (u v b : V) (r r' : Option V → ZMod 2) : Prop :=
  r' (some b) = 1 ∧ r (some v) = 1 ∧
    r (some b) * r' (some u) + r (some u) * r' (some b) = 1

lemma theta_term_iff (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ + 1) {u v a b : V} (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hab : a ≠ b) {I : Finset V} (ha : a ∉ I) (hb : b ∉ I) (hu : u ∉ I)
    (hv : v ∉ I) :
    (blk (twist M u v a b) (insert a I)).det ≠ 0 ↔
      up I ∈ pairSets (extC (rowC M)) (ρ + 1) (some a) none ∧
        thetaCond u v b (cw (extC (rowC M)) (insert (some a) (up I)))
          (cw (extC (rowC M)) (insert none (up I))) := by
  have hD : SelfDual (extC (rowC M)) (ρ + 1) := selfDual_extC (orth_rowC hM h2) hr hK
  have hvS : v ∉ insert a I := by simp [hva, hv]
  have hfr : Module.finrank (ZMod 2) (rowC M) = ρ := hr
  have hSb : (insert a I).map (swap a b).toEmbedding = insert b I := by
    ext y
    rw [mem_map_swap, Finset.mem_insert, Finset.mem_insert]
    by_cases h1 : y = a
    · subst h1; simp [hb, hab, hab.symm, ha]
    by_cases h3 : y = b
    · subst h3; simp
    rw [swap_apply_of_ne_of_ne h1 h3]; simp [h1, h3]
  have hcard : (insert a I).card = ρ →
      ((blk (twist M u v a b) (insert a I)).det ≠ 0 ↔
        Info (extC (rowC M)) (insert none (insert (some a) (up I))) ∧
        Info (extC (rowC M)) (insert (some b) (insert none (up I))) ∧
        Info (extC (rowC M)) (insert (some v) (insert (some a) (up I))) ∧
        Info (extC (rowC M)) (insert (some b) (insert (some u) (up I)))) := by
    intro hc
    have hcb : (insert b I).card = ρ := by
      rw [Finset.card_insert_of_notMem ha] at hc
      rw [Finset.card_insert_of_notMem hb, hc]
    have huS : u ∉ insert a I := by simp [hua, hu]
    have huS' : u ∉ insert b I := by simp [hub, hu]
    have hmap : (insert a I)ᶜ.map (swap a b).toEmbedding = (insert b I)ᶜ := by
      rw [← hSb]
      ext y
      rw [mem_map_swap, Finset.mem_compl, Finset.mem_compl, mem_map_swap]
    have c1 : ((insert a I)ᶜ.erase v).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hvS), Finset.card_compl, hc, hK]; omega
    have c2 : ((insert b I)ᶜ.erase u).card = ρ := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 huS'), Finset.card_compl, hcb, hK]; omega
    have e1 : ((insert a I)ᶜ.erase v)ᶜ = insert v (insert a I) := by
      rw [Finset.compl_erase, compl_compl]
    have e2 : ((insert b I)ᶜ.erase u)ᶜ = insert b (insert u I) := by
      rw [Finset.compl_erase, compl_compl, Finset.insert_comm]
    rw [det_blk_twist_iff hvS hua hub, hSb, hmap, nons_iff_info hM (hc.trans hfr.symm)
      (hcb.trans hfr.symm), nons_iff_info hM (c1.trans hfr.symm) (c2.trans hfr.symm),
      info_compl_up hD (R := (insert a I)ᶜ.erase v),
      info_compl_up hD (R := (insert b I)ᶜ.erase u), e1, e2,
      ← info_up (S := insert a I), ← info_up (S := insert b I)]
    simp only [up_insert]
    rw [Finset.insert_comm none (some b)]
    exact ⟨fun ⟨⟨k1, k2⟩, _, k3, k4⟩ => ⟨k1, k2, k3, k4⟩,
      fun ⟨k1, k2, k3, k4⟩ => ⟨⟨k1, k2⟩, huS, k3, k4⟩⟩
  have hcond : up I ∈ pairSets (extC (rowC M)) (ρ + 1) (some a) none →
      (thetaCond u v b (cw (extC (rowC M)) (insert (some a) (up I)))
          (cw (extC (rowC M)) (insert none (up I))) ↔
        Info (extC (rowC M)) (insert (some b) (insert none (up I))) ∧
        Info (extC (rowC M)) (insert (some v) (insert (some a) (up I))) ∧
        Info (extC (rowC M)) (insert (some b) (insert (some u) (up I)))) := by
    intro hJ
    have k1 : some b ∉ insert none (up I) := by simp [some_mem_up, hb]
    have k2 : some v ∉ insert (some a) (up I) := by simp [some_mem_up, hv, hva]
    have k3 := info_iff_bracket (by simp) hJ (x := some b) (y := some u)
      (fun k => hb (some_mem_up.1 k)) (fun k => hu (some_mem_up.1 k)) (by simpa using hub.symm)
    rw [thetaCond, k3, cw_eq_one_iff, cw_eq_one_iff]
    exact ⟨fun ⟨h1, h3, h4⟩ => ⟨h1.2, h3.2, h4⟩, fun ⟨h1, h3, h4⟩ => ⟨⟨k1, h1⟩, ⟨k2, h3⟩, h4⟩⟩
  constructor
  · intro h
    have hc : (insert a I).card = ρ := by
      have := theta_term_rank M hvS h
      omega
    obtain ⟨i1, i2, i3, i4⟩ := (hcard hc).1 h
    have hJ : up I ∈ pairSets (extC (rowC M)) (ρ + 1) (some a) none := by
      refine mem_pairSets.2 ⟨by simpa [some_mem_up] using ha, none_notMem_up, ?_, i1⟩
      rw [Finset.card_insert_of_notMem ha] at hc
      rw [card_up, ← hc]
    exact ⟨hJ, (hcond hJ).2 ⟨i2, i3, i4⟩⟩
  · rintro ⟨hJ, h⟩
    obtain ⟨_, _, k3, k4⟩ := mem_pairSets.1 hJ
    have hc : (insert a I).card = ρ := by
      rw [card_up] at k3
      rw [Finset.card_insert_of_notMem ha]; omega
    exact (hcard hc).2 ⟨k4, (hcond hJ).1 h⟩

open Classical in
/-- `Θ_M(a, b) = 0` if `M² = 0`, the order of `M` is `2 · rank M + 1`, and the number of the sets
that correspond to the terms of `Θ_M` is even. -/
lemma theta_eq_zero_of_even_card (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ + 1) {u v a b : V} (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hab : a ≠ b)
    (hev : Even ((pairSets (extC (rowC M)) (ρ + 1) (some a) none).filter fun J =>
      thetaCond u v b (cw (extC (rowC M)) (insert (some a) J))
        (cw (extC (rowC M)) (insert none J))).card) : theta M u v a b = 0 := by
  have h01 : ∀ x : ZMod 2, x = if x ≠ 0 then 1 else 0 := by decide
  rw [theta, Finset.sum_congr rfl fun S _ => h01 _, Finset.sum_boole, ZMod.natCast_eq_zero_iff,
    ← even_iff_two_dvd]
  convert hev using 1
  refine Finset.card_nbij' (fun S => up (S.erase a)) (fun J => insert a (Finset.eraseNone J))
    ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hdet⟩ := Finset.mem_filter.1 hS
    obtain ⟨haS, hbS, hvS⟩ := (Finset.mem_filter.1 hS).2
    have huS := ((det_blk_twist_iff hvS hua hub).1 hdet).2.1
    have n : ∀ x, x ∉ S → x ∉ S.erase a := fun x hx k => hx (Finset.mem_of_mem_erase k)
    rw [← Finset.insert_erase haS] at hdet
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ((theta_term_iff hM h2 hr hK hua hub hva hab
      (Finset.notMem_erase _ _) (n b hbS) (n u huS) (n v hvS)).1 hdet))
  · intro J hJ
    obtain ⟨hJ, hc⟩ := Finset.mem_filter.1 hJ
    obtain ⟨ja, jn, _⟩ := mem_pairSets.1 hJ
    have hup : up (Finset.eraseNone J) = J := by
      ext o
      cases o with
      | none => simp [up, jn]
      | some x => simp [some_mem_up]
    obtain ⟨⟨_, _, w1⟩, _, _, w2⟩ := pair_words (by simp) hJ
    have na : a ∉ Finset.eraseNone J := by simpa using ja
    have nb : b ∉ Finset.eraseNone J := fun k => by
      have := w2 (some b) (by simpa using k)
      rw [hc.1] at this; exact one_ne_zero this
    have nv : v ∉ Finset.eraseNone J := fun k => by
      have := w1 (some v) (by simpa using k)
      rw [hc.2.1] at this; exact one_ne_zero this
    have nu : u ∉ Finset.eraseNone J := fun k => by
      have k' : some u ∈ J := by simpa using k
      have := hc.2.2
      rw [w1 _ k', w2 _ k', mul_zero, zero_mul, add_zero] at this
      exact zero_ne_one this
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_insert_self _ _, by simp [hab.symm, nb], by simp [hva, nv]⟩, ?_⟩)
    refine (theta_term_iff hM h2 hr hK hua hub hva hab na nb nu nv).2 ?_
    rw [hup]
    exact ⟨hJ, hc⟩
  · intro S hS
    have haS := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1
    have : Finset.eraseNone (up (S.erase a)) = S.erase a := by
      ext x; simp [some_mem_up]
    change insert a (Finset.eraseNone (up (S.erase a))) = S
    rw [this, Finset.insert_erase haS]
  · intro J hJ
    obtain ⟨ja, jn, _⟩ := mem_pairSets.1 (Finset.mem_filter.1 hJ).1
    change up ((insert a (Finset.eraseNone J)).erase a) = J
    rw [Finset.erase_insert (by simpa using ja)]
    ext o
    cases o with
    | none => simp [up, jn]
    | some x => simp [some_mem_up]

/-- **Theorem 12.3**: `Θ_M(a, b) = 0` if `M² = 0`, the order of `M` is `2 · rank M + 1`, and
`rank M` is even. -/
theorem theta_eq_zero_of_odd (hM : Mᵀ = M) (h2 : M * M = 0) {ρ : ℕ} (hr : M.rank = ρ)
    (hK : Fintype.card V = 2 * ρ + 1) (hρ : Even ρ) {u v a b : V} (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hab : a ≠ b) : theta M u v a b = 0 := by
  classical
  refine theta_eq_zero_of_even_card hM h2 hr hK hua hub hva hab ?_
  convert even_card_pairSets_filter (selfDual_extC (orth_rowC hM h2) hr hK) hρ.add_one
    (by simp : (some a : Option V) ≠ none) (thetaCond u v b)

end Research.Projects.SymmetricHamiltonianPathsMod4
