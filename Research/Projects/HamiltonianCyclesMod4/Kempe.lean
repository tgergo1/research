/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Reduction

/-!
# Edge colourings, alternating permutations and Kempe swaps (for Lemma R11)

An edge colouring of a cubic bipartite graph on the active set `B` is a triple of
*matching functions* `fa, fb, fc : V → V`: involutions that send every vertex of `B` to a
neighbour in `B` and fix the vertices outside `B`, with three different values at every
vertex of `B`. For two of them, `gamP col p q` is the permutation that follows `p` from the
vertices with `col = true` and `q` from the others; its cycles are the cycles of the
2-factor formed by the two matchings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {col : V → Bool}
  {u v w z t x1 x2 y1 y2 : V} {p q r : V → V}

/-- A matching function of `H[B]`: a perfect matching written as an involution. -/
structure MF (H : SimpleGraph V) (B : Finset V) (p : V → V) : Prop where
  mem : ∀ v ∈ B, p v ∈ B
  adj : ∀ v ∈ B, H.Adj v (p v)
  inv : ∀ v, p (p v) = v
  out : ∀ v, v ∉ B → p v = v

lemma MF.flip (hp : MF H B p) (h : CB H B col) (hv : v ∈ B) : col (p v) = !col v := by
  have := h.bip v hv (p v) (hp.mem v hv) (hp.adj v hv)
  cases h1 : col v <;> cases h2 : col (p v) <;> simp_all

lemma MF.ne (hp : MF H B p) (hv : v ∈ B) : p v ≠ v := (hp.adj v hv).ne'

/-- Follow `p` from the vertices of colour `true` and `q` from the others. -/
def gam (col : V → Bool) (p q : V → V) (v : V) : V := if col v then p v else q v

lemma gam_gam (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (v : V) :
    gam col q p (gam col p q v) = v := by
  by_cases hv : v ∈ B
  · cases hc : col v <;> simp [gam, hc, hq.flip h hv, hp.flip h hv, hp.inv, hq.inv]
  · simp [gam, hp.out v hv, hq.out v hv]

/-- The alternating permutation of two matching functions. -/
def gamP (col : V → Bool) (p q : V → V) : Equiv.Perm V :=
  if h : (∀ v, gam col q p (gam col p q v) = v) ∧ (∀ v, gam col p q (gam col q p v) = v) then
    ⟨gam col p q, gam col q p, h.1, h.2⟩ else 1

lemma gamP_apply (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (v : V) :
    gamP col p q v = gam col p q v := by
  rw [gamP, dite_eq_left ⟨gam_gam h hp hq, gam_gam h hq hp⟩]; rfl

lemma gamP_inv_apply (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (v : V) :
    (gamP col p q)⁻¹ v = gam col q p v := by
  rw [gamP, dite_eq_left ⟨gam_gam h hp hq, gam_gam h hq hp⟩]; rfl

lemma gamP_inv (h : CB H B col) (hp : MF H B p) (hq : MF H B q) :
    (gamP col p q)⁻¹ = gamP col q p := by
  ext v; rw [gamP_inv_apply h hp hq, gamP_apply h hq hp]

lemma gamP_adj (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : w ∈ B) :
    H.Adj w (gamP col p q w) := by
  rw [gamP_apply h hp hq]; unfold gam; split_ifs
  exacts [hp.adj w hw, hq.adj w hw]

lemma gamP_mem (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : w ∈ B) :
    gamP col p q w ∈ B := by
  rw [gamP_apply h hp hq]; unfold gam; split_ifs
  exacts [hp.mem w hw, hq.mem w hw]

lemma gamP_out (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : w ∉ B) :
    gamP col p q w = w := by
  rw [gamP_apply h hp hq]; unfold gam; split_ifs
  exacts [hp.out w hw, hq.out w hw]

lemma gamP_ne (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : w ∈ B) :
    gamP col p q w ≠ w := (gamP_adj h hp hq hw).ne'

lemma gamP_support (h : CB H B col) (hp : MF H B p) (hq : MF H B q) :
    (gamP col p q).support = B := by
  ext w
  rw [Equiv.Perm.mem_support]
  by_cases hw : w ∈ B
  · simp [hw, gamP_ne h hp hq hw]
  · simp [hw, gamP_out h hp hq hw]

lemma sameCycle_mem (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hw : w ∈ B)
    (hs : (gamP col p q).SameCycle w t) : t ∈ B := by
  by_contra ht
  exact gamP_ne h hp hq hw (hs.apply_eq_self_iff.2 (gamP_out h hp hq ht))

/-! ### The product of the three signs -/

lemma sign_invol {m : ℕ} (σ : Equiv.Perm V) (h2 : ∀ v, σ (σ v) = v) (hs : σ.support = B)
    (hm : B.card = 2 * m) (hB : B.Nonempty) : Equiv.Perm.sign σ = (-1) ^ m := by
  have h1 : σ ≠ 1 := by
    rintro rfl
    rw [Equiv.Perm.support_one] at hs
    rw [← hs] at hB
    exact Finset.not_nonempty_empty hB
  have hpow : σ ^ 2 = 1 := by
    ext v; simp [pow_two, h2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf σ = 2 := orderOf_eq_prime hpow h1
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [ho]; exact Nat.prime_two)
  have hsum := σ.sum_cycleType
  rw [hn, ho, Multiset.sum_replicate, hs, hm, smul_eq_mul] at hsum
  have hnm : n + 1 = m := by omega
  rw [Equiv.Perm.sign_of_cycleType, hn, ho, Multiset.sum_replicate, Multiset.card_replicate,
    smul_eq_mul, hnm, pow_add, pow_mul]
  simp

lemma gam_triple {fa fb fc : V → V} (h : CB H B col) (ha : MF H B fa) (hb : MF H B fb)
    (hc : MF H B fc) (v : V) :
    gam col fa fb (gam col fc fa (gam col fb fc v)) = fb v := by
  by_cases hv : v ∈ B
  · cases hcv : col v <;>
      simp [gam, hcv, ha.flip h hv, hb.flip h hv, hc.flip h hv, ha.inv, hb.inv, hc.inv,
        ha.flip h (hb.mem v hv), hb.flip h hv]
  · simp [gam, ha.out v hv, hb.out v hv, hc.out v hv]

/-- The sign rule: the three alternating permutations of an edge colouring have signs with
product `(-1)^m`, where `2m` is the number of vertices. -/
theorem sign_triple {fa fb fc : V → V} {m : ℕ} (h : CB H B col) (ha : MF H B fa)
    (hb : MF H B fb) (hc : MF H B fc) (hm : B.card = 2 * m) (hB : B.Nonempty) :
    Equiv.Perm.sign (gamP col fa fb) * Equiv.Perm.sign (gamP col fa fc) *
      Equiv.Perm.sign (gamP col fb fc) = (-1) ^ m := by
  have hinv : Function.Involutive fb := hb.inv
  have e : gamP col fa fb * (gamP col fa fc)⁻¹ * gamP col fb fc =
      Function.Involutive.toPerm fb hinv := by
    ext v
    simp only [Equiv.Perm.mul_apply, gamP_apply h ha hb, gamP_inv_apply h ha hc,
      gamP_apply h hb hc, Function.Involutive.coe_toPerm]
    exact gam_triple h ha hb hc v
  have hs : (Function.Involutive.toPerm fb hinv).support = B := by
    ext w
    rw [Equiv.Perm.mem_support, Function.Involutive.coe_toPerm]
    by_cases hw : w ∈ B
    · simp [hw, hb.ne hw]
    · simp [hw, hb.out w hw]
  have := congrArg Equiv.Perm.sign e
  rw [map_mul, map_mul, Equiv.Perm.sign_inv,
    sign_invol _ (fun v => hb.inv v) hs hm hB] at this
  exact this

/-! ### Reversing one cycle of a permutation -/

section perm

variable {g g' : Equiv.Perm V}

lemma same_inv_right : g.SameCycle z (g⁻¹ w) ↔ g.SameCycle z w := by
  have := Equiv.Perm.sameCycle_apply_right (f := g) (x := z) (y := g⁻¹ w)
  simp

lemma kempe_pow (hg' : ∀ w, g' w = if g.SameCycle z w then g⁻¹ w else g w) (n : ℕ) :
    ∀ w, (g.SameCycle z w → (g' ^ n) w = ((g⁻¹) ^ n) w) ∧
      (¬ g.SameCycle z w → (g' ^ n) w = (g ^ n) w) := by
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    constructor
    · intro hw
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg' w, ite_eq_left hw]
      exact (ih _).1 (same_inv_right.2 hw)
    · intro hw
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg' w, ite_eq_right hw]
      exact (ih _).2 (fun h => hw (Equiv.Perm.sameCycle_apply_right.1 h))

lemma kempe_same (hg' : ∀ w, g' w = if g.SameCycle z w then g⁻¹ w else g w) (w t : V) :
    g'.SameCycle w t ↔ g.SameCycle w t := by
  by_cases hw : g.SameCycle z w
  · constructor
    · intro hs
      obtain ⟨i, -, -, hi⟩ := hs.exists_pow_eq g'
      rw [(kempe_pow hg' i w).1 hw] at hi
      rw [← Equiv.Perm.sameCycle_inv]
      exact ⟨i, by simpa using hi⟩
    · intro hs
      obtain ⟨i, -, -, hi⟩ := (Equiv.Perm.sameCycle_inv.2 hs).exists_pow_eq g⁻¹
      rw [← (kempe_pow hg' i w).1 hw] at hi
      exact ⟨i, by simpa using hi⟩
  · constructor
    · intro hs
      obtain ⟨i, -, -, hi⟩ := hs.exists_pow_eq g'
      rw [(kempe_pow hg' i w).2 hw] at hi
      exact ⟨i, by simpa using hi⟩
    · intro hs
      obtain ⟨i, -, -, hi⟩ := hs.exists_pow_eq g
      rw [← (kempe_pow hg' i w).2 hw] at hi
      exact ⟨i, by simpa using hi⟩

lemma kempe_sign (hg' : ∀ w, g' w = if g.SameCycle z w then g⁻¹ w else g w) :
    Equiv.Perm.sign g' = Equiv.Perm.sign g := by
  have e : g' * g.cycleOf z * g.cycleOf z = g := by
    ext w
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.cycleOf_apply]
    by_cases hw : g.SameCycle z w
    · rw [ite_eq_left hw, ite_eq_left (Equiv.Perm.sameCycle_apply_right.2 hw), hg',
        ite_eq_left (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.sameCycle_apply_right.2 hw))]
      simp
    · rw [ite_eq_right hw, ite_eq_right hw, hg', ite_eq_right hw]
  have := congrArg Equiv.Perm.sign e
  rw [map_mul, map_mul, mul_assoc, Int.units_mul_self, mul_one] at this
  exact this

end perm

/-! ### The Kempe swap on a pair of matching functions -/

/-- A fixed choice of an element of a nonempty set. -/
def ch (u : V) (T : Finset V) : V := if h : T.Nonempty then h.choose else u

lemma ch_mem {T : Finset V} (h : T.Nonempty) : ch u T ∈ T := by
  rw [ch, dite_eq_left h]; exact h.choose_spec

lemma MF_ksw {S : V → Prop} [DecidablePred S] (hp : MF H B p) (hq : MF H B q)
    (hS : ∀ w, S w → S (p w) ∧ S (q w)) : MF H B (fun w => if S w then q w else p w) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w => ?_, fun w hw => ?_⟩
  · split_ifs
    exacts [hq.mem w hw, hp.mem w hw]
  · split_ifs
    exacts [hq.adj w hw, hp.adj w hw]
  · by_cases hw : S w
    · rw [ite_eq_left hw, ite_eq_left (hS w hw).2, hq.inv]
    · have : ¬ S (p w) := fun h' => hw (by have := (hS _ h').1; rwa [hp.inv] at this)
      rw [ite_eq_right hw, ite_eq_right this, hp.inv]
  · split_ifs
    exacts [hq.out w hw, hp.out w hw]

/-- The vertices of `B` on a cycle of the alternating permutation that avoids `u` and `v`. -/
def TT (col : V → Bool) (B : Finset V) (u v : V) (p q : V → V) : Finset V :=
  B.filter fun z => ¬ (gamP col p q).SameCycle u z ∧ ¬ (gamP col p q).SameCycle v z

/-- The Kempe swap, first function: exchange `p` and `q` on the chosen cycle. -/
def kp (col : V → Bool) (B : Finset V) (u v : V) (p q : V → V) (w : V) : V :=
  if (gamP col p q).SameCycle (ch u (TT col B u v p q)) w then q w else p w

/-- The Kempe swap, second function. -/
def kq (col : V → Bool) (B : Finset V) (u v : V) (p q : V → V) (w : V) : V :=
  if (gamP col p q).SameCycle (ch u (TT col B u v p q)) w then p w else q w

section pair

variable (h : CB H B col) (hp : MF H B p) (hq : MF H B q) (hT : (TT col B u v p q).Nonempty)

include hT in
lemma zz_spec : ch u (TT col B u v p q) ∈ B ∧
    ¬ (gamP col p q).SameCycle u (ch u (TT col B u v p q)) ∧
    ¬ (gamP col p q).SameCycle v (ch u (TT col B u v p q)) := by
  have := ch_mem (u := u) hT
  rw [TT, Finset.mem_filter] at this
  exact this

include h hp hq in
lemma same_pq {z : V} (hs : (gamP col p q).SameCycle z w) :
    (gamP col p q).SameCycle z (p w) ∧ (gamP col p q).SameCycle z (q w) := by
  by_cases hw : w ∈ B
  · have e1 := gamP_apply h hp hq w
    have e2 := gamP_inv_apply h hp hq w
    unfold gam at e1 e2
    cases hc : col w
    · rw [hc] at e1 e2
      simp only [Bool.false_eq_true, ite_false] at e1 e2
      exact ⟨by rw [← e2]; exact same_inv_right.2 hs,
        by rw [← e1]; exact Equiv.Perm.sameCycle_apply_right.2 hs⟩
    · rw [hc] at e1 e2
      simp only [ite_true] at e1 e2
      exact ⟨by rw [← e1]; exact Equiv.Perm.sameCycle_apply_right.2 hs,
        by rw [← e2]; exact same_inv_right.2 hs⟩
  · rw [hp.out w hw, hq.out w hw]; exact ⟨hs, hs⟩

include h hp hq in
lemma MF_kp : MF H B (kp col B u v p q) :=
  MF_ksw hp hq fun w hs => same_pq h hp hq hs

include h hp hq in
lemma MF_kq : MF H B (kq col B u v p q) :=
  MF_ksw hq hp fun w hs => (same_pq h hp hq hs).symm

include h hp hq in
lemma gamP_kp (w : V) : gamP col (kp col B u v p q) (kq col B u v p q) w =
    if (gamP col p q).SameCycle (ch u (TT col B u v p q)) w then (gamP col p q)⁻¹ w
    else gamP col p q w := by
  rw [gamP_apply h (MF_kp h hp hq) (MF_kq h hp hq), gamP_inv_apply h hp hq, gamP_apply h hp hq]
  unfold gam kp kq
  split_ifs <;> rfl

include h hp hq in
lemma TT_kp : TT col B u v (kp col B u v p q) (kq col B u v p q) = TT col B u v p q := by
  unfold TT
  apply Finset.filter_congr
  intro z _
  rw [kempe_same (gamP_kp h hp hq), kempe_same (gamP_kp h hp hq)]

include h hp hq in
lemma kp_kp : kp col B u v (kp col B u v p q) (kq col B u v p q) = p ∧
    kq col B u v (kp col B u v p q) (kq col B u v p q) = q := by
  have e1 : ∀ p' q' : V → V, ∀ w, kp col B u v p' q' w =
      if (gamP col p' q').SameCycle (ch u (TT col B u v p' q')) w then q' w else p' w :=
    fun _ _ _ => rfl
  have e2 : ∀ p' q' : V → V, ∀ w, kq col B u v p' q' w =
      if (gamP col p' q').SameCycle (ch u (TT col B u v p' q')) w then p' w else q' w :=
    fun _ _ _ => rfl
  constructor
  · funext w
    rw [e1 (kp col B u v p q) (kq col B u v p q), TT_kp h hp hq]
    simp only [kempe_same (gamP_kp h hp hq), e1 p q, e2 p q]
    split_ifs <;> rfl
  · funext w
    rw [e2 (kp col B u v p q) (kq col B u v p q), TT_kp h hp hq]
    simp only [kempe_same (gamP_kp h hp hq), e1 p q, e2 p q]
    split_ifs <;> rfl

include hT in
lemma kp_uv : kp col B u v p q u = p u ∧ kq col B u v p q u = q u ∧
    kp col B u v p q v = p v ∧ kq col B u v p q v = q v := by
  obtain ⟨-, h1, h2⟩ := zz_spec hT
  unfold kp kq
  rw [ite_eq_right fun hs => h1 hs.symm, ite_eq_right fun hs => h1 hs.symm, ite_eq_right fun hs => h2 hs.symm,
    ite_eq_right fun hs => h2 hs.symm]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma kp_val (w : V) : (kp col B u v p q w = p w ∧ kq col B u v p q w = q w) ∨
    (kp col B u v p q w = q w ∧ kq col B u v p q w = p w) := by
  unfold kp kq
  split_ifs
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

include hT in
lemma kp_ne (hne : ∀ w ∈ B, p w ≠ q w) : kp col B u v p q ≠ p := by
  intro e
  obtain ⟨hz, -, -⟩ := zz_spec hT
  have := congrFun e (ch u (TT col B u v p q))
  unfold kp at this
  rw [ite_eq_left (Equiv.Perm.SameCycle.refl _ _)] at this
  exact hne _ hz this.symm

end pair

/-! ### Edge colourings -/

/-- Triples of functions. -/
abbrev Tri (V : Type*) := (V → V) × (V → V) × (V → V)

/-- An edge colouring of `H[B]`: three matching functions with different values. -/
def EC (H : SimpleGraph V) (B : Finset V) (φ : Tri V) : Prop :=
  MF H B φ.1 ∧ MF H B φ.2.1 ∧ MF H B φ.2.2 ∧
    ∀ w ∈ B, φ.1 w ≠ φ.2.1 w ∧ φ.1 w ≠ φ.2.2 w ∧ φ.2.1 w ≠ φ.2.2 w

/-- The edge colourings with prescribed values at `u` and `v`. -/
def NN (H : SimpleGraph V) (B : Finset V) (u v a1 a2 a3 b1 b2 b3 : V) : Set (Tri V) :=
  {φ | EC H B φ ∧ φ.1 u = a1 ∧ φ.2.1 u = a2 ∧ φ.2.2 u = a3 ∧ φ.1 v = b1 ∧ φ.2.1 v = b2 ∧
    φ.2.2 v = b3}

/-- Every vertex of `B` is on the cycle of `u` or on the cycle of `v`. -/
def Fx (B : Finset V) (u v : V) (g : Equiv.Perm V) : Prop :=
  ∀ z ∈ B, g.SameCycle u z ∨ g.SameCycle v z

lemma not_Fx_iff : ¬ Fx B u v (gamP col p q) ↔ (TT col B u v p q).Nonempty := by
  unfold Fx TT Finset.Nonempty
  push Not
  simp only [Finset.mem_filter]

/-- The Kempe involution: among the colourings with prescribed values at `u` and `v`, those
whose second and third matchings have a common cycle avoiding `u` and `v` come in pairs with
the same sign. -/
theorem kempe_even (h : CB H B col) (Q : ℤˣ → Prop) (a1 a2 a3 b1 b2 b3 : V) :
    Even {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧
      ¬ Fx B u v (gamP col φ.2.1 φ.2.2) ∧
      Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))}.ncard := by
  apply even_ncard_of_involution _ (Set.toFinite _)
    (fun φ => (φ.1, kp col B u v φ.2.1 φ.2.2, kq col B u v φ.2.1 φ.2.2))
  · rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hF, hQ⟩
    dsimp only at *
    have hT := not_Fx_iff.1 hF
    obtain ⟨k1, k2, k3, k4⟩ := kp_uv hT
    refine ⟨⟨⟨ha, MF_kp h hb hc, MF_kq h hb hc, fun w hw => ?_⟩, e1, k1.trans e2, k2.trans e3, e4,
      k3.trans e5, k4.trans e6⟩, ?_, ?_⟩
    · obtain ⟨d1, d2, d3⟩ := hd w hw
      rcases kp_val (col := col) (B := B) (u := u) (v := v) (p := fb) (q := fc) w with
        ⟨k5, k6⟩ | ⟨k5, k6⟩
      · dsimp only; rw [k5, k6]; exact ⟨d1, d2, d3⟩
      · dsimp only; rw [k5, k6]; exact ⟨d2, d1, d3.symm⟩
    · rw [not_Fx_iff, TT_kp h hb hc]; exact hT
    · rw [kempe_sign (gamP_kp h hb hc)]; exact hQ
  · rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, -⟩, -, -⟩
    dsimp only at *
    obtain ⟨k1, k2⟩ := kp_kp (u := u) (v := v) h hb hc
    rw [k1, k2]
  · rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, -⟩, hF, -⟩ e
    dsimp only at *
    have hT := not_Fx_iff.1 hF
    exact kp_ne hT (fun w hw => (hd w hw).2.2) (congrArg (fun φ : Tri V => φ.2.1) e)

/-! ### Signs of the fixed points -/

section signs

variable {m : ℕ} (h : CB H B col) (hp : MF H B p) (hq : MF H B q)

include h hp hq in
lemma sign_full (hm : B.card = 2 * m) (hu : u ∈ B) (hF : Fx B u v (gamP col p q))
    (huv : (gamP col p q).SameCycle u v) : Equiv.Perm.sign (gamP col p q) = -1 := by
  have hc : (gamP col p q).IsCycle := by
    refine ⟨u, gamP_ne h hp hq hu, fun y hy => ?_⟩
    have hyB : y ∈ B := by
      by_contra hyB
      exact hy (gamP_out h hp hq hyB)
    rcases hF y hyB with h1 | h1
    · exact h1
    · exact huv.trans h1
  rw [hc.sign, gamP_support h hp hq, hm, pow_mul]
  simp

include h hp hq in
lemma two_cycles (hF : Fx B u v (gamP col p q)) (huv : ¬ (gamP col p q).SameCycle u v) :
    gamP col p q = (gamP col p q).cycleOf u * (gamP col p q).cycleOf v := by
  ext w
  rw [Equiv.Perm.mul_apply, Equiv.Perm.cycleOf_apply, Equiv.Perm.cycleOf_apply]
  by_cases h1 : (gamP col p q).SameCycle u w
  · have h2 : ¬ (gamP col p q).SameCycle v w := fun h2 => huv (h1.trans h2.symm)
    rw [ite_eq_right h2, ite_eq_left h1]
  · by_cases h2 : (gamP col p q).SameCycle v w
    · rw [ite_eq_left h2, ite_eq_right fun h3 => h1 (Equiv.Perm.sameCycle_apply_right.1 h3)]
    · have hw : w ∉ B := fun hw => by
        rcases hF w hw with h3 | h3
        · exact h1 h3
        · exact h2 h3
      rw [ite_eq_right h2, ite_eq_right h1, gamP_out h hp hq hw]

include h hp hq in
lemma sign_two (hm : B.card = 2 * m) (hu : u ∈ B) (hv : v ∈ B) (hF : Fx B u v (gamP col p q))
    (huv : ¬ (gamP col p q).SameCycle u v) : Equiv.Perm.sign (gamP col p q) = 1 := by
  have hd : ((gamP col p q).cycleOf u).Disjoint ((gamP col p q).cycleOf v) := by
    intro w
    rw [Equiv.Perm.cycleOf_apply, Equiv.Perm.cycleOf_apply]
    by_cases h1 : (gamP col p q).SameCycle u w
    · right
      rw [ite_eq_right fun h2 => huv (h1.trans h2.symm)]
    · left
      rw [ite_eq_right h1]
  have hcard := hd.card_support_mul
  rw [← two_cycles h hp hq hF huv, gamP_support h hp hq, hm] at hcard
  rw [two_cycles h hp hq hF huv, map_mul,
    (Equiv.Perm.isCycle_cycleOf _ (gamP_ne h hp hq hu)).sign,
    (Equiv.Perm.isCycle_cycleOf _ (gamP_ne h hp hq hv)).sign, neg_mul_neg, ← pow_add, ← hcard,
    pow_mul]
  simp

end signs

/-! ### Counting -/

lemma ncard_split {α : Type*} (S : Set α) (hS : S.Finite) (Q : α → Prop) :
    S.ncard = {x | x ∈ S ∧ Q x}.ncard + {x | x ∈ S ∧ ¬ Q x}.ncard := by
  rw [← Set.ncard_union_eq (by
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1) (hS.subset (t := {x | x ∈ S ∧ Q x}) fun x hx => hx.1)
    (hS.subset (t := {x | x ∈ S ∧ ¬ Q x}) fun x hx => hx.1)]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

lemma zmod_signs {m : ℕ} (sa sb sc : ℤˣ) [Decidable (sa = -1)] [Decidable (sb = -1)]
    [Decidable (sc = -1)] (hk : sc * sb * sa = (-1) ^ m) :
    ((if sa = -1 then 1 else 0) + (if sb = -1 then 1 else 0) + (if sc = -1 then 1 else 0) :
      ZMod 2) = (m : ZMod 2) := by
  have e1 : ¬ ((1 : ℤˣ) = -1) := by decide
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow] at hk
    rw [(ZMod.natCast_eq_zero_iff_even).2 he]
    rcases Int.units_eq_one_or sa with rfl | rfl <;>
      rcases Int.units_eq_one_or sb with rfl | rfl <;>
      rcases Int.units_eq_one_or sc with rfl | rfl <;>
      simp only [e1, ite_false, ite_true, eq_self_iff_true] <;> revert hk <;> decide
  · rw [ho.neg_one_pow] at hk
    rw [(ZMod.natCast_eq_one_iff_odd).2 ho]
    rcases Int.units_eq_one_or sa with rfl | rfl <;>
      rcases Int.units_eq_one_or sb with rfl | rfl <;>
      rcases Int.units_eq_one_or sc with rfl | rfl <;>
      simp only [e1, ite_false, ite_true, eq_self_iff_true] <;> revert hk <;> decide

lemma ncard_filter {α : Type*} (S : Set α) (hS : S.Finite) (Q : α → Prop) :
    {x | x ∈ S ∧ Q x}.ncard = (hS.toFinset.filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Exchange the first two functions. -/
lemma ncard_rotB (Pr : Equiv.Perm V → Prop) (a1 a2 a3 b1 b2 b3 : V) :
    {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ Pr (gamP col φ.1 φ.2.2)}.ncard =
      {ψ : Tri V | ψ ∈ NN H B u v a2 a1 a3 b2 b1 b3 ∧ Pr (gamP col ψ.2.1 ψ.2.2)}.ncard := by
  apply ncard_eq_of_bij _ _ (fun ψ : Tri V => (ψ.2.1, ψ.1, ψ.2.2))
  · rintro ⟨fb, fa, fc⟩ ⟨⟨⟨hb, ha, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hP⟩
    exact ⟨⟨⟨ha, hb, hc, fun w hw => ⟨(hd w hw).1.symm, (hd w hw).2.2, (hd w hw).2.1⟩⟩,
      e2, e1, e3, e5, e4, e6⟩, hP⟩
  · rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hP⟩
    exact ⟨(fb, fa, fc), ⟨⟨⟨hb, ha, hc, fun w hw => ⟨(hd w hw).1.symm, (hd w hw).2.2,
      (hd w hw).2.1⟩⟩, e2, e1, e3, e5, e4, e6⟩, hP⟩, rfl⟩
  · rintro ⟨fb, fa, fc⟩ - ⟨fb', fa', fc'⟩ - e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.1, e.2.2⟩

/-- Move the third function to the front. -/
lemma ncard_rotC (Pr : Equiv.Perm V → Prop) (a1 a2 a3 b1 b2 b3 : V) :
    {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ Pr (gamP col φ.1 φ.2.1)}.ncard =
      {ψ : Tri V | ψ ∈ NN H B u v a3 a1 a2 b3 b1 b2 ∧ Pr (gamP col ψ.2.1 ψ.2.2)}.ncard := by
  apply ncard_eq_of_bij _ _ (fun ψ : Tri V => (ψ.2.1, ψ.2.2, ψ.1))
  · rintro ⟨fc, fa, fb⟩ ⟨⟨⟨hc, ha, hb, hd⟩, e1, e2, e3, e4, e5, e6⟩, hP⟩
    exact ⟨⟨⟨ha, hb, hc, fun w hw => ⟨(hd w hw).2.2, (hd w hw).1.symm, (hd w hw).2.1.symm⟩⟩,
      e2, e3, e1, e5, e6, e4⟩, hP⟩
  · rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hP⟩
    exact ⟨(fc, fa, fb), ⟨⟨⟨hc, ha, hb, fun w hw => ⟨(hd w hw).2.1.symm, (hd w hw).2.2.symm,
      (hd w hw).1⟩⟩, e3, e1, e2, e6, e4, e5⟩, hP⟩, rfl⟩
  · rintro ⟨fc, fa, fb⟩ - ⟨fc', fa', fb'⟩ - e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.2, e.1, e.2.1⟩

/-- Modulo 2, colourings may be counted on the fixed points of the Kempe involution. -/
lemma count_A (h : CB H B col) (Q : ℤˣ → Prop) (a1 a2 a3 b1 b2 b3 : V) :
    {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧
        Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ Fx B u v (gamP col φ.2.1 φ.2.2) ∧
        Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))}.ncard [MOD 2] := by
  rw [ncard_split _ (Set.toFinite _) (fun φ : Tri V => Fx B u v (gamP col φ.2.1 φ.2.2))]
  have e1 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧
        Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))} ∧ Fx B u v (gamP col x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ Fx B u v (gamP col φ.2.1 φ.2.2) ∧
        Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))} := by
    ext x; simp only [Set.mem_ofPred_eq]; tauto
  have e2 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧
        Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))} ∧ ¬ Fx B u v (gamP col x.2.1 x.2.2)} =
      {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ ¬ Fx B u v (gamP col φ.2.1 φ.2.2) ∧
        Q (Equiv.Perm.sign (gamP col φ.2.1 φ.2.2))} := by
    ext x; simp only [Set.mem_ofPred_eq]; tauto
  rw [e1, e2]
  have := kempe_even (u := u) (v := v) h Q a1 a2 a3 b1 b2 b3
  obtain ⟨k, hk⟩ := this
  unfold Nat.ModEq
  omega

lemma count_B (h : CB H B col) (Q : ℤˣ → Prop) (a1 a2 a3 b1 b2 b3 : V) :
    {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧
        Q (Equiv.Perm.sign (gamP col φ.1 φ.2.2))}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ Fx B u v (gamP col φ.1 φ.2.2) ∧
        Q (Equiv.Perm.sign (gamP col φ.1 φ.2.2))}.ncard [MOD 2] := by
  rw [ncard_rotB (fun g => Q (Equiv.Perm.sign g)),
    ncard_rotB (fun g => Fx B u v g ∧ Q (Equiv.Perm.sign g))]
  exact count_A h Q _ _ _ _ _ _

lemma count_C (h : CB H B col) (Q : ℤˣ → Prop) (a1 a2 a3 b1 b2 b3 : V) :
    {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧
        Q (Equiv.Perm.sign (gamP col φ.1 φ.2.1))}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u v a1 a2 a3 b1 b2 b3 ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        Q (Equiv.Perm.sign (gamP col φ.1 φ.2.1))}.ncard [MOD 2] := by
  rw [ncard_rotC (fun g => Q (Equiv.Perm.sign g)),
    ncard_rotC (fun g => Fx B u v g ∧ Q (Equiv.Perm.sign g))]
  exact count_A h Q _ _ _ _ _ _

/-- **Lemma R11, on colourings.** Among the edge colourings with prescribed colours at `u` and
`v`: the number of those whose first two matchings form two cycles, one through `u` and one
through `v`, is congruent to `m` times the number of those whose last two matchings form a
Hamiltonian cycle plus the number of those whose first and third matchings do. -/
theorem colour_count {m : ℕ} (h : CB H B col) (hm : B.card = 2 * m) (hu : u ∈ B) (hv : v ∈ B)
    (hcv : col v = false) :
    {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        ¬ (gamP col φ.1 φ.2.1).SameCycle u v}.ncard ≡
      m * {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
          Fx B u v (gamP col φ.2.1 φ.2.2)}.ncard +
        {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.2)}.ncard
      [MOD 2] := by
  have hfin : (NN H B u v y1 y2 v x1 x2 u).Finite := Set.toFinite _
  -- `u` and `v` are on the same cycle of the permutations that use the third matching
  have sa : ∀ φ ∈ NN H B u v y1 y2 v x1 x2 u, (gamP col φ.2.1 φ.2.2).SameCycle u v := by
    rintro ⟨fa, fb, fc⟩ ⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩
    dsimp only at *
    have e : gamP col fb fc v = u := by
      rw [gamP_apply h hb hc, gam, hcv]; simpa using e6
    have := Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl (gamP col fb fc) v)
    rw [e] at this
    exact this.symm
  have sb : ∀ φ ∈ NN H B u v y1 y2 v x1 x2 u, (gamP col φ.1 φ.2.2).SameCycle u v := by
    rintro ⟨fa, fb, fc⟩ ⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩
    dsimp only at *
    have e : gamP col fa fc v = u := by
      rw [gamP_apply h ha hc, gam, hcv]; simpa using e6
    have := Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl (gamP col fa fc) v)
    rw [e] at this
    exact this.symm
  -- the sign rule, summed over the colourings
  have h1 : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1}.ncard +
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard +
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.1) = -1}.ncard ≡
      m * (NN H B u v y1 y2 v x1 x2 u).ncard [MOD 2] := by
    rw [ncard_filter _ hfin, ncard_filter _ hfin, ncard_filter _ hfin,
      Set.ncard_eq_toFinset_card _ hfin]
    apply (ZMod.natCast_eq_natCast_iff _ _ 2).1
    push_cast
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.natCast_card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have step : ∀ φ ∈ hfin.toFinset,
        (((if Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1 then 1 else 0) +
          if Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1 then 1 else 0) +
        if Equiv.Perm.sign (gamP col φ.1 φ.2.1) = -1 then 1 else 0 : ZMod 2) = (m : ZMod 2) := by
      intro φ hφ
      obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := hfin.mem_toFinset.1 hφ
      exact zmod_signs _ _ _ (sign_triple h ha hb hc hm ⟨u, hu⟩)
    have step2 : ∑ x ∈ hfin.toFinset, (m : ZMod 2) = (m : ZMod 2) * (hfin.toFinset.card : ZMod 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← step2]
    apply Finset.sum_congr rfl
    intro φ hφ
    convert step φ hφ
  -- the three Kempe involutions
  have h2 : (NN H B u v y1 y2 v x1 x2 u).ncard ≡
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.2.1 φ.2.2)}.ncard [MOD 2] := by
    simpa using count_A (u := u) (v := v) h (fun _ => True) y1 y2 v x1 x2 u
  have h3 : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.2.1 φ.2.2)}.ncard [MOD 2] := by
    have := count_A (u := u) (v := v) h (fun s => s = -1) y1 y2 v x1 x2 u
    have e : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.2.1 φ.2.2) ∧
        Equiv.Perm.sign (gamP col φ.2.1 φ.2.2) = -1} =
        {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.2.1 φ.2.2)} := by
      ext φ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k1, k2, -⟩; exact ⟨k1, k2⟩
      · rintro ⟨k1, k2⟩
        exact ⟨k1, k2, sign_full h k1.1.2.1 k1.1.2.2.1 hm hu k2 (sa φ k1)⟩
    rw [e] at this
    exact this
  have h4 : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.1 φ.2.2)}.ncard [MOD 2] := by
    have := count_B (u := u) (v := v) h (fun s => s = -1) y1 y2 v x1 x2 u
    have e : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.2) ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.2) = -1} =
        {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.2)} := by
      ext φ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k1, k2, -⟩; exact ⟨k1, k2⟩
      · rintro ⟨k1, k2⟩
        exact ⟨k1, k2, sign_full h k1.1.1 k1.1.2.2.1 hm hu k2 (sb φ k1)⟩
    rw [e] at this
    exact this
  have h5 : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.1) = 1}.ncard ≡
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        ¬ (gamP col φ.1 φ.2.1).SameCycle u v}.ncard [MOD 2] := by
    have := count_C (u := u) (v := v) h (fun s => s = 1) y1 y2 v x1 x2 u
    have e : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.1) = 1} =
        {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
          ¬ (gamP col φ.1 φ.2.1).SameCycle u v} := by
      ext φ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k1, k2, k3⟩
        refine ⟨k1, k2, fun k4 => ?_⟩
        rw [sign_full h k1.1.1 k1.1.2.1 hm hu k2 k4] at k3
        exact absurd k3 (by decide)
      · rintro ⟨k1, k2, k3⟩
        exact ⟨k1, k2, sign_two h k1.1.1 k1.1.2.1 hm hu hv k2 k3⟩
    rw [e] at this
    exact this
  have h6 := ncard_split _ hfin (fun φ : Tri V => Equiv.Perm.sign (gamP col φ.1 φ.2.1) = -1)
  have e6 : {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        ¬ Equiv.Perm.sign (gamP col φ.1 φ.2.1) = -1} =
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Equiv.Perm.sign (gamP col φ.1 φ.2.1) = 1} := by
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k1, k2⟩
      exact ⟨k1, (Int.units_eq_one_or _).resolve_right k2⟩
    · rintro ⟨k1, k2⟩
      refine ⟨k1, fun k3 => ?_⟩
      rw [k2] at k3
      exact absurd k3 (by decide)
  rw [e6] at h6
  have h2' := Nat.ModEq.mul_left m h2
  unfold Nat.ModEq at *
  omega

end Research.Projects.HamiltonianCyclesMod4

end
