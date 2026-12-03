/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.ListHam

/-!
# Cubic bipartite graphs on a vertex subset

Lemma R4 (prefix lemma), Lemma R15 (the two ends of a three-edge path) and the first part of
Theorem R1 (the parity of `HC(G − u − v)` is the same for all edges), all from the lollipop
lemma of the module `ListHam`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B A : Finset V} {col : V → Bool}
  {a b c d r u v w x y z t q s0 s1 s2 s3 : V}

/-- `H` is cubic and bipartite on the vertex set `B`. -/
structure CB (H : SimpleGraph V) (B : Finset V) (col : V → Bool) : Prop where
  cubic : ∀ v ∈ B, (nb H B v).card = 3
  bip : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → col a ≠ col b

/-- `H[B]` is connected: the only nonempty subset of `B` closed under adjacency is `B`. -/
def Conn (H : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ B → S.Nonempty → (∀ a ∈ S, ∀ b ∈ B, H.Adj a b → b ∈ S) → S = B

macro "erase_tac" : tactic => `(tactic| (ext x; simp only [Finset.mem_erase]; tauto))

lemma modEq_of_even_add {m n : ℕ} (h : Even (m + n)) : m ≡ n [MOD 2] := by
  obtain ⟨k, hk⟩ := h
  unfold Nat.ModEq
  omega

lemma card_three_of_two {N : Finset V} (h : N.card = 3) (ha : a ∈ N) (hb : b ∈ N)
    (hab : a ≠ b) : ∃ t, t ≠ a ∧ t ≠ b ∧ N = {a, b, t} := by
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  have h1 : ((N.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, h]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
  have htm : t ∈ (N.erase a).erase b := by rw [ht]; simp
  simp only [Finset.mem_erase] at htm
  refine ⟨t, htm.2.1, htm.1, ?_⟩
  rw [← Finset.insert_erase ha, ← Finset.insert_erase hb', ht]

lemma sum_three {M : Type*} [AddCommMonoid M] (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (g : V → M) : ∑ x ∈ ({a, b, t} : Finset V), g x = g a + g b + g t := by
  rw [Finset.sum_insert (by simp [hab, hat]), Finset.sum_pair hbt, add_assoc]

lemma nb_adj (h : c ∈ nb H B a) : H.Adj a c := (mem_nb.1 h).2

lemma nb_mem (h : c ∈ nb H B a) : c ∈ B := (mem_nb.1 h).1

lemma nbT (hAB : A ⊆ B) : ∀ c ∈ A, H.Adj a c → c ∈ nb H B a :=
  fun c hc h => mem_nb.2 ⟨hAB hc, h⟩

lemma nbT' : ∀ c ∈ nb H B a, H.Adj a c := fun c hc => (mem_nb.1 hc).2

lemma card_nb_erase (hu : u ∈ B) :
    (nb H (B.erase u) w).card + (if H.Adj w u then 1 else 0) = (nb H B w).card := by
  have : nb H (B.erase u) w = (nb H B w).erase u := by
    ext x
    simp only [nb, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [this]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (mem_nb.2 ⟨hu, h⟩)]
    have : 0 < (nb H B w).card := Finset.card_pos.2 ⟨u, mem_nb.2 ⟨hu, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (fun h' => h (mem_nb.1 h').2)]
    rfl

lemma P_self' (h : 1 < B.card) : P H B a a = 0 := by
  obtain ⟨w, hw, hwa⟩ := Finset.exists_mem_ne h a
  exact P_self ⟨w, hw, hwa⟩

/-! ### Colours -/

lemma bool_ne {p q r : Bool} (h1 : p ≠ q) (h2 : q ≠ r) : p = r := by
  cases p <;> cases q <;> cases r <;> simp_all

lemma CB.card_classes (h : CB H B col) :
    (B.filter fun v => col v = true).card = (B.filter fun v => ¬ col v = true).card := by
  have hX : ∀ x ∈ B.filter (fun v => col v = true),
      ((B.filter fun v => ¬ col v = true).bipartiteAbove H.Adj x) = nb H B x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    ext y
    simp only [Finset.mem_bipartiteAbove, Finset.mem_filter, mem_nb]
    constructor
    · rintro ⟨⟨hy, -⟩, hadj⟩; exact ⟨hy, hadj⟩
    · rintro ⟨hy, hadj⟩
      refine ⟨⟨hy, ?_⟩, hadj⟩
      have := h.bip x hx.1 y hy hadj
      rw [hx.2] at this
      exact fun h' => this h'.symm
  have hY : ∀ y ∈ B.filter (fun v => ¬ col v = true),
      ((B.filter fun v => col v = true).bipartiteBelow H.Adj y) = nb H B y := by
    intro y hy
    rw [Finset.mem_filter] at hy
    ext x
    simp only [Finset.mem_bipartiteBelow, Finset.mem_filter, mem_nb]
    constructor
    · rintro ⟨⟨hx, -⟩, hadj⟩; exact ⟨hx, hadj.symm⟩
    · rintro ⟨hx, hadj⟩
      refine ⟨⟨hx, ?_⟩, hadj.symm⟩
      have := h.bip y hy.1 x hx hadj
      have hy2 := hy.2
      cases hcx : col x <;> cases hcy : col y <;> simp_all
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B.filter fun v => col v = true) (t := B.filter fun v => ¬ col v = true) H.Adj
  rw [Finset.sum_congr rfl fun x hx => by
      rw [hX x hx, h.cubic x (Finset.mem_filter.1 hx).1]] at key
  have key2 := key.symm
  rw [Finset.sum_congr rfl fun y hy => by
      rw [hY y hy, h.cubic y (Finset.mem_filter.1 hy).1]] at key2
  simp only [Finset.sum_const, smul_eq_mul] at key2
  omega

lemma CB.card_even (h : CB H B col) : Even B.card := by
  have h1 := h.card_classes
  have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun v => col v = true)
  exact ⟨_, by rw [← h2, h1]⟩

lemma CB.six_le (h : CB H B col) (ha : a ∈ B) : 6 ≤ B.card := by
  have h1 := h.card_classes
  have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun v => col v = true)
  -- three neighbours of `a` have the other colour, so both classes have three vertices
  have key : ∀ x ∈ B, 3 ≤ (B.filter fun v => col v ≠ col x).card := by
    intro x hx
    rw [← h.cubic x hx]
    apply Finset.card_le_card
    intro y hy
    rw [mem_nb] at hy
    exact Finset.mem_filter.2 ⟨hy.1, (h.bip x hx y hy.1 hy.2).symm⟩
  have h3 := key a ha
  have hsub : ∀ x : V, (B.filter fun v => col v ≠ col x) = (B.filter fun v => col v = true) ∨
      (B.filter fun v => col v ≠ col x) = (B.filter fun v => ¬ col v = true) := by
    intro x
    cases hx : col x
    · left; congr 1; funext v; simp
    · right; congr 1
  rcases hsub a with h4 | h4 <;> rw [h4] at h3 <;> omega

lemma chain_col (hbip : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → col a ≠ col b) :
    ∀ l : List V, l.IsChain H.Adj → (∀ x ∈ l, x ∈ B) → ∀ a b, l.head? = some a →
      l.getLast? = some b → (col b = col a ↔ Odd l.length)
  | [], _, _, a, b, h, _ => by simp at h
  | [x], _, _, a, b, h, h' => by
    simp at h h'
    subst h h'
    simp
  | x :: y :: l, hc, hB, a, b, h, h' => by
    rw [List.isChain_cons_cons] at hc
    have ha : x = a := by simpa using h
    subst ha
    have ih := chain_col hbip (y :: l) hc.2 (fun z hz => hB z (List.mem_cons_of_mem _ hz)) y b rfl
      (by simpa using h')
    have hxy := hbip x (hB x (by simp)) y (hB y (by simp)) hc.1
    rw [List.length_cons, Nat.odd_add_one, ← ih]
    constructor
    · intro h1 h2; exact hxy (h1.symm.trans h2)
    · intro h1; exact bool_ne (fun h2 => h1 h2) (Ne.symm hxy)

lemma P_eq_zero_of_col (hbip : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → col a ≠ col b) (hAB : A ⊆ B)
    (hodd : Odd A.card) (hcol : col b ≠ col a) : P H A a b = 0 := by
  suffices hE : PathSet H A a b = ∅ by rw [P, hE, Set.ncard_empty]
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hh, hl⟩
  have := (chain_col hbip l hp.chain (fun x hx => hAB (hp.mem.1 hx)) a b hh hl).2
    (by rw [hp.length]; exact hodd)
  exact hcol this

/-! ### The lollipop lemma in a cubic bipartite graph with three vertices removed -/

/-- Remove `a, b, c` and start the paths at `q`, which has the colour of `b`. Then the paths
that end at a neighbour of `a`, plus those that end at a neighbour of `c`, are even in
number. -/
theorem lollipop_three (h : CB H B col) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hq : col q = col b) :
    Even (∑ f ∈ nb H B a, P H (((B.erase a).erase b).erase c) q f +
      ∑ f ∈ nb H B c, P H (((B.erase a).erase b).erase c) q f) := by
  set B1 := ((B.erase a).erase b).erase c with hB1
  have hsub : B1 ⊆ B := by
    intro x hx
    simp only [hB1, Finset.mem_erase] at hx
    exact hx.2.2.2
  have hb1 : b ∈ B.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  have hc1 : c ∈ (B.erase a).erase b :=
    Finset.mem_erase.2 ⟨Ne.symm hbc, Finset.mem_erase.2 ⟨Ne.symm hac, hc⟩⟩
  have hcard : B1.card + 3 = B.card := by
    rw [hB1, Finset.card_erase_of_mem hc1, Finset.card_erase_of_mem hb1,
      Finset.card_erase_of_mem ha]
    have := h.six_le ha
    omega
  have h6 := h.six_le ha
  have hodd : Odd B1.card := by
    obtain ⟨k, hk⟩ := h.card_even
    exact ⟨k - 2, by omega⟩
  have hlol := lollipop (H := H) (B := B1) (by omega) q
  -- the degree of an end
  have hdeg : ∀ f ∈ B1, (nb H B1 f).card + (if H.Adj f c then 1 else 0) +
      (if H.Adj f b then 1 else 0) + (if H.Adj f a then 1 else 0) = 3 := by
    intro f hf
    rw [hB1, card_nb_erase hc1, card_nb_erase hb1, card_nb_erase ha]
    exact h.cubic f (hsub hf)
  have hterm : ∀ f ∈ B1, Even (P H B1 q f * ((nb H B1 f).card + 1) +
      P H B1 q f * ((if H.Adj f a then 1 else 0) + (if H.Adj f c then 1 else 0))) := by
    intro f hf
    by_cases hcf : col f = col q
    · have hfb : ¬ H.Adj f b := fun hadj => h.bip f (hsub hf) b hb hadj (hcf.trans hq)
      have := hdeg f hf
      rw [ite_eq_right hfb] at this
      rw [← mul_add]
      exact Even.mul_left ⟨2, by omega⟩ _
    · rw [P_eq_zero_of_col h.bip hsub hodd hcf]
      simp
  have hsum := Finset.even_sum _ hterm
  rw [Finset.sum_add_distrib] at hsum
  have hsum2 := (Nat.even_add.1 hsum).1 hlol
  have hconv : ∀ e ∈ B, ∑ f ∈ B1, P H B1 q f * (if H.Adj f e then 1 else 0) =
      ∑ f ∈ nb H B e, P H B1 q f := by
    intro e he
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_subset
    · intro f hf
      rw [Finset.mem_filter] at hf
      exact mem_nb.2 ⟨hsub hf.1, hf.2.symm⟩
    · intro f hf hf'
      apply P_eq_zero_of_last
      intro hfB
      exact hf' (Finset.mem_filter.2 ⟨hfB, (nb_adj hf).symm⟩)
  simp only [mul_add, Finset.sum_add_distrib] at hsum2
  rw [hconv a ha, hconv c hc] at hsum2
  exact hsum2

/-- If `r` has the three neighbours `x, p, t` and `x` is not in `A`, then every Hamiltonian
cycle of `H[A]` passes `p r t`. -/
lemma hc_two {p : V} (hAB : A ⊆ B) (hr : r ∈ A) (hN : nb H B r = {x, p, t}) (hx : x ∉ A)
    (hxp : x ≠ p) (hxt : x ≠ t) (hpt : p ≠ t) (hcard : 1 < (A.erase r).card) :
    hc H A = P H (A.erase r) p t ∧ (r ≠ p → P H A r p = P H (A.erase r) t p) ∧
      ∀ e, ∑ f ∈ nb H B r, P H (A.erase r) e f = P H (A.erase r) e p + P H (A.erase r) e t := by
  have hx' : x ∉ A.erase r := fun h => hx (Finset.mem_of_mem_erase h)
  refine ⟨?_, ?_, ?_⟩
  · apply hc_of_two_mul hr
    rw [HCr_eq_sum (nb H B r) hr (nbT hAB) nbT', hN]
    simp only [sum_three hxp hxt hpt]
    rw [P_eq_zero_of_head hx', P_eq_zero_of_head hx', P_eq_zero_of_head hx',
      P_eq_zero_of_last hx', P_eq_zero_of_last hx', P_self' hcard, P_self' hcard,
      P_comm H _ t p]
    ring
  · intro hrp
    rw [P_cons (nb H B r) hr hrp (nbT hAB) nbT', hN, sum_three hxp hxt hpt,
      P_eq_zero_of_head hx', P_self' hcard]
    ring
  · intro e
    rw [hN, sum_three hxp hxt hpt, P_eq_zero_of_last hx']
    ring

lemma card_erase3 (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (((B.erase a).erase b).erase c).card + 3 = B.card := by
  have hb1 : b ∈ B.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  have hc1 : c ∈ (B.erase a).erase b :=
    Finset.mem_erase.2 ⟨Ne.symm hbc, Finset.mem_erase.2 ⟨Ne.symm hac, hc⟩⟩
  rw [Finset.card_erase_of_mem hc1, Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha]
  have h1 : 0 < B.card := Finset.card_pos.2 ⟨a, ha⟩
  have h2 : 0 < (B.erase a).card := Finset.card_pos.2 ⟨b, hb1⟩
  have h3 : 0 < ((B.erase a).erase b).card := Finset.card_pos.2 ⟨c, hc1⟩
  rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha] at h3
  rw [Finset.card_erase_of_mem ha] at h2
  omega

/-! ### Three-edge paths -/

/-- A three-edge path `s0 s1 s2 s3` of `H[B]`. -/
structure Path3 (H : SimpleGraph V) (B : Finset V) (s0 s1 s2 s3 : V) : Prop where
  m0 : s0 ∈ B
  m1 : s1 ∈ B
  m2 : s2 ∈ B
  m3 : s3 ∈ B
  a01 : H.Adj s0 s1
  a12 : H.Adj s1 s2
  a23 : H.Adj s2 s3
  n02 : s0 ≠ s2
  n13 : s1 ≠ s3

lemma Path3.rev (p : Path3 H B s0 s1 s2 s3) : Path3 H B s3 s2 s1 s0 :=
  ⟨p.m3, p.m2, p.m1, p.m0, p.a23.symm, p.a12.symm, p.a01.symm, p.n13.symm, p.n02.symm⟩

lemma Path3.col02 (h : CB H B col) (p : Path3 H B s0 s1 s2 s3) : col s0 = col s2 :=
  bool_ne (h.bip _ p.m0 _ p.m1 p.a01) (h.bip _ p.m1 _ p.m2 p.a12)

lemma Path3.col13 (h : CB H B col) (p : Path3 H B s0 s1 s2 s3) : col s1 = col s3 :=
  bool_ne (h.bip _ p.m1 _ p.m2 p.a12) (h.bip _ p.m2 _ p.m3 p.a23)

lemma Path3.n03 (h : CB H B col) (p : Path3 H B s0 s1 s2 s3) : s0 ≠ s3 := by
  intro h03
  have h1 := h.bip _ p.m0 _ p.m1 p.a01
  rw [h03, ← p.col13 h] at h1
  exact h1 rfl

/-- **Lemma R4 (prefix lemma).** The number of Hamiltonian cycles through the three-edge path
`s0 s1 s2 s3` (Hamiltonian paths from `s3` to `s0` in the rest) has the parity of the number
of Hamiltonian cycles of `G − s0 − s1`. -/
theorem prefix_lemma (h : CB H B col) (p : Path3 H B s0 s1 s2 s3) :
    P H ((B.erase s1).erase s2) s3 s0 ≡ hc H ((B.erase s0).erase s1) [MOD 2] := by
  have n01 := p.a01.ne
  have n12 := p.a12.ne
  have n23 := p.a23.ne
  have n03 := p.n03 h
  have hL := lollipop_three h p.m0 p.m1 p.m2 n01 p.n02 n12 (q := s3) (p.col13 h).symm
  have hc3 := card_erase3 p.m0 p.m1 p.m2 n01 p.n02 n12
  have h6 := h.six_le p.m0
  -- the paths that end at a neighbour of `s0`
  have e1 : ∑ f ∈ nb H B s0, P H (((B.erase s0).erase s1).erase s2) s3 f =
      P H ((B.erase s1).erase s2) s3 s0 := by
    rw [P_concat (nb H B s0) (b := s0) (B := (B.erase s1).erase s2) (by
        simp only [Finset.mem_erase]; exact ⟨p.n02, n01, p.m0⟩) (Ne.symm n03)
      (nbT (fun x hx => by simp only [Finset.mem_erase] at hx; exact hx.2.2)) nbT']
    have : ((B.erase s1).erase s2).erase s0 = ((B.erase s0).erase s1).erase s2 := by erase_tac
    rw [this]
  -- the paths that end at a neighbour of `s2`
  obtain ⟨t, ht1, ht3, hN⟩ := card_three_of_two (h.cubic s2 p.m2)
    (mem_nb.2 ⟨p.m1, p.a12.symm⟩) (mem_nb.2 ⟨p.m3, p.a23⟩) p.n13
  obtain ⟨k1, -, k3⟩ := hc_two (H := H) (B := B) (A := (B.erase s0).erase s1) (r := s2) (x := s1)
    (p := s3) (t := t) (fun x hx => by simp only [Finset.mem_erase] at hx; exact hx.2.2)
    (by simp only [Finset.mem_erase]; exact ⟨Ne.symm n12, Ne.symm p.n02, p.m2⟩) hN
    (by simp) p.n13 (Ne.symm ht1) (Ne.symm ht3) (by omega)
  rw [e1, k3 s3, P_self' (by omega), zero_add, ← k1] at hL
  exact modEq_of_even_add hL

/-- **Lemma R15.** For a three-edge path `s0 s1 s2 s3`, the graphs `G − s0 − s3` and
`G − s0 − s1` have the same number of Hamiltonian cycles modulo 2. -/
theorem ends_lemma (h : CB H B col) (p : Path3 H B s0 s1 s2 s3) :
    hc H ((B.erase s0).erase s3) ≡ hc H ((B.erase s0).erase s1) [MOD 2] := by
  have n01 := p.a01.ne
  have n12 := p.a12.ne
  have n23 := p.a23.ne
  have n03 := p.n03 h
  have hL := lollipop_three h p.m1 p.m0 p.m3 (Ne.symm n01) p.n13 n03 (q := s2) (p.col02 h).symm
  have hc3 := card_erase3 p.m1 p.m0 p.m3 (Ne.symm n01) p.n13 n03
  have hc3' := card_erase3 p.m0 p.m1 p.m2 n01 p.n02 n12
  have h6 := h.six_le p.m0
  have hE1 : ((B.erase s0).erase s3).erase s1 = ((B.erase s1).erase s0).erase s3 := by erase_tac
  have hE2 : ((B.erase s0).erase s1).erase s3 = ((B.erase s1).erase s0).erase s3 := by erase_tac
  -- the neighbours of `s1`: cycles of `G − s0 − s3`
  obtain ⟨w, hw0, hw2, hN1⟩ := card_three_of_two (h.cubic s1 p.m1)
    (mem_nb.2 ⟨p.m0, p.a01.symm⟩) (mem_nb.2 ⟨p.m2, p.a12⟩) p.n02
  obtain ⟨k1, -, k3⟩ := hc_two (H := H) (B := B) (A := (B.erase s0).erase s3) (r := s1) (x := s0)
    (p := s2) (t := w) (fun x hx => by simp only [Finset.mem_erase] at hx; exact hx.2.2)
    (by simp only [Finset.mem_erase]; exact ⟨p.n13, Ne.symm n01, p.m1⟩) hN1
    (by simp) p.n02 (Ne.symm hw0) (Ne.symm hw2) (by rw [hE1]; omega)
  rw [hE1] at k1 k3
  -- the neighbours of `s3`: paths from `s2` to `s3` in `G − s0 − s1`
  have e2 : ∑ f ∈ nb H B s3, P H (((B.erase s1).erase s0).erase s3) s2 f =
      P H ((B.erase s0).erase s1) s2 s3 := by
    rw [P_concat (nb H B s3) (b := s3) (B := (B.erase s0).erase s1) (by
        simp only [Finset.mem_erase]; exact ⟨Ne.symm p.n13, Ne.symm n03, p.m3⟩) n23
      (nbT (fun x hx => by simp only [Finset.mem_erase] at hx; exact hx.2.2)) nbT', hE2]
  obtain ⟨t, ht1, ht3, hN2⟩ := card_three_of_two (h.cubic s2 p.m2)
    (mem_nb.2 ⟨p.m1, p.a12.symm⟩) (mem_nb.2 ⟨p.m3, p.a23⟩) p.n13
  obtain ⟨j1, j2, -⟩ := hc_two (H := H) (B := B) (A := (B.erase s0).erase s1) (r := s2) (x := s1)
    (p := s3) (t := t) (fun x hx => by simp only [Finset.mem_erase] at hx; exact hx.2.2)
    (by simp only [Finset.mem_erase]; exact ⟨Ne.symm n12, Ne.symm p.n02, p.m2⟩) hN2
    (by simp) p.n13 (Ne.symm ht1) (Ne.symm ht3) (by omega)
  rw [k3 s2, P_self' (by omega), zero_add, ← k1, e2, j2 n23, P_comm, ← j1] at hL
  exact modEq_of_even_add hL

/-! ### All edges give the same parity (Theorem R1, part 1) -/

lemma edge_step (h : CB H B col) (p : Path3 H B s0 s1 s2 s3) :
    hc H ((B.erase s0).erase s1) ≡ hc H ((B.erase s3).erase s2) [MOD 2] := by
  have h1 := prefix_lemma h p
  have h2 := prefix_lemma h p.rev
  rw [P_comm, Finset.erase_right_comm] at h2
  exact h1.symm.trans h2

lemma kappa_adj (h : CB H B col) (hw : w ∈ B) (ha : a ∈ nb H B w) (hb : b ∈ nb H B w) :
    hc H ((B.erase a).erase w) ≡ hc H ((B.erase b).erase w) [MOD 2] := by
  by_cases hab : a = b
  · rw [hab]
  obtain ⟨c, hca, hcb, hN⟩ := card_three_of_two (h.cubic w hw) ha hb hab
  have hc : c ∈ nb H B w := by rw [hN]; simp
  have hcB := nb_mem hc
  have hwc : w ∈ nb H B c := mem_nb.2 ⟨hw, (nb_adj hc).symm⟩
  obtain ⟨e, he, hew⟩ := Finset.exists_mem_ne (by rw [h.cubic c hcB]; norm_num) w
  have pa : Path3 H B e c w a := ⟨nb_mem he, hcB, hw, nb_mem ha, (nb_adj he).symm,
    (nb_adj hc).symm, nb_adj ha, hew, hca⟩
  have pb : Path3 H B e c w b := ⟨nb_mem he, hcB, hw, nb_mem hb, (nb_adj he).symm,
    (nb_adj hc).symm, nb_adj hb, hew, hcb⟩
  exact (edge_step h pa).symm.trans (edge_step h pb)

/-- **Theorem R1, part 1.** In a connected cubic bipartite graph the parity of the number of
Hamiltonian cycles of `G − u − v` is the same for all edges `uv`. -/
theorem del_parity (h : CB H B col) (hconn : Conn H B) (hu : u ∈ B) (hv : v ∈ B)
    (huv : H.Adj u v) (hx : x ∈ B) (hy : y ∈ B) (hxy : H.Adj x y) :
    hc H ((B.erase u).erase v) ≡ hc H ((B.erase x).erase y) [MOD 2] := by
  let S : Finset V := B.filter fun w => ∀ z ∈ nb H B w,
    hc H ((B.erase z).erase w) ≡ hc H ((B.erase u).erase v) [MOD 2]
  have hS : S = B := by
    apply hconn S (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, fun z hz =>
      kappa_adj h hv hz (mem_nb.2 ⟨hu, huv.symm⟩)⟩⟩
    intro w hw w' hw' hadj
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨hw', fun z hz => ?_⟩
    have h1 := kappa_adj h hw' hz (mem_nb.2 ⟨hw.1, hadj.symm⟩)
    have h2 := hw.2 w' (mem_nb.2 ⟨hw', hadj⟩)
    rw [Finset.erase_right_comm] at h2
    exact h1.trans h2
  have hxS : x ∈ S := by rw [hS]; exact hx
  have := (Finset.mem_filter.1 hxS).2 y (mem_nb.2 ⟨hy, hxy⟩)
  rw [Finset.erase_right_comm] at this
  exact this.symm

end Research.Projects.HamiltonianCyclesMod4

end
