/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Lemma9b

/-!
# Edge cuts (Corollary R6, and Corollary R14 part 2)

A connected cubic bipartite graph with an edge cut of two edges, or with an edge cut of three
edges with more than one vertex on each side, has `π(G) = 0`: the number of Hamiltonian cycles
of `G − u − v` is even for every edge `uv`.

* Two edges: a path of two edges on no Hamiltonian cycle (`cut_two`).
* Three edges with a common end: a cut of two edges (`cut_three_shared`).
* Three disjoint edges `a_i b_i`: the three ends on each side have the same colour
  (`Cut3.col_eq`), so contracting the other side gives a cubic bipartite graph (`contr`), and
  a Hamiltonian path of `G − a1 − b1` crosses the cut exactly once (`Cut3.split`). The prefix
  lemma in the two contracted graphs then gives an even number (`Cut3.even`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B S : Finset V} {col : V → Bool}
  {a b c d u v w x y z p q a1 a2 a3 b1 b2 b3 : V} {l : List V}

/-! ### Lists that leave a set -/

/-- A list that starts in `S` and contains an element outside `S` leaves `S` somewhere. -/
lemma chain_cross {S : Finset V} : ∀ (l : List V) (a : V), l.head? = some a → a ∈ S →
    ∀ z ∈ l, z ∉ S → ∃ l1 l2 x y, l = l1 ++ x :: y :: l2 ∧ x ∈ S ∧ y ∉ S ∧ ∀ w ∈ l1, w ∈ S
  | [], _, h, _, _, _, _ => by simp at h
  | [e], a, h, ha, z, hz, hzS => by
    have h1 : e = a := by simpa using h
    have h2 : z = e := by simpa using hz
    rw [h2, h1] at hzS
    exact absurd ha hzS
  | e :: f :: l, a, h, ha, z, hz, hzS => by
    have h1 : e = a := by simpa using h
    by_cases hf : f ∈ S
    · have hz' : z ∈ f :: l := by
        rcases List.mem_cons.1 hz with h2 | hz
        · rw [h2, h1] at hzS
          exact absurd ha hzS
        · exact hz
      obtain ⟨l1, l2, x, y, e1, hx, hy, hl1⟩ := chain_cross (f :: l) f rfl hf z hz' hzS
      refine ⟨e :: l1, l2, x, y, by rw [e1]; rfl, hx, hy, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with h2 | hw
      · rw [h2, h1]; exact ha
      · exact hl1 w hw
    · exact ⟨[], l, e, f, rfl, h1 ▸ ha, hf, by simp⟩

lemma chain_mid {R : V → V → Prop} {l1 l2 : List V} (h : (l1 ++ x :: y :: l2).IsChain R) :
    R x y :=
  (List.isChain_cons_cons.1 (List.isChain_append.1 h).2.1).1

/-- No Hamiltonian path joins two vertices of `T` if at most one edge leaves `T`. -/
lemma P_zero_one_edge {D T : Finset V} (hT : T ⊆ D)
    (hE : ∀ x ∈ T, ∀ y ∈ D, y ∉ T → H.Adj x y → x = c ∧ y = d)
    (hp : p ∈ T) (hq : q ∈ T) (hz : z ∈ D) (hzT : z ∉ T) : P H D p q = 0 := by
  have : PathSet H D p q = ∅ := by
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hl, hh, hlast⟩
    have hzl : z ∈ l := hl.mem.2 hz
    obtain ⟨l1, l2, x, y, e1, hx, hy, -⟩ := chain_cross l p hh hp z hzl hzT
    have hrev : l.reverse.head? = some q := by rw [List.head?_reverse]; exact hlast
    obtain ⟨m1, m2, x', y', e2, hx', hy', -⟩ :=
      chain_cross l.reverse q hrev hq z (List.mem_reverse.2 hzl) hzT
    have hch := hl.chain
    rw [e1] at hch
    have hyD : y ∈ D := hl.mem.1 (by rw [e1]; simp)
    obtain ⟨hxc, hyd⟩ := hE x hx y hyD hy (chain_mid hch)
    rw [hxc, hyd] at e1
    have e3 : l = m2.reverse ++ y' :: x' :: m1.reverse := by
      have := congrArg List.reverse e2
      rw [List.reverse_reverse] at this
      rw [this]; simp
    have hch2 := hl.chain
    rw [e3] at hch2
    have hy'D : y' ∈ D := hl.mem.1 (by rw [e3]; simp)
    obtain ⟨hxc', hyd'⟩ := hE x' hx' y' hy'D hy' (chain_mid hch2).symm
    rw [hxc', hyd'] at e3
    have hnd := hl.nodup
    rw [e1] at hnd
    have hnd' := List.nodup_append.1 hnd
    have e4 : l1 ++ c :: (d :: l2) = (m2.reverse ++ [d]) ++ c :: m1.reverse := by
      rw [← e1, e3]; simp
    obtain ⟨k1, -, -⟩ := (List.append_cons_inj_of_notMem
      (fun hm => hnd'.2.2 c hm c (by simp) rfl) (List.nodup_cons.1 hnd'.2.1).1).1 e4
    exact hnd'.2.2 d (by rw [k1]; simp) d (by simp) rfl
  rw [P, this, Set.ncard_empty]

/-- No Hamiltonian path leaves `T` if no edge does. -/
lemma P_zero_no_edge {D T : Finset V} (hE : ∀ x ∈ T, ∀ y ∈ D, y ∉ T → ¬ H.Adj x y)
    (hp : p ∈ T) (hq : q ∈ D) (hqT : q ∉ T) : P H D p q = 0 := by
  have : PathSet H D p q = ∅ := by
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hl, hh, hlast⟩
    obtain ⟨l1, l2, x, y, e1, hx, hy, -⟩ := chain_cross l p hh hp q (hl.mem.2 hq) hqT
    have hch := hl.chain
    rw [e1] at hch
    exact hE x hx y (hl.mem.1 (by rw [e1]; simp)) hy (chain_mid hch)
  rw [P, this, Set.ncard_empty]

/-! ### A cut of two edges -/

/-- `π(G) = 0` if some path of two edges lies on no Hamiltonian cycle. -/
lemma even_of_two_path_zero (h : CB H B col) (hconn : Conn H B) (hcB : c ∈ B) (ha : a ∈ B)
    (hd : d ∈ B) (hca : H.Adj c a) (had : H.Adj a d) (hcd : c ≠ d) (hu : u ∈ B) (hv : v ∈ B)
    (huv : H.Adj u v) (h0 : P H (B.erase a) c d = 0) : Even (hc H ((B.erase u).erase v)) := by
  obtain ⟨z1, z2, -, -, e, k1, k2⟩ := two_path h hconn hcB ha hd hca had hcd hu hv huv
  rw [h0] at e
  have e0 : P H ((B.erase a).erase d) z1 c = 0 := by omega
  rw [e0] at k1
  unfold Nat.ModEq at k1
  exact Nat.even_iff.2 (by omega)

lemma cut_two_aux (h : CB H B col) (hconn : Conn H B) (hS : S ⊆ B) (ha : a ∈ S) (hb : b ∈ B)
    (hbS : b ∉ S) (hab : H.Adj a b) (hac : a ≠ c)
    (hcut : ∀ x ∈ S, ∀ y ∈ B, y ∉ S → H.Adj x y → (x = a ∧ y = b) ∨ (x = c ∧ y = d))
    (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v) : Even (hc H ((B.erase u).erase v)) := by
  obtain ⟨a', a'', hba', hba'', ha'a'', hN⟩ :=
    card_three_of_one (h.cubic a (hS ha)) (mem_nb.2 ⟨hb, hab⟩)
  have m' : a' ∈ nb H B a := by rw [hN]; simp
  have m'' : a'' ∈ nb H B a := by rw [hN]; simp
  have inS : ∀ w ∈ nb H B a, w ≠ b → w ∈ S := by
    intro w hw hwb
    by_contra hwS
    rcases hcut a ha w (nb_mem hw) hwS (nb_adj hw) with ⟨-, k⟩ | ⟨k, -⟩
    · exact hwb k
    · exact hac k
  have h0 : P H (B.erase a) a' a'' = 0 := by
    apply P_zero_one_edge (c := c) (d := d) (T := S.erase a) (z := b)
    · exact Finset.erase_subset_erase a hS
    · intro x hx y hy hyT hxy
      have hyS : y ∉ S := fun k => hyT (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hy, k⟩)
      rcases hcut x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hyS hxy with
        ⟨k, -⟩ | k
      · exact absurd k (Finset.ne_of_mem_erase hx)
      · exact k
    · exact Finset.mem_erase.2 ⟨(nb_adj m').ne', inS a' m' hba'.symm⟩
    · exact Finset.mem_erase.2 ⟨(nb_adj m'').ne', inS a'' m'' hba''.symm⟩
    · exact Finset.mem_erase.2 ⟨fun k => hbS (k ▸ ha), hb⟩
    · exact fun k => hbS (Finset.mem_of_mem_erase k)
  exact even_of_two_path_zero h hconn (nb_mem m') (hS ha) (nb_mem m'') (nb_adj m').symm
    (nb_adj m'') ha'a'' hu hv huv h0

/-- **Corollary R6, two edges.** If exactly the two edges `ab` and `cd` leave `S`, then
`π(G) = 0`. -/
theorem cut_two (h : CB H B col) (hconn : Conn H B) (hS : S ⊆ B) (ha : a ∈ S) (hc' : c ∈ S)
    (hb : b ∈ B) (hd : d ∈ B) (hbS : b ∉ S) (hdS : d ∉ S) (hab : H.Adj a b)
    (hne : a ≠ c ∨ b ≠ d)
    (hcut : ∀ x ∈ S, ∀ y ∈ B, y ∉ S → H.Adj x y → (x = a ∧ y = b) ∨ (x = c ∧ y = d))
    (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v) : Even (hc H ((B.erase u).erase v)) := by
  by_cases hac : a = c
  · have hbd : b ≠ d := hne.resolve_left (not_not.2 hac)
    refine cut_two_aux (S := B \ S) (a := b) (b := a) (c := d) (d := c) h hconn
      Finset.sdiff_subset (Finset.mem_sdiff.2 ⟨hb, hbS⟩) (hS ha)
      (fun k => (Finset.mem_sdiff.1 k).2 ha) hab.symm hbd ?_ hu hv huv
    intro x hx y hy hyS hxy
    have hx' := Finset.mem_sdiff.1 hx
    have hyS' : y ∈ S := by
      by_contra k
      exact hyS (Finset.mem_sdiff.2 ⟨hy, k⟩)
    rcases hcut y hyS' x hx'.1 hx'.2 hxy.symm with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl ⟨k2, k1⟩
    · exact Or.inr ⟨k2, k1⟩
  · exact cut_two_aux h hconn hS ha hb hbS hab hac hcut hu hv huv

/-! ### A cut of three edges with a common end -/

lemma cut_three_shared (h : CB H B col) (hconn : Conn H B) (hS : S ⊆ B) (hx : x ∈ S)
    (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (ob1 : b1 ∉ S) (ob2 : b2 ∉ S) (b12 : b1 ≠ b2)
    (adj1 : H.Adj x b1) (adj2 : H.Adj x b2) (ha3 : a3 ∈ S) (hb3 : b3 ∈ B) (ob3 : b3 ∉ S)
    (adj3 : H.Adj a3 b3) (hne : a3 ≠ x ∨ (b3 ≠ b1 ∧ b3 ≠ b2))
    (hcut : ∀ w ∈ S, ∀ y ∈ B, y ∉ S → H.Adj w y →
      (w = x ∧ y = b1) ∨ (w = x ∧ y = b2) ∨ (w = a3 ∧ y = b3))
    (hS1 : 1 < S.card) (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v) :
    Even (hc H ((B.erase u).erase v)) := by
  have m1 : b1 ∈ nb H B x := mem_nb.2 ⟨hb1, adj1⟩
  have m2 : b2 ∈ nb H B x := mem_nb.2 ⟨hb2, adj2⟩
  by_cases e : a3 = x
  · exfalso
    rw [e] at adj3 hcut
    obtain ⟨n1, n2⟩ := hne.resolve_left (not_not.2 e)
    have hN : nb H B x = {b1, b2, b3} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [m1, m2, mem_nb.2 ⟨hb3, adj3⟩]
      · rw [h.cubic x (hS hx), Finset.card_eq_three.2 ⟨b1, b2, b3, b12, n1.symm, n2.symm, rfl⟩]
    obtain ⟨w, hw, hwx⟩ := Finset.exists_mem_ne hS1 x
    have hcl := hconn (S.erase x) ((Finset.erase_subset _ _).trans hS)
      ⟨w, Finset.mem_erase.2 ⟨hwx, hw⟩⟩ (by
        intro a ha b hb hab
        have haS := Finset.mem_of_mem_erase ha
        have hbx : b ≠ x := by
          rintro rfl
          have : a ∈ nb H B b := mem_nb.2 ⟨hS haS, hab.symm⟩
          rw [hN] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          exacts [ob1 haS, ob2 haS, ob3 haS]
        refine Finset.mem_erase.2 ⟨hbx, ?_⟩
        by_contra hbS
        rcases hcut a haS b hb hbS hab with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ <;>
          exact Finset.ne_of_mem_erase ha k)
    have : x ∈ S.erase x := by rw [hcl]; exact hS hx
    exact Finset.notMem_erase x S this
  · obtain ⟨x', hx'1, hx'2, hN⟩ := card_three_of_two (h.cubic x (hS hx)) m1 m2 b12
    have m' : x' ∈ nb H B x := by rw [hN]; simp
    have hx'S : x' ∈ S := by
      by_contra k
      rcases hcut x hx x' (nb_mem m') k (nb_adj m') with ⟨-, k'⟩ | ⟨-, k'⟩ | ⟨k', -⟩
      exacts [hx'1 k', hx'2 k', e k'.symm]
    refine cut_two (S := S.erase x) (a := x') (b := x) (c := a3) (d := b3) h hconn
      ((Finset.erase_subset _ _).trans hS) (Finset.mem_erase.2 ⟨(nb_adj m').ne', hx'S⟩)
      (Finset.mem_erase.2 ⟨e, ha3⟩) (hS hx) hb3 (Finset.notMem_erase x S)
      (fun k => ob3 (Finset.mem_of_mem_erase k)) (nb_adj m').symm
      (Or.inr fun k => ob3 (k ▸ hx)) ?_ hu hv huv
    intro w hw y hy hyS hwy
    have hwS := Finset.mem_of_mem_erase hw
    by_cases hyx : y = x
    · left
      refine ⟨?_, hyx⟩
      have : w ∈ nb H B x := mem_nb.2 ⟨hS hwS, hyx ▸ hwy.symm⟩
      rw [hN] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [absurd hwS ob1, absurd hwS ob2, rfl]
    · have hyS' : y ∉ S := fun k => hyS (Finset.mem_erase.2 ⟨hyx, k⟩)
      rcases hcut w hwS y hy hyS' hwy with ⟨k, -⟩ | ⟨k, -⟩ | k
      · exact absurd k (Finset.ne_of_mem_erase hw)
      · exact absurd k (Finset.ne_of_mem_erase hw)
      · exact Or.inr k

/-! ### A cut of three disjoint edges -/

/-- Exactly the three edges `a_i b_i` leave `S`, and they have no common ends. -/
structure Cut3 (H : SimpleGraph V) (B S : Finset V) (a1 a2 a3 b1 b2 b3 : V) : Prop where
  sub : S ⊆ B
  ma1 : a1 ∈ S
  ma2 : a2 ∈ S
  ma3 : a3 ∈ S
  mb1 : b1 ∈ B
  mb2 : b2 ∈ B
  mb3 : b3 ∈ B
  ob1 : b1 ∉ S
  ob2 : b2 ∉ S
  ob3 : b3 ∉ S
  adj1 : H.Adj a1 b1
  adj2 : H.Adj a2 b2
  adj3 : H.Adj a3 b3
  a12 : a1 ≠ a2
  a13 : a1 ≠ a3
  a23 : a2 ≠ a3
  b12 : b1 ≠ b2
  b13 : b1 ≠ b3
  b23 : b2 ≠ b3
  cut : ∀ x ∈ S, ∀ y ∈ B, y ∉ S → H.Adj x y →
    (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) ∨ (x = a3 ∧ y = b3)

lemma Cut3.compl (k : Cut3 H B S a1 a2 a3 b1 b2 b3) : Cut3 H B (B \ S) b1 b2 b3 a1 a2 a3 where
  sub := Finset.sdiff_subset
  ma1 := Finset.mem_sdiff.2 ⟨k.mb1, k.ob1⟩
  ma2 := Finset.mem_sdiff.2 ⟨k.mb2, k.ob2⟩
  ma3 := Finset.mem_sdiff.2 ⟨k.mb3, k.ob3⟩
  mb1 := k.sub k.ma1
  mb2 := k.sub k.ma2
  mb3 := k.sub k.ma3
  ob1 := fun h => (Finset.mem_sdiff.1 h).2 k.ma1
  ob2 := fun h => (Finset.mem_sdiff.1 h).2 k.ma2
  ob3 := fun h => (Finset.mem_sdiff.1 h).2 k.ma3
  adj1 := k.adj1.symm
  adj2 := k.adj2.symm
  adj3 := k.adj3.symm
  a12 := k.b12
  a13 := k.b13
  a23 := k.b23
  b12 := k.a12
  b13 := k.a13
  b23 := k.a23
  cut := by
    intro x hx y hy hyS hxy
    have hx' := Finset.mem_sdiff.1 hx
    have hyS' : y ∈ S := by
      by_contra h
      exact hyS (Finset.mem_sdiff.2 ⟨hy, h⟩)
    rcases k.cut y hyS' x hx'.1 hx'.2 hxy.symm with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl ⟨k2, k1⟩
    · exact Or.inr (Or.inl ⟨k2, k1⟩)
    · exact Or.inr (Or.inr ⟨k2, k1⟩)

/-- A vertex of `S` has three neighbours in `S`, or two if it is an end of a cut edge. -/
lemma Cut3.card_in (h : CB H B col) (k : Cut3 H B S a1 a2 a3 b1 b2 b3) (hx : x ∈ S) :
    ((nb H B x).filter (· ∈ S)).card + (if x ∈ ({a1, a2, a3} : Finset V) then 1 else 0) = 3 := by
  rw [← h.cubic x (k.sub hx), ← Finset.card_filter_add_card_filter_not (s := nb H B x) (· ∈ S)]
  congr 1
  split_ifs with hxA
  · symm
    rw [Finset.card_eq_one]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl
    · refine ⟨b1, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_nb]
      constructor
      · rintro ⟨⟨hyB, hxy⟩, hyS⟩
        rcases k.cut _ hx y hyB hyS hxy with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
        exacts [e, absurd e k.a12, absurd e k.a13]
      · rintro rfl
        exact ⟨⟨k.mb1, k.adj1⟩, k.ob1⟩
    · refine ⟨b2, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_nb]
      constructor
      · rintro ⟨⟨hyB, hxy⟩, hyS⟩
        rcases k.cut _ hx y hyB hyS hxy with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
        exacts [absurd e.symm k.a12, e, absurd e k.a23]
      · rintro rfl
        exact ⟨⟨k.mb2, k.adj2⟩, k.ob2⟩
    · refine ⟨b3, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_nb]
      constructor
      · rintro ⟨⟨hyB, hxy⟩, hyS⟩
        rcases k.cut _ hx y hyB hyS hxy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
        exacts [absurd e.symm k.a13, absurd e.symm k.a23, e]
      · rintro rfl
        exact ⟨⟨k.mb3, k.adj3⟩, k.ob3⟩
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyS
    rcases k.cut x hx y (nb_mem hy) hyS (nb_adj hy) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
      exact hxA (by simp [e])

/-- The three ends of the cut edges in `S` have the same colour. -/
lemma Cut3.col_eq (h : CB H B col) (k : Cut3 H B S a1 a2 a3 b1 b2 b3) :
    col a1 = col a2 ∧ col a1 = col a3 := by
  set A : Finset V := {a1, a2, a3} with hA
  set Sb : Finset V := S.filter (fun w => col w = true) with hSb
  set Sw : Finset V := S.filter (fun w => ¬ col w = true) with hSw
  have dc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Sb) (t := Sw) H.Adj
  have e1 : ∀ x ∈ Sb, (Sw.bipartiteAbove H.Adj x).card + (if x ∈ A then 1 else 0) = 3 := by
    intro x hx
    obtain ⟨hxS, hxc⟩ := Finset.mem_filter.1 hx
    rw [← k.card_in h hxS]
    congr 2
    ext y
    simp only [Finset.bipartiteAbove, Finset.mem_filter, mem_nb, hSw]
    constructor
    · rintro ⟨⟨hyS, -⟩, hxy⟩
      exact ⟨⟨k.sub hyS, hxy⟩, hyS⟩
    · rintro ⟨⟨hyB, hxy⟩, hyS⟩
      refine ⟨⟨hyS, fun hc => ?_⟩, hxy⟩
      exact h.bip x (k.sub hxS) y hyB hxy (hxc.trans hc.symm)
  have e2 : ∀ y ∈ Sw, (Sb.bipartiteBelow H.Adj y).card + (if y ∈ A then 1 else 0) = 3 := by
    intro y hy
    obtain ⟨hyS, hyc⟩ := Finset.mem_filter.1 hy
    rw [← k.card_in h hyS]
    congr 2
    ext x
    simp only [Finset.bipartiteBelow, Finset.mem_filter, mem_nb, hSb]
    constructor
    · rintro ⟨⟨hxS, -⟩, hxy⟩
      exact ⟨⟨k.sub hxS, hxy.symm⟩, hxS⟩
    · rintro ⟨⟨hxB, hyx⟩, hxS⟩
      refine ⟨⟨hxS, ?_⟩, hyx.symm⟩
      have := h.bip y (k.sub hyS) x hxB hyx
      cases hcx : col x
      · cases hcy : col y
        · exact absurd (hcy.trans hcx.symm) this
        · exact absurd hcy hyc
      · rfl
  have s1 := Finset.sum_congr rfl e1
  have s2 := Finset.sum_congr rfl e2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole] at s1 s2
  have hAS : ∀ w ∈ A, w ∈ S := by
    intro w hw
    simp only [hA, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [k.ma1, k.ma2, k.ma3]
  have f1 : Sb.filter (· ∈ A) = A.filter (fun w => col w = true) := by
    ext w
    simp only [Finset.mem_filter, hSb]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hAS w h1, h2⟩, h1⟩
  have f2 : Sw.filter (· ∈ A) = A.filter (fun w => ¬ col w = true) := by
    ext w
    simp only [Finset.mem_filter, hSw]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hAS w h1, h2⟩, h1⟩
  rw [f1] at s1
  rw [f2] at s2
  have f3 := Finset.card_filter_add_card_filter_not (s := A) (fun w => col w = true)
  have cA : A.card = 3 := Finset.card_eq_three.2 ⟨a1, a2, a3, k.a12, k.a13, k.a23, rfl⟩
  have f4 : (A.filter (fun w => col w = true)).card =
      (if col a1 = true then 1 else 0) + (if col a2 = true then 1 else 0) +
        (if col a3 = true then 1 else 0) := by
    rw [Finset.card_filter, hA, sum_three k.a12 k.a13 k.a23]
  have key : (A.filter (fun w => col w = true)).card = 0 ∨
      (A.filter (fun w => col w = true)).card = 3 := by
    simp only [Nat.cast_id] at s1 s2
    omega
  rw [f4] at key
  cases h1 : col a1 <;> cases h2 : col a2 <;> cases h3 : col a3 <;> simp [h1, h2, h3] at key ⊢

/-- The side `S` with the other side contracted to the vertex `s`, joined to `a1, a2, a3`. -/
def contr (H : SimpleGraph V) (S : Finset V) (s a1 a2 a3 : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ∈ S ∧ y ∈ S ∧ H.Adj x y) ∨ (x = s ∧ (y = a1 ∨ y = a2 ∨ y = a3)) ∨
    (y = s ∧ (x = a1 ∨ x = a2 ∨ x = a3)))
  symm := ⟨by
    rintro x y ⟨hne, h | h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

lemma contr_adj {s : V} : (contr H S s a1 a2 a3).Adj x y ↔
    x ≠ y ∧ ((x ∈ S ∧ y ∈ S ∧ H.Adj x y) ∨ (x = s ∧ (y = a1 ∨ y = a2 ∨ y = a3)) ∨
      (y = s ∧ (x = a1 ∨ x = a2 ∨ x = a3))) := Iff.rfl

lemma contr_adj_in {s : V} (hs : s ∉ S) (hx : x ∈ S) (hy : y ∈ S) :
    (contr H S s a1 a2 a3).Adj x y ↔ H.Adj x y := by
  rw [contr_adj]
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact h.2.2
    · exact absurd (h.1 ▸ hx) hs
    · exact absurd (h.1 ▸ hy) hs
  · intro h
    exact ⟨h.ne, Or.inl ⟨hx, hy, h⟩⟩

/-- The contracted graph is cubic and bipartite. -/
lemma Cut3.CB_contr (h : CB H B col) (k : Cut3 H B S a1 a2 a3 b1 b2 b3) :
    CB (contr H S b1 a1 a2 a3) (insert b1 S) (fun w => if w = b1 then !col a1 else col w) := by
  obtain ⟨c12, c13⟩ := k.col_eq h
  have hne : ∀ w ∈ S, w ≠ b1 := fun w hw e => k.ob1 (e ▸ hw)
  refine ⟨fun w hw => ?_, fun a ha b hb hab => ?_⟩
  · rcases Finset.mem_insert.1 hw with rfl | hwS
    · have : nb (contr H S w a1 a2 a3) (insert w S) w = {a1, a2, a3} := by
        ext y
        simp only [mem_nb, contr_adj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hne', h1 | h1 | h1⟩
          · exact absurd h1.1 k.ob1
          · exact h1.2
          · exact absurd h1.1.symm hne'
        · intro hy
          have hyS : y ∈ S := by
            rcases hy with rfl | rfl | rfl
            exacts [k.ma1, k.ma2, k.ma3]
          exact ⟨Or.inr hyS, (hne y hyS).symm, Or.inr (Or.inl ⟨trivial, hy⟩)⟩
      rw [this, Finset.card_eq_three]
      exact ⟨a1, a2, a3, k.a12, k.a13, k.a23, rfl⟩
    · have ci := k.card_in h hwS
      by_cases hwA : w ∈ ({a1, a2, a3} : Finset V)
      · rw [ite_eq_left hwA] at ci
        have : nb (contr H S b1 a1 a2 a3) (insert b1 S) w =
            insert b1 ((nb H B w).filter (· ∈ S)) := by
          ext y
          simp only [mem_nb, contr_adj, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨-, -, h1 | h1 | h1⟩
            · exact Or.inr ⟨⟨k.sub h1.2.1, h1.2.2⟩, h1.2.1⟩
            · exact absurd h1.1 (hne w hwS)
            · exact Or.inl h1.1
          · rintro (rfl | ⟨⟨hyB, hwy⟩, hyS⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
              exact ⟨Or.inl rfl, hne w hwS, Or.inr (Or.inr ⟨rfl, hwA⟩)⟩
            · exact ⟨Or.inr hyS, hwy.ne, Or.inl ⟨hwS, hyS, hwy⟩⟩
        rw [this, Finset.card_insert_of_notMem (fun hm => k.ob1 (Finset.mem_filter.1 hm).2)]
        omega
      · rw [ite_eq_right hwA] at ci
        have : nb (contr H S b1 a1 a2 a3) (insert b1 S) w = (nb H B w).filter (· ∈ S) := by
          ext y
          simp only [mem_nb, contr_adj, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨-, -, h1 | h1 | h1⟩
            · exact ⟨⟨k.sub h1.2.1, h1.2.2⟩, h1.2.1⟩
            · exact absurd h1.1 (hne w hwS)
            · exact absurd (by simpa using h1.2) hwA
          · rintro ⟨⟨hyB, hwy⟩, hyS⟩
            exact ⟨Or.inr hyS, hwy.ne, Or.inl ⟨hwS, hyS, hwy⟩⟩
        rw [this]
        omega
  · rw [contr_adj] at hab
    obtain ⟨-, h1 | h1 | h1⟩ := hab
    · rw [ite_eq_right (hne a h1.1), ite_eq_right (hne b h1.2.1)]
      exact h.bip a (k.sub h1.1) b (k.sub h1.2.1) h1.2.2
    · have hbS : b ∈ S := by
        rcases h1.2 with rfl | rfl | rfl
        exacts [k.ma1, k.ma2, k.ma3]
      have hcb : col b = col a1 := by
        rcases h1.2 with rfl | rfl | rfl
        exacts [rfl, c12.symm, c13.symm]
      rw [ite_eq_left h1.1, ite_eq_right (hne b hbS), hcb]
      cases col a1 <;> simp
    · have haS : a ∈ S := by
        rcases h1.2 with rfl | rfl | rfl
        exacts [k.ma1, k.ma2, k.ma3]
      have hca : col a = col a1 := by
        rcases h1.2 with rfl | rfl | rfl
        exacts [rfl, c12.symm, c13.symm]
      rw [ite_eq_left h1.1, ite_eq_right (hne a haS), hca]
      cases col a1 <;> simp

/-- The Hamiltonian paths of the side `S` without `a1` that end at a neighbour `p` of `a1`:
those from `a2` and those from `a3` have the same parity. -/
lemma Cut3.side_parity (h : CB H B col) (k : Cut3 H B S a1 a2 a3 b1 b2 b3) (hp : p ∈ S)
    (hpa : H.Adj p a1) : P H (S.erase a1) a2 p ≡ P H (S.erase a1) a3 p [MOD 2] := by
  have hCB := k.CB_contr h
  have hne : ∀ w ∈ S, w ≠ b1 := fun w hw e => k.ob1 (e ▸ hw)
  have ad1 : (contr H S b1 a1 a2 a3).Adj p a1 := (contr_adj_in k.ob1 hp k.ma1).2 hpa
  have ad2 : (contr H S b1 a1 a2 a3).Adj a1 b1 :=
    ⟨hne a1 k.ma1, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  have ad3 : (contr H S b1 a1 a2 a3).Adj b1 a2 :=
    ⟨(hne a2 k.ma2).symm, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)⟩
  have ad4 : (contr H S b1 a1 a2 a3).Adj b1 a3 :=
    ⟨(hne a3 k.ma3).symm, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)⟩
  have p2 : Path3 (contr H S b1 a1 a2 a3) (insert b1 S) p a1 b1 a2 :=
    ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem k.ma1, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem k.ma2, ad1, ad2, ad3, hne p hp, k.a12⟩
  have p3 : Path3 (contr H S b1 a1 a2 a3) (insert b1 S) p a1 b1 a3 :=
    ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem k.ma1, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem k.ma3, ad1, ad2, ad4, hne p hp, k.a13⟩
  have e2 := prefix_lemma hCB p2
  have e3 := prefix_lemma hCB p3
  have eD : ((insert b1 S).erase a1).erase b1 = S.erase a1 := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · exact absurd h3 h1
      · exact ⟨h2, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hne w h2, h1, Or.inr h2⟩
  have ec : ∀ a b, P (contr H S b1 a1 a2 a3) (S.erase a1) a b = P H (S.erase a1) a b :=
    fun a b => P_congr fun x hx y hy =>
      contr_adj_in k.ob1 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
  rw [eD, ec] at e2 e3
  exact e2.trans e3.symm

/-- A Hamiltonian path of `G − a1 − b1` from the side of `b1` to the side of `a1` crosses the
cut exactly once, through `b2 a2` or through `b3 a3`. -/
lemma Cut3.split (k : Cut3 H B S a1 a2 a3 b1 b2 b3) (hp : p ∈ S) (hpa : p ≠ a1) (hq : q ∈ B)
    (hqS : q ∉ S) (hqb : q ≠ b1) :
    P H ((B.erase a1).erase b1) q p =
      P H ((B \ S).erase b1) q b2 * P H (S.erase a1) a2 p +
        P H ((B \ S).erase b1) q b3 * P H (S.erase a1) a3 p := by
  have fD : ∀ z, z ∈ (B.erase a1).erase b1 ↔ z ∈ (B \ S).erase b1 ∨ z ∈ S.erase a1 := by
    intro z
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hz : z ∈ S
      · exact Or.inr ⟨h2, hz⟩
      · exact Or.inl ⟨h1, h3, hz⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun e => h3 (e ▸ k.ma1), h2⟩
      · exact ⟨fun e => k.ob1 (e ▸ h2), h1, k.sub h2⟩
  have dj : ∀ z, z ∈ (B \ S).erase b1 → z ∉ S.erase a1 := by
    intro z h1 h2
    exact (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase h1)).2 (Finset.mem_of_mem_erase h2)
  have hX : ∀ x ∈ (B \ S).erase b1, ∀ y ∈ S.erase a1, H.Adj x y →
      (y = a2 ∧ x = b2) ∨ (y = a3 ∧ x = b3) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hx)
    rcases k.cut y (Finset.mem_of_mem_erase hy) x hx'.1 hx'.2 hxy.symm with ⟨e, -⟩ | e | e
    · exact absurd e (Finset.ne_of_mem_erase hy)
    · exact Or.inl e
    · exact Or.inr e
  have hqT : q ∈ (B \ S).erase b1 := Finset.mem_erase.2 ⟨hqb, Finset.mem_sdiff.2 ⟨hq, hqS⟩⟩
  have hpS : p ∈ S.erase a1 := Finset.mem_erase.2 ⟨hpa, hp⟩
  have key : (PathSet H ((B.erase a1).erase b1) q p).ncard =
      ∑ i ∈ ({(a2, b2), (a3, b3)} : Finset (V × V)),
        ((PathSet H ((B \ S).erase b1) q i.2) ×ˢ (PathSet H (S.erase a1) i.1 p)).ncard := by
    apply ncard_eq_sum_param _ ({(a2, b2), (a3, b3)} : Finset (V × V))
      (fun i => (PathSet H ((B \ S).erase b1) q i.2) ×ˢ (PathSet H (S.erase a1) i.1 p))
      (fun _ pr => pr.1 ++ pr.2)
    · intro i _
      exact Set.Finite.prod finite_pathSet finite_pathSet
    · -- two paths give one
      rintro ⟨aj, bj⟩ hi ⟨l2, l1⟩ ⟨⟨hl2, hh2, hlast2⟩, ⟨hl1, hh1, hlast1⟩⟩
      dsimp only at *
      have hadj : H.Adj bj aj := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [k.adj2.symm, k.adj3.symm]
      have n1 : l1 ≠ [] := ne_nil_of_head? hh1
      have n2 : l2 ≠ [] := ne_nil_of_head? hh2
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · refine List.nodup_append.2 ⟨hl2.nodup, hl1.nodup, fun a ha b hb e => ?_⟩
        subst e
        exact dj a (hl2.mem.1 ha) (hl1.mem.1 hb)
      · ext z
        rw [List.mem_toFinset, List.mem_append, hl2.mem, hl1.mem, fD]
      · refine List.isChain_append.2 ⟨hl2.chain, hl1.chain, fun x hx y hy => ?_⟩
        rw [hlast2] at hx
        rw [hh1] at hy
        simp at hx hy
        subst hx hy
        exact hadj
      · rw [List.head?_append_of_ne_nil _ n2]; exact hh2
      · rw [List.getLast?_append_of_ne_nil _ n1]; exact hlast1
    · -- a path splits at its only crossing
      rintro l ⟨hl, hh, hlast⟩
      have hpl : p ∈ l := hl.mem.2 ((fD p).2 (Or.inr hpS))
      obtain ⟨l1', l2', x, y, e1, hx, hy, hl1'⟩ :=
        chain_cross l q hh hqT p hpl (fun hm => dj p hm hpS)
      have hnd := hl.nodup
      have hch := hl.chain
      rw [e1] at hnd hch
      have memD : ∀ z, z ∈ l → z ∈ (B.erase a1).erase b1 := fun z hz => hl.mem.1 hz
      have hyS : y ∈ S.erase a1 := ((fD y).1 (memD y (by rw [e1]; simp))).resolve_left hy
      have hxy := hX x hx y hyS (chain_mid hch)
      -- the rest of the path stays on the side of `p`
      have rest : ∀ w ∈ y :: l2', w ∈ S.erase a1 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨w, hw, hwS⟩ := hcon
        obtain ⟨r1, r2, x2, y2, e2, hx2, hy2, -⟩ := chain_cross (y :: l2') y rfl hyS w hw hwS
        rw [e2] at hnd hch e1
        have hy2T : y2 ∈ (B \ S).erase b1 := ((fD y2).1 (memD y2 (by rw [e1]; simp))).resolve_right hy2
        have hch' := (List.isChain_append.1 hch).2.1
        have hxy2 := hX y2 hy2T x2 hx2 (chain_mid (List.isChain_cons.1 hch').2).symm
        have hpl2 : p ∈ y2 :: r2 := by
          have : l = (l1' ++ x :: r1 ++ [x2]) ++ (y2 :: r2) := by rw [e1]; simp
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y2 r2)] at hlast
          exact List.mem_of_getLast? hlast
        obtain ⟨r3, r4, x3, y3, e3, hx3, hy3, -⟩ :=
          chain_cross (y2 :: r2) y2 rfl hy2T p hpl2 (fun hm => dj p hm hpS)
        rw [e3] at hnd hch e1
        have hy3S : y3 ∈ S.erase a1 := ((fD y3).1 (memD y3 (by rw [e1]; simp))).resolve_left hy3
        have hch'' := (List.isChain_cons.1 (List.isChain_append.1
          (List.isChain_cons.1 (List.isChain_append.1 hch).2.1).2).2.1).2
        have hxy3 := hX x3 hx3 y3 hy3S (chain_mid hch'')
        have nx := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1)
        have nx2 := (List.nodup_cons.1 (List.nodup_append.1 nx.2).2.1).1
        have y2m : y2 ∈ r3 ++ x3 :: y3 :: r4 := by rw [← e3]; simp
        have c1 : x ≠ y2 := fun e => nx.1 (by rw [e]; simp [y2m])
        have c3 : x ≠ x3 := fun e => nx.1 (by rw [e]; simp)
        have c2 : x2 ≠ y3 := fun e => nx2 (by rw [e]; simp)
        rcases hxy with ⟨-, f1⟩ | ⟨-, f1⟩ <;> rcases hxy2 with ⟨f2, f2'⟩ | ⟨f2, f2'⟩ <;>
          rcases hxy3 with ⟨f3, f3'⟩ | ⟨f3, f3'⟩ <;>
          first
            | exact c1 (f1.trans f2'.symm)
            | exact c3 (f1.trans f3'.symm)
            | exact c2 (f2.trans f3.symm)
      have el : l = (l1' ++ [x]) ++ (y :: l2') := by rw [e1]; simp
      have hnd2 : ((l1' ++ [x]) ++ (y :: l2')).Nodup := by rw [← el]; exact hl.nodup
      have hch2 : ((l1' ++ [x]) ++ (y :: l2')).IsChain H.Adj := by rw [← el]; exact hl.chain
      have left : ∀ w ∈ l1' ++ [x], w ∈ (B \ S).erase b1 := by
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact hl1' w hw
        · rw [List.mem_singleton.1 hw]; exact hx
      have hnd3 := List.nodup_append.1 hnd2
      have hch3 := List.isChain_append.1 hch2
      have pL : IsPath H ((B \ S).erase b1) (l1' ++ [x]) := by
        refine ⟨hnd3.1, ?_, hch3.1⟩
        ext z
        rw [List.mem_toFinset]
        constructor
        · exact left z
        · intro hz
          have : z ∈ l := hl.mem.2 ((fD z).2 (Or.inl hz))
          rw [el] at this
          rcases List.mem_append.1 this with h1 | h1
          · exact h1
          · exact absurd (rest z h1) (dj z hz)
      have pR : IsPath H (S.erase a1) (y :: l2') := by
        refine ⟨hnd3.2.1, ?_, hch3.2.1⟩
        ext z
        rw [List.mem_toFinset]
        constructor
        · exact rest z
        · intro hz
          have : z ∈ l := hl.mem.2 ((fD z).2 (Or.inr hz))
          rw [el] at this
          rcases List.mem_append.1 this with h1 | h1
          · exact absurd hz (dj z (left z h1))
          · exact h1
      have hhL : (l1' ++ [x]).head? = some q := by
        rw [el, List.head?_append_of_ne_nil _ (by simp)] at hh
        exact hh
      have hlR : (y :: l2').getLast? = some p := by
        rw [el, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y l2')] at hlast
        exact hlast
      rcases hxy with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · refine ⟨(a2, b2), by simp, (l1' ++ [x], y :: l2'), ⟨⟨pL, hhL, ?_⟩, ⟨pR, ?_, hlR⟩⟩,
          el.symm⟩
        · rw [List.getLast?_concat, f2]
        · rw [f1]; rfl
      · refine ⟨(a3, b3), by simp, (l1' ++ [x], y :: l2'), ⟨⟨pL, hhL, ?_⟩, ⟨pR, ?_, hlR⟩⟩,
          el.symm⟩
        · rw [List.getLast?_concat, f2]
        · rw [f1]; rfl
    · -- the splitting is unique
      rintro ⟨ai, bi⟩ - ⟨aj, bj⟩ - ⟨l2, l1⟩ ⟨⟨hl2, hh2, hlast2⟩, ⟨hl1, hh1, hlast1⟩⟩ ⟨m2, m1⟩
        ⟨⟨hm2, hg2, hmast2⟩, ⟨hm1, hg1, hmast1⟩⟩ e
      dsimp only at *
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hl2.length, hm2.length])
      subst e1 e2
      rw [hh1] at hg1
      rw [hlast2] at hmast2
      rw [Option.some.inj hg1, Option.some.inj hmast2]
      exact ⟨rfl, rfl⟩
  have hne : (a2, b2) ≠ (a3, b3) := fun e => k.a23 (Prod.mk.inj e).1
  rw [P, key, Finset.sum_pair hne, Set.ncard_prod, Set.ncard_prod]
  rfl

/-- **Corollary R6, three disjoint edges.** -/
theorem Cut3.even (h : CB H B col) (hconn : Conn H B) (k : Cut3 H B S a1 a2 a3 b1 b2 b3)
    (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v) : Even (hc H ((B.erase u).erase v)) := by
  obtain ⟨p, p', hb1p, -, -, hN⟩ :=
    card_three_of_one (h.cubic a1 (k.sub k.ma1)) (mem_nb.2 ⟨k.mb1, k.adj1⟩)
  have mp : p ∈ nb H B a1 := by rw [hN]; simp
  have hpS : p ∈ S := by
    by_contra hc
    rcases k.cut a1 k.ma1 p (nb_mem mp) hc (nb_adj mp) with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
    exacts [hb1p e.symm, k.a12 e, k.a13 e]
  obtain ⟨q, q', ha1q, -, -, hN'⟩ :=
    card_three_of_one (h.cubic b1 k.mb1) (mem_nb.2 ⟨k.sub k.ma1, k.adj1.symm⟩)
  have mq : q ∈ nb H B b1 := by rw [hN']; simp
  have hqS : q ∉ S := by
    intro hc
    rcases k.cut q hc b1 k.mb1 k.ob1 (nb_adj mq).symm with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    exacts [ha1q e.symm, k.b12 e, k.b13 e]
  have sp := k.split hpS (nb_adj mp).ne' (nb_mem mq) hqS (nb_adj mq).ne'
  have s1 := k.side_parity h hpS (nb_adj mp).symm
  have s2 := k.compl.side_parity h (Finset.mem_sdiff.2 ⟨nb_mem mq, hqS⟩) (nb_adj mq).symm
  rw [P_comm H _ b2 q, P_comm H _ b3 q] at s2
  have p3 : Path3 H B p a1 b1 q :=
    ⟨nb_mem mp, k.sub k.ma1, k.mb1, nb_mem mq, (nb_adj mp).symm, k.adj1, nb_adj mq,
      fun e => k.ob1 (e ▸ hpS), fun e => hqS (e ▸ k.ma1)⟩
  have pl := prefix_lemma h p3
  have dp := del_parity h hconn (nb_mem mp) (k.sub k.ma1) (nb_adj mp).symm hu hv huv
  have hm := Nat.ModEq.mul s2 s1
  rw [sp] at pl
  unfold Nat.ModEq at *
  exact Nat.even_iff.2 (by omega)

/-! ### The general statement for three edges -/

lemma cut_three_side (h : CB H B col) (hconn : Conn H B) (hS : S ⊆ B) (ha1 : a1 ∈ S)
    (ha2 : a2 ∈ S) (ha3 : a3 ∈ S) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb3 : b3 ∈ B) (ob1 : b1 ∉ S)
    (ob2 : b2 ∉ S) (ob3 : b3 ∉ S) (adj1 : H.Adj a1 b1) (adj2 : H.Adj a2 b2) (adj3 : H.Adj a3 b3)
    (n12 : a1 ≠ a2 ∨ b1 ≠ b2) (n13 : a1 ≠ a3 ∨ b1 ≠ b3) (n23 : a2 ≠ a3 ∨ b2 ≠ b3)
    (hcut : ∀ x ∈ S, ∀ y ∈ B, y ∉ S → H.Adj x y →
      (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) ∨ (x = a3 ∧ y = b3))
    (hS1 : 1 < S.card) (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v)
    (hsh : a1 = a2 ∨ a1 = a3 ∨ a2 = a3) : Even (hc H ((B.erase u).erase v)) := by
  rcases hsh with e | e | e
  · subst e
    refine cut_three_shared (x := a1) (b1 := b1) (b2 := b2) (a3 := a3) (b3 := b3) h hconn hS
      ha1 hb1 hb2 ob1 ob2 (n12.resolve_left (not_not.2 rfl)) adj1 adj2 ha3 hb3 ob3 adj3 ?_ hcut
      hS1 hu hv huv
    by_cases e : a3 = a1
    · subst e
      exact Or.inr ⟨(n13.resolve_left (not_not.2 rfl)).symm,
        (n23.resolve_left (not_not.2 rfl)).symm⟩
    · exact Or.inl e
  · subst e
    refine cut_three_shared (x := a1) (b1 := b1) (b2 := b3) (a3 := a2) (b3 := b2) h hconn hS
      ha1 hb1 hb3 ob1 ob3 (n13.resolve_left (not_not.2 rfl)) adj1 adj3 ha2 hb2 ob2 adj2 ?_ ?_
      hS1 hu hv huv
    · by_cases e : a2 = a1
      · subst e
        exact Or.inr ⟨(n12.resolve_left (not_not.2 rfl)).symm, n23.resolve_left (not_not.2 rfl)⟩
      · exact Or.inl e
    · intro w hw y hy hyS hwy
      rcases hcut w hw y hy hyS hwy with k | k | k
      · exact Or.inl k
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl k)
  · subst e
    refine cut_three_shared (x := a2) (b1 := b2) (b2 := b3) (a3 := a1) (b3 := b1) h hconn hS
      ha2 hb2 hb3 ob2 ob3 (n23.resolve_left (not_not.2 rfl)) adj2 adj3 ha1 hb1 ob1 adj1 ?_ ?_
      hS1 hu hv huv
    · by_cases e : a1 = a2
      · subst e
        exact Or.inr ⟨n12.resolve_left (not_not.2 rfl), n13.resolve_left (not_not.2 rfl)⟩
      · exact Or.inl e
    · intro w hw y hy hyS hwy
      rcases hcut w hw y hy hyS hwy with k | k | k
      · exact Or.inr (Or.inr k)
      · exact Or.inl k
      · exact Or.inr (Or.inl k)

/-- **Corollary R6, three edges.** If exactly the three edges `a_i b_i` leave `S`, and both
`S` and its complement have more than one vertex, then `π(G) = 0`. -/
theorem cut_three (h : CB H B col) (hconn : Conn H B) (hS : S ⊆ B) (ha1 : a1 ∈ S)
    (ha2 : a2 ∈ S) (ha3 : a3 ∈ S) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb3 : b3 ∈ B) (ob1 : b1 ∉ S)
    (ob2 : b2 ∉ S) (ob3 : b3 ∉ S) (adj1 : H.Adj a1 b1) (adj2 : H.Adj a2 b2) (adj3 : H.Adj a3 b3)
    (n12 : a1 ≠ a2 ∨ b1 ≠ b2) (n13 : a1 ≠ a3 ∨ b1 ≠ b3) (n23 : a2 ≠ a3 ∨ b2 ≠ b3)
    (hcut : ∀ x ∈ S, ∀ y ∈ B, y ∉ S → H.Adj x y →
      (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) ∨ (x = a3 ∧ y = b3))
    (hS1 : 1 < S.card) (hS2 : 1 < (B \ S).card) (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v) :
    Even (hc H ((B.erase u).erase v)) := by
  by_cases hA : a1 = a2 ∨ a1 = a3 ∨ a2 = a3
  · exact cut_three_side h hconn hS ha1 ha2 ha3 hb1 hb2 hb3 ob1 ob2 ob3 adj1 adj2 adj3 n12 n13
      n23 hcut hS1 hu hv huv hA
  by_cases hB : b1 = b2 ∨ b1 = b3 ∨ b2 = b3
  · refine cut_three_side (S := B \ S) h hconn Finset.sdiff_subset
      (Finset.mem_sdiff.2 ⟨hb1, ob1⟩) (Finset.mem_sdiff.2 ⟨hb2, ob2⟩)
      (Finset.mem_sdiff.2 ⟨hb3, ob3⟩) (hS ha1) (hS ha2) (hS ha3)
      (fun k => (Finset.mem_sdiff.1 k).2 ha1) (fun k => (Finset.mem_sdiff.1 k).2 ha2)
      (fun k => (Finset.mem_sdiff.1 k).2 ha3) adj1.symm adj2.symm adj3.symm n12.symm n13.symm
      n23.symm ?_ hS2 hu hv huv hB
    intro x hx y hy hyS hxy
    have hx' := Finset.mem_sdiff.1 hx
    have hyS' : y ∈ S := by
      by_contra k
      exact hyS (Finset.mem_sdiff.2 ⟨hy, k⟩)
    rcases hcut y hyS' x hx'.1 hx'.2 hxy.symm with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl ⟨k2, k1⟩
    · exact Or.inr (Or.inl ⟨k2, k1⟩)
    · exact Or.inr (Or.inr ⟨k2, k1⟩)
  push Not at hA hB
  exact Cut3.even h hconn ⟨hS, ha1, ha2, ha3, hb1, hb2, hb3, ob1, ob2, ob3, adj1, adj2, adj3,
    hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2, hcut⟩ hu hv huv

/-! ### The statements for a graph on all vertices -/

section full

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Corollary R6** for an edge cut of two edges `ab`, `cd` around `S`. -/
theorem cut2_even (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    (ha : a ∈ S) (hc' : c ∈ S) (hbS : b ∉ S) (hdS : d ∉ S) (hab : G.Adj a b)
    (hne : a ≠ c ∨ b ≠ d)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → (x = a ∧ y = b) ∨ (x = c ∧ y = d))
    (huv : G.Adj u v) : Even (hc G ((Finset.univ.erase u).erase v)) :=
  cut_two (CB_univ hcub col) (conn_univ hconn) (Finset.subset_univ S) ha hc' (Finset.mem_univ b)
    (Finset.mem_univ d) hbS hdS hab hne (fun x hx y _ hy hxy => hcut x hx y hy hxy)
    (Finset.mem_univ u) (Finset.mem_univ v) huv

/-- **Corollary R6** for an edge cut of three edges `a_i b_i` around `S`, with more than one
vertex on each side. -/
theorem cut3_even (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    (ha1 : a1 ∈ S) (ha2 : a2 ∈ S) (ha3 : a3 ∈ S) (ob1 : b1 ∉ S) (ob2 : b2 ∉ S) (ob3 : b3 ∉ S)
    (adj1 : G.Adj a1 b1) (adj2 : G.Adj a2 b2) (adj3 : G.Adj a3 b3)
    (n12 : a1 ≠ a2 ∨ b1 ≠ b2) (n13 : a1 ≠ a3 ∨ b1 ≠ b3) (n23 : a2 ≠ a3 ∨ b2 ≠ b3)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y →
      (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) ∨ (x = a3 ∧ y = b3))
    (hS1 : 1 < S.card) (hS2 : 1 < Sᶜ.card) (huv : G.Adj u v) :
    Even (hc G ((Finset.univ.erase u).erase v)) :=
  cut_three (CB_univ hcub col) (conn_univ hconn) (Finset.subset_univ S) ha1 ha2 ha3
    (Finset.mem_univ b1) (Finset.mem_univ b2) (Finset.mem_univ b3) ob1 ob2 ob3 adj1 adj2 adj3
    n12 n13 n23 (fun x hx y _ hy hxy => hcut x hx y hy hxy) hS1
    (by rwa [← Finset.compl_eq_univ_sdiff]) (Finset.mem_univ u) (Finset.mem_univ v) huv

/-- If `π(G) = 0`, the number of Hamiltonian cycles is divisible by 4. -/
theorem four_dvd_of_even (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) {m : ℕ} (hm : Fintype.card V = 2 * m) (huv : G.Adj u v)
    (he : Even (hc G ((Finset.univ.erase u).erase v))) : 4 ∣ hc G Finset.univ := by
  have k := ham_mod4 hconn hcub col hm huv
  obtain ⟨j, hj⟩ := he
  obtain ⟨i, hi⟩ := Nat.even_mul_succ_self m
  have e : hc G ((Finset.univ.erase u).erase v) * (m ^ 2 + m + 2) = 4 * (j * (i + 1)) := by
    rw [hj]
    have : m ^ 2 + m + 2 = 2 * (i + 1) := by nlinarith [hi]
    rw [this]; ring
  rw [e] at k
  exact (Nat.modEq_zero_iff_dvd.1 (k.trans (by simp [Nat.ModEq])))

/-- **Corollary R14, part 2**: if the number of Hamiltonian cycles is congruent to 2 modulo 4,
then `π(G) = 1`. So every three-edge path lies on a Hamiltonian cycle (`odd_three_path`), and
the graph has no edge cut as in `cut2_even` or `cut3_even`. -/
theorem odd_of_mod4_two (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) {m : ℕ} (hm : Fintype.card V = 2 * m) (huv : G.Adj u v)
    (h2 : hc G Finset.univ % 4 = 2) : Odd (hc G ((Finset.univ.erase u).erase v)) := by
  by_contra hno
  obtain ⟨j, hj⟩ := four_dvd_of_even hconn hcub col hm huv (Nat.not_odd_iff_even.1 hno)
  omega

/-- **Corollary R14, part 2**: a graph with an edge cut of two edges has a number of
Hamiltonian cycles divisible by 4. -/
theorem cut2_four_dvd (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    {m : ℕ} (hm : Fintype.card V = 2 * m)
    (ha : a ∈ S) (hc' : c ∈ S) (hbS : b ∉ S) (hdS : d ∉ S) (hab : G.Adj a b)
    (hne : a ≠ c ∨ b ≠ d)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → (x = a ∧ y = b) ∨ (x = c ∧ y = d)) :
    4 ∣ hc G Finset.univ :=
  four_dvd_of_even hconn hcub col hm hab
    (cut2_even hconn hcub col ha hc' hbS hdS hab hne hcut hab)

/-- **Corollary R14, part 2**: a graph with an edge cut of three edges with more than one
vertex on each side has a number of Hamiltonian cycles divisible by 4. -/
theorem cut3_four_dvd (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    {m : ℕ} (hm : Fintype.card V = 2 * m)
    (ha1 : a1 ∈ S) (ha2 : a2 ∈ S) (ha3 : a3 ∈ S) (ob1 : b1 ∉ S) (ob2 : b2 ∉ S) (ob3 : b3 ∉ S)
    (adj1 : G.Adj a1 b1) (adj2 : G.Adj a2 b2) (adj3 : G.Adj a3 b3)
    (n12 : a1 ≠ a2 ∨ b1 ≠ b2) (n13 : a1 ≠ a3 ∨ b1 ≠ b3) (n23 : a2 ≠ a3 ∨ b2 ≠ b3)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y →
      (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) ∨ (x = a3 ∧ y = b3))
    (hS1 : 1 < S.card) (hS2 : 1 < Sᶜ.card) : 4 ∣ hc G Finset.univ :=
  four_dvd_of_even hconn hcub col hm adj1
    (cut3_even hconn hcub col ha1 ha2 ha3 ob1 ob2 ob3 adj1 adj2 adj3 n12 n13 n23 hcut hS1 hS2
      adj1)

end full

end Research.Projects.HamiltonianCyclesMod4

end
