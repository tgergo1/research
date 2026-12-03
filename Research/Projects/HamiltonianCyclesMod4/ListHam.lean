/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# Hamiltonian paths, cycles and two-path covers as lists

A graph `H` on a fixed vertex type `V` and a set `B` of vertices (the vertices still present).
Deleting vertices changes `B`, adding edges changes `H`; the vertex type stays.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {a b c d r u v w z x y : V}
  {l s t : List V}

/-- `l` lists the vertices of a Hamiltonian path of `H[B]`. -/
structure IsPath (H : SimpleGraph V) (B : Finset V) (l : List V) : Prop where
  nodup : l.Nodup
  cover : l.toFinset = B
  chain : l.IsChain H.Adj

/-- The Hamiltonian paths of `H[B]` from `a` to `b`. -/
def PathSet (H : SimpleGraph V) (B : Finset V) (a b : V) : Set (List V) :=
  {l | IsPath H B l ∧ l.head? = some a ∧ l.getLast? = some b}

/-- The number of Hamiltonian paths of `H[B]` from `a` to `b`. -/
def P (H : SimpleGraph V) (B : Finset V) (a b : V) : ℕ := (PathSet H B a b).ncard

/-- The Hamiltonian cycles of `H[B]`, written from `r` in one of the two directions. -/
def CycSet (H : SimpleGraph V) (B : Finset V) (r : V) : Set (List V) :=
  {l | IsPath H B l ∧ l.head? = some r ∧ ∃ z, l.getLast? = some z ∧ H.Adj z r}

/-- The number of directed Hamiltonian cycles of `H[B]`, each written from `r`. -/
def HCr (H : SimpleGraph V) (B : Finset V) (r : V) : ℕ := (CycSet H B r).ncard

/-- Pairs of disjoint paths `a … b` and `c … d` of `H` that together cover `B`. -/
def CoverSet (H : SimpleGraph V) (B : Finset V) (a b c d : V) : Set (List V × List V) :=
  {p | (p.1 ++ p.2).Nodup ∧ (p.1 ++ p.2).toFinset = B ∧ p.1.IsChain H.Adj ∧
    p.2.IsChain H.Adj ∧ p.1.head? = some a ∧ p.1.getLast? = some b ∧
    p.2.head? = some c ∧ p.2.getLast? = some d}

/-- The number of two-path covers of `B` with ends `a, b` and `c, d`. -/
def Cv (H : SimpleGraph V) (B : Finset V) (a b c d : V) : ℕ := (CoverSet H B a b c d).ncard

/-! ### Finiteness and counting tools -/

lemma finite_nodup : {l : List V | l.Nodup}.Finite := by
  show Finite {l : List V // l.Nodup}
  infer_instance

lemma finite_of_nodup {S : Set (List V)} (h : ∀ l ∈ S, l.Nodup) : S.Finite :=
  finite_nodup.subset h

lemma finite_pathSet : (PathSet H B a b).Finite := finite_of_nodup fun _ hl => hl.1.nodup

lemma finite_cycSet : (CycSet H B r).Finite := finite_of_nodup fun _ hl => hl.1.nodup

lemma finite_coverSet : (CoverSet H B a b c d).Finite := by
  apply (finite_nodup.prod finite_nodup).subset
  rintro ⟨s, t⟩ h
  exact ⟨(List.nodup_append.1 h.1).1, (List.nodup_append.1 h.1).2.1⟩

lemma ncard_eq_sum_fiber {α β : Type*} (S : Set α) (hS : S.Finite) (f : α → β) (T : Finset β)
    (hf : ∀ a ∈ S, f a ∈ T) : S.ncard = ∑ b ∈ T, {a | a ∈ S ∧ f a = b}.ncard := by
  rw [Set.ncard_eq_toFinset_card S hS, Finset.card_eq_sum_card_fiberwise (f := f) (t := T) (by
    intro a ha
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at ha ⊢
    exact hf a ha)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Set.ncard_eq_toFinset_card {a | a ∈ S ∧ f a = b} (hS.subset fun a ha => ha.1)]
  congr 1
  ext a
  simp [Set.Finite.mem_toFinset]

lemma even_ncard_of_involution {α : Type*} (S : Set α) (hS : S.Finite) (f : α → α)
    (hmem : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a) (hfix : ∀ a ∈ S, f a ≠ a) :
    Even S.ncard := by
  rw [Set.ncard_eq_toFinset_card S hS]
  have h : ∑ a ∈ hS.toFinset, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => f a) (fun _ _ => by decide)
      (fun a ha _ => hfix a (hS.mem_toFinset.1 ha))
      (fun a ha => hS.mem_toFinset.2 (hmem a (hS.mem_toFinset.1 ha)))
      (fun a ha => hinv a (hS.mem_toFinset.1 ha))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-! ### Reversal -/

lemma IsPath.reverse (h : IsPath H B l) : IsPath H B l.reverse :=
  ⟨List.nodup_reverse.2 h.nodup, by rw [List.toFinset_reverse, h.cover],
    List.isChain_reverse.2 (h.chain.imp fun _ _ hab => hab.symm)⟩

lemma pathSet_reverse : PathSet H B b a = List.reverse '' PathSet H B a b := by
  ext l
  constructor
  · rintro ⟨hp, hh, hl⟩
    exact ⟨l.reverse, ⟨hp.reverse, by simp [hl], by simp [hh]⟩, List.reverse_reverse l⟩
  · rintro ⟨l', ⟨hp, hh, hl⟩, rfl⟩
    exact ⟨hp.reverse, by simp [hl], by simp [hh]⟩

lemma P_comm (H : SimpleGraph V) (B : Finset V) (a b : V) : P H B a b = P H B b a := by
  unfold P
  rw [pathSet_reverse (a := a) (b := b), Set.ncard_image_of_injective _ List.reverse_injective]

lemma Cv_swap (H : SimpleGraph V) (B : Finset V) (a b c d : V) :
    Cv H B a b c d = Cv H B c d a b := by
  unfold Cv
  have key : ∀ a b c d : V, Prod.swap '' CoverSet H B a b c d ⊆ CoverSet H B c d a b := by
    rintro a b c d _ ⟨⟨s, t⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
    refine ⟨List.nodup_append_comm.1 h1, ?_, h4, h3, h7, h8, h5, h6⟩
    simp only [Prod.swap_prod_mk, List.toFinset_append] at h2 ⊢
    rw [Finset.union_comm]; exact h2
  have e : CoverSet H B c d a b = Prod.swap '' CoverSet H B a b c d := by
    apply Set.Subset.antisymm
    · intro p hp
      exact ⟨p.swap, key _ _ _ _ ⟨p, hp, rfl⟩, Prod.swap_swap p⟩
    · exact key _ _ _ _
  rw [e, Set.ncard_image_of_injective _ Prod.swap_injective]

lemma Cv_rev1 (H : SimpleGraph V) (B : Finset V) (a b c d : V) :
    Cv H B a b c d = Cv H B b a c d := by
  unfold Cv
  let f : List V × List V → List V × List V := fun p => (p.1.reverse, p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [f, Prod.mk.injEq, List.reverse_inj] at h
    exact Prod.ext h.1 h.2
  have key : ∀ a b c d : V, f '' CoverSet H B a b c d ⊆ CoverSet H B b a c d := by
    rintro a b c d _ ⟨⟨s, t⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
    refine ⟨?_, ?_, List.isChain_reverse.2 (h3.imp fun _ _ hab => hab.symm), h4, by simp [f, h6],
      by simp [f, h5], h7, h8⟩
    · simp only [f]
      rw [List.nodup_append] at h1 ⊢
      refine ⟨List.nodup_reverse.2 h1.1, h1.2.1, ?_⟩
      intro x hx y hy
      exact h1.2.2 x (List.mem_reverse.1 hx) y hy
    · simp only [f, List.toFinset_append, List.toFinset_reverse] at h2 ⊢
      exact h2
  have e : CoverSet H B b a c d = f '' CoverSet H B a b c d := by
    apply Set.Subset.antisymm
    · intro p hp
      refine ⟨f p, key _ _ _ _ ⟨p, hp, rfl⟩, ?_⟩
      simp [f]
    · exact key _ _ _ _
  rw [e, Set.ncard_image_of_injective _ hf]

lemma Cv_rev2 (H : SimpleGraph V) (B : Finset V) (a b c d : V) :
    Cv H B a b c d = Cv H B a b d c := by
  rw [Cv_swap, Cv_rev1, Cv_swap]

/-! ### Counting by a parametrisation -/

lemma ncard_eq_of_bij {α β : Type*} (S : Set α) (A : Set β) (φ : β → α)
    (h1 : ∀ x ∈ A, φ x ∈ S) (h2 : ∀ a ∈ S, ∃ x ∈ A, φ x = a)
    (h3 : ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → x = y) : S.ncard = A.ncard := by
  symm
  exact Set.ncard_congr (fun x _ => φ x) h1 (fun x y hx hy h => h3 x hx y hy h)
    (fun a ha => by obtain ⟨x, hx, rfl⟩ := h2 a ha; exact ⟨x, hx, rfl⟩)

lemma ncard_eq_sum_param {α β ι : Type*} (S : Set α) (T : Finset ι) (A : ι → Set β)
    (φ : ι → β → α) (hfin : ∀ i ∈ T, (A i).Finite)
    (h1 : ∀ i ∈ T, ∀ x ∈ A i, φ i x ∈ S)
    (h2 : ∀ a ∈ S, ∃ i ∈ T, ∃ x ∈ A i, φ i x = a)
    (h3 : ∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ A i, ∀ y ∈ A j, φ i x = φ j y → i = j ∧ x = y) :
    S.ncard = ∑ i ∈ T, (A i).ncard := by
  let Sg : Set (ι × β) := {p | p.1 ∈ T ∧ p.2 ∈ A p.1}
  have hfinS : Sg.Finite := by
    apply ((T.finite_toSet).prod (Set.Finite.biUnion T.finite_toSet hfin)).subset
    rintro ⟨i, x⟩ ⟨hi, hx⟩
    exact ⟨hi, Set.mem_biUnion (Finset.mem_coe.2 hi) hx⟩
  have e1 : S.ncard = Sg.ncard := ncard_eq_of_bij S Sg (fun p => φ p.1 p.2)
    (fun p hp => h1 _ hp.1 _ hp.2)
    (fun a ha => by obtain ⟨i, hi, x, hx, rfl⟩ := h2 a ha; exact ⟨(i, x), ⟨hi, hx⟩, rfl⟩)
    (fun p hp q hq h => by
      obtain ⟨h', h''⟩ := h3 _ hp.1 _ hq.1 _ hp.2 _ hq.2 h
      exact Prod.ext h' h'')
  rw [e1, ncard_eq_sum_fiber Sg hfinS Prod.fst T (fun p hp => hp.1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  apply ncard_eq_of_bij _ _ (fun x => (i, x))
  · intro x hx; exact ⟨⟨hi, hx⟩, rfl⟩
  · rintro ⟨j, x⟩ ⟨⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · intro x _ y _ h; exact (Prod.mk.inj h).2

lemma ncard_eq_of_rel {α β : Type*} (S : Set α) (T : Set β) (R : α → β → Prop)
    (h1 : ∀ a ∈ S, ∃ b ∈ T, R a b) (h2 : ∀ b ∈ T, ∃ a ∈ S, R a b)
    (h3 : ∀ a ∈ S, ∀ b b', R a b → R a b' → b = b')
    (h4 : ∀ b ∈ T, ∀ a a', R a b → R a' b → a = a') : S.ncard = T.ncard := by
  choose f hf using h1
  exact Set.ncard_congr f (fun a ha => (hf a ha).1)
    (fun a a' ha ha' h => h4 _ (hf a ha).1 _ _ (hf a ha).2 (h ▸ (hf a' ha').2))
    (fun b hb => by
      obtain ⟨a, ha, hab⟩ := h2 b hb
      exact ⟨a, ha, h3 a ha _ _ (hf a ha).2 hab⟩)

lemma even_ncard_of_rel {α : Type*} (S : Set α) (hS : S.Finite) (R : α → α → Prop)
    (h1 : ∀ a ∈ S, ∃ b ∈ S, R a b) (h2 : ∀ a ∈ S, ∀ b b', R a b → R a b' → b = b')
    (h3 : ∀ a b, R a b → R b a) (h4 : ∀ a ∈ S, ¬ R a a) : Even S.ncard := by
  let f : α → α := fun a => if h : a ∈ S then (h1 a h).choose else a
  have hf : ∀ a (h : a ∈ S), f a ∈ S ∧ R a (f a) := by
    intro a h
    simp only [f, dite_eq_left h]
    exact (h1 a h).choose_spec
  apply even_ncard_of_involution S hS f
  · intro a ha; exact (hf a ha).1
  · intro a ha
    exact h2 (f a) (hf a ha).1 _ _ (hf _ (hf a ha).1).2 (h3 _ _ (hf a ha).2)
  · intro a ha h
    have := (hf a ha).2
    rw [h] at this
    exact h4 a ha this

/-! ### Lists -/

lemma exists_getLast? (h : s ≠ []) : ∃ c, s.getLast? = some c :=
  ⟨_, List.getLast?_eq_some_getLast h⟩

lemma exists_head? (h : s ≠ []) : ∃ c, s.head? = some c := ⟨_, List.head?_eq_some_head h⟩

lemma ne_nil_of_head? (h : s.head? = some a) : s ≠ [] := by rintro rfl; simp at h

lemma exists_concat (h : l ≠ []) : ∃ l' c, l = l' ++ [c] := by
  obtain ⟨c, hc⟩ := exists_getLast? h
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hc
  exact ⟨ys, c, rfl⟩

lemma ne_nil_of_getLast? (h : s.getLast? = some a) : s ≠ [] := by rintro rfl; simp at h

lemma toFinset_erase_middle (h : v ∉ s ++ t) :
    (s ++ t).toFinset = (s ++ v :: t).toFinset.erase v := by
  ext x
  simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_erase] at h ⊢
  constructor
  · intro hx; exact ⟨fun hxv => h (hxv ▸ hx), by tauto⟩
  · rintro ⟨hne, h1 | h1 | h1⟩ <;> tauto

lemma append_inj_of_getLast {s' t' : List V} (hn : (s ++ t).Nodup) (h : s ++ t = s' ++ t')
    (hs : s.getLast? = some a) (hs' : s'.getLast? = some a) : s = s' ∧ t = t' := by
  obtain ⟨s0, rfl⟩ := List.getLast?_eq_some_iff.1 hs
  obtain ⟨s0', rfl⟩ := List.getLast?_eq_some_iff.1 hs'
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h
  rw [List.append_assoc, List.singleton_append] at hn
  have hn' := List.nodup_middle.1 hn
  rw [List.nodup_cons, List.mem_append, not_or] at hn'
  obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hn'.1.1 hn'.1.2).1 h
  exact ⟨by rw [h1], h2⟩

lemma head_ne_last (hn : t.Nodup) (hl : 2 ≤ t.length) : t.head? ≠ t.getLast? := by
  match t, hn, hl with
  | x :: y :: t', hn, _ =>
    intro h
    rw [List.head?_cons, List.getLast?_cons_cons] at h
    exact (List.nodup_cons.1 hn).1 (List.mem_of_getLast? h.symm)

/-! ### Paths: first and last vertex -/

lemma IsPath.mem (h : IsPath H B l) : x ∈ l ↔ x ∈ B := by
  rw [← h.cover, List.mem_toFinset]

lemma IsPath.length (h : IsPath H B l) : l.length = B.card := by
  rw [← h.cover, List.toFinset_card_of_nodup h.nodup]

lemma isPath_reverse : IsPath H B l.reverse ↔ IsPath H B l :=
  ⟨fun h => by simpa using h.reverse, IsPath.reverse⟩

lemma isPath_cons :
    IsPath H B (a :: l) ↔ a ∈ B ∧ IsPath H (B.erase a) l ∧ ∀ c, l.head? = some c → H.Adj a c := by
  constructor
  · rintro ⟨hn, hc, hch⟩
    rw [List.nodup_cons] at hn
    rw [List.isChain_cons] at hch
    refine ⟨?_, ⟨hn.2, ?_, hch.2⟩, hch.1⟩
    · rw [← hc]; simp
    · rw [← hc]
      ext x
      simp only [List.toFinset_cons, Finset.mem_erase, Finset.mem_insert, List.mem_toFinset]
      constructor
      · intro hx; exact ⟨fun h => hn.1 (h ▸ hx), Or.inr hx⟩
      · rintro ⟨hne, h | h⟩
        · exact absurd h hne
        · exact h
  · rintro ⟨ha, ⟨hn, hc, hch⟩, hadj⟩
    have hal : a ∉ l := by
      intro h
      have : a ∈ l.toFinset := List.mem_toFinset.2 h
      rw [hc] at this
      simp at this
    refine ⟨List.nodup_cons.2 ⟨hal, hn⟩, ?_, List.isChain_cons.2 ⟨hadj, hch⟩⟩
    rw [List.toFinset_cons, hc, Finset.insert_erase ha]

lemma isPath_concat :
    IsPath H B (l ++ [b]) ↔
      b ∈ B ∧ IsPath H (B.erase b) l ∧ ∀ c, l.getLast? = some c → H.Adj c b := by
  rw [← isPath_reverse, List.reverse_append, List.reverse_singleton, List.singleton_append,
    isPath_cons, isPath_reverse, List.head?_reverse]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c hc => (h3 c hc).symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c hc => (h3 c hc).symm⟩

lemma P_eq_zero_of_head (h : a ∉ B) : P H B a b = 0 := by
  have : PathSet H B a b = ∅ := by
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hh, -⟩
    exact h (hp.mem.1 (List.mem_of_head? hh))
  rw [P, this, Set.ncard_empty]

lemma P_eq_zero_of_last (h : b ∉ B) : P H B a b = 0 := by
  rw [P_comm]; exact P_eq_zero_of_head h

lemma P_self (h : ∃ w ∈ B, w ≠ a) : P H B a a = 0 := by
  suffices hE : PathSet H B a a = ∅ by rw [P, hE, Set.ncard_empty]
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hh, hl⟩
  obtain ⟨w, hw, hwa⟩ := h
  have hlen : 2 ≤ l.length := by
    rw [hp.length]
    have : ({a, w} : Finset V) ⊆ B := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hp.mem.1 (List.mem_of_head? hh)
      · rw [Finset.mem_singleton.1 hx]; exact hw
    calc 2 = ({a, w} : Finset V).card := (Finset.card_pair (Ne.symm hwa)).symm
      _ ≤ B.card := Finset.card_le_card this
  exact head_ne_last hp.nodup hlen (hh.trans hl.symm)

/-- A path from `a` continues with a neighbour of `a`. -/
lemma P_cons (T : Finset V) (ha : a ∈ B) (hab : a ≠ b) (hT : ∀ c ∈ B, H.Adj a c → c ∈ T)
    (hT' : ∀ c ∈ T, H.Adj a c) : P H B a b = ∑ c ∈ T, P H (B.erase a) c b := by
  unfold P
  apply ncard_eq_sum_param _ T (fun c => PathSet H (B.erase a) c b) (fun _ t => a :: t)
  · intro c _; exact finite_pathSet
  · rintro c hc t ⟨hp, hh, hl⟩
    refine ⟨isPath_cons.2 ⟨ha, hp, ?_⟩, rfl, ?_⟩
    · intro c' hc'
      rw [hh] at hc'
      obtain rfl := Option.some.inj hc'
      exact hT' _ hc
    · rw [List.getLast?_cons_of_ne_nil (ne_nil_of_head? hh)]; exact hl
  · rintro l ⟨hp, hh, hl⟩
    cases l with
    | nil => simp at hh
    | cons a' t =>
      obtain rfl : a' = a := by simpa using hh
      obtain ⟨_, hp', hadj⟩ := isPath_cons.1 hp
      cases t with
      | nil => simp at hl; exact absurd hl hab
      | cons c t' =>
        have hcB : c ∈ B := Finset.mem_of_mem_erase (hp'.mem.1 List.mem_cons_self)
        exact ⟨c, hT c hcB (hadj c rfl), c :: t', ⟨hp', rfl, by simpa using hl⟩, rfl⟩
  · rintro c hc c' hc' t ⟨hp, hh, hl⟩ t' ⟨hp', hh', hl'⟩ h
    obtain rfl : t = t' := (List.cons.inj h).2
    rw [hh] at hh'
    exact ⟨Option.some.inj hh', rfl⟩

/-- A path to `b` arrives from a neighbour of `b`. -/
lemma P_concat (T : Finset V) (hb : b ∈ B) (hab : a ≠ b) (hT : ∀ c ∈ B, H.Adj b c → c ∈ T)
    (hT' : ∀ c ∈ T, H.Adj b c) : P H B a b = ∑ c ∈ T, P H (B.erase b) a c := by
  rw [P_comm, P_cons T hb (Ne.symm hab) hT hT']
  exact Finset.sum_congr rfl fun c _ => P_comm _ _ _ _

/-- A Hamiltonian cycle through `r` is a Hamiltonian path of the rest between two neighbours
of `r`. -/
lemma HCr_eq_sum (T : Finset V) (hr : r ∈ B) (hT : ∀ c ∈ B, H.Adj r c → c ∈ T)
    (hT' : ∀ c ∈ T, H.Adj r c) :
    HCr H B r = ∑ c ∈ T, ∑ d ∈ T, P H (B.erase r) c d := by
  rw [← Finset.sum_product']
  show (CycSet H B r).ncard = ∑ p ∈ T ×ˢ T, (PathSet H (B.erase r) p.1 p.2).ncard
  apply ncard_eq_sum_param _ (T ×ˢ T) (fun p => PathSet H (B.erase r) p.1 p.2)
    (fun _ t => r :: t)
  · intro _ _; exact finite_pathSet
  · rintro ⟨c, d⟩ hcd t ⟨hp, hh, hl⟩
    rw [Finset.mem_product] at hcd
    refine ⟨isPath_cons.2 ⟨hr, hp, ?_⟩, rfl, d, ?_, (hT' d hcd.2).symm⟩
    · intro c' hc'
      rw [hh] at hc'
      obtain rfl := Option.some.inj hc'
      exact hT' _ hcd.1
    · rw [List.getLast?_cons_of_ne_nil (ne_nil_of_head? hh)]; exact hl
  · rintro l ⟨hp, hh, z, hl, hz⟩
    cases l with
    | nil => simp at hh
    | cons a' t =>
      obtain rfl : a' = r := by simpa using hh
      obtain ⟨_, hp', hadj⟩ := isPath_cons.1 hp
      cases t with
      | nil =>
        simp at hl
        subst hl
        exact absurd hz (H.irrefl)
      | cons c t' =>
        have hl' : (c :: t').getLast? = some z := by simpa using hl
        have hcB : c ∈ B := Finset.mem_of_mem_erase (hp'.mem.1 List.mem_cons_self)
        have hzB : z ∈ B := Finset.mem_of_mem_erase (hp'.mem.1 (List.mem_of_getLast? hl'))
        exact ⟨(c, z), Finset.mem_product.2 ⟨hT c hcB (hadj c rfl), hT z hzB hz.symm⟩, c :: t',
          ⟨hp', rfl, hl'⟩, rfl⟩
  · rintro ⟨c, d⟩ _ ⟨c', d'⟩ _ t ⟨hp, hh, hl⟩ t' ⟨hp', hh', hl'⟩ h
    obtain rfl : t = t' := (List.cons.inj h).2
    simp only at hh hl hh' hl'
    rw [hh] at hh'
    rw [hl] at hl'
    exact ⟨Prod.ext (Option.some.inj hh') (Option.some.inj hl'), rfl⟩

/-! ### Two-path covers -/

lemma coverSet_mem_ends {p : List V × List V} (h : p ∈ CoverSet H B a b c d) :
    a ∈ p.1 ∧ b ∈ p.1 ∧ c ∈ p.2 ∧ d ∈ p.2 :=
  ⟨List.mem_of_head? h.2.2.2.2.1, List.mem_of_getLast? h.2.2.2.2.2.1,
    List.mem_of_head? h.2.2.2.2.2.2.1, List.mem_of_getLast? h.2.2.2.2.2.2.2⟩

lemma coverSet_mem_left {p : List V × List V} (h : p ∈ CoverSet H B a b c d) (hx : x ∈ p.1) :
    x ∈ B := by
  rw [← h.2.1, List.mem_toFinset]; exact List.mem_append_left _ hx

lemma coverSet_mem_right {p : List V × List V} (h : p ∈ CoverSet H B a b c d) (hx : x ∈ p.2) :
    x ∈ B := by
  rw [← h.2.1, List.mem_toFinset]; exact List.mem_append_right _ hx

lemma Cv_eq_zero_of_eq (h : a = c ∨ a = d ∨ b = c ∨ b = d) : Cv H B a b c d = 0 := by
  suffices hE : CoverSet H B a b c d = ∅ by rw [Cv, hE, Set.ncard_empty]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨h1, h2, h3, h4⟩ := coverSet_mem_ends hp
  have hd := (List.nodup_append.1 hp.1).2.2
  rcases h with rfl | rfl | rfl | rfl
  · exact hd _ h1 _ h3 rfl
  · exact hd _ h1 _ h4 rfl
  · exact hd _ h2 _ h3 rfl
  · exact hd _ h2 _ h4 rfl

lemma Cv_eq_zero_of_not_mem (h : a ∉ B ∨ b ∉ B ∨ c ∉ B ∨ d ∉ B) : Cv H B a b c d = 0 := by
  suffices hE : CoverSet H B a b c d = ∅ by rw [Cv, hE, Set.ncard_empty]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨h1, h2, h3, h4⟩ := coverSet_mem_ends hp
  rcases h with h | h | h | h
  · exact h (coverSet_mem_left hp h1)
  · exact h (coverSet_mem_left hp h2)
  · exact h (coverSet_mem_right hp h3)
  · exact h (coverSet_mem_right hp h4)

/-- The first path of a cover continues with a neighbour of its first vertex. -/
lemma Cv_cons (T : Finset V) (ha : a ∈ B) (hab : a ≠ b) (hT : ∀ e ∈ B, H.Adj a e → e ∈ T)
    (hT' : ∀ e ∈ T, H.Adj a e) : Cv H B a b c d = ∑ e ∈ T, Cv H (B.erase a) e b c d := by
  unfold Cv
  apply ncard_eq_sum_param _ T (fun e => CoverSet H (B.erase a) e b c d)
    (fun _ q => (a :: q.1, q.2))
  · intro _ _; exact finite_coverSet
  · rintro e he ⟨s, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    have ha' : a ∉ s ++ t := by
      intro h
      have := List.mem_toFinset.2 h
      rw [h2] at this
      simp at this
    refine ⟨?_, ?_, ?_, h4, rfl, ?_, h7, h8⟩
    · exact List.nodup_cons.2 ⟨ha', h1⟩
    · show (a :: (s ++ t)).toFinset = B
      rw [List.toFinset_cons, h2, Finset.insert_erase ha]
    · refine List.isChain_cons.2 ⟨?_, h3⟩
      intro y hy
      rw [Option.mem_def, h5] at hy
      obtain rfl := Option.some.inj hy
      exact hT' _ he
    · show (a :: s).getLast? = some b
      rw [List.getLast?_cons_of_ne_nil (ne_nil_of_head? h5)]; exact h6
  · rintro ⟨s0, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    cases s0 with
    | nil => simp at h5
    | cons a' s =>
      have haa : a = a' := by simpa using h5.symm
      subst haa
      cases s with
      | nil => simp at h6; exact absurd h6 hab
      | cons e s' =>
        rw [List.cons_append, List.nodup_cons] at h1
        rw [List.isChain_cons_cons] at h3
        have hcov : ((e :: s') ++ t).toFinset = B.erase a := by
          have h2' : insert a ((e :: s') ++ t).toFinset = B := by rw [← h2]; simp
          rw [← h2', Finset.erase_insert]
          simpa using h1.1
        have heB : e ∈ B := by
          have : e ∈ ((e :: s') ++ t).toFinset := by simp
          rw [hcov] at this
          exact Finset.mem_of_mem_erase this
        exact ⟨e, hT e heB h3.1, (e :: s', t),
          ⟨h1.2, hcov, h3.2, h4, rfl, by simpa using h6, h7, h8⟩, rfl⟩
  · rintro e _ e' _ ⟨s, t⟩ hp ⟨s', t'⟩ hp' h
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 := hp.2.2.2.2.1
    have h5' := hp'.2.2.2.2.1
    simp only at h5 h5'
    rw [h5] at h5'
    exact ⟨Option.some.inj h5', rfl⟩

/-- A path through an interior vertex `v` is a cover of the rest by two paths that end and
begin at neighbours of `v`. -/
lemma P_split (T : Finset V) (hv : v ∈ B) (hva : v ≠ a) (hvb : v ≠ b)
    (hT : ∀ c ∈ B, H.Adj v c → c ∈ T) (hT' : ∀ c ∈ T, H.Adj v c) :
    P H B a b = ∑ c ∈ T, ∑ d ∈ T, Cv H (B.erase v) a c d b := by
  rw [← Finset.sum_product']
  show (PathSet H B a b).ncard = ∑ p ∈ T ×ˢ T, (CoverSet H (B.erase v) a p.1 p.2 b).ncard
  apply ncard_eq_sum_param _ (T ×ˢ T) (fun p => CoverSet H (B.erase v) a p.1 p.2 b)
    (fun _ q => q.1 ++ v :: q.2)
  · intro _ _; exact finite_coverSet
  · rintro ⟨c, d⟩ hcd ⟨s, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [Finset.mem_product] at hcd
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 hcd ⊢
    have hv' : v ∉ s ++ t := by
      intro h
      have := List.mem_toFinset.2 h
      rw [h2] at this
      simp at this
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact List.nodup_middle.2 (List.nodup_cons.2 ⟨hv', h1⟩)
    · rw [toFinset_erase_middle hv'] at h2
      rw [← Finset.insert_erase hv, ← h2, Finset.insert_erase]
      simp
    · rw [List.isChain_append]
      refine ⟨h3, List.isChain_cons.2 ⟨?_, h4⟩, ?_⟩
      · intro y hy
        rw [Option.mem_def, h7] at hy
        obtain rfl := Option.some.inj hy
        exact hT' _ hcd.2
      · intro x hx y hy
        rw [Option.mem_def, h6] at hx
        obtain rfl := Option.some.inj hx
        obtain rfl : v = y := by simpa using hy
        exact (hT' _ hcd.1).symm
    · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head? h5)]; exact h5
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_of_ne_nil (ne_nil_of_head? h7)]
      exact h8
  · rintro l ⟨hp, hh, hl⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hp.mem.2 hv)
    have hs0 : s ≠ [] := by
      rintro rfl
      simp at hh
      exact hva hh
    have ht0 : t ≠ [] := by
      rintro rfl
      simp at hl
      exact hvb hl
    rw [List.head?_append_of_ne_nil _ hs0] at hh
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_cons_of_ne_nil ht0] at hl
    obtain ⟨hn, hc, hch⟩ := hp
    rw [List.isChain_append, List.isChain_cons] at hch
    obtain ⟨hs, ⟨hvt, ht⟩, hsv⟩ := hch
    have hn' := List.nodup_middle.1 hn
    rw [List.nodup_cons] at hn'
    obtain ⟨c, hc'⟩ := exists_getLast? hs0
    obtain ⟨d, hd'⟩ := exists_head? ht0
    have hcov : (s ++ t).toFinset = B.erase v := by rw [toFinset_erase_middle hn'.1, hc]
    have hcB : c ∈ B := by
      rw [← hc, List.mem_toFinset]
      exact List.mem_append_left _ (List.mem_of_getLast? hc')
    have hdB : d ∈ B := by
      rw [← hc, List.mem_toFinset]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_head? hd'))
    exact ⟨(c, d), Finset.mem_product.2 ⟨hT c hcB (hsv c hc' v rfl).symm, hT d hdB (hvt d hd')⟩,
      (s, t), ⟨hn'.2, hcov, hs, ht, hh, hc', hd', hl⟩, rfl⟩
  · rintro ⟨c, d⟩ _ ⟨c', d'⟩ _ ⟨s, t⟩ hp ⟨s', t'⟩ hp' h
    simp only at h
    have hv' : v ∉ s ++ t := by
      intro h
      have := List.mem_toFinset.2 h
      rw [hp.2.1] at this
      simp at this
    rw [List.mem_append, not_or] at hv'
    obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem hv'.1 hv'.2).1 h
    have h6 := hp.2.2.2.2.2.1
    have h6' := hp'.2.2.2.2.2.1
    have h7 := hp.2.2.2.2.2.2.1
    have h7' := hp'.2.2.2.2.2.2.1
    simp only at h6 h6' h7 h7'
    rw [h6] at h6'
    rw [h7] at h7'
    exact ⟨Prod.ext (Option.some.inj h6') (Option.some.inj h7'), rfl⟩

/-! ### Changing the graph outside the active set -/

lemma IsPath.congr {H' : SimpleGraph V} (h : ∀ x ∈ B, ∀ y ∈ B, H.Adj x y → H'.Adj x y)
    (hp : IsPath H B l) : IsPath H' B l :=
  ⟨hp.nodup, hp.cover,
    hp.chain.imp_of_mem_imp fun x y hx hy => h x (hp.mem.1 hx) y (hp.mem.1 hy)⟩

lemma P_congr {H' : SimpleGraph V} (h : ∀ x ∈ B, ∀ y ∈ B, (H.Adj x y ↔ H'.Adj x y)) :
    P H B a b = P H' B a b := by
  unfold P
  congr 1
  ext l
  exact ⟨fun hl => ⟨hl.1.congr fun x hx y hy => (h x hx y hy).1, hl.2⟩,
    fun hl => ⟨hl.1.congr fun x hx y hy => (h x hx y hy).2, hl.2⟩⟩

lemma HCr_congr {H' : SimpleGraph V} (h : ∀ x ∈ B, ∀ y ∈ B, (H.Adj x y ↔ H'.Adj x y)) :
    HCr H B r = HCr H' B r := by
  unfold HCr
  congr 1
  ext l
  constructor
  · rintro ⟨hp, hh, z, hz, hzr⟩
    exact ⟨hp.congr fun x hx y hy => (h x hx y hy).1, hh, z, hz,
      (h z (hp.mem.1 (List.mem_of_getLast? hz)) r (hp.mem.1 (List.mem_of_head? hh))).1 hzr⟩
  · rintro ⟨hp, hh, z, hz, hzr⟩
    exact ⟨hp.congr fun x hx y hy => (h x hx y hy).2, hh, z, hz,
      (h z (hp.mem.1 (List.mem_of_getLast? hz)) r (hp.mem.1 (List.mem_of_head? hh))).2 hzr⟩

lemma coverSet_sub {H' : SimpleGraph V} (h : ∀ x ∈ B, ∀ y ∈ B, H.Adj x y → H'.Adj x y) :
    CoverSet H B a b c d ⊆ CoverSet H' B a b c d := by
  rintro ⟨s, t⟩ ⟨h1, h2, h3, h4, h5⟩
  have hs : ∀ x ∈ s, x ∈ B := fun x hx => by
    rw [← h2, List.mem_toFinset]; exact List.mem_append_left _ hx
  have ht : ∀ x ∈ t, x ∈ B := fun x hx => by
    rw [← h2, List.mem_toFinset]; exact List.mem_append_right _ hx
  exact ⟨h1, h2, h3.imp_of_mem_imp fun x y hx hy => h x (hs x hx) y (hs y hy),
    h4.imp_of_mem_imp fun x y hx hy => h x (ht x hx) y (ht y hy), h5⟩

lemma Cv_congr {H' : SimpleGraph V} (h : ∀ x ∈ B, ∀ y ∈ B, (H.Adj x y ↔ H'.Adj x y)) :
    Cv H B a b c d = Cv H' B a b c d := by
  unfold Cv
  congr 1
  exact Set.Subset.antisymm (coverSet_sub fun x hx y hy => (h x hx y hy).1)
    (coverSet_sub fun x hx y hy => (h x hx y hy).2)

/-! ### Adding an edge -/

/-- `H` with one more edge `ab`. -/
def addE (H : SimpleGraph V) (a b : V) : SimpleGraph V := H ⊔ SimpleGraph.edge a b

lemma addE_adj (hab : a ≠ b) :
    (addE H a b).Adj x y ↔ H.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [addE, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm hab⟩

lemma le_addE : ∀ x y, H.Adj x y → (addE H a b).Adj x y := fun _ _ h => Or.inl h

lemma addE_adj_of_ne (hx : x ≠ a) (hy : y ≠ a) : (addE H a b).Adj x y ↔ H.Adj x y := by
  simp only [addE, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨⟨h, -⟩ | ⟨-, h⟩, -⟩)
    · exact h
    · exact absurd h hx
    · exact absurd h hy
  · exact Or.inl

lemma chain_addE (hab : a ≠ b) : ∀ l : List V, l.Nodup → l.IsChain (addE H a b).Adj →
    l.IsChain H.Adj ∨ ∃ s t, l = s ++ t ∧ s.IsChain H.Adj ∧ t.IsChain H.Adj ∧
      ((s.getLast? = some a ∧ t.head? = some b) ∨ (s.getLast? = some b ∧ t.head? = some a))
  | [], _, _ => Or.inl List.IsChain.nil
  | [x], _, _ => Or.inl (List.isChain_singleton x)
  | x :: y :: l, hn, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.nodup_cons] at hn
    rcases chain_addE hab (y :: l) hn.2 hc.2 with h | ⟨s, t, hst, hs, ht, hends⟩
    · rcases (addE_adj hab).1 hc.1 with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (List.isChain_cons_cons.2 ⟨h', h⟩)
      · exact Or.inr ⟨[x], y :: l, rfl, List.isChain_singleton _, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨[x], y :: l, rfl, List.isChain_singleton _, h, Or.inr ⟨rfl, rfl⟩⟩
    · have hab' : a ∈ y :: l ∧ b ∈ y :: l := by
        rw [hst]
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨List.mem_append_left _ (List.mem_of_getLast? h1),
            List.mem_append_right _ (List.mem_of_head? h2)⟩
        · exact ⟨List.mem_append_right _ (List.mem_of_head? h2),
            List.mem_append_left _ (List.mem_of_getLast? h1)⟩
      have hxa : x ≠ a := fun h => hn.1 (h ▸ hab'.1)
      have hxb : x ≠ b := fun h => hn.1 (h ▸ hab'.2)
      rcases (addE_adj hab).1 hc.1 with h' | ⟨h1, -⟩ | ⟨h1, -⟩
      · cases s with
        | nil =>
          rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1
        | cons y' s' =>
          have hy : y = y' := by
            have := congrArg List.head? hst
            simpa using this
          subst hy
          refine Or.inr ⟨x :: y :: s', t, by rw [hst]; rfl,
            List.isChain_cons_cons.2 ⟨h', hs⟩, ht, ?_⟩
          simpa using hends
      · exact absurd h1 hxa
      · exact absurd h1 hxb

/-- Hamiltonian paths after adding the edge `ab`: the old ones, and those through the new
edge in one of its two directions. -/
lemma P_addE (hab : a ≠ b) (hnab : ¬ H.Adj a b) :
    P (addE H a b) B c d = P H B c d + Cv H B c a b d + Cv H B c b a d := by
  let app : List V × List V → List V := fun p => p.1 ++ p.2
  have hmem : ∀ a' b' : V, ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) →
      ∀ p ∈ CoverSet H B c a' b' d, app p ∈ PathSet (addE H a b) B c d := by
    rintro a' b' hab' ⟨s, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨⟨h1, h2, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨h3.imp le_addE, h4.imp le_addE, ?_⟩
      intro x hx y hy
      rw [Option.mem_def, h6] at hx
      rw [Option.mem_def, h7] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact (addE_adj hab).2 (Or.inr hab')
    · show (s ++ t).head? = some c
      rw [List.head?_append_of_ne_nil _ (ne_nil_of_head? h5)]; exact h5
    · show (s ++ t).getLast? = some d
      rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_head? h7)]; exact h8
  have hinj : ∀ a' b' : V, Set.InjOn app (CoverSet H B c a' b' d) := by
    rintro a' b' ⟨s, t⟩ hp ⟨s', t'⟩ hp' h
    obtain ⟨h1, h2⟩ := append_inj_of_getLast hp.1 h hp.2.2.2.2.2.1 hp'.2.2.2.2.2.1
    exact Prod.ext h1 h2
  have hE : PathSet (addE H a b) B c d =
      PathSet H B c d ∪ (app '' CoverSet H B c a b d ∪ app '' CoverSet H B c b a d) := by
    ext l
    constructor
    · rintro ⟨hp, hh, hl⟩
      rcases chain_addE hab l hp.nodup hp.chain with h | ⟨s, t, rfl, hs, ht, hends⟩
      · exact Or.inl ⟨⟨hp.nodup, hp.cover, h⟩, hh, hl⟩
      · have hs0 : s ≠ [] := by
          rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact ne_nil_of_getLast? h1
        have ht0 : t ≠ [] := by
          rcases hends with ⟨-, h1⟩ | ⟨-, h1⟩ <;> exact ne_nil_of_head? h1
        rw [List.head?_append_of_ne_nil _ hs0] at hh
        rw [List.getLast?_append_of_ne_nil _ ht0] at hl
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨(s, t), ⟨hp.nodup, hp.cover, hs, ht, hh, h1, h2, hl⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨(s, t), ⟨hp.nodup, hp.cover, hs, ht, hh, h1, h2, hl⟩, rfl⟩)
    · rintro (h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨h.1.congr fun x _ y _ => le_addE x y, h.2⟩
      · exact hmem a b (Or.inl ⟨rfl, rfl⟩) p hp
      · exact hmem b a (Or.inr ⟨rfl, rfl⟩) p hp
  have hjunction : ∀ a' b' : V, ∀ p ∈ CoverSet H B c a' b' d, app p ∈ PathSet H B c d →
      H.Adj a' b' := by
    rintro a' b' ⟨s, t⟩ hp hl
    exact (List.isChain_append.1 hl.1.chain).2.2 a' hp.2.2.2.2.2.1 b' hp.2.2.2.2.2.2.1
  have hd1 : Disjoint (PathSet H B c d)
      (app '' CoverSet H B c a b d ∪ app '' CoverSet H B c b a d) := by
    rw [Set.disjoint_left]
    rintro l hl (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hnab (hjunction a b p hp hl)
    · exact hnab (hjunction b a p hp hl).symm
  have hd2 : Disjoint (app '' CoverSet H B c a b d) (app '' CoverSet H B c b a d) := by
    rw [Set.disjoint_left]
    rintro l ⟨⟨s, t⟩, hp, rfl⟩ ⟨⟨s', t'⟩, hp', h⟩
    obtain ⟨hn, -, -, -, -, h6, h7, -⟩ := hp
    obtain ⟨-, -, -, -, -, h6', h7', -⟩ := hp'
    simp only [app] at hn h6 h7 h6' h7' h
    obtain ⟨s0, rfl⟩ := List.getLast?_eq_some_iff.1 h6
    obtain ⟨s0', rfl⟩ := List.getLast?_eq_some_iff.1 h6'
    cases t with
    | nil => simp at h7
    | cons b' t0 =>
      have hb : b = b' := by simpa using h7.symm
      subst hb
      cases t' with
      | nil => simp at h7'
      | cons a' t0' =>
        have ha : a = a' := by simpa using h7'.symm
        subst ha
        rw [List.append_assoc, List.singleton_append] at hn
        have hn' := List.nodup_middle.1 hn
        rw [List.nodup_cons, List.mem_append, not_or] at hn'
        have h' : s0' ++ [b] ++ a :: t0' = s0 ++ a :: b :: t0 := by
          rw [h]; simp
        obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem
          (x₁ := s0) (z₁ := b :: t0) hn'.1.1 hn'.1.2).1 h'.symm
        have := (List.nodup_append.1 hn'.2).2.2 b (by rw [h1]; simp) b (by simp)
        exact this rfl
  unfold P Cv
  rw [hE, Set.ncard_union_eq hd1 finite_pathSet
      ((finite_coverSet.image _).union (finite_coverSet.image _)),
    Set.ncard_union_eq hd2 (finite_coverSet.image _) (finite_coverSet.image _),
    (hinj a b).ncard_image, (hinj b a).ncard_image, add_assoc]

/-- Hamiltonian cycles after adding the edge `ab`, counted from `a`. -/
lemma HCr_addE (hab : a ≠ b) (hnab : ¬ H.Adj a b) (ha : a ∈ B)
    (hw : ∃ w ∈ B, w ≠ a ∧ w ≠ b) :
    HCr (addE H a b) B a = HCr H B a + 2 * P H B a b := by
  let T : Finset V := B.filter fun c => H.Adj a c
  have hbT : b ∉ T := by
    intro h; exact hnab (Finset.mem_filter.1 h).2
  have hT : ∀ c ∈ B, H.Adj a c → c ∈ T := fun c hc h => Finset.mem_filter.2 ⟨hc, h⟩
  have hT' : ∀ c ∈ T, H.Adj a c := fun c hc => (Finset.mem_filter.1 hc).2
  have hcong : ∀ c d, P (addE H a b) (B.erase a) c d = P H (B.erase a) c d := by
    intro c d
    apply P_congr
    intro x hx y hy
    exact addE_adj_of_ne (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
  rw [HCr_eq_sum (insert b T) ha (H := addE H a b), HCr_eq_sum T ha hT hT',
    P_cons T ha hab hT hT']
  · simp only [hcong]
    rw [Finset.sum_insert hbT, Finset.sum_insert hbT]
    have h0 : P H (B.erase a) b b = 0 := by
      obtain ⟨w, hw, hwa, hwb⟩ := hw
      exact P_self ⟨w, Finset.mem_erase.2 ⟨hwa, hw⟩, hwb⟩
    have h1 : ∑ c ∈ T, ∑ d ∈ insert b T, P H (B.erase a) c d =
        ∑ c ∈ T, P H (B.erase a) c b + ∑ c ∈ T, ∑ d ∈ T, P H (B.erase a) c d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_insert hbT
    have h2 : ∑ d ∈ T, P H (B.erase a) b d = ∑ c ∈ T, P H (B.erase a) c b :=
      Finset.sum_congr rfl fun c _ => P_comm _ _ _ _
    rw [h0, h1, h2]
    ring
  · intro c hc h
    rcases (addE_adj hab).1 h with h | ⟨-, rfl⟩ | ⟨h, -⟩
    · exact Finset.mem_insert_of_mem (hT c hc h)
    · exact Finset.mem_insert_self _ _
    · exact absurd h hab
  · intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact (addE_adj hab).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact le_addE _ _ (hT' c hc)

/-! ### The starting vertex of a cycle -/

lemma rot_mem {r' : V} (h : (r :: s) ++ (r' :: t) ∈ CycSet H B r) :
    (r' :: t) ++ (r :: s) ∈ CycSet H B r' := by
  obtain ⟨⟨hn, hc, hch⟩, -, z, hz, hzr⟩ := h
  rw [List.isChain_append] at hch
  obtain ⟨h1, h2, h3⟩ := hch
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hz
  obtain ⟨z', hz'⟩ := exists_getLast? (List.cons_ne_nil r s)
  refine ⟨⟨List.nodup_append_comm.1 hn, ?_, ?_⟩, rfl, z', ?_, h3 z' hz' r' rfl⟩
  · rw [List.toFinset_append, Finset.union_comm, ← List.toFinset_append]; exact hc
  · rw [List.isChain_append]
    refine ⟨h2, h1, ?_⟩
    intro x hx y hy
    rw [Option.mem_def, hz] at hx
    obtain rfl := Option.some.inj hx
    obtain rfl : r = y := by simpa using hy
    exact hzr
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hz'

lemma cycSet_split {r' : V} (hr' : r' ∈ B) (hne : r ≠ r') (h : l ∈ CycSet H B r) :
    ∃ s t, l = (r :: s) ++ (r' :: t) := by
  obtain ⟨hp, hh, -⟩ := h
  cases l with
  | nil => simp at hh
  | cons x l0 =>
    have hx : r = x := by simpa using hh.symm
    subst hx
    have : r' ∈ r :: l0 := hp.mem.2 hr'
    rcases List.mem_cons.1 this with h | h
    · exact absurd h.symm hne
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem h
      exact ⟨s, t, rfl⟩

/-- The number of directed Hamiltonian cycles does not depend on the starting vertex. -/
lemma HCr_rot {r' : V} (hr : r ∈ B) (hr' : r' ∈ B) : HCr H B r = HCr H B r' := by
  by_cases hne : r = r'
  · rw [hne]
  unfold HCr
  apply ncard_eq_of_rel _ _ (fun l l' => ∃ s t, l = (r :: s) ++ (r' :: t) ∧
    l' = (r' :: t) ++ (r :: s))
  · intro l hl
    obtain ⟨s, t, rfl⟩ := cycSet_split hr' hne hl
    exact ⟨_, rot_mem hl, s, t, rfl, rfl⟩
  · intro l' hl'
    obtain ⟨t, s, rfl⟩ := cycSet_split hr (Ne.symm hne) hl'
    exact ⟨_, rot_mem hl', s, t, rfl, rfl⟩
  · rintro l hl l1 l2 ⟨s, t, rfl, rfl⟩ ⟨s', t', h, rfl⟩
    have hn := hl.1.nodup
    rw [List.cons_append, List.nodup_cons] at hn
    have hn' := List.nodup_middle.1 hn.2
    rw [List.nodup_cons, List.mem_append, not_or] at hn'
    rw [List.cons_append, List.cons_append] at h
    obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hn'.1.1 hn'.1.2).1 (List.cons.inj h).2
    rw [h1, h2]
  · rintro l' hl' l1 l2 ⟨s, t, rfl, rfl⟩ ⟨s', t', rfl, h⟩
    have hn := hl'.1.nodup
    rw [List.cons_append, List.nodup_cons] at hn
    have hn' := List.nodup_middle.1 hn.2
    rw [List.nodup_cons, List.mem_append, not_or] at hn'
    rw [List.cons_append, List.cons_append] at h
    obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hn'.1.1 hn'.1.2).1 (List.cons.inj h).2
    rw [h1, h2]

/-- The number of Hamiltonian cycles of `H[B]`: directed cycles from a fixed vertex,
divided by 2. -/
def hc (H : SimpleGraph V) (B : Finset V) : ℕ :=
  if h : B.Nonempty then HCr H B h.choose / 2 else 0

lemma hc_eq (hr : r ∈ B) : hc H B = HCr H B r / 2 := by
  have h : B.Nonempty := ⟨r, hr⟩
  rw [hc, dite_eq_left h, HCr_rot h.choose_spec hr]

lemma hc_of_two_mul {k : ℕ} (hr : r ∈ B) (h : HCr H B r = 2 * k) : hc H B = k := by
  rw [hc_eq hr, h]; omega

lemma hc_congr {H' : SimpleGraph V} (h : ∀ x ∈ B, ∀ y ∈ B, (H.Adj x y ↔ H'.Adj x y)) :
    hc H B = hc H' B := by
  unfold hc
  split_ifs with hB
  · rw [HCr_congr h]
  · rfl

/-! ### The lollipop lemma -/

/-- The neighbours of `a` inside `B`. -/
def nb (H : SimpleGraph V) (B : Finset V) (a : V) : Finset V := B.filter fun c => H.Adj a c

lemma mem_nb : c ∈ nb H B a ↔ c ∈ B ∧ H.Adj a c := Finset.mem_filter

/-- Thomason's lollipop lemma: among the Hamiltonian paths of `H[B]` that start at `q`, those
whose last vertex has even degree in `H[B]` are even in number. -/
theorem lollipop (hB : 2 ≤ B.card) (q : V) :
    Even (∑ f ∈ B, P H B q f * ((nb H B f).card + 1)) := by
  let Pq : Set (List V) := {l | IsPath H B l ∧ l.head? = some q}
  let L' : Set (List V × V) := {p | IsPath H B p.1 ∧ p.1.head? = some q ∧ p.2 ∈ B ∧
    ∃ f, p.1.getLast? = some f ∧ H.Adj f p.2}
  let L : Set (List V × V) := {p | IsPath H B p.1 ∧ p.1.head? = some q ∧
    ∃ s t f, p.1 = s ++ p.2 :: t ∧ 2 ≤ t.length ∧ t.getLast? = some f ∧ H.Adj f p.2}
  let Lp : Set (List V × V) := {p | IsPath H B p.1 ∧ p.1.head? = some q ∧
    ∃ l0 f, p.1 = l0 ++ [p.2, f]}
  have hfinL : ∀ S : Set (List V × V), (∀ p ∈ S, p.1.Nodup) → S.Finite := by
    intro S hS
    apply (finite_nodup.prod (Set.finite_univ (α := V))).subset
    intro p hp
    exact ⟨hS p hp, Set.mem_univ _⟩
  have hLfin : L.Finite := hfinL L fun p hp => hp.1.nodup
  have hLpfin : Lp.Finite := hfinL Lp fun p hp => hp.1.nodup
  have hPqfin : Pq.Finite := finite_of_nodup fun l hl => hl.1.nodup
  -- the decomposition of `L'`
  have hE : L' = L ∪ Lp := by
    ext ⟨l, z⟩
    constructor
    · rintro ⟨hp, hh, hz, f, hf, hadj⟩
      dsimp only at hp hh hz hf hadj
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (hp.mem.2 hz)
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hf
      match t, hf with
      | [], hf =>
        simp at hf
        subst hf
        exact absurd hadj (H.irrefl)
      | [f'], hf =>
        have : f' = f := by simpa using hf
        subst this
        exact Or.inr ⟨hp, hh, s, f', rfl⟩
      | x :: y :: t', hf =>
        refine Or.inl ⟨hp, hh, s, x :: y :: t', f, rfl, by simp, ?_, hadj⟩
        simpa using hf
    · rintro (⟨hp, hh, s, t, f, h, hlen, hf, hadj⟩ | ⟨hp, hh, l0, f, h⟩)
      · simp only at h
        subst h
        have ht0 : t ≠ [] := ne_nil_of_getLast? hf
        refine ⟨hp, hh, hp.mem.1 (by simp), f, ?_, hadj⟩
        show (s ++ z :: t).getLast? = some f
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil ht0]
        exact hf
      · simp only at h
        subst h
        have hch := (List.isChain_append.1 hp.chain).2.1
        rw [List.isChain_pair] at hch
        refine ⟨hp, hh, hp.mem.1 (by simp), f, ?_, hch.symm⟩
        show (l0 ++ [z, f]).getLast? = some f
        simp
  have hdisj : Disjoint L Lp := by
    rw [Set.disjoint_left]
    rintro ⟨l, z⟩ ⟨hp, -, s, t, f, h, hlen, -, -⟩ ⟨-, -, l0, f', h'⟩
    simp only at h h'
    subst h
    have hn := List.nodup_middle.1 hp.nodup
    rw [List.nodup_cons, List.mem_append, not_or] at hn
    obtain ⟨-, -, h2⟩ := (List.append_cons_inj_of_notMem hn.1.1 hn.1.2).1 h'
    rw [h2] at hlen
    simp at hlen
  -- the involution
  have hLeven : Even L.ncard := by
    apply even_ncard_of_rel L hLfin (fun p p' => p'.2 = p.2 ∧
      ∃ s t, p.1 = s ++ p.2 :: t ∧ p'.1 = s ++ p.2 :: t.reverse)
    · rintro ⟨l, z⟩ ⟨hp, hh, s, t, f, h, hlen, hf, hadj⟩
      simp only at h
      subst h
      refine ⟨(s ++ z :: t.reverse, z), ?_, rfl, s, t, rfl, rfl⟩
      obtain ⟨hn, hc, hch⟩ := hp
      rw [List.isChain_append, List.isChain_cons] at hch
      obtain ⟨hs, ⟨hzt, ht⟩, hsz⟩ := hch
      have ht0 : t ≠ [] := ne_nil_of_getLast? hf
      obtain ⟨f', hf'⟩ := exists_head? ht0
      refine ⟨⟨?_, ?_, ?_⟩, ?_, s, t.reverse, f', rfl, by simpa using hlen, by simpa using hf',
        (hzt f' hf').symm⟩
      · have := List.nodup_middle.1 hn
        apply List.nodup_middle.2
        rw [List.nodup_cons, List.mem_append, List.nodup_append] at this ⊢
        refine ⟨by simpa using this.1, this.2.1, List.nodup_reverse.2 this.2.2.1, ?_⟩
        intro x hx y hy
        exact this.2.2.2 x hx y (List.mem_reverse.1 hy)
      · rw [← hc]
        ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_reverse]
      · rw [List.isChain_append, List.isChain_cons]
        refine ⟨hs, ⟨?_, ?_⟩, ?_⟩
        · intro y hy
          rw [Option.mem_def, List.head?_reverse, hf] at hy
          obtain rfl := Option.some.inj hy
          exact hadj.symm
        · exact List.isChain_reverse.2 (ht.imp fun _ _ h => h.symm)
        · intro x hx y hy
          exact hsz x hx y (by simpa using hy)
      · show (s ++ z :: t.reverse).head? = some q
        have : (s ++ z :: t).head? = some q := hh
        rw [List.head?_append] at this ⊢
        simpa using this
    · rintro ⟨l, z⟩ ⟨hp, -⟩ ⟨l1, z1⟩ ⟨l2, z2⟩ ⟨hz1, s, t, h, h1⟩ ⟨hz2, s', t', h', h2⟩
      simp only at hz1 hz2 h h1 h' h2
      subst hz1 hz2 h h1 h2
      have hn := List.nodup_middle.1 hp.nodup
      rw [List.nodup_cons, List.mem_append, not_or] at hn
      obtain ⟨h3, -, h4⟩ := (List.append_cons_inj_of_notMem hn.1.1 hn.1.2).1 h'
      rw [h3, h4]
    · rintro ⟨l, z⟩ ⟨l', z'⟩ ⟨hz, s, t, h, h'⟩
      simp only at hz h h'
      subst hz
      exact ⟨rfl, s, t.reverse, h', by simpa using h⟩
    · rintro ⟨l, z⟩ ⟨hp, -, s, t, f, h, hlen, hf, -⟩ ⟨-, s', t', h1, h2⟩
      simp only at h h1 h2
      subst h
      have hn := List.nodup_middle.1 hp.nodup
      rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
      obtain ⟨h3, -, h4⟩ := (List.append_cons_inj_of_notMem hn.1.1 hn.1.2).1 h1
      subst h3 h4
      have h5 : t = t.reverse := by
        have := List.append_cancel_left h2
        exact (List.cons.inj this).2
      apply head_ne_last hn.2.2.1 hlen
      conv_lhs => rw [h5]
      exact List.head?_reverse
  -- the pairs with `z` just before the end
  have hLp : Lp.ncard = Pq.ncard := by
    symm
    apply ncard_eq_of_bij Pq Lp Prod.fst
    · rintro ⟨l, z⟩ ⟨hp, hh, -⟩; exact ⟨hp, hh⟩
    · rintro l ⟨hp, hh⟩
      have hlen : 2 ≤ l.length := by rw [hp.length]; exact hB
      obtain ⟨l1, f, rfl⟩ := exists_concat (l := l) (by rintro rfl; simp at hlen)
      obtain ⟨l0, z, rfl⟩ := exists_concat (l := l1) (by
        rintro rfl; simp at hlen)
      exact ⟨(l0 ++ [z] ++ [f], z), ⟨hp, hh, l0, f, by simp⟩, rfl⟩
    · rintro ⟨l, z⟩ ⟨-, -, l0, f, h⟩ ⟨l', z'⟩ ⟨-, -, l0', f', h'⟩ heq
      simp only at h h' heq
      subst heq h
      obtain ⟨-, h2⟩ := List.append_inj' h' (by simp)
      simp only [List.cons.injEq] at h2
      rw [h2.1]
  have hPq : Pq.ncard = ∑ f ∈ B, P H B q f := by
    apply ncard_eq_sum_param Pq B (fun f => PathSet H B q f) (fun _ l => l)
    · intro _ _; exact finite_pathSet
    · rintro f - l ⟨hp, hh, -⟩; exact ⟨hp, hh⟩
    · rintro l ⟨hp, hh⟩
      obtain ⟨f, hf⟩ := exists_getLast? (ne_nil_of_head? hh)
      exact ⟨f, hp.mem.1 (List.mem_of_getLast? hf), l, ⟨hp, hh, hf⟩, rfl⟩
    · rintro f - f' - l ⟨-, -, hl⟩ l' ⟨-, -, hl'⟩ h
      subst h
      rw [hl] at hl'
      exact ⟨Option.some.inj hl', rfl⟩
  have hL' : L'.ncard = ∑ f ∈ B, P H B q f * (nb H B f).card := by
    have : ∀ f ∈ B, (PathSet H B q f ×ˢ ((nb H B f : Finset V) : Set V)).ncard =
        P H B q f * (nb H B f).card := by
      intro f _
      rw [Set.ncard_prod, Set.ncard_coe_finset]; rfl
    rw [← Finset.sum_congr rfl this]
    apply ncard_eq_sum_param L' B (fun f => PathSet H B q f ×ˢ ((nb H B f : Finset V) : Set V))
      (fun _ p => p)
    · intro f _; exact finite_pathSet.prod (Finset.finite_toSet _)
    · rintro f - ⟨l, z⟩ ⟨⟨hp, hh, hl⟩, hz⟩
      simp only [Finset.mem_coe, mem_nb] at hz
      exact ⟨hp, hh, hz.1, f, hl, hz.2⟩
    · rintro ⟨l, z⟩ ⟨hp, hh, hz, f, hf, hadj⟩
      refine ⟨f, hp.mem.1 (List.mem_of_getLast? hf), (l, z), ⟨⟨hp, hh, hf⟩, ?_⟩, rfl⟩
      simp only [Finset.mem_coe, mem_nb]
      exact ⟨hz, hadj⟩
    · rintro f - f' - ⟨l, z⟩ ⟨⟨-, -, hl⟩, -⟩ ⟨l', z'⟩ ⟨⟨-, -, hl'⟩, -⟩ h
      rw [← h] at hl'
      dsimp only at hl hl'
      rw [hl] at hl'
      exact ⟨Option.some.inj hl', h⟩
  have hsum : ∑ f ∈ B, P H B q f * ((nb H B f).card + 1) = L.ncard + 2 * Pq.ncard := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [← hL', ← hPq, hE, Set.ncard_union_eq hdisj hLfin hLpfin, hLp]
    ring
  rw [hsum]
  exact hLeven.add (even_two_mul _)

end Research.Projects.HamiltonianCyclesMod4

end
