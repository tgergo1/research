/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# Hamiltonian walks and their "next vertex" maps

`card_hamiltonian_eq`: the Hamiltonian walks from `u` to `v` (Mathlib's
`SimpleGraph.Walk.IsHamiltonian`: every vertex occurs exactly once) correspond bijectively to the
maps `p : V → V` with `IsPathMap G u v p`: `p` fixes `v`, moves every other vertex to a
neighbour, leads every vertex to `v`, and its values off `v` are exactly the vertices other than
`u`. The map of a walk is `nextOf`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.SquareZeroLaplacianParity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}

/-- The "next vertex" map of a walk from `u` to `v`: it sends a vertex of the walk to the one
after its first occurrence, and `v` to `v`. -/
def nextOf (q : G.Walk u v) (x : V) : V := q.getVert (q.support.idxOf x + 1)

/-- `p` is the "next vertex" map of a Hamiltonian path of `G` from `u` to `v`; `IsNext` for the
adjacency relation of `G`. -/
def IsPathMap (G : SimpleGraph V) (u v : V) (p : V → V) : Prop :=
  p v = v ∧ (∀ w, w ≠ v → G.Adj w (p w)) ∧ (∀ w, ∃ n : ℕ, p^[n] w = v) ∧
    (univ.erase v).image p = univ.erase u

lemma getVert_idxOf (q : G.Walk u v) {x : V} (hx : x ∈ q.support) :
    q.getVert (q.support.idxOf x) = x := by
  have hlt := List.idxOf_lt_length_of_mem hx
  rw [q.getVert_eq_support_getElem (by rw [q.length_support] at hlt; omega)]
  exact List.getElem_idxOf hlt

lemma nextOf_getVert (q : G.Walk u v) (hq : q.IsPath) {i : ℕ} (hi : i ≤ q.length) :
    nextOf q (q.getVert i) = q.getVert (i + 1) := by
  have hlt : i < q.support.length := by rw [q.length_support]; omega
  have : q.support.idxOf (q.getVert i) = i := by
    rw [q.getVert_eq_support_getElem hi]
    exact hq.support_nodup.idxOf_getElem i hlt
  rw [nextOf, this]

lemma iterate_nextOf (q : G.Walk u v) (hq : q.IsPath) (i : ℕ) :
    ∀ n, i ≤ q.length → (nextOf q)^[n] (q.getVert i) = q.getVert (i + n) := by
  intro n hi
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : i + n ≤ q.length
    · rw [nextOf_getVert q hq h]; rfl
    · rw [q.getVert_of_length_le (by omega), q.getVert_of_length_le (by omega)]
      have := nextOf_getVert q hq le_rfl
      rwa [q.getVert_length, q.getVert_of_length_le (by omega)] at this

lemma nextOf_isPathMap (q : G.Walk u v) (hq : q.IsHamiltonian) : IsPathMap G u v (nextOf q) := by
  have hv : nextOf q v = v := by
    have := nextOf_getVert q hq.isPath le_rfl
    rwa [q.getVert_length, q.getVert_of_length_le (by omega)] at this
  have hidx : ∀ w, ∃ i ≤ q.length, q.getVert i = w := by
    intro w
    refine ⟨q.support.idxOf w, ?_, getVert_idxOf q (hq.mem_support w)⟩
    have := List.idxOf_lt_length_of_mem (hq.mem_support w)
    rw [q.length_support] at this; omega
  have hinj := hq.isPath.getVert_injOn
  refine ⟨hv, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := hidx w
    have hlt : i < q.length := by
      rcases hi.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h, q.getVert_length]) hw
    rw [nextOf_getVert q hq.isPath hi]
    exact q.adj_getVert_succ hlt
  · intro w
    obtain ⟨i, hi, rfl⟩ := hidx w
    exact ⟨q.length, by rw [iterate_nextOf q hq.isPath i _ hi, q.getVert_of_length_le (by omega)]⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨w, hw, rfl⟩ h
      obtain ⟨i, hi, rfl⟩ := hidx w
      have hlt : i < q.length := by
        rcases hi.lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [h, q.getVert_length]) hw
      rw [nextOf_getVert q hq.isPath hi] at h
      have := hinj (show i + 1 ∈ {i | i ≤ q.length} from hlt)
        (show 0 ∈ {i | i ≤ q.length} from Nat.zero_le _) (by rw [h, q.getVert_zero])
      omega
    · intro hy
      obtain ⟨i, hi, rfl⟩ := hidx y
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
        cases i with
        | zero => exact absurd q.getVert_zero hy
        | succ j => exact ⟨j, rfl⟩
      refine ⟨q.getVert j, ?_, nextOf_getVert q hq.isPath (by omega)⟩
      intro h
      have := hinj (show j ∈ {i | i ≤ q.length} from (by omega : j ≤ q.length))
        (show q.length ∈ {i | i ≤ q.length} from Nat.le_refl _) (by rw [h, q.getVert_length])
      omega

lemma nextOf_injective {q r : G.Walk u v} (hq : q.IsHamiltonian) (hr : r.IsHamiltonian)
    (h : nextOf q = nextOf r) : q = r := by
  have hlen : q.length = r.length := by rw [hq.length_eq, hr.length_eq]
  refine SimpleGraph.Walk.ext_getVert fun k => ?_
  have h1 := iterate_nextOf q hq.isPath 0 k (Nat.zero_le _)
  have h2 := iterate_nextOf r hr.isPath 0 k (Nat.zero_le _)
  rw [q.getVert_zero, zero_add] at h1
  rw [r.getVert_zero, zero_add] at h2
  rw [← h1, ← h2, h]

lemma exists_walk (p : V → V) (hadj : ∀ w, w ≠ v → G.Adj w (p w)) :
    ∀ (n : ℕ) (a : V), p^[n] a = v → (∀ m < n, p^[m] a ≠ v) →
      ∃ q : G.Walk a v, q.length = n ∧ ∀ i ≤ n, q.getVert i = p^[i] a := by
  intro n
  induction n with
  | zero =>
    intro a ha _
    obtain rfl : a = v := ha
    exact ⟨SimpleGraph.Walk.nil, rfl, fun i hi => by simp [Nat.le_zero.1 hi]⟩
  | succ n ih =>
    intro a ha hm
    obtain ⟨q, hq, hq2⟩ := ih (p a) ha fun m hmn => hm (m + 1) (by omega)
    refine ⟨SimpleGraph.Walk.cons (hadj a (hm 0 (by omega))) q, by simp [hq], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i => rw [SimpleGraph.Walk.getVert_cons_succ, hq2 i (by omega)]; rfl

lemma exists_nextOf {p : V → V} (hp : IsPathMap G u v p) :
    ∃ q : G.Walk u v, q.IsHamiltonian ∧ nextOf q = p := by
  classical
  obtain ⟨hv, hadj, hreach, himg⟩ := hp
  let n := Nat.find (hreach u)
  have hn : p^[n] u = v := Nat.find_spec (hreach u)
  have hmin : ∀ m < n, p^[m] u ≠ v := fun m hm => Nat.find_min (hreach u) hm
  obtain ⟨q, hlen, hq⟩ := exists_walk p hadj n u hn hmin
  have hpath : q.IsPath := by
    rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
    have key : ∀ i j, i < j → j ≤ n → p^[i] u ≠ p^[j] u := by
      intro i j hij hj h
      apply hmin (n - j + i) (by omega)
      rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, hn]
    intro i hi j hj h
    have hi : i ≤ n := hlen ▸ hi
    have hj : j ≤ n := hlen ▸ hj
    rw [hq i hi, hq j hj] at h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (key i j h1 hj)
    · exact h1
    · exact absurd h.symm (key j i h1 hi)
  -- every vertex is on the walk
  have hall : ∀ x, x ∈ q.support := by
    let R : Finset V := univ.filter (· ∉ q.support)
    have hsub : R ⊆ R.image p := by
      intro x hx
      have hx' : x ∉ q.support := (Finset.mem_filter.1 hx).2
      have hxu : x ≠ u := fun h => hx' (h ▸ q.start_mem_support)
      have : x ∈ (univ.erase v).image p := by rw [himg]; simp [hxu]
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
      refine Finset.mem_image_of_mem p (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hws => hx' ?_⟩)
      obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hws
      have hin : i < n := by
        rcases (hlen ▸ hil).lt_or_eq with h | h
        · exact h
        · refine absurd ?_ (Finset.ne_of_mem_erase hw)
          rw [← hi, h, hq n le_rfl, hn]
      refine SimpleGraph.Walk.mem_support_iff_exists_getVert.2 ⟨i + 1, ?_, by omega⟩
      rw [hq _ hin, Function.iterate_succ_apply', ← hq i hin.le, hi]
    have heq : R.image p = R :=
      (Finset.eq_of_subset_of_card_le hsub Finset.card_image_le).symm
    intro x
    by_contra hx
    have hit : ∀ m : ℕ, p^[m] x ∈ R := by
      intro m
      induction m with
      | zero => exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← heq]
        exact Finset.mem_image_of_mem p ih
    obtain ⟨m, hm⟩ := hreach x
    have := hit m
    rw [hm] at this
    exact (Finset.mem_filter.1 this).2 q.end_mem_support
  have hham := hpath.isHamiltonian_of_mem hall
  refine ⟨q, hham, funext fun x => ?_⟩
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hall x)
  rw [← hi, nextOf_getVert q hpath hil]
  rcases hil.lt_or_eq with h | h
  · rw [hq i (by omega), hq (i + 1) (by omega), Function.iterate_succ_apply']
  · rw [q.getVert_of_length_le (by omega), h, q.getVert_length, hv]

open Classical in
/-- The Hamiltonian walks from `u` to `v` are counted by their "next vertex" maps. -/
theorem card_hamiltonian_eq (G : SimpleGraph V) (u v : V) :
    Nat.card {q : G.Walk u v // q.IsHamiltonian} = (univ.filter (IsPathMap G u v)).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun q => ⟨nextOf q.1, nextOf_isPathMap q.1 q.2⟩) ⟨?_, ?_⟩)
  · intro q r h
    exact Subtype.ext (nextOf_injective q.2 r.2 (congrArg Subtype.val h))
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq, rfl⟩ := exists_nextOf hp
    exact ⟨⟨q, hq⟩, rfl⟩

end Research.Projects.SquareZeroLaplacianParity
