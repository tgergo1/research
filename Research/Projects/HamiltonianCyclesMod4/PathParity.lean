/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
# All three-edge paths of a cubic bipartite graph have the same parity

Lemma R4 and Theorem R1 of `projects/hamiltonian-cycles-mod4/results.md`. `G` is a finite simple graph, cubic
(`∀ v, G.degree v = 3`) and bipartite (`G.Colorable 2`).

Encoding. A directed Hamiltonian cycle is a bijection `Q : Fin n ≃ V` (`n` the number of
vertices) whose consecutive entries are adjacent, the last and the first too (`Cyc`). Then

* `hcount G s0 s1 s2 s3` is the number of such `Q` with `Q 0 = s0, Q 1 = s1, Q 2 = s2,
  Q 3 = s3`. Every Hamiltonian cycle that contains the path `s0 s1 s2 s3` is counted exactly
  once (it is traversed in the direction `s0 → s3`, and written from `s0`), so this is
  `h(s0 s1 s2 s3)` of `results.md`.
* `hdel G s0 s1 s2 s3` is the number of directed Hamiltonian cycles `R` of the induced graph
  `G - s0 - s1` with `R 0 = s2, R 1 = s3`. When `s0 s1 s2 s3` is a path, `s2` has degree two
  in `G - s0 - s1` and this is `HC(G - s0 - s1)`; `hdel_eq` proves that it depends only on the
  edge `s0 s1`.

Results:

* `prefix_lemma` (Lemma R4): `hcount G s0 s1 s2 s3 ≡ hdel G s0 s1 s2 s3 [MOD 2]` for every
  path `s0 s1 s2 s3`.
* `three_path_parity` (Theorem R1, part 2): if `G` is also connected, `hcount` has the same
  parity for all three-edge paths.
* `del_parity` (Theorem R1, part 1): `hdel`, the number of Hamiltonian cycles of `G - u - v`,
  has the same parity for all edges `u v`.

Proof as in `proof.md`. `core` is the lollipop argument: the Hamiltonian paths that begin
`s0 s1 s2 s3`, with the exchange `u_0 … u_j y u_{n-2} … u_{j+1}` for `4 ≤ j ≤ n - 3`, written as
a fixed-point-free involution on (path, exchange position) pairs (`revPerm`, `exchange_mem`);
`valid_count` counts the allowed exchanges at a path as `2 - [y ~ s0] - [y ~ s2]` from the
degree of the end `y` and the colours along the path. `card_drop` identifies the paths whose end
is adjacent to `s2` with the Hamiltonian cycles of `G - s0 - s1`. For Theorem R1: `hdel_eq`
(rotation `card_cyc_start` and reflection `card_cyc_start_two` of cycles of `G - u - v`),
`hcount_rev` (reading a cycle backwards), `same_second`, and induction along a walk.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Research.Projects.HamiltonianCyclesMod4.PathParity

open Finset

section Cyclic

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `R` lists the vertices of a directed Hamiltonian cycle of `H`: consecutive entries are
adjacent, and so are the last and the first. -/
def Cyc (H : SimpleGraph W) {n : ℕ} (R : Fin n ≃ W) : Prop :=
  ∀ i, H.Adj (R i) (R (finRotate n i))

lemma cyc_succ_iff {H : SimpleGraph W} {k : ℕ} (R : Fin (k + 1) ≃ W) :
    Cyc H R ↔ ∀ i, H.Adj (R i) (R (i + 1)) := by
  simp [Cyc]

lemma cyc_addRight {H : SimpleGraph W} {k : ℕ} {R : Fin (k + 1) ≃ W} (hR : Cyc H R)
    (d : Fin (k + 1)) : Cyc H ((Equiv.addRight d).trans R) := by
  rw [cyc_succ_iff] at hR ⊢
  intro i
  simpa [add_right_comm] using hR (i + d)

lemma cyc_subLeft {H : SimpleGraph W} {k : ℕ} {R : Fin (k + 1) ≃ W} (hR : Cyc H R)
    (c : Fin (k + 1)) : Cyc H ((Equiv.subLeft c).trans R) := by
  rw [cyc_succ_iff] at hR ⊢
  intro i
  have := hR (c - i - 1)
  simp only [sub_add_cancel] at this
  simpa [sub_sub] using this.symm

/-- **Rotation.** The number of cyclic sequences that start at `w` does not depend on `w`. -/
lemma card_cyc_start (H : SimpleGraph W) (k : ℕ) (w w' : W) :
    Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0} =
      Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w' = 0} := by
  refine Nat.card_congr
    { toFun := fun R => ⟨(Equiv.addRight (R.1.symm w')).trans R.1,
        cyc_addRight R.2.1 _, by simp⟩
      invFun := fun R => ⟨(Equiv.addRight (R.1.symm w)).trans R.1,
        cyc_addRight R.2.1 _, by simp⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨R, hR, h0⟩
    ext i
    simp [h0]
  · rintro ⟨R, hR, h0⟩
    ext i
    simp [h0]

/-- The reflection `i ↦ -i` sends the sequences `w a …` to the sequences `w b …` when `a, b`
are the only neighbours of `w`. -/
lemma refl_mem {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) {w a b : W}
    (hw : ∀ x, H.Adj w x ↔ x = a ∨ x = b) (_hab : a ≠ b) {R : Fin (k + 1) ≃ W}
    (hR : Cyc H R) (h0 : R.symm w = 0) (ha : R.symm a = 1) :
    Cyc H ((Equiv.neg _).trans R) ∧ ((Equiv.neg _).trans R).symm w = 0 ∧
      ((Equiv.neg _).trans R).symm b = 1 := by
  have hR' := hR
  rw [cyc_succ_iff] at hR'
  refine ⟨?_, by simp [h0], ?_⟩
  · rw [cyc_succ_iff]
    intro i
    have := hR' (-(i + 1))
    rw [show -(i + 1) + 1 = -i by rw [neg_add, neg_add_cancel_right]] at this
    exact this.symm
  · have hadj := hR' (-1)
    simp only [neg_add_cancel] at hadj
    rw [← R.apply_symm_apply w, h0] at hw
    have hx := (hw _).1 hadj.symm
    rcases hx with hx | hx
    · exfalso
      have : (-1 : Fin (k + 1)) = 1 := by
        have := congrArg R.symm hx
        simpa [ha] using this
      have h2 := congrArg Fin.val this
      rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (show 1 < k + 1 by omega),
        Nat.mod_eq_of_lt (show k + 1 - 1 < k + 1 by omega)] at h2
      omega
    · rw [Equiv.symm_trans_apply, ← hx, Equiv.symm_apply_apply]
      simp

/-- **Reflection.** When `w` has exactly two neighbours `a ≠ b`, the sequences starting at `w`
are twice the sequences starting `w a`. -/
lemma card_cyc_start_two (H : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) {w a b : W}
    (hw : ∀ x, H.Adj w x ↔ x = a ∨ x = b) (hab : a ≠ b) :
    Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0} =
      2 * Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0 ∧ R.symm a = 1} := by
  classical
  have hsplit : Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0} =
      Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0 ∧ R.symm a = 1} +
      Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0 ∧ R.symm b = 1} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← card_union_of_disjoint]
    · congr 1
      ext R
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hR, h0⟩
        have hR' := (cyc_succ_iff R).1 hR 0
        rw [zero_add] at hR'
        rw [← R.apply_symm_apply w, h0] at hw
        rcases (hw _).1 hR' with h | h
        · exact Or.inl ⟨hR, h0, by rw [← h, Equiv.symm_apply_apply]⟩
        · exact Or.inr ⟨hR, h0, by rw [← h, Equiv.symm_apply_apply]⟩
      · rintro (⟨hR, h0, -⟩ | ⟨hR, h0, -⟩) <;> exact ⟨hR, h0⟩
    · rw [disjoint_filter]
      rintro R - ⟨-, -, ha⟩ ⟨-, -, hb⟩
      exact hab (R.symm.injective (ha.trans hb.symm))
  have hw' : ∀ x, H.Adj w x ↔ x = b ∨ x = a := fun x => (hw x).trans or_comm
  have hswap : Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0 ∧ R.symm a = 1} =
      Nat.card {R : Fin (k + 1) ≃ W // Cyc H R ∧ R.symm w = 0 ∧ R.symm b = 1} := by
    refine Nat.card_congr
      { toFun := fun R => ⟨(Equiv.neg _).trans R.1,
          refl_mem hk hw hab R.2.1 R.2.2.1 R.2.2.2⟩
        invFun := fun R => ⟨(Equiv.neg _).trans R.1,
          refl_mem hk hw' hab.symm R.2.1 R.2.2.1 R.2.2.2⟩
        left_inv := ?_
        right_inv := ?_ } <;>
    · rintro ⟨R, -⟩
      ext i
      simp
  omega

end Cyclic

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q` lists the vertices of a Hamiltonian path of `G`: consecutive entries are adjacent. -/
def IsPathSeq (G : SimpleGraph V) {n : ℕ} (Q : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = i + 1 → G.Adj (Q i) (Q j)

/-- `Q` begins with `s0 s1 s2 s3`. -/
def Pre {n : ℕ} (Q : Fin n ≃ V) (s0 s1 s2 s3 : V) : Prop :=
  (Q.symm s0 : ℕ) = 0 ∧ (Q.symm s1 : ℕ) = 1 ∧ (Q.symm s2 : ℕ) = 2 ∧ (Q.symm s3 : ℕ) = 3

/-- Reversal of the positions after `j`: `i ↦ i` for `i ≤ j`, `i ↦ n + j - i` after. -/
def revFun (n j : ℕ) (i : Fin n) : Fin n :=
  if h : (i : ℕ) ≤ j then i else ⟨n + j - i, by have := i.isLt; omega⟩

lemma revFun_val (n j : ℕ) (i : Fin n) :
    (revFun n j i : ℕ) = if (i : ℕ) ≤ j then (i : ℕ) else n + j - i := by
  unfold revFun; split_ifs <;> rfl

lemma revFun_involutive (n j : ℕ) : Function.Involutive (revFun n j) := by
  intro i
  apply Fin.ext
  have := i.isLt
  rw [revFun_val, revFun_val]
  split_ifs <;> omega

/-- The exchange of the lollipop argument, as a permutation of positions. -/
def revPerm (n j : ℕ) : Equiv.Perm (Fin n) := (revFun_involutive n j).toPerm _

@[simp] lemma revPerm_apply (n j : ℕ) (i : Fin n) : revPerm n j i = revFun n j i := rfl

@[simp] lemma revPerm_symm (n j : ℕ) : (revPerm n j).symm = revPerm n j :=
  Equiv.ext fun _ => rfl

variable {G : SimpleGraph V}

lemma colour_path (C : G.Coloring (Fin 2)) {n : ℕ} {Q : Fin n ≃ V} (hQ : IsPathSeq G Q)
    (h0 : 0 < n) :
    ∀ m (hm : m < n), ((C (Q ⟨m, hm⟩) : Fin 2) : ℕ) = ((C (Q ⟨0, h0⟩) : ℕ) + m) % 2 := by
  intro m
  induction m with
  | zero =>
    intro hm
    have := (C (Q ⟨0, h0⟩)).isLt
    simp only [add_zero]
    omega
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have hadj := hQ ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
    have hne := C.valid hadj
    have h2 : (C (Q ⟨m, by omega⟩) : ℕ) ≠ (C (Q ⟨m + 1, hm⟩) : ℕ) := fun h => hne (Fin.ext h)
    have := (C (Q ⟨m + 1, hm⟩)).isLt
    have := (C (Q ⟨m, by omega⟩)).isLt
    omega

lemma sum_adj_eq_degree [DecidableRel G.Adj] {n : ℕ} (Q : Fin n ≃ V) (y : V) :
    ∑ j, (if G.Adj (Q j) y then 1 else 0 : ℕ) = G.degree y := by
  rw [Equiv.sum_comp Q (fun v => if G.Adj v y then 1 else 0), Finset.sum_boole,
    ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [Nat.cast_id]
  exact congrArg Finset.card (Finset.filter_congr (fun v _ => G.adj_comm v y))

lemma sum_ite_val_eq {n : ℕ} (k : ℕ) (hk : k < n) (p : Fin n → Prop) [DecidablePred p] :
    ∑ j : Fin n, (if (j : ℕ) = k ∧ p j then 1 else 0 : ℕ) = if p ⟨k, hk⟩ then 1 else 0 := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    exact hj (Fin.ext h)
  · simp

lemma even_card_of_involution {α : Type*} [Fintype α] (f : α → α) (hf : Function.Involutive f)
    (hfix : ∀ a, f a ≠ a) : Even (Fintype.card α) := by
  have h : ∑ a : α, (1 : ZMod 2) = 0 :=
    Finset.sum_ninvolution f (fun _ => by decide) (fun a _ => hfix a) (fun _ => mem_univ _) hf
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

lemma apply_of_symm {n : ℕ} {Q : Fin n ≃ V} {v : V} {k : ℕ} (h : (Q.symm v : ℕ) = k)
    (hk : k < n) : Q ⟨k, hk⟩ = v := by
  rw [← Q.apply_symm_apply v]
  congr 1
  exact Fin.ext h.symm

end Paths

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An allowed exchange position `j` of the path `Q` with last position `L`. -/
def Valid (G : SimpleGraph V) {n : ℕ} (Q : Fin n ≃ V) (L j : Fin n) : Prop :=
  4 ≤ (j : ℕ) ∧ (j : ℕ) + 2 < n ∧ G.Adj (Q j) (Q L)

instance {n : ℕ} (Q : Fin n ≃ V) (L j : Fin n) : Decidable (Valid G Q L j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The exchange keeps the prefix and the path property. -/
lemma exchange_mem {n : ℕ} {L : Fin n} (hL : (L : ℕ) + 1 = n) {s0 s1 s2 s3 : V}
    {Q : Fin n ≃ V} (hQ : IsPathSeq G Q) (hP : Pre Q s0 s1 s2 s3) {j : Fin n}
    (hv : Valid G Q L j) :
    IsPathSeq G ((revPerm n j).trans Q) ∧ Pre ((revPerm n j).trans Q) s0 s1 s2 s3 := by
  obtain ⟨h0, h1, h2, h3⟩ := hP
  obtain ⟨hj4, hjn, hadj⟩ := hv
  refine ⟨?_, ?_⟩
  · intro a b hab
    simp only [Equiv.trans_apply, revPerm_apply]
    by_cases hb : (b : ℕ) ≤ j
    · apply hQ
      rw [revFun_val, revFun_val, ite_eq_left hb, ite_eq_left (by omega)]
      exact hab
    · by_cases ha : (a : ℕ) = j
      · have e1 : revFun n j a = j := Fin.ext (by rw [revFun_val, ite_eq_left (by omega)]; exact ha)
        have e2 : revFun n j b = L := Fin.ext (by rw [revFun_val, ite_eq_right hb]; omega)
        rw [e1, e2]
        exact hadj
      · refine (hQ _ _ ?_).symm
        rw [revFun_val, revFun_val, ite_eq_right hb, ite_eq_right (by omega)]
        have := b.isLt
        omega
  · simp only [Pre, Equiv.symm_trans_apply, revPerm_symm, revPerm_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [revFun_val, h0, ite_eq_left (by omega)]
    · rw [revFun_val, h1, ite_eq_left (by omega)]
    · rw [revFun_val, h2, ite_eq_left (by omega)]
    · rw [revFun_val, h3, ite_eq_left (by omega)]

lemma exchange_valid {n : ℕ} {L : Fin n} (hL : (L : ℕ) + 1 = n) {Q : Fin n ≃ V}
    (hQ : IsPathSeq G Q) {j : Fin n} (hv : Valid G Q L j) :
    Valid G ((revPerm n j).trans Q) L j := by
  obtain ⟨hj4, hjn, -⟩ := hv
  refine ⟨hj4, hjn, ?_⟩
  simp only [Equiv.trans_apply, revPerm_apply]
  have e1 : revFun n j j = j := Fin.ext (by rw [revFun_val, ite_eq_left le_rfl])
  rw [e1]
  apply hQ
  rw [revFun_val, ite_eq_right (by omega)]
  omega

/-- The number of allowed exchanges at a path: `2 - [y ~ s0] - [y ~ s2]` for the end `y`. -/
lemma valid_count (hcub : ∀ v, G.degree v = 3) (C : G.Coloring (Fin 2)) {n : ℕ} (hn : 6 ≤ n)
    (hev : n % 2 = 0) {L : Fin n} (hL : (L : ℕ) + 1 = n) {s0 s1 s2 s3 : V}
    {Q : Fin n ≃ V} (hQ : IsPathSeq G Q) (hP : Pre Q s0 s1 s2 s3) :
    ∑ j, (if Valid G Q L j then 1 else 0 : ℕ) + (if G.Adj (Q L) s0 then 1 else 0) +
      (if G.Adj (Q L) s2 then 1 else 0) = 2 := by
  have hdeg := sum_adj_eq_degree (G := G) Q (Q L)
  rw [hcub] at hdeg
  have hc := colour_path C hQ (by omega)
  have key : ∀ j : Fin n, (if G.Adj (Q j) (Q L) then 1 else 0 : ℕ) =
      (if Valid G Q L j then 1 else 0) + (if (j : ℕ) = 0 ∧ G.Adj (Q j) (Q L) then 1 else 0) +
      (if (j : ℕ) = 2 ∧ G.Adj (Q j) (Q L) then 1 else 0) +
      (if (j : ℕ) = n - 2 ∧ G.Adj (Q j) (Q L) then 1 else 0) := by
    intro j
    by_cases hadj : G.Adj (Q j) (Q L)
    · have hpar : (j : ℕ) % 2 = 0 := by
        have e1 := hc j j.isLt
        have e2 := hc L L.isLt
        simp only [Fin.eta] at e1 e2
        have hne : (C (Q j) : ℕ) ≠ (C (Q L) : ℕ) := fun h => C.valid hadj (Fin.ext h)
        have := (C (Q j)).isLt
        have := (C (Q L)).isLt
        omega
      have hjL : (j : ℕ) ≠ n - 1 := by
        intro h
        have : j = L := Fin.ext (by omega)
        rw [this] at hadj
        exact G.irrefl hadj
      have := j.isLt
      simp only [Valid, hadj, and_true, ite_true]
      split_ifs <;> omega
    · simp [Valid, hadj]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_ite_val_eq 0 (by omega), sum_ite_val_eq 2 (by omega),
    sum_ite_val_eq (n - 2) (by omega)] at hdeg
  obtain ⟨h0, h1, h2, h3⟩ := hP
  rw [apply_of_symm h0, apply_of_symm h2] at hdeg
  have hlast : G.Adj (Q ⟨n - 2, by omega⟩) (Q L) := hQ _ _ (by simp; omega)
  rw [ite_eq_left hlast] at hdeg
  simp only [G.adj_comm s0 (Q L), G.adj_comm s2 (Q L)] at hdeg
  omega

/-- **The core of Lemma R4.** Among the Hamiltonian paths that begin `s0 s1 s2 s3`, those whose
end is adjacent to `s0` and those whose end is adjacent to `s2` are together even in number. -/
lemma core (hcub : ∀ v, G.degree v = 3) (C : G.Coloring (Fin 2)) {n : ℕ} (hn : 6 ≤ n)
    (hev : n % 2 = 0) {L : Fin n} (hL : (L : ℕ) + 1 = n) (s0 s1 s2 s3 : V) :
    Even (Nat.card {Q : Fin n ≃ V // (IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3) ∧ G.Adj (Q L) s0} +
      Nat.card {Q : Fin n ≃ V // (IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3) ∧ G.Adj (Q L) s2}) := by
  classical
  let P := {Q : Fin n ≃ V // IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3}
  let T := {p : P × Fin n // Valid G p.1.1 L p.2}
  let f : T → T := fun p =>
    ⟨(⟨(revPerm n p.1.2).trans p.1.1.1, exchange_mem hL p.1.1.2.1 p.1.1.2.2 p.2⟩, p.1.2),
      exchange_valid hL p.1.1.2.1 p.2⟩
  have hf : Function.Involutive f := by
    rintro ⟨⟨⟨Q, hQ⟩, j⟩, hv⟩
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    ext i
    simp [f, revFun_involutive n j i]
  have hfix : ∀ p, f p ≠ p := by
    rintro ⟨⟨⟨Q, hQ⟩, j⟩, hv⟩ h
    dsimp only at hv
    have hj2 := hv.2.1
    have h' := congrArg (fun p : T => p.1.1.1 L) h
    simp only [f, Equiv.trans_apply, revPerm_apply] at h'
    have := congrArg Fin.val (Q.injective h')
    rw [revFun_val, ite_eq_right (by omega)] at this
    omega
  have hT := even_card_of_involution f hf hfix
  have hcardT : Fintype.card T = ∑ Q : P, ∑ j, (if Valid G Q.1 L j then 1 else 0 : ℕ) := by
    simp only [T, Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hcardA : ∀ v : V, Nat.card {Q : Fin n ≃ V // (IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3) ∧
      G.Adj (Q L) v} = ∑ Q : P, (if G.Adj (Q.1 L) v then 1 else 0 : ℕ) := by
    intro v
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun Q : Fin n ≃ V => IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3) (fun Q => G.Adj (Q L) v)).symm,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [hcardA, hcardA]
  have htot : ∑ Q : P, (∑ j, (if Valid G Q.1 L j then 1 else 0 : ℕ) +
      (if G.Adj (Q.1 L) s0 then 1 else 0) + (if G.Adj (Q.1 L) s2 then 1 else 0)) =
      ∑ _Q : P, 2 :=
    Finset.sum_congr rfl (fun Q _ => valid_count hcub C hn hev hL Q.2.1 Q.2.2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hcardT] at htot
  obtain ⟨r, hr⟩ := hT
  refine ⟨∑ _Q : P, 1 - r, ?_⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at htot ⊢
  omega

end Core

section Lemma1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma finRotate_val {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if (i : ℕ) + 1 = m then 0 else (i : ℕ) + 1 := by
  rcases m with _ | k
  · exact i.elim0
  · rw [finRotate_apply, Fin.val_add_one]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

lemma symm_val_iff {n : ℕ} (Q : Fin n ≃ V) (v : V) (k : ℕ) (hk : k < n) :
    (Q.symm v : ℕ) = k ↔ Q ⟨k, hk⟩ = v := by
  constructor
  · exact fun h => apply_of_symm h hk
  · rintro rfl
    simp

lemma apply_eq_iff {n : ℕ} {Q : Fin n ≃ V} {v : V} {k : ℕ} (h : (Q.symm v : ℕ) = k)
    (j : Fin n) : Q j = v ↔ (j : ℕ) = k := by
  rw [← Equiv.eq_symm_apply, Fin.ext_iff, h]

lemma cyc_iff_path {n : ℕ} (Q : Fin n ≃ V) {L : Fin n} (hL : (L : ℕ) + 1 = n) (h0 : 0 < n) :
    Cyc G Q ↔ IsPathSeq G Q ∧ G.Adj (Q L) (Q ⟨0, h0⟩) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · have := h i
      have e : finRotate n i = j :=
        Fin.ext (by rw [finRotate_val, ite_eq_right (by have := j.isLt; omega)]; omega)
      rwa [e] at this
    · have := h L
      have e : finRotate n L = ⟨0, h0⟩ := Fin.ext (by rw [finRotate_val, ite_eq_left hL])
      rwa [e] at this
  · rintro ⟨hp, hw⟩ i
    by_cases hi : (i : ℕ) + 1 = n
    · have e1 : i = L := Fin.ext (by omega)
      have e : finRotate n i = ⟨0, h0⟩ := Fin.ext (by rw [finRotate_val, ite_eq_left hi])
      rw [e, e1]
      exact hw
    · apply hp
      rw [finRotate_val, ite_eq_right hi]

/-- The vertex set of `G - s0 - s1`. -/
abbrev Del (s0 s1 : V) : Set V := {v | v ≠ s0 ∧ v ≠ s1}

/-- `R` begins with `s2 s3`. -/
def Start {m : ℕ} {s0 s1 : V} (R : Fin m ≃ Del s0 s1) (s2 s3 : V) : Prop :=
  ∀ i, (((R i : V) = s2 ↔ (i : ℕ) = 0) ∧ ((R i : V) = s3 ↔ (i : ℕ) = 1))

lemma two_le_symm {m : ℕ} {s0 s1 : V} {Q : Fin (m + 2) ≃ V} (h0 : (Q.symm s0 : ℕ) = 0)
    (h1 : (Q.symm s1 : ℕ) = 1) {w : V} (hw : w ≠ s0 ∧ w ≠ s1) : 2 ≤ (Q.symm w : ℕ) := by
  have a0 : (Q.symm w : ℕ) ≠ 0 := fun h => hw.1 (Q.symm.injective (Fin.ext (h.trans h0.symm)))
  have a1 : (Q.symm w : ℕ) ≠ 1 := fun h => hw.2 (Q.symm.injective (Fin.ext (h.trans h1.symm)))
  omega

/-- Remove the first two entries of a sequence that begins `s0 s1`. -/
def dropTwo {m : ℕ} {s0 s1 : V} (Q : Fin (m + 2) ≃ V) (h0 : (Q.symm s0 : ℕ) = 0)
    (h1 : (Q.symm s1 : ℕ) = 1) : Fin m ≃ Del s0 s1 where
  toFun i := ⟨Q ⟨i + 2, by omega⟩, by
    show _ ≠ s0 ∧ _ ≠ s1
    rw [Ne, Ne, apply_eq_iff h0, apply_eq_iff h1]
    simp⟩
  invFun w := ⟨(Q.symm w.1 : ℕ) - 2, by
    have := (Q.symm w.1).isLt
    have := two_le_symm h0 h1 w.2
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    have h2 := two_le_symm h0 h1 hw
    apply Subtype.ext
    show Q ⟨(Q.symm w : ℕ) - 2 + 2, _⟩ = w
    conv_rhs => rw [← Q.apply_symm_apply w]
    congr 1
    apply Fin.ext
    simp only
    omega

@[simp] lemma dropTwo_apply {m : ℕ} {s0 s1 : V} (Q : Fin (m + 2) ≃ V)
    (h0 : (Q.symm s0 : ℕ) = 0) (h1 : (Q.symm s1 : ℕ) = 1) (i : Fin m) :
    (dropTwo Q h0 h1 i : V) = Q ⟨i + 2, by omega⟩ := rfl

/-- `s0 s1` followed by the entries of `R`. -/
def addTwoFun {m : ℕ} (s0 s1 : V) (R : Fin m ≃ Del s0 s1) (i : Fin (m + 2)) : V :=
  if h : (i : ℕ) < 2 then (if (i : ℕ) = 0 then s0 else s1) else (R ⟨i - 2, by omega⟩ : V)

/-- The inverse of `addTwoFun`. -/
def addTwoInv {m : ℕ} (s0 s1 : V) (R : Fin m ≃ Del s0 s1) (v : V) : Fin (m + 2) :=
  if h : v = s0 then ⟨0, by omega⟩ else if h' : v = s1 then ⟨1, by omega⟩
    else ⟨(R.symm ⟨v, show v ≠ s0 ∧ v ≠ s1 from ⟨h, h'⟩⟩ : ℕ) + 2,
      Nat.add_lt_add_right (R.symm _).isLt 2⟩

lemma addTwoFun_zero {m : ℕ} {s0 s1 : V} (R : Fin m ≃ Del s0 s1) (i : Fin (m + 2))
    (h : (i : ℕ) = 0) : addTwoFun s0 s1 R i = s0 := by
  unfold addTwoFun; rw [dite_eq_left (by omega), ite_eq_left h]

lemma addTwoFun_one {m : ℕ} {s0 s1 : V} (R : Fin m ≃ Del s0 s1) (i : Fin (m + 2))
    (h : (i : ℕ) = 1) : addTwoFun s0 s1 R i = s1 := by
  unfold addTwoFun; rw [dite_eq_left (by omega), ite_eq_right (by omega)]

lemma addTwoFun_R {m : ℕ} {s0 s1 : V} (R : Fin m ≃ Del s0 s1) (i : Fin (m + 2)) (j : Fin m)
    (h : (i : ℕ) = j + 2) : addTwoFun s0 s1 R i = (R j : V) := by
  unfold addTwoFun
  rw [dite_eq_right (by omega)]
  congr 2
  apply Fin.ext
  simp only
  omega

/-- Put `s0 s1` in front of a sequence of the vertices of `G - s0 - s1`. -/
def addTwo {m : ℕ} {s0 s1 : V} (h01 : s0 ≠ s1) (R : Fin m ≃ Del s0 s1) : Fin (m + 2) ≃ V where
  toFun := addTwoFun s0 s1 R
  invFun := addTwoInv s0 s1 R
  left_inv i := by
    obtain ⟨k, hk⟩ := i
    rcases k with _ | _ | k
    · rw [addTwoFun_zero R _ rfl]
      unfold addTwoInv; rw [dite_eq_left rfl]
    · rw [addTwoFun_one R _ rfl]
      unfold addTwoInv; rw [dite_eq_right h01.symm, dite_eq_left rfl]
    · rw [addTwoFun_R R _ ⟨k, by omega⟩ rfl]
      have hv : (R ⟨k, by omega⟩ : V) ≠ s0 ∧ (R ⟨k, by omega⟩ : V) ≠ s1 := (R ⟨k, by omega⟩).2
      unfold addTwoInv
      rw [dite_eq_right hv.1, dite_eq_right hv.2]
      apply Fin.ext
      simp
  right_inv v := by
    by_cases h : v = s0
    · subst h
      unfold addTwoInv; rw [dite_eq_left rfl]
      exact addTwoFun_zero R _ rfl
    · by_cases h' : v = s1
      · subst h'
        unfold addTwoInv; rw [dite_eq_right h, dite_eq_left rfl]
        exact addTwoFun_one R _ rfl
      · unfold addTwoInv
        rw [dite_eq_right h, dite_eq_right h']
        rw [addTwoFun_R R _ (R.symm ⟨v, show v ≠ s0 ∧ v ≠ s1 from ⟨h, h'⟩⟩) rfl]
        simp

lemma addTwo_zero {m : ℕ} {s0 s1 : V} (h01 : s0 ≠ s1) (R : Fin m ≃ Del s0 s1)
    (i : Fin (m + 2)) (h : (i : ℕ) = 0) : addTwo h01 R i = s0 := addTwoFun_zero R i h

lemma addTwo_one {m : ℕ} {s0 s1 : V} (h01 : s0 ≠ s1) (R : Fin m ≃ Del s0 s1)
    (i : Fin (m + 2)) (h : (i : ℕ) = 1) : addTwo h01 R i = s1 := addTwoFun_one R i h

lemma addTwo_R {m : ℕ} {s0 s1 : V} (h01 : s0 ≠ s1) (R : Fin m ≃ Del s0 s1)
    (i : Fin (m + 2)) (j : Fin m) (h : (i : ℕ) = j + 2) : addTwo h01 R i = (R j : V) :=
  addTwoFun_R R i j h

/-- The Hamiltonian paths that begin `s0 s1 s2 s3` and end at a neighbour of `s2` are the
Hamiltonian cycles of `G - s0 - s1` written from `s2` towards `s3`. -/
lemma card_drop {m : ℕ} (hm : 2 ≤ m) {s0 s1 s2 s3 : V} (h01 : G.Adj s0 s1) (h12 : G.Adj s1 s2) :
    Nat.card {Q : Fin (m + 2) ≃ V // (IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3) ∧
        G.Adj (Q ⟨m + 1, by omega⟩) s2} =
      Nat.card {R : Fin m ≃ Del s0 s1 // Cyc (G.induce (Del s0 s1)) R ∧ Start R s2 s3} := by
  have h01' : s0 ≠ s1 := G.ne_of_adj h01
  apply Nat.card_congr
  refine
    { toFun := fun Q => ⟨dropTwo Q.1 Q.2.1.2.1 Q.2.1.2.2.1, ?_, ?_⟩
      invFun := fun R => ⟨addTwo h01' R.1, ⟨?_, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- the cycle of `G - s0 - s1`
    obtain ⟨Q, ⟨hQ, h0, h1, h2, h3⟩, hlast⟩ := Q
    intro i
    simp only [SimpleGraph.induce_adj, dropTwo_apply]
    by_cases hi : (i : ℕ) + 1 = m
    · have e : finRotate m i = ⟨0, by omega⟩ := Fin.ext (by rw [finRotate_val, ite_eq_left hi])
      rw [e]
      have e1 : Q ⟨(i : ℕ) + 2, by omega⟩ = Q ⟨m + 1, by omega⟩ := by
        congr 1; exact Fin.ext (by simp; omega)
      rw [e1, apply_of_symm h2]
      exact hlast
    · apply hQ
      simp only
      rw [finRotate_val, ite_eq_right hi]
  · -- the start
    obtain ⟨Q, ⟨hQ, h0, h1, h2, h3⟩, hlast⟩ := Q
    intro i
    simp only [dropTwo_apply, apply_eq_iff h2, apply_eq_iff h3]
    omega
  · -- the path
    obtain ⟨R, hR, hS⟩ := R
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only at hab
    subst hab
    rcases a with _ | _ | a
    · rw [addTwo_zero _ _ _ rfl, addTwo_one _ _ _ rfl]
      exact h01
    · rw [addTwo_one _ _ _ rfl, addTwo_R _ _ _ ⟨0, by omega⟩ rfl, ((hS _).1).2 rfl]
      exact h12
    · rw [addTwo_R _ _ _ ⟨a, by omega⟩ rfl, addTwo_R _ _ _ ⟨a + 1, by omega⟩ rfl]
      have := hR ⟨a, by omega⟩
      have e : finRotate m ⟨a, by omega⟩ = ⟨a + 1, by omega⟩ :=
        Fin.ext (by rw [finRotate_val, ite_eq_right (by simp only; omega)])
      rw [e] at this
      exact this
  · -- the prefix
    obtain ⟨R, hR, hS⟩ := R
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [symm_val_iff _ _ 0 (by omega)]; exact addTwo_zero _ _ _ rfl
    · rw [symm_val_iff _ _ 1 (by omega)]; exact addTwo_one _ _ _ rfl
    · rw [symm_val_iff _ _ 2 (by omega), addTwo_R _ _ _ ⟨0, by omega⟩ rfl]
      exact ((hS _).1).2 rfl
    · rw [symm_val_iff _ _ 3 (by omega), addTwo_R _ _ _ ⟨1, by omega⟩ rfl]
      exact ((hS _).2).2 rfl
  · -- the last entry is a neighbour of `s2`
    obtain ⟨R, hR, hS⟩ := R
    rw [addTwo_R _ _ _ ⟨m - 1, by omega⟩ (by simp only; omega)]
    have := hR ⟨m - 1, by omega⟩
    have e : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by rw [finRotate_val, ite_eq_left (by simp only; omega)])
    rw [e] at this
    have h' : G.Adj (R ⟨m - 1, by omega⟩ : V) (R ⟨0, by omega⟩ : V) := this
    rw [((hS ⟨0, by omega⟩).1).2 rfl] at h'
    exact h'
  · rintro ⟨Q, ⟨hQ, h0, h1, h2, h3⟩, hlast⟩
    apply Subtype.ext
    ext ⟨k, hk⟩
    simp only
    rcases k with _ | _ | k
    · rw [addTwo_zero _ _ _ rfl, apply_of_symm h0]
    · rw [addTwo_one _ _ _ rfl, apply_of_symm h1]
    · rw [addTwo_R _ _ _ ⟨k, by omega⟩ rfl, dropTwo_apply]
  · rintro ⟨R, hR, hS⟩
    apply Subtype.ext
    ext i
    simp only [dropTwo_apply]
    rw [addTwo_R _ _ _ i rfl]

lemma card_colour_darts (hcub : ∀ v, G.degree v = 3) (C : G.Coloring (Fin 2)) (c : Fin 2) :
    #{d : G.Dart | C d.fst = c} = 3 * #{v | C v = c} := by
  rw [card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst) (t := {v | C v = c})
    (fun d hd => by simpa using hd)]
  rw [Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv
  rw [Finset.filter_filter, ← hcub v, ← G.dart_fst_fiber_card_eq_degree v]
  congr 1
  apply Finset.filter_congr
  intro d _
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ hv, h⟩

/-- A cubic bipartite graph has an even number of vertices, at least six. -/
lemma card_even (hcub : ∀ v, G.degree v = 3) (C : G.Coloring (Fin 2)) (s : V) :
    Fintype.card V % 2 = 0 ∧ 6 ≤ Fintype.card V := by
  have hswap : #{d : G.Dart | C d.fst = 0} = #{d : G.Dart | C d.fst = 1} := by
    refine Finset.card_bij' (fun d _ => d.symm) (fun d _ => d.symm) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd ⊢
      have h1 := C.valid d.adj
      have := (C d.snd).isLt
      have : (C d.fst : ℕ) ≠ C d.snd := fun h => h1 (Fin.ext h)
      show C d.snd = 1
      apply Fin.ext
      rw [hd] at this
      simp at this ⊢
      omega
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd ⊢
      have h1 := C.valid d.adj
      have := (C d.snd).isLt
      have : (C d.fst : ℕ) ≠ C d.snd := fun h => h1 (Fin.ext h)
      show C d.snd = 0
      apply Fin.ext
      rw [hd] at this
      simp at this ⊢
      omega
    · intro d _; exact SimpleGraph.Dart.symm_symm d
    · intro d _; exact SimpleGraph.Dart.symm_symm d
  rw [card_colour_darts hcub, card_colour_darts hcub] at hswap
  have htot : #{v | C v = 0} + #{v | C v = 1} = Fintype.card V := by
    rw [← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := univ) (fun v => C v = 0)]
    congr 2
    ext v
    simp only [mem_filter, mem_univ, true_and]
    have := (C v).isLt
    constructor
    · intro h h'; rw [h'] at h; exact absurd h (by decide)
    · intro h; apply Fin.ext; have : (C v : ℕ) ≠ 0 := fun h' => h (Fin.ext h'); simp; omega
  -- at least three vertices in the class opposite to `s`
  have h3 : 3 ≤ #{v | C v ≠ C s} := by
    rw [← hcub s, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    simp only [mem_filter, mem_univ, true_and]
    exact (C.valid hv).symm
  have hcases : #{v | C v ≠ C s} = #{v | C v = 0} ∨ #{v | C v ≠ C s} = #{v | C v = 1} := by
    have := (C s).isLt
    by_cases hs : (C s : ℕ) = 0
    · right
      congr 1
      apply Finset.filter_congr
      intro v _
      have := (C v).isLt
      constructor
      · intro h; apply Fin.ext
        have : (C v : ℕ) ≠ C s := fun h' => h (Fin.ext h')
        simp; omega
      · intro h h'; rw [← h', h] at hs; exact absurd hs (by decide)
    · left
      congr 1
      apply Finset.filter_congr
      intro v _
      have := (C v).isLt
      constructor
      · intro h; apply Fin.ext
        have : (C v : ℕ) ≠ C s := fun h' => h (Fin.ext h')
        simp; omega
      · intro h h'; rw [← h', h] at hs; exact hs rfl
  omega

/-- The number of directed Hamiltonian cycles of `G` that pass `s0 s1 s2 s3` in this order,
each written once, from `s0`. -/
noncomputable def hcount (G : SimpleGraph V) (s0 s1 s2 s3 : V) : ℕ :=
  Nat.card {Q : Fin (Fintype.card V) ≃ V // Cyc G Q ∧ Pre Q s0 s1 s2 s3}

/-- The number of Hamiltonian cycles of `G - s0 - s1` that contain the edge `s2 s3`, each
written once, from `s2` towards `s3`. When `s2` has degree two in `G - s0 - s1`, this is the
number of Hamiltonian cycles of `G - s0 - s1`. -/
noncomputable def hdel (G : SimpleGraph V) (s0 s1 s2 s3 : V) : ℕ :=
  Nat.card {R : Fin (Fintype.card (Del s0 s1)) ≃ Del s0 s1 //
    Cyc (G.induce (Del s0 s1)) R ∧ Start R s2 s3}

lemma card_del (s0 s1 : V) (h01 : s0 ≠ s1) :
    Fintype.card (Del s0 s1) + 2 = Fintype.card V := by
  rw [Fintype.card_subtype]
  have : #{v | v ∈ Del s0 s1} = #((univ.erase s0).erase s1) := by
    congr 1
    ext v
    simp [and_comm]
  rw [this, card_erase_of_mem (by simp [h01.symm]), card_erase_of_mem (mem_univ _),
    Finset.card_univ]
  have : 2 ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (t := univ) (s := {s0, s1}) (by simp) |>.trans' (by
      rw [card_pair h01])
  omega

/-- **Lemma R4 (prefix lemma).** In a cubic bipartite graph, the number of Hamiltonian cycles
through a three-edge path `s0 s1 s2 s3` has the parity of the number of Hamiltonian cycles of
`G - s0 - s1`. -/
theorem prefix_lemma (hcub : ∀ v, G.degree v = 3) (hbip : G.Colorable 2) {s0 s1 s2 s3 : V}
    (h01 : G.Adj s0 s1) (h12 : G.Adj s1 s2) :
    hcount G s0 s1 s2 s3 ≡ hdel G s0 s1 s2 s3 [MOD 2] := by
  obtain ⟨C⟩ := hbip
  obtain ⟨hev, h6⟩ := card_even hcub C s0
  have hW := card_del s0 s1 (G.ne_of_adj h01)
  unfold hcount hdel
  suffices key : ∀ m n, n = m + 2 → n % 2 = 0 → 6 ≤ n →
      Nat.card {Q : Fin n ≃ V // Cyc G Q ∧ Pre Q s0 s1 s2 s3} ≡
        Nat.card {R : Fin m ≃ Del s0 s1 // Cyc (G.induce (Del s0 s1)) R ∧ Start R s2 s3}
          [MOD 2] from
    key _ _ hW.symm hev h6
  intro m n hmn hev h6
  subst hmn
  have hL : ((⟨m + 1, by omega⟩ : Fin (m + 2)) : ℕ) + 1 = m + 2 := rfl
  have e1 : Nat.card {Q : Fin (m + 2) ≃ V // Cyc G Q ∧ Pre Q s0 s1 s2 s3} =
      Nat.card {Q : Fin (m + 2) ≃ V // (IsPathSeq G Q ∧ Pre Q s0 s1 s2 s3) ∧
        G.Adj (Q ⟨m + 1, by omega⟩) s0} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro Q
    rw [cyc_iff_path Q hL (by omega)]
    constructor
    · rintro ⟨⟨hp, hw⟩, hP⟩
      rw [apply_of_symm hP.1] at hw
      exact ⟨⟨hp, hP⟩, hw⟩
    · rintro ⟨⟨hp, hP⟩, hw⟩
      rw [← apply_of_symm hP.1 (by omega)] at hw
      exact ⟨⟨hp, hw⟩, hP⟩
  rw [e1, ← card_drop (by omega) h01 h12]
  obtain ⟨r, hr⟩ := core hcub C h6 hev hL s0 s1 s2 s3
  unfold Nat.ModEq
  omega

end Lemma1

section Theorem2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `a b c d` is a path with three edges. -/
def IsThreePath (G : SimpleGraph V) (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ a ≠ c ∧ b ≠ d

lemma IsThreePath.rev {a b c d : V} (h : IsThreePath G a b c d) : IsThreePath G d c b a :=
  ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm, h.2.2.2.2.symm, h.2.2.2.1.symm⟩

lemma fin2_eq {x y z : Fin 2} (h1 : x ≠ y) (h2 : y ≠ z) : x = z := by
  have := x.isLt; have := y.isLt; have := z.isLt
  have h1' : (x : ℕ) ≠ y := fun h => h1 (Fin.ext h)
  have h2' : (y : ℕ) ≠ z := fun h => h2 (Fin.ext h)
  exact Fin.ext (by omega)

/-- Two vertices at distance two are not adjacent. -/
lemma not_adj_of_two (C : G.Coloring (Fin 2)) {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) :
    ¬ G.Adj a c := fun h => C.valid h (fin2_eq (C.valid h1) (C.valid h2))

lemma exists_other (hcub : ∀ v, G.degree v = 3) (w x y : V) :
    ∃ z, G.Adj w z ∧ z ≠ x ∧ z ≠ y := by
  have h : 1 ≤ #(((G.neighborFinset w).erase x).erase y) := by
    have h1 := Finset.pred_card_le_card_erase (s := (G.neighborFinset w).erase x) (a := y)
    have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
    rw [G.card_neighborFinset_eq_degree, hcub] at h2
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.1 h
  simp only [mem_erase, SimpleGraph.mem_neighborFinset] at hz
  exact ⟨z, hz.2.2, hz.2.1, hz.1⟩

lemma nbrs_three (hcub : ∀ v, G.degree v = 3) {w x y z : V} (hx : G.Adj w x) (hy : G.Adj w y)
    (hz : G.Adj w z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ t, G.Adj w t → t = x ∨ t = y ∨ t = z := by
  have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset w := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [G.card_neighborFinset_eq_degree, hcub, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_pair hyz])
  intro t ht
  rw [← SimpleGraph.mem_neighborFinset, ← heq] at ht
  simpa using ht

lemma start_iff {k : ℕ} (hk : 1 ≤ k) {s0 s1 s2 s3 : V} (R : Fin (k + 1) ≃ Del s0 s1)
    (h2 : s2 ∈ Del s0 s1) (h3 : s3 ∈ Del s0 s1) :
    Start R s2 s3 ↔ R.symm ⟨s2, h2⟩ = 0 ∧ R.symm ⟨s3, h3⟩ = 1 := by
  have v1 : ((1 : Fin (k + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have key : ∀ (i : Fin (k + 1)) (v : V) (hv : v ∈ Del s0 s1),
      ((R i : V) = v ↔ i = R.symm ⟨v, hv⟩) := by
    intro i v hv
    rw [Equiv.eq_symm_apply, Subtype.ext_iff]
  constructor
  · intro h
    constructor
    · exact Fin.ext (((h _).1).1 (by simp))
    · exact Fin.ext ((((h _).2).1 (by simp)).trans v1.symm)
  · rintro ⟨e2, e3⟩ i
    rw [key i s2 h2, key i s3 h3, e2, e3, Fin.ext_iff, Fin.ext_iff, v1]
    simp

/-- The count `hdel G u v s2 s3` depends only on the edge `u v`: it is the number of
Hamiltonian cycles of `G - u - v`. -/
lemma hdel_eq (hcub : ∀ v, G.degree v = 3) (C : G.Coloring (Fin 2)) {u v a b c d : V}
    (hs : IsThreePath G u v a b) (ht : IsThreePath G u v c d) :
    hdel G u v a b = hdel G u v c d := by
  obtain ⟨huv, hva, hab, hua, hvb⟩ := hs
  obtain ⟨-, hvc, hcd, huc, hvd⟩ := ht
  have hm := card_del u v (G.ne_of_adj huv)
  have h6 := (card_even hcub C u).2
  have hDa : a ∈ Del u v := ⟨hua.symm, G.ne_of_adj hva |>.symm⟩
  have hDb : b ∈ Del u v := ⟨fun h => not_adj_of_two C huv hva (h ▸ hab.symm), hvb.symm⟩
  have hDc : c ∈ Del u v := ⟨huc.symm, G.ne_of_adj hvc |>.symm⟩
  have hDd : d ∈ Del u v := ⟨fun h => not_adj_of_two C huv hvc (h ▸ hcd.symm), hvd.symm⟩
  -- the two other neighbours of `a` and of `c` in `G - u - v`
  have two_nbrs : ∀ {x y : V}, G.Adj v x → G.Adj x y → u ≠ x → v ≠ y → (hx : x ∈ Del u v) →
      (hy : y ∈ Del u v) → ∃ z, ∃ hz : z ∈ Del u v, (⟨y, hy⟩ : Del u v) ≠ ⟨z, hz⟩ ∧
        ∀ t : Del u v, (G.induce (Del u v)).Adj ⟨x, hx⟩ t ↔ t = ⟨y, hy⟩ ∨ t = ⟨z, hz⟩ := by
    intro x y hvx hxy hux hvy hx hy
    obtain ⟨z, hxz, hzv, hzy⟩ := exists_other hcub x v y
    have hz : z ∈ Del u v := ⟨fun h => not_adj_of_two C huv hvx (h ▸ hxz.symm), hzv⟩
    refine ⟨z, hz, fun h => hzy (congrArg Subtype.val h).symm, ?_⟩
    rintro ⟨t, htD⟩
    simp only [SimpleGraph.induce_adj, Subtype.mk.injEq]
    constructor
    · intro ht
      rcases nbrs_three hcub hvx.symm hxy hxz hvy (Ne.symm hzv) hzy.symm t ht with h | h | h
      · exact absurd h htD.2
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact hxy
      · exact hxz
  obtain ⟨z, hz, hbz, hza⟩ := two_nbrs hva hab hua hvb hDa hDb
  obtain ⟨z', hz', hdz', hzc⟩ := two_nbrs hvc hcd huc hvd hDc hDd
  unfold hdel
  suffices key : ∀ m, m + 2 = Fintype.card V →
      Nat.card {R : Fin m ≃ Del u v // Cyc (G.induce (Del u v)) R ∧ Start R a b} =
        Nat.card {R : Fin m ≃ Del u v // Cyc (G.induce (Del u v)) R ∧ Start R c d} from
    key _ hm
  intro m hm'
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : ∀ x y (hx : x ∈ Del u v) (hy : y ∈ Del u v),
      Nat.card {R : Fin (k + 1) ≃ Del u v // Cyc (G.induce (Del u v)) R ∧ Start R x y} =
      Nat.card {R : Fin (k + 1) ≃ Del u v // Cyc (G.induce (Del u v)) R ∧
        R.symm ⟨x, hx⟩ = 0 ∧ R.symm ⟨y, hy⟩ = 1} := by
    intro x y hx hy
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro R
    rw [start_iff (by omega) R hx hy]
  rw [e a b hDa hDb, e c d hDc hDd]
  have e1 := card_cyc_start_two (G.induce (Del u v)) (k := k) (by omega) hza hbz
  have e2 := card_cyc_start_two (G.induce (Del u v)) (k := k) (by omega) hzc hdz'
  have e3 := card_cyc_start (G.induce (Del u v)) k ⟨a, hDa⟩ ⟨c, hDc⟩
  omega

/-- Three-edge paths with the same first edge lie on Hamiltonian cycle counts of equal parity. -/
lemma same_start (hcub : ∀ v, G.degree v = 3) (hbip : G.Colorable 2) {u v a b c d : V}
    (hs : IsThreePath G u v a b) (ht : IsThreePath G u v c d) :
    hcount G u v a b ≡ hcount G u v c d [MOD 2] := by
  obtain ⟨C⟩ := hbip
  have h1 := prefix_lemma (s3 := b) hcub ⟨C⟩ hs.1 hs.2.1
  have h2 := prefix_lemma (s3 := d) hcub ⟨C⟩ ht.1 ht.2.1
  rw [hdel_eq hcub C hs ht] at h1
  exact h1.trans h2.symm

lemma pre_rev {k : ℕ} (hk : 3 ≤ k) {s0 s1 s2 s3 : V} {Q : Fin (k + 1) ≃ V}
    (h : Pre Q s0 s1 s2 s3) :
    Pre ((Equiv.subLeft (⟨3, by omega⟩ : Fin (k + 1))).trans Q) s3 s2 s1 s0 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have key : ∀ v (j : ℕ), (Q.symm v : ℕ) = j → j ≤ 3 →
      ((((Equiv.subLeft (⟨3, by omega⟩ : Fin (k + 1))).trans Q).symm v : Fin (k + 1)) : ℕ) =
        3 - j := by
    intro v j hj hj3
    have e : ((Equiv.subLeft (⟨3, by omega⟩ : Fin (k + 1))).trans Q).symm v =
        ⟨3 - j, by omega⟩ := by
      rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.subLeft_apply]
      have : (⟨3, by omega⟩ - ⟨3 - j, by omega⟩ : Fin (k + 1)) = Q.symm v := by
        apply Fin.ext
        rw [Fin.sub_val_of_le (by rw [Fin.le_def]; simp only; omega), hj]
        simp only
        omega
      rw [this, Equiv.apply_symm_apply]
    rw [e]
  exact ⟨key _ _ h3 le_rfl, key _ _ h2 (by omega), key _ _ h1 (by omega), key _ _ h0 (by omega)⟩

/-- Reading a Hamiltonian cycle backwards. -/
lemma hcount_rev (hcub : ∀ v, G.degree v = 3) (hbip : G.Colorable 2) (s0 s1 s2 s3 : V) :
    hcount G s0 s1 s2 s3 = hcount G s3 s2 s1 s0 := by
  obtain ⟨C⟩ := hbip
  have h6 := (card_even hcub C s0).2
  unfold hcount
  suffices key : ∀ k, 3 ≤ k → ∀ a b c d : V,
      Nat.card {Q : Fin (k + 1) ≃ V // Cyc G Q ∧ Pre Q a b c d} ≤
        Nat.card {Q : Fin (k + 1) ≃ V // Cyc G Q ∧ Pre Q d c b a} by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hk]
    exact le_antisymm (key k (by omega) _ _ _ _) (key k (by omega) _ _ _ _)
  intro k hk a b c d
  apply Nat.card_le_card_of_injective
    (fun Q => ⟨(Equiv.subLeft (⟨3, by omega⟩ : Fin (k + 1))).trans Q.1,
      cyc_subLeft Q.2.1 _, pre_rev hk Q.2.2⟩)
  rintro ⟨Q, hQ⟩ ⟨Q', hQ'⟩ h
  simp only [Subtype.mk.injEq] at h
  apply Subtype.ext
  ext i
  have := congrArg (fun f : Fin (k + 1) ≃ V => f (⟨3, by omega⟩ - i)) h
  simpa using this

/-- Three-edge paths with the same second vertex. -/
lemma same_second (hcub : ∀ v, G.degree v = 3) (hbip : G.Colorable 2) {a w c e b c' e' : V}
    (hs : IsThreePath G a w c e) (ht : IsThreePath G b w c' e') :
    hcount G a w c e ≡ hcount G b w c' e' [MOD 2] := by
  by_cases hab : a = b
  · subst hab
    exact same_start hcub hbip hs ht
  obtain ⟨C⟩ := hbip
  obtain ⟨c0, hwc0, hc0a, hc0b⟩ := exists_other hcub w a b
  obtain ⟨e0, hc0e0, he0w, -⟩ := exists_other hcub c0 w w
  have hwa := hs.1.symm
  have hwb := ht.1.symm
  -- `e0 c0 w a` and `e0 c0 w b`
  have P1 : IsThreePath G e0 c0 w a :=
    ⟨hc0e0.symm, hwc0.symm, hwa, he0w, hc0a⟩
  have P2 : IsThreePath G e0 c0 w b :=
    ⟨hc0e0.symm, hwc0.symm, hwb, he0w, hc0b⟩
  have h12 := same_start hcub ⟨C⟩ P1 P2
  rw [hcount_rev hcub ⟨C⟩, hcount_rev hcub ⟨C⟩ e0] at h12
  have hA := same_start hcub ⟨C⟩ hs P1.rev
  have hB := same_start hcub ⟨C⟩ ht P2.rev
  exact hA.trans (h12.trans hB.symm)

/-- **Theorem R1.** In a connected cubic bipartite graph, all three-edge paths lie on numbers of
Hamiltonian cycles of the same parity. -/
theorem three_path_parity (hcub : ∀ v, G.degree v = 3) (hbip : G.Colorable 2)
    (hconn : G.Connected) {s0 s1 s2 s3 t0 t1 t2 t3 : V} (hs : IsThreePath G s0 s1 s2 s3)
    (ht : IsThreePath G t0 t1 t2 t3) :
    hcount G s0 s1 s2 s3 ≡ hcount G t0 t1 t2 t3 [MOD 2] := by
  obtain ⟨C⟩ := hbip
  suffices key : ∀ {w w' : V} (p : G.Walk w w') {a c e b c' e' : V},
      IsThreePath G a w c e → IsThreePath G b w' c' e' →
      hcount G a w c e ≡ hcount G b w' c' e' [MOD 2] from
    key (hconn.preconnected s1 t1).some hs ht
  intro w w' p
  induction p with
  | nil => exact fun hs ht => same_second hcub ⟨C⟩ hs ht
  | @cons w x w' hwx p ih =>
    intro a c e b c' e' hs ht
    obtain ⟨p0, hwp0, hp0x, -⟩ := exists_other hcub w x x
    obtain ⟨p3, hxp3, hp3w, -⟩ := exists_other hcub x w w
    have P : IsThreePath G p0 w x p3 := ⟨hwp0.symm, hwx, hxp3, hp0x, hp3w.symm⟩
    have h1 := same_second hcub ⟨C⟩ hs P
    rw [hcount_rev hcub ⟨C⟩ p0 w x p3] at h1
    exact h1.trans (ih P.rev ht)

/-- **Theorem R1, part 1.** The number of Hamiltonian cycles of `G - u - v` has the same parity
for all edges `u v` (each edge written as the first edge of a three-edge path). -/
theorem del_parity (hcub : ∀ v, G.degree v = 3) (hbip : G.Colorable 2) (hconn : G.Connected)
    {s0 s1 s2 s3 t0 t1 t2 t3 : V} (hs : IsThreePath G s0 s1 s2 s3)
    (ht : IsThreePath G t0 t1 t2 t3) :
    hdel G s0 s1 s2 s3 ≡ hdel G t0 t1 t2 t3 [MOD 2] :=
  (prefix_lemma hcub hbip hs.1 hs.2.1).symm.trans
    ((three_path_parity hcub hbip hconn hs ht).trans (prefix_lemma hcub hbip ht.1 ht.2.1))

end Theorem2

end Research.Projects.HamiltonianCyclesMod4.PathParity

end
