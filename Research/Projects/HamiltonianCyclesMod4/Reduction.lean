/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.CubicBip

/-!
# The reduction at an edge and Theorem R3

For an edge `uv` of a cubic bipartite graph, with `y1, y2` the other neighbours of `u` and
`x1, x2` the other neighbours of `v`, the Hamiltonian cycles of `G` are counted inside
`W = G − u − v` (Lemma R10). The two reductions `G1 = W + x1y1 + x2y2` and
`G2 = W + x1y2 + x2y1` are multigraphs in `results.md`; here their numbers of Hamiltonian cycles
are the expressions `Mred`, which are equal to `hc` of the reduced graph when no new edge is
parallel to an old one.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B A D : Finset V} {col : V → Bool}
  {a b c d r u v w x y z t p q x1 x2 y1 y2 : V}

lemma modEq_of_even {m n : ℕ} (h1 : Even m) (h2 : Even n) : m ≡ n [MOD 2] := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨j, hj⟩ := h2
  unfold Nat.ModEq
  omega

lemma card_three_of_one {N : Finset V} (h : N.card = 3) (ha : a ∈ N) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ N = {a, b, c} := by
  have h1 : (N.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, hbc, hN⟩ := Finset.card_eq_two.1 h1
  have hb : b ∈ N.erase a := by rw [hN]; simp
  have hc : c ∈ N.erase a := by rw [hN]; simp
  refine ⟨b, c, (Finset.ne_of_mem_erase hb).symm, (Finset.ne_of_mem_erase hc).symm, hbc, ?_⟩
  rw [← Finset.insert_erase ha, hN]

/-! ### The number of Hamiltonian cycles, counted at an edge -/

/-- The first half of Lemma R10: a Hamiltonian cycle through `uv` is a Hamiltonian path of
`W` from some `x_i` to some `y_j`; one that avoids `uv` is a pair of paths that cover `W`. -/
lemma hc_edge (hAB : A ⊆ B) (hu : nb H B u = {v, y1, y2}) (hv : nb H B v = {u, x1, x2})
    (huA : u ∈ A) (hvA : v ∈ A) (huv : u ≠ v) (hvy1 : v ≠ y1) (hvy2 : v ≠ y2) (hy12 : y1 ≠ y2)
    (hux1 : u ≠ x1) (hux2 : u ≠ x2) (hx12 : x1 ≠ x2) (hcard : 1 < (A.erase u).card) :
    hc H A = P H ((A.erase u).erase v) x1 y1 + P H ((A.erase u).erase v) x1 y2 +
      P H ((A.erase u).erase v) x2 y1 + P H ((A.erase u).erase v) x2 y2 +
      Cv H ((A.erase u).erase v) x1 y1 x2 y2 + Cv H ((A.erase u).erase v) x1 y2 x2 y1 := by
  have hAuB : A.erase u ⊆ B := (Finset.erase_subset _ _).trans hAB
  have hvAu : v ∈ A.erase u := Finset.mem_erase.2 ⟨Ne.symm huv, hvA⟩
  have huD : u ∉ (A.erase u).erase v := by simp
  have hP0 : ∀ e, P H ((A.erase u).erase v) u e = 0 := fun e => P_eq_zero_of_head huD
  have z1 : ∀ e f g, Cv H ((A.erase u).erase v) e u f g = 0 :=
    fun e f g => Cv_eq_zero_of_not_mem (Or.inr (Or.inl huD))
  have z2 : ∀ e f g, Cv H ((A.erase u).erase v) e f u g = 0 :=
    fun e f g => Cv_eq_zero_of_not_mem (Or.inr (Or.inr (Or.inl huD)))
  have z3 : ∀ e f g, Cv H ((A.erase u).erase v) e f f g = 0 :=
    fun e f g => Cv_eq_zero_of_eq (Or.inr (Or.inr (Or.inl rfl)))
  have a1 : ∀ e, v ≠ e → P H (A.erase u) v e =
      P H ((A.erase u).erase v) x1 e + P H ((A.erase u).erase v) x2 e := by
    intro e hne
    rw [P_cons (nb H B v) hvAu hne (nbT hAuB) nbT', hv, sum_three hux1 hux2 hx12, hP0, zero_add]
  have a2 : ∀ e, v ≠ e → P H (A.erase u) e v =
      P H ((A.erase u).erase v) x1 e + P H ((A.erase u).erase v) x2 e := by
    intro e hne
    rw [P_comm, a1 e hne]
  have s1 : ∀ e f, v ≠ e → v ≠ f → P H (A.erase u) e f =
      Cv H ((A.erase u).erase v) e x1 x2 f + Cv H ((A.erase u).erase v) e x2 x1 f := by
    intro e f h1 h2
    rw [P_split (nb H B v) hvAu h1 h2 (nbT hAuB) nbT', hv]
    simp only [sum_three hux1 hux2 hx12, z1, z2, z3, zero_add, add_zero]
  have c1 : Cv H ((A.erase u).erase v) y1 x1 x2 y2 = Cv H ((A.erase u).erase v) x1 y1 x2 y2 :=
    Cv_rev1 _ _ _ _ _ _
  have c2 : Cv H ((A.erase u).erase v) y1 x2 x1 y2 = Cv H ((A.erase u).erase v) x1 y2 x2 y1 := by
    rw [Cv_swap, Cv_rev2]
  have c3 : Cv H ((A.erase u).erase v) y2 x1 x2 y1 = Cv H ((A.erase u).erase v) x1 y2 x2 y1 :=
    Cv_rev1 _ _ _ _ _ _
  have c4 : Cv H ((A.erase u).erase v) y2 x2 x1 y1 = Cv H ((A.erase u).erase v) x1 y1 x2 y2 := by
    rw [Cv_swap, Cv_rev2]
  apply hc_of_two_mul huA
  rw [HCr_eq_sum (nb H B u) huA (nbT hAB) nbT', hu]
  simp only [sum_three hvy1 hvy2 hy12]
  rw [P_self' hcard, P_self' hcard, P_self' hcard, a1 y1 hvy1, a1 y2 hvy2, a2 y1 hvy1,
    a2 y2 hvy2, s1 y1 y2 hvy1 hvy2, s1 y2 y1 hvy2 hvy1, c1, c2, c3, c4]
  ring

/-- The number of Hamiltonian cycles of the reduction `W + x1y1 + x2y2`, as a multigraph,
counted inside `W`: the cycles of `W`, those through one new edge, and those through
both. -/
def Mred (H : SimpleGraph V) (D : Finset V) (x1 x2 y1 y2 : V) : ℕ :=
  hc H D + P H D x1 y1 + P H D x2 y2 + Cv H D x1 y2 x2 y1 + Cv H D x1 x2 y1 y2

lemma Mred_symm : Mred H D x2 x1 y2 y1 = Mred H D x1 x2 y1 y2 := by
  unfold Mred
  rw [Cv_swap H D x2 y1 x1 y2, Cv_rev1 H D x2 x1 y2 y1, Cv_rev2 H D x1 x2 y2 y1]
  ring

/-- If no new edge is parallel to an old one, `Mred` is the number of Hamiltonian cycles of
the reduced graph. -/
lemma Mred_simple (hx1 : x1 ∈ D) (hx2 : x2 ∈ D) (hx12 : x1 ≠ x2) (hx1y1 : x1 ≠ y1)
    (hx1y2 : x1 ≠ y2) (hx2y1 : x2 ≠ y1) (hx2y2 : x2 ≠ y2) (h11 : ¬ H.Adj x1 y1)
    (h22 : ¬ H.Adj x2 y2) :
    Mred H D x1 x2 y1 y2 = hc (addE (addE H x1 y1) x2 y2) D := by
  have n22 : ¬ (addE H x1 y1).Adj x2 y2 := by
    rw [addE_adj hx1y1]
    rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h22 h
    · exact hx12 h.symm
    · exact hx2y1 h
  have e1 : HCr (addE (addE H x1 y1) x2 y2) D x1 = HCr H D x1 + 2 * (P H D x1 y1 + P H D x2 y2 +
      Cv H D x1 y2 x2 y1 + Cv H D x1 x2 y1 y2) := by
    rw [HCr_rot hx1 hx2, HCr_addE hx2y2 n22 hx2 ⟨x1, hx1, hx12, hx1y2⟩, HCr_rot hx2 hx1,
      HCr_addE hx1y1 h11 hx1 ⟨x2, hx2, Ne.symm hx12, hx2y1⟩, P_addE hx1y1 h11,
      Cv_rev1 H D x2 x1 y1 y2, Cv_swap H D x2 y1 x1 y2]
    ring
  unfold Mred
  rw [hc_eq hx1, hc_eq hx1, e1]
  omega

/-- If the new edge `x1y1` is parallel to an old one, every Hamiltonian cycle of the
reduction uses exactly one of the two parallel edges. -/
lemma Mred_adj (hDB : D ⊆ B) (hN : nb H B x1 = {v, y1, z}) (hvD : v ∉ D) (hx1 : x1 ∈ D)
    (hvy1 : v ≠ y1) (hvz : v ≠ z) (hy1z : y1 ≠ z) (hx12 : x1 ≠ x2) (hx1y1 : x1 ≠ y1)
    (hx1y2 : x1 ≠ y2) (hcard : 1 < (D.erase x1).card) :
    Mred H D x1 x2 y1 y2 = 2 * (P H D x1 y1 + P H D x2 y2) := by
  obtain ⟨k1, k2, -⟩ := hc_two hDB hx1 hN hvD hvy1 hvz hy1z hcard
  have e1 : hc H D = P H D x1 y1 := by rw [k1, k2 hx1y1, P_comm]
  have hv' : v ∉ D.erase x1 := fun h => hvD (Finset.mem_of_mem_erase h)
  have z1 : ∀ e f g, Cv H (D.erase x1) e v f g = 0 :=
    fun e f g => Cv_eq_zero_of_not_mem (Or.inr (Or.inl hv'))
  have z2 : ∀ e f g, Cv H (D.erase x1) e f v g = 0 :=
    fun e f g => Cv_eq_zero_of_not_mem (Or.inr (Or.inr (Or.inl hv')))
  have z3 : ∀ e f g, Cv H (D.erase x1) e f f g = 0 :=
    fun e f g => Cv_eq_zero_of_eq (Or.inr (Or.inr (Or.inl rfl)))
  have e2 : P H D x2 y2 =
      Cv H (D.erase x1) x2 y1 z y2 + Cv H (D.erase x1) x2 z y1 y2 := by
    rw [P_split (nb H B x1) hx1 hx12 hx1y2 (nbT hDB) nbT', hN]
    simp only [sum_three hvy1 hvz hy1z, z1, z2, z3, zero_add, add_zero]
  have e3 : Cv H D x1 y2 x2 y1 = Cv H (D.erase x1) x2 y1 z y2 := by
    rw [Cv_cons (nb H B x1) hx1 hx1y2 (nbT hDB) nbT', hN, sum_three hvy1 hvz hy1z,
      Cv_eq_zero_of_not_mem (Or.inl hv'), Cv_eq_zero_of_eq (Or.inr (Or.inl rfl)), zero_add,
      zero_add, Cv_swap]
  have e4 : Cv H D x1 x2 y1 y2 = Cv H (D.erase x1) x2 z y1 y2 := by
    rw [Cv_cons (nb H B x1) hx1 hx12 (nbT hDB) nbT', hN, sum_three hvy1 hvz hy1z,
      Cv_eq_zero_of_not_mem (Or.inl hv'), Cv_eq_zero_of_eq (Or.inl rfl), zero_add,
      zero_add, Cv_rev1]
  unfold Mred
  rw [e1, e3, e4]
  omega

/-! ### The configuration at an edge -/

/-- The edge `uv` with the other neighbours `y1, y2` of `u` and `x1, x2` of `v`. -/
structure Cfg (H : SimpleGraph V) (B : Finset V) (u v x1 x2 y1 y2 : V) : Prop where
  hu : nb H B u = {v, y1, y2}
  hv : nb H B v = {u, x1, x2}
  mu : u ∈ B
  mv : v ∈ B
  mx1 : x1 ∈ B
  mx2 : x2 ∈ B
  my1 : y1 ∈ B
  my2 : y2 ∈ B
  uv : u ≠ v
  ux1 : u ≠ x1
  ux2 : u ≠ x2
  uy1 : u ≠ y1
  uy2 : u ≠ y2
  vx1 : v ≠ x1
  vx2 : v ≠ x2
  vy1 : v ≠ y1
  vy2 : v ≠ y2
  x12 : x1 ≠ x2
  y12 : y1 ≠ y2
  x1y1 : x1 ≠ y1
  x1y2 : x1 ≠ y2
  x2y1 : x2 ≠ y1
  x2y2 : x2 ≠ y2
  cx1 : col x1 = col u
  cx2 : col x2 = col u
  cy1 : col y1 ≠ col u
  cy2 : col y2 ≠ col u
  cv : col v ≠ col u

lemma Cfg.swapY (c : Cfg (col := col) H B u v x1 x2 y1 y2) :
    Cfg (col := col) H B u v x1 x2 y2 y1 :=
  { c with
    hu := by rw [c.hu, Finset.pair_comm y1 y2]
    my1 := c.my2, my2 := c.my1, uy1 := c.uy2, uy2 := c.uy1, vy1 := c.vy2, vy2 := c.vy1
    y12 := c.y12.symm, x1y1 := c.x1y2, x1y2 := c.x1y1, x2y1 := c.x2y2, x2y2 := c.x2y1
    cy1 := c.cy2, cy2 := c.cy1 }

lemma Cfg.swapXY (c : Cfg (col := col) H B u v x1 x2 y1 y2) :
    Cfg (col := col) H B u v x2 x1 y2 y1 :=
  { c with
    hu := by rw [c.hu, Finset.pair_comm y1 y2]
    hv := by rw [c.hv, Finset.pair_comm x1 x2]
    mx1 := c.mx2, mx2 := c.mx1, ux1 := c.ux2, ux2 := c.ux1, vx1 := c.vx2, vx2 := c.vx1
    x12 := c.x12.symm
    my1 := c.my2, my2 := c.my1, uy1 := c.uy2, uy2 := c.uy1, vy1 := c.vy2, vy2 := c.vy1
    y12 := c.y12.symm, x1y1 := c.x2y2, x1y2 := c.x2y1, x2y1 := c.x1y2, x2y2 := c.x1y1
    cx1 := c.cx2, cx2 := c.cx1, cy1 := c.cy2, cy2 := c.cy1 }

lemma exists_cfg (h : CB H B col) (hu : u ∈ B) (hv : v ∈ nb H B u) :
    ∃ x1 x2 y1 y2, Cfg (col := col) H B u v x1 x2 y1 y2 := by
  have hvB := nb_mem hv
  have huv := nb_adj hv
  obtain ⟨y1, y2, hvy1, hvy2, hy12, hNu⟩ := card_three_of_one (h.cubic u hu) hv
  obtain ⟨x1, x2, hux1, hux2, hx12, hNv⟩ := card_three_of_one (h.cubic v hvB)
    (mem_nb.2 ⟨hu, huv.symm⟩)
  have my1 : y1 ∈ nb H B u := by rw [hNu]; simp
  have my2 : y2 ∈ nb H B u := by rw [hNu]; simp
  have mx1 : x1 ∈ nb H B v := by rw [hNv]; simp
  have mx2 : x2 ∈ nb H B v := by rw [hNv]; simp
  have cv : col v ≠ col u := (h.bip u hu v hvB huv).symm
  have cy1 : col y1 ≠ col u := (h.bip u hu y1 (nb_mem my1) (nb_adj my1)).symm
  have cy2 : col y2 ≠ col u := (h.bip u hu y2 (nb_mem my2) (nb_adj my2)).symm
  have cx1 : col x1 = col u := bool_ne (h.bip v hvB x1 (nb_mem mx1) (nb_adj mx1)).symm cv
  have cx2 : col x2 = col u := bool_ne (h.bip v hvB x2 (nb_mem mx2) (nb_adj mx2)).symm cv
  exact ⟨x1, x2, y1, y2, hNu, hNv, hu, hvB, nb_mem mx1, nb_mem mx2, nb_mem my1, nb_mem my2,
    huv.ne, hux1, hux2, (nb_adj my1).ne, (nb_adj my2).ne, (nb_adj mx1).ne, (nb_adj mx2).ne,
    hvy1, hvy2, hx12, hy12, fun e => cy1 (e ▸ cx1), fun e => cy2 (e ▸ cx1),
    fun e => cy1 (e ▸ cx2), fun e => cy2 (e ▸ cx2), cx1, cx2, cy1, cy2, cv⟩

/-- `p` is none of the six vertices of the configuration. -/
def Out (p u v x1 x2 y1 y2 : V) : Prop :=
  p ≠ u ∧ p ≠ v ∧ p ≠ x1 ∧ p ≠ x2 ∧ p ≠ y1 ∧ p ≠ y2

lemma Out.swapY (o : Out p u v x1 x2 y1 y2) : Out p u v x1 x2 y2 y1 :=
  ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.2, o.2.2.2.2.1⟩

/-- An active set: a subset of `B` that contains the six vertices of the configuration. -/
structure Act (B A : Finset V) (u v x1 x2 y1 y2 : V) : Prop where
  sub : A ⊆ B
  mu : u ∈ A
  mv : v ∈ A
  mx1 : x1 ∈ A
  mx2 : x2 ∈ A
  my1 : y1 ∈ A
  my2 : y2 ∈ A

lemma Act.swapY (a : Act B A u v x1 x2 y1 y2) : Act B A u v x1 x2 y2 y1 :=
  ⟨a.sub, a.mu, a.mv, a.mx1, a.mx2, a.my2, a.my1⟩

lemma Act.swapXY (a : Act B A u v x1 x2 y1 y2) : Act B A u v x2 x1 y2 y1 :=
  ⟨a.sub, a.mu, a.mv, a.mx2, a.mx1, a.my2, a.my1⟩

lemma act_full (c : Cfg (col := col) H B u v x1 x2 y1 y2) : Act B B u v x1 x2 y1 y2 :=
  ⟨Finset.Subset.refl _, c.mu, c.mv, c.mx1, c.mx2, c.my1, c.my2⟩

lemma act_erase (c : Cfg (col := col) H B u v x1 x2 y1 y2) (op : Out p u v x1 x2 y1 y2)
    (oq : Out q u v x1 x2 y1 y2) : Act B ((B.erase p).erase q) u v x1 x2 y1 y2 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := op
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := oq
  refine ⟨fun e he => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_erase] at he; exact he.2.2
  all_goals simp only [Finset.mem_erase]
  · exact ⟨q1.symm, p1.symm, c.mu⟩
  · exact ⟨q2.symm, p2.symm, c.mv⟩
  · exact ⟨q3.symm, p3.symm, c.mx1⟩
  · exact ⟨q4.symm, p4.symm, c.mx2⟩
  · exact ⟨q5.symm, p5.symm, c.my1⟩
  · exact ⟨q6.symm, p6.symm, c.my2⟩

/-- **Lemma R10 (reduction formula)**, counted inside `W = A − u − v`:
`HC(G) + 2 HC(W) + 2 R_= = HC(G1) + HC(G2)`. -/
theorem reduction (c : Cfg (col := col) H B u v x1 x2 y1 y2) (a : Act B A u v x1 x2 y1 y2) :
    hc H A + 2 * hc H ((A.erase u).erase v) + 2 * Cv H ((A.erase u).erase v) x1 x2 y1 y2 =
      Mred H ((A.erase u).erase v) x1 x2 y1 y2 + Mred H ((A.erase u).erase v) x1 x2 y2 y1 := by
  have hcard : 1 < (A.erase u).card := Finset.one_lt_card.2
    ⟨v, Finset.mem_erase.2 ⟨c.uv.symm, a.mv⟩, y1, Finset.mem_erase.2 ⟨c.uy1.symm, a.my1⟩, c.vy1⟩
  rw [hc_edge a.sub c.hu c.hv a.mu a.mv c.uv c.vy1 c.vy2 c.y12 c.ux1 c.ux2 c.x12 hcard]
  unfold Mred
  rw [Cv_rev2 H _ x1 x2 y2 y1]
  ring

/-- A reduction with a new edge parallel to an old one has twice as many Hamiltonian cycles
as there are through one of its two new edges. -/
lemma Mred_deg (h : CB H B col) (c : Cfg (col := col) H B u v x1 x2 y1 y2)
    (a : Act B A u v x1 x2 y1 y2) (hadj : H.Adj x1 y1 ∨ H.Adj x2 y2) :
    Mred H ((A.erase u).erase v) x1 x2 y1 y2 =
      2 * (P H ((A.erase u).erase v) x1 y1 + P H ((A.erase u).erase v) x2 y2) := by
  have key : ∀ x1 x2 y1 y2 : V, Cfg (col := col) H B u v x1 x2 y1 y2 → Act B A u v x1 x2 y1 y2 →
      H.Adj x1 y1 → Mred H ((A.erase u).erase v) x1 x2 y1 y2 =
      2 * (P H ((A.erase u).erase v) x1 y1 + P H ((A.erase u).erase v) x2 y2) := by
    intro x1 x2 y1 y2 c a hadj
    have hx1v : v ∈ nb H B x1 := by
      have : x1 ∈ nb H B v := by rw [c.hv]; simp
      exact mem_nb.2 ⟨c.mv, (nb_adj this).symm⟩
    obtain ⟨z, hzv, hzy1, hN⟩ := card_three_of_two (h.cubic x1 c.mx1) hx1v
      (mem_nb.2 ⟨c.my1, hadj⟩) c.vy1
    have hD : ∀ e, e ∈ A → e ≠ u → e ≠ v → e ∈ (A.erase u).erase v := fun e h1 h2 h3 =>
      Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
    refine Mred_adj (B := B) (v := v) (z := z) (fun e he => ?_) hN (by simp)
      (hD x1 a.mx1 c.ux1.symm c.vx1.symm) c.vy1 hzv.symm hzy1.symm c.x12 c.x1y1 c.x1y2 ?_
    · simp only [Finset.mem_erase] at he; exact a.sub he.2.2
    · exact Finset.one_lt_card.2 ⟨x2, Finset.mem_erase.2 ⟨c.x12.symm,
        hD x2 a.mx2 c.ux2.symm c.vx2.symm⟩, y1, Finset.mem_erase.2 ⟨c.x1y1.symm,
        hD y1 a.my1 c.uy1.symm c.vy1.symm⟩, c.x2y1⟩
  rcases hadj with hadj | hadj
  · exact key x1 x2 y1 y2 c a hadj
  · rw [← Mred_symm, key x2 x1 y2 y1 c.swapXY a.swapXY hadj, add_comm]

/-! ### The reduced graph is cubic and bipartite -/

lemma card_nb_addE (hab : a ≠ b) (hnab : ¬ H.Adj a b) (ha : a ∈ B) (hb : b ∈ B) :
    (nb (addE H a b) B w).card =
      (nb H B w).card + (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
  by_cases h1 : w = a
  · subst h1
    have : nb (addE H w b) B w = insert b (nb H B w) := by
      ext e
      simp only [mem_nb, addE_adj hab, Finset.mem_insert]
      constructor
      · rintro ⟨he, h | ⟨-, h⟩ | ⟨h, -⟩⟩
        · exact Or.inr ⟨he, h⟩
        · exact Or.inl h
        · exact absurd h hab
      · rintro (h | ⟨he, h⟩)
        · rw [h]; exact ⟨hb, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
        · exact ⟨he, Or.inl h⟩
    rw [this, Finset.card_insert_of_notMem (fun h => hnab (nb_adj h)), ite_eq_left rfl, ite_eq_right hab]
  · by_cases h2 : w = b
    · subst h2
      have : nb (addE H a w) B w = insert a (nb H B w) := by
        ext e
        simp only [mem_nb, addE_adj hab, Finset.mem_insert]
        constructor
        · rintro ⟨he, h | ⟨h, -⟩ | ⟨-, h⟩⟩
          · exact Or.inr ⟨he, h⟩
          · exact absurd h h1
          · exact Or.inl h
        · rintro (h | ⟨he, h⟩)
          · rw [h]; exact ⟨ha, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩
          · exact ⟨he, Or.inl h⟩
      rw [this, Finset.card_insert_of_notMem (fun h => hnab (nb_adj h).symm), ite_eq_right h1,
        ite_eq_left rfl]
    · have : nb (addE H a b) B w = nb H B w := by
        ext e
        simp only [mem_nb, addE_adj hab]
        constructor
        · rintro ⟨he, h | ⟨h, -⟩ | ⟨h, -⟩⟩
          · exact ⟨he, h⟩
          · exact absurd h h1
          · exact absurd h h2
        · rintro ⟨he, h⟩; exact ⟨he, Or.inl h⟩
      rw [this, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]

lemma ind4 (x12 : x1 ≠ x2) (y12 : y1 ≠ y2) (x1y1 : x1 ≠ y1) (x1y2 : x1 ≠ y2) (x2y1 : x2 ≠ y1)
    (x2y2 : x2 ≠ y2) :
    (if w = x1 then 1 else 0) + (if w = y1 then 1 else 0) + (if w = x2 then 1 else 0) +
      (if w = y2 then 1 else 0) =
    (if w = y1 ∨ w = y2 then 1 else 0) + (if w = x1 ∨ w = x2 then 1 else 0) := by
  by_cases h1 : w = x1
  · subst h1; simp [x12, x1y1, x1y2]
  by_cases h2 : w = x2
  · subst h2; simp [x12.symm, x2y1, x2y2]
  by_cases h3 : w = y1
  · subst h3; simp [y12, x1y1.symm, x2y1.symm]
  by_cases h4 : w = y2
  · subst h4; simp [y12.symm, x1y2.symm, x2y2.symm]
  simp [h1, h2, h3, h4]

/-- A reduction without parallel edges is again cubic and bipartite. -/
lemma CB_red (h : CB H B col) (c : Cfg (col := col) H B u v x1 x2 y1 y2) (h11 : ¬ H.Adj x1 y1)
    (h22 : ¬ H.Adj x2 y2) :
    CB (addE (addE H x1 y1) x2 y2) ((B.erase u).erase v) col := by
  have hD : ∀ e, e ∈ B → e ≠ u → e ≠ v → e ∈ (B.erase u).erase v := fun e h1 h2 h3 =>
    Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
  have mx1 := hD x1 c.mx1 c.ux1.symm c.vx1.symm
  have mx2 := hD x2 c.mx2 c.ux2.symm c.vx2.symm
  have my1 := hD y1 c.my1 c.uy1.symm c.vy1.symm
  have my2 := hD y2 c.my2 c.uy2.symm c.vy2.symm
  have n22 : ¬ (addE H x1 y1).Adj x2 y2 := by
    rw [addE_adj c.x1y1]
    rintro (h' | ⟨h', -⟩ | ⟨h', -⟩)
    · exact h22 h'
    · exact c.x12 h'.symm
    · exact c.x2y1 h'
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw' := hw
    simp only [Finset.mem_erase] at hw'
    obtain ⟨hwv, hwu, hwB⟩ := hw'
    have e1 := card_nb_addE (H := addE H x1 y1) (w := w) c.x2y2 n22 mx2 my2
    have e2 := card_nb_addE (H := H) (w := w) c.x1y1 h11 mx1 my1
    have e3 := card_nb_erase (H := H) (B := B.erase u) (u := v) (w := w)
      (Finset.mem_erase.2 ⟨c.uv.symm, c.mv⟩)
    have e4 := card_nb_erase (H := H) (B := B) (u := u) (w := w) c.mu
    have e5 := h.cubic w hwB
    have hwu' : H.Adj w u ↔ w = y1 ∨ w = y2 := by
      constructor
      · intro hadj
        have : w ∈ nb H B u := mem_nb.2 ⟨hwB, hadj.symm⟩
        rw [c.hu] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h' | h'
        · exact absurd h' hwv
        · exact Or.inl h'
        · exact Or.inr h'
      · intro h'
        have : w ∈ nb H B u := by
          rw [c.hu]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr h'
        exact (nb_adj this).symm
    have hwv' : H.Adj w v ↔ w = x1 ∨ w = x2 := by
      constructor
      · intro hadj
        have : w ∈ nb H B v := mem_nb.2 ⟨hwB, hadj.symm⟩
        rw [c.hv] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h' | h'
        · exact absurd h' hwu
        · exact Or.inl h'
        · exact Or.inr h'
      · intro h'
        have : w ∈ nb H B v := by
          rw [c.hv]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr h'
        exact (nb_adj this).symm
    simp only [hwu'] at e4
    simp only [hwv'] at e3
    have e6 := ind4 (w := w) c.x12 c.y12 c.x1y1 c.x1y2 c.x2y1 c.x2y2
    omega
  · intro a ha b hb hadj
    have haB : a ∈ B := by simp only [Finset.mem_erase] at ha; exact ha.2.2
    have hbB : b ∈ B := by simp only [Finset.mem_erase] at hb; exact hb.2.2
    rw [addE_adj c.x2y2, addE_adj c.x1y1] at hadj
    rcases hadj with (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.bip a haB b hbB h0
    · rw [h1, h2, c.cx1]; exact c.cy1.symm
    · rw [h1, h2, c.cx1]; exact c.cy1
    · rw [h1, h2, c.cx2]; exact c.cy2.symm
    · rw [h1, h2, c.cx2]; exact c.cy2

/-! ### A disconnected cubic graph minus two vertices has no Hamiltonian cycle -/

lemma closed_three (h : CB H B col) {S : Finset V} (hS : S ⊆ B) (hne : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ B, H.Adj a b → b ∈ S) : 3 ≤ S.card := by
  obtain ⟨w, hw⟩ := hne
  rw [← h.cubic w (hS hw)]
  exact Finset.card_le_card fun z hz => hcl w hw z (nb_mem hz) (nb_adj hz)

lemma chain_closed {S : Finset V} (hcl : ∀ a ∈ S, ∀ b ∈ B, H.Adj a b → b ∈ S) :
    ∀ l : List V, l.IsChain H.Adj → (∀ z ∈ l, z ∈ B) → ∀ a, l.head? = some a → a ∈ S →
      ∀ z ∈ l, z ∈ S
  | [], _, _, _, h, _ => by simp at h
  | [e], _, _, a, h, ha => by
    have : e = a := by simpa using h
    subst this
    simpa using ha
  | e :: f :: l, hc, hB, a, h, ha => by
    rw [List.isChain_cons_cons] at hc
    have : e = a := by simpa using h
    subst this
    have hf : f ∈ S := hcl e ha f (hB f (by simp)) hc.1
    have ih := chain_closed hcl (f :: l) hc.2 (fun z hz => hB z (List.mem_cons_of_mem _ hz)) f
      rfl hf
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ha
    · exact ih z hz

lemma hc_eq_zero_of_not_conn (h : CB H B col) (hnc : ¬ Conn H B) (p q : V) :
    hc H ((B.erase p).erase q) = 0 := by
  unfold Conn at hnc
  push Not at hnc
  obtain ⟨S, hSB, hSne, hScl, hSB'⟩ := hnc
  have hTne : (B \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hBS
    exact hSB' (Finset.Subset.antisymm hSB hBS)
  have hTcl : ∀ a ∈ B \ S, ∀ b ∈ B, H.Adj a b → b ∈ B \ S := by
    intro a ha b hb hab
    rw [Finset.mem_sdiff] at ha ⊢
    exact ⟨hb, fun hbS => ha.2 (hScl b hbS a ha.1 hab.symm)⟩
  have key : ∀ r, CycSet H ((B.erase p).erase q) r = ∅ := by
    intro r
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hh, -⟩
    have hlB : ∀ z ∈ l, z ∈ B := fun z hz => by
      have := hp.mem.1 hz
      simp only [Finset.mem_erase] at this
      exact this.2.2
    have hr : r ∈ B := hlB r (List.mem_of_head? hh)
    have gen : ∀ T T' : Finset V, (∀ a ∈ T, ∀ b ∈ B, H.Adj a b → b ∈ T) → T' ⊆ B →
        3 ≤ T'.card → Disjoint T T' → r ∈ T → False := by
      intro T T' hcl hT'B h3 hdisj hrT
      have hall := chain_closed hcl l hp.chain hlB r hh hrT
      obtain ⟨e, he, hen⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {p, q}) (t := T')
        (lt_of_le_of_lt Finset.card_le_two (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hen
      have : e ∈ l := hp.mem.2 (by
        simp only [Finset.mem_erase]; exact ⟨hen.2, hen.1, hT'B he⟩)
      exact Finset.disjoint_left.1 hdisj (hall e this) he
    by_cases hrS : r ∈ S
    · exact gen S (B \ S) hScl Finset.sdiff_subset
        (closed_three h Finset.sdiff_subset hTne hTcl) Finset.disjoint_sdiff hrS
    · exact gen (B \ S) S hTcl hSB (closed_three h hSB hSne hScl) Finset.sdiff_disjoint
        (Finset.mem_sdiff.2 ⟨hr, hrS⟩)
  unfold hc
  split_ifs with hne
  · rw [HCr, key, Set.ncard_empty]
  · rfl

/-! ### Theorem R3 -/

/-- **Theorem R3**, on a vertex subset. In a connected cubic bipartite graph, deleting two
vertices of different colours leaves a graph whose number of Hamiltonian cycles has the
same parity as for the two ends of an edge. -/
theorem pairs_parity_aux (col : V → Bool) : ∀ n, ∀ (H : SimpleGraph V) (B : Finset V),
    B.card = n → CB H B col → Conn H B → ∀ x ∈ B, ∀ y ∈ B, col x ≠ col y →
    ∀ u ∈ B, ∀ v ∈ B, H.Adj u v →
      hc H ((B.erase x).erase y) ≡ hc H ((B.erase u).erase v) [MOD 2] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H B hn h hconn x hx y hy hxy
  suffices key : ∃ p ∈ B, ∃ q ∈ B, H.Adj p q ∧
      hc H ((B.erase x).erase y) ≡ hc H ((B.erase p).erase q) [MOD 2] by
    obtain ⟨p, hp, q, hq, hpq, hmod⟩ := key
    intro u hu v hv huv
    exact hmod.trans (del_parity h hconn hp hq hpq hu hv huv)
  by_cases c1 : H.Adj x y
  · exact ⟨x, hx, y, hy, c1, Nat.ModEq.refl _⟩
  by_cases c2 : ∃ a ∈ B, ∃ b ∈ B, H.Adj x a ∧ H.Adj a b ∧ H.Adj b y
  · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := c2
    have p3 : Path3 H B x a b y := ⟨hx, ha, hb, hy, h1, h2, h3, fun e => c1 (e ▸ h3),
      fun e => c1 (e ▸ h1)⟩
    exact ⟨x, hx, a, ha, h1, ends_lemma h p3⟩
  -- an edge `uv` away from `x` and `y`
  obtain ⟨u, hu, hcu, hux, huy, v, hv, hvx⟩ : ∃ u ∈ B, col u = col x ∧ u ≠ x ∧ ¬ H.Adj u y ∧
      ∃ v ∈ nb H B u, ¬ H.Adj x v := by
    by_contra hcon
    push Not at hcon
    let Z : Finset V := nb H B x ∪ B.filter fun z => col z = col x ∧ ¬ H.Adj z y
    have hZ : Z = B := by
      apply hconn Z (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        ⟨x, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, rfl, c1⟩)⟩
      intro a ha b hb hab
      rcases Finset.mem_union.1 ha with h1 | h1
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hb, ?_, ?_⟩)
        · exact bool_ne (h.bip b hb a (nb_mem h1) hab.symm)
            (h.bip a (nb_mem h1) x hx (nb_adj h1).symm)
        · intro hby
          exact c2 ⟨a, nb_mem h1, b, hb, nb_adj h1, hab, hby⟩
      · obtain ⟨haB, hca, hay⟩ := Finset.mem_filter.1 h1
        by_cases hax : a = x
        · subst hax
          exact Finset.mem_union_left _ (mem_nb.2 ⟨hb, hab⟩)
        · exact Finset.mem_union_left _
            (mem_nb.2 ⟨hb, hcon a haB hca hax hay b (mem_nb.2 ⟨hb, hab⟩)⟩)
    have hyZ : y ∈ Z := by rw [hZ]; exact hy
    rcases Finset.mem_union.1 hyZ with h1 | h1
    · exact c1 (nb_adj h1)
    · exact hxy (Finset.mem_filter.1 h1).2.1.symm
  obtain ⟨x1, x2, y1, y2, c⟩ := exists_cfg h hu hv
  have hvB := nb_mem hv
  have huv := nb_adj hv
  have hx1 : H.Adj v x1 := by
    have : x1 ∈ nb H B v := by rw [c.hv]; simp
    exact nb_adj this
  have hx2 : H.Adj v x2 := by
    have : x2 ∈ nb H B v := by rw [c.hv]; simp
    exact nb_adj this
  have hy1 : H.Adj u y1 := by
    have : y1 ∈ nb H B u := by rw [c.hu]; simp
    exact nb_adj this
  have hy2 : H.Adj u y2 := by
    have : y2 ∈ nb H B u := by rw [c.hu]; simp
    exact nb_adj this
  -- `x` and `y` are not among the six vertices
  have ox : Out x u v x1 x2 y1 y2 :=
    ⟨Ne.symm hux, fun e => c.cv (by rw [← e, hcu]), fun e => hvx (e ▸ hx1.symm),
      fun e => hvx (e ▸ hx2.symm), fun e => c.cy1 (by rw [← e, hcu]),
      fun e => c.cy2 (by rw [← e, hcu])⟩
  have oy : Out y u v x1 x2 y1 y2 :=
    ⟨fun e => hxy (by rw [e, hcu]), fun e => huy (e ▸ huv),
      fun e => hxy (by rw [e, c.cx1, hcu]), fun e => hxy (by rw [e, c.cx2, hcu]),
      fun e => huy (e ▸ hy1), fun e => huy (e ▸ hy2)⟩
  -- a neighbour `t` of `x` that is not among the six vertices
  obtain ⟨t, ht, htn⟩ : ∃ t ∈ nb H B x, t ∉ ({y1, y2} : Finset V) :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [h.cubic x hx]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htn
  have htB := nb_mem ht
  have hxt := nb_adj ht
  have hct : col t ≠ col x := (h.bip x hx t htB hxt).symm
  have ot : Out t u v x1 x2 y1 y2 :=
    ⟨fun e => hct (by rw [e, hcu]), fun e => hvx (e ▸ hxt),
      fun e => hct (by rw [e, c.cx1, hcu]), fun e => hct (by rw [e, c.cx2, hcu]), htn.1, htn.2⟩
  have hBcard : ((B.erase u).erase v).card < n := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨c.uv.symm, c.mv⟩),
      Finset.card_erase_of_mem c.mu, hn]
    have := h.six_le hu
    omega
  have hE : ∀ q, (((B.erase x).erase q).erase u).erase v =
      (((B.erase u).erase v).erase x).erase q := by
    intro q; erase_tac
  have hxB' : x ∈ (B.erase u).erase v :=
    Finset.mem_erase.2 ⟨ox.2.1, Finset.mem_erase.2 ⟨ox.1, hx⟩⟩
  have hyB' : y ∈ (B.erase u).erase v :=
    Finset.mem_erase.2 ⟨oy.2.1, Finset.mem_erase.2 ⟨oy.1, hy⟩⟩
  have htB' : t ∈ (B.erase u).erase v :=
    Finset.mem_erase.2 ⟨ot.2.1, Finset.mem_erase.2 ⟨ot.1, htB⟩⟩
  -- each reduction has the same parity for the pair `x, y` and for the edge `xt`
  have red : ∀ x1 x2 y1 y2 : V, Cfg (col := col) H B u v x1 x2 y1 y2 → Out x u v x1 x2 y1 y2 →
      Out y u v x1 x2 y1 y2 → Out t u v x1 x2 y1 y2 →
      Mred H ((((B.erase x).erase y).erase u).erase v) x1 x2 y1 y2 ≡
        Mred H ((((B.erase x).erase t).erase u).erase v) x1 x2 y1 y2 [MOD 2] := by
    intro x1 x2 y1 y2 c ox oy ot
    have ay := act_erase c ox oy
    have at' := act_erase c ox ot
    by_cases hadj : H.Adj x1 y1 ∨ H.Adj x2 y2
    · apply modEq_of_even
      · rw [Mred_deg h c ay hadj]; exact even_two_mul _
      · rw [Mred_deg h c at' hadj]; exact even_two_mul _
    · push Not at hadj
      have hD : ∀ A : Finset V, Act B A u v x1 x2 y1 y2 → ∀ e, e ∈ A → e ≠ u → e ≠ v →
          e ∈ (A.erase u).erase v := fun A _ e h1 h2 h3 =>
        Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
      rw [Mred_simple (hD _ ay x1 ay.mx1 c.ux1.symm c.vx1.symm)
          (hD _ ay x2 ay.mx2 c.ux2.symm c.vx2.symm) c.x12 c.x1y1 c.x1y2 c.x2y1 c.x2y2
          hadj.1 hadj.2,
        Mred_simple (hD _ at' x1 at'.mx1 c.ux1.symm c.vx1.symm)
          (hD _ at' x2 at'.mx2 c.ux2.symm c.vx2.symm) c.x12 c.x1y1 c.x1y2 c.x2y1 c.x2y2
          hadj.1 hadj.2, hE y, hE t]
      have hcb := CB_red h c hadj.1 hadj.2
      by_cases hc1 : Conn (addE (addE H x1 y1) x2 y2) ((B.erase u).erase v)
      · exact ih _ hBcard _ _ rfl hcb hc1 x hxB' y hyB' hxy x hxB' t htB'
          (le_addE _ _ (le_addE _ _ hxt))
      · rw [hc_eq_zero_of_not_conn hcb hc1, hc_eq_zero_of_not_conn hcb hc1]
  have r1 := reduction c (act_erase c ox oy)
  have r2 := reduction c (act_erase c ox ot)
  have m1 := red x1 x2 y1 y2 c ox oy ot
  have m2 := red x1 x2 y2 y1 c.swapY ox.swapY oy.swapY ot.swapY
  refine ⟨x, hx, t, htB, hxt, ?_⟩
  unfold Nat.ModEq at m1 m2 ⊢
  omega

/-! ### Statements for a graph on its whole vertex type -/

lemma conn_univ {G : SimpleGraph V} (hG : G.Connected) : Conn G Finset.univ := by
  rintro S - ⟨a, ha⟩ hcl
  apply Finset.eq_univ_of_forall
  intro b
  have key : ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hcl _ ha _ (Finset.mem_univ _) hadj)
  obtain ⟨p⟩ := hG.preconnected a b
  exact key p ha

lemma CB_univ {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) : CB G Finset.univ col := by
  refine ⟨fun v _ => ?_, fun a _ b _ hab => col.valid hab⟩
  rw [← hcub v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp [mem_nb]

/-- **Lemma R15.** Let `G` be cubic and bipartite and `s0 s1 s2 s3` a three-edge path. Then
`G − s0 − s3` and `G − s0 − s1` have the same number of Hamiltonian cycles modulo 2. -/
theorem ends_parity {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) {s0 s1 s2 s3 : V} (h01 : G.Adj s0 s1) (h12 : G.Adj s1 s2)
    (h23 : G.Adj s2 s3) (h02 : s0 ≠ s2) (h13 : s1 ≠ s3) :
    hc G ((Finset.univ.erase s0).erase s3) ≡ hc G ((Finset.univ.erase s0).erase s1) [MOD 2] :=
  ends_lemma (CB_univ hcub col) ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
    Finset.mem_univ _, h01, h12, h23, h02, h13⟩

/-- **Theorem R1, part 1**, in the present setting: the parity of the number of Hamiltonian
cycles of `G − u − v` is the same for all edges `uv`. -/
theorem edges_parity {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) {u v x y : V} (huv : G.Adj u v)
    (hxy : G.Adj x y) :
    hc G ((Finset.univ.erase u).erase v) ≡ hc G ((Finset.univ.erase x).erase y) [MOD 2] :=
  del_parity (CB_univ hcub col) (conn_univ hconn) (Finset.mem_univ _) (Finset.mem_univ _) huv
    (Finset.mem_univ _) (Finset.mem_univ _) hxy

/-- **Theorem R3.** Let `G` be a connected cubic bipartite graph, `x` and `y` vertices of
different colours and `uv` an edge. Then `G − x − y` and `G − u − v` have the same number of
Hamiltonian cycles modulo 2. -/
theorem pairs_parity {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) {x y u v : V} (hxy : col x ≠ col y)
    (huv : G.Adj u v) :
    hc G ((Finset.univ.erase x).erase y) ≡ hc G ((Finset.univ.erase u).erase v) [MOD 2] :=
  pairs_parity_aux col _ G Finset.univ rfl (CB_univ hcub col) (conn_univ hconn) x
    (Finset.mem_univ _) y (Finset.mem_univ _) hxy u (Finset.mem_univ _) v (Finset.mem_univ _) huv

/-- **Corollary R16.** If `G − u − v` has an odd number of Hamiltonian cycles for one edge
`uv`, then `G − x − y` has a Hamiltonian cycle for all `x`, `y` of different colours. -/
theorem pairs_exists {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) {x y u v : V} (hxy : col x ≠ col y)
    (huv : G.Adj u v) (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) :
    0 < hc G ((Finset.univ.erase x).erase y) := by
  have h := pairs_parity hconn hcub col hxy huv
  obtain ⟨k, hk⟩ := hodd
  unfold Nat.ModEq at h
  omega

end Research.Projects.HamiltonianCyclesMod4

end
