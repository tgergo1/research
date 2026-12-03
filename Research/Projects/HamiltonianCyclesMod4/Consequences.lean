/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Mod4

/-!
# Consequences (Corollaries R5, R7 and R14, and Lemma R11 in the form of `results.md`)

`π(G)` is the parity of the number of Hamiltonian cycles of `G − u − v` for an edge `uv`;
by `edges_parity` it does not depend on the edge. In the statements below the number of
Hamiltonian cycles through a path `c a d` of two edges is `P G (univ.erase a) c d` (the
Hamiltonian paths of `G − a` from `c` to `d`), and the number through a three-edge path
`s0 s1 s2 s3` is `P G ((univ.erase s1).erase s2) s3 s0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {col : V → Bool}
  {a b c d u v x1 x2 y1 y2 : V}

/-- **Lemma R11** in the form of `results.md`: `D ≡ (m + 1) π(G)` modulo 2. -/
theorem lemma9_pi {m : ℕ} (h : CB H B col) (hconn : Conn H B)
    (c : Cfg (col := col) H B u v x1 x2 y1 y2) (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) x1 x2 y1 y2 ≡ (m + 1) * hc H ((B.erase u).erase v) [MOD 2] := by
  have l9 := lemma9 h c hm
  have p11 := P_pi h hconn c
  have p22 := (P_pi h hconn c.swapXY).mul_left m
  rw [add_mul, one_mul]
  unfold Nat.ModEq at *
  omega

/-- The Hamiltonian cycles, sorted by the two edges they use at `a`. -/
lemma hc_vertex (ha : a ∈ B) (hN : nb H B a = {b, c, d}) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hcard : 1 < (B.erase a).card) :
    hc H B = P H (B.erase a) b c + P H (B.erase a) b d + P H (B.erase a) c d := by
  apply hc_of_two_mul ha
  rw [HCr_eq_sum (nb H B a) ha (nbT (Finset.Subset.refl _)) nbT', hN, sum_three hbc hbd hcd]
  simp only [sum_three hbc hbd hcd]
  rw [P_self' hcard, P_self' hcard, P_self' hcard, P_comm H _ c b, P_comm H _ d b,
    P_comm H _ d c]
  ring

/-- The Hamiltonian cycles through `c a d`, sorted by the next vertex after `d`: two numbers
with the parity of `π(G)`. -/
lemma two_path (h : CB H B col) (hconn : Conn H B) (hcB : c ∈ B) (ha : a ∈ B) (hd : d ∈ B)
    (hca : H.Adj c a) (had : H.Adj a d) (hcd : c ≠ d) (hu : u ∈ B) (hv : v ∈ B)
    (huv : H.Adj u v) :
    ∃ z1 z2, Path3 H B c a d z1 ∧ Path3 H B c a d z2 ∧
      P H (B.erase a) c d =
        P H ((B.erase a).erase d) z1 c + P H ((B.erase a).erase d) z2 c ∧
      P H ((B.erase a).erase d) z1 c ≡ hc H ((B.erase u).erase v) [MOD 2] ∧
      P H ((B.erase a).erase d) z2 c ≡ hc H ((B.erase u).erase v) [MOD 2] := by
  obtain ⟨z1, z2, haz1, haz2, hz12, hN⟩ := card_three_of_one (h.cubic d hd)
    (mem_nb.2 ⟨ha, had.symm⟩)
  have m1 : z1 ∈ nb H B d := by rw [hN]; simp
  have m2 : z2 ∈ nb H B d := by rw [hN]; simp
  have p1 : Path3 H B c a d z1 := ⟨hcB, ha, hd, nb_mem m1, hca, had, nb_adj m1, hcd, haz1⟩
  have p2 : Path3 H B c a d z2 := ⟨hcB, ha, hd, nb_mem m2, hca, had, nb_adj m2, hcd, haz2⟩
  refine ⟨z1, z2, p1, p2, ?_, ?_, ?_⟩
  · rw [P_concat (nb H B d) (Finset.mem_erase.2 ⟨had.ne', hd⟩) hcd
      (nbT (Finset.erase_subset _ _)) nbT', hN, sum_three haz1 haz2 hz12,
      P_eq_zero_of_last (by simp), zero_add, P_comm H _ c z1, P_comm H _ c z2]
  · exact (prefix_lemma h p1).trans (del_parity h hconn hcB ha hca hu hv huv)
  · exact (prefix_lemma h p2).trans (del_parity h hconn hcB ha hca hu hv huv)

section full

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Corollary R5: `π(G) = 1` -/

/-- **Corollary R5**: if `π(G) = 1`, every three-edge path lies on a Hamiltonian cycle. -/
theorem odd_three_path (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) (huv : G.Adj u v)
    (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) {s0 s1 s2 s3 : V}
    (h01 : G.Adj s0 s1) (h12 : G.Adj s1 s2) (h23 : G.Adj s2 s3) (h02 : s0 ≠ s2)
    (h13 : s1 ≠ s3) : 0 < P G ((Finset.univ.erase s1).erase s2) s3 s0 := by
  have h := CB_univ hcub col
  have k := (prefix_lemma h (⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
    Finset.mem_univ _, h01, h12, h23, h02, h13⟩ : Path3 G Finset.univ s0 s1 s2 s3)).trans
    (del_parity h (conn_univ hconn) (Finset.mem_univ _) (Finset.mem_univ _) h01
      (Finset.mem_univ _) (Finset.mem_univ _) huv)
  obtain ⟨j, hj⟩ := hodd
  unfold Nat.ModEq at k
  omega

/-- **Corollary R5**: if `π(G) = 1`, the graph `G − x − y` has a Hamiltonian cycle for every
edge `xy`. -/
theorem odd_del (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    (huv : G.Adj u v) (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) {x y : V}
    (hxy : G.Adj x y) : 0 < hc G ((Finset.univ.erase x).erase y) := by
  have k := edges_parity hconn hcub col hxy huv
  obtain ⟨j, hj⟩ := hodd
  unfold Nat.ModEq at k
  omega

/-- **Corollary R5**: if `π(G) = 1`, every path `c a d` of two edges lies on at least two
Hamiltonian cycles; these are the Hamiltonian cycles that avoid the third edge at `a`. -/
theorem odd_two_path (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) (huv : G.Adj u v)
    (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) (hca : G.Adj c a) (had : G.Adj a d)
    (hcd : c ≠ d) : 2 ≤ P G (Finset.univ.erase a) c d := by
  obtain ⟨z1, z2, -, -, e, k1, k2⟩ := two_path (CB_univ hcub col) (conn_univ hconn)
    (Finset.mem_univ c) (Finset.mem_univ a) (Finset.mem_univ d) hca had hcd
    (Finset.mem_univ u) (Finset.mem_univ v) huv
  obtain ⟨j, hj⟩ := hodd
  unfold Nat.ModEq at k1 k2
  omega

/-- The neighbours of a vertex of a cubic graph. -/
lemma nb_univ_eq (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) (hab : G.Adj a b)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    nb G Finset.univ a = {b, c, d} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [mem_nb.2 ⟨Finset.mem_univ _, hab⟩, mem_nb.2 ⟨Finset.mem_univ _, hac⟩,
      mem_nb.2 ⟨Finset.mem_univ _, had⟩]
  · rw [(CB_univ hcub col).cubic a (Finset.mem_univ _), Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]

/-- A Hamiltonian cycle uses two of the three edges at `a`. -/
theorem hc_at_vertex (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) (hab : G.Adj a b)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    hc G Finset.univ = P G (Finset.univ.erase a) b c + P G (Finset.univ.erase a) b d +
      P G (Finset.univ.erase a) c d := by
  have h := CB_univ hcub col
  have h6 := h.six_le (Finset.mem_univ a)
  exact hc_vertex (Finset.mem_univ a) (nb_univ_eq hcub col hab hac had hbc hbd hcd) hbc hbd hcd
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; omega)

/-- **Corollary R5**: if `π(G) = 1`, every edge `ab` lies on at least four Hamiltonian
cycles (those through `b a c` and those through `b a d`). -/
theorem odd_edge (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    (huv : G.Adj u v) (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) (hab : G.Adj a b)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : b ≠ c) (hbd : b ≠ d) :
    4 ≤ P G (Finset.univ.erase a) b c + P G (Finset.univ.erase a) b d := by
  have k1 := odd_two_path hconn hcub col huv hodd hab.symm hac hbc
  have k2 := odd_two_path hconn hcub col huv hodd hab.symm had hbd
  omega

/-- **Corollary R5**: if `π(G) = 1`, then `G` has at least six Hamiltonian cycles. -/
theorem odd_six (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    (huv : G.Adj u v) (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) :
    6 ≤ hc G Finset.univ := by
  have h := CB_univ hcub col
  obtain ⟨b, c, d, hbc, hbd, hcd, hN⟩ := Finset.card_eq_three.1 (h.cubic u (Finset.mem_univ u))
  have mb : b ∈ nb G Finset.univ u := by rw [hN]; simp
  have mc : c ∈ nb G Finset.univ u := by rw [hN]; simp
  have md : d ∈ nb G Finset.univ u := by rw [hN]; simp
  rw [hc_at_vertex hcub col (nb_adj mb) (nb_adj mc) (nb_adj md) hbc hbd hcd]
  have k1 := odd_two_path hconn hcub col huv hodd (nb_adj mb).symm (nb_adj mc) hbc
  have k2 := odd_two_path hconn hcub col huv hodd (nb_adj mb).symm (nb_adj md) hbd
  have k3 := odd_two_path hconn hcub col huv hodd (nb_adj mc).symm (nb_adj md) hcd
  omega

/-- **Corollary R14, part 3**: if `π(G) = 1` and the number of vertices is congruent to 2 or
4 modulo 8, then `G` has at least eight Hamiltonian cycles. -/
theorem odd_eight (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    {m : ℕ} (hm : Fintype.card V = 2 * m) (hm4 : m % 4 = 1 ∨ m % 4 = 2) (huv : G.Adj u v)
    (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) : 8 ≤ hc G Finset.univ := by
  have k1 := odd_six hconn hcub col huv hodd
  obtain ⟨j, hj⟩ := ham_mod4_dvd hconn hcub col hm hm4
  omega

/-! ### Corollary R7: `π(G) = 0`, assuming that every three-edge path lies on a Hamiltonian
cycle (for Barnette graphs this is Corollary 7.2 of the preprint cited in `results.md`, which is
not formalised here and enters as the hypothesis `hpath`) -/

/-- **Corollary R7**: if `π(G) = 0` and every three-edge path lies on a Hamiltonian cycle,
then every path of two edges lies on at least four Hamiltonian cycles. -/
theorem even_two_path (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3)
    (col : G.Coloring Bool) (huv : G.Adj u v)
    (heven : Even (hc G ((Finset.univ.erase u).erase v)))
    (hpath : ∀ s0 s1 s2 s3 : V, G.Adj s0 s1 → G.Adj s1 s2 → G.Adj s2 s3 → s0 ≠ s2 → s1 ≠ s3 →
      0 < P G ((Finset.univ.erase s1).erase s2) s3 s0)
    (hca : G.Adj c a) (had : G.Adj a d) (hcd : c ≠ d) : 4 ≤ P G (Finset.univ.erase a) c d := by
  obtain ⟨z1, z2, p1, p2, e, k1, k2⟩ := two_path (CB_univ hcub col) (conn_univ hconn)
    (Finset.mem_univ c) (Finset.mem_univ a) (Finset.mem_univ d) hca had hcd
    (Finset.mem_univ u) (Finset.mem_univ v) huv
  have q1 := hpath c a d z1 p1.a01 p1.a12 p1.a23 p1.n02 p1.n13
  have q2 := hpath c a d z2 p2.a01 p2.a12 p2.a23 p2.n02 p2.n13
  obtain ⟨j, hj⟩ := heven
  unfold Nat.ModEq at k1 k2
  omega

/-- **Corollary R7**: if `π(G) = 0` and every three-edge path lies on a Hamiltonian cycle,
then `G` has at least twelve Hamiltonian cycles. -/
theorem even_twelve (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    (huv : G.Adj u v) (heven : Even (hc G ((Finset.univ.erase u).erase v)))
    (hpath : ∀ s0 s1 s2 s3 : V, G.Adj s0 s1 → G.Adj s1 s2 → G.Adj s2 s3 → s0 ≠ s2 → s1 ≠ s3 →
      0 < P G ((Finset.univ.erase s1).erase s2) s3 s0) : 12 ≤ hc G Finset.univ := by
  have h := CB_univ hcub col
  obtain ⟨b, c, d, hbc, hbd, hcd, hN⟩ := Finset.card_eq_three.1 (h.cubic u (Finset.mem_univ u))
  have mb : b ∈ nb G Finset.univ u := by rw [hN]; simp
  have mc : c ∈ nb G Finset.univ u := by rw [hN]; simp
  have md : d ∈ nb G Finset.univ u := by rw [hN]; simp
  rw [hc_at_vertex hcub col (nb_adj mb) (nb_adj mc) (nb_adj md) hbc hbd hcd]
  have k1 := even_two_path hconn hcub col huv heven hpath (nb_adj mb).symm (nb_adj mc) hbc
  have k2 := even_two_path hconn hcub col huv heven hpath (nb_adj mb).symm (nb_adj md) hbd
  have k3 := even_two_path hconn hcub col huv heven hpath (nb_adj mc).symm (nb_adj md) hcd
  omega

end full

end Research.Projects.HamiltonianCyclesMod4

end
