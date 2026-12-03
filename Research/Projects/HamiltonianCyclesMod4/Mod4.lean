/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Bridge

/-!
# The number of Hamiltonian cycles modulo 4 (Theorem R2)

For a connected cubic bipartite graph with `2m` vertices and any edge `uv`,
`HC(G) ≡ HC(G − u − v) · (m² + m + 2)` modulo 4. The proof is the induction of `proof.md`:
the reduction formula (Lemma R10), Lemma R11 for the term `R_=`, and the induction hypothesis
for the two reductions, whose parities add up to the parity of `G` (Lemma R13).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B A D : Finset V} {col : V → Bool}
  {a b c d r u v w x y z t p q x1 x2 y1 y2 : V}

/-- A disconnected cubic graph has no Hamiltonian cycle. -/
lemma hc_eq_zero_of_not_conn' (h : CB H B col) (hnc : ¬ Conn H B) : hc H B = 0 := by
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
  have key : ∀ r, CycSet H B r = ∅ := by
    intro r
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hh, -⟩
    have hlB : ∀ z ∈ l, z ∈ B := fun z hz => hp.mem.1 hz
    have hr : r ∈ B := hlB r (List.mem_of_head? hh)
    have gen : ∀ T T' : Finset V, (∀ a ∈ T, ∀ b ∈ B, H.Adj a b → b ∈ T) → T' ⊆ B →
        T'.Nonempty → Disjoint T T' → r ∈ T → False := by
      rintro T T' hcl hT'B ⟨e, he⟩ hdisj hrT
      have hall := chain_closed hcl l hp.chain hlB r hh hrT
      exact Finset.disjoint_left.1 hdisj (hall e (hp.mem.2 (hT'B he))) he
    by_cases hrS : r ∈ S
    · exact gen S (B \ S) hScl Finset.sdiff_subset hTne Finset.disjoint_sdiff hrS
    · exact gen (B \ S) S hTcl hSB hSne Finset.sdiff_disjoint (Finset.mem_sdiff.2 ⟨hr, hrS⟩)
  unfold hc
  split_ifs with hne
  · rw [HCr, key, Set.ncard_empty]
  · rfl

/-- The Hamiltonian cycles through `y1 u v x1` have the parity of `G − u − v`. -/
lemma P_pi (h : CB H B col) (hconn : Conn H B) (c : Cfg (col := col) H B u v x1 x2 y1 y2) :
    P H ((B.erase u).erase v) x1 y1 ≡ hc H ((B.erase u).erase v) [MOD 2] := by
  have ay1 : H.Adj u y1 := nb_adj (show y1 ∈ nb H B u by rw [c.hu]; simp)
  have auv : H.Adj u v := nb_adj (show v ∈ nb H B u by rw [c.hu]; simp)
  have avx1 : H.Adj v x1 := nb_adj (show x1 ∈ nb H B v by rw [c.hv]; simp)
  have p3 : Path3 H B y1 u v x1 :=
    ⟨c.my1, c.mu, c.mv, c.mx1, ay1.symm, auv, avx1, c.vy1.symm, c.ux1⟩
  exact (prefix_lemma h p3).trans (del_parity h hconn c.my1 c.mu ay1.symm c.mu c.mv auv)

/-- An edge `tt'` that avoids the six vertices of the configuration. -/
lemma exists_far_edge (h : CB H B col) (c : Cfg (col := col) H B u v x1 x2 y1 y2)
    (h8 : 8 ≤ B.card) : ∃ t ∈ B, Out t u v x1 x2 y1 y2 ∧ ∃ t' ∈ nb H B t,
      Out t' u v x1 x2 y1 y2 := by
  obtain ⟨t, htB, htC⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({u, v, x1, x2, y1, y2} : Finset V)) (t := B)
    (lt_of_le_of_lt Finset.card_le_six (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htC
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := htC
  have ot : Out t u v x1 x2 y1 y2 := ⟨t1, t2, t3, t4, t5, t6⟩
  have hnu : ¬ H.Adj u t := fun k => by
    have : t ∈ nb H B u := mem_nb.2 ⟨htB, k⟩
    rw [c.hu] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    exacts [t2 e, t5 e, t6 e]
  have hnv : ¬ H.Adj v t := fun k => by
    have : t ∈ nb H B v := mem_nb.2 ⟨htB, k⟩
    rw [c.hv] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    exacts [t1 e, t3 e, t4 e]
  by_cases hct : col t = col u
  · obtain ⟨t', ht', hn'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({y1, y2} : Finset V)) (t := nb H B t) (by
        rw [h.cubic t htB]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn'
    have hc' : col t' ≠ col t := (h.bip t htB t' (nb_mem ht') (nb_adj ht')).symm
    refine ⟨t, htB, ot, t', ht', ?_, ?_, ?_, ?_, hn'.1, hn'.2⟩
    · rintro rfl; exact hc' hct.symm
    · rintro rfl; exact hnv (nb_adj ht').symm
    · rintro rfl; exact hc' (by rw [c.cx1, hct])
    · rintro rfl; exact hc' (by rw [c.cx2, hct])
  · obtain ⟨t', ht', hn'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x1, x2} : Finset V)) (t := nb H B t) (by
        rw [h.cubic t htB]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn'
    have hc' : col t' ≠ col t := (h.bip t htB t' (nb_mem ht') (nb_adj ht')).symm
    refine ⟨t, htB, ot, t', ht', ?_, ?_, hn'.1, hn'.2, ?_, ?_⟩
    · rintro rfl; exact hnu (nb_adj ht').symm
    · rintro rfl; exact hc' (bool_ne hct c.cv.symm).symm
    · rintro rfl; exact hc' (bool_ne hct c.cy1.symm).symm
    · rintro rfl; exact hc' (bool_ne hct c.cy2.symm).symm

/-- **Theorem R2**, on a vertex subset. -/
theorem mod4_aux (col : V → Bool) : ∀ n, ∀ (H : SimpleGraph V) (B : Finset V) (m : ℕ),
    B.card = n → B.card = 2 * m → CB H B col → Conn H B → ∀ u ∈ B, ∀ v ∈ B, H.Adj u v →
      hc H B ≡ hc H ((B.erase u).erase v) * (m ^ 2 + m + 2) [MOD 4] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H B m hn hm h hconn u hu v hv huv
  obtain ⟨x1, x2, y1, y2, c⟩ := exists_cfg h hu (mem_nb.2 ⟨hv, huv⟩)
  have h6 := h.six_le hu
  have hW : ((B.erase u).erase v).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨c.uv.symm, c.mv⟩),
      Finset.card_erase_of_mem c.mu, hn]
    omega
  have hD : ∀ e, e ∈ B → e ≠ u → e ≠ v → e ∈ (B.erase u).erase v := fun e h1 h2 h3 =>
    Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
  have r0 := reduction c (act_full c)
  have l9 := lemma9 h c hm
  have p11 := P_pi h hconn c
  have p22 := P_pi h hconn c.swapXY
  -- a reduction with a parallel edge
  have deg : ∀ x1 x2 y1 y2 : V, Cfg (col := col) H B u v x1 x2 y1 y2 →
      (H.Adj x1 y1 ∨ H.Adj x2 y2) → Mred H ((B.erase u).erase v) x1 x2 y1 y2 ≡ 0 [MOD 4] := by
    intro x1 x2 y1 y2 c hadj
    rw [Mred_deg h c (act_full c) hadj]
    have q1 := P_pi h hconn c
    have q2 := P_pi h hconn c.swapXY
    unfold Nat.ModEq at *
    omega
  by_cases hn6 : n = 6
  · -- the base case: both reductions have a parallel edge
    have m3 : m = 3 := by omega
    have nosimple : ∀ x1 x2 y1 y2 : V, Cfg (col := col) H B u v x1 x2 y1 y2 →
        (H.Adj x1 y1 ∨ H.Adj x2 y2) := by
      intro x1 x2 y1 y2 c
      by_contra hadj
      push Not at hadj
      have hcb := CB_red h c hadj.1 hadj.2
      have := hcb.six_le (hD x1 c.mx1 c.ux1.symm c.vx1.symm)
      omega
    have d1 := deg _ _ _ _ c (nosimple _ _ _ _ c)
    have d2 := deg _ _ _ _ c.swapY (nosimple _ _ _ _ c.swapY)
    subst m3
    norm_num
    unfold Nat.ModEq at *
    omega
  · have h8 : 8 ≤ B.card := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, htB, ot, t', ht', ot'⟩ := exists_far_edge h c h8
    have htt := nb_adj ht'
    have ht'B := nb_mem ht'
    have rA := reduction c (act_erase c ot ot')
    have hT : hc H ((B.erase t).erase t') ≡ hc H ((B.erase u).erase v) [MOD 2] :=
      del_parity h hconn htB ht'B htt hu hv huv
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
    have eK : k ^ 2 + k + 2 = 2 * (j + 1) := by
      have : k ^ 2 + k = k * (k + 1) := by ring
      omega
    have eM : (k + 1) ^ 2 + (k + 1) + 2 = 2 * (j + k + 2) := by
      have : (k + 1) ^ 2 + (k + 1) + 2 = k * (k + 1) + 2 * k + 4 := by ring
      omega
    have hE : (((B.erase t).erase t').erase u).erase v =
        (((B.erase u).erase v).erase t).erase t' := by erase_tac
    have hBcard : ((B.erase u).erase v).card < n := by omega
    have hWk : ((B.erase u).erase v).card = 2 * k := by omega
    have red : ∀ x1 x2 y1 y2 : V, Cfg (col := col) H B u v x1 x2 y1 y2 →
        Out t u v x1 x2 y1 y2 → Out t' u v x1 x2 y1 y2 →
        Mred H ((B.erase u).erase v) x1 x2 y1 y2 ≡
          Mred H ((((B.erase t).erase t').erase u).erase v) x1 x2 y1 y2 * (2 * (j + 1))
          [MOD 4] := by
      intro x1 x2 y1 y2 c ot ot'
      have at' := act_erase c ot ot'
      by_cases hadj : H.Adj x1 y1 ∨ H.Adj x2 y2
      · have d := deg _ _ _ _ c hadj
        rw [Mred_deg h c at' hadj]
        have e : ∀ s : ℕ, 2 * s * (2 * (j + 1)) = 4 * (s * (j + 1)) := fun s => by ring
        rw [e]
        unfold Nat.ModEq at *
        omega
      · push Not at hadj
        have hDA : ∀ e, e ∈ (B.erase t).erase t' → e ≠ u → e ≠ v →
            e ∈ (((B.erase t).erase t').erase u).erase v := fun e h1 h2 h3 =>
          Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
        rw [Mred_simple (hD x1 c.mx1 c.ux1.symm c.vx1.symm) (hD x2 c.mx2 c.ux2.symm c.vx2.symm)
            c.x12 c.x1y1 c.x1y2 c.x2y1 c.x2y2 hadj.1 hadj.2,
          Mred_simple (hDA x1 at'.mx1 c.ux1.symm c.vx1.symm)
            (hDA x2 at'.mx2 c.ux2.symm c.vx2.symm) c.x12 c.x1y1 c.x1y2 c.x2y1 c.x2y2
            hadj.1 hadj.2, hE]
        have hcb := CB_red h c hadj.1 hadj.2
        by_cases hc1 : Conn (addE (addE H x1 y1) x2 y2) ((B.erase u).erase v)
        · have := ih _ hBcard _ _ k rfl hWk hcb hc1 t (hD t htB ot.1 ot.2.1) t'
            (hD t' ht'B ot'.1 ot'.2.1) (le_addE _ _ (le_addE _ _ htt))
          rw [eK] at this
          exact this
        · rw [hc_eq_zero_of_not_conn' hcb hc1, hc_eq_zero_of_not_conn hcb hc1, zero_mul]
    have red1 := red x1 x2 y1 y2 c ot ot'
    have red2 := red x1 x2 y2 y1 c.swapY ot.swapY ot'.swapY
    rw [eM]
    -- the parities of the two reductions add up to the parity of `G` (Lemma R13)
    have s : Mred H ((((B.erase t).erase t').erase u).erase v) x1 x2 y1 y2 +
        Mred H ((((B.erase t).erase t').erase u).erase v) x1 x2 y2 y1 ≡
        hc H ((B.erase u).erase v) [MOD 2] := by
      unfold Nat.ModEq at *
      omega
    have s1 := s.mul_right j
    rw [add_mul] at s1
    have s2 := p22.mul_left k
    have e1 : ∀ M : ℕ, M * (2 * (j + 1)) = 2 * (M * j) + 2 * M := fun M => by ring
    have e2 : hc H ((B.erase u).erase v) * (2 * (j + k + 2)) =
        2 * (hc H ((B.erase u).erase v) * j) + 2 * (k * hc H ((B.erase u).erase v)) +
          4 * hc H ((B.erase u).erase v) := by ring
    have e3 : (k + 1) * P H ((B.erase u).erase v) x2 y2 =
        k * P H ((B.erase u).erase v) x2 y2 + P H ((B.erase u).erase v) x2 y2 := by ring
    rw [e1] at red1 red2
    rw [e2]
    rw [e3] at l9
    unfold Nat.ModEq at *
    omega

/-- **Theorem R2.** Let `G` be a connected cubic bipartite graph with `2m` vertices and `uv`
an edge. Then the number of Hamiltonian cycles of `G` is congruent modulo 4 to
`(m² + m + 2)` times the number of Hamiltonian cycles of `G − u − v`. As `m² + m + 2` is
even, only the parity `π(G)` of the second number matters: `HC(G) ≡ π(G) (m² + m + 2)`. -/
theorem ham_mod4 {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) {m : ℕ}
    (hm : Fintype.card V = 2 * m) {u v : V} (huv : G.Adj u v) :
    hc G Finset.univ ≡ hc G ((Finset.univ.erase u).erase v) * (m ^ 2 + m + 2) [MOD 4] :=
  mod4_aux col _ G Finset.univ m rfl (by rw [Finset.card_univ, hm]) (CB_univ hcub col)
    (conn_univ hconn) u (Finset.mem_univ _) v (Finset.mem_univ _) huv

lemma quad_mod4 (m : ℕ) : (m ^ 2 + m + 2) % 4 = ((m % 4) ^ 2 + m % 4 + 2) % 4 := by
  simp [Nat.add_mod, Nat.pow_mod]

/-- **Corollary R14, part 1 (first half).** If the number of vertices is congruent to 2 or 4
modulo 8, the number of Hamiltonian cycles is divisible by 4. -/
theorem ham_mod4_dvd {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) {m : ℕ}
    (hm : Fintype.card V = 2 * m) (hm4 : m % 4 = 1 ∨ m % 4 = 2) : 4 ∣ hc G Finset.univ := by
  have hV : 0 < Fintype.card V := by
    rcases hm4 with k | k <;> omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.1 hV
  have hd : 0 < G.degree u := by rw [hcub u]; norm_num
  obtain ⟨v, hv⟩ := (G.degree_pos_iff_exists_adj u).1 hd
  have key := ham_mod4 hconn hcub col hm hv
  have hq : (m ^ 2 + m + 2) % 4 = 0 := by
    rw [quad_mod4]
    rcases hm4 with k | k <;> rw [k] <;> norm_num
  have : hc G ((Finset.univ.erase u).erase v) * (m ^ 2 + m + 2) ≡ 0 [MOD 4] := by
    have := Nat.ModEq.mul_left (hc G ((Finset.univ.erase u).erase v))
      (show m ^ 2 + m + 2 ≡ 0 [MOD 4] from hq)
    simpa using this
  exact (Nat.modEq_zero_iff_dvd).1 (key.trans this)

/-- **Corollary R14, part 1 (second half).** If the number of vertices is congruent to 0 or 6
modulo 8, then `HC(G) ≡ 2 HC(G − u − v)` modulo 4 for every edge `uv`: `HC(G) ≡ 2 (mod 4)`
exactly when `π(G) = 1`. -/
theorem ham_mod4_two {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool) {m : ℕ}
    (hm : Fintype.card V = 2 * m) (hm4 : m % 4 = 0 ∨ m % 4 = 3) {u v : V} (huv : G.Adj u v) :
    hc G Finset.univ ≡ 2 * hc G ((Finset.univ.erase u).erase v) [MOD 4] := by
  have key := ham_mod4 hconn hcub col hm huv
  have hq : m ^ 2 + m + 2 ≡ 2 [MOD 4] := by
    unfold Nat.ModEq
    rw [quad_mod4]
    rcases hm4 with k | k <;> rw [k] <;> norm_num
  have := Nat.ModEq.mul_left (hc G ((Finset.univ.erase u).erase v)) hq
  rw [mul_comm _ 2] at this
  exact key.trans this

end Research.Projects.HamiltonianCyclesMod4

end
