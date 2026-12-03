/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.Consequences

/-!
# The second statement of Lemma R11

For an edge `uv` with the other neighbours `y1, y2` of `u` and `x1, x2` of `v`, the
Hamiltonian cycles that avoid `uv` are of two kinds: walking from `u` through `y1`, the cycle
reaches `x1` first (`R_1`) or `x2` first (`R_2`). Without `u` and `v` such a cycle is a pair of
paths that cover `G − u − v`, counted by `Cv`. Lemma R11 says `R_1 ≡ R_2 ≡ m · π(G)` modulo 2.

The proof uses the colourings of the module `Kempe`: a colouring whose first two matchings form one
cycle through `u` and `v` is a Hamiltonian cycle of the kind `R_1` (`bridge_D`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public noncomputable section

open Classical Finset

namespace Research.Projects.HamiltonianCyclesMod4

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {B : Finset V} {col : V → Bool}
  {u v w x z t a b a1 a2 b1 b2 x1 x2 y1 y2 : V} {p q r : V → V} {l : List V}

/-- **Lemma R11, second statement, on colourings.** Among the edge colourings with prescribed
colours at `u` and `v`, the number of those whose first two matchings form one cycle is
congruent to `m + 1` times the number of those whose last two matchings form a Hamiltonian
cycle plus the number of those whose first and third matchings do. -/
theorem colour_count2 {m : ℕ} (h : CB H B col) (hm : B.card = 2 * m) (hu : u ∈ B) (hv : v ∈ B)
    (hcv : col v = false) :
    {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        (gamP col φ.1 φ.2.1).SameCycle u v}.ncard ≡
      (m + 1) * {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
          Fx B u v (gamP col φ.2.1 φ.2.2)}.ncard +
        {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.2)}.ncard
      [MOD 2] := by
  have key := colour_count (u := u) (v := v) (x1 := x1) (x2 := x2) (y1 := y1) (y2 := y2)
    h hm hu hv hcv
  have h2 : (NN H B u v y1 y2 v x1 x2 u).ncard ≡
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.2.1 φ.2.2)}.ncard [MOD 2] := by
    simpa using count_A (u := u) (v := v) h (fun _ => True) y1 y2 v x1 x2 u
  have h7 : (NN H B u v y1 y2 v x1 x2 u).ncard ≡
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.1 φ.2.1)}.ncard [MOD 2] := by
    simpa using count_C (u := u) (v := v) h (fun _ => True) y1 y2 v x1 x2 u
  have h8 := ncard_split {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
      Fx B u v (gamP col φ.1 φ.2.1)} (Set.toFinite _)
    (fun φ : Tri V => (gamP col φ.1 φ.2.1).SameCycle u v)
  have e1 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.1 φ.2.1)} ∧ (gamP col x.1 x.2.1).SameCycle u v} =
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        (gamP col φ.1 φ.2.1).SameCycle u v} := by
    ext x; simp only [Set.mem_ofPred_eq]; tauto
  have e2 : {x : Tri V | x ∈ {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧
        Fx B u v (gamP col φ.1 φ.2.1)} ∧ ¬ (gamP col x.1 x.2.1).SameCycle u v} =
      {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        ¬ (gamP col φ.1 φ.2.1).SameCycle u v} := by
    ext x; simp only [Set.mem_ofPred_eq]; tauto
  rw [e1, e2] at h8
  rw [add_mul, one_mul]
  unfold Nat.ModEq at *
  omega

/-- **Bridge D.** The colourings whose first two matchings form one cycle are the pairs of
paths that cover `G − u − v` and join `y1` to `x1` and `x2` to `y2`: the Hamiltonian cycle
`u, y1, …, x1, v, x2, …, y2` avoids the edge `uv`. -/
theorem bridge_D (h : CB H B col) (hu : u ∈ B) (hv : v ∈ B) (hcu : col u = true)
    (hcv : col v = false) (hNu : nb H B u = {v, y1, y2}) (hNv : nb H B v = {u, x1, x2})
    (huv : u ≠ v) (hvy1 : v ≠ y1) (hvy2 : v ≠ y2) :
    {φ : Tri V | φ ∈ NN H B u v y1 y2 v x1 x2 u ∧ Fx B u v (gamP col φ.1 φ.2.1) ∧
        (gamP col φ.1 φ.2.1).SameCycle u v}.ncard =
      Cv H ((B.erase u).erase v) y1 x1 x2 y2 := by
  have adj_uy1 : H.Adj u y1 := nb_adj (show y1 ∈ nb H B u by rw [hNu]; simp)
  have adj_uy2 : H.Adj u y2 := nb_adj (show y2 ∈ nb H B u by rw [hNu]; simp)
  have adj_vx1 : H.Adj v x1 := nb_adj (show x1 ∈ nb H B v by rw [hNv]; simp)
  have adj_vx2 : H.Adj v x2 := nb_adj (show x2 ∈ nb H B v by rw [hNv]; simp)
  unfold Cv
  apply ncard_eq_of_rel' _ _ (fun (φ : Tri V) (pr : List V × List V) =>
    gamP col φ.1 φ.2.1 = (u :: (pr.1 ++ v :: pr.2)).formPerm)
  · -- from a colouring to a pair of paths
    rintro ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, e1, e2, e3, e4, e5, e6⟩, hF, hS⟩
    dsimp only at *
    have gu := gam_true h ha hb hcu
    have gv := gam_false h ha hb hcv
    rw [e1, e2] at gu
    rw [e5, e4] at gv
    have hgu : gamP col fa fb u ≠ u := gamP_ne h ha hb hu
    have hcyc := isCycle_of_Fx h ha hb hu hF hS
    obtain ⟨l0, hL, hh, hlast⟩ := cyc_struct (gamP col fa fb) u hgu
    rw [gu.1] at hh
    rw [gu.2] at hlast
    have hvl : v ∈ l0 := by
      have : v ∈ (gamP col fa fb).toList u := (mem_toList h ha hb hu).2 hS
      rw [hL, List.mem_cons] at this
      exact this.resolve_left (Ne.symm huv)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hvl
    have hfp : (u :: (l1 ++ v :: l2)).formPerm = gamP col fa fb := by
      rw [← hL, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq hgu]
    have hnd : (u :: (l1 ++ v :: l2)).Nodup := hL ▸ Equiv.Perm.nodup_toList (gamP col fa fb) u
    have hcov : ∀ z, z ∈ u :: (l1 ++ v :: l2) ↔ z ∈ B := by
      intro z
      rw [← hL, mem_toList h ha hb hu]
      constructor
      · exact sameCycle_mem h ha hb hu
      · intro hz
        rcases hF z hz with k | k
        · exact k
        · exact hS.trans k
    have hch : (u :: (l1 ++ v :: l2)).IsChain H.Adj := hL ▸ toList_chain h ha hb hu
    have hnd2 := List.nodup_cons.1 hnd
    have hnd3 := List.nodup_append.1 hnd2.2
    have hnd4 := List.nodup_cons.1 hnd3.2.1
    have hch2 := List.isChain_append.1 (List.isChain_cons.1 hch).2
    have hl1 : l1 ≠ [] := by
      rintro rfl
      simp at hh
      exact hvy1 hh
    have hl2 : l2 ≠ [] := by
      rintro rfl
      rw [List.getLast?_concat] at hlast
      exact hvy2 (Option.some.inj hlast)
    refine ⟨(l1, l2), ⟨?_, ?_, hch2.1, (List.isChain_cons.1 hch2.2.1).2, ?_, ?_, ?_, ?_⟩,
      hfp.symm⟩
    · exact List.nodup_append.2 ⟨hnd3.1, hnd4.2, fun a ha' b hb' =>
        hnd3.2.2 a ha' b (List.mem_cons_of_mem _ hb')⟩
    · ext z
      rw [List.mem_toFinset, List.mem_append]
      simp only [Finset.mem_erase]
      constructor
      · rintro (hz | hz)
        · refine ⟨?_, ?_, (hcov z).1 (by simp [hz])⟩
          · rintro rfl
            exact hnd3.2.2 z hz z (by simp) rfl
          · rintro rfl
            exact hnd2.1 (by simp [hz])
        · refine ⟨?_, ?_, (hcov z).1 (by simp [hz])⟩
          · rintro rfl
            exact hnd4.1 hz
          · rintro rfl
            exact hnd2.1 (by simp [hz])
      · rintro ⟨k1, k2, k3⟩
        have := (hcov z).2 k3
        simp only [List.mem_cons, List.mem_append] at this
        rcases this with k | k | k | k
        · exact absurd k k2
        · exact Or.inl k
        · exact absurd k k1
        · exact Or.inr k
    · rw [List.head?_append_of_ne_nil _ hl1] at hh
      exact hh
    · obtain ⟨l', e', rfl⟩ := exists_concat hl1
      have k := formPerm_mid (u :: l') l2 e' v (by simpa using hnd)
      have k' : (u :: (l' ++ [e'] ++ v :: l2)).formPerm e' = v := by simpa using k
      rw [hfp] at k'
      have : e' = x1 := by
        rw [← gv.2]; exact Equiv.Perm.eq_inv_iff_eq.2 k'
      rw [this]; simp
    · obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl2
      have k := formPerm_mid (u :: l1) l' v c (by simpa using hnd)
      have k' : (u :: (l1 ++ v :: c :: l')).formPerm v = c := by simpa using k
      rw [hfp, gv.1] at k'
      rw [k']; simp
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v l2),
        List.getLast?_cons_of_ne_nil hl2] at hlast
      exact hlast
  · -- from a pair of paths to a colouring
    rintro ⟨l1, l2⟩ hT
    obtain ⟨hnd, hcov, ch1, ch2, hh1, hlast1, hh2, hlast2⟩ := hT
    dsimp only at *
    have memW : ∀ z, z ∈ l1 ++ l2 ↔ z ∈ (B.erase u).erase v := fun z => by
      rw [← hcov, List.mem_toFinset]
    have hnd' := List.nodup_append.1 hnd
    have hl1 : l1 ≠ [] := ne_nil_of_head? hh1
    have hl2 : l2 ≠ [] := ne_nil_of_head? hh2
    have u1 : u ∉ l1 := fun hm => by
      have := (memW u).1 (List.mem_append_left _ hm); simp at this
    have u2 : u ∉ l2 := fun hm => by
      have := (memW u).1 (List.mem_append_right _ hm); simp at this
    have v1 : v ∉ l1 := fun hm => by
      have := (memW v).1 (List.mem_append_left _ hm); simp at this
    have v2 : v ∉ l2 := fun hm => by
      have := (memW v).1 (List.mem_append_right _ hm); simp at this
    have nL : (u :: (l1 ++ v :: l2)).Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hnd'.1, List.nodup_cons.2 ⟨v2, hnd'.2.1⟩,
        ?_⟩⟩
      · simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨u1, huv, u2⟩
      · intro a ha b hb e
        subst e
        rcases List.mem_cons.1 hb with rfl | hb
        · exact v1 ha
        · exact hnd'.2.2 a ha a hb rfl
    have covL : ∀ z, z ∈ u :: (l1 ++ v :: l2) ↔ z ∈ B := by
      intro z
      simp only [List.mem_cons, List.mem_append]
      constructor
      · rintro (rfl | hz | rfl | hz)
        · exact hu
        · have := (memW z).1 (List.mem_append_left _ hz)
          simp only [Finset.mem_erase] at this
          exact this.2.2
        · exact hv
        · have := (memW z).1 (List.mem_append_right _ hz)
          simp only [Finset.mem_erase] at this
          exact this.2.2
      · intro hz
        by_cases k1 : z = u
        · exact Or.inl k1
        · by_cases k2 : z = v
          · exact Or.inr (Or.inr (Or.inl k2))
          · have := (memW z).2 (Finset.mem_erase.2 ⟨k2, Finset.mem_erase.2 ⟨k1, hz⟩⟩)
            rcases List.mem_append.1 this with k | k
            · exact Or.inr (Or.inl k)
            · exact Or.inr (Or.inr (Or.inr k))
    have lenL : 3 ≤ (u :: (l1 ++ v :: l2)).length := by
      have := List.length_pos_of_ne_nil hl1
      simp only [List.length_cons, List.length_append]
      omega
    have chL : (u :: (l1 ++ v :: l2)).IsChain H.Adj := by
      rw [List.isChain_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [List.head?_append_of_ne_nil _ hl1, hh1] at hy
        simp at hy
        subst hy
        exact adj_uy1
      · rw [List.isChain_append]
        refine ⟨ch1, ?_, fun x hx y hy => ?_⟩
        · rw [List.isChain_cons]
          refine ⟨fun y hy => ?_, ch2⟩
          rw [hh2] at hy
          simp at hy
          subst hy
          exact adj_vx2
        · rw [hlast1] at hx
          simp at hx hy
          subst hx hy
          exact adj_vx1.symm
    have hadj : ∀ w ∈ B, H.Adj w ((u :: (l1 ++ v :: l2)).formPerm w) := fun w hw =>
      formPerm_adj _ nL chL (by
        intro a b ka kb
        have ka' : a = u := by simpa using ka.symm
        rw [List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v l2),
          List.getLast?_cons_of_ne_nil hl2, hlast2] at kb
        rw [ka', ← Option.some.inj kb]
        exact adj_uy2.symm) ((covL w).2 hw)
    obtain ⟨⟨r, p, q⟩, hEC, hπ⟩ := ec_of_perm h (u :: (l1 ++ v :: l2)).formPerm hadj
      (fun w hw => (covL _).1 (List.formPerm_apply_mem_of_mem ((covL w).2 hw)))
      (fun w hw => List.formPerm_apply_of_notMem fun hm => hw ((covL w).1 hm))
      (fun w hw => formPerm_sq_ne _ nL lenL ((covL w).2 hw))
    dsimp only at hπ
    have hEC0 := hEC
    obtain ⟨hr, hp, hq, hd⟩ := hEC
    dsimp only at hr hp hq hd
    have gu := gam_true h hp hq hcu
    have gv := gam_false h hp hq hcv
    rw [hπ] at gu gv
    have πu : (u :: (l1 ++ v :: l2)).formPerm u = y1 := by
      obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl1
      have hc : c = y1 := by simpa using hh1
      subst hc
      exact List.formPerm_apply_head u c _ nL
    have πv : (u :: (l1 ++ v :: l2)).formPerm v = x2 := by
      obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl2
      have hc : c = x2 := by simpa using hh2
      subst hc
      have k := formPerm_mid (u :: l1) l' v c (by simpa using nL)
      simpa using k
    have πx1 : (u :: (l1 ++ v :: l2)).formPerm x1 = v := by
      obtain ⟨l', e', rfl⟩ := exists_concat hl1
      have he : e' = x1 := by simpa using hlast1
      subst he
      have k := formPerm_mid (u :: l') l2 e' v (by simpa using nL)
      simpa using k
    have lastL : (u :: (l1 ++ v :: l2)).getLast (List.cons_ne_nil u _) = y2 := by
      have := List.getLast?_eq_some_getLast (List.cons_ne_nil u (l1 ++ v :: l2))
      rw [List.getLast?_cons_of_ne_nil (by simp),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v l2),
        List.getLast?_cons_of_ne_nil hl2, hlast2] at this
      exact (Option.some.inj this).symm
    have πy2 : (u :: (l1 ++ v :: l2)).formPerm y2 = u := by
      have := List.formPerm_apply_getLast u (l1 ++ v :: l2)
      rwa [lastL] at this
    have pu : p u = y1 := gu.1.symm.trans πu
    have qu : q u = y2 := by
      rw [← gu.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πy2.symm
    have qv : q v = x2 := gv.1.symm.trans πv
    have pv : p v = x1 := by
      rw [← gv.2]; exact Equiv.Perm.inv_eq_iff_eq.2 πx1.symm
    have ru : r u = v := ec_third (φ := (r, p, q)) hEC0 hu
      (by rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pu qu
    have rv : r v = u := ec_third (φ := (r, p, q)) hEC0 hv
      (by rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) pv qv
    have hcy := List.isCycle_formPerm nL (by omega)
    refine ⟨(p, q, r), ⟨⟨⟨hp, hq, hr, fun w hw => ⟨(hd w hw).2.2, (hd w hw).1.symm,
      (hd w hw).2.1.symm⟩⟩, pu, qu, ru, pv, qv, rv⟩, ?_, ?_⟩, hπ⟩
    · intro z hz
      left
      rw [hπ]
      exact hcy.sameCycle (hadj u hu).ne' (hadj z hz).ne'
    · rw [hπ]
      exact hcy.sameCycle (hadj u hu).ne' (hadj v hv).ne'
  · -- the pair of paths is determined
    rintro φ - ⟨l1, l2⟩ hT ⟨l1', l2'⟩ hT' r1 r2
    obtain ⟨hnd, hcov, -, -, -, -, -, -⟩ := hT
    obtain ⟨hnd', hcov', -, -, -, -, -, -⟩ := hT'
    dsimp only at *
    have nu : ∀ {k1 k2 : List V}, (k1 ++ k2).toFinset = (B.erase u).erase v →
        (k1 ++ k2).Nodup → (u :: (k1 ++ v :: k2)).Nodup ∧ v ∉ k1 ∧ v ∉ k2 := by
      intro k1 k2 hc hn
      have memW : ∀ z, z ∈ k1 ++ k2 ↔ z ∈ (B.erase u).erase v := fun z => by
        rw [← hc, List.mem_toFinset]
      have hn' := List.nodup_append.1 hn
      have u1 : u ∉ k1 := fun hm => by
        have := (memW u).1 (List.mem_append_left _ hm); simp at this
      have u2 : u ∉ k2 := fun hm => by
        have := (memW u).1 (List.mem_append_right _ hm); simp at this
      have v1 : v ∉ k1 := fun hm => by
        have := (memW v).1 (List.mem_append_left _ hm); simp at this
      have v2 : v ∉ k2 := fun hm => by
        have := (memW v).1 (List.mem_append_right _ hm); simp at this
      refine ⟨List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hn'.1, List.nodup_cons.2 ⟨v2, hn'.2.1⟩,
        ?_⟩⟩, v1, v2⟩
      · simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨u1, huv, u2⟩
      · intro a ha b hb e
        subst e
        rcases List.mem_cons.1 hb with rfl | hb
        · exact v1 ha
        · exact hn'.2.2 a ha a hb rfl
    have k := nu hcov hnd
    have k' := nu hcov' hnd'
    have e := formPerm_inj_cons k.1 k'.1 (by simp) (by simp) (r1.symm.trans r2)
    obtain ⟨e1, -, e2⟩ := (List.append_cons_inj_of_notMem k.2.1 k.2.2).1 e
    rw [e1, e2]
  · -- the colouring is determined
    rintro ⟨l1, l2⟩ - ⟨fa, fb, fc⟩ ⟨⟨⟨ha, hb, hc, hd⟩, -⟩, -⟩ ⟨fa', fb', fc'⟩
      ⟨⟨⟨ha', hb', hc', hd'⟩, -⟩, -⟩ r1 r2
    dsimp only at *
    have hg : gamP col fa fb = gamP col fa' fb' := r1.trans r2.symm
    have := ec_ext (φ := (fc, fa, fb)) (φ' := (fc', fa', fb')) h
      ⟨hc, ha, hb, fun w hw => ⟨(hd w hw).2.1.symm, (hd w hw).2.2.symm, (hd w hw).1⟩⟩
      ⟨hc', ha', hb', fun w hw => ⟨(hd' w hw).2.1.symm, (hd' w hw).2.2.symm, (hd' w hw).1⟩⟩ hg
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, this.2.2, this.1⟩

lemma lemma9b_aux {m : ℕ} (h : CB H B col) (hu : u ∈ B) (hv : v ∈ B) (hcu : col u = true)
    (hNu : nb H B u = {v, y1, y2}) (hNv : nb H B v = {u, x1, x2}) (hvy1 : v ≠ y1)
    (hvy2 : v ≠ y2) (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) y1 x1 x2 y2 ≡
      (m + 1) * P H ((B.erase u).erase v) x2 y2 + P H ((B.erase u).erase v) x1 y1 [MOD 2] := by
  have adj_uv : H.Adj u v := nb_adj (show v ∈ nb H B u by rw [hNu]; simp)
  have hcv : col v = false := by
    have := h.bip u hu v hv adj_uv
    rw [hcu] at this
    cases hc : col v
    · rfl
    · exact absurd hc.symm this
  have key := colour_count2 (u := u) (v := v) (x1 := x1) (x2 := x2) (y1 := y1) (y2 := y2)
    h hm hu hv hcv
  rw [bridge_D h hu hv hcu hcv hNu hNv adj_uv.ne hvy1 hvy2,
    bridge_A h hu hv hcu hcv hNu hNv adj_uv.ne hvy2,
    ncard_rotB (fun g => Fx B u v g),
    bridge_A h hu hv hcu hcv (by rw [hNu, Finset.pair_comm y1 y2])
      (by rw [hNv, Finset.pair_comm x1 x2]) adj_uv.ne hvy1] at key
  rw [P_comm H _ y2 x2, P_comm H _ y1 x1] at key
  exact key

/-- **Lemma R11, second statement.** The pairs of paths that cover `G − u − v` and join `y1` to
`x1` and `x2` to `y2` (the Hamiltonian cycles `u, y1, …, x1, v, x2, …, y2` that avoid `uv`)
satisfy `R_1 ≡ (m + 1) · P(x2, y2) + P(x1, y1)` modulo 2. -/
theorem lemma9b {m : ℕ} (h : CB H B col) (c : Cfg (col := col) H B u v x1 x2 y1 y2)
    (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) y1 x1 x2 y2 ≡
      (m + 1) * P H ((B.erase u).erase v) x2 y2 + P H ((B.erase u).erase v) x1 y1 [MOD 2] := by
  have h' : CB H B (fun w => col w == col u) := by
    refine ⟨h.cubic, fun a ha b hb hab => ?_⟩
    have := h.bip a ha b hb hab
    cases h1 : col a <;> cases h2 : col b <;> cases h3 : col u <;> simp_all
  exact lemma9b_aux h' c.mu c.mv (by simp) c.hu c.hv c.vy1 c.vy2 hm

/-- **Lemma R11, second statement**, in the form of `results.md`: `R_1 ≡ m π(G)` modulo 2. -/
theorem lemma9_R1 {m : ℕ} (h : CB H B col) (hconn : Conn H B)
    (c : Cfg (col := col) H B u v x1 x2 y1 y2) (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) y1 x1 x2 y2 ≡ m * hc H ((B.erase u).erase v) [MOD 2] := by
  have l9 := lemma9b h c hm
  have p11 := P_pi h hconn c
  have p22 := P_pi h hconn c.swapXY
  have p22m := p22.mul_left m
  rw [add_mul, one_mul] at l9
  unfold Nat.ModEq at *
  omega

/-- **Lemma R11, second statement**: `R_2 ≡ m π(G)` modulo 2, for the Hamiltonian cycles
`u, y1, …, x2, v, x1, …, y2`. -/
theorem lemma9_R2 {m : ℕ} (h : CB H B col) (hconn : Conn H B)
    (c : Cfg (col := col) H B u v x1 x2 y1 y2) (hm : B.card = 2 * m) :
    Cv H ((B.erase u).erase v) y1 x2 x1 y2 ≡ m * hc H ((B.erase u).erase v) [MOD 2] := by
  have k := lemma9_R1 h hconn c.swapY hm
  rwa [Cv_swap, Cv_rev1, Cv_rev2] at k

section full

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Corollary R14, part 5, last sentence**: if `π(G) = 1` and `m` is odd, every edge `uv` is
avoided by Hamiltonian cycles of both kinds of Lemma R11. Here `y1, y2` are the other
neighbours of `u` and `x1, x2` those of `v`. -/
theorem odd_avoid (hconn : G.Connected) (hcub : ∀ v, G.degree v = 3) (col : G.Coloring Bool)
    {m : ℕ} (hm : Fintype.card V = 2 * m) (hmo : Odd m)
    (c : Cfg (col := col) G Finset.univ u v x1 x2 y1 y2)
    (hodd : Odd (hc G ((Finset.univ.erase u).erase v))) :
    0 < Cv G ((Finset.univ.erase u).erase v) y1 x1 x2 y2 ∧
      0 < Cv G ((Finset.univ.erase u).erase v) y1 x2 x1 y2 := by
  have h := CB_univ hcub col
  have hB : (Finset.univ : Finset V).card = 2 * m := by rw [Finset.card_univ, hm]
  have k1 := lemma9_R1 h (conn_univ hconn) c hB
  have k2 := lemma9_R2 h (conn_univ hconn) c hB
  have ho : Odd (m * hc G ((Finset.univ.erase u).erase v)) := hmo.mul hodd
  obtain ⟨j, hj⟩ := ho
  unfold Nat.ModEq at k1 k2
  constructor <;> omega

end full

end Research.Projects.HamiltonianCyclesMod4

end
