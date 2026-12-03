/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib

/-!
  Results R1 and R2 of `projects/hamiltonian-cycle-count/results.md` (Lemmas 4 and 5 of the
  round 10 notes `papers/hamiltonian-cycle-count.md` of tgergo1/hamiltonian-cycle-in-polynomial-time).

  * `sign_eq_inv`: on a finite linear order the sign of a permutation is `(-1)` to the number of
    its inversions.
  * Lemma 4 (`signed_sum`): over the cycle covers `σ` of a digraph and the `σ`-invariant sets `U`
    that avoid the root `r`, the sum of `(-1)^(|U| + inv(σ|U))` is the number of cycle covers with
    a single cycle. Also `neg_one_pow_inv_restrict`: `(-1)^(|U| + inv(σ|U)) = (-1)^κ(σ, U)` in
    the form `(-1)^|U| · sign(σ|U)`, and the cancellation for any weight on the covers
    (`signed_sum_weighted`).
  * Lemma 5 (`inv_split`): for a finite set of arcs and clusters that are intervals, the number of
    inversions is the sum of the local terms and of `N(a,c) N(b,d)` over `a < b`, `c > d`.
-/

@[expose] public noncomputable section

namespace Research.Projects.HamiltonianCycleCount.CycleCount

open Equiv Equiv.Perm Finset

set_option linter.unusedSectionVars false

/-! ### The sign of a permutation counts its inversions -/

section sign

theorem signAux_eq_sign {n : ℕ} (σ : Perm (Fin n)) : signAux σ = sign σ := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : Subsingleton (Perm (Fin n)) := by
      interval_cases n <;> infer_instance
    rw [Subsingleton.elim σ 1, signAux_one, Perm.sign_one]
  · let s : Perm (Fin n) →* ℤˣ := MonoidHom.mk' signAux signAux_mul
    have hs : Function.Surjective s := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, signAux_one n⟩
      · exact ⟨swap ⟨0, by omega⟩ ⟨1, by omega⟩, signAux_swap (by simp [Fin.ext_iff])⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h
    exact congrArg (fun f : Perm (Fin n) →* ℤˣ => f σ) (eq_sign_of_surjective_hom hs)

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The inversions of `σ`: pairs `i < j` with `σ j < σ i`. -/
def invs (σ : Perm α) : Finset (α × α) := univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

theorem sign_eq_inv (σ : Perm α) : sign σ = (-1) ^ (invs σ).card := by
  set e := monoEquivOfFin α rfl
  have h1 := sign_symm_trans_trans σ e.toEquiv.symm
  rw [Equiv.symm_symm] at h1
  rw [← h1, ← signAux_eq_sign]
  unfold signAux
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have key : ∀ x : (Σ _ : Fin (Fintype.card α), Fin (Fintype.card α)), x.2 < x.1 →
      (((e.toEquiv.trans σ).trans e.toEquiv.symm) x.1 ≤ ((e.toEquiv.trans σ).trans e.toEquiv.symm) x.2
        ↔ σ (e x.1) < σ (e x.2)) := by
    intro x hx
    have hne : σ (e x.1) ≠ σ (e x.2) := fun h => (ne_of_gt hx) (e.injective (σ.injective h))
    show e.symm (σ (e x.1)) ≤ e.symm (σ (e x.2)) ↔ _
    rw [e.symm.le_iff_le]
    exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  refine Finset.card_nbij' (fun x => (e x.2, e x.1)) (fun p => ⟨e.symm p.2, e.symm p.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_finPairsLT] at hx
    rw [Finset.mem_coe, invs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, e.strictMono hx.1, (key x hx.1).1 hx.2⟩
  · intro p hp
    rw [Finset.mem_coe, invs, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_finPairsLT]
    have hlt : e.symm p.1 < e.symm p.2 := (e.symm.lt_iff_lt).2 hp.2.1
    refine ⟨hlt, (key ⟨e.symm p.2, e.symm p.1⟩ hlt).2 ?_⟩
    simpa using hp.2.2
  · intro x _; simp
  · intro p _; simp

end sign

/-! ### Restricting a permutation to an invariant set -/

section restrict

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `U` is invariant under `σ`. -/
def Inv (σ : Perm V) (U : Finset V) : Prop := ∀ v ∈ U, σ v ∈ U

theorem inv_iff {σ : Perm V} {U : Finset V} (h : Inv σ U) (v : V) : σ v ∈ U ↔ v ∈ U := by
  have himg : U.image σ = U :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact h y hy)
      (by rw [Finset.card_image_of_injective _ σ.injective])
  constructor
  · intro hv
    rw [← himg] at hv
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hv
    rwa [← σ.injective e]
  · exact h v

/-- `σ` on `U`, the identity elsewhere. -/
def restr (σ : Perm V) (U : Finset V) (h : Inv σ U) : Perm V :=
  ofSubtype (σ.subtypePerm (p := (· ∈ U)) (inv_iff h))

theorem restr_apply (σ : Perm V) (U : Finset V) (h : Inv σ U) (v : V) :
    restr σ U h v = if v ∈ U then σ v else v := by
  unfold restr
  split_ifs with hv
  · rw [ofSubtype_apply_of_mem _ hv]; rfl
  · exact ofSubtype_apply_of_not_mem _ hv

theorem restr_union (σ : Perm V) {A B : Finset V} (hA : Inv σ A) (hB : Inv σ B)
    (hAB : Disjoint A B) (hU : Inv σ (A ∪ B)) :
    restr σ (A ∪ B) hU = restr σ A hA * restr σ B hB := by
  ext v
  simp only [Perm.mul_apply, restr_apply, Finset.mem_union]
  by_cases hb : v ∈ B
  · have ha : v ∉ A := Finset.disjoint_right.1 hAB hb
    have ha' : σ v ∉ A := Finset.disjoint_right.1 hAB (hB v hb)
    simp [hb, ha, ha']
  · by_cases ha : v ∈ A <;> simp [ha, hb]

theorem sign_restr (σ : Perm V) (U : Finset V) (h : Inv σ U) :
    sign (restr σ U h) = sign (σ.subtypePerm (p := (· ∈ U)) (inv_iff h)) :=
  sign_ofSubtype _

theorem inv_pow {σ : Perm V} {U : Finset V} (h : Inv σ U) (k : ℕ) : ∀ v ∈ U, (σ ^ k) v ∈ U := by
  induction k with
  | zero => intro v hv; simpa using hv
  | succ k ih => intro v hv; rw [pow_succ', Perm.mul_apply]; exact h _ (ih v hv)

/-- The orbit of `w`. -/
def orbit (σ : Perm V) (w : V) : Finset V := univ.filter (σ.SameCycle w)

theorem inv_orbit (σ : Perm V) (w : V) : Inv σ (orbit σ w) := by
  intro v hv
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact sameCycle_apply_right.2 hv

/-- An invariant set contains the orbit of each of its points. -/
theorem orbit_subset {σ : Perm V} {U : Finset V} (h : Inv σ U) {v : V} (hv : v ∈ U) :
    orbit σ v ⊆ U := by
  intro y hy
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
  rw [← hk]; exact inv_pow h k v hv

theorem orbit_eq_of_mem {σ : Perm V} {w v : V} (hv : v ∈ orbit σ w) : orbit σ v = orbit σ w := by
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  ext y
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => hv.trans h, fun h => hv.symm.trans h⟩

/-- An invariant set contains an orbit or misses it. -/
theorem orbit_subset_or_disjoint {σ : Perm V} {U : Finset V} (h : Inv σ U) (w : V) :
    orbit σ w ⊆ U ∨ Disjoint U (orbit σ w) := by
  by_cases hd : Disjoint U (orbit σ w)
  · exact Or.inr hd
  · left
    obtain ⟨v, hvU, hvC⟩ := Finset.not_disjoint_iff.1 hd
    rw [← orbit_eq_of_mem hvC]
    exact orbit_subset h hvU

theorem restr_orbit (σ : Perm V) (w : V) : restr σ (orbit σ w) (inv_orbit σ w) = σ.cycleOf w := by
  ext v
  rw [restr_apply, cycleOf_apply]
  simp [orbit]

theorem sign_restr_orbit (σ : Perm V) (w : V) :
    sign (restr σ (orbit σ w) (inv_orbit σ w)) = -(-1) ^ (orbit σ w).card := by
  rw [restr_orbit]
  by_cases hw : σ w = w
  · rw [(cycleOf_eq_one_iff σ).2 hw, Perm.sign_one]
    have : orbit σ w = {w} := by
      ext y
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (h.eq_of_left hw).symm, fun h => h ▸ SameCycle.refl _ _⟩
    rw [this, Finset.card_singleton, pow_one, neg_neg]
  · rw [(isCycle_cycleOf σ hw).sign]
    congr 3
    ext y
    rw [mem_support_cycleOf_iff]
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_support]
    exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩

end restrict

/-! ### Lemma 4: the cancellation -/

section cancel

open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The inversions of `σ` inside `U`: pairs `i < j` of `U` with `σ j < σ i`. -/
def invU (σ : Perm V) (U : Finset V) : Finset (V × V) :=
  (U ×ˢ U).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

theorem sign_restr_eq_inv {σ : Perm V} {U : Finset V} (h : Inv σ U) :
    sign (restr σ U h) = (-1) ^ (invU σ U).card := by
  rw [sign_restr]
  trans (-1) ^ (invs (σ.subtypePerm (p := (· ∈ U)) (inv_iff h))).card
  · convert sign_eq_inv _
  congr 1
  refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [invs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [invU, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨p.1.2, p.2.2⟩, hp.1, hp.2⟩
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  · intro q hq
    simp only [invU, Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), ?_, rfl⟩
    simp only [invs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.2.1, hq.2.2⟩

/-- The term of `(σ, U)` in Lemma 4: `(-1)^(|U| + inv(σ|U))`. -/
def wt (σ : Perm V) (U : Finset V) : ℤ := (-1) ^ (U.card + (invU σ U).card)

/-- `(-1)^(|U| + inv(σ|U)) = (-1)^|U| · sign(σ|U)`. -/
theorem wt_eq {σ : Perm V} {U : Finset V} (h : Inv σ U) :
    wt σ U = (((-1 : ℤˣ) ^ U.card * sign (restr σ U h) : ℤˣ) : ℤ) := by
  rw [sign_restr_eq_inv, wt, pow_add]
  push_cast
  rfl

theorem inv_union {σ : Perm V} {A B : Finset V} (hA : Inv σ A) (hB : Inv σ B) : Inv σ (A ∪ B) := by
  intro v hv
  rcases Finset.mem_union.1 hv with h | h
  · exact Finset.mem_union_left _ (hA v h)
  · exact Finset.mem_union_right _ (hB v h)

theorem wt_union_orbit {σ : Perm V} {U : Finset V} (hU : Inv σ U) (w : V)
    (hd : Disjoint U (orbit σ w)) : wt σ (U ∪ orbit σ w) = -wt σ U := by
  have hUC := inv_union hU (inv_orbit σ w)
  rw [wt_eq hUC, wt_eq hU, restr_union σ hU (inv_orbit σ w) hd hUC, map_mul, sign_restr_orbit,
    Finset.card_union_of_disjoint hd]
  push_cast
  have hc : ((-1 : ℤ) ^ (orbit σ w).card) * (-1) ^ (orbit σ w).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [pow_add]
  linear_combination (-((-1 : ℤ) ^ U.card) * ((sign (restr σ U hU) : ℤˣ) : ℤ)) * hc

theorem inv_symmDiff {σ : Perm V} {U : Finset V} (hU : Inv σ U) (w : V) :
    Inv σ (U ∆ orbit σ w) := by
  intro v hv
  rw [Finset.mem_symmDiff] at hv ⊢
  have hC := inv_iff (inv_orbit σ w) v
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hU v h1, fun h => h2 (hC.1 h)⟩
  · exact Or.inr ⟨hC.2 h1, fun h => h2 ((inv_iff hU v).1 h)⟩

open scoped Classical in
/-- The `σ`-invariant sets that avoid the root. -/
noncomputable def invSets (σ : Perm V) (r : V) : Finset (Finset V) :=
  univ.filter fun U => r ∉ U ∧ Inv σ U

/-- The inner sum of Lemma 4: `1` if `σ` is a single cycle, else `0`. -/
theorem inner_sum (σ : Perm V) (r : V) :
    ∑ U ∈ invSets σ r, wt σ U = if ∀ v, σ.SameCycle r v then 1 else 0 := by
  classical
  split_ifs with hone
  · have : invSets σ r = {∅} := by
      ext U
      simp only [invSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hU⟩
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.nonempty_of_ne_empty hne
        have hrv : r ∈ orbit σ v := by
          simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hone v).symm
        exact hr (orbit_subset hU hv hrv)
      · rintro rfl
        exact ⟨Finset.notMem_empty r, fun v hv => absurd hv (Finset.notMem_empty v)⟩
    rw [this, Finset.sum_singleton]
    simp [wt, invU]
  · push Not at hone
    obtain ⟨w, hw⟩ := hone
    have hrC : r ∉ orbit σ w := by
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hw h.symm
    have hwC : w ∈ orbit σ w := by simp [orbit, SameCycle.refl]
    refine Finset.sum_involution (fun U _ => U ∆ orbit σ w) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [invSets, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      rcases orbit_subset_or_disjoint hU.2 w with hsub | hd
      · have e1 : U ∆ orbit σ w = U \ orbit σ w := by
          ext v; rw [Finset.mem_symmDiff, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact h
            · exact absurd (hsub h1) h2
          · exact Or.inl
        have hinv' : Inv σ (U \ orbit σ w) := e1 ▸ inv_symmDiff hU.2 w
        have := wt_union_orbit hinv' w Finset.sdiff_disjoint
        rw [Finset.sdiff_union_of_subset hsub] at this
        rw [e1, this]; ring
      · have e1 : U ∆ orbit σ w = U ∪ orbit σ w := by
          ext v; rw [Finset.mem_symmDiff, Finset.mem_union]
          constructor
          · rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl ⟨h, Finset.disjoint_left.1 hd h⟩
            · exact Or.inr ⟨h, Finset.disjoint_right.1 hd h⟩
        rw [e1, wt_union_orbit hU.2 w hd]; ring
    · intro U _ _ h
      have := symmDiff_eq_left.1 h
      rw [this] at hwC
      exact Finset.notMem_empty w hwC
    · intro U hU
      simp only [invSets, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      refine ⟨?_, inv_symmDiff hU.2 w⟩
      rw [Finset.mem_symmDiff]
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hU.1 h
      · exact hrC h
    · intro U _
      exact symmDiff_symmDiff_cancel_right _ _

open scoped Classical in
/-- **Lemma 4 (round 10)**, with any weight on the covers: over the cycle covers `σ` of the digraph
`Adj` and the `σ`-invariant sets `U` avoiding the root, `Σ w(σ) (-1)^(|U| + inv(σ|U))` is the sum of
`w(σ)` over the covers with a single cycle. -/
theorem signed_sum_weighted (Adj : V → V → Prop) (r : V) (w : Perm V → ℤ) :
    ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ v, Adj v (σ v)), w σ * ∑ U ∈ invSets σ r, wt σ U =
      ∑ σ ∈ univ.filter (fun σ : Perm V => (∀ v, Adj v (σ v)) ∧ ∀ v, σ.SameCycle r v), w σ := by
  simp_rw [inner_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]

open scoped Classical in
/-- **Lemma 4 (round 10).** The signed sum is the number of cycle covers with a single cycle. -/
theorem signed_sum (Adj : V → V → Prop) (r : V) :
    ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ v, Adj v (σ v)), ∑ U ∈ invSets σ r, wt σ U =
      ((univ.filter fun σ : Perm V => (∀ v, Adj v (σ v)) ∧ ∀ v, σ.SameCycle r v).card : ℤ) := by
  have := signed_sum_weighted Adj r (fun _ => 1)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

end cancel

/-! ### Lemma 5: the inversions split between clusters -/

section split

variable {V : Type*} [LinearOrder V] [DecidableEq V] {g : ℕ} (cl : V → Fin g) (A : Finset (V × V))

/-- The inversions of a set of arcs `(tail, head)`: pairs with tails `i < j` and heads in the
opposite order. -/
def invA : Finset ((V × V) × (V × V)) := (A ×ˢ A).filter fun pq => pq.1.1 < pq.2.1 ∧ pq.2.2 < pq.1.2

/-- `N(a, c)`: the arcs with tail in cluster `a` and head in cluster `c`. -/
def N (a c : Fin g) : ℕ := (A.filter fun p => cl p.1 = a ∧ cl p.2 = c).card

/-- The local term of cluster `a`: inversions with both heads in `a`, and pairs with tails `i < j`
both in `a` whose heads lie in clusters in the opposite order. -/
def loc (a : Fin g) : ℕ :=
  ((invA A).filter fun pq => cl pq.1.2 = a ∧ cl pq.2.2 = a).card +
    ((A ×ˢ A).filter fun pq => pq.1.1 < pq.2.1 ∧ cl pq.1.1 = a ∧ cl pq.2.1 = a ∧
      cl pq.2.2 < cl pq.1.2).card

/-- **Lemma 5 (round 10).** If the clusters are intervals (`cl` monotone), the number of inversions
is `Σ_a loc_a + Σ_{a<b} Σ_{c>d} N(a,c) N(b,d)`. -/
theorem inv_split (hcl : Monotone cl) :
    (invA A).card = ∑ a, loc cl A a +
      ∑ ab ∈ univ.filter (fun ab : Fin g × Fin g => ab.1 < ab.2),
        ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1), N cl A ab.1 cd.1 * N cl A ab.2 cd.2 := by
  classical
  -- split by: heads in one cluster; else tails in one cluster; else neither
  rw [← Finset.card_filter_add_card_filter_not (s := invA A) (fun pq => cl pq.1.2 = cl pq.2.2),
    ← Finset.card_filter_add_card_filter_not (s := (invA A).filter fun pq => ¬cl pq.1.2 = cl pq.2.2)
      (fun pq => cl pq.1.1 = cl pq.2.1)]
  have e1 : ((invA A).filter fun pq => cl pq.1.2 = cl pq.2.2).card =
      ∑ a, ((invA A).filter fun pq => cl pq.1.2 = a ∧ cl pq.2.2 = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pq => cl pq.1.2) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun pq _ => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  have e2 : (((invA A).filter fun pq => ¬cl pq.1.2 = cl pq.2.2).filter
      fun pq => cl pq.1.1 = cl pq.2.1).card =
      ∑ a, ((A ×ˢ A).filter fun pq => pq.1.1 < pq.2.1 ∧ cl pq.1.1 = a ∧ cl pq.2.1 = a ∧
        cl pq.2.2 < cl pq.1.2).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pq => cl pq.1.1) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.filter_filter, invA]
    congr 1
    refine Finset.filter_congr fun pq _ => ?_
    constructor
    · rintro ⟨⟨⟨⟨h1, h1'⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h5, h4.symm.trans h5, lt_of_le_of_ne (hcl h1'.le) (Ne.symm h3)⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨⟨h1, hcl.reflect_lt h4⟩, (ne_of_lt h4).symm⟩, h2.trans h3.symm⟩, h2⟩
  have e3 : (((invA A).filter fun pq => ¬cl pq.1.2 = cl pq.2.2).filter
      fun pq => ¬cl pq.1.1 = cl pq.2.1).card =
      ∑ ab ∈ univ.filter (fun ab : Fin g × Fin g => ab.1 < ab.2),
        ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
          N cl A ab.1 cd.1 * N cl A ab.2 cd.2 := by
    rw [← Finset.sum_product']
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pq => ((cl pq.1.1, cl pq.2.1), (cl pq.1.2, cl pq.2.2)))
      (t := (univ.filter (fun ab : Fin g × Fin g => ab.1 < ab.2)) ×ˢ
        (univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1)))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [N, N, ← Finset.card_product]
      congr 1
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, invA, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨⟨⟨hp, hq⟩, -⟩, -⟩, -⟩, he⟩
        subst he
        exact ⟨⟨hp, rfl, rfl⟩, hq, rfl, rfl⟩
      · rintro ⟨⟨hp, ha, hc⟩, hq, hb, hd⟩
        have h1 : cl p.1 < cl q.1 := by rw [ha, hb]; exact hx.1
        have h2 : cl q.2 < cl p.2 := by rw [hc, hd]; exact hx.2
        refine ⟨⟨⟨⟨⟨hp, hq⟩, hcl.reflect_lt h1, hcl.reflect_lt h2⟩, (ne_of_lt h2).symm⟩,
          ne_of_lt h1⟩, ?_⟩
        rw [ha, hb, hc, hd]
    · intro pq hpq
      simp only [Finset.mem_coe, Finset.mem_filter, invA, Finset.mem_product,
        Finset.mem_univ, true_and] at hpq ⊢
      obtain ⟨⟨⟨-, h1, h2⟩, h3⟩, h4⟩ := hpq
      exact ⟨lt_of_le_of_ne (hcl h1.le) h4, lt_of_le_of_ne (hcl h2.le) (Ne.symm h3)⟩
  rw [e1, e2, e3, ← add_assoc, ← Finset.sum_add_distrib]
  rfl

end split

/-! ### Lemmas 4 and 5 together -/

section together

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The arcs `(v, σ v)` of `σ` with tail in `U`. -/
def arcs (σ : Perm V) (U : Finset V) : Finset (V × V) := U.image fun v => (v, σ v)

theorem card_invU (σ : Perm V) (U : Finset V) : (invU σ U).card = (invA (arcs σ U)).card := by
  refine Finset.card_bij (fun p _ => ((p.1, σ p.1), (p.2, σ p.2))) ?_ ?_ ?_
  · intro p hp
    simp only [invU, Finset.mem_filter, Finset.mem_product] at hp
    simp only [invA, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.1 e.2.1
  · rintro ⟨p, q⟩ hpq
    simp only [invA, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hpq
    obtain ⟨⟨⟨v, hv, e1⟩, ⟨w, hw, e2⟩⟩, h⟩ := hpq
    refine ⟨(v, w), ?_, ?_⟩
    · simp only [invU, Finset.mem_filter, Finset.mem_product]
      subst e1 e2
      exact ⟨⟨hv, hw⟩, h⟩
    · subst e1 e2; rfl

open scoped Classical in
/-- **Lemmas 4 and 5 (round 10).** For clusters that are intervals (`cl` monotone), the sum over
the cycle covers `σ` of `Adj` and the `σ`-invariant sets `U` avoiding `r` of
`(-1)^(|U| + Σ_a loc_a + Σ_{a<b} Σ_{c>d} N(a,c) N(b,d))`, all counts taken over the arcs of `σ`
with tail in `U`, is the number of cycle covers with a single cycle. -/
theorem signed_sum_clusters (Adj : V → V → Prop) (r : V) {g : ℕ} (cl : V → Fin g)
    (hcl : Monotone cl) :
    ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ v, Adj v (σ v)), ∑ U ∈ invSets σ r,
      (-1 : ℤ) ^ (U.card + ∑ a, loc cl (arcs σ U) a +
        ∑ ab ∈ univ.filter (fun ab : Fin g × Fin g => ab.1 < ab.2),
          ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
            N cl (arcs σ U) ab.1 cd.1 * N cl (arcs σ U) ab.2 cd.2) =
      ((univ.filter fun σ : Perm V => (∀ v, Adj v (σ v)) ∧ ∀ v, σ.SameCycle r v).card : ℤ) := by
  rw [← signed_sum Adj r]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun U _ => ?_
  rw [wt, card_invU, inv_split cl _ hcl, add_assoc]

end together

end Research.Projects.HamiltonianCycleCount.CycleCount

end
