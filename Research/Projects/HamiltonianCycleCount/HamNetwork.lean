/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCycleCount.Network
public import Research.Projects.HamiltonianCycleCount.CycleCount

/-!
# Round 10, Lemma 6: the Hamiltonian network

A digraph on `Fin n` with arc set `A`, a root `r` and clusters `cl : Fin n → Fin g` (intervals:
`cl` monotone). Node `a` has one bit `use(e)` for every arc with an end in cluster `a` and one bit
`fl(v)` (is `v ∈ U`) for every vertex of `a`. `W_a` is `0` unless every vertex of `a` has exactly one
used arc out and one in, used arcs inside `a` join vertices with the same flavour and the root has
flavour `0`; otherwise `(-1)^(|U ∩ a| + loc_a)`. For `a < b`, `Ψ_ab` checks that the two nodes agree
on every arc between them (used, used with flavour 1) and gives the sign
`(-1)^(Σ_{c>d} N(a,c) N(b,d))`; it factors through `c_ab = 2|E_ab| + g` bits (node `a` sends its view
and its `g` parities `N(a,c) mod 2`).

`hamNet_value`: the value is the number of permutations `σ` with `(v, σ v) ∈ A` for all `v` and
all vertices in one cycle, by `CycleCount.signed_sum_clusters` (Lemmas 4 and 5). `hamNet_is`,
`hamNet_U`, `hamNet_is_deg`: Definition 2 of the ETH paper (all but the procedures) with `B = 1`,
`U ≤ 4|A| + g³`, `P = (6Δ+1)s + g² + 1`.
-/

@[expose] public noncomputable section

namespace Research.Projects.HamiltonianCycleCount.HamNetwork

open Research.Projects.HamiltonianCycleCount.Network Finset Research.Projects.HamiltonianCycleCount.CycleCount Equiv

open scoped Classical

variable {n g : ℕ} (cl : Fin n → Fin g) (A : Finset (Fin n × Fin n)) (r : Fin n)

/-! ### The settings of a node: one bit per arc with an end in the cluster, one per vertex -/

/-- The arcs in a fixed order: by tail, then by head. -/
noncomputable def arcL : List (Fin n × Fin n) :=
  (List.product (List.finRange n) (List.finRange n)).filter fun e => e ∈ A

theorem nodup_arcL : (arcL A).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

@[simp] theorem mem_arcL {e : Fin n × Fin n} : e ∈ arcL A ↔ e ∈ A := by
  unfold arcL
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨u, v⟩ := e
  exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

/-- The arcs with an end in cluster `a`, in a fixed order. -/
noncomputable def Tl (a : Fin g) : List (Fin n × Fin n) :=
  (arcL A).filter fun e => cl e.1 = a ∨ cl e.2 = a

/-- The vertices of cluster `a`. -/
def Vl (a : Fin g) : List (Fin n) := (List.finRange n).filter fun v => cl v = a

/-- `P_a`: the length of a setting of node `a`. -/
noncomputable def len (a : Fin g) : ℕ := (Tl cl A a).length + (Vl cl a).length

/-- The bit `use(e)` in a setting of node `a`. -/
noncomputable def useOf (a : Fin g) (w : List Bool) (e : Fin n × Fin n) : Bool :=
  w.getD ((Tl cl A a).idxOf e) false

/-- The bit `fl(v)` (is `v ∈ U`) in a setting of node `a`. -/
noncomputable def flOf (a : Fin g) (w : List Bool) (v : Fin n) : Bool :=
  w.getD ((Tl cl A a).length + (Vl cl a).idxOf v) false

/-- The setting of node `a` for given bits. -/
noncomputable def enc (a : Fin g) (u : Fin n × Fin n → Bool) (f : Fin n → Bool) : List Bool :=
  (Tl cl A a).map u ++ (Vl cl a).map f

theorem nodup_Tl (a : Fin g) : (Tl cl A a).Nodup := (nodup_arcL A).filter _

theorem nodup_Vl (a : Fin g) : (Vl cl a).Nodup := (List.nodup_finRange n).filter _

theorem mem_Tl {a : Fin g} {e : Fin n × Fin n} : e ∈ Tl cl A a ↔ e ∈ A ∧ (cl e.1 = a ∨ cl e.2 = a) := by
  simp [Tl]

theorem mem_Vl {a : Fin g} {v : Fin n} : v ∈ Vl cl a ↔ cl v = a := by
  simp [Vl]

theorem length_enc (a : Fin g) (u : Fin n × Fin n → Bool) (f : Fin n → Bool) :
    (enc cl A a u f).length = len cl A a := by
  simp [enc, len]

theorem useOf_enc {a : Fin g} (u : Fin n × Fin n → Bool) (f : Fin n → Bool) {e : Fin n × Fin n}
    (he : e ∈ Tl cl A a) : useOf cl A a (enc cl A a u f) e = u e := by
  have hi : (Tl cl A a).idxOf e < (Tl cl A a).length := List.idxOf_lt_length_iff.2 he
  rw [useOf, enc, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hi)]
  simp

theorem flOf_enc {a : Fin g} (u : Fin n × Fin n → Bool) (f : Fin n → Bool) {v : Fin n}
    (hv : cl v = a) : flOf cl A a (enc cl A a u f) v = f v := by
  have hv' : v ∈ Vl cl a := (mem_Vl cl).2 hv
  have hi : (Vl cl a).idxOf v < (Vl cl a).length := List.idxOf_lt_length_iff.2 hv'
  rw [flOf, enc, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp)]
  simp

theorem enc_dec {a : Fin g} {w : List Bool} (hw : w.length = len cl A a) :
    enc cl A a (useOf cl A a w) (flOf cl A a w) = w := by
  apply List.ext_getElem
  · rw [length_enc, hw]
  intro i h1 h2
  unfold enc at h1 ⊢
  by_cases hi : i < (Tl cl A a).length
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_map, useOf,
      (nodup_Tl cl A a).idxOf_getElem, List.getD_eq_getElem]
  · have hi' : i - (Tl cl A a).length < (Vl cl a).length := by
      simp only [List.length_append, List.length_map] at h1; omega
    rw [List.getElem_append_right (by simpa using hi), List.getElem_map, flOf,
      (nodup_Vl cl a).idxOf_getElem]
    simp only [List.length_map]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1
    omega


/-! ### The tables -/

/-- The end of `e` in cluster `a` (the tail if it is there). -/
def endIn (a : Fin g) (e : Fin n × Fin n) : Fin n := if cl e.1 = a then e.1 else e.2

/-- `D_a`: the used arcs with an end in `a` whose end in `a` is in `U`. -/
noncomputable def D (a : Fin g) (w : List Bool) : Finset (Fin n × Fin n) :=
  A.filter fun e => (cl e.1 = a ∨ cl e.2 = a) ∧ useOf cl A a w e = true ∧
    flOf cl A a w (endIn cl a e) = true

/-- A setting of node `a` is locally valid: every vertex of `a` has one used arc out and one in,
used arcs inside `a` join vertices on the same side of `U`, and the root is not in `U`. -/
def Valid (a : Fin g) (w : List Bool) : Prop :=
  (∀ v, cl v = a → (A.filter fun e => e.1 = v ∧ useOf cl A a w e = true).card = 1 ∧
    (A.filter fun e => e.2 = v ∧ useOf cl A a w e = true).card = 1) ∧
  (∀ e ∈ A, cl e.1 = a → cl e.2 = a → useOf cl A a w e = true →
    flOf cl A a w e.1 = flOf cl A a w e.2) ∧
  (cl r = a → flOf cl A a w r = false)

/-- `W_a`: zero unless locally valid, else `(-1)^(|U ∩ a| + loc_a)`. -/
noncomputable def W (a : Fin g) (w : List Bool) : ℤ :=
  if Valid cl A r a w then
    (-1) ^ ((univ.filter fun v => cl v = a ∧ flOf cl A a w v = true).card + loc cl (D cl A a w) a)
  else 0

/-- The arcs between clusters `x` and `y`, in a fixed order. -/
noncomputable def El (x y : Fin g) : List (Fin n × Fin n) :=
  (arcL A).filter fun e => (cl e.1 = x ∧ cl e.2 = y) ∨ (cl e.1 = y ∧ cl e.2 = x)

theorem El_symm (x y : Fin g) : El cl A x y = El cl A y x := by
  unfold El
  congr 1
  funext e
  simp only [or_comm]

/-- What node `x` says about the arcs between `x` and `y`: used, and used with end in `U`. -/
noncomputable def view (x y : Fin g) (w : List Bool) : List Bool :=
  (El cl A x y).map (useOf cl A x w) ++
    (El cl A x y).map fun e => useOf cl A x w e && flOf cl A x w (endIn cl x e)

/-- The parities `N(x, c) mod 2`, one bit for each cluster `c`. -/
noncomputable def bits (x : Fin g) (w : List Bool) : List Bool :=
  (List.finRange g).map fun c => decide (CycleCount.N cl (D cl A x w) x c % 2 = 1)

/-- The crossing term `Σ_{c > d} (N(x,c) mod 2) N(y,d)`. -/
noncomputable def cross (x y : Fin g) (w w' : List Bool) : ℕ :=
  ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
    (CycleCount.N cl (D cl A x w) x cd.1 % 2) * CycleCount.N cl (D cl A y w') y cd.2

noncomputable def Ψ0 (x y : Fin g) (w w' : List Bool) : ℤ :=
  if view cl A x y w = view cl A y x w' then (-1) ^ cross cl A x y w w' else 0

/-- `Ψ_{x,y}`: the two views agree, times the sign of the crossing term (`x < y`). -/
noncomputable def Ψ (x y : Fin g) (w w' : List Bool) : ℤ :=
  if x < y then Ψ0 cl A x y w w' else Ψ0 cl A y x w' w

/-- `c_{x,y} = 2 |E_{xy}| + g`. -/
noncomputable def cap (x y : Fin g) : ℕ := 2 * (El cl A x y).length + g

/-- The factorization: the smaller node sends its view and its parities. -/
noncomputable def fct (x y : Fin g) (w θ : List Bool) : ℤ :=
  if x < y then (if θ = view cl A x y w ++ bits cl A x w then 1 else 0)
  else if θ.take (2 * (El cl A x y).length) = view cl A x y w then
    (-1) ^ (∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
      (θ.getD (2 * (El cl A x y).length + cd.1) false).toNat * CycleCount.N cl (D cl A x w) x cd.2)
  else 0

/-- **The Hamiltonian network** (round 10, Lemma 6) of the digraph with arc set `A`, clusters `cl`
and root `r`. -/
noncomputable def hamNet : Net g where
  len := len cl A
  S a := words (len cl A a)
  W := W cl A r
  Ψ := Ψ cl A
  c := cap cl A
  f := fct cl A

/-- The parameter `P`: the largest `P_a + Σ_b c_{a,b}`. -/
noncomputable def hamP : ℕ := (univ.sup fun a : Fin g => len cl A a + ∑ b ∈ univ.erase a, cap cl A a b) + 1

theorem length_view (x y : Fin g) (w : List Bool) : (view cl A x y w).length = 2 * (El cl A x y).length := by
  simp [view]; ring

theorem abs_neg_one_pow_lt (k : ℕ) : |((-1 : ℤ) ^ k)| < 2 ^ 1 := by
  rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num

theorem fact_lt {x y : Fin g} (hxy : x < y) (w w' : List Bool) :
    Ψ0 cl A x y w w' = ∑ θ ∈ words (cap cl A x y), fct cl A x y w θ * fct cl A y x w' θ := by
  have hmem : view cl A x y w ++ bits cl A x w ∈ words (cap cl A x y) := by
    rw [mem_words, List.length_append, length_view, cap, bits, List.length_map, List.length_finRange]
  simp only [fct, ite_eq_left hxy, ite_eq_right (not_lt.2 hxy.le), ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hmem, El_symm cl A y x,
    List.take_left' (length_view cl A x y w), Ψ0, cross]
  by_cases hv : view cl A x y w = view cl A y x w'
  · rw [ite_eq_left hv, ite_eq_left hv]
    congr 1
    refine Finset.sum_congr rfl fun cd _ => ?_
    congr 1
    rw [← length_view cl A x y w, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, bits, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_finRange]
    rcases Nat.mod_two_eq_zero_or_one (CycleCount.N cl (D cl A x w) x cd.1) with h | h <;>
      simp [h, Fin.cast]
  · rw [ite_eq_right hv, ite_eq_right hv]

theorem abs_Ψ0_lt (x y : Fin g) (w w' : List Bool) : |Ψ0 cl A x y w w'| < 2 ^ 1 := by
  unfold Ψ0; split_ifs
  · exact abs_neg_one_pow_lt _
  · norm_num

/-- **The Hamiltonian network is a network** with parameters `hamP` and `B = 1`. -/
theorem hamNet_is : (hamNet cl A r).Is (hamP cl A) 1 where
  P_pos := Nat.le_add_left _ _
  B_pos := le_refl _
  len_S a z hz := (mem_words).1 hz
  len_le a := by
    show len cl A a ≤ hamP cl A
    unfold hamP
    have := Finset.le_sup (f := fun a : Fin g => len cl A a + ∑ b ∈ univ.erase a, cap cl A a b)
      (Finset.mem_univ a)
    omega
  Ψ_symm a b hab z _ z' _ := by
    show Ψ cl A b a z' z = Ψ cl A a b z z'
    unfold Ψ
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
  c_symm a b := by
    show cap cl A a b = cap cl A b a
    rw [cap, cap, El_symm]
  fact a b hab z _ z' _ := by
    show Ψ cl A a b z z' = ∑ θ ∈ words (cap cl A a b), fct cl A a b z θ * fct cl A b a z' θ
    unfold Ψ
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ite_eq_left h, fact_lt cl A h]
    · rw [ite_eq_right (not_lt.2 h.le), fact_lt cl A h, cap, cap, El_symm cl A b a]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  i a := by
    show ∑ b ∈ univ.erase a, cap cl A a b ≤ hamP cl A
    unfold hamP
    have := Finset.le_sup (f := fun a : Fin g => len cl A a + ∑ b ∈ univ.erase a, cap cl A a b)
      (Finset.mem_univ a)
    omega
  ii_W a z _ := by
    show |W cl A r a z| < 2 ^ 1
    unfold W; split_ifs
    · exact abs_neg_one_pow_lt _
    · norm_num
  ii_Ψ a b _ z _ z' _ := by
    show |Ψ cl A a b z z'| < 2 ^ 1
    unfold Ψ; split_ifs <;> exact abs_Ψ0_lt _ _ _ _ _ _
  ii_f a b _ z _ θ _ := by
    show |fct cl A a b z θ| < 2 ^ 1
    unfold fct; split_ifs
    all_goals first | exact abs_neg_one_pow_lt _ | norm_num

/-! ### The settings of a cover with an invariant set -/

section cover

variable {σ : Perm (Fin n)} {U : Finset (Fin n)}

theorem loc_filter (B : Finset (Fin n × Fin n)) (a : Fin g) :
    loc cl B a = loc cl (B.filter fun e => cl e.1 = a ∨ cl e.2 = a) a := by
  unfold loc invA
  congr 1
  · congr 1; ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, h⟩, h1, h2⟩; exact ⟨⟨⟨⟨hp, Or.inr h1⟩, hq, Or.inr h2⟩, h⟩, h1, h2⟩
    · rintro ⟨⟨⟨⟨hp, -⟩, hq, -⟩, h⟩, h1, h2⟩; exact ⟨⟨⟨hp, hq⟩, h⟩, h1, h2⟩
  · congr 1; ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp, hq⟩, h, h1, h2, h3⟩; exact ⟨⟨⟨hp, Or.inl h1⟩, hq, Or.inl h2⟩, h, h1, h2, h3⟩
    · rintro ⟨⟨⟨hp, -⟩, hq, -⟩, h⟩; exact ⟨⟨hp, hq⟩, h⟩

theorem N_filter (B : Finset (Fin n × Fin n)) (a c : Fin g) :
    CycleCount.N cl B a c = CycleCount.N cl (B.filter fun e => cl e.1 = a ∨ cl e.2 = a) a c := by
  unfold CycleCount.N; rw [Finset.filter_filter]
  congr 1; ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, Or.inl h1, h1, h2⟩
  · rintro ⟨h, -, h1, h2⟩; exact ⟨h, h1, h2⟩

theorem mem_arcs {e : Fin n × Fin n} : e ∈ arcs σ U ↔ e.1 ∈ U ∧ σ e.1 = e.2 := by
  simp only [arcs, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨e.1, h1, by rw [h2]⟩

/-- The setting of node `a` for the cover `σ` and the set `U`. -/
noncomputable def zOf (σ : Perm (Fin n)) (U : Finset (Fin n)) (a : Fin g) : List Bool :=
  enc cl A a (fun e => decide (σ e.1 = e.2)) (fun v => decide (v ∈ U))

theorem useOf_zOf {a : Fin g} {e : Fin n × Fin n} (he : e ∈ A) (ha : cl e.1 = a ∨ cl e.2 = a) :
    useOf cl A a (zOf cl A σ U a) e = decide (σ e.1 = e.2) :=
  useOf_enc cl A _ _ ((mem_Tl cl A).2 ⟨he, ha⟩)

theorem flOf_zOf {a : Fin g} {v : Fin n} (hv : cl v = a) :
    flOf cl A a (zOf cl A σ U a) v = decide (v ∈ U) :=
  flOf_enc cl A _ _ hv

theorem endIn_eq (a : Fin g) (e : Fin n × Fin n) : endIn cl a e = e.1 ∨ endIn cl a e = e.2 := by
  unfold endIn; split_ifs <;> simp

theorem endIn_mem {a : Fin g} {e : Fin n × Fin n} (hU : Inv σ U) (h : σ e.1 = e.2) :
    endIn cl a e ∈ U ↔ e.1 ∈ U := by
  rcases endIn_eq cl a e with h' | h' <;> rw [h']
  rw [← h]; exact inv_iff hU _

theorem D_zOf (hA : ∀ v, (v, σ v) ∈ A) (hU : Inv σ U) (a : Fin g) :
    D cl A a (zOf cl A σ U a) = (arcs σ U).filter fun e => cl e.1 = a ∨ cl e.2 = a := by
  ext e
  simp only [D, Finset.mem_filter, mem_arcs]
  constructor
  · rintro ⟨he, ha, hu, hf⟩
    rw [useOf_zOf cl A he ha, decide_eq_true_eq] at hu
    have hcl : cl (endIn cl a e) = a := by
      unfold endIn; split_ifs with h
      · exact h
      · exact ha.resolve_left h
    rw [flOf_zOf cl A hcl, decide_eq_true_eq, endIn_mem cl hU hu] at hf
    exact ⟨⟨hf, hu⟩, ha⟩
  · rintro ⟨⟨hf, hu⟩, ha⟩
    have he : e ∈ A := by have := hA e.1; rwa [hu] at this
    have hcl : cl (endIn cl a e) = a := by
      unfold endIn; split_ifs with h
      · exact h
      · exact ha.resolve_left h
    refine ⟨he, ha, ?_, ?_⟩
    · rw [useOf_zOf cl A he ha, decide_eq_true_eq]; exact hu
    · rw [flOf_zOf cl A hcl, decide_eq_true_eq, endIn_mem cl hU hu]; exact hf

theorem valid_zOf (hA : ∀ v, (v, σ v) ∈ A) (hU : Inv σ U) (hr : r ∉ U) (a : Fin g) :
    Valid cl A r a (zOf cl A σ U a) := by
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun e he h1 _ hu => ?_, fun h => ?_⟩
  · rw [Finset.card_eq_one]
    refine ⟨(v, σ v), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, hu⟩
      rw [useOf_zOf cl A he (Or.inl (h1 ▸ hv)), decide_eq_true_eq] at hu
      exact Prod.ext h1 (by rw [← hu, h1])
    · rintro rfl
      refine ⟨hA v, rfl, ?_⟩
      rw [useOf_zOf cl A (hA v) (Or.inl hv), decide_eq_true_eq]
  · rw [Finset.card_eq_one]
    refine ⟨(σ.symm v, v), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, hu⟩
      rw [useOf_zOf cl A he (Or.inr (h1 ▸ hv)), decide_eq_true_eq] at hu
      exact Prod.ext (by rw [← h1, ← hu, Equiv.symm_apply_apply]) h1
    · rintro rfl
      have : (σ.symm v, v) ∈ A := by
        have := hA (σ.symm v); rwa [Equiv.apply_symm_apply] at this
      refine ⟨this, rfl, ?_⟩
      rw [useOf_zOf cl A this (Or.inr hv), decide_eq_true_eq, Equiv.apply_symm_apply]
  · rw [useOf_zOf cl A he (Or.inl h1), decide_eq_true_eq] at hu
    rw [flOf_zOf cl A h1, flOf_zOf cl A (hu ▸ ‹cl e.2 = a›), ← hu, decide_eq_decide]
    exact (inv_iff hU _).symm
  · rw [flOf_zOf cl A h, decide_eq_false_iff_not]; exact hr

theorem W_zOf (hA : ∀ v, (v, σ v) ∈ A) (hU : Inv σ U) (hr : r ∉ U) (a : Fin g) :
    W cl A r a (zOf cl A σ U a) =
      (-1) ^ ((univ.filter fun v => cl v = a ∧ v ∈ U).card + loc cl (arcs σ U) a) := by
  rw [W, ite_eq_left (valid_zOf cl A r hA hU hr a), D_zOf cl A hA hU, ← loc_filter]
  congr 3
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; rw [flOf_zOf cl A h1, decide_eq_true_eq] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [flOf_zOf cl A h1, decide_eq_true_eq]; exact ⟨h1, h2⟩

theorem view_zOf (hU : Inv σ U) (x y : Fin g) :
    view cl A x y (zOf cl A σ U x) = view cl A y x (zOf cl A σ U y) := by
  have hmem : ∀ {x y : Fin g} {e}, e ∈ El cl A x y → e ∈ A ∧ (cl e.1 = x ∨ cl e.2 = x) ∧
      cl (endIn cl x e) = x := by
    intro x y e he
    simp only [El, List.mem_filter, mem_arcL, decide_eq_true_eq] at he
    have hx : cl e.1 = x ∨ cl e.2 = x := by tauto
    refine ⟨he.1, hx, ?_⟩
    unfold endIn; split_ifs with h
    · exact h
    · exact hx.resolve_left h
  rw [view, view, El_symm cl A y x]
  congr 1
  · refine List.map_congr_left fun e he => ?_
    rw [useOf_zOf cl A (hmem he).1 (hmem he).2.1,
      useOf_zOf cl A (hmem ((El_symm cl A x y) ▸ he)).1 (hmem ((El_symm cl A x y) ▸ he)).2.1]
  · refine List.map_congr_left fun e he => ?_
    have h1 := hmem he
    have h2 := hmem ((El_symm cl A x y) ▸ he)
    rw [useOf_zOf cl A h1.1 h1.2.1, useOf_zOf cl A h2.1 h2.2.1, flOf_zOf cl A h1.2.2,
      flOf_zOf cl A h2.2.2]
    by_cases hu : σ e.1 = e.2
    · simp only [hu, decide_true, Bool.true_and, decide_eq_decide]
      rw [endIn_mem cl hU hu, endIn_mem cl hU hu]
    · simp [hu]

theorem Ψ_zOf (hA : ∀ v, (v, σ v) ∈ A) (hU : Inv σ U) {x y : Fin g} (hxy : x < y) :
    Ψ cl A x y (zOf cl A σ U x) (zOf cl A σ U y) =
      (-1) ^ ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
        (CycleCount.N cl (arcs σ U) x cd.1 % 2) * CycleCount.N cl (arcs σ U) y cd.2 := by
  rw [Ψ, ite_eq_left hxy, Ψ0, ite_eq_left (view_zOf cl A hU x y), cross, D_zOf cl A hA hU,
    D_zOf cl A hA hU]
  simp only [← N_filter]

theorem sum_mod_two {ι : Type*} (s : Finset ι) (f h : ι → ℕ) (hf : ∀ i ∈ s, f i % 2 = h i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, h i) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl hf, ← Finset.sum_nat_mod]

/-- The product of the tables at the settings of `(σ, U)` is the sign of Lemmas 4 and 5. -/
theorem prod_zOf (hA : ∀ v, (v, σ v) ∈ A) (hU : Inv σ U) (hr : r ∉ U) :
    (∏ a, W cl A r a (zOf cl A σ U a)) *
      ∏ p ∈ pairs (Fin g), Ψ cl A p.1 p.2 (zOf cl A σ U p.1) (zOf cl A σ U p.2) =
    (-1 : ℤ) ^ (U.card + ∑ a, loc cl (arcs σ U) a +
        ∑ ab ∈ univ.filter (fun ab : Fin g × Fin g => ab.1 < ab.2),
          ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
            CycleCount.N cl (arcs σ U) ab.1 cd.1 * CycleCount.N cl (arcs σ U) ab.2 cd.2) := by
  have hpairs : ∀ p ∈ pairs (Fin g), p.1 < p.2 := fun p hp => by simpa [pairs] using hp
  rw [Finset.prod_congr rfl fun a _ => W_zOf cl A r hA hU hr a,
    Finset.prod_congr rfl fun p hp => Ψ_zOf cl A hA hU (hpairs p hp),
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add,
    Finset.sum_add_distrib]
  have hU' : ∑ a, (univ.filter fun v => cl v = a ∧ v ∈ U).card = U.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cl) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; ext v; simp [and_comm]
  have hmod : (∑ p ∈ pairs (Fin g), ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
        (CycleCount.N cl (arcs σ U) p.1 cd.1 % 2) * CycleCount.N cl (arcs σ U) p.2 cd.2) % 2 =
      (∑ ab ∈ univ.filter (fun ab : Fin g × Fin g => ab.1 < ab.2),
        ∑ cd ∈ univ.filter (fun cd : Fin g × Fin g => cd.2 < cd.1),
          CycleCount.N cl (arcs σ U) ab.1 cd.1 * CycleCount.N cl (arcs σ U) ab.2 cd.2) % 2 := by
    unfold pairs
    refine sum_mod_two _ _ _ fun ab _ => sum_mod_two _ _ _ fun cd _ => ?_
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hU', neg_one_pow_eq_pow_mod_two, eq_comm, neg_one_pow_eq_pow_mod_two]
  congr 1
  omega

end cover

/-! ### Every setting with a nonzero term comes from a cover and an invariant set -/

theorem view_agree {x y : Fin g} {w w' : List Bool} (h : view cl A x y w = view cl A y x w')
    {e : Fin n × Fin n} (he : e ∈ El cl A x y) :
    useOf cl A x w e = useOf cl A y w' e ∧
      (useOf cl A x w e && flOf cl A x w (endIn cl x e)) =
        (useOf cl A y w' e && flOf cl A y w' (endIn cl y e)) := by
  rw [view, view, El_symm cl A y x] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨List.map_inj_left.1 h1 e he, List.map_inj_left.1 h2 e he⟩

theorem mem_El {x y : Fin g} {e : Fin n × Fin n} (he : e ∈ A) (h1 : cl e.1 = x) (h2 : cl e.2 = y) :
    e ∈ El cl A x y := by
  simp [El, he, h1, h2]

theorem exists_of_valid (z : Fin g → List Bool) (hz : ∀ a, (z a).length = len cl A a)
    (hW : ∀ a, Valid cl A r a (z a))
    (hΨ : ∀ x y : Fin g, x < y → view cl A x y (z x) = view cl A y x (z y)) :
    ∃ σ : Perm (Fin n), ∃ U : Finset (Fin n),
      (∀ v, (v, σ v) ∈ A) ∧ Inv σ U ∧ r ∉ U ∧ zOf cl A σ U = z := by
  have hagree : ∀ x y : Fin g, x ≠ y → view cl A x y (z x) = view cl A y x (z y) := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hΨ x y h
    · exact (hΨ y x h).symm
  -- the bits read at the tail's node
  set U0 : Fin n × Fin n → Bool := fun e => useOf cl A (cl e.1) (z (cl e.1)) e with hU0
  set F0 : Fin n → Bool := fun v => flOf cl A (cl v) (z (cl v)) v with hF0
  have hcons : ∀ (a : Fin g) (e : Fin n × Fin n), e ∈ A → (cl e.1 = a ∨ cl e.2 = a) →
      useOf cl A a (z a) e = U0 e := by
    intro a e he ha
    by_cases h : cl e.1 = a
    · subst h; rfl
    · have h2 := ha.resolve_left h
      have hm : e ∈ El cl A a (cl e.1) := by
        rw [El_symm]; exact mem_El cl A he rfl h2
      exact (view_agree cl A (hagree a (cl e.1) (Ne.symm h)) hm).1
  have hfl : ∀ e ∈ A, U0 e = true → F0 e.1 = F0 e.2 := by
    intro e he hu
    by_cases h : cl e.1 = cl e.2
    · have := (hW (cl e.1)).2.1 e he rfl h.symm hu
      simp only [hF0]
      rw [← h]; exact this
    · obtain ⟨-, h2⟩ := view_agree cl A (hagree (cl e.1) (cl e.2) h) (mem_El cl A he rfl rfl)
      have hu2 : useOf cl A (cl e.2) (z (cl e.2)) e = true := by
        rw [hcons _ e he (Or.inr rfl)]; exact hu
      have hu1 : useOf cl A (cl e.1) (z (cl e.1)) e = true := hu
      have e1 : endIn cl (cl e.1) e = e.1 := by simp [endIn]
      have e2 : endIn cl (cl e.2) e = e.2 := by simp [endIn, h]
      rw [hu1, hu2, e1, e2, Bool.true_and, Bool.true_and] at h2
      exact h2
  have hout : ∀ v, ∃ w, (v, w) ∈ A ∧ U0 (v, w) = true ∧
      ∀ w', (v, w') ∈ A → U0 (v, w') = true → w' = w := by
    intro v
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.1 ((hW (cl v)).1 v rfl).1
    have hmem : ∀ e, e ∈ A ∧ e.1 = v ∧ useOf cl A (cl v) (z (cl v)) e = true ↔ e = e0 := by
      intro e
      rw [← Finset.mem_singleton (a := e0), ← he0, Finset.mem_filter]
    obtain ⟨h1, h2, h3⟩ := (hmem e0).2 rfl
    refine ⟨e0.2, ?_, ?_, fun w' hw' hu' => ?_⟩
    · rw [← h2]; exact h1
    · show useOf cl A (cl v) (z (cl v)) (v, e0.2) = true
      have : (v, e0.2) = e0 := by rw [← h2]
      rw [this]; exact h3
    · have := (hmem (v, w')).1 ⟨hw', rfl, hu'⟩
      rw [← this]
  have hin : ∀ v v' w, (v, w) ∈ A → (v', w) ∈ A → U0 (v, w) = true → U0 (v', w) = true → v = v' := by
    intro v v' w h1 h2 h3 h4
    have hc := ((hW (cl w)).1 w rfl).2
    have m1 : (v, w) ∈ A.filter fun e => e.2 = w ∧ useOf cl A (cl w) (z (cl w)) e = true := by
      rw [Finset.mem_filter, hcons _ _ h1 (Or.inr rfl)]; exact ⟨h1, rfl, h3⟩
    have m2 : (v', w) ∈ A.filter fun e => e.2 = w ∧ useOf cl A (cl w) (z (cl w)) e = true := by
      rw [Finset.mem_filter, hcons _ _ h2 (Or.inr rfl)]; exact ⟨h2, rfl, h4⟩
    have := Finset.card_le_one.1 hc.le _ m1 _ m2
    exact (Prod.mk.inj this).1
  choose s hsA hsU hsuniq using hout
  have hinj : Function.Injective s := by
    intro v v' h
    have h2 := hsA v'
    have h4 := hsU v'
    rw [← h] at h2 h4
    exact hin v v' (s v) (hsA v) h2 (hsU v) h4
  let σ : Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ v, σ v = s v := fun _ => rfl
  refine ⟨σ, univ.filter fun v => F0 v = true, fun v => hσ v ▸ hsA v, ?_, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hσ, ← hfl (v, s v) (hsA v) (hsU v)]
    exact hv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    exact (hW (cl r)).2.2 rfl
  · funext a
    rw [zOf, ← enc_dec cl A (hz a)]
    unfold enc
    congr 1
    · refine List.map_congr_left fun e he => ?_
      obtain ⟨heA, ha⟩ := (mem_Tl cl A).1 he
      rw [hcons a e heA ha, hσ]
      obtain ⟨v, w⟩ := e
      by_cases hu : U0 (v, w) = true
      · rw [hu, decide_eq_true_eq]; exact (hsuniq v w heA hu).symm
      · rw [Bool.not_eq_true] at hu
        rw [hu, decide_eq_false_iff_not]
        intro hw
        have := hsU v
        simp only at hw
        rw [hw] at this
        rw [this] at hu
        exact Bool.noConfusion hu
    · refine List.map_congr_left fun v hv => ?_
      have hv' := (mem_Vl cl).1 hv
      subst hv'
      simp [hF0]

/-! ### Lemma 6 -/

theorem zOf_inj {σ σ' : Perm (Fin n)} {U U' : Finset (Fin n)} (hA : ∀ v, (v, σ v) ∈ A)
    (h : zOf cl A σ U = zOf cl A σ' U') : σ = σ' ∧ U = U' := by
  constructor
  · ext v
    have h1 := congrArg (fun z => useOf cl A (cl v) (z (cl v)) (v, σ v)) h
    rw [useOf_zOf cl A (hA v) (Or.inl rfl), useOf_zOf cl A (hA v) (Or.inl rfl)] at h1
    simp only [decide_true] at h1
    exact congrArg Fin.val (of_decide_eq_true h1.symm).symm
  · ext v
    have h1 := congrArg (fun z => flOf cl A (cl v) (z (cl v)) v) h
    rw [flOf_zOf cl A rfl, flOf_zOf cl A rfl, decide_eq_decide] at h1
    exact h1

/-- **Lemma 6 (round 10).** The value of the Hamiltonian network is the number of cycle covers of
the digraph that are a single cycle, for clusters that are intervals. -/
theorem hamNet_value (hcl : Monotone cl) :
    (hamNet cl A r).value =
      ((univ.filter fun σ : Perm (Fin n) => (∀ v, (v, σ v) ∈ A) ∧ ∀ v, σ.SameCycle r v).card : ℤ) := by
  have h := signed_sum_clusters (fun v w => (v, w) ∈ A) r cl hcl
  rw [Finset.sum_sigma'] at h
  refine Eq.trans ?_ (h.trans (by convert rfl))
  symm
  show _ = ∑ z ∈ Fintype.piFinset fun a => words (len cl A a),
    (∏ a, W cl A r a (z a)) * ∏ p ∈ pairs (Fin g), Ψ cl A p.1 p.2 (z p.1) (z p.2)
  refine Finset.sum_bij_ne_zero (fun x _ _ => zOf cl A x.1 x.2) ?_ ?_ ?_ ?_
  · intro x _ _
    rw [Fintype.mem_piFinset]
    intro a
    rw [mem_words, zOf, length_enc]
  · intro x hx _ y hy _ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, invSets] at hx
    have hxA := hx.1
    obtain ⟨h1, h2⟩ := zOf_inj cl A hxA h
    obtain ⟨σ, U⟩ := x
    obtain ⟨σ', U'⟩ := y
    simp only at h1 h2
    subst h1 h2
    rfl
  · intro z hz hne
    rw [Fintype.mem_piFinset] at hz
    have hzl : ∀ a, (z a).length = len cl A a := fun a => (mem_words).1 (hz a)
    obtain ⟨hW0, hΨ0⟩ := mul_ne_zero_iff.1 hne
    have hW : ∀ a, Valid cl A r a (z a) := by
      intro a
      have := Finset.prod_ne_zero_iff.1 hW0 a (Finset.mem_univ a)
      by_contra hv
      exact this (by rw [W, ite_eq_right hv])
    have hΨ : ∀ x y : Fin g, x < y → view cl A x y (z x) = view cl A y x (z y) := by
      intro x y hxy
      have := Finset.prod_ne_zero_iff.1 hΨ0 (x, y) (by simp [pairs, hxy])
      by_contra hv
      exact this (by simp only; rw [Ψ, ite_eq_left hxy, Ψ0, ite_eq_right hv])
    obtain ⟨σ, U, hA, hU, hr, hz'⟩ := exists_of_valid cl A r z hzl hW hΨ
    refine ⟨⟨σ, U⟩, ?_, ?_, hz'⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, invSets]
      exact ⟨hA, hr, hU⟩
    · exact pow_ne_zero _ (by norm_num)
  · intro x hx _
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, invSets] at hx
    obtain ⟨hxA, hr, hU⟩ := hx
    exact (prod_zOf cl A r hxA hU hr).symm

/-! ### The sizes: `P` and `U` -/

theorem length_filter_arcL (p : Fin n × Fin n → Prop) [DecidablePred p] :
    ((arcL A).filter fun e => decide (p e)).length = (A.filter p).card := by
  rw [← List.toFinset_card_of_nodup ((nodup_arcL A).filter _)]
  congr 1
  ext e
  simp

theorem length_Tl (a : Fin g) :
    (Tl cl A a).length = (A.filter fun e => cl e.1 = a ∨ cl e.2 = a).card :=
  length_filter_arcL A _

theorem length_El (a b : Fin g) :
    (El cl A a b).length =
      (A.filter fun e => (cl e.1 = a ∧ cl e.2 = b) ∨ (cl e.1 = b ∧ cl e.2 = a)).card :=
  length_filter_arcL A _

/-- The arcs between `a` and the other clusters are among the arcs with an end in `a`. -/
theorem sum_length_El (a : Fin g) :
    ∑ b ∈ univ.erase a, (El cl A a b).length ≤ (Tl cl A a).length := by
  simp_rw [length_El, length_Tl, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.card_filter]
  split_ifs with h
  · rw [Finset.card_le_one]
    intro b hb b' hb'
    simp only [Finset.mem_filter, Finset.mem_erase] at hb hb'
    rcases hb with ⟨⟨hba, -⟩, h1 | h1⟩ <;> rcases hb' with ⟨⟨hba', -⟩, h2 | h2⟩
    · exact h1.2.symm.trans h2.2
    · exact absurd (h2.1.symm.trans h1.1) hba'
    · exact absurd (h1.1.symm.trans h2.1) hba
    · exact h1.1.symm.trans h2.1
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    rcases hb with h1 | h1
    · exact h (Or.inl h1.1)
    · exact h (Or.inr h1.2)

/-- `U ≤ 4|A| + g³`; for an undirected graph with `m` edges (`|A| = 2m`), `U ≤ 8m + g³`. -/
theorem hamNet_U : (hamNet cl A r).U ≤ 4 * A.card + g ^ 3 := by
  show ∑ a, ∑ b ∈ univ.erase a, cap cl A a b ≤ _
  have h1 : ∀ a : Fin g, ∑ b ∈ univ.erase a, cap cl A a b ≤ 2 * (Tl cl A a).length + g ^ 2 := by
    intro a
    simp only [cap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := sum_length_El cl A a
    have : (g - 1) * g ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have h2 : ∑ a : Fin g, (Tl cl A a).length ≤ 2 * A.card := by
    simp_rw [length_Tl]
    calc ∑ a : Fin g, (A.filter fun e => cl e.1 = a ∨ cl e.2 = a).card
        ≤ ∑ a : Fin g, ((A.filter fun e => cl e.1 = a).card + (A.filter fun e => cl e.2 = a).card) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.filter_or]; exact Finset.card_union_le _ _
      _ = 2 * A.card := by
          have e1 : A.card = ∑ x : Fin g, (A.filter fun e => cl e.1 = x).card :=
            Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
          have e2 : A.card = ∑ x : Fin g, (A.filter fun e => cl e.2 = x).card :=
            Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
          rw [Finset.sum_add_distrib]; omega
  calc ∑ a, ∑ b ∈ univ.erase a, cap cl A a b ≤ ∑ a : Fin g, (2 * (Tl cl A a).length + g ^ 2) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = 2 * ∑ a : Fin g, (Tl cl A a).length + g ^ 3 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]; ring
    _ ≤ 4 * A.card + g ^ 3 := by omega

/-- With in- and out-degrees at most `Δ` and at most `s` vertices in each cluster, the network
is one with `P = (6Δ + 1)s + g² + 1` and `B = 1`. -/
theorem hamNet_is_deg {Δ s : ℕ} (hout : ∀ v, (A.filter fun e => e.1 = v).card ≤ Δ)
    (hin : ∀ v, (A.filter fun e => e.2 = v).card ≤ Δ)
    (hs : ∀ a : Fin g, (univ.filter fun v => cl v = a).card ≤ s) :
    (hamNet cl A r).Is ((6 * Δ + 1) * s + g ^ 2 + 1) 1 := by
  have hT : ∀ a : Fin g, (Tl cl A a).length ≤ 2 * Δ * s := by
    intro a
    rw [length_Tl]
    have k1 : (A.filter fun e => cl e.1 = a).card ≤ Δ * s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.1) (t := univ.filter fun v => cl v = a)
        (fun e he => by simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩)]
      calc _ ≤ ∑ v ∈ univ.filter (fun v => cl v = a), Δ := Finset.sum_le_sum fun v _ =>
              (Finset.card_le_card (fun e he => by simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1.1, he.2⟩)).trans (hout v)
        _ ≤ Δ * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (hs a)
    have k2 : (A.filter fun e => cl e.2 = a).card ≤ Δ * s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.2) (t := univ.filter fun v => cl v = a)
        (fun e he => by simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩)]
      calc _ ≤ ∑ v ∈ univ.filter (fun v => cl v = a), Δ := Finset.sum_le_sum fun v _ =>
              (Finset.card_le_card (fun e he => by simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1.1, he.2⟩)).trans (hin v)
        _ ≤ Δ * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (hs a)
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    nlinarith
  have hV : ∀ a : Fin g, (Vl cl a).length ≤ s := by
    intro a
    have : (Vl cl a).length = (univ.filter fun v => cl v = a).card := by
      rw [← List.toFinset_card_of_nodup (nodup_Vl cl a)]
      congr 1; ext v; simp [Vl]
    rw [this]; exact hs a
  have hsum : ∀ a : Fin g, len cl A a + ∑ b ∈ univ.erase a, cap cl A a b ≤
      (6 * Δ + 1) * s + g ^ 2 := by
    intro a
    simp only [len, cap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := sum_length_El cl A a
    have := hT a
    have := hV a
    have : (g - 1) * g ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have h0 := hamNet_is cl A r
  exact { h0 with
    P_pos := Nat.le_add_left _ _
    len_le := fun a => by
      have := hsum a
      show len cl A a ≤ _
      omega
    i := fun a => by
      have := hsum a
      show ∑ b ∈ univ.erase a, cap cl A a b ≤ _
      omega }

end Research.Projects.HamiltonianCycleCount.HamNetwork

end

