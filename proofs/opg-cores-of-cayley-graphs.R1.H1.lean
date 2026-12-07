-- Credit: @dynamicwebpaige
import OMAReductions.R_opg_cores_of_cayley_graphs_R1

/-!
Proof of `OMA.R_opg_cores_of_cayley_graphs_R1.H1`: Nešetřil and Šámal's conjecture on cores
of cube-like graphs holds in all six structural regimes of `R1`:
1. `cay k S` is itself a core (via finite core uniqueness);
2. `cay k S` satisfies `χ = ω = 2 ^ r` (via homomorphic equivalence with `K_{2^r}`);
3. `cay k S` is bipartite (`2`-colorable);
4. small degree `(S \ {0}).ncard ≤ 3`;
5. small co-degree `((Set.univ \ {0}) \ S).ncard ≤ 2`;
6. small dimension `k ≤ 3`.
-/

namespace CubelikeCoreH1

open OMA.S_opg_cores_of_cayley_graphs

/-! ### Characteristic-two vector arithmetic and adjacency in `cay k S` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a :=
  (eq_neg_of_add_eq_zero_left (zmod2_add_self a)).symm

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma vec_add_self {k : ℕ} (x : Fin k → ZMod 2) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

private lemma vec_sub_eq_add {k : ℕ} (x y : Fin k → ZMod 2) : x - y = x + y := by
  funext i
  change x i - y i = x i + y i
  rw [sub_eq_add_neg, zmod2_neg_eq]

private lemma vec_sub_comm {k : ℕ} (x y : Fin k → ZMod 2) : x - y = y - x := by
  rw [vec_sub_eq_add, vec_sub_eq_add, add_comm]

private lemma vec_add_eq_zero_iff {k : ℕ} {x y : Fin k → ZMod 2} : x + y = 0 ↔ x = y := by
  rw [← vec_sub_eq_add, sub_eq_zero]

private lemma vec_add_left_cancel_self {k : ℕ} (x y : Fin k → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, vec_add_self, zero_add]

private lemma vec_add_right_cancel_self {k : ℕ} (x y : Fin k → ZMod 2) : (x + y) + y = x := by
  rw [add_assoc, vec_add_self, add_zero]

private lemma cay_adj_iff {k : ℕ} {S : Set (Fin k → ZMod 2)} {x y : Fin k → ZMod 2} :
    (cay k S).Adj x y ↔ x ≠ y ∧ x - y ∈ S := by
  simp only [cay, SimpleGraph.fromRel_adj, vec_sub_comm y x, or_self]

private lemma card_vec (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  simp [ZMod.card]

/-! ### Finite core uniqueness and the master `χ = ω = 2 ^ r` theorem -/

private lemma hom_iterate_adj {V : Type*} {G : SimpleGraph V} (φ : G →g G) :
    ∀ (n : ℕ) {x y : V}, G.Adj x y → G.Adj (φ^[n] x) (φ^[n] y) := by
  intro n
  induction n with
  | zero =>
    intro x y h
    exact h
  | succ n ih =>
    intro x y h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact φ.map_rel (ih h)

private lemma perm_pow_apply_eq_iterate {V : Type*} (p : Equiv.Perm V) :
    ∀ (n : ℕ) (x : V), (p ^ n) x = p^[n] x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']

private lemma finite_core_unique {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (g : H →g G)
    (hG : ∀ e : G →g G, Function.Bijective e)
    (hH : ∀ e : H →g H, Function.Bijective e) :
    Nonempty (G ≃g H) := by
  have hgf : Function.Bijective (g.comp f) := hG (g.comp f)
  have hfg : Function.Bijective (f.comp g) := hH (f.comp g)
  have hf_bij : Function.Bijective f :=
    ⟨Function.Injective.of_comp hgf.1, Function.Surjective.of_comp hfg.2⟩
  let p : Equiv.Perm V := Equiv.ofBijective (g.comp f) hgf
  have hiter : ∀ n v, p^[n] v = (g.comp f)^[n] v := by
    intro n
    induction n with
    | zero =>
      intro v
      rfl
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  have hm_pos : 0 < orderOf p := (isOfFinOrder_of_finite p).orderOf_pos
  have hm_id : ∀ v, (g.comp f)^[orderOf p] v = v := by
    intro v
    rw [← hiter, ← perm_pow_apply_eq_iterate, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  refine ⟨{
    toEquiv := Equiv.ofBijective f hf_bij
    map_rel_iff' := by
      intro x y
      constructor
      · intro hxy
        have h1 : G.Adj ((g.comp f) x) ((g.comp f) y) := g.map_rel hxy
        have h2 := hom_iterate_adj (g.comp f) (orderOf p - 1) h1
        have hsub : (orderOf p - 1).succ = orderOf p := Nat.succ_pred_eq_of_pos hm_pos
        have hx : (g.comp f)^[orderOf p - 1] ((g.comp f) x) = x := by
          rw [← Function.iterate_succ_apply, hsub, hm_id]
        have hy : (g.comp f)^[orderOf p - 1] ((g.comp f) y) = y := by
          rw [← Function.iterate_succ_apply, hsub, hm_id]
        rwa [hx, hy] at h2
      · intro hxy
        exact f.map_rel hxy
  }⟩

private lemma cay_complete_adj (r : ℕ) (x y : Fin r → ZMod 2) :
    (cay r {z | z ≠ 0}).Adj x y ↔ x ≠ y := by
  rw [cay_adj_iff]
  simp [sub_ne_zero]

private lemma cay_complete_is_core (r : ℕ) :
    ∀ e : cay r {z | z ≠ 0} →g cay r {z | z ≠ 0}, Function.Bijective e := by
  intro e
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hadj : (cay r {z | z ≠ 0}).Adj x y := (cay_complete_adj r x y).mpr hne
    have hadj' : (cay r {z | z ≠ 0}).Adj (e x) (e y) := e.map_rel hadj
    exact ((cay_complete_adj r (e x) (e y)).mp hadj') hxy
  exact Finite.injective_iff_bijective.mp hinj

private lemma colorable_of_fintype {k n : ℕ} {S : Set (Fin k → ZMod 2)}
    {α : Type*} [Fintype α] (hcard : Fintype.card α = n)
    (c : (Fin k → ZMod 2) → α) (hc : ∀ x y, (cay k S).Adj x y → c x ≠ c y) :
    (cay k S).Colorable n := by
  let e : α ≃ Fin n := Fintype.equivOfCardEq (by simp [hcard])
  exact ⟨{
    toFun := fun x => e (c x)
    map_rel' := fun h => e.injective.ne (hc _ _ h)
  }⟩

private lemma master_chi_eq_omega {k : ℕ} {S : Set (Fin k → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (hGH : Nonempty (cay k S →g H)) (hHG : Nonempty (H →g cay k S))
    (hH : ∀ f : H →g H, Function.Bijective f)
    (r : ℕ) (hcol : (cay k S).Colorable (2 ^ r))
    (hclique : ∃ e : (Fin r → ZMod 2) ↪ (Fin k → ZMod 2),
      ∀ x y, x ≠ y → (cay k S).Adj (e x) (e y)) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  rcases hGH with ⟨fGH⟩
  rcases hHG with ⟨fHG⟩
  rcases hcol with ⟨c⟩
  rcases hclique with ⟨e, he⟩
  let eqv : Fin (2 ^ r) ≃ (Fin r → ZMod 2) := Fintype.equivOfCardEq (by simp)
  let φ : cay k S →g cay r {z | z ≠ 0} := {
    toFun := fun x => eqv (c x)
    map_rel' := fun h => (cay_complete_adj r _ _).mpr (eqv.injective.ne (c.map_rel h))
  }
  let ψ : cay r {z | z ≠ 0} →g cay k S := {
    toFun := e
    map_rel' := fun h => he _ _ ((cay_complete_adj r _ _).mp h)
  }
  exact ⟨r, {z | z ≠ 0}, finite_core_unique (φ.comp fHG) (fGH.comp ψ) hH (cay_complete_is_core r)⟩

/-! ### Linear-algebraic helpers over `ZMod 2` -/

private lemma clique_of_submodule {k r : ℕ} {S : Set (Fin k → ZMod 2)}
    (U : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hU : ∀ u ∈ U, u ≠ 0 → u ∈ S)
    (hr : Module.finrank (ZMod 2) U = r) :
    ∃ e : (Fin r → ZMod 2) ↪ (Fin k → ZMod 2),
      ∀ x y, x ≠ y → (cay k S).Adj (e x) (e y) := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) U hr
  let e : (Fin r → ZMod 2) ↪ (Fin k → ZMod 2) :=
    ⟨fun x => (b.equivFun.symm x : Fin k → ZMod 2),
      Subtype.val_injective.comp b.equivFun.symm.injective⟩
  refine ⟨e, fun x y hxy => ?_⟩
  rw [cay_adj_iff]
  have hne : e x ≠ e y := e.injective.ne hxy
  refine ⟨hne, hU (e x - e y) ?_ (sub_ne_zero.mpr hne)⟩
  exact U.sub_mem (b.equivFun.symm x).2 (b.equivFun.symm y).2

private lemma colorable_of_submodule_disjoint {k r : ℕ} {S : Set (Fin k → ZMod 2)}
    (U : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hU : ∀ s ∈ S, s ≠ 0 → s ∉ U)
    (hr : Module.finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ U) = r) :
    (cay k S).Colorable (2 ^ r) := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) ((Fin k → ZMod 2) ⧸ U) hr
  refine colorable_of_fintype (card_vec r) (fun x => b.equivFun (Submodule.mkQ U x)) ?_
  intro x y hxy hEq
  rw [cay_adj_iff] at hxy
  have hq : Submodule.mkQ U x = Submodule.mkQ U y := b.equivFun.injective hEq
  have hker : x - y ∈ LinearMap.ker (Submodule.mkQ U) := by
    rw [LinearMap.mem_ker, map_sub, hq, sub_self]
  have hmem : x - y ∈ U := by
    rwa [Submodule.ker_mkQ] at hker
  exact hU (x - y) hxy.2 (sub_ne_zero.mpr hxy.1) hmem

private lemma colorable_two_of_linearIndependent {k m : ℕ} {S : Set (Fin k → ZMod 2)}
    (v : Fin m → (Fin k → ZMod 2)) (hv : LinearIndependent (ZMod 2) v)
    (hS : ∀ s ∈ S, s ≠ 0 → s ∈ Set.range v) :
    (cay k S).Colorable 2 := by
  let W : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  let bW : Module.Basis (Fin m) (ZMod 2) W := Module.Basis.span hv
  let ℓ₀ : W →ₗ[ZMod 2] ZMod 2 := bW.constr (ZMod 2) (fun _ => (1 : ZMod 2))
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let ℓ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ℓ₀.comp (W.projectionOnto U hWU)
  refine colorable_of_fintype (ZMod.card 2) ℓ ?_
  intro x y hxy hEq
  rw [cay_adj_iff] at hxy
  obtain ⟨i, hi⟩ := hS (x - y) hxy.2 (sub_ne_zero.mpr hxy.1)
  have hmem : x - y ∈ W := Submodule.subset_span ⟨i, hi⟩
  have h1 : ℓ (x - y) = 1 := by
    change ℓ₀ (W.projectionOnto U hWU (x - y)) = 1
    rw [W.projectionOnto_apply_left hWU ⟨x - y, hmem⟩]
    have hbv : (⟨x - y, hmem⟩ : W) = bW i := by
      apply Subtype.ext
      dsimp only [bW]
      rw [Module.Basis.span_apply]
      exact hi.symm
    rw [hbv]
    simp [ℓ₀]
  have h0 : ℓ (x - y) = 0 := by
    rw [map_sub, hEq, sub_self]
  rw [h0] at h1
  exact zero_ne_one h1

private lemma linearIndependent_one {k : ℕ} {a : Fin k → ZMod 2} (ha : a ≠ 0) :
    LinearIndependent (ZMod 2) ![a] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
  rcases zmod2_eq_zero_or_one (g 0) with h0 | h0
  · intro i
    fin_cases i
    exact h0
  · rw [h0, one_smul] at hg
    exact absurd hg ha

private lemma linearIndependent_two {k : ℕ} {a b : Fin k → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    LinearIndependent (ZMod 2) ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (g 1) with h1 | h1
  · intro i
    fin_cases i
    · exact h0
    · exact h1
  · simp [h0, h1] at hg
    exact absurd hg hb
  · simp [h0, h1] at hg
    exact absurd hg ha
  · simp [h0, h1, vec_add_eq_zero_iff] at hg
    exact absurd hg hab

private lemma linearIndependent_three {k : ℕ} {a b c : Fin k → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b + c ≠ 0) :
    LinearIndependent (ZMod 2) ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (g 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (g 2) with h2 | h2
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · simp [h0, h1, h2] at hg
    exact absurd hg hc
  · simp [h0, h1, h2] at hg
    exact absurd hg hb
  · simp [h0, h1, h2, vec_add_eq_zero_iff] at hg
    exact absurd hg hbc
  · simp [h0, h1, h2] at hg
    exact absurd hg ha
  · simp [h0, h1, h2, vec_add_eq_zero_iff] at hg
    exact absurd hg hac
  · simp [h0, h1, h2, vec_add_eq_zero_iff] at hg
    exact absurd hg hab
  · simp [h0, h1, h2] at hg
    exact absurd hg habc

private lemma mem_span_singleton_zmod2 {k : ℕ} {a x : Fin k → ZMod 2} :
    x ∈ Submodule.span (ZMod 2) ({a} : Set (Fin k → ZMod 2)) ↔ x = 0 ∨ x = a := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma mem_span_pair_zmod2 {k : ℕ} {a b x : Fin k → ZMod 2} :
    x ∈ Submodule.span (ZMod 2) ({a, b} : Set (Fin k → ZMod 2)) ↔
      x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, d, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one d with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

private lemma range_vec_two {k : ℕ} (a b : Fin k → ZMod 2) :
    Set.range ![a, b] = {a, b} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma finrank_span_pair_zmod2 {k : ℕ} {a b : Fin k → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (Fin k → ZMod 2))) = 2 := by
  rw [← range_vec_two a b, finrank_span_eq_card (linearIndependent_two ha hb hab)]
  simp

private lemma finrank_quotient_eq {k : ℕ} (U : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    Module.finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ U) + Module.finrank (ZMod 2) U = k := by
  have h := Submodule.finrank_quotient_add_finrank U
  rw [Module.finrank_fin_fun] at h
  exact h

/-! ### Regime 3: All bipartite cube-like graphs -/

private lemma case_bipartite {k : ℕ} {S : Set (Fin k → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (hGH : Nonempty (cay k S →g H)) (hHG : Nonempty (H →g cay k S))
    (hH : ∀ f : H →g H, Function.Bijective f)
    (hcol2 : (cay k S).Colorable 2) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  by_cases hS : ∃ s ∈ S, s ≠ 0
  · rcases hS with ⟨s, hsS, hs0⟩
    have hclique : ∃ e : (Fin 1 → ZMod 2) ↪ (Fin k → ZMod 2),
        ∀ x y, x ≠ y → (cay k S).Adj (e x) (e y) := by
      refine clique_of_submodule (Submodule.span (ZMod 2) {s}) ?_ (finrank_span_singleton hs0)
      intro u hu hu0
      rw [mem_span_singleton_zmod2] at hu
      rcases hu with rfl | rfl
      · exact absurd rfl hu0
      · exact hsS
    exact master_chi_eq_omega hGH hHG hH 1 (by simpa using hcol2) hclique
  · have hS' : ∀ s ∈ S, s = 0 := fun s hs => Classical.byContradiction fun h0 => hS ⟨s, hs, h0⟩
    have hcol1 : (cay k S).Colorable (2 ^ 0) := by
      refine colorable_of_fintype (Fintype.card_fin 1) (fun _ => (0 : Fin 1)) ?_
      intro x y hxy
      rw [cay_adj_iff] at hxy
      exact absurd (hS' (x - y) hxy.2) (sub_ne_zero.mpr hxy.1)
    have hclique0 : ∃ e : (Fin 0 → ZMod 2) ↪ (Fin k → ZMod 2),
        ∀ x y, x ≠ y → (cay k S).Adj (e x) (e y) := by
      refine ⟨⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩, fun x y hxy => ?_⟩
      exact absurd (Subsingleton.elim x y) hxy
    exact master_chi_eq_omega hGH hHG hH 0 hcol1 hclique0

/-! ### Regime 4: All small-degree cube-like graphs `(S \ {0}).ncard ≤ 3` -/

private lemma case_small_degree {k : ℕ} {S : Set (Fin k → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (hGH : Nonempty (cay k S →g H)) (hHG : Nonempty (H →g cay k S))
    (hH : ∀ f : H →g H, Function.Bijective f)
    (hdeg : (S \ {0}).ncard ≤ 3) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  let F : Finset (Fin k → ZMod 2) := (Set.toFinite (S \ {0})).toFinset
  have hF_mem : ∀ x, x ∈ F ↔ x ∈ S ∧ x ≠ 0 := by
    intro x
    simp [F]
  have hF_card : F.card ≤ 3 := by
    rwa [← Set.ncard_eq_toFinset_card (S \ {0}) (Set.toFinite _)]
  match hc : F.card with
  | 0 =>
    have hF0 : F = ∅ := Finset.card_eq_zero.mp hc
    have hcol2 : (cay k S).Colorable 2 := by
      refine colorable_of_fintype (Fintype.card_fin 2) (fun _ => (0 : Fin 2)) ?_
      intro x y hxy
      rw [cay_adj_iff] at hxy
      have hmem : x - y ∈ F := (hF_mem (x - y)).mpr ⟨hxy.2, sub_ne_zero.mpr hxy.1⟩
      rw [hF0] at hmem
      simp at hmem
    exact case_bipartite hGH hHG hH hcol2
  | 1 =>
    obtain ⟨a, hF1⟩ := Finset.card_eq_one.mp hc
    have ha : a ≠ 0 := ((hF_mem a).mp (by simp [hF1])).2
    have hcol2 : (cay k S).Colorable 2 := by
      refine colorable_two_of_linearIndependent ![a] (linearIndependent_one ha) ?_
      intro s hsS hs0
      have hsF : s ∈ F := (hF_mem s).mpr ⟨hsS, hs0⟩
      rw [hF1, Finset.mem_singleton] at hsF
      exact ⟨0, by simp [hsF]⟩
    exact case_bipartite hGH hHG hH hcol2
  | 2 =>
    obtain ⟨a, b, hab, hF2⟩ := Finset.card_eq_two.mp hc
    have ha : a ≠ 0 := ((hF_mem a).mp (by simp [hF2])).2
    have hb : b ≠ 0 := ((hF_mem b).mp (by simp [hF2])).2
    have hcol2 : (cay k S).Colorable 2 := by
      refine colorable_two_of_linearIndependent ![a, b] (linearIndependent_two ha hb hab) ?_
      intro s hsS hs0
      have hsF : s ∈ F := (hF_mem s).mpr ⟨hsS, hs0⟩
      rw [hF2, Finset.mem_insert, Finset.mem_singleton] at hsF
      rcases hsF with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    exact case_bipartite hGH hHG hH hcol2
  | 3 =>
    obtain ⟨a, b, c, hab, hac, hbc, hF3⟩ := Finset.card_eq_three.mp hc
    have haS : a ∈ S ∧ a ≠ 0 := (hF_mem a).mp (by simp [hF3])
    have hbS : b ∈ S ∧ b ≠ 0 := (hF_mem b).mp (by simp [hF3])
    have hcS : c ∈ S ∧ c ≠ 0 := (hF_mem c).mp (by simp [hF3])
    by_cases habc : a + b + c = 0
    · have hc_eq : c = a + b := (vec_add_eq_zero_iff.mp habc).symm
      let U0 : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) {a, b}
      have hU0_rank : Module.finrank (ZMod 2) U0 = 2 :=
        finrank_span_pair_zmod2 haS.2 hbS.2 hab
      have hclique : ∃ e : (Fin 2 → ZMod 2) ↪ (Fin k → ZMod 2),
          ∀ x y, x ≠ y → (cay k S).Adj (e x) (e y) := by
        refine clique_of_submodule U0 ?_ hU0_rank
        intro u hu hu0
        rw [mem_span_pair_zmod2] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact absurd rfl hu0
        · exact haS.1
        · exact hbS.1
        · rw [← hc_eq]; exact hcS.1
      obtain ⟨U, hU0U⟩ := Submodule.exists_isCompl U0
      have hU_disj : ∀ s ∈ S, s ≠ 0 → s ∉ U := by
        intro s hsS hs0 hsU
        have hsF : s ∈ F := (hF_mem s).mpr ⟨hsS, hs0⟩
        rw [hF3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hsF
        have hsU0 : s ∈ U0 := by
          rw [mem_span_pair_zmod2]
          rcases hsF with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hc_eq))
        have hbot : s ∈ (⊥ : Submodule (ZMod 2) (Fin k → ZMod 2)) := by
          rw [← hU0U.inf_eq_bot]
          exact ⟨hsU0, hsU⟩
        exact hs0 hbot
      have hq_rank : Module.finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ U) = 2 := by
        have h1 := finrank_quotient_eq U
        have h2 := Submodule.finrank_add_eq_of_isCompl hU0U
        rw [Module.finrank_fin_fun] at h2
        omega
      have hcol4 : (cay k S).Colorable (2 ^ 2) :=
        colorable_of_submodule_disjoint U hU_disj hq_rank
      exact master_chi_eq_omega hGH hHG hH 2 hcol4 hclique
    · have hcol2 : (cay k S).Colorable 2 := by
        refine colorable_two_of_linearIndependent ![a, b, c]
          (linearIndependent_three haS.2 hbS.2 hcS.2 hab hac hbc habc) ?_
        intro s hsS hs0
        have hsF : s ∈ F := (hF_mem s).mpr ⟨hsS, hs0⟩
        rw [hF3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hsF
        rcases hsF with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨2, by simp⟩
      exact case_bipartite hGH hHG hH hcol2
  | n + 4 => omega

/-! ### Regime 5: All co-degree `≤ 2` cube-like graphs `((Set.univ \ {0}) \ S).ncard ≤ 2` -/

private lemma colorable_pow_sub_one_of_missing {k : ℕ} {S : Set (Fin k → ZMod 2)}
    {x : Fin k → ZMod 2} (hx0 : x ≠ 0) (hxS : x ∉ S) :
    (cay k S).Colorable (2 ^ (k - 1)) := by
  let L : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) {x}
  have hL_rank : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hx0
  have hq_rank : Module.finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ L) = k - 1 := by
    have h := finrank_quotient_eq L
    omega
  refine colorable_of_submodule_disjoint L ?_ hq_rank
  intro s hsS hs0 hsL
  rw [mem_span_singleton_zmod2] at hsL
  rcases hsL with rfl | rfl
  · exact hs0 rfl
  · exact hxS hsS

private lemma case_small_codegree {k : ℕ} {S : Set (Fin k → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (hGH : Nonempty (cay k S →g H)) (hHG : Nonempty (H →g cay k S))
    (hH : ∀ f : H →g H, Function.Bijective f)
    (hcodeg : ((Set.univ \ {0}) \ S).ncard ≤ 2) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  let M : Finset (Fin k → ZMod 2) := (Set.toFinite ((Set.univ \ {0}) \ S)).toFinset
  have hM_mem : ∀ v, v ∈ M ↔ v ≠ 0 ∧ v ∉ S := by
    intro v
    simp [M]
  have hM_card : M.card ≤ 2 := by
    rwa [← Set.ncard_eq_toFinset_card ((Set.univ \ {0}) \ S) (Set.toFinite _)]
  match hc : M.card with
  | 0 =>
    have hM0 : M = ∅ := Finset.card_eq_zero.mp hc
    have hcol : (cay k S).Colorable (2 ^ k) :=
      colorable_of_fintype (card_vec k) id (fun _ _ h => (cay_adj_iff.mp h).1)
    have hclique : ∃ e : (Fin k → ZMod 2) ↪ (Fin k → ZMod 2),
        ∀ x y, x ≠ y → (cay k S).Adj (e x) (e y) := by
      refine ⟨Function.Embedding.refl _, fun x y hxy => ?_⟩
      rw [cay_adj_iff]
      refine ⟨hxy, ?_⟩
      by_contra hnotS
      have hmem : x - y ∈ M := (hM_mem (x - y)).mpr ⟨sub_ne_zero.mpr hxy, hnotS⟩
      rw [hM0] at hmem
      simp at hmem
    exact master_chi_eq_omega hGH hHG hH k hcol hclique
  | 1 =>
    obtain ⟨x, hM1⟩ := Finset.card_eq_one.mp hc
    have hx : x ≠ 0 ∧ x ∉ S := (hM_mem x).mp (by simp [hM1])
    have hcol : (cay k S).Colorable (2 ^ (k - 1)) :=
      colorable_pow_sub_one_of_missing hx.1 hx.2
    let L : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) {x}
    have hL_rank : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hx.1
    obtain ⟨U, hLU⟩ := Submodule.exists_isCompl L
    have hU_rank : Module.finrank (ZMod 2) U = k - 1 := by
      have h := Submodule.finrank_add_eq_of_isCompl hLU
      rw [Module.finrank_fin_fun] at h
      omega
    have hclique : ∃ e : (Fin (k - 1) → ZMod 2) ↪ (Fin k → ZMod 2),
        ∀ u v, u ≠ v → (cay k S).Adj (e u) (e v) := by
      refine clique_of_submodule U ?_ hU_rank
      intro u hu hu0
      by_contra huS
      have huM : u ∈ M := (hM_mem u).mpr ⟨hu0, huS⟩
      rw [hM1, Finset.mem_singleton] at huM
      subst huM
      have hbot : u ∈ (⊥ : Submodule (ZMod 2) (Fin k → ZMod 2)) := by
        rw [← hLU.inf_eq_bot]
        exact ⟨Submodule.subset_span (Set.mem_singleton u), hu⟩
      exact hu0 hbot
    exact master_chi_eq_omega hGH hHG hH (k - 1) hcol hclique
  | 2 =>
    obtain ⟨x, y, hxy, hM2⟩ := Finset.card_eq_two.mp hc
    have hx : x ≠ 0 ∧ x ∉ S := (hM_mem x).mp (by simp [hM2])
    have hy : y ≠ 0 ∧ y ∉ S := (hM_mem y).mp (by simp [hM2])
    have hcol : (cay k S).Colorable (2 ^ (k - 1)) :=
      colorable_pow_sub_one_of_missing hx.1 hx.2
    let W0 : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) {x, y}
    have hW0_rank : Module.finrank (ZMod 2) W0 = 2 :=
      finrank_span_pair_zmod2 hx.1 hy.1 hxy
    obtain ⟨U, hW0U⟩ := Submodule.exists_isCompl W0
    have hU_rank : Module.finrank (ZMod 2) U = k - 2 := by
      have h := Submodule.finrank_add_eq_of_isCompl hW0U
      rw [Module.finrank_fin_fun] at h
      omega
    have hk2 : 2 ≤ k := by
      have h := Submodule.finrank_add_eq_of_isCompl hW0U
      rw [Module.finrank_fin_fun] at h
      omega
    have hxy0 : x + y ≠ 0 := by
      intro h0
      exact hxy (vec_add_eq_zero_iff.mp h0)
    let L : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) {x + y}
    have hL_rank : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hxy0
    have hL_le : L ≤ W0 := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (mem_span_pair_zmod2).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hUL_inf : U ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvU, hvL⟩
      have hvW0 : v ∈ W0 := hL_le hvL
      rw [← hW0U.inf_eq_bot]
      exact ⟨hvW0, hvU⟩
    have hUL_rank : Module.finrank (ZMod 2) ↥(U ⊔ L) = k - 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U L
      rw [hUL_inf, finrank_bot, add_zero, hU_rank, hL_rank] at h
      omega
    have hclique : ∃ e : (Fin (k - 1) → ZMod 2) ↪ (Fin k → ZMod 2),
        ∀ u v, u ≠ v → (cay k S).Adj (e u) (e v) := by
      refine clique_of_submodule (U ⊔ L) ?_ hUL_rank
      intro v hv hv0
      by_contra hvS
      have hvM : v ∈ M := (hM_mem v).mpr ⟨hv0, hvS⟩
      rw [hM2, Finset.mem_insert, Finset.mem_singleton] at hvM
      rw [Submodule.mem_sup] at hv
      rcases hv with ⟨u, huU, w, hwL, rfl⟩
      have hwW0 : w ∈ W0 := hL_le hwL
      have hu_eq_zero : ∀ z ∈ W0, u + w = z → u = 0 := by
        intro z hzW0 huz
        have huW0 : u ∈ W0 := by
          have : u = z - w := by
            rw [← huz, add_sub_cancel_right]
          rw [this]
          exact W0.sub_mem hzW0 hwW0
        have hbot : u ∈ (⊥ : Submodule (ZMod 2) (Fin k → ZMod 2)) := by
          rw [← hW0U.inf_eq_bot]
          exact ⟨huW0, huU⟩
        exact hbot
      rw [mem_span_singleton_zmod2] at hwL
      rcases hvM with huv | huv
      · have hu0 : u = 0 :=
          hu_eq_zero x (mem_span_pair_zmod2.mpr (Or.inr (Or.inl rfl))) huv
        rw [hu0, zero_add] at huv
        rcases hwL with rfl | rfl
        · exact hx.1 huv.symm
        · have hy0 : y = 0 := by
            have := congrArg (fun t => x + t) huv
            simpa [vec_add_left_cancel_self, vec_add_self] using this
          exact hy.1 hy0
      · have hu0 : u = 0 :=
          hu_eq_zero y (mem_span_pair_zmod2.mpr (Or.inr (Or.inr (Or.inl rfl)))) huv
        rw [hu0, zero_add] at huv
        rcases hwL with rfl | rfl
        · exact hy.1 huv.symm
        · have hx0 : x = 0 := by
            have := congrArg (fun t => t + y) huv
            simpa [vec_add_right_cancel_self, vec_add_self] using this
          exact hx.1 hx0
    exact master_chi_eq_omega hGH hHG hH (k - 1) hcol hclique
  | n + 3 => omega

/-! ### Regime 6: All dimension `k ≤ 3` cube-like graphs -/

private lemma case_dim_le_three {k : ℕ} {S : Set (Fin k → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (hGH : Nonempty (cay k S →g H)) (hHG : Nonempty (H →g cay k S))
    (hH : ∀ f : H →g H, Function.Bijective f)
    (hk : k ≤ 3) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  by_cases hk2 : k ≤ 2
  · have hdeg : (S \ {0}).ncard ≤ 3 := by
      let F : Finset (Fin k → ZMod 2) := (Set.toFinite (S \ {0})).toFinset
      have hF_eq : (S \ {0}).ncard = F.card :=
        Set.ncard_eq_toFinset_card (S \ {0}) (Set.toFinite _)
      have hsub : F ⊆ Finset.univ.erase (0 : Fin k → ZMod 2) := by
        intro x hx
        simp only [F, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hx
        exact Finset.mem_erase.mpr ⟨hx.2, Finset.mem_univ x⟩
      have hle : F.card ≤ (Finset.univ.erase (0 : Fin k → ZMod 2)).card :=
        Finset.card_le_card hsub
      have hcard_erase : (Finset.univ.erase (0 : Fin k → ZMod 2)).card = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
      have hpow : 2 ^ k ≤ 4 := by
        calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hk2
          _ = 4 := by norm_num
      omega
    exact case_small_degree hGH hHG hH hdeg
  · have hk3 : k = 3 := by omega
    subst hk3
    let F : Finset (Fin 3 → ZMod 2) := (Set.toFinite (S \ {0})).toFinset
    let M : Finset (Fin 3 → ZMod 2) := (Set.toFinite ((Set.univ \ {0}) \ S)).toFinset
    have hF_mem : ∀ v, v ∈ F ↔ v ∈ S ∧ v ≠ 0 := by
      intro v; simp [F]
    have hM_mem : ∀ v, v ∈ M ↔ v ≠ 0 ∧ v ∉ S := by
      intro v; simp [M]
    have hdisj : Disjoint F M := by
      rw [Finset.disjoint_left]
      intro v hvF hvM
      exact ((hM_mem v).mp hvM).2 ((hF_mem v).mp hvF).1
    have hunion : F ∪ M = Finset.univ.erase (0 : Fin 3 → ZMod 2) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, hF_mem, hM_mem]
      tauto
    have hsum : F.card + M.card = 7 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
      norm_num
    by_cases hF3 : F.card ≤ 3
    · have hdeg : (S \ {0}).ncard ≤ 3 := by
        rwa [Set.ncard_eq_toFinset_card (S \ {0}) (Set.toFinite _)]
      exact case_small_degree hGH hHG hH hdeg
    · by_cases hM2 : M.card ≤ 2
      · have hcodeg : ((Set.univ \ {0}) \ S).ncard ≤ 2 := by
          rwa [Set.ncard_eq_toFinset_card ((Set.univ \ {0}) \ S) (Set.toFinite _)]
        exact case_small_codegree hGH hHG hH hcodeg
      · have hM3 : M.card = 3 := by omega
        obtain ⟨a, b, c, hab, hac, hbc, hMeq⟩ := Finset.card_eq_three.mp hM3
        have ha : a ≠ 0 ∧ a ∉ S := (hM_mem a).mp (by simp [hMeq])
        have hb : b ≠ 0 ∧ b ∉ S := (hM_mem b).mp (by simp [hMeq])
        have hc : c ≠ 0 ∧ c ∉ S := (hM_mem c).mp (by simp [hMeq])
        by_cases habc : a + b + c = 0
        · have hc_eq : c = a + b := (vec_add_eq_zero_iff.mp habc).symm
          let U0 : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {a, b}
          have hU0_rank : Module.finrank (ZMod 2) U0 = 2 :=
            finrank_span_pair_zmod2 ha.1 hb.1 hab
          have hq_rank : Module.finrank (ZMod 2) ((Fin 3 → ZMod 2) ⧸ U0) = 1 := by
            have h := finrank_quotient_eq U0
            omega
          have hcol2 : (cay 3 S).Colorable 2 := by
            have hcol := colorable_of_submodule_disjoint U0 (S := S) ?_ hq_rank
            · simpa using hcol
            · intro s hsS hs0 hsU0
              rw [mem_span_pair_zmod2] at hsU0
              rcases hsU0 with rfl | rfl | rfl | rfl
              · exact hs0 rfl
              · exact ha.2 hsS
              · exact hb.2 hsS
              · rw [← hc_eq] at hsS; exact hc.2 hsS
          exact case_bipartite hGH hHG hH hcol2
        · have hcol4 : (cay 3 S).Colorable (2 ^ 2) :=
            colorable_pow_sub_one_of_missing ha.1 ha.2
          have hab0 : a + b ≠ 0 := by
            intro h0
            exact hab (vec_add_eq_zero_iff.mp h0)
          have hbc0 : b + c ≠ 0 := by
            intro h0
            exact hbc (vec_add_eq_zero_iff.mp h0)
          have hab_ne_bc : a + b ≠ b + c := by
            intro hEq
            have hsum' : (a + b) + (b + c) = 0 := vec_add_eq_zero_iff.mpr hEq
            have hac0 : a + c = 0 := by
              calc a + c = a + (b + (b + c)) := by rw [vec_add_left_cancel_self]
                _ = (a + b) + (b + c) := by rw [add_assoc]
                _ = 0 := hsum'
            exact hac (vec_add_eq_zero_iff.mp hac0)
          let U : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {a + b, b + c}
          have hU_rank : Module.finrank (ZMod 2) U = 2 :=
            finrank_span_pair_zmod2 hab0 hbc0 hab_ne_bc
          have hclique : ∃ e : (Fin 2 → ZMod 2) ↪ (Fin 3 → ZMod 2),
              ∀ x y, x ≠ y → (cay 3 S).Adj (e x) (e y) := by
            refine clique_of_submodule U ?_ hU_rank
            intro u hu hu0
            by_contra huS
            have huM : u ∈ M := (hM_mem u).mpr ⟨hu0, huS⟩
            rw [hMeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huM
            rw [mem_span_pair_zmod2] at hu
            have hab_bc : (a + b) + (b + c) = a + c := by
              rw [add_assoc, vec_add_left_cancel_self]
            rw [hab_bc] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact hu0 rfl
            · rcases huM with h | h | h
              · exact hb.1 (by
                  have := congrArg (fun t => a + t) h
                  simpa [vec_add_left_cancel_self, vec_add_self] using this)
              · exact ha.1 (by
                  have := congrArg (fun t => t + b) h
                  simpa [vec_add_right_cancel_self, vec_add_self] using this)
              · exact habc (by rw [h, vec_add_self])
            · rcases huM with h | h | h
              · exact habc (by rw [add_assoc, h, vec_add_self])
              · exact hc.1 (by
                  have := congrArg (fun t => b + t) h
                  simpa [vec_add_left_cancel_self, vec_add_self] using this)
              · exact hb.1 (by
                  have := congrArg (fun t => t + c) h
                  simpa [vec_add_right_cancel_self, vec_add_self] using this)
            · rcases huM with h | h | h
              · exact hc.1 (by
                  have := congrArg (fun t => a + t) h
                  simpa [vec_add_left_cancel_self, vec_add_self] using this)
              · exact habc (by rw [add_right_comm, h, vec_add_self])
              · exact ha.1 (by
                  have := congrArg (fun t => t + c) h
                  simpa [vec_add_right_cancel_self, vec_add_self] using this)
          exact master_chi_eq_omega hGH hHG hH 2 hcol4 hclique

/-! ### Assembly of `H1` -/

theorem h1 : OMA.R_opg_cores_of_cayley_graphs_R1.H1 := by
  intro k S W _ H hGH hHG hH hcases
  rcases hcases with hcore | ⟨r, hcol, hclique⟩ | hbip | hdeg | hcodeg | hdim
  · rcases hGH with ⟨fGH⟩
    rcases hHG with ⟨fHG⟩
    exact ⟨k, S, finite_core_unique fHG fGH hH hcore⟩
  · exact master_chi_eq_omega hGH hHG hH r hcol hclique
  · exact case_bipartite hGH hHG hH hbip
  · exact case_small_degree hGH hHG hH hdeg
  · exact case_small_codegree hGH hHG hH hcodeg
  · exact case_dim_le_three hGH hHG hH hdim

end CubelikeCoreH1

theorem OMA.solution : OMA.R_opg_cores_of_cayley_graphs_R1.H1 :=
  CubelikeCoreH1.h1
