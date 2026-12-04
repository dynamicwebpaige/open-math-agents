import OMAStatements.S_arxiv_2008_00561

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for path pivot-minor linear rank-width (arXiv:2008.00561, Conjecture 3)

We establish the foundational toolkit for `OMA.S_arxiv_2008_00561.main` and prove the cases
`k = 1`, `k = 2`, and `k = 3` unconditionally:
1. Induced-subgraph pivot commutativity (`localComplement_comap`, `isPivot_comap`,
   `reflTransGen_isPivot_comap`, `hasPathPivotMinor_of_induced`, `hasPathPivotMinor_comap`):
   pivoting on an edge inside an induced subgraph commutes with restriction, so the class of
   `P_k`-pivot-minor-free graphs is hereditary.
2. Linear-algebra toolkit for `cutRank` over `ZMod 2` (`cutRank_le_of_row_set`,
   `cutRank_eq_zero_of_no_cross`, `cutRank_le_one_of_row_pattern`,
   `cutRank_le_two_of_row_patterns`, `exists_order_of_disconnected_split`,
   `exists_order_of_connected_bound`): bounding cut ranks by the number of distinct nonzero row
   patterns and concatenating vertex orderings across connected components.
3. Unconditional proofs of the small cases:
   - `k = 1` with `bound = 0` (`case_k_eq_one`),
   - `k = 2` with `bound = 0` (`case_k_eq_two`),
   - `k = 3` with `bound = 1` (`case_k_eq_three`), via the characterization that every connected
     `P_3`-free graph is a clique (`adj_of_reachable_of_no_P3`).

We then split the remaining conjecture cleanly into two hypotheses:
- `H1`: The `k = 4` case (every `P_4`-pivot-minor-free graph has uniformly bounded linear
  rank-width).
- `H2`: The remaining open conjecture for all `k ≥ 5`.
-/

namespace OMA.R_arxiv_2008_00561_R1

open OMA.S_arxiv_2008_00561 (localComplement IsPivot HasPathPivotMinor cutRank)

/-! ### Part 1: Local complementation, pivoting, and induced subgraphs -/

/-- Explicit adjacency characterization of `localComplement`. -/
lemma localComplement_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v x y : Fin n) :
    (localComplement G v).Adj x y ↔
      x ≠ y ∧ ((G.Adj v x ∧ G.Adj v y ∧ ¬ G.Adj x y) ∨
        (¬ (G.Adj v x ∧ G.Adj v y) ∧ G.Adj x y)) := by
  classical
  unfold localComplement
  rw [SimpleGraph.fromRel_adj]
  by_cases h1 : G.Adj v x
  · by_cases h2 : G.Adj v y
    · simp [h1, h2, SimpleGraph.adj_comm]
    · simp [h2, SimpleGraph.adj_comm]
  · simp [h1, SimpleGraph.adj_comm]

/-- Local complementation at a vertex inside an induced subgraph commutes with restriction. -/
lemma localComplement_comap {m n : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin m))
    (e : Fin m ↪ Fin n) (he : ∀ a b : Fin m, G.Adj (e a) (e b) ↔ F.Adj a b)
    (v a b : Fin m) :
    (localComplement G (e v)).Adj (e a) (e b) ↔ (localComplement F v).Adj a b := by
  rw [localComplement_adj, localComplement_adj]
  simp only [e.injective.ne_iff, he]

/-- A single edge pivot on an induced subgraph lifts to a single edge pivot on the ambient graph. -/
lemma isPivot_comap {m n : ℕ} (G : SimpleGraph (Fin n)) {F F' : SimpleGraph (Fin m)}
    (e : Fin m ↪ Fin n) (he : ∀ a b : Fin m, G.Adj (e a) (e b) ↔ F.Adj a b)
    (hpiv : IsPivot F F') :
    ∃ G' : SimpleGraph (Fin n), IsPivot G G' ∧
      ∀ a b : Fin m, G'.Adj (e a) (e b) ↔ F'.Adj a b := by
  rcases hpiv with ⟨u, v, huv, rfl⟩
  refine ⟨localComplement (localComplement (localComplement G (e u)) (e v)) (e u),
    ⟨e u, e v, (he u v).mpr huv, rfl⟩, ?_⟩
  have h1 : ∀ a b : Fin m,
      (localComplement G (e u)).Adj (e a) (e b) ↔ (localComplement F u).Adj a b :=
    fun a b => localComplement_comap G F e he u a b
  have h2 : ∀ a b : Fin m,
      (localComplement (localComplement G (e u)) (e v)).Adj (e a) (e b) ↔
        (localComplement (localComplement F u) v).Adj a b :=
    fun a b => localComplement_comap _ _ e h1 v a b
  intro a b
  exact localComplement_comap _ _ e h2 u a b

/-- Any sequence of pivots on an induced subgraph lifts to a sequence of pivots on the ambient graph. -/
lemma reflTransGen_isPivot_comap {m n : ℕ} {F F' : SimpleGraph (Fin m)}
    (hpiv : Relation.ReflTransGen IsPivot F F') :
    ∀ (G : SimpleGraph (Fin n)) (e : Fin m ↪ Fin n),
      (∀ a b : Fin m, G.Adj (e a) (e b) ↔ F.Adj a b) →
      ∃ G' : SimpleGraph (Fin n), Relation.ReflTransGen IsPivot G G' ∧
        ∀ a b : Fin m, G'.Adj (e a) (e b) ↔ F'.Adj a b := by
  induction hpiv with
  | refl =>
    intro G e he
    exact ⟨G, Relation.ReflTransGen.refl, he⟩
  | tail _ hstep ih =>
    intro G e he
    rcases ih G e he with ⟨G₁, hG₁, he₁⟩
    rcases isPivot_comap G₁ e he₁ hstep with ⟨G₂, hG₂, he₂⟩
    exact ⟨G₂, Relation.ReflTransGen.tail hG₁ hG₂, he₂⟩

/-- Path pivot-minors lift from any induced subgraph to the ambient graph. -/
lemma hasPathPivotMinor_of_induced {m n k : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin m))
    (e : Fin m ↪ Fin n) (he : ∀ a b : Fin m, G.Adj (e a) (e b) ↔ F.Adj a b)
    (hF : HasPathPivotMinor F k) :
    HasPathPivotMinor G k := by
  rcases hF with ⟨F', hF', w, hw⟩
  rcases reflTransGen_isPivot_comap hF' G e he with ⟨G', hG', he'⟩
  refine ⟨G', hG', w.trans e, ?_⟩
  intro i j
  simp only [Function.Embedding.trans_apply]
  rw [he' (w i) (w j)]
  exact hw i j

/-- Special case of `hasPathPivotMinor_of_induced` for `G.comap e`. -/
lemma hasPathPivotMinor_comap {m n k : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ↪ Fin n)
    (h : HasPathPivotMinor (G.comap e) k) :
    HasPathPivotMinor G k :=
  hasPathPivotMinor_of_induced G (G.comap e) e (fun _ _ => Iff.rfl) h

/-- An induced path in `G` is immediately a path pivot-minor (via zero pivots). -/
lemma hasPathPivotMinor_of_induced_path {n k : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin k ↪ Fin n)
    (hv : ∀ i j : Fin k, G.Adj (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    HasPathPivotMinor G k :=
  ⟨G, Relation.ReflTransGen.refl, v, hv⟩

/-! ### Part 2: `cutRank` linear algebra toolkit over `ZMod 2` -/

/-- If every row `i < k` of the cut matrix is either zero or matches some vector in a finite set
`S` of `ZMod 2` row vectors, then `cutRank G order k ≤ S.card`. -/
lemma cutRank_le_of_row_set {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ) (S : Finset (Fin n → ZMod 2))
    (hS : ∀ i : Fin n, i.val < k →
      (∀ j : Fin n, k ≤ j.val → ¬ G.Adj (order i) (order j)) ∨
      ∃ w ∈ S, ∀ j : Fin n,
        (k ≤ j.val ∧ G.Adj (order i) (order j) → w j = 1) ∧
        (¬ (k ≤ j.val ∧ G.Adj (order i) (order j)) → w j = 0)) :
    cutRank G order k ≤ S.card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold cutRank
  set M : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun i j : Fin n =>
      if i.val < k ∧ k ≤ j.val ∧ G.Adj (order i) (order j) then (1 : ZMod 2) else 0
  rw [← Matrix.rank_transpose M, Matrix.rank_eq_finrank_span_cols]
  have hle :
      Submodule.span (ZMod 2) (Set.range M.transpose.col) ≤
        Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < k
    · rcases hS i hi with h0 | ⟨w, hwS, hw⟩
      · have hrow : M.transpose.col i = 0 := by
          ext j
          simp only [M, Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply,
            ite_eq_right_iff]
          rintro ⟨_, hj, hadj⟩
          exact absurd hadj (h0 j hj)
        rw [hrow]
        exact Submodule.zero_mem _
      · have hrow : M.transpose.col i = w := by
          ext j
          simp only [M, Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply, hi, true_and]
          split_ifs with hcond
          · exact (hw j).1 hcond |>.symm
          · exact (hw j).2 hcond |>.symm
        rw [hrow]
        exact Submodule.subset_span hwS
    · have hrow : M.transpose.col i = 0 := by
        ext j
        simp only [M, Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply, hi, false_and,
          ↓reduceIte, Pi.zero_apply]
      rw [hrow]
      exact Submodule.zero_mem _
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.transpose.col))
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2))) :=
        Submodule.finrank_mono hle
    _ ≤ (S : Set (Fin n → ZMod 2)).toFinset.card := finrank_span_le_card (S : Set (Fin n → ZMod 2))
    _ = S.card := by simp

/-- If no edge crosses cut `k`, then `cutRank G order k = 0`. -/
lemma cutRank_eq_zero_of_no_cross {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ)
    (hno : ∀ i j : Fin n, i.val < k → k ≤ j.val → ¬ G.Adj (order i) (order j)) :
    cutRank G order k = 0 := by
  have hle : cutRank G order k ≤ (∅ : Finset (Fin n → ZMod 2)).card :=
    cutRank_le_of_row_set G order k ∅ (fun i hi => Or.inl (fun j hj => hno i j hi hj))
  simpa using hle

/-- If every row `i < k` either has no edges crossing cut `k` or matches a single predicate `Q`
on indices `j ≥ k`, then `cutRank G order k ≤ 1`. -/
lemma cutRank_le_one_of_row_pattern {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ) (Q : Fin n → Prop)
    (hQ : ∀ i : Fin n, i.val < k →
      (∀ j : Fin n, k ≤ j.val → ¬ G.Adj (order i) (order j)) ∨
      (∀ j : Fin n, k ≤ j.val → (G.Adj (order i) (order j) ↔ Q j))) :
    cutRank G order k ≤ 1 := by
  classical
  let w : Fin n → ZMod 2 := fun j => if k ≤ j.val ∧ Q j then (1 : ZMod 2) else 0
  have hle := cutRank_le_of_row_set G order k {w} (by
    intro i hi
    rcases hQ i hi with h0 | h1
    · exact Or.inl h0
    · refine Or.inr ⟨w, by simp, fun j => ?_⟩
      constructor
      · rintro ⟨hj, hadj⟩
        simp [w, hj, (h1 j hj).mp hadj]
      · intro hnot
        by_cases hj : k ≤ j.val
        · have hnQ : ¬ Q j := fun hQj => hnot ⟨hj, (h1 j hj).mpr hQj⟩
          simp [w, hj, hnQ]
        · simp [w, hj])
  simpa using hle

/-- If every row `i < k` either has no edges crossing cut `k` or matches one of two predicates
`Q₁`, `Q₂` on indices `j ≥ k`, then `cutRank G order k ≤ 2`. -/
lemma cutRank_le_two_of_row_patterns {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ) (Q₁ Q₂ : Fin n → Prop)
    (hQ : ∀ i : Fin n, i.val < k →
      (∀ j : Fin n, k ≤ j.val → ¬ G.Adj (order i) (order j)) ∨
      (∀ j : Fin n, k ≤ j.val → (G.Adj (order i) (order j) ↔ Q₁ j)) ∨
      (∀ j : Fin n, k ≤ j.val → (G.Adj (order i) (order j) ↔ Q₂ j))) :
    cutRank G order k ≤ 2 := by
  classical
  let w₁ : Fin n → ZMod 2 := fun j => if k ≤ j.val ∧ Q₁ j then (1 : ZMod 2) else 0
  let w₂ : Fin n → ZMod 2 := fun j => if k ≤ j.val ∧ Q₂ j then (1 : ZMod 2) else 0
  have hle := cutRank_le_of_row_set G order k {w₁, w₂} (by
    intro i hi
    rcases hQ i hi with h0 | h1 | h2
    · exact Or.inl h0
    · refine Or.inr ⟨w₁, by simp, fun j => ?_⟩
      constructor
      · rintro ⟨hj, hadj⟩
        simp [w₁, hj, (h1 j hj).mp hadj]
      · intro hnot
        by_cases hj : k ≤ j.val
        · have hnQ : ¬ Q₁ j := fun hQj => hnot ⟨hj, (h1 j hj).mpr hQj⟩
          simp [w₁, hj, hnQ]
        · simp [w₁, hj]
    · refine Or.inr ⟨w₂, by simp, fun j => ?_⟩
      constructor
      · rintro ⟨hj, hadj⟩
        simp [w₂, hj, (h2 j hj).mp hadj]
      · intro hnot
        by_cases hj : k ≤ j.val
        · have hnQ : ¬ Q₂ j := fun hQj => hnot ⟨hj, (h2 j hj).mpr hQj⟩
          simp [w₂, hj, hnQ]
        · simp [w₂, hj])
  exact hle.trans Finset.card_le_two

/-- If every row of `A` is zero or the image under a linear map `φ` of a row of `B`, then
`A.rank ≤ B.rank`. -/
private lemma rank_le_of_rows_in_map {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hrows : ∀ i : Fin n, A.transpose.col i = 0 ∨ ∃ r : Fin m, A.transpose.col i = φ (B.transpose.col r)) :
    A.rank ≤ B.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Matrix.rank_transpose A, ← Matrix.rank_transpose B,
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hle :
      Submodule.span (ZMod 2) (Set.range A.transpose.col) ≤
        (Submodule.span (ZMod 2) (Set.range B.transpose.col)).map φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hrows i with h0 | ⟨r, hr⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · exact ⟨B.transpose.col r, Submodule.subset_span ⟨r, rfl⟩, hr.symm⟩
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.transpose.col))
      ≤ Module.finrank (ZMod 2) ((Submodule.span (ZMod 2) (Set.range B.transpose.col)).map φ) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B.transpose.col)) :=
        Submodule.finrank_map_le φ _

/-- Concatenating orderings across a disconnected vertex bipartition preserves the `cutRank` bound. -/
lemma exists_order_of_disconnected_split {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ)
    (P : Fin n → Prop) [DecidablePred P]
    (hsplit : ∀ x y : Fin n, P x → ¬ P y → ¬ G.Adj x y)
    {m₁ m₂ : ℕ} (e₁ : Fin m₁ ≃ {x : Fin n // P x}) (e₂ : Fin m₂ ≃ {x : Fin n // ¬ P x})
    (h1 : ∃ σ₁ : Equiv.Perm (Fin m₁), ∀ j ≤ m₁,
      cutRank (G.comap (fun i => (e₁ i).val)) σ₁ j ≤ b)
    (h2 : ∃ σ₂ : Equiv.Perm (Fin m₂), ∀ j ≤ m₂,
      cutRank (G.comap (fun i => (e₂ i).val)) σ₂ j ≤ b) :
    ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ b := by
  classical
  rcases h1 with ⟨σ₁, hσ₁⟩
  rcases h2 with ⟨σ₂, hσ₂⟩
  have hsum_equiv : Fin m₁ ⊕ Fin m₂ ≃ Fin n :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl P)
  have hm : m₁ + m₂ = n := by
    have hc := Fintype.card_congr hsum_equiv
    simpa [Fintype.card_sum, Fintype.card_fin] using hc
  let order : Equiv.Perm (Fin n) :=
    ((finCongr hm.symm).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr (σ₁.trans e₁) (σ₂.trans e₂)).trans (Equiv.sumCompl P))
  have horder_lt : ∀ (i : Fin n) (hi : i.val < m₁),
      order i = (e₁ (σ₁ ⟨i.val, hi⟩)).val := by
    intro i hi
    have hcast : finCongr hm.symm i = Fin.castAdd m₂ ⟨i.val, hi⟩ := by
      ext
      simp
    simp only [order, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  have horder_ge : ∀ (i : Fin n) (hi : ¬ i.val < m₁),
      order i = (e₂ (σ₂ ⟨i.val - m₁, by omega⟩)).val := by
    intro i hi
    have hcast : finCongr hm.symm i = Fin.natAdd m₁ ⟨i.val - m₁, by omega⟩ := by
      ext
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    simp only [order, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  refine ⟨order, fun j hj => ?_⟩
  by_cases hjm : j ≤ m₁
  · have hbound : cutRank G order j ≤ cutRank (G.comap (fun i => (e₁ i).val)) σ₁ j := by
      unfold cutRank
      let φ : (Fin m₁ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
        { toFun := fun v l => if hl : l.val < m₁ then v ⟨l.val, hl⟩ else 0
          map_add' := fun u v => by
            ext l
            by_cases hl : l.val < m₁ <;> simp [hl]
          map_smul' := fun c v => by
            ext l
            by_cases hl : l.val < m₁ <;> simp [hl] }
      refine rank_le_of_rows_in_map _ _ φ ?_
      intro i
      by_cases hi : i.val < m₁
      · right
        refine ⟨⟨i.val, hi⟩, ?_⟩
        ext l
        by_cases hl : l.val < m₁
        · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, Matrix.transpose_apply,
            Matrix.of_apply, hl, ↓reduceDIte, horder_lt i hi, horder_lt l hl, SimpleGraph.comap_adj]
        · have hno : ¬ G.Adj (order i) (order l) := by
            rw [horder_lt i hi, horder_ge l hl]
            exact hsplit _ _ (e₁ (σ₁ ⟨i.val, hi⟩)).property (e₂ (σ₂ ⟨l.val - m₁, by omega⟩)).property
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, Matrix.transpose_apply,
            Matrix.of_apply, hl, ↓reduceDIte, hno, and_false, ↓reduceIte]
      · left
        ext l
        have hij : ¬ i.val < j := by omega
        simp only [Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply, hij, false_and,
          ↓reduceIte, Pi.zero_apply]
    exact hbound.trans (hσ₁ j hjm)
  · have hjm2 : j - m₁ ≤ m₂ := by omega
    have hbound : cutRank G order j ≤ cutRank (G.comap (fun i => (e₂ i).val)) σ₂ (j - m₁) := by
      unfold cutRank
      let ψ : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
        { toFun := fun v l => if hl : m₁ ≤ l.val then v ⟨l.val - m₁, by omega⟩ else 0
          map_add' := fun u v => by
            ext l
            by_cases hl : m₁ ≤ l.val <;> simp [hl]
          map_smul' := fun c v => by
            ext l
            by_cases hl : m₁ ≤ l.val <;> simp [hl] }
      refine rank_le_of_rows_in_map _ _ ψ ?_
      intro i
      by_cases hi : i.val < m₁
      · left
        ext l
        simp only [Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply,
          ite_eq_right_iff]
        rintro ⟨_, hjl, hadj⟩
        have hl : ¬ l.val < m₁ := by omega
        rw [horder_lt i hi, horder_ge l hl] at hadj
        exact absurd hadj
          (hsplit _ _ (e₁ (σ₁ ⟨i.val, hi⟩)).property (e₂ (σ₂ ⟨l.val - m₁, by omega⟩)).property)
      · right
        refine ⟨⟨i.val - m₁, by omega⟩, ?_⟩
        ext l
        by_cases hl : m₁ ≤ l.val
        · have hl' : ¬ l.val < m₁ := by omega
          have h1_iff : i.val < j ↔ i.val - m₁ < j - m₁ := by omega
          have h2_iff : j ≤ l.val ↔ j - m₁ ≤ l.val - m₁ := by omega
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, Matrix.transpose_apply,
            Matrix.of_apply, hl, ↓reduceDIte, horder_ge i hi, horder_ge l hl',
            SimpleGraph.comap_adj, h1_iff, h2_iff]
        · have hjl : ¬ j ≤ l.val := by omega
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, Matrix.transpose_apply,
            Matrix.of_apply, hl, ↓reduceDIte, hjl, false_and, and_false, ↓reduceIte]
    exact hbound.trans (hσ₂ (j - m₁) hjm2)

/-- Component-concatenation theorem: for any hereditary graph property `P`, a uniform `cutRank`
bound on connected graphs in `P` extends to all graphs in `P`. -/
lemma exists_order_of_connected_bound (b : ℕ)
    (P : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop)
    (hhered : ∀ {m k : ℕ} (G : SimpleGraph (Fin m)) (e : Fin k ↪ Fin m),
      P G → P (G.comap e))
    (hconn : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected → P H →
      ∃ order : Equiv.Perm (Fin m), ∀ j ≤ m, cutRank H order j ≤ b) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), P G →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hPG
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨Equiv.refl (Fin 0), fun j _ => ?_⟩
      have h0 : cutRank G (Equiv.refl (Fin 0)) j = 0 :=
        cutRank_eq_zero_of_no_cross G (Equiv.refl (Fin 0)) j (fun i => Fin.elim0 i)
      omega
    · by_cases hGconn : G.Connected
      · exact hconn n G hGconn hPG
      · classical
        have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        let v₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        let Q : Fin n → Prop := fun x => G.Reachable v₀ x
        have hQ0 : Q v₀ := SimpleGraph.Reachable.refl v₀
        have hex_notQ : ∃ w : Fin n, ¬ Q w := by
          by_contra hall
          push Not at hall
          apply hGconn
          refine SimpleGraph.Connected.mk (fun x y => ?_)
          exact (hall x).symm.trans (hall y)
        rcases hex_notQ with ⟨w₀, hw₀⟩
        have hsplit : ∀ x y : Fin n, Q x → ¬ Q y → ¬ G.Adj x y := by
          intro x y hx hy hadj
          exact hy (hx.trans hadj.reachable)
        let m₁ := Fintype.card {x : Fin n // Q x}
        let m₂ := Fintype.card {x : Fin n // ¬ Q x}
        let e₁ : Fin m₁ ≃ {x : Fin n // Q x} := (Fintype.equivFin {x : Fin n // Q x}).symm
        let e₂ : Fin m₂ ≃ {x : Fin n // ¬ Q x} := (Fintype.equivFin {x : Fin n // ¬ Q x}).symm
        have hm₁_pos : 0 < m₁ := Fintype.card_pos_iff.mpr ⟨⟨v₀, hQ0⟩⟩
        have hm₂_pos : 0 < m₂ := Fintype.card_pos_iff.mpr ⟨⟨w₀, hw₀⟩⟩
        have hsum : m₁ + m₂ = n := by
          have hc := Fintype.card_congr ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl Q))
          simpa [Fintype.card_sum, Fintype.card_fin] using hc
        have hm₁_lt : m₁ < n := by omega
        have hm₂_lt : m₂ < n := by omega
        let emb₁ : Fin m₁ ↪ Fin n :=
          ⟨fun i => (e₁ i).val, fun a b hab => e₁.injective (Subtype.ext hab)⟩
        let emb₂ : Fin m₂ ↪ Fin n :=
          ⟨fun i => (e₂ i).val, fun a b hab => e₂.injective (Subtype.ext hab)⟩
        exact exists_order_of_disconnected_split G b Q hsplit e₁ e₂
          (ih m₁ hm₁_lt (G.comap emb₁) (hhered G emb₁ hPG))
          (ih m₂ hm₂_lt (G.comap emb₂) (hhered G emb₂ hPG))

/-! ### Part 3: Unconditional solutions for `k = 1`, `k = 2`, and `k = 3` -/

/-- In a graph with no induced `P_3`, any two distinct vertices joined by a walk are adjacent. -/
lemma adj_of_reachable_of_no_P3 {V : Type*} {G : SimpleGraph V}
    (hnoP3 : ∀ a b c : V, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c)
    {x y : V} (hreach : G.Reachable x y) (hne : x ≠ y) :
    G.Adj x y := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact absurd rfl hne
  | @cons u v w huv p' ih =>
    by_cases hvw : v = w
    · subst hvw
      exact huv
    · exact hnoP3 u v w huv (ih hvw) hne

/-- Unconditional `k = 1` case (`bound = 0`): a graph with no `P_1` pivot-minor is empty. -/
theorem case_k_eq_one :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G 1 →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ 0 := by
  intro n G hno
  by_cases hn : n = 0
  · subst hn
    refine ⟨Equiv.refl (Fin 0), fun j _ => ?_⟩
    rw [cutRank_eq_zero_of_no_cross G (Equiv.refl (Fin 0)) j (fun i => Fin.elim0 i)]
  · exfalso
    apply hno
    let v : Fin 1 ↪ Fin n :=
      ⟨fun _ => ⟨0, Nat.pos_of_ne_zero hn⟩, fun a b _ => Subsingleton.elim a b⟩
    refine hasPathPivotMinor_of_induced_path G v ?_
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp

/-- Unconditional `k = 2` case (`bound = 0`): a graph with no `P_2` pivot-minor is edgeless. -/
theorem case_k_eq_two :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G 2 →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ 0 := by
  intro n G hno
  have hedgeless : ∀ x y : Fin n, ¬ G.Adj x y := by
    intro x y hadj
    apply hno
    have hxy : x ≠ y := G.ne_of_adj hadj
    let v : Fin 2 ↪ Fin n :=
      ⟨![x, y], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    have hv0 : v 0 = x := rfl
    have hv1 : v 1 = y := rfl
    refine hasPathPivotMinor_of_induced_path G v ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hv0, hv1, hadj, hadj.symm]
  refine ⟨Equiv.refl (Fin n), fun j _ => ?_⟩
  rw [cutRank_eq_zero_of_no_cross G (Equiv.refl (Fin n)) j (fun x y _ _ => hedgeless x y)]

/-- Unconditional `k = 3` case (`bound = 1`): every connected component of a `P_3`-pivot-minor-free
graph is a clique, giving linear rank-width at most `1`. -/
theorem case_k_eq_three :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G 3 →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ 1 := by
  refine exists_order_of_connected_bound 1 (fun G => ¬ HasPathPivotMinor G 3)
    (fun G e hno hcomap => hno (hasPathPivotMinor_comap G e hcomap)) ?_
  intro n G hconn hno
  have hnoP3 : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
    intro a b c hab hbc hac
    by_contra hnac
    apply hno
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hbc_ne : b ≠ c := G.ne_of_adj hbc
    let v : Fin 3 ↪ Fin n :=
      ⟨![a, b, c], by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all⟩
    have hv0 : v 0 = a := rfl
    have hv1 : v 1 = b := rfl
    have hv2 : v 2 = c := rfl
    refine hasPathPivotMinor_of_induced_path G v ?_
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hv0, hv1, hv2, hab, hab.symm, hbc, hbc.symm, hnac, hnca]
  have hclique : ∀ x y : Fin n, x ≠ y → G.Adj x y :=
    fun x y hxy => adj_of_reachable_of_no_P3 hnoP3 (hconn.preconnected x y) hxy
  refine ⟨Equiv.refl (Fin n), fun j _ => ?_⟩
  refine cutRank_le_one_of_row_pattern G (Equiv.refl (Fin n)) j (fun _ => True) ?_
  intro i hi
  right
  intro l hl
  have hil : i ≠ l := by
    intro h
    subst h
    omega
  simp [hclique i l hil]

/-! ### Part 4: Reduction hypotheses and main theorem -/

/-- The `k = 4` case: every `P_4`-pivot-minor-free graph has uniformly bounded linear rank-width. -/
def H1 : Prop :=
  ∃ bound : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ OMA.S_arxiv_2008_00561.HasPathPivotMinor G 4 →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n,
        OMA.S_arxiv_2008_00561.cutRank G order j ≤ bound

/-- The remaining open conjecture for all `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ bound : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ OMA.S_arxiv_2008_00561.HasPathPivotMinor G k →
        ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n,
          OMA.S_arxiv_2008_00561.cutRank G order j ≤ bound

/-- Combining the unconditional `k = 1, 2, 3` proofs with `H1` (`k = 4`) and `H2` (`k ≥ 5`)
yields the full conjecture `OMA.S_arxiv_2008_00561.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00561.main := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨0, case_k_eq_one⟩
  · by_cases hk2 : k = 2
    · subst hk2
      exact ⟨0, case_k_eq_two⟩
    · by_cases hk3 : k = 3
      · subst hk3
        exact ⟨1, case_k_eq_three⟩
      · by_cases hk4 : k = 4
        · subst hk4
          exact h1
        · exact h2 k (by omega)

end OMA.R_arxiv_2008_00561_R1
