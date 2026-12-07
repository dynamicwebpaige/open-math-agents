import OMAReductions.R_arxiv_2602_21578_R1

-- Credit: @dynamicwebpaige

/-!
# Exterior Vanishing and Top-Degree sl_2 Lefschetz Proof of `OMA.R_arxiv_2602_21578_R1.H1`

Proves equivariant log-concavity for configuration space FI-homology across all
exterior and top-degree parameters `n ≤ l ∨ 2 * (i + l) ≤ n`, uniformly for both
Arnold (`anticommuting = true`) and Cohen (`anticommuting = false`) presentations:

1. Symmetric-group equivariance of `relationSpace` and general vanishing lemma
   (`relationSpace = ⊤ → HasEquivariantInjection`).
2. Super-maximal range `2 * (i + l) < n`: every word pair uses at most `2 * (i + l)`
   labels, so a label is omitted and `FIHomology` vanishes.
3. Sub-minimal range `n ≤ l` (`1 ≤ l`): every `l`-edge graph on `n` vertices contains
   a loop, parallel edge, or simple cycle, all of which vanish modulo the Arnold/Cohen
   relations.
4. Exact top degree `n = 2 * (i + l)`: explicit `S_{2m}`-equivariant `sl_2` raising
   and lowering operators `E, F` on split perfect matchings satisfying
   `[F, E] = (m - 2p) • id`, yielding injectivity of `E^(j - i)`.
-/

section

open OMA.S_arxiv_2602_21578 OMA.R_arxiv_2602_21578_R1
open Classical

/-! ### Section 1: Signs, symmetric-group action, and missing-label vanishing -/

private def relSign (anticommuting : Bool) : ℚ :=
  if anticommuting then -1 else 1

private lemma relSign_sq (anticommuting : Bool) : relSign anticommuting ^ 2 = 1 := by
  cases anticommuting <;> norm_num [relSign]

private lemma relSign_mul_self (anticommuting : Bool) :
    relSign anticommuting * relSign anticommuting = 1 := by
  cases anticommuting <;> norm_num [relSign]

private lemma relSign_ne_zero (anticommuting : Bool) : relSign anticommuting ≠ 0 := by
  cases anticommuting <;> norm_num [relSign]

private lemma relSign_pow_mul_self (anticommuting : Bool) (k : ℕ) :
    relSign anticommuting ^ k * relSign anticommuting ^ k = 1 := by
  rw [← mul_pow, relSign_mul_self, one_pow]

private def mapEdge {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Word n) : Word n :=
  w.map fun e => (τ e.1, τ e.2)

private lemma mapEdge_length {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Word n) :
    (mapEdge τ w).length = w.length := by
  simp [mapEdge]

private lemma mapEdge_append {n : ℕ} (τ : Equiv.Perm (Fin n)) (w₁ w₂ : Word n) :
    mapEdge τ (w₁ ++ w₂) = mapEdge τ w₁ ++ mapEdge τ w₂ := by
  simp [mapEdge]

private lemma mapEdge_eraseIdx {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Word n) (k : ℕ) :
    mapEdge τ (w.eraseIdx k) = (mapEdge τ w).eraseIdx k := by
  induction w generalizing k with
  | nil => simp [mapEdge]
  | cons e ws ih =>
    cases k with
    | zero => simp [mapEdge]
    | succ k' =>
      simp only [mapEdge, List.eraseIdx_cons_succ, List.map_cons]
      congr 1
      exact ih k'

private lemma permuteFree_wordPairVector {n p q : ℕ} (τ : Equiv.Perm (Fin n))
    (L R : Word n) :
    permuteFree τ (wordPairVector n p q L R) =
      wordPairVector n p q (mapEdge τ L) (mapEdge τ R) := by
  unfold wordPairVector
  have hlen : ((mapEdge τ L).length = p ∧ (mapEdge τ R).length = q) ↔
      (L.length = p ∧ R.length = q) := by
    simp [mapEdge_length]
  by_cases h : L.length = p ∧ R.length = q
  · have h' : (mapEdge τ L).length = p ∧ (mapEdge τ R).length = q := hlen.mpr h
    rw [dif_pos h, dif_pos h']
    simp [permuteFree, permuteWordPair, mapEdge]
  · have h' : ¬ ((mapEdge τ L).length = p ∧ (mapEdge τ R).length = q) := fun hc => h (hlen.mp hc)
    rw [dif_neg h, dif_neg h', map_zero]

private lemma usesLabel_mapEdge {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n) (w : Word n) :
    UsesLabel (τ a) (mapEdge τ w) ↔ UsesLabel a w := by
  unfold UsesLabel mapEdge
  constructor
  · rintro ⟨e, he, h⟩
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    refine ⟨e', he', ?_⟩
    rcases h with h | h
    · exact Or.inl (τ.injective h)
    · exact Or.inr (τ.injective h)
  · rintro ⟨e, he, h⟩
    refine ⟨(τ e.1, τ e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma ringRelation_mapEdge (anticommuting : Bool) {n : ℕ} (τ : Equiv.Perm (Fin n))
    {terms : List (ℚ × Word n)} (h : RingRelation anticommuting n terms) :
    RingRelation anticommuting n (terms.map fun (q, w) => (q, mapEdge τ w)) := by
  unfold RingRelation at h ⊢
  rcases h with ⟨a, rfl⟩ | ⟨e, rfl⟩ | ⟨a, b, rfl⟩ | ⟨e, f, rfl⟩ | ⟨a, b, c, hab, hbc, hca, rfl⟩
  · exact Or.inl ⟨τ a, by simp [mapEdge]⟩
  · exact Or.inr (Or.inl ⟨(τ e.1, τ e.2), by simp [mapEdge]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨τ a, τ b, by simp [mapEdge]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(τ e.1, τ e.2), (τ f.1, τ f.2), by simp [mapEdge]⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨τ a, τ b, τ c, ?_, ?_, ?_, by simp [mapEdge]⟩)))
    · exact fun h => hab (τ.injective h)
    · exact fun h => hbc (τ.injective h)
    · exact fun h => hca (τ.injective h)

private lemma linearMap_list_sum {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module ℚ M] [Module ℚ N] (f : M →ₗ[ℚ] N) (l : List M) :
    f l.sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma permuteFree_mem_relationSpace (anticommuting : Bool) {n p q : ℕ}
    (τ : Equiv.Perm (Fin n)) {v : FreeSpace n p q}
    (hv : v ∈ relationSpace anticommuting n p q) :
    permuteFree τ v ∈ relationSpace anticommuting n p q := by
  have hle : (relationSpace anticommuting n p q).map (permuteFree τ) ≤
      relationSpace anticommuting n p q := by
    rw [Submodule.map_le_iff_le_comap]
    unfold relationSpace
    rw [Submodule.span_le]
    intro r hr
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rcases hr with
      ⟨L, R, ⟨a, ha⟩, rfl⟩ |
      ⟨B, A, R, terms, ht, rfl⟩ |
      ⟨L, B, A, terms, ht, rfl⟩
    · rw [permuteFree_wordPairVector]
      refine Submodule.subset_span (Or.inl ⟨mapEdge τ L, mapEdge τ R, ⟨τ a, ?_⟩, rfl⟩)
      rw [← mapEdge_append, usesLabel_mapEdge]
      exact ha
    · have hmap : permuteFree τ
          ((terms.map fun (c, w) => c • wordPairVector n p q (B ++ w ++ A) R).sum) =
          (((terms.map fun (c, w) => (c, mapEdge τ w)).map fun (c, w) =>
            c • wordPairVector n p q (mapEdge τ B ++ w ++ mapEdge τ A) (mapEdge τ R)).sum) := by
        rw [linearMap_list_sum]
        congr 1
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro ⟨c, w⟩ _
        simp [map_smul, permuteFree_wordPairVector, mapEdge_append]
      rw [hmap]
      exact Submodule.subset_span
        (Or.inr (Or.inl ⟨mapEdge τ B, mapEdge τ A, mapEdge τ R,
          terms.map fun (c, w) => (c, mapEdge τ w),
          ringRelation_mapEdge anticommuting τ ht, rfl⟩))
    · have hmap : permuteFree τ
          ((terms.map fun (c, w) => c • wordPairVector n p q L (B ++ w ++ A)).sum) =
          (((terms.map fun (c, w) => (c, mapEdge τ w)).map fun (c, w) =>
            c • wordPairVector n p q (mapEdge τ L) (mapEdge τ B ++ w ++ mapEdge τ A)).sum) := by
        rw [linearMap_list_sum]
        congr 1
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro ⟨c, w⟩ _
        simp [map_smul, permuteFree_wordPairVector, mapEdge_append]
      rw [hmap]
      exact Submodule.subset_span
        (Or.inr (Or.inr ⟨mapEdge τ L, mapEdge τ B, mapEdge τ A,
          terms.map fun (c, w) => (c, mapEdge τ w),
          ringRelation_mapEdge anticommuting τ ht, rfl⟩))
  exact hle ⟨v, hv, rfl⟩

private noncomputable def permuteH (anticommuting : Bool) {n p q : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    FIHomology anticommuting n p q →ₗ[ℚ] FIHomology anticommuting n p q :=
  Submodule.mapQ (relationSpace anticommuting n p q) (relationSpace anticommuting n p q)
    (permuteFree τ) (fun _ hv => permuteFree_mem_relationSpace anticommuting τ hv)

private lemma permuteH_mkQ (anticommuting : Bool) {n p q : ℕ}
    (τ : Equiv.Perm (Fin n)) (v : FreeSpace n p q) :
    permuteH anticommuting τ ((relationSpace anticommuting n p q).mkQ v) =
      (relationSpace anticommuting n p q).mkQ (permuteFree τ v) := rfl

private lemma hasEquivariantInjection_of_relationSpace_eq_top
    (anticommuting : Bool) {n i j k l : ℕ}
    (htop : relationSpace anticommuting n i l = ⊤) :
    HasEquivariantInjection anticommuting n i j k l := by
  refine ⟨0, ?_, ?_⟩
  · intro x y _
    obtain ⟨vx, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨vy, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx : (Submodule.Quotient.mk vx : FIHomology anticommuting n i l) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (htop ▸ Submodule.mem_top)
    have hy : (Submodule.Quotient.mk vy : FIHomology anticommuting n i l) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (htop ▸ Submodule.mem_top)
    rw [hx, hy]
  · intro τ v w h
    simp only [LinearMap.zero_apply] at h ⊢
    have hw : w ∈ relationSpace anticommuting n j k :=
      (Submodule.Quotient.mk_eq_zero _).mp h.symm
    exact ((Submodule.Quotient.mk_eq_zero _).mpr
      (permuteFree_mem_relationSpace anticommuting τ hw)).symm

private def endpoints {n : ℕ} (w : Word n) : List (Fin n) :=
  w.flatMap fun e => [e.1, e.2]

private lemma endpoints_length {n : ℕ} (w : Word n) :
    (endpoints w).length = 2 * w.length := by
  induction w with
  | nil => simp [endpoints]
  | cons e ws ih =>
    simp [endpoints] at ih ⊢
    omega

private lemma mem_endpoints_iff {n : ℕ} (a : Fin n) (w : Word n) :
    a ∈ endpoints w ↔ UsesLabel a w := by
  simp [endpoints, UsesLabel]

private lemma exists_not_usesLabel_of_card_lt {n : ℕ} {w : Word n}
    (hlt : (endpoints w).toFinset.card < n) :
    ∃ a : Fin n, ¬ UsesLabel a w := by
  have hne : (endpoints w).toFinset ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hlt
    exact Nat.lt_irrefl n hlt
  have hss : (endpoints w).toFinset ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr hne
  obtain ⟨a, _, ha⟩ := Finset.exists_of_ssubset hss
  refine ⟨a, ?_⟩
  rw [← mem_endpoints_iff]
  simpa using ha

private lemma wordPairVector_mem_of_not_usesLabel (anticommuting : Bool) {n p q : ℕ}
    {L R : Word n} (h : ∃ a : Fin n, ¬ UsesLabel a (L ++ R)) :
    wordPairVector n p q L R ∈ relationSpace anticommuting n p q :=
  Submodule.subset_span (Or.inl ⟨L, R, h, rfl⟩)

private lemma relationSpace_eq_top_of_wordPairVector_mem (anticommuting : Bool) {n p q : ℕ}
    (hmem : ∀ L R : Word n, L.length = p → R.length = q →
      wordPairVector n p q L R ∈ relationSpace anticommuting n p q) :
    relationSpace anticommuting n p q = ⊤ := by
  have hall : ∀ v : FreeSpace n p q, v ∈ relationSpace anticommuting n p q := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add f g hf hg => exact Submodule.add_mem _ hf hg
    | single w c =>
      have h1 : wordPairVector n p q w.val.1 w.val.2 = Finsupp.single w 1 := by
        unfold wordPairVector
        rw [dif_pos w.property]
      have hsc : Finsupp.single w c = c • wordPairVector n p q w.val.1 w.val.2 := by
        rw [h1, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc]
      exact Submodule.smul_mem _ c (hmem w.val.1 w.val.2 w.property.1 w.property.2)
  exact eq_top_iff.mpr fun v _ => hall v

private lemma relationSpace_eq_top_of_gt (anticommuting : Bool) {n i l : ℕ}
    (hgt : 2 * (i + l) < n) :
    relationSpace anticommuting n i l = ⊤ := by
  apply relationSpace_eq_top_of_wordPairVector_mem
  intro L R hL hR
  apply wordPairVector_mem_of_not_usesLabel
  apply exists_not_usesLabel_of_card_lt
  calc (endpoints (L ++ R)).toFinset.card
      ≤ (endpoints (L ++ R)).length := List.toFinset_card_le _
    _ = 2 * (L ++ R).length := endpoints_length _
    _ = 2 * (i + l) := by simp [hL, hR]
    _ < n := hgt

private lemma toFinset_card_lt_length_of_not_nodup {α : Type*} [DecidableEq α]
    {l : List α} (h : ¬ l.Nodup) : l.toFinset.card < l.length := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    push Not at h
    by_cases ha : a ∈ xs
    · have h1 : (a :: xs).toFinset = xs.toFinset := by
        ext x
        simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun hx => hx.elim (fun hx => hx ▸ ha) id, Or.inr⟩
      rw [h1, List.length_cons]
      exact Nat.lt_succ_of_le (List.toFinset_card_le xs)
    · have hxs : ¬ xs.Nodup := h ha
      have hcard : (a :: xs).toFinset.card ≤ xs.toFinset.card + 1 := by
        rw [List.toFinset_cons]
        exact Finset.card_insert_le a xs.toFinset
      have hlt := ih hxs
      rw [List.length_cons]
      omega

private lemma exists_not_usesLabel_of_not_nodup {m : ℕ} {w : Word (2 * m)}
    (hlen : w.length = m) (hnd : ¬ (endpoints w).Nodup) :
    ∃ a : Fin (2 * m), ¬ UsesLabel a w := by
  apply exists_not_usesLabel_of_card_lt
  calc (endpoints w).toFinset.card
      < (endpoints w).length := toFinset_card_lt_length_of_not_nodup hnd
    _ = 2 * w.length := endpoints_length w
    _ = 2 * m := by rw [hlen]

/-! ### Section 2: Quotient algebra for Arnold and Cohen relations -/

private lemma mkQ_right_ringRelation (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) {terms : List (ℚ × Word n)}
    (ht : RingRelation anticommuting n terms) :
    (relationSpace anticommuting n p q).mkQ
      ((terms.map fun (c, w) => c • wordPairVector n p q L (B ++ w ++ A)).sum) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr (Or.inr ⟨L, B, A, terms, ht, rfl⟩))

private lemma mkQ_left_ringRelation (anticommuting : Bool) {n p q : ℕ}
    (B A R : Word n) {terms : List (ℚ × Word n)}
    (ht : RingRelation anticommuting n terms) :
    (relationSpace anticommuting n p q).mkQ
      ((terms.map fun (c, w) => c • wordPairVector n p q (B ++ w ++ A) R).sum) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr (Or.inl ⟨B, A, R, terms, ht, rfl⟩))

private lemma mkQ_right_loop (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) (a : Fin n) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (B ++ [(a, a)] ++ A)) = 0 := by
  have h := mkQ_right_ringRelation anticommuting (p := p) (q := q) L B A
    (Or.inl ⟨a, rfl⟩)
  simpa using h

private lemma mkQ_right_dup (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) (e : Edge n) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (B ++ [e, e] ++ A)) = 0 := by
  have h := mkQ_right_ringRelation anticommuting (p := p) (q := q) L B A
    (Or.inr (Or.inl ⟨e, rfl⟩))
  simpa using h

private lemma mkQ_right_flip (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) (a b : Fin n) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (B ++ [(a, b)] ++ A)) =
    (-relSign anticommuting) • (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (B ++ [(b, a)] ++ A)) := by
  have h := mkQ_right_ringRelation anticommuting (p := p) (q := q) L B A
    (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, map_add, map_smul] at h
  change _ + relSign anticommuting • _ = 0 at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

private lemma mkQ_right_swap (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) (e f : Edge n) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (B ++ [e, f] ++ A)) =
    (relSign anticommuting) • (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (B ++ [f, e] ++ A)) := by
  have h := mkQ_right_ringRelation anticommuting (p := p) (q := q) L B A
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, rfl⟩))))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, map_add, map_smul] at h
  have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
    cases anticommuting <;> norm_num [relSign]
  rw [hcoef, neg_smul] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)

private lemma mkQ_right_arnold (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L (B ++ [(a, b), (b, c)] ++ A)) +
      (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L (B ++ [(b, c), (c, a)] ++ A)) +
      (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L (B ++ [(c, a), (a, b)] ++ A)) = 0 := by
  have h := mkQ_right_ringRelation anticommuting (p := p) (q := q) L B A
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, hca, rfl⟩))))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, map_add] at h
  simpa [add_assoc] using h

private lemma mkQ_left_swap (anticommuting : Bool) {n p q : ℕ}
    (B A R : Word n) (e f : Edge n) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q (B ++ [e, f] ++ A) R) =
    (relSign anticommuting) • (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q (B ++ [f, e] ++ A) R) := by
  have h := mkQ_left_ringRelation anticommuting (p := p) (q := q) B A R
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, rfl⟩))))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, map_add, map_smul] at h
  have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
    cases anticommuting <;> norm_num [relSign]
  rw [hcoef, neg_smul] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)

private lemma mkQ_right_cons_eraseIdx_aux (anticommuting : Bool) {n p q : ℕ}
    (L : Word n) :
    ∀ (r : ℕ) (B R : Word n) (hr : r < R.length),
      (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L (B ++ R[r] :: R.eraseIdx r)) =
      (relSign anticommuting ^ r) • (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L (B ++ R))
  | 0, B, x :: xs, _ => by simp
  | r + 1, B, x :: xs, hr => by
    have hr' : r < xs.length := by simpa using hr
    have h1 : B ++ (x :: xs)[r + 1] :: (x :: xs).eraseIdx (r + 1) =
        B ++ [xs[r], x] ++ xs.eraseIdx r := by simp
    have h2 : B ++ [x, xs[r]] ++ xs.eraseIdx r =
        (B ++ [x]) ++ xs[r] :: xs.eraseIdx r := by simp [List.append_assoc]
    rw [h1, mkQ_right_swap, h2, mkQ_right_cons_eraseIdx_aux anticommuting L r (B ++ [x]) xs hr']
    simp [smul_smul, pow_succ', List.append_assoc]

private lemma mkQ_right_cons_eraseIdx (anticommuting : Bool) {n p q : ℕ}
    (L R : Word n) {r : ℕ} (hr : r < R.length) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L (R[r] :: R.eraseIdx r)) =
    (relSign anticommuting ^ r) • (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L R) := by
  simpa using mkQ_right_cons_eraseIdx_aux anticommuting (p := p) (q := q) L r [] R hr

private lemma mkQ_left_append_singleton (anticommuting : Bool) {n p q : ℕ}
    (R : Word n) (x : Edge n) :
    ∀ (xs B : Word n),
      (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q (B ++ xs ++ [x]) R) =
      (relSign anticommuting ^ xs.length) • (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q (B ++ x :: xs) R)
  | [], B => by simp
  | y :: ys, B => by
    have h1 : B ++ (y :: ys) ++ [x] = (B ++ [y]) ++ ys ++ [x] := by simp [List.append_assoc]
    have h2 : (B ++ [y]) ++ x :: ys = B ++ [y, x] ++ ys := by simp [List.append_assoc]
    have h3 : B ++ [x, y] ++ ys = B ++ x :: y :: ys := by simp [List.append_assoc]
    rw [h1, mkQ_left_append_singleton anticommuting R x ys (B ++ [y]), h2, mkQ_left_swap, h3]
    simp [smul_smul, pow_succ]

private lemma mkQ_left_eraseIdx_append_aux (anticommuting : Bool) {n p q : ℕ}
    (R : Word n) :
    ∀ (t : ℕ) (B L : Word n) (ht : t < L.length),
      (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q (B ++ L.eraseIdx t ++ [L[t]]) R) =
      (relSign anticommuting ^ (L.length - 1 - t)) • (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q (B ++ L) R)
  | 0, B, x :: xs, _ => by
    simpa using mkQ_left_append_singleton anticommuting (p := p) (q := q) R x xs B
  | t + 1, B, x :: xs, ht => by
    have ht' : t < xs.length := by simpa using ht
    have h1 : B ++ (x :: xs).eraseIdx (t + 1) ++ [(x :: xs)[t + 1]] =
        (B ++ [x]) ++ xs.eraseIdx t ++ [xs[t]] := by simp [List.append_assoc]
    have h2 : (B ++ [x]) ++ xs = B ++ (x :: xs) := by simp [List.append_assoc]
    have hlen : (x :: xs).length - 1 - (t + 1) = xs.length - 1 - t := by simp; omega
    rw [h1, mkQ_left_eraseIdx_append_aux anticommuting R t (B ++ [x]) xs ht', h2, hlen]

private lemma mkQ_left_eraseIdx_append (anticommuting : Bool) {n p q : ℕ}
    (L R : Word n) {t : ℕ} (ht : t < L.length) :
    (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q (L.eraseIdx t ++ [L[t]]) R) =
    (relSign anticommuting ^ (L.length - 1 - t)) • (relationSpace anticommuting n p q).mkQ
      (wordPairVector n p q L R) := by
  simpa using mkQ_left_eraseIdx_append_aux anticommuting (p := p) (q := q) R t [] L ht

/-! ### Section 3: Arnold-Cohen cycle vanishing (`n ≤ l`, `1 ≤ l`) -/

private lemma mkQ_right_perm (anticommuting : Bool) {n p q : ℕ} (L : Word n)
    {w₁ w₂ : Word n} (hperm : w₁.Perm w₂) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ B : Word n,
      (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L (B ++ w₁)) =
        c • (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L (B ++ w₂)) := by
  induction hperm with
  | nil => exact ⟨1, one_ne_zero, fun B => by simp⟩
  | cons x _ ih =>
    rcases ih with ⟨c, hc, hB⟩
    refine ⟨c, hc, fun B => ?_⟩
    simpa [List.append_assoc] using hB (B ++ [x])
  | swap x y l =>
    refine ⟨relSign anticommuting, relSign_ne_zero anticommuting, fun B => ?_⟩
    have h1 : B ++ y :: x :: l = B ++ [y, x] ++ l := by simp
    have h2 : B ++ x :: y :: l = B ++ [x, y] ++ l := by simp
    rw [h1, h2, mkQ_right_swap]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁, hB₁⟩
    rcases ih₂ with ⟨c₂, hc₂, hB₂⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun B => ?_⟩
    rw [hB₁ B, hB₂ B, smul_smul]

private lemma mkQ_right_eq_zero_of_perm (anticommuting : Bool) {n p q : ℕ} (L : Word n)
    {w₁ w₂ : Word n} (hperm : w₁.Perm w₂)
    (hzero : (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L w₂) = 0) :
    (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L w₁) = 0 := by
  rcases mkQ_right_perm anticommuting (p := p) (q := q) L hperm with ⟨c, _, hB⟩
  have h0 := hB []
  simp only [List.nil_append] at h0
  rw [h0, hzero, smul_zero]

private lemma mkQ_right_orient (anticommuting : Bool) {n p q : ℕ} (L : Word n)
    {w₁ w₂ : Word n}
    (hor : List.Forall₂ (fun e₁ e₂ : Edge n => s(e₁.1, e₁.2) = s(e₂.1, e₂.2)) w₁ w₂) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ B A : Word n,
      (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L (B ++ w₁ ++ A)) =
        c • (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L (B ++ w₂ ++ A)) := by
  induction hor with
  | nil => exact ⟨1, one_ne_zero, fun B A => by simp⟩
  | @cons e₁ e₂ l₁ l₂ he _ ih =>
    rcases ih with ⟨c, hc, hBA⟩
    have hcase : e₁ = e₂ ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1) := by
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr ⟨h1, h2⟩
    rcases hcase with rfl | ⟨h1, h2⟩
    · refine ⟨c, hc, fun B A => ?_⟩
      simpa [List.append_assoc] using hBA (B ++ [e₁]) A
    · refine ⟨(-relSign anticommuting) * c, mul_ne_zero (neg_ne_zero.mpr (relSign_ne_zero _)) hc,
        fun B A => ?_⟩
      have he1 : e₁ = (e₂.2, e₂.1) := Prod.ext h1 h2
      have hstep1 : B ++ (e₁ :: l₁) ++ A = B ++ [(e₂.2, e₂.1)] ++ (l₁ ++ A) := by
        simp [he1, List.append_assoc]
      have hstep2 : B ++ [(e₂.1, e₂.2)] ++ (l₁ ++ A) = (B ++ [e₂]) ++ l₁ ++ A := by
        simp [List.append_assoc]
      have hstep3 : (B ++ [e₂]) ++ l₂ ++ A = B ++ (e₂ :: l₂) ++ A := by
        simp [List.append_assoc]
      rw [hstep1, mkQ_right_flip, hstep2, hBA (B ++ [e₂]) A, hstep3, smul_smul]

private lemma mkQ_right_eq_zero_of_orient (anticommuting : Bool) {n p q : ℕ} (L : Word n)
    {w₁ w₂ rest : Word n}
    (hor : List.Forall₂ (fun e₁ e₂ : Edge n => s(e₁.1, e₁.2) = s(e₂.1, e₂.2)) w₁ w₂)
    (hzero : (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L (w₂ ++ rest)) = 0) :
    (relationSpace anticommuting n p q).mkQ (wordPairVector n p q L (w₁ ++ rest)) = 0 := by
  rcases mkQ_right_orient anticommuting (p := p) (q := q) L hor with ⟨c, _, hBA⟩
  have h0 := hBA [] rest
  simp only [List.nil_append] at h0
  rw [h0, hzero, smul_zero]

private def chainEdges {n : ℕ} : Fin n → List (Fin n) → Fin n → Word n
  | u, [], target => [(u, target)]
  | u, v :: vs, target => (u, v) :: chainEdges v vs target

private lemma mkQ_right_cycle_zero (anticommuting : Bool) {n p q : ℕ} (L : Word n) :
    ∀ (tail : List (Fin n)) (v0 v1 v2 : Fin n) (rest : Word n),
      (v0 :: v1 :: v2 :: tail).Nodup →
      (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L (chainEdges v0 (v1 :: v2 :: tail) v0 ++ rest)) = 0
  | [], v0, v1, v2, rest, hnd => by
    have h01 : v0 ≠ v1 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have h12 : v1 ≠ v2 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.2.1.1
    have h20 : v2 ≠ v0 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact Ne.symm hnd.1.2.1
    have harn := mkQ_right_arnold anticommuting (p := p) (q := q) L [] ((v2, v0) :: rest)
      h01 h12 h20
    have ht2 : (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L ([] ++ [(v1, v2), (v2, v0)] ++ ((v2, v0) :: rest))) = 0 := by
      have heq : ([] ++ [(v1, v2), (v2, v0)] ++ ((v2, v0) :: rest)) =
          [(v1, v2)] ++ [(v2, v0), (v2, v0)] ++ rest := by simp
      rw [heq]
      exact mkQ_right_dup anticommuting L [(v1, v2)] rest (v2, v0)
    have ht3 : (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L ([] ++ [(v2, v0), (v0, v1)] ++ ((v2, v0) :: rest))) = 0 := by
      rw [mkQ_right_swap]
      have heq : ([] ++ [(v0, v1), (v2, v0)] ++ ((v2, v0) :: rest)) =
          [(v0, v1)] ++ [(v2, v0), (v2, v0)] ++ rest := by simp
      rw [heq, mkQ_right_dup, smul_zero]
    rw [ht2, ht3, add_zero, add_zero] at harn
    simpa [chainEdges] using harn
  | v3 :: tail, v0, v1, v2, rest, hnd => by
    have h01 : v0 ≠ v1 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have h12 : v1 ≠ v2 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.2.1.1
    have h20 : v2 ≠ v0 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact Ne.symm hnd.1.2.1
    have hnd' : (v0 :: v2 :: v3 :: tail).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
      exact ⟨⟨hnd.1.2.1, hnd.1.2.2⟩, hnd.2.2⟩
    let tailEdges := chainEdges v2 (v3 :: tail) v0
    have harn := mkQ_right_arnold anticommuting (p := p) (q := q) L [] (tailEdges ++ rest)
      h01 h12 h20
    have ht2 : (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L ([] ++ [(v1, v2), (v2, v0)] ++ (tailEdges ++ rest))) = 0 := by
      have hflip : ([] ++ [(v1, v2), (v2, v0)] ++ (tailEdges ++ rest)) =
          [(v1, v2)] ++ [(v2, v0)] ++ (tailEdges ++ rest) := by simp
      rw [hflip, mkQ_right_flip]
      have hperm : ([(v1, v2)] ++ [(v0, v2)] ++ (tailEdges ++ rest)).Perm
          (chainEdges v0 (v2 :: v3 :: tail) v0 ++ ((v1, v2) :: rest)) := by
        simp only [chainEdges, tailEdges, List.cons_append, List.nil_append]
        exact (List.Perm.swap (v0, v2) (v1, v2) _).trans
          (List.Perm.cons (v0, v2)
            ((List.perm_middle (l₁ := (v2, v3) :: chainEdges v3 tail v0) (l₂ := rest)
              (a := (v1, v2))).symm))
      rw [mkQ_right_eq_zero_of_perm anticommuting L hperm
        (mkQ_right_cycle_zero anticommuting L tail v0 v2 v3 ((v1, v2) :: rest) hnd'), smul_zero]
    have ht3 : (relationSpace anticommuting n p q).mkQ
        (wordPairVector n p q L ([] ++ [(v2, v0), (v0, v1)] ++ (tailEdges ++ rest))) = 0 := by
      have hflip : ([] ++ [(v2, v0), (v0, v1)] ++ (tailEdges ++ rest)) =
          [] ++ [(v2, v0)] ++ ((v0, v1) :: (tailEdges ++ rest)) := by simp
      rw [hflip, mkQ_right_flip]
      have hperm : ([] ++ [(v0, v2)] ++ ((v0, v1) :: (tailEdges ++ rest))).Perm
          (chainEdges v0 (v2 :: v3 :: tail) v0 ++ ((v0, v1) :: rest)) := by
        simp only [chainEdges, tailEdges, List.cons_append, List.nil_append]
        exact List.Perm.cons (v0, v2)
          ((List.perm_middle (l₁ := (v2, v3) :: chainEdges v3 tail v0) (l₂ := rest)
            (a := (v0, v1))).symm)
      rw [mkQ_right_eq_zero_of_perm anticommuting L hperm
        (mkQ_right_cycle_zero anticommuting L tail v0 v2 v3 ((v0, v1) :: rest) hnd'), smul_zero]
    rw [ht2, ht3, add_zero, add_zero] at harn
    simpa [chainEdges, tailEdges] using harn

private lemma mem_chainEdges_endpoints {n : ℕ} :
    ∀ (mid : List (Fin n)) (u target : Fin n) (e : Edge n),
      e ∈ chainEdges u mid target → e.1 ∈ u :: mid ∧ e.2 ∈ mid ++ [target]
  | [], u, target, e, he => by
    simp only [chainEdges, List.mem_singleton] at he
    subst he
    simp
  | v :: vs, u, target, e, he => by
    simp only [chainEdges, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have ih := mem_chainEdges_endpoints vs v target e he
      exact ⟨List.mem_cons_of_mem u ih.1, List.mem_cons_of_mem v ih.2⟩

private lemma chainEdges_path_sym2_nodup {n : ℕ} :
    ∀ (mid : List (Fin n)) (u target : Fin n),
      (u :: (mid ++ [target])).Nodup →
      ((chainEdges u mid target).map fun e : Edge n => s(e.1, e.2)).Nodup
  | [], u, target, _ => by simp [chainEdges]
  | v :: vs, u, target, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [chainEdges, List.map_cons, List.nodup_cons]
    refine ⟨?_, chainEdges_path_sym2_nodup vs v target hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e, he, hseq⟩
    have hu : u ∈ s(e.1, e.2) := by rw [hseq]; simp
    rw [Sym2.mem_iff] at hu
    have hend := mem_chainEdges_endpoints vs v target e he
    have hu_in : u ∈ (v :: vs) ++ [target] := by
      rcases hu with rfl | rfl
      · exact List.mem_append_left [target] hend.1
      · exact List.mem_cons_of_mem v hend.2
    exact hnd.1 hu_in

private lemma chainEdges_cycle_sym2_nodup {n : ℕ} (v0 v1 v2 : Fin n) (tail : List (Fin n))
    (hnd : (v0 :: v1 :: v2 :: tail).Nodup) :
    ((chainEdges v0 (v1 :: v2 :: tail) v0).map fun e : Edge n => s(e.1, e.2)).Nodup := by
  have hnd_rot : (v1 :: ((v2 :: tail) ++ [v0])).Nodup := by
    have hperm : (v0 :: v1 :: v2 :: tail).Perm ((v1 :: v2 :: tail) ++ [v0]) :=
      (List.perm_append_singleton v0 (v1 :: v2 :: tail)).symm
    exact (List.Perm.nodup_iff hperm).mp hnd
  simp only [chainEdges, List.map_cons, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h12 | htail
    · rw [Sym2.eq_iff] at h12
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases h12 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hnd.1.1 h
      · exact hnd.1.2.1 h
    · rcases List.mem_map.mp htail with ⟨e, he, hseq⟩
      have hv1 : v1 ∈ s(e.1, e.2) := by rw [hseq]; simp
      rw [Sym2.mem_iff] at hv1
      have hend := mem_chainEdges_endpoints tail v2 v0 e he
      have hv1_in : v1 ∈ (v2 :: tail) ++ [v0] := by
        rcases hv1 with rfl | rfl
        · exact List.mem_append_left [v0] hend.1
        · exact List.mem_cons_of_mem v2 hend.2
      exact (List.nodup_cons.mp hnd_rot).1 hv1_in
  · have htail_nd := chainEdges_path_sym2_nodup (v2 :: tail) v1 v0 hnd_rot
    simpa [chainEdges] using htail_nd

private lemma exists_perm_forall2_of_nodup_map {α β : Type*} [DecidableEq α]
    (f : α → β) :
    ∀ (L₁ L₂ : List α), (L₁.map f).Nodup → (∀ x ∈ L₁, ∃ y ∈ L₂, f y = f x) →
      ∃ es rest : List α, L₂.Perm (es ++ rest) ∧ List.Forall₂ (fun y x => f y = f x) es L₁
  | [], L₂, _, _ => ⟨[], L₂, List.Perm.refl _, List.Forall₂.nil⟩
  | x :: xs, L₂, hnd, hsub => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨y, hy, hfy⟩ := hsub x (List.mem_cons_self ..)
    have hperm_y : L₂.Perm (y :: L₂.erase y) := List.perm_cons_erase hy
    have hsub' : ∀ x' ∈ xs, ∃ y' ∈ L₂.erase y, f y' = f x' := by
      intro x' hx'
      obtain ⟨y', hy', hfy'⟩ := hsub x' (List.mem_cons_of_mem x hx')
      have hne : y' ≠ y := by
        intro heq
        subst heq
        apply hnd.1
        exact List.mem_map.mpr ⟨x', hx', hfy'.symm.trans hfy⟩
      exact ⟨y', (List.mem_erase_of_ne hne).mpr hy', hfy'⟩
    obtain ⟨es, rest, hperm', hfor⟩ := exists_perm_forall2_of_nodup_map f xs (L₂.erase y) hnd.2 hsub'
    refine ⟨y :: es, rest, ?_, List.Forall₂.cons hfy hfor⟩
    exact hperm_y.trans (List.Perm.cons y hperm')

private lemma exists_dup_perm_of_not_nodup_map {α β : Type*} [DecidableEq α]
    (f : α → β) :
    ∀ (L : List α), ¬ (L.map f).Nodup →
      ∃ e₁ e₂ : α, ∃ rest : List α, f e₁ = f e₂ ∧ L.Perm (e₁ :: e₂ :: rest)
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    push Not at h
    by_cases hx : f x ∈ xs.map f
    · rcases List.mem_map.mp hx with ⟨y, hy, hfy⟩
      exact ⟨x, y, xs.erase y, hfy.symm, List.Perm.cons x (List.perm_cons_erase hy)⟩
    · obtain ⟨e₁, e₂, rest, hfe, hperm⟩ := exists_dup_perm_of_not_nodup_map f xs (h hx)
      refine ⟨e₁, e₂, x :: rest, hfe, ?_⟩
      exact (List.Perm.cons x hperm).trans
        ((List.Perm.swap e₁ x (e₂ :: rest)).trans
          (List.Perm.cons e₁ (List.Perm.swap e₂ x rest)))

private def IsAdjPath {n : ℕ} (E : Finset (Sym2 (Fin n))) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => s(a, b) ∈ E ∧ IsAdjPath E (b :: rest)

private lemma isAdjPath_append_left {n : ℕ} {E : Finset (Sym2 (Fin n))} :
    ∀ (l₁ l₂ : List (Fin n)), IsAdjPath E (l₁ ++ l₂) → IsAdjPath E l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: xs, l₂, h => ⟨h.1, isAdjPath_append_left (b :: xs) l₂ h.2⟩

private lemma chainEdges_mem_of_isAdjPath {n : ℕ} {E : Finset (Sym2 (Fin n))} :
    ∀ (xs : List (Fin n)) (a z target : Fin n),
      IsAdjPath E (a :: (xs ++ [z])) → s(z, target) ∈ E →
      ∀ e ∈ chainEdges a (xs ++ [z]) target, s(e.1, e.2) ∈ E
  | [], a, z, target, hpath, hzt, e, he => by
    simp only [List.nil_append, chainEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hpath.1
    · exact hzt
  | x :: xs, a, z, target, hpath, hzt, e, he => by
    simp only [List.cons_append, chainEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact hpath.1
    · exact chainEdges_mem_of_isAdjPath xs x z target hpath.2 hzt e he

private lemma exists_two_neighbors {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hE_irrefl : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_sub : ∀ e ∈ E, ∀ v ∈ e, v ∈ S)
    {u : Fin n} (hdeg : 2 ≤ (E.filter fun e => u ∈ e).card) :
    ∃ x y : Fin n, x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ x ∈ S ∧ y ∈ S ∧ s(u, x) ∈ E ∧ s(u, y) ∈ E := by
  have h1 : 1 < (E.filter fun e => u ∈ e).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1
  rw [Finset.mem_filter] at he₁ he₂
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp he₁.2
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he₂.2
  have hxu : x ≠ u := fun h => hE_irrefl s(u, x) he₁.1 (by simp [h])
  have hyu : y ≠ u := fun h => hE_irrefl s(u, y) he₂.1 (by simp [h])
  have hxy : x ≠ y := fun h => hne (by rw [h])
  exact ⟨x, y, hxy, hxu, hyu,
    hE_sub _ he₁.1 x (by simp), hE_sub _ he₂.1 y (by simp), he₁.1, he₂.1⟩

private lemma exists_cycle_from_path_backedge {n : ℕ} {E : Finset (Sym2 (Fin n))}
    {u0 u1 z : Fin n} {rest : List (Fin n)}
    (hnd : (u0 :: u1 :: rest).Nodup)
    (hpath : IsAdjPath E (u0 :: u1 :: rest))
    (hz : z ∈ rest) (huz : s(u0, z) ∈ E) :
    ∃ v0 v1 v2 : Fin n, ∃ tail : List (Fin n),
      (v0 :: v1 :: v2 :: tail).Nodup ∧
      ∀ e ∈ chainEdges v0 (v1 :: v2 :: tail) v0, s(e.1, e.2) ∈ E := by
  obtain ⟨mid, after, rfl⟩ := List.append_of_mem hz
  have hpref_nd : (u0 :: u1 :: (mid ++ [z])).Nodup := by
    have hsub_l : (u0 :: u1 :: (mid ++ [z])).Sublist (u0 :: u1 :: (mid ++ z :: after)) := by
      simp only [List.cons_sublist_cons]
      exact List.Sublist.append (List.Sublist.refl mid)
        (List.Sublist.cons_cons z (List.nil_sublist after))
    exact hnd.sublist hsub_l
  have hpref_path : IsAdjPath E (u0 :: u1 :: (mid ++ [z])) := by
    have heq : (u0 :: u1 :: (mid ++ [z])) ++ after = u0 :: u1 :: (mid ++ z :: after) := by
      simp [List.append_assoc]
    exact isAdjPath_append_left (u0 :: u1 :: (mid ++ [z])) after (heq.symm ▸ hpath)
  have hzu0E : s(z, u0) ∈ E := by rw [Sym2.eq_swap]; exact huz
  rcases mid with _ | ⟨m0, ms⟩
  · refine ⟨u0, u1, z, [], hpref_nd, ?_⟩
    simpa using chainEdges_mem_of_isAdjPath [u1] u0 z u0 hpref_path hzu0E
  · refine ⟨u0, u1, m0, ms ++ [z], by simpa using hpref_nd, ?_⟩
    have heq_path : u0 :: u1 :: (m0 :: ms ++ [z]) = u0 :: ((u1 :: m0 :: ms) ++ [z]) := by
      simp
    simpa [heq_path] using chainEdges_mem_of_isAdjPath (u1 :: m0 :: ms) u0 z u0
      (heq_path ▸ hpref_path) hzu0E

private lemma exists_cycle_of_min_deg_two {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hE_irrefl : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_sub : ∀ e ∈ E, ∀ v ∈ e, v ∈ S)
    (hdeg : ∀ u ∈ S, 2 ≤ (E.filter fun e => u ∈ e).card) :
    ∀ (d : ℕ) (p : List (Fin n)),
      p ≠ [] → p.Nodup → (∀ v ∈ p, v ∈ S) → IsAdjPath E p → S.card - p.length ≤ d →
      ∃ v0 v1 v2 : Fin n, ∃ tail : List (Fin n),
        (v0 :: v1 :: v2 :: tail).Nodup ∧
        ∀ e ∈ chainEdges v0 (v1 :: v2 :: tail) v0, s(e.1, e.2) ∈ E := by
  intro d
  induction d with
  | zero =>
    intro p hp hnd hsub hpath hlen
    have hfull : ∀ v ∈ S, v ∈ p := by
      have heq : p.toFinset = S :=
        Finset.eq_of_subset_of_card_le
          (fun v hv => hsub v (List.mem_toFinset.mp hv))
          (by rw [List.toFinset_card_of_nodup hnd]; omega)
      intro v hv
      exact List.mem_toFinset.mp (heq ▸ hv)
    rcases p with _ | ⟨u0, tail_p⟩
    · exact absurd rfl hp
    · obtain ⟨x, y, hxy, hxu, hyu, hxS, hyS, hux, huy⟩ :=
        exists_two_neighbors hE_irrefl hE_sub (hdeg u0 (hsub u0 (List.mem_cons_self ..)))
      rcases tail_p with _ | ⟨u1, rest⟩
      · have hx_in := hfull x hxS
        simp only [List.mem_singleton] at hx_in
        exact absurd hx_in hxu
      · have hz : ∃ z : Fin n, z ≠ u0 ∧ z ≠ u1 ∧ z ∈ S ∧ s(u0, z) ∈ E := by
          by_cases hxu1 : x = u1
          · exact ⟨y, hyu, fun hyu1 => hxy (hxu1.trans hyu1.symm), hyS, huy⟩
          · exact ⟨x, hxu, hxu1, hxS, hux⟩
        obtain ⟨z, hzu0, hzu1, hzS, huz⟩ := hz
        have hz_in : z ∈ rest := by
          have := hfull z hzS
          simp only [List.mem_cons] at this
          rcases this with rfl | rfl | hz'
          · exact absurd rfl hzu0
          · exact absurd rfl hzu1
          · exact hz'
        exact exists_cycle_from_path_backedge hnd hpath hz_in huz
  | succ d ih =>
    intro p hp hnd hsub hpath hlen
    rcases p with _ | ⟨u0, tail_p⟩
    · exact absurd rfl hp
    · obtain ⟨x, y, hxy, hxu, hyu, hxS, hyS, hux, huy⟩ :=
        exists_two_neighbors hE_irrefl hE_sub (hdeg u0 (hsub u0 (List.mem_cons_self ..)))
      rcases tail_p with _ | ⟨u1, rest⟩
      · have hnd' : (x :: [u0]).Nodup := by simp [hxu]
        have hsub' : ∀ v ∈ (x :: [u0]), v ∈ S := by
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with hv | hv
          · rw [hv]; exact hxS
          · rw [hv]; exact hsub u0 (List.mem_cons_self ..)
        have hpath' : IsAdjPath E (x :: [u0]) := ⟨by rw [Sym2.eq_swap]; exact hux, trivial⟩
        exact ih (x :: [u0]) (List.cons_ne_nil _ _) hnd' hsub' hpath' (by simp at hlen ⊢; omega)
      · have hz : ∃ z : Fin n, z ≠ u0 ∧ z ≠ u1 ∧ z ∈ S ∧ s(u0, z) ∈ E := by
          by_cases hxu1 : x = u1
          · exact ⟨y, hyu, fun hyu1 => hxy (hxu1.trans hyu1.symm), hyS, huy⟩
          · exact ⟨x, hxu, hxu1, hxS, hux⟩
        obtain ⟨z, hzu0, hzu1, hzS, huz⟩ := hz
        by_cases hz_in : z ∈ u0 :: u1 :: rest
        · have hz_rest : z ∈ rest := by
            simp only [List.mem_cons] at hz_in
            rcases hz_in with rfl | rfl | hz'
            · exact absurd rfl hzu0
            · exact absurd rfl hzu1
            · exact hz'
          exact exists_cycle_from_path_backedge hnd hpath hz_rest huz
        · have hnd' : (z :: u0 :: u1 :: rest).Nodup := List.nodup_cons.mpr ⟨hz_in, hnd⟩
          have hsub' : ∀ v ∈ z :: u0 :: u1 :: rest, v ∈ S := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hzS
            · exact hsub v hv'
          have hpath' : IsAdjPath E (z :: u0 :: u1 :: rest) :=
            ⟨by rw [Sym2.eq_swap]; exact huz, hpath⟩
          exact ih (z :: u0 :: u1 :: rest) (List.cons_ne_nil _ _) hnd' hsub' hpath'
            (by simp at hlen ⊢; omega)

private lemma exists_simple_cycle_of_card_le {n : ℕ} :
    ∀ (k : ℕ) (S : Finset (Fin n)) (E : Finset (Sym2 (Fin n))),
      S.card ≤ k → E.Nonempty → (∀ e ∈ E, ¬ e.IsDiag) →
      (∀ e ∈ E, ∀ v ∈ e, v ∈ S) → S.card ≤ E.card →
      ∃ v0 v1 v2 : Fin n, ∃ tail : List (Fin n),
        (v0 :: v1 :: v2 :: tail).Nodup ∧
        ∀ e ∈ chainEdges v0 (v1 :: v2 :: tail) v0, s(e.1, e.2) ∈ E := by
  intro k
  induction k with
  | zero =>
    intro S E hk hne _ hsub _
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ S := hsub s(a, b) he a (by simp)
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
  | succ k ih =>
    intro S E hk hne hirrefl hsub hcard
    by_cases hlow : ∃ u ∈ S, (E.filter fun e => u ∈ e).card ≤ 1
    · obtain ⟨u, huS, hdeg⟩ := hlow
      let S' := S.erase u
      let E' := E.filter fun e => u ∉ e
      have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem huS
      have hsplit : (E.filter fun e => u ∈ e).card + E'.card = E.card :=
        Finset.card_filter_add_card_filter_not (s := E) (p := fun e => u ∈ e)
      have hScard2 : 2 ≤ S.card := by
        obtain ⟨e₀, he₀⟩ := hne
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => hirrefl s(a, b) he₀ (by simp [h])
          have hpair : ({a, b} : Finset (Fin n)) ⊆ S := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with hv | hv
            · rw [hv]; exact hsub s(a, b) he₀ a (by simp)
            · rw [hv]; exact hsub s(a, b) he₀ b (by simp)
          calc 2 = ({a, b} : Finset (Fin n)).card := (Finset.card_pair hab).symm
            _ ≤ S.card := Finset.card_le_card hpair
      have hE'ne : E'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty] at hsplit
        omega
      have hE'sub : ∀ e ∈ E', ∀ v ∈ e, v ∈ S' := by
        intro e he v hv
        rw [Finset.mem_filter] at he
        exact Finset.mem_erase.mpr ⟨fun hvu => he.2 (hvu ▸ hv), hsub e he.1 v hv⟩
      obtain ⟨v0, v1, v2, tail, hnd, hmem⟩ :=
        ih S' E' (by omega) hE'ne (fun e he => hirrefl e (Finset.mem_filter.mp he).1)
          hE'sub (by omega)
      exact ⟨v0, v1, v2, tail, hnd, fun e he => (Finset.mem_filter.mp (hmem e he)).1⟩
    · push Not at hlow
      have hdeg : ∀ u ∈ S, 2 ≤ (E.filter fun e => u ∈ e).card := fun u hu => hlow u hu
      obtain ⟨e₀, he₀⟩ := hne
      induction e₀ using Sym2.ind with
      | _ a b =>
        have haS : a ∈ S := hsub s(a, b) he₀ a (by simp)
        exact exists_cycle_of_min_deg_two hirrefl hsub hdeg S.card [a]
          (List.cons_ne_nil _ _) (List.nodup_singleton a)
          (by intro v hv; simpa [List.mem_singleton.mp hv] using haS)
          trivial (by omega)

private lemma relationSpace_eq_top_of_le (anticommuting : Bool) {n i l : ℕ}
    (hl : 1 ≤ l) (hle : n ≤ l) :
    relationSpace anticommuting n i l = ⊤ := by
  apply relationSpace_eq_top_of_wordPairVector_mem
  intro L R _ hR
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  by_cases hloop : ∃ e ∈ R, e.1 = e.2
  · obtain ⟨e, he, heq⟩ := hloop
    obtain ⟨B, A, rfl⟩ := List.append_of_mem he
    rcases e with ⟨a, b⟩
    simp only at heq
    subst heq
    have h1 : B ++ (a, a) :: A = B ++ [(a, a)] ++ A := by simp
    rw [h1]
    exact mkQ_right_loop anticommuting L B A a
  · push Not at hloop
    by_cases hnd : (R.map fun e : Edge n => s(e.1, e.2)).Nodup
    · let S : Finset (Fin n) := Finset.univ
      let E : Finset (Sym2 (Fin n)) := (R.map fun e : Edge n => s(e.1, e.2)).toFinset
      have hEcard : E.card = l := by
        rw [List.toFinset_card_of_nodup hnd, List.length_map, hR]
      have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
      have hEirrefl : ∀ e ∈ E, ¬ e.IsDiag := by
        intro e he
        rw [List.mem_toFinset] at he
        rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
        rw [Sym2.mk_isDiag_iff]
        exact hloop x hx
      have hScard : S.card ≤ E.card := by
        rw [Finset.card_univ, Fintype.card_fin, hEcard]
        exact hle
      obtain ⟨v0, v1, v2, tail, hcyc_nd, hcyc_mem⟩ :=
        exists_simple_cycle_of_card_le S.card S E (le_refl _) hEne hEirrefl
          (fun _ _ _ _ => Finset.mem_univ _) hScard
      let cyc := chainEdges v0 (v1 :: v2 :: tail) v0
      have hcyc_sym2_nd : (cyc.map fun e : Edge n => s(e.1, e.2)).Nodup :=
        chainEdges_cycle_sym2_nodup v0 v1 v2 tail hcyc_nd
      have hsub : ∀ x ∈ cyc, ∃ y ∈ R, s(y.1, y.2) = s(x.1, x.2) := by
        intro x hx
        have hmx : s(x.1, x.2) ∈ E := hcyc_mem x hx
        rw [List.mem_toFinset] at hmx
        exact List.mem_map.mp hmx
      obtain ⟨es, rest, hperm, hfor⟩ :=
        exists_perm_forall2_of_nodup_map (fun e : Edge n => s(e.1, e.2)) cyc R hcyc_sym2_nd hsub
      apply mkQ_right_eq_zero_of_perm anticommuting L hperm
      apply mkQ_right_eq_zero_of_orient anticommuting L hfor
      exact mkQ_right_cycle_zero anticommuting L tail v0 v1 v2 rest hcyc_nd
    · obtain ⟨e₁, e₂, rest, hseq, hperm⟩ :=
        exists_dup_perm_of_not_nodup_map (fun e : Edge n => s(e.1, e.2)) R hnd
      apply mkQ_right_eq_zero_of_perm anticommuting L hperm
      have hcase : e₁ = e₂ ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1) := by
        rw [Sym2.eq_iff] at hseq
        rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr ⟨h1, h2⟩
      rcases hcase with rfl | ⟨h1, h2⟩
      · simpa using mkQ_right_dup anticommuting (p := i) (q := l) L [] rest e₁
      · have he1 : e₁ = (e₂.2, e₂.1) := Prod.ext h1 h2
        have hstep : e₁ :: e₂ :: rest = [] ++ [(e₂.2, e₂.1)] ++ (e₂ :: rest) := by simp [he1]
        rw [hstep, mkQ_right_flip]
        have hstep2 : [] ++ [(e₂.1, e₂.2)] ++ (e₂ :: rest) = [] ++ [e₂, e₂] ++ rest := by simp
        rw [hstep2, mkQ_right_dup, smul_zero]

/-! ### Section 4: Top-degree `n = 2 * (i + l)` via `sl_2` Lefschetz operators -/

private lemma eraseIdx_append_cons_self {α : Type*} (B A : List α) (x : α) :
    (B ++ x :: A).eraseIdx B.length = B ++ A := by
  induction B with
  | nil => simp
  | cons b bs ih => simp [ih]

private lemma eraseIdx_append_two_left {α : Type*} (B A : List α) (e f : α) :
    (B ++ [e, f] ++ A).eraseIdx B.length = B ++ [f] ++ A := by
  simpa [List.append_assoc] using eraseIdx_append_cons_self B (f :: A) e

private lemma eraseIdx_append_two_right {α : Type*} (B A : List α) (e f : α) :
    (B ++ [e, f] ++ A).eraseIdx (B.length + 1) = B ++ [e] ++ A := by
  have h1 : B ++ [e, f] ++ A = (B ++ [e]) ++ f :: A := by simp [List.append_assoc]
  have h2 : (B ++ [e]).length = B.length + 1 := by simp
  rw [h1, ← h2, eraseIdx_append_cons_self]

private lemma eraseIdx_append_of_lt {α : Type*} (B A : List α) {k : ℕ} (hk : k < B.length) :
    (B ++ A).eraseIdx k = B.eraseIdx k ++ A :=
  List.eraseIdx_append_of_lt_length hk A

private lemma eraseIdx_append_of_ge {α : Type*} (B A : List α) {k : ℕ} (hk : B.length ≤ k) :
    (B ++ A).eraseIdx k = B ++ A.eraseIdx (k - B.length) :=
  List.eraseIdx_append_of_length_le hk A

private lemma endpoints_append {n : ℕ} (w₁ w₂ : Word n) :
    endpoints (w₁ ++ w₂) = endpoints w₁ ++ endpoints w₂ := by
  simp [endpoints]

private lemma not_nodup_append_left {α : Type*} {l₁ l₂ : List α} (h : ¬ l₁.Nodup) :
    ¬ (l₁ ++ l₂).Nodup := fun hnd => h (List.nodup_append.mp hnd).1

private lemma not_nodup_append_right {α : Type*} {l₁ l₂ : List α} (h : ¬ l₂.Nodup) :
    ¬ (l₁ ++ l₂).Nodup := fun hnd => h (List.nodup_append.mp hnd).2.1

private lemma not_nodup_endpoints_of_mid {n : ℕ} (B u A : Word n)
    (hu : ¬ (endpoints u).Nodup) : ¬ (endpoints (B ++ u ++ A)).Nodup := by
  rw [endpoints_append, endpoints_append]
  exact not_nodup_append_left (not_nodup_append_right hu)

private lemma not_nodup_left_mid {n : ℕ} (B u A R : Word n)
    (hu : ¬ (endpoints u).Nodup) : ¬ (endpoints ((B ++ u ++ A) ++ R)).Nodup := by
  rw [endpoints_append]
  exact not_nodup_append_left (not_nodup_endpoints_of_mid B u A hu)

private lemma not_nodup_right_mid {n : ℕ} (L B u A : Word n)
    (hu : ¬ (endpoints u).Nodup) : ¬ (endpoints (L ++ (B ++ u ++ A))).Nodup := by
  rw [endpoints_append]
  exact not_nodup_append_right (not_nodup_endpoints_of_mid B u A hu)

private lemma not_nodup_endpoints_loop {n : ℕ} (a : Fin n) :
    ¬ (endpoints [(a, a)]).Nodup := by
  simp [endpoints]

private lemma not_nodup_endpoints_dup {n : ℕ} (e : Edge n) :
    ¬ (endpoints [e, e]).Nodup := by
  simp [endpoints]

private lemma not_nodup_endpoints_chain {n : ℕ} (a b c : Fin n) :
    ¬ (endpoints [(a, b), (b, c)]).Nodup := by
  simp [endpoints]

private lemma wordPairVector_mem_left_flip (anticommuting : Bool) {n p q : ℕ}
    (B A R : Word n) (a b : Fin n) :
    wordPairVector n p q (B ++ [(a, b)] ++ A) R +
      (relSign anticommuting) • wordPairVector n p q (B ++ [(b, a)] ++ A) R ∈
      relationSpace anticommuting n p q := by
  have h : (([(1, [(a, b)]), (if anticommuting then -1 else 1, [(b, a)])] :
      List (ℚ × Word n)).map fun (c, w) => c • wordPairVector n p q (B ++ w ++ A) R).sum ∈
      relationSpace anticommuting n p q :=
    Submodule.subset_span (Or.inr (Or.inl ⟨B, A, R, _, Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)), rfl⟩))
  simpa [relSign] using h

private lemma wordPairVector_mem_right_flip (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) (a b : Fin n) :
    wordPairVector n p q L (B ++ [(a, b)] ++ A) +
      (relSign anticommuting) • wordPairVector n p q L (B ++ [(b, a)] ++ A) ∈
      relationSpace anticommuting n p q := by
  have h : (([(1, [(a, b)]), (if anticommuting then -1 else 1, [(b, a)])] :
      List (ℚ × Word n)).map fun (c, w) => c • wordPairVector n p q L (B ++ w ++ A)).sum ∈
      relationSpace anticommuting n p q :=
    Submodule.subset_span (Or.inr (Or.inr ⟨L, B, A, _, Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)), rfl⟩))
  simpa [relSign] using h

private lemma wordPairVector_mem_left_swap (anticommuting : Bool) {n p q : ℕ}
    (B A R : Word n) (e f : Edge n) :
    wordPairVector n p q (B ++ [e, f] ++ A) R +
      (-relSign anticommuting) • wordPairVector n p q (B ++ [f, e] ++ A) R ∈
      relationSpace anticommuting n p q := by
  have h : (([(1, [e, f]), (if anticommuting then 1 else -1, [f, e])] :
      List (ℚ × Word n)).map fun (c, w) => c • wordPairVector n p q (B ++ w ++ A) R).sum ∈
      relationSpace anticommuting n p q :=
    Submodule.subset_span
      (Or.inr (Or.inl ⟨B, A, R, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, rfl⟩))), rfl⟩))
  have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
    cases anticommuting <;> norm_num [relSign]
  simpa [hcoef] using h

private lemma wordPairVector_mem_right_swap (anticommuting : Bool) {n p q : ℕ}
    (L B A : Word n) (e f : Edge n) :
    wordPairVector n p q L (B ++ [e, f] ++ A) +
      (-relSign anticommuting) • wordPairVector n p q L (B ++ [f, e] ++ A) ∈
      relationSpace anticommuting n p q := by
  have h : (([(1, [e, f]), (if anticommuting then 1 else -1, [f, e])] :
      List (ℚ × Word n)).map fun (c, w) => c • wordPairVector n p q L (B ++ w ++ A)).sum ∈
      relationSpace anticommuting n p q :=
    Submodule.subset_span
      (Or.inr (Or.inr ⟨L, B, A, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, rfl⟩))), rfl⟩))
  have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
    cases anticommuting <;> norm_num [relSign]
  simpa [hcoef] using h

private noncomputable def EFree (anticommuting : Bool) (m p : ℕ) :
    FreeSpace (2 * m) p (m - p) →ₗ[ℚ] FreeSpace (2 * m) (p + 1) (m - (p + 1)) :=
  Finsupp.lsum ℚ fun w =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (∑ r : Fin (m - p), (relSign anticommuting ^ r.val) •
        wordPairVector (2 * m) (p + 1) (m - (p + 1))
          (w.val.1 ++ [w.val.2[r.val]'(by have := w.property.2; omega)])
          (w.val.2.eraseIdx r.val))

private noncomputable def FFree (anticommuting : Bool) (m p : ℕ) :
    FreeSpace (2 * m) (p + 1) (m - (p + 1)) →ₗ[ℚ] FreeSpace (2 * m) p (m - p) :=
  Finsupp.lsum ℚ fun w =>
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (∑ t : Fin (p + 1), (relSign anticommuting ^ (p - t.val)) •
        wordPairVector (2 * m) p (m - p)
          (w.val.1.eraseIdx t.val)
          (w.val.1[t.val]'(by have := w.property.1; omega) :: w.val.2))

private lemma EFree_wordPairVector (anticommuting : Bool) (m p : ℕ)
    (L R : Word (2 * m)) (hL : L.length = p) (hR : R.length = m - p) :
    EFree anticommuting m p (wordPairVector (2 * m) p (m - p) L R) =
      ∑ r : Fin (m - p), (relSign anticommuting ^ r.val) •
        wordPairVector (2 * m) (p + 1) (m - (p + 1))
          (L ++ [R[r.val]'(by omega)]) (R.eraseIdx r.val) := by
  have hw : wordPairVector (2 * m) p (m - p) L R = Finsupp.single ⟨(L, R), ⟨hL, hR⟩⟩ 1 := by
    unfold wordPairVector
    rw [dif_pos ⟨hL, hR⟩]
  rw [hw]
  simp only [EFree, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]

private lemma FFree_wordPairVector (anticommuting : Bool) (m p : ℕ)
    (L R : Word (2 * m)) (hL : L.length = p + 1) (hR : R.length = m - (p + 1)) :
    FFree anticommuting m p (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) =
      ∑ t : Fin (p + 1), (relSign anticommuting ^ (p - t.val)) •
        wordPairVector (2 * m) p (m - p)
          (L.eraseIdx t.val) (L[t.val]'(by omega) :: R) := by
  have hw : wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R =
      Finsupp.single ⟨(L, R), ⟨hL, hR⟩⟩ 1 := by
    unfold wordPairVector
    rw [dif_pos ⟨hL, hR⟩]
  rw [hw]
  simp only [FFree, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]

private lemma EFree_eq_zero_of_ge (anticommuting : Bool) {m p : ℕ} (hge : m ≤ p)
    (v : FreeSpace (2 * m) p (m - p)) :
    EFree anticommuting m p v = 0 := by
  have h0 : m - p = 0 := Nat.sub_eq_zero_of_le hge
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | single w c =>
    simp only [EFree, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
    have hsum : (∑ r : Fin (m - p), (relSign anticommuting ^ r.val) •
        wordPairVector (2 * m) (p + 1) (m - (p + 1))
          (w.val.1 ++ [w.val.2[r.val]'(by have := w.property.2; omega)])
          (w.val.2.eraseIdx r.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      exact absurd r.isLt (by omega)
    rw [hsum, smul_zero]

private lemma FFree_eq_zero_of_ge (anticommuting : Bool) {m p : ℕ} (hge : m ≤ p)
    (v : FreeSpace (2 * m) (p + 1) (m - (p + 1))) :
    FFree anticommuting m p v = 0 := by
  have h0 : m - p = 0 := Nat.sub_eq_zero_of_le hge
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | single w c =>
    simp only [FFree, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
    have hsum : (∑ t : Fin (p + 1), (relSign anticommuting ^ (p - t.val)) •
        wordPairVector (2 * m) p (m - p)
          (w.val.1.eraseIdx t.val)
          (w.val.1[t.val]'(by have := w.property.1; omega) :: w.val.2)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hwv : wordPairVector (2 * m) p (m - p)
          (w.val.1.eraseIdx t.val)
          (w.val.1[t.val]'(by have := w.property.1; omega) :: w.val.2) = 0 := by
        unfold wordPairVector
        rw [dif_neg]
        intro hc
        have hlen := hc.2
        simp only [List.length_cons] at hlen
        omega
      rw [hwv, smul_zero]
    rw [hsum, smul_zero]

private lemma EFree_comm_permuteFree (anticommuting : Bool) (m p : ℕ)
    (τ : Equiv.Perm (Fin (2 * m))) (v : FreeSpace (2 * m) p (m - p)) :
    EFree anticommuting m p (permuteFree τ v) =
      permuteFree τ (EFree anticommuting m p v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w c =>
    have h1 : Finsupp.single w c = c • wordPairVector (2 * m) p (m - p) w.val.1 w.val.2 := by
      unfold wordPairVector
      rw [dif_pos w.property, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [permuteFree_wordPairVector,
      EFree_wordPairVector anticommuting m p _ _
        (by rw [mapEdge_length]; exact w.property.1)
        (by rw [mapEdge_length]; exact w.property.2),
      EFree_wordPairVector anticommuting m p _ _ w.property.1 w.property.2,
      map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_smul, permuteFree_wordPairVector]
    congr 1
    have hget : (mapEdge τ w.val.2)[r.val]'(by rw [mapEdge_length, w.property.2]; exact r.isLt) =
        (τ (w.val.2[r.val]'(by rw [w.property.2]; exact r.isLt)).1,
         τ (w.val.2[r.val]'(by rw [w.property.2]; exact r.isLt)).2) := by
      simp [mapEdge]
    rw [hget, ← mapEdge_eraseIdx, mapEdge_append]
    rfl

private lemma EFree_wordPairVector_mem_of_not_usesLabel (anticommuting : Bool) (m p : ℕ)
    (L R : Word (2 * m)) (h : ∃ a : Fin (2 * m), ¬ UsesLabel a (L ++ R)) :
    EFree anticommuting m p (wordPairVector (2 * m) p (m - p) L R) ∈
      relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1)) := by
  by_cases hlen : L.length = p ∧ R.length = m - p
  · rw [EFree_wordPairVector anticommuting m p L R hlen.1 hlen.2]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    obtain ⟨a, ha⟩ := h
    apply wordPairVector_mem_of_not_usesLabel
    refine ⟨a, fun huse => ha ?_⟩
    rcases huse with ⟨e, he, hea⟩
    refine ⟨e, ?_, hea⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with (heL | rfl) | heR
    · exact Or.inl heL
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.mem_of_mem_eraseIdx heR)
  · unfold wordPairVector
    rw [dif_neg hlen, map_zero]
    exact Submodule.zero_mem _

private lemma FFree_wordPairVector_mem_of_not_usesLabel (anticommuting : Bool) (m p : ℕ)
    (L R : Word (2 * m)) (h : ∃ a : Fin (2 * m), ¬ UsesLabel a (L ++ R)) :
    FFree anticommuting m p (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) ∈
      relationSpace anticommuting (2 * m) p (m - p) := by
  by_cases hlen : L.length = p + 1 ∧ R.length = m - (p + 1)
  · rw [FFree_wordPairVector anticommuting m p L R hlen.1 hlen.2]
    apply Submodule.sum_mem
    intro t _
    apply Submodule.smul_mem
    obtain ⟨a, ha⟩ := h
    apply wordPairVector_mem_of_not_usesLabel
    refine ⟨a, fun huse => ha ?_⟩
    rcases huse with ⟨e, he, hea⟩
    refine ⟨e, ?_, hea⟩
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with heL | rfl | heR
    · exact Or.inl (List.mem_of_mem_eraseIdx heL)
    · exact Or.inl (List.getElem_mem _)
    · exact Or.inr heR
  · unfold wordPairVector
    rw [dif_neg hlen, map_zero]
    exact Submodule.zero_mem _

private lemma EFree_wordPairVector_mem_of_not_nodup (anticommuting : Bool) {m p : ℕ} (hp : p < m)
    (L R : Word (2 * m)) (hnd : ¬ (endpoints (L ++ R)).Nodup) :
    EFree anticommuting m p (wordPairVector (2 * m) p (m - p) L R) ∈
      relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1)) := by
  by_cases hlen : L.length = p ∧ R.length = m - p
  · apply EFree_wordPairVector_mem_of_not_usesLabel
    exact exists_not_usesLabel_of_not_nodup (by simp [hlen.1, hlen.2]; omega) hnd
  · unfold wordPairVector
    rw [dif_neg hlen, map_zero]
    exact Submodule.zero_mem _

private lemma FFree_wordPairVector_mem_of_not_nodup (anticommuting : Bool) {m p : ℕ} (hp : p < m)
    (L R : Word (2 * m)) (hnd : ¬ (endpoints (L ++ R)).Nodup) :
    FFree anticommuting m p (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) ∈
      relationSpace anticommuting (2 * m) p (m - p) := by
  by_cases hlen : L.length = p + 1 ∧ R.length = m - (p + 1)
  · apply FFree_wordPairVector_mem_of_not_usesLabel
    exact exists_not_usesLabel_of_not_nodup (by simp [hlen.1, hlen.2]; omega) hnd
  · unfold wordPairVector
    rw [dif_neg hlen, map_zero]
    exact Submodule.zero_mem _

private lemma EFree_mem_relationSpace (anticommuting : Bool) (m p : ℕ)
    {v : FreeSpace (2 * m) p (m - p)}
    (hv : v ∈ relationSpace anticommuting (2 * m) p (m - p)) :
    EFree anticommuting m p v ∈ relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1)) := by
  by_cases hp : p < m
  · have hle : (relationSpace anticommuting (2 * m) p (m - p)).map (EFree anticommuting m p) ≤
        relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1)) := by
      rw [Submodule.map_le_iff_le_comap]
      conv_lhs => unfold relationSpace
      rw [Submodule.span_le]
      intro r hr
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rcases hr with
        ⟨L, R, ha, rfl⟩ |
        ⟨B, A, R, terms, ht, rfl⟩ |
        ⟨L, B, A, terms, ht, rfl⟩
      · exact EFree_wordPairVector_mem_of_not_usesLabel anticommuting m p L R ha
      · rcases ht with ⟨a, rfl⟩ | ⟨e, rfl⟩ | ⟨a, b, rfl⟩ | ⟨e, f, rfl⟩ |
          ⟨a, b, c, _, _, _, rfl⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_left_mid B [(a, a)] A R (not_nodup_endpoints_loop a))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_left_mid B [e, e] A R (not_nodup_endpoints_dup e))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          change EFree anticommuting m p (wordPairVector (2 * m) p (m - p) (B ++ [(a, b)] ++ A) R) +
            relSign anticommuting •
              EFree anticommuting m p (wordPairVector (2 * m) p (m - p) (B ++ [(b, a)] ++ A) R) ∈ _
          by_cases hlen : (B ++ [(a, b)] ++ A).length = p ∧ R.length = m - p
          · have hlen' : (B ++ [(b, a)] ++ A).length = p := by simpa using hlen.1
            rw [EFree_wordPairVector anticommuting m p _ R hlen.1 hlen.2,
              EFree_wordPairVector anticommuting m p _ R hlen' hlen.2,
              Finset.smul_sum, ← Finset.sum_add_distrib]
            apply Submodule.sum_mem
            intro r _
            rw [smul_comm (relSign anticommuting), ← smul_add]
            apply Submodule.smul_mem
            simpa [List.append_assoc] using
              wordPairVector_mem_left_flip anticommuting (p := p + 1) (q := m - (p + 1))
                B (A ++ [R[r.val]'(by omega)]) (R.eraseIdx r.val) a b
          · have hlen' : ¬ ((B ++ [(b, a)] ++ A).length = p ∧ R.length = m - p) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
            cases anticommuting <;> norm_num [relSign]
          rw [hcoef]
          by_cases hlen : (B ++ [e, f] ++ A).length = p ∧ R.length = m - p
          · have hlen' : (B ++ [f, e] ++ A).length = p := by simpa using hlen.1
            rw [EFree_wordPairVector anticommuting m p _ R hlen.1 hlen.2,
              EFree_wordPairVector anticommuting m p _ R hlen' hlen.2,
              Finset.smul_sum, ← Finset.sum_add_distrib]
            apply Submodule.sum_mem
            intro r _
            rw [smul_comm (-relSign anticommuting), ← smul_add]
            apply Submodule.smul_mem
            simpa [List.append_assoc] using
              wordPairVector_mem_left_swap anticommuting (p := p + 1) (q := m - (p + 1))
                B (A ++ [R[r.val]'(by omega)]) (R.eraseIdx r.val) e f
          · have hlen' : ¬ ((B ++ [f, e] ++ A).length = p ∧ R.length = m - p) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add]
          apply Submodule.add_mem
          · exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
              (not_nodup_left_mid B [(a, b), (b, c)] A R (not_nodup_endpoints_chain a b c))
          · apply Submodule.add_mem
            · exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_left_mid B [(b, c), (c, a)] A R (not_nodup_endpoints_chain b c a))
            · exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_left_mid B [(c, a), (a, b)] A R (not_nodup_endpoints_chain c a b))
      · rcases ht with ⟨a, rfl⟩ | ⟨e, rfl⟩ | ⟨a, b, rfl⟩ | ⟨e, f, rfl⟩ |
          ⟨a, b, c, _, _, _, rfl⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_right_mid L B [(a, a)] A (not_nodup_endpoints_loop a))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_right_mid L B [e, e] A (not_nodup_endpoints_dup e))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          change EFree anticommuting m p (wordPairVector (2 * m) p (m - p) L (B ++ [(a, b)] ++ A)) +
            relSign anticommuting •
              EFree anticommuting m p (wordPairVector (2 * m) p (m - p) L (B ++ [(b, a)] ++ A)) ∈ _
          by_cases hlen : L.length = p ∧ (B ++ [(a, b)] ++ A).length = m - p
          · have hlen' : (B ++ [(b, a)] ++ A).length = m - p := by simpa using hlen.2
            rw [EFree_wordPairVector anticommuting m p L _ hlen.1 hlen.2,
              EFree_wordPairVector anticommuting m p L _ hlen.1 hlen',
              Finset.smul_sum, ← Finset.sum_add_distrib]
            have hk_lt : B.length < m - p := by
              have := hlen.2
              simp only [List.length_append, List.length_singleton] at this
              omega
            let fk : Fin (m - p) := ⟨B.length, hk_lt⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fk)]
            apply Submodule.add_mem
            · have hget1 : (B ++ [(a, b)] ++ A)[B.length]'(by omega) = (a, b) := by
                simp [List.append_assoc]
              have hget2 : (B ++ [(b, a)] ++ A)[B.length]'(by omega) = (b, a) := by
                simp [List.append_assoc]
              have her1 : (B ++ [(a, b)] ++ A).eraseIdx B.length = B ++ A := by
                simpa [List.append_assoc] using eraseIdx_append_cons_self B A (a, b)
              have her2 : (B ++ [(b, a)] ++ A).eraseIdx B.length = B ++ A := by
                simpa [List.append_assoc] using eraseIdx_append_cons_self B A (b, a)
              simp only [fk, hget1, hget2, her1, her2]
              rw [smul_comm (relSign anticommuting), ← smul_add]
              apply Submodule.smul_mem
              simpa [List.append_assoc] using
                wordPairVector_mem_left_flip anticommuting (p := p + 1) (q := m - (p + 1))
                  L [] (B ++ A) a b
            · apply Submodule.sum_mem
              intro r hr
              have hrne : r.val ≠ B.length := by
                intro heq
                exact (Finset.mem_erase.mp hr).1 (Fin.ext heq)
              rw [smul_comm (relSign anticommuting), ← smul_add]
              apply Submodule.smul_mem
              by_cases hlt : r.val < B.length
              · have hget1 : (B ++ [(a, b)] ++ A)[r.val]'(by omega) = B[r.val]'hlt := by
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
                have hget2 : (B ++ [(b, a)] ++ A)[r.val]'(by omega) = B[r.val]'hlt := by
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
                have her1 : (B ++ [(a, b)] ++ A).eraseIdx r.val = B.eraseIdx r.val ++ [(a, b)] ++ A := by
                  rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
                have her2 : (B ++ [(b, a)] ++ A).eraseIdx r.val = B.eraseIdx r.val ++ [(b, a)] ++ A := by
                  rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
                rw [hget1, hget2, her1, her2]
                exact wordPairVector_mem_right_flip anticommuting
                  (L ++ [B[r.val]'hlt]) (B.eraseIdx r.val) A a b
              · have hgt : B.length + 1 ≤ r.val := by omega
                have hlen1 : (B ++ [(a, b)]).length = B.length + 1 := by simp
                have hlen2 : (B ++ [(b, a)]).length = B.length + 1 := by simp
                have hget1 : (B ++ [(a, b)] ++ A)[r.val]'(by omega) =
                    A[r.val - (B.length + 1)]'(by
                      have := hlen.2; simp only [List.length_append, List.length_singleton] at this; omega) := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hlen1]
                have hget2 : (B ++ [(b, a)] ++ A)[r.val]'(by omega) =
                    A[r.val - (B.length + 1)]'(by
                      have := hlen.2; simp only [List.length_append, List.length_singleton] at this; omega) := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hlen2]
                have her1 : (B ++ [(a, b)] ++ A).eraseIdx r.val =
                    B ++ [(a, b)] ++ A.eraseIdx (r.val - (B.length + 1)) := by
                  rw [eraseIdx_append_of_ge (B ++ [(a, b)]) A (by omega), hlen1]
                have her2 : (B ++ [(b, a)] ++ A).eraseIdx r.val =
                    B ++ [(b, a)] ++ A.eraseIdx (r.val - (B.length + 1)) := by
                  rw [eraseIdx_append_of_ge (B ++ [(b, a)]) A (by omega), hlen2]
                rw [hget1, hget2, her1, her2]
                exact wordPairVector_mem_right_flip anticommuting
                  (L ++ [A[r.val - (B.length + 1)]'(by
                    have := hlen.2; simp only [List.length_append, List.length_singleton] at this; omega)])
                  B (A.eraseIdx (r.val - (B.length + 1))) a b
          · have hlen' : ¬ (L.length = p ∧ (B ++ [(b, a)] ++ A).length = m - p) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
            cases anticommuting <;> norm_num [relSign]
          rw [hcoef]
          by_cases hlen : L.length = p ∧ (B ++ [e, f] ++ A).length = m - p
          · have hlen' : (B ++ [f, e] ++ A).length = m - p := by simpa using hlen.2
            rw [EFree_wordPairVector anticommuting m p L _ hlen.1 hlen.2,
              EFree_wordPairVector anticommuting m p L _ hlen.1 hlen',
              Finset.smul_sum, ← Finset.sum_add_distrib]
            have hk1_lt : B.length + 1 < m - p := by
              have := hlen.2
              simp only [List.length_append, List.length_cons, List.length_nil] at this
              omega
            let fk : Fin (m - p) := ⟨B.length, by omega⟩
            let fk1 : Fin (m - p) := ⟨B.length + 1, hk1_lt⟩
            have hne_fk : fk1 ≠ fk := by
              intro heq
              have := congrArg Fin.val heq
              simp [fk, fk1] at this
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fk),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fk, Finset.mem_univ fk1⟩),
              ← add_assoc]
            have hcancel :
                ((relSign anticommuting ^ fk.val •
                    wordPairVector (2 * m) (p + 1) (m - (p + 1))
                      (L ++ [(B ++ [e, f] ++ A)[fk.val]'(by omega)])
                      ((B ++ [e, f] ++ A).eraseIdx fk.val) +
                  (-relSign anticommuting) • (relSign anticommuting ^ fk.val •
                    wordPairVector (2 * m) (p + 1) (m - (p + 1))
                      (L ++ [(B ++ [f, e] ++ A)[fk.val]'(by omega)])
                      ((B ++ [f, e] ++ A).eraseIdx fk.val))) +
                (relSign anticommuting ^ fk1.val •
                    wordPairVector (2 * m) (p + 1) (m - (p + 1))
                      (L ++ [(B ++ [e, f] ++ A)[fk1.val]'(by omega)])
                      ((B ++ [e, f] ++ A).eraseIdx fk1.val) +
                  (-relSign anticommuting) • (relSign anticommuting ^ fk1.val •
                    wordPairVector (2 * m) (p + 1) (m - (p + 1))
                      (L ++ [(B ++ [f, e] ++ A)[fk1.val]'(by omega)])
                      ((B ++ [f, e] ++ A).eraseIdx fk1.val)))) = 0 := by
              have hg1 : (B ++ [e, f] ++ A)[B.length]'(by omega) = e := by
                simp [List.append_assoc]
              have hg2 : (B ++ [f, e] ++ A)[B.length]'(by omega) = f := by
                simp [List.append_assoc]
              have hg3 : (B ++ [e, f] ++ A)[B.length + 1]'(by omega) = f := by
                rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
                simp
              have hg4 : (B ++ [f, e] ++ A)[B.length + 1]'(by omega) = e := by
                rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
                simp
              simp only [fk, fk1, hg1, hg2, hg3, hg4,
                eraseIdx_append_two_left, eraseIdx_append_two_right, smul_smul]
              set u := wordPairVector (2 * m) (p + 1) (m - (p + 1)) (L ++ [e]) (B ++ [f] ++ A)
              set w := wordPairVector (2 * m) (p + 1) (m - (p + 1)) (L ++ [f]) (B ++ [e] ++ A)
              have hc1 : relSign anticommuting ^ B.length +
                  (-relSign anticommuting) * relSign anticommuting ^ (B.length + 1) = 0 := by
                rw [pow_succ]
                have hsq := relSign_sq anticommuting
                linear_combination -relSign anticommuting ^ B.length * hsq
              have hc2 : (-relSign anticommuting) * relSign anticommuting ^ B.length +
                  relSign anticommuting ^ (B.length + 1) = 0 := by
                rw [pow_succ]; ring
              calc (relSign anticommuting ^ B.length • u +
                      ((-relSign anticommuting) * relSign anticommuting ^ B.length) • w) +
                    (relSign anticommuting ^ (B.length + 1) • w +
                      ((-relSign anticommuting) * relSign anticommuting ^ (B.length + 1)) • u)
                  = (relSign anticommuting ^ B.length +
                      (-relSign anticommuting) * relSign anticommuting ^ (B.length + 1)) • u +
                    ((-relSign anticommuting) * relSign anticommuting ^ B.length +
                      relSign anticommuting ^ (B.length + 1)) • w := by
                    simp only [add_smul]; abel
                _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]
            rw [hcancel, zero_add]
            apply Submodule.sum_mem
            intro r hr
            have hrne1 : r.val ≠ B.length + 1 := fun heq =>
              (Finset.mem_erase.mp hr).1 (Fin.ext heq)
            have hrne0 : r.val ≠ B.length := fun heq =>
              (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext heq)
            rw [smul_comm (-relSign anticommuting), ← smul_add]
            apply Submodule.smul_mem
            by_cases hlt : r.val < B.length
            · have hg1 : (B ++ [e, f] ++ A)[r.val]'(by omega) = B[r.val]'hlt := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
              have hg2 : (B ++ [f, e] ++ A)[r.val]'(by omega) = B[r.val]'hlt := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
              have her1 : (B ++ [e, f] ++ A).eraseIdx r.val = B.eraseIdx r.val ++ [e, f] ++ A := by
                rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
              have her2 : (B ++ [f, e] ++ A).eraseIdx r.val = B.eraseIdx r.val ++ [f, e] ++ A := by
                rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
              rw [hg1, hg2, her1, her2]
              exact wordPairVector_mem_right_swap anticommuting
                (L ++ [B[r.val]'hlt]) (B.eraseIdx r.val) A e f
            · have hgt : B.length + 2 ≤ r.val := by omega
              have hlen1 : (B ++ [e, f]).length = B.length + 2 := by simp
              have hlen2 : (B ++ [f, e]).length = B.length + 2 := by simp
              have hA_lt : r.val - (B.length + 2) < A.length := by
                have := hlen.2
                simp only [List.length_append, List.length_cons, List.length_nil] at this
                omega
              have hg1 : (B ++ [e, f] ++ A)[r.val]'(by omega) = A[r.val - (B.length + 2)]'hA_lt := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen1]
              have hg2 : (B ++ [f, e] ++ A)[r.val]'(by omega) = A[r.val - (B.length + 2)]'hA_lt := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen2]
              have her1 : (B ++ [e, f] ++ A).eraseIdx r.val =
                  B ++ [e, f] ++ A.eraseIdx (r.val - (B.length + 2)) := by
                rw [eraseIdx_append_of_ge (B ++ [e, f]) A (by omega), hlen1]
              have her2 : (B ++ [f, e] ++ A).eraseIdx r.val =
                  B ++ [f, e] ++ A.eraseIdx (r.val - (B.length + 2)) := by
                rw [eraseIdx_append_of_ge (B ++ [f, e]) A (by omega), hlen2]
              rw [hg1, hg2, her1, her2]
              exact wordPairVector_mem_right_swap anticommuting
                (L ++ [A[r.val - (B.length + 2)]'hA_lt])
                B (A.eraseIdx (r.val - (B.length + 2))) e f
          · have hlen' : ¬ (L.length = p ∧ (B ++ [f, e] ++ A).length = m - p) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add]
          apply Submodule.add_mem
          · exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
              (not_nodup_right_mid L B [(a, b), (b, c)] A (not_nodup_endpoints_chain a b c))
          · apply Submodule.add_mem
            · exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_right_mid L B [(b, c), (c, a)] A (not_nodup_endpoints_chain b c a))
            · exact EFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_right_mid L B [(c, a), (a, b)] A (not_nodup_endpoints_chain c a b))
    exact hle ⟨v, hv, rfl⟩
  · rw [EFree_eq_zero_of_ge anticommuting (by omega)]
    exact Submodule.zero_mem _

private lemma FFree_mem_relationSpace (anticommuting : Bool) (m p : ℕ)
    {v : FreeSpace (2 * m) (p + 1) (m - (p + 1))}
    (hv : v ∈ relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))) :
    FFree anticommuting m p v ∈ relationSpace anticommuting (2 * m) p (m - p) := by
  by_cases hp : p < m
  · have hle : (relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))).map
        (FFree anticommuting m p) ≤ relationSpace anticommuting (2 * m) p (m - p) := by
      rw [Submodule.map_le_iff_le_comap]
      conv_lhs => unfold relationSpace
      rw [Submodule.span_le]
      intro r hr
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rcases hr with
        ⟨L, R, ha, rfl⟩ |
        ⟨B, A, R, terms, ht, rfl⟩ |
        ⟨L, B, A, terms, ht, rfl⟩
      · exact FFree_wordPairVector_mem_of_not_usesLabel anticommuting m p L R ha
      · rcases ht with ⟨a, rfl⟩ | ⟨e, rfl⟩ | ⟨a, b, rfl⟩ | ⟨e, f, rfl⟩ |
          ⟨a, b, c, _, _, _, rfl⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_left_mid B [(a, a)] A R (not_nodup_endpoints_loop a))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_left_mid B [e, e] A R (not_nodup_endpoints_dup e))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          change FFree anticommuting m p
              (wordPairVector (2 * m) (p + 1) (m - (p + 1)) (B ++ [(a, b)] ++ A) R) +
            relSign anticommuting • FFree anticommuting m p
              (wordPairVector (2 * m) (p + 1) (m - (p + 1)) (B ++ [(b, a)] ++ A) R) ∈ _
          by_cases hlen : (B ++ [(a, b)] ++ A).length = p + 1 ∧ R.length = m - (p + 1)
          · have hlen' : (B ++ [(b, a)] ++ A).length = p + 1 := by simpa using hlen.1
            rw [FFree_wordPairVector anticommuting m p _ R hlen.1 hlen.2,
              FFree_wordPairVector anticommuting m p _ R hlen' hlen.2,
              Finset.smul_sum, ← Finset.sum_add_distrib]
            have hk_lt : B.length < p + 1 := by
              have := hlen.1
              simp only [List.length_append, List.length_singleton] at this
              omega
            let fk : Fin (p + 1) := ⟨B.length, hk_lt⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fk)]
            apply Submodule.add_mem
            · have hget1 : (B ++ [(a, b)] ++ A)[B.length]'(by omega) = (a, b) := by
                simp [List.append_assoc]
              have hget2 : (B ++ [(b, a)] ++ A)[B.length]'(by omega) = (b, a) := by
                simp [List.append_assoc]
              have her1 : (B ++ [(a, b)] ++ A).eraseIdx B.length = B ++ A := by
                simpa [List.append_assoc] using eraseIdx_append_cons_self B A (a, b)
              have her2 : (B ++ [(b, a)] ++ A).eraseIdx B.length = B ++ A := by
                simpa [List.append_assoc] using eraseIdx_append_cons_self B A (b, a)
              simp only [fk, hget1, hget2, her1, her2]
              rw [smul_comm (relSign anticommuting), ← smul_add]
              apply Submodule.smul_mem
              simpa [List.append_assoc] using
                wordPairVector_mem_right_flip anticommuting (p := p) (q := m - p)
                  (B ++ A) [] R a b
            · apply Submodule.sum_mem
              intro t ht
              have htne : t.val ≠ B.length := fun heq =>
                (Finset.mem_erase.mp ht).1 (Fin.ext heq)
              rw [smul_comm (relSign anticommuting), ← smul_add]
              apply Submodule.smul_mem
              by_cases hlt : t.val < B.length
              · have hget1 : (B ++ [(a, b)] ++ A)[t.val]'(by omega) = B[t.val]'hlt := by
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
                have hget2 : (B ++ [(b, a)] ++ A)[t.val]'(by omega) = B[t.val]'hlt := by
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
                have her1 : (B ++ [(a, b)] ++ A).eraseIdx t.val = B.eraseIdx t.val ++ [(a, b)] ++ A := by
                  rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
                have her2 : (B ++ [(b, a)] ++ A).eraseIdx t.val = B.eraseIdx t.val ++ [(b, a)] ++ A := by
                  rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
                rw [hget1, hget2, her1, her2]
                exact wordPairVector_mem_left_flip anticommuting
                  (B.eraseIdx t.val) A (B[t.val]'hlt :: R) a b
              · have hgt : B.length + 1 ≤ t.val := by omega
                have hlen1 : (B ++ [(a, b)]).length = B.length + 1 := by simp
                have hlen2 : (B ++ [(b, a)]).length = B.length + 1 := by simp
                have hA_lt : t.val - (B.length + 1) < A.length := by
                  have := hlen.1
                  simp only [List.length_append, List.length_singleton] at this
                  omega
                have hget1 : (B ++ [(a, b)] ++ A)[t.val]'(by omega) =
                    A[t.val - (B.length + 1)]'hA_lt := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hlen1]
                have hget2 : (B ++ [(b, a)] ++ A)[t.val]'(by omega) =
                    A[t.val - (B.length + 1)]'hA_lt := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hlen2]
                have her1 : (B ++ [(a, b)] ++ A).eraseIdx t.val =
                    B ++ [(a, b)] ++ A.eraseIdx (t.val - (B.length + 1)) := by
                  rw [eraseIdx_append_of_ge (B ++ [(a, b)]) A (by omega), hlen1]
                have her2 : (B ++ [(b, a)] ++ A).eraseIdx t.val =
                    B ++ [(b, a)] ++ A.eraseIdx (t.val - (B.length + 1)) := by
                  rw [eraseIdx_append_of_ge (B ++ [(b, a)]) A (by omega), hlen2]
                rw [hget1, hget2, her1, her2]
                exact wordPairVector_mem_left_flip anticommuting
                  B (A.eraseIdx (t.val - (B.length + 1))) (A[t.val - (B.length + 1)]'hA_lt :: R) a b
          · have hlen' : ¬ ((B ++ [(b, a)] ++ A).length = p + 1 ∧ R.length = m - (p + 1)) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
            cases anticommuting <;> norm_num [relSign]
          rw [hcoef]
          by_cases hlen : (B ++ [e, f] ++ A).length = p + 1 ∧ R.length = m - (p + 1)
          · have hlen' : (B ++ [f, e] ++ A).length = p + 1 := by simpa using hlen.1
            rw [FFree_wordPairVector anticommuting m p _ R hlen.1 hlen.2,
              FFree_wordPairVector anticommuting m p _ R hlen' hlen.2,
              Finset.smul_sum, ← Finset.sum_add_distrib]
            have hk1_lt : B.length + 1 < p + 1 := by
              have := hlen.1
              simp only [List.length_append, List.length_cons, List.length_nil] at this
              omega
            let fk : Fin (p + 1) := ⟨B.length, by omega⟩
            let fk1 : Fin (p + 1) := ⟨B.length + 1, hk1_lt⟩
            have hne_fk : fk1 ≠ fk := by
              intro heq
              have := congrArg Fin.val heq
              simp [fk, fk1] at this
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fk),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fk, Finset.mem_univ fk1⟩),
              ← add_assoc]
            have hcancel :
                ((relSign anticommuting ^ (p - fk.val) •
                    wordPairVector (2 * m) p (m - p)
                      ((B ++ [e, f] ++ A).eraseIdx fk.val)
                      ((B ++ [e, f] ++ A)[fk.val]'(by omega) :: R) +
                  (-relSign anticommuting) • (relSign anticommuting ^ (p - fk.val) •
                    wordPairVector (2 * m) p (m - p)
                      ((B ++ [f, e] ++ A).eraseIdx fk.val)
                      ((B ++ [f, e] ++ A)[fk.val]'(by omega) :: R))) +
                (relSign anticommuting ^ (p - fk1.val) •
                    wordPairVector (2 * m) p (m - p)
                      ((B ++ [e, f] ++ A).eraseIdx fk1.val)
                      ((B ++ [e, f] ++ A)[fk1.val]'(by omega) :: R) +
                  (-relSign anticommuting) • (relSign anticommuting ^ (p - fk1.val) •
                    wordPairVector (2 * m) p (m - p)
                      ((B ++ [f, e] ++ A).eraseIdx fk1.val)
                      ((B ++ [f, e] ++ A)[fk1.val]'(by omega) :: R)))) = 0 := by
              have hg1 : (B ++ [e, f] ++ A)[B.length]'(by omega) = e := by
                simp [List.append_assoc]
              have hg2 : (B ++ [f, e] ++ A)[B.length]'(by omega) = f := by
                simp [List.append_assoc]
              have hg3 : (B ++ [e, f] ++ A)[B.length + 1]'(by omega) = f := by
                rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
                simp
              have hg4 : (B ++ [f, e] ++ A)[B.length + 1]'(by omega) = e := by
                rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
                simp
              simp only [fk, fk1, hg1, hg2, hg3, hg4,
                eraseIdx_append_two_left, eraseIdx_append_two_right, smul_smul]
              set d := p - (B.length + 1)
              have hd : p - B.length = d + 1 := by omega
              rw [hd]
              set u := wordPairVector (2 * m) p (m - p) (B ++ [f] ++ A) (e :: R)
              set w := wordPairVector (2 * m) p (m - p) (B ++ [e] ++ A) (f :: R)
              have hc1 : relSign anticommuting ^ (d + 1) +
                  (-relSign anticommuting) * relSign anticommuting ^ d = 0 := by
                rw [pow_succ]; ring
              have hc2 : (-relSign anticommuting) * relSign anticommuting ^ (d + 1) +
                  relSign anticommuting ^ d = 0 := by
                rw [pow_succ]
                have hsq := relSign_sq anticommuting
                linear_combination -relSign anticommuting ^ d * hsq
              calc (relSign anticommuting ^ (d + 1) • u +
                      ((-relSign anticommuting) * relSign anticommuting ^ (d + 1)) • w) +
                    (relSign anticommuting ^ d • w +
                      ((-relSign anticommuting) * relSign anticommuting ^ d) • u)
                  = (relSign anticommuting ^ (d + 1) +
                      (-relSign anticommuting) * relSign anticommuting ^ d) • u +
                    ((-relSign anticommuting) * relSign anticommuting ^ (d + 1) +
                      relSign anticommuting ^ d) • w := by
                    simp only [add_smul]; abel
                _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]
            rw [hcancel, zero_add]
            apply Submodule.sum_mem
            intro t ht
            have htne1 : t.val ≠ B.length + 1 := fun heq =>
              (Finset.mem_erase.mp ht).1 (Fin.ext heq)
            have htne0 : t.val ≠ B.length := fun heq =>
              (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
            rw [smul_comm (-relSign anticommuting), ← smul_add]
            apply Submodule.smul_mem
            by_cases hlt : t.val < B.length
            · have hg1 : (B ++ [e, f] ++ A)[t.val]'(by omega) = B[t.val]'hlt := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
              have hg2 : (B ++ [f, e] ++ A)[t.val]'(by omega) = B[t.val]'hlt := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
              have her1 : (B ++ [e, f] ++ A).eraseIdx t.val = B.eraseIdx t.val ++ [e, f] ++ A := by
                rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
              have her2 : (B ++ [f, e] ++ A).eraseIdx t.val = B.eraseIdx t.val ++ [f, e] ++ A := by
                rw [List.append_assoc, eraseIdx_append_of_lt _ _ hlt, ← List.append_assoc]
              rw [hg1, hg2, her1, her2]
              exact wordPairVector_mem_left_swap anticommuting
                (B.eraseIdx t.val) A (B[t.val]'hlt :: R) e f
            · have hgt : B.length + 2 ≤ t.val := by omega
              have hlen1 : (B ++ [e, f]).length = B.length + 2 := by simp
              have hlen2 : (B ++ [f, e]).length = B.length + 2 := by simp
              have hA_lt : t.val - (B.length + 2) < A.length := by
                have := hlen.1
                simp only [List.length_append, List.length_cons, List.length_nil] at this
                omega
              have hg1 : (B ++ [e, f] ++ A)[t.val]'(by omega) = A[t.val - (B.length + 2)]'hA_lt := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen1]
              have hg2 : (B ++ [f, e] ++ A)[t.val]'(by omega) = A[t.val - (B.length + 2)]'hA_lt := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen2]
              have her1 : (B ++ [e, f] ++ A).eraseIdx t.val =
                  B ++ [e, f] ++ A.eraseIdx (t.val - (B.length + 2)) := by
                rw [eraseIdx_append_of_ge (B ++ [e, f]) A (by omega), hlen1]
              have her2 : (B ++ [f, e] ++ A).eraseIdx t.val =
                  B ++ [f, e] ++ A.eraseIdx (t.val - (B.length + 2)) := by
                rw [eraseIdx_append_of_ge (B ++ [f, e]) A (by omega), hlen2]
              rw [hg1, hg2, her1, her2]
              exact wordPairVector_mem_left_swap anticommuting
                B (A.eraseIdx (t.val - (B.length + 2))) (A[t.val - (B.length + 2)]'hA_lt :: R) e f
          · have hlen' : ¬ ((B ++ [f, e] ++ A).length = p + 1 ∧ R.length = m - (p + 1)) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add]
          apply Submodule.add_mem
          · exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
              (not_nodup_left_mid B [(a, b), (b, c)] A R (not_nodup_endpoints_chain a b c))
          · apply Submodule.add_mem
            · exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_left_mid B [(b, c), (c, a)] A R (not_nodup_endpoints_chain b c a))
            · exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_left_mid B [(c, a), (a, b)] A R (not_nodup_endpoints_chain c a b))
      · rcases ht with ⟨a, rfl⟩ | ⟨e, rfl⟩ | ⟨a, b, rfl⟩ | ⟨e, f, rfl⟩ |
          ⟨a, b, c, _, _, _, rfl⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_right_mid L B [(a, a)] A (not_nodup_endpoints_loop a))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
          exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
            (not_nodup_right_mid L B [e, e] A (not_nodup_endpoints_dup e))
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          change FFree anticommuting m p
              (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L (B ++ [(a, b)] ++ A)) +
            relSign anticommuting • FFree anticommuting m p
              (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L (B ++ [(b, a)] ++ A)) ∈ _
          by_cases hlen : L.length = p + 1 ∧ (B ++ [(a, b)] ++ A).length = m - (p + 1)
          · have hlen' : (B ++ [(b, a)] ++ A).length = m - (p + 1) := by simpa using hlen.2
            rw [FFree_wordPairVector anticommuting m p L _ hlen.1 hlen.2,
              FFree_wordPairVector anticommuting m p L _ hlen.1 hlen',
              Finset.smul_sum, ← Finset.sum_add_distrib]
            apply Submodule.sum_mem
            intro t _
            rw [smul_comm (relSign anticommuting), ← smul_add]
            apply Submodule.smul_mem
            simpa [List.append_assoc] using
              wordPairVector_mem_right_flip anticommuting (p := p) (q := m - p)
                (L.eraseIdx t.val) (L[t.val]'(by omega) :: B) A a b
          · have hlen' : ¬ (L.length = p + 1 ∧ (B ++ [(b, a)] ++ A).length = m - (p + 1)) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add, map_smul]
          have hcoef : (if anticommuting then (1 : ℚ) else -1) = -relSign anticommuting := by
            cases anticommuting <;> norm_num [relSign]
          rw [hcoef]
          by_cases hlen : L.length = p + 1 ∧ (B ++ [e, f] ++ A).length = m - (p + 1)
          · have hlen' : (B ++ [f, e] ++ A).length = m - (p + 1) := by simpa using hlen.2
            rw [FFree_wordPairVector anticommuting m p L _ hlen.1 hlen.2,
              FFree_wordPairVector anticommuting m p L _ hlen.1 hlen',
              Finset.smul_sum, ← Finset.sum_add_distrib]
            apply Submodule.sum_mem
            intro t _
            rw [smul_comm (-relSign anticommuting), ← smul_add]
            apply Submodule.smul_mem
            simpa [List.append_assoc] using
              wordPairVector_mem_right_swap anticommuting (p := p) (q := m - p)
                (L.eraseIdx t.val) (L[t.val]'(by omega) :: B) A e f
          · have hlen' : ¬ (L.length = p + 1 ∧ (B ++ [f, e] ++ A).length = m - (p + 1)) := by
              simpa using hlen
            unfold wordPairVector
            rw [dif_neg hlen, dif_neg hlen', map_zero, smul_zero, add_zero]
            exact Submodule.zero_mem _
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            one_smul, map_add]
          apply Submodule.add_mem
          · exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
              (not_nodup_right_mid L B [(a, b), (b, c)] A (not_nodup_endpoints_chain a b c))
          · apply Submodule.add_mem
            · exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_right_mid L B [(b, c), (c, a)] A (not_nodup_endpoints_chain b c a))
            · exact FFree_wordPairVector_mem_of_not_nodup anticommuting hp _ _
                (not_nodup_right_mid L B [(c, a), (a, b)] A (not_nodup_endpoints_chain c a b))
    exact hle ⟨v, hv, rfl⟩
  · rw [FFree_eq_zero_of_ge anticommuting (by omega)]
    exact Submodule.zero_mem _

private noncomputable def EOp (anticommuting : Bool) (m p : ℕ) :
    FIHomology anticommuting (2 * m) p (m - p) →ₗ[ℚ]
    FIHomology anticommuting (2 * m) (p + 1) (m - (p + 1)) :=
  Submodule.mapQ
    (relationSpace anticommuting (2 * m) p (m - p))
    (relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1)))
    (EFree anticommuting m p)
    (fun _ hv => EFree_mem_relationSpace anticommuting m p hv)

private noncomputable def FOp (anticommuting : Bool) (m p : ℕ) :
    FIHomology anticommuting (2 * m) (p + 1) (m - (p + 1)) →ₗ[ℚ]
    FIHomology anticommuting (2 * m) p (m - p) :=
  Submodule.mapQ
    (relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1)))
    (relationSpace anticommuting (2 * m) p (m - p))
    (FFree anticommuting m p)
    (fun _ hv => FFree_mem_relationSpace anticommuting m p hv)

private lemma EOp_mkQ (anticommuting : Bool) (m p : ℕ)
    (v : FreeSpace (2 * m) p (m - p)) :
    EOp anticommuting m p ((relationSpace anticommuting (2 * m) p (m - p)).mkQ v) =
      (relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))).mkQ
        (EFree anticommuting m p v) := rfl

private lemma FOp_mkQ (anticommuting : Bool) (m p : ℕ)
    (v : FreeSpace (2 * m) (p + 1) (m - (p + 1))) :
    FOp anticommuting m p ((relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))).mkQ v) =
      (relationSpace anticommuting (2 * m) p (m - p)).mkQ
        (FFree anticommuting m p v) := rfl

private lemma EOp_comm_permuteH (anticommuting : Bool) (m p : ℕ)
    (τ : Equiv.Perm (Fin (2 * m))) (x : FIHomology anticommuting (2 * m) p (m - p)) :
    EOp anticommuting m p (permuteH anticommuting τ x) =
      permuteH anticommuting τ (EOp anticommuting m p x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change EOp anticommuting m p
      (permuteH anticommuting τ ((relationSpace anticommuting (2 * m) p (m - p)).mkQ v)) =
    permuteH anticommuting τ
      (EOp anticommuting m p ((relationSpace anticommuting (2 * m) p (m - p)).mkQ v))
  rw [permuteH_mkQ, EOp_mkQ, EOp_mkQ, permuteH_mkQ, EFree_comm_permuteFree]

private lemma comm_zero (anticommuting : Bool) (m : ℕ)
    (x : FIHomology anticommuting (2 * m) 0 (m - 0)) :
    FOp anticommuting m 0 (EOp anticommuting m 0 x) = (m : ℚ) • x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change FOp anticommuting m 0
      (EOp anticommuting m 0 ((relationSpace anticommuting (2 * m) 0 (m - 0)).mkQ v)) =
    (m : ℚ) • (relationSpace anticommuting (2 * m) 0 (m - 0)).mkQ v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, smul_add]
    rw [hf, hg]
  | single w c =>
    have h1 : Finsupp.single w c = c • wordPairVector (2 * m) 0 (m - 0) w.val.1 w.val.2 := by
      unfold wordPairVector
      rw [dif_pos w.property, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, smul_comm (m : ℚ) c]
    congr 1
    rcases w with ⟨⟨L, R⟩, hL, hR⟩
    dsimp only at hL hR
    have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hLnil
    rw [EOp_mkQ, FOp_mkQ, EFree_wordPairVector anticommuting m 0 [] R rfl hR,
      map_sum, map_sum]
    have hterm : ∀ r : Fin (m - 0),
        (relationSpace anticommuting (2 * m) 0 (m - 0)).mkQ
          (FFree anticommuting m 0
            (relSign anticommuting ^ r.val •
              wordPairVector (2 * m) (0 + 1) (m - (0 + 1))
                ([] ++ [R[r.val]'(by omega)]) (R.eraseIdx r.val))) =
        (relationSpace anticommuting (2 * m) 0 (m - 0)).mkQ
          (wordPairVector (2 * m) 0 (m - 0) [] R) := by
      intro r
      have hR' : (R.eraseIdx r.val).length = m - (0 + 1) := by
        rw [List.length_eraseIdx_of_lt (by omega)]
        omega
      rw [map_smul, List.nil_append,
        FFree_wordPairVector anticommuting m 0 [R[r.val]'(by omega)] (R.eraseIdx r.val) rfl hR',
        Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_smul,
        List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero, map_smul]
      rw [mkQ_right_cons_eraseIdx anticommuting [] R (r := r.val) (by omega), smul_smul,
        relSign_pow_mul_self, one_smul]
    rw [Finset.sum_congr rfl fun r _ => hterm r]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_zero,
      ← Nat.cast_smul_eq_nsmul ℚ]

private lemma comm_succ (anticommuting : Bool) (m p : ℕ) (hpm : p + 1 ≤ m)
    (x : FIHomology anticommuting (2 * m) (p + 1) (m - (p + 1))) :
    FOp anticommuting m (p + 1) (EOp anticommuting m (p + 1) x) -
      EOp anticommuting m p (FOp anticommuting m p x) =
    ((m : ℚ) - 2 * ((p + 1 : ℕ) : ℚ)) • x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change FOp anticommuting m (p + 1)
      (EOp anticommuting m (p + 1)
        ((relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))).mkQ v)) -
    EOp anticommuting m p
      (FOp anticommuting m p
        ((relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))).mkQ v)) =
    ((m : ℚ) - 2 * ((p + 1 : ℕ) : ℚ)) •
      (relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))).mkQ v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, smul_add]
    rw [add_sub_add_comm, hf, hg]
  | single w c =>
    have h1 : Finsupp.single w c =
        c • wordPairVector (2 * m) (p + 1) (m - (p + 1)) w.val.1 w.val.2 := by
      unfold wordPairVector
      rw [dif_pos w.property, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    simp only [map_smul, ← smul_sub]
    rw [smul_comm ((m : ℚ) - 2 * ((p + 1 : ℕ) : ℚ)) c]
    congr 1
    rcases w with ⟨⟨L, R⟩, hL, hR⟩
    dsimp only at hL hR
    let Q := relationSpace anticommuting (2 * m) (p + 1) (m - (p + 1))
    have hFE : Q.mkQ (FFree anticommuting m (p + 1)
          (EFree anticommuting m (p + 1)
            (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R))) =
        (∑ r : Fin (m - (p + 1)), ∑ t : Fin (p + 1),
          (relSign anticommuting ^ r.val * relSign anticommuting ^ (p + 1 - t.val)) •
            Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1))
              (L.eraseIdx t.val ++ [R[r.val]'(by omega)])
              (L[t.val]'(by omega) :: R.eraseIdx r.val))) +
        ((m - (p + 1) : ℕ) : ℚ) • Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) := by
      rw [EFree_wordPairVector anticommuting m (p + 1) L R hL hR, map_sum, map_sum]
      have hterm : ∀ r : Fin (m - (p + 1)),
          Q.mkQ (FFree anticommuting m (p + 1)
            (relSign anticommuting ^ r.val •
              wordPairVector (2 * m) (p + 1 + 1) (m - (p + 1 + 1))
                (L ++ [R[r.val]'(by omega)]) (R.eraseIdx r.val))) =
          (∑ t : Fin (p + 1),
            (relSign anticommuting ^ r.val * relSign anticommuting ^ (p + 1 - t.val)) •
              Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1))
                (L.eraseIdx t.val ++ [R[r.val]'(by omega)])
                (L[t.val]'(by omega) :: R.eraseIdx r.val))) +
          Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) := by
        intro r
        have hL' : (L ++ [R[r.val]'(by omega)]).length = p + 1 + 1 := by simp [hL]
        have hR' : (R.eraseIdx r.val).length = m - (p + 1 + 1) := by
          rw [List.length_eraseIdx_of_lt (by omega)]
          omega
        rw [map_smul, FFree_wordPairVector anticommuting m (p + 1) _ _ hL' hR',
          map_smul, map_sum, Fin.sum_univ_castSucc, smul_add, Finset.smul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          have hlt : t.val < L.length := by omega
          have her : (L ++ [R[r.val]'(by omega)]).eraseIdx t.val =
              L.eraseIdx t.val ++ [R[r.val]'(by omega)] :=
            eraseIdx_append_of_lt L [R[r.val]'(by omega)] hlt
          have hget : (L ++ [R[r.val]'(by omega)])[t.val]'(by omega) = L[t.val]'hlt :=
            List.getElem_append_left hlt
          simp only [Fin.val_castSucc, her, hget, map_smul, smul_smul]
        · have her : (L ++ [R[r.val]'(by omega)]).eraseIdx (p + 1) = L := by
            have := eraseIdx_append_cons_self L [] (R[r.val]'(by omega))
            simpa [hL] using this
          have hget : (L ++ [R[r.val]'(by omega)])[p + 1]'(by omega) = R[r.val]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            simp [hL]
          simp only [Fin.val_last, Nat.sub_self, pow_zero, one_smul, her, hget]
          rw [mkQ_right_cons_eraseIdx anticommuting L R (by omega), smul_smul,
            relSign_pow_mul_self, one_smul]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]
    have hEF : Q.mkQ (EFree anticommuting m p
          (FFree anticommuting m p
            (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R))) =
        ((p + 1 : ℕ) : ℚ) • Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) +
        (∑ t : Fin (p + 1), ∑ r : Fin (m - (p + 1)),
          (relSign anticommuting ^ r.val * relSign anticommuting ^ (p + 1 - t.val)) •
            Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1))
              (L.eraseIdx t.val ++ [R[r.val]'(by omega)])
              (L[t.val]'(by omega) :: R.eraseIdx r.val))) := by
      rw [FFree_wordPairVector anticommuting m p L R hL hR, map_sum, map_sum]
      have hterm : ∀ t : Fin (p + 1),
          Q.mkQ (EFree anticommuting m p
            (relSign anticommuting ^ (p - t.val) •
              wordPairVector (2 * m) p (m - p)
                (L.eraseIdx t.val) (L[t.val]'(by omega) :: R))) =
          Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R) +
          (∑ r : Fin (m - (p + 1)),
            (relSign anticommuting ^ r.val * relSign anticommuting ^ (p + 1 - t.val)) •
              Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1))
                (L.eraseIdx t.val ++ [R[r.val]'(by omega)])
                (L[t.val]'(by omega) :: R.eraseIdx r.val))) := by
        intro t
        have hL' : (L.eraseIdx t.val).length = p := by
          rw [List.length_eraseIdx_of_lt (by omega)]
          omega
        have hR' : (L[t.val]'(by omega) :: R).length = m - p := by
          simp only [List.length_cons, hR]
          omega
        rw [map_smul, EFree_wordPairVector anticommuting m p _ _ hL' hR',
          map_smul, map_sum]
        let eFin : Fin ((m - (p + 1)) + 1) ≃ Fin (m - p) := finCongr (by omega)
        rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
        congr 1
        · have he0 : (eFin 0).val = 0 := rfl
          simp only [he0, pow_zero, one_smul, List.getElem_cons_zero, List.eraseIdx_zero,
            List.tail_cons]
          have hbub := mkQ_left_eraseIdx_append anticommuting (p := p + 1) (q := m - (p + 1))
            L R (t := t.val) (by omega)
          have hsub : L.length - 1 - t.val = p - t.val := by omega
          rw [hsub] at hbub
          rw [hbub, smul_smul, relSign_pow_mul_self, one_smul]
        · apply Finset.sum_congr rfl
          intro r _
          have hes : (eFin r.succ).val = r.val + 1 := rfl
          simp only [hes, List.getElem_cons_succ, List.eraseIdx_cons_succ, map_smul, smul_smul]
          congr 1
          rw [← pow_add, ← pow_add]
          congr 1
          omega
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [EOp_mkQ, FOp_mkQ, FOp_mkQ, EOp_mkQ, hFE, hEF]
    rw [Finset.sum_comm]
    set S := ∑ t : Fin (p + 1), ∑ r : Fin (m - (p + 1)),
      (relSign anticommuting ^ r.val * relSign anticommuting ^ (p + 1 - t.val)) •
        Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1))
          (L.eraseIdx t.val ++ [R[r.val]'(by omega)])
          (L[t.val]'(by omega) :: R.eraseIdx r.val))
    set x0 := Q.mkQ (wordPairVector (2 * m) (p + 1) (m - (p + 1)) L R)
    have hdiff : S + ((m - (p + 1) : ℕ) : ℚ) • x0 - (((p + 1 : ℕ) : ℚ) • x0 + S) =
        (((m - (p + 1) : ℕ) : ℚ) - ((p + 1 : ℕ) : ℚ)) • x0 := by
      rw [sub_smul]
      abel
    rw [hdiff]
    congr 1
    rw [Nat.cast_sub hpm]
    ring

private abbrev TotalH (anticommuting : Bool) (m : ℕ) :=
  ∀ p : ℕ, FIHomology anticommuting (2 * m) p (m - p)

private noncomputable def ETot (anticommuting : Bool) (m : ℕ) :
    Module.End ℚ (TotalH anticommuting m) where
  toFun v
    | 0 => 0
    | p + 1 => EOp anticommuting m p (v p)
  map_add' u v := by
    funext p
    cases p with
    | zero => simp
    | succ p' => simp
  map_smul' c v := by
    funext p
    cases p with
    | zero => simp
    | succ p' => simp

private noncomputable def FTot (anticommuting : Bool) (m : ℕ) :
    Module.End ℚ (TotalH anticommuting m) where
  toFun v p := FOp anticommuting m p (v (p + 1))
  map_add' u v := by
    funext p
    simp
  map_smul' c v := by
    funext p
    simp

private noncomputable def permuteTot (anticommuting : Bool) (m : ℕ)
    (τ : Equiv.Perm (Fin (2 * m))) :
    Module.End ℚ (TotalH anticommuting m) where
  toFun v p := permuteH anticommuting τ (v p)
  map_add' u v := by
    funext p
    simp
  map_smul' c v := by
    funext p
    simp

private noncomputable def singleH (anticommuting : Bool) (m p : ℕ) :
    FIHomology anticommuting (2 * m) p (m - p) →ₗ[ℚ] TotalH anticommuting m where
  toFun x q := if h : q = p then h ▸ x else 0
  map_add' x y := by
    funext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  map_smul' c x := by
    funext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]

private noncomputable def projH (anticommuting : Bool) (m p : ℕ) :
    TotalH anticommuting m →ₗ[ℚ] FIHomology anticommuting (2 * m) p (m - p) where
  toFun v := v p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def IsHomog {anticommuting : Bool} {m : ℕ} (p : ℕ)
    (v : TotalH anticommuting m) : Prop :=
  ∀ q : ℕ, q ≠ p → v q = 0

private lemma isHomog_singleH (anticommuting : Bool) (m p : ℕ)
    (x : FIHomology anticommuting (2 * m) p (m - p)) :
    IsHomog p (singleH anticommuting m p x) := by
  intro q hq
  simp [singleH, hq]

private lemma isHomog_ETot {anticommuting : Bool} {m p : ℕ}
    {v : TotalH anticommuting m} (hv : IsHomog p v) :
    IsHomog (p + 1) (ETot anticommuting m v) := by
  intro q hq
  cases q with
  | zero => rfl
  | succ q' =>
    have hne : q' ≠ p := fun h => hq (by omega)
    change EOp anticommuting m q' (v q') = 0
    rw [hv q' hne, map_zero]

private lemma ETot_pow_zero {anticommuting : Bool} {m : ℕ} (v : TotalH anticommuting m) :
    (ETot anticommuting m ^ 0) v = v := rfl

private lemma ETot_pow_succ {anticommuting : Bool} {m : ℕ} (t : ℕ)
    (v : TotalH anticommuting m) :
    (ETot anticommuting m ^ (t + 1)) v = ETot anticommuting m ((ETot anticommuting m ^ t) v) := by
  rw [pow_succ']
  rfl

private lemma isHomog_ETot_pow {anticommuting : Bool} {m p : ℕ} (t : ℕ)
    {v : TotalH anticommuting m} (hv : IsHomog p v) :
    IsHomog (p + t) ((ETot anticommuting m ^ t) v) := by
  induction t with
  | zero => simpa [ETot_pow_zero] using hv
  | succ t ih =>
    rw [ETot_pow_succ]
    simpa [Nat.add_assoc] using isHomog_ETot ih

private lemma FTot_eq_zero_of_isHomog_zero {anticommuting : Bool} {m : ℕ}
    {v : TotalH anticommuting m} (hv : IsHomog 0 v) :
    FTot anticommuting m v = 0 := by
  funext q
  change FOp anticommuting m q (v (q + 1)) = 0
  rw [hv (q + 1) (Nat.succ_ne_zero q), map_zero]

private lemma isHomog_FTot_succ {anticommuting : Bool} {m p : ℕ}
    {v : TotalH anticommuting m} (hv : IsHomog (p + 1) v) :
    IsHomog p (FTot anticommuting m v) := by
  intro q hq
  change FOp anticommuting m q (v (q + 1)) = 0
  rw [hv (q + 1) (by omega), map_zero]

private lemma comm_tot_one {anticommuting : Bool} {m p : ℕ}
    {v : TotalH anticommuting m} (hv : IsHomog p v) (hpm : p ≤ m) :
    FTot anticommuting m (ETot anticommuting m v) -
      ETot anticommuting m (FTot anticommuting m v) =
    ((m : ℚ) - 2 * (p : ℚ)) • v := by
  funext q
  by_cases hqp : q = p
  · subst hqp
    cases q with
    | zero =>
      change FOp anticommuting m 0 (EOp anticommuting m 0 (v 0)) - 0 =
        ((m : ℚ) - 2 * ((0 : ℕ) : ℚ)) • v 0
      rw [sub_zero, comm_zero]
      simp
    | succ q' =>
      change FOp anticommuting m (q' + 1) (EOp anticommuting m (q' + 1) (v (q' + 1))) -
        EOp anticommuting m q' (FOp anticommuting m q' (v (q' + 1))) =
        ((m : ℚ) - 2 * ((q' + 1 : ℕ) : ℚ)) • v (q' + 1)
      exact comm_succ anticommuting m q' hpm (v (q' + 1))
  · have hvq : v q = 0 := hv q hqp
    cases q with
    | zero =>
      change FOp anticommuting m 0 (EOp anticommuting m 0 (v 0)) - 0 =
        ((m : ℚ) - 2 * (p : ℚ)) • v 0
      rw [hvq, map_zero, map_zero, sub_zero, smul_zero]
    | succ q' =>
      change FOp anticommuting m (q' + 1) (EOp anticommuting m (q' + 1) (v (q' + 1))) -
        EOp anticommuting m q' (FOp anticommuting m q' (v (q' + 1))) =
        ((m : ℚ) - 2 * (p : ℚ)) • v (q' + 1)
      rw [hvq, map_zero, map_zero, map_zero, map_zero, sub_zero, smul_zero]

private lemma comm_tot_pow {anticommuting : Bool} {m p : ℕ}
    {v : TotalH anticommuting m} (hv : IsHomog p v) :
    ∀ t : ℕ, p + t ≤ m →
      FTot anticommuting m ((ETot anticommuting m ^ (t + 1)) v) -
        (ETot anticommuting m ^ (t + 1)) (FTot anticommuting m v) =
      (((t + 1 : ℕ) : ℚ) * ((m : ℚ) - 2 * (p : ℚ) - (t : ℚ))) •
        (ETot anticommuting m ^ t) v
  | 0, hpm => by
    simp only [ETot_pow_succ, ETot_pow_zero, Nat.cast_zero, sub_zero, Nat.zero_add,
      Nat.cast_one, one_mul]
    exact comm_tot_one hv (by omega)
  | t + 1, hpm => by
    have ih := comm_tot_pow hv t (by omega)
    let w := (ETot anticommuting m ^ (t + 1)) v
    have hw : IsHomog (p + (t + 1)) w := isHomog_ETot_pow (t + 1) hv
    have hstep := comm_tot_one hw hpm
    have hF_w : FTot anticommuting m w =
        (ETot anticommuting m ^ (t + 1)) (FTot anticommuting m v) +
          (((t + 1 : ℕ) : ℚ) * ((m : ℚ) - 2 * (p : ℚ) - (t : ℚ))) •
            (ETot anticommuting m ^ t) v := eq_add_of_sub_eq' ih
    have h1 : FTot anticommuting m (ETot anticommuting m w) =
        ETot anticommuting m (FTot anticommuting m w) +
          ((m : ℚ) - 2 * ((p + (t + 1) : ℕ) : ℚ)) • w := eq_add_of_sub_eq' hstep
    rw [ETot_pow_succ (t + 1) v, show (ETot anticommuting m ^ (t + 1)) v = w from rfl, h1, hF_w,
      map_add, map_smul, ← ETot_pow_succ (t + 1) (FTot anticommuting m v),
      ← ETot_pow_succ t v, show (ETot anticommuting m ^ (t + 1)) v = w from rfl,
      add_assoc, add_sub_cancel_left]
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, ← add_smul]
    congr 1
    push_cast
    ring

private lemma ETot_pow_injective_on_homog {anticommuting : Bool} {m : ℕ} :
    ∀ (p t : ℕ), 2 * p + t ≤ m →
      ∀ v : TotalH anticommuting m, IsHomog p v →
        (ETot anticommuting m ^ t) v = 0 → v = 0 := by
  intro p
  induction p with
  | zero =>
    intro t
    induction t with
    | zero =>
      intro _ v _ hv0
      simpa [ETot_pow_zero] using hv0
    | succ t ih =>
      intro hle v hv hEt
      have hcomm := comm_tot_pow hv t (by omega)
      have hFv : FTot anticommuting m v = 0 := FTot_eq_zero_of_isHomog_zero hv
      rw [hEt, hFv, map_zero, map_zero, sub_zero] at hcomm
      have hc_ne : (((t + 1 : ℕ) : ℚ) * ((m : ℚ) - 2 * ((0 : ℕ) : ℚ) - (t : ℚ))) ≠ 0 := by
        have h1 : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by positivity
        have h2 : (0 : ℚ) < (m : ℚ) - 2 * ((0 : ℕ) : ℚ) - (t : ℚ) := by
          have : (t : ℚ) < (m : ℚ) := by exact_mod_cast (show t < m by omega)
          push_cast
          linarith
        exact mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
      have hEt' : (ETot anticommuting m ^ t) v = 0 :=
        (smul_eq_zero.mp hcomm.symm).resolve_left hc_ne
      exact ih (by omega) v hv hEt'
  | succ p ihp =>
    intro t
    induction t with
    | zero =>
      intro _ v _ hv0
      simpa [ETot_pow_zero] using hv0
    | succ t iht =>
      intro hle v hv hEt
      have hcomm := comm_tot_pow hv t (by omega)
      rw [hEt, map_zero, zero_sub] at hcomm
      have hE_eq : (ETot anticommuting m ^ (t + 1)) (FTot anticommuting m v) =
          -((((t + 1 : ℕ) : ℚ) * ((m : ℚ) - 2 * ((p + 1 : ℕ) : ℚ) - (t : ℚ))) •
            (ETot anticommuting m ^ t) v) :=
        neg_eq_iff_eq_neg.mp hcomm
      have hE_F : (ETot anticommuting m ^ (t + 2)) (FTot anticommuting m v) = 0 := by
        rw [ETot_pow_succ (t + 1), hE_eq, map_neg, map_smul, ← ETot_pow_succ t, hEt,
          smul_zero, neg_zero]
      have hFv : FTot anticommuting m v = 0 :=
        ihp (t + 2) (by omega) (FTot anticommuting m v) (isHomog_FTot_succ hv) hE_F
      rw [hFv, map_zero, neg_zero] at hcomm
      have hc_ne : (((t + 1 : ℕ) : ℚ) * ((m : ℚ) - 2 * ((p + 1 : ℕ) : ℚ) - (t : ℚ))) ≠ 0 := by
        have h1 : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by positivity
        have h2 : (0 : ℚ) < (m : ℚ) - 2 * ((p + 1 : ℕ) : ℚ) - (t : ℚ) := by
          have : (2 * (p + 1) + t : ℚ) < (m : ℚ) := by
            exact_mod_cast (show 2 * (p + 1) + t < m by omega)
          push_cast at this ⊢
          linarith
        exact mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
      have hEt' : (ETot anticommuting m ^ t) v = 0 :=
        (smul_eq_zero.mp hcomm.symm).resolve_left hc_ne
      exact iht (by omega) v hv hEt'

private lemma ETot_comm_permuteTot (anticommuting : Bool) (m : ℕ)
    (τ : Equiv.Perm (Fin (2 * m))) (v : TotalH anticommuting m) :
    ETot anticommuting m (permuteTot anticommuting m τ v) =
      permuteTot anticommuting m τ (ETot anticommuting m v) := by
  funext q
  cases q with
  | zero =>
    change (0 : FIHomology anticommuting (2 * m) 0 (m - 0)) = permuteH anticommuting τ 0
    simp
  | succ q' =>
    exact EOp_comm_permuteH anticommuting m q' τ (v q')

private lemma ETot_pow_comm_permuteTot (anticommuting : Bool) (m : ℕ)
    (τ : Equiv.Perm (Fin (2 * m))) :
    ∀ (t : ℕ) (v : TotalH anticommuting m),
      (ETot anticommuting m ^ t) (permuteTot anticommuting m τ v) =
        permuteTot anticommuting m τ ((ETot anticommuting m ^ t) v)
  | 0, _ => rfl
  | t + 1, v => by
    rw [ETot_pow_succ, ETot_pow_comm_permuteTot anticommuting m τ t v,
      ETot_comm_permuteTot, ← ETot_pow_succ]

private lemma hasEquivariantInjection_top_aux (anticommuting : Bool) (m i j : ℕ)
    (hij : i ≤ j) (h2m : i + j ≤ m) :
    HasEquivariantInjection anticommuting (2 * m) i j (m - j) (m - i) := by
  let t := j - i
  let f : FIHomology anticommuting (2 * m) i (m - i) →ₗ[ℚ]
      FIHomology anticommuting (2 * m) j (m - j) :=
    (projH anticommuting m j).comp
      ((ETot anticommuting m ^ t).comp (singleH anticommuting m i))
  refine ⟨f, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hhom_in : IsHomog i (singleH anticommuting m i x) :=
      isHomog_singleH anticommuting m i x
    have hhom_out : IsHomog j ((ETot anticommuting m ^ t) (singleH anticommuting m i x)) := by
      have h := isHomog_ETot_pow t hhom_in
      rwa [show i + t = j by omega] at h
    have hzero : (ETot anticommuting m ^ t) (singleH anticommuting m i x) = 0 := by
      funext q
      by_cases hqj : q = j
      · subst hqj; exact hx
      · exact hhom_out q hqj
    have hsingle : singleH anticommuting m i x = 0 :=
      ETot_pow_injective_on_homog i t (by omega) _ hhom_in hzero
    have hval := congrFun hsingle i
    simpa [singleH] using hval
  · intro τ v w hvw
    have hf_comm : ∀ x : FIHomology anticommuting (2 * m) i (m - i),
        f (permuteH anticommuting τ x) = permuteH anticommuting τ (f x) := by
      intro x
      have hsingle_comm : singleH anticommuting m i (permuteH anticommuting τ x) =
          permuteTot anticommuting m τ (singleH anticommuting m i x) := by
        funext q
        by_cases hqi : q = i
        · subst hqi; simp [singleH, permuteTot]
        · simp [singleH, permuteTot, hqi]
      change ((ETot anticommuting m ^ t) (singleH anticommuting m i (permuteH anticommuting τ x))) j =
        permuteH anticommuting τ (((ETot anticommuting m ^ t) (singleH anticommuting m i x)) j)
      rw [hsingle_comm, ETot_pow_comm_permuteTot]
      rfl
    rw [← permuteH_mkQ, hf_comm, hvw, permuteH_mkQ]

private lemma hasEquivariantInjection_top (anticommuting : Bool) {i j k l : ℕ}
    (hij : i < j) (hjk : j ≤ k) (hsum : i + l = j + k) :
    HasEquivariantInjection anticommuting (2 * (i + l)) i j k l := by
  obtain ⟨m, hm, hl, hk⟩ : ∃ m : ℕ, m = i + l ∧ l = m - i ∧ k = m - j :=
    ⟨i + l, rfl, by omega, by omega⟩
  rw [← hm, hl, hk]
  exact hasEquivariantInjection_top_aux anticommuting m i j (by omega) (by omega)

end

theorem OMA.solution : OMA.R_arxiv_2602_21578_R1.H1 := by
  intro i j k l hi hij hjk hkl hsum n hn
  have hl1 : 1 ≤ l := by omega
  rcases hn with hle | hge
  · exact ⟨hasEquivariantInjection_of_relationSpace_eq_top true
        (relationSpace_eq_top_of_le true hl1 hle),
      hasEquivariantInjection_of_relationSpace_eq_top false
        (relationSpace_eq_top_of_le false hl1 hle)⟩
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact ⟨hasEquivariantInjection_top true hij hjk hsum,
        hasEquivariantInjection_top false hij hjk hsum⟩
    · exact ⟨hasEquivariantInjection_of_relationSpace_eq_top true
          (relationSpace_eq_top_of_gt true hgt),
        hasEquivariantInjection_of_relationSpace_eq_top false
          (relationSpace_eq_top_of_gt false hgt)⟩
