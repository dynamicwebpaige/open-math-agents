import OMAStatements.S_arxiv_2609_39917

-- Credit: @dynamicwebpaige

/-!
# Reduction of Leake and Mohammadi Yekta Question 1.6 (arXiv:2609.39917)

Unconditionally discharges the zero-rank case `rank M = 0` (`M = 0`), proves the rank upper bound
`rank M ≤ n`, and splits the remaining `1 ≤ rank M` unimodular matrices into:
* `H1`: all rank-1 unimodular matrices and all full-column-rank (`rank M = n`) unimodular matrices.
* `H2`: all higher-rank nontrivial-fiber unimodular matrices (`2 ≤ rank M ∧ rank M < n`).
-/

open scoped BigOperators ENNReal

namespace OMA.R_arxiv_2609_39917_R1

private def IsUnimodular {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  let r := (M.map fun x : ℤ => (x : ℚ)).rank
  ∀ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
    (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)

private noncomputable def fiberCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (a : Fin m → ℤ) : ℝ≥0∞ :=
  ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal

private noncomputable def weightedProduct {m : ℕ} (count : (Fin m → ℤ) → ℝ≥0∞)
    (weight : (Fin m → ℤ) → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ a, 0 < weight a ∧ count a = 0 then 0
    else ⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow (count a) (weight a)

private lemma rank_map_rat_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    (M.map fun x : ℤ => (x : ℚ)).rank ≤ n := by
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  have hle : Mq.rank ≤ Module.finrank ℚ (Fin n → ℚ) :=
    LinearMap.finrank_range_le Mq.mulVecLin
  simpa [Mq, Module.finrank_fin_fun] using hle

private lemma eq_zero_of_rank_map_rat_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = 0) : M = 0 := by
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  have hbot : LinearMap.range Mq.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hr
  ext i j
  have hmem : Mq.mulVec (Pi.single j (1 : ℚ)) ∈ LinearMap.range Mq.mulVecLin :=
    ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hij : Mq i j = 0 := by
    have h := congrFun hmem i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hij' : (M i j : ℚ) = 0 := by
    simpa [Mq] using hij
  exact Int.cast_eq_zero.mp hij'

private lemma fiberCount_zero_of_ne_zero {m n : ℕ} {a : Fin m → ℤ} (ha : a ≠ 0) :
    fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) a = 0 := by
  have hempty :
      ({y : Fin n → ℕ | (0 : Matrix (Fin m) (Fin n) ℤ).mulVec (fun j => (y j : ℤ)) = a} :
        Set (Fin n → ℕ)) = ∅ := by
    ext y
    simp [ha.symm]
  rw [fiberCount, hempty]
  simp

private lemma one_le_fiberCount_zero_zero (m n : ℕ) :
    (1 : ℝ≥0∞) ≤ fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) 0 := by
  have hne :
      ({y : Fin n → ℕ | (0 : Matrix (Fin m) (Fin n) ℤ).mulVec (fun j => (y j : ℤ)) = 0} :
        Set (Fin n → ℕ)).Nonempty :=
    ⟨fun _ => 0, by simp⟩
  have h1 :
      (1 : ℕ∞) ≤
        ({y : Fin n → ℕ | (0 : Matrix (Fin m) (Fin n) ℤ).mulVec (fun j => (y j : ℤ)) = 0} :
          Set (Fin n → ℕ)).encard :=
    Set.one_le_encard_iff_nonempty.mpr hne
  simpa [fiberCount] using (ENat.toENNReal_le.mpr h1)

private lemma case_rank_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = 0)
    (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ)
    (hw_nonneg : ∀ a, 0 ≤ weight a) (hw_sum : HasSum weight 1)
    (hb_sum : ∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) :
    weightedProduct (fiberCount M) weight ≤ fiberCount M b := by
  obtain rfl : M = 0 := eq_zero_of_rank_map_rat_eq_zero M hr
  classical
  by_cases hzero : ∃ a, 0 < weight a ∧ fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) a = 0
  · simp [weightedProduct, hzero]
  · have hw_eq_zero : ∀ a : Fin m → ℤ, a ≠ 0 → weight a = 0 := by
      intro a ha
      have hfc : fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) a = 0 := fiberCount_zero_of_ne_zero ha
      have hnotpos : ¬ 0 < weight a := fun hpos => hzero ⟨a, hpos, hfc⟩
      exact le_antisymm (not_lt.mp hnotpos) (hw_nonneg a)
    have hw0 : weight 0 = 1 := by
      have hsingle : HasSum weight (weight 0) := hasSum_single (0 : Fin m → ℤ) hw_eq_zero
      exact hsingle.unique hw_sum
    have hb0 : b = 0 := by
      ext i
      have hfun : (fun a : Fin m → ℤ => weight a * (a i : ℝ)) = fun _ => (0 : ℝ) := by
        ext a
        by_cases ha : a = 0
        · subst ha
          simp
        · simp [hw_eq_zero a ha]
      have hbi : HasSum (fun _ : Fin m → ℤ => (0 : ℝ)) (b i : ℝ) := by
        simpa [hfun] using hb_sum i
      have hbi0 : (b i : ℝ) = 0 := hbi.unique hasSum_zero
      exact Int.cast_eq_zero.mp hbi0
    subst hb0
    rw [weightedProduct, if_neg hzero]
    refine iSup_le (fun s => ?_)
    by_cases h0s : (0 : Fin m → ℤ) ∈ s
    · have hprod :
          ∏ a ∈ s, ENNReal.rpow (fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) a) (weight a) =
            ENNReal.rpow (fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) 0) (weight 0) := by
        refine Finset.prod_eq_single (0 : Fin m → ℤ) ?_ ?_
        · intro a _ ha
          rw [hw_eq_zero a ha]
          exact ENNReal.rpow_zero
        · intro hnot
          exact (hnot h0s).elim
      rw [hprod, hw0]
      exact (ENNReal.rpow_one _).le
    · have hprod :
          ∏ a ∈ s, ENNReal.rpow (fiberCount (0 : Matrix (Fin m) (Fin n) ℤ) a) (weight a) = 1 := by
        refine Finset.prod_eq_one (fun a ha => ?_)
        have hne : a ≠ 0 := fun h => h0s (h ▸ ha)
        rw [hw_eq_zero a hne]
        exact ENNReal.rpow_zero
      rw [hprod]
      exact one_le_fiberCount_zero_zero m n

/-- Rank-1 and full-column-rank unimodular matrices across all dimensions `m, n : ℕ`. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ),
    let r := (M.map fun x : ℤ => (x : ℚ)).rank
    (r = 1 ∨ r = n) →
    (∀ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
      (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
    ∀ (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
      (∀ a, 0 ≤ weight a) → HasSum weight 1 →
      (∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
      let count : (Fin m → ℤ) → ℝ≥0∞ := fun a =>
        ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal
      (by
        classical
        exact if ∃ a, 0 < weight a ∧ count a = 0 then 0
          else ⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow (count a) (weight a)) ≤
      count b

/-- Higher-rank unimodular matrices with nontrivial fibers (`2 ≤ rank M ∧ rank M < n`). -/
def H2 : Prop :=
  ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ),
    let r := (M.map fun x : ℤ => (x : ℚ)).rank
    (2 ≤ r ∧ r < n) →
    (∀ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
      (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
    ∀ (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
      (∀ a, 0 ≤ weight a) → HasSum weight 1 →
      (∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
      let count : (Fin m → ℤ) → ℝ≥0∞ := fun a =>
        ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal
      (by
        classical
        exact if ∃ a, 0 < weight a ∧ count a = 0 then 0
          else ⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow (count a) (weight a)) ≤
      count b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_39917.main := by
  intro h1 h2 m n M hunim weight b hw_nonneg hw_sum hb_sum
  set r := (M.map fun x : ℤ => (x : ℚ)).rank
  have hr_le : r ≤ n := rank_map_rat_le M
  by_cases hr0 : r = 0
  · exact case_rank_zero M hr0 weight b hw_nonneg hw_sum hb_sum
  · by_cases hr1 : r = 1 ∨ r = n
    · exact h1 m n M hr1 hunim weight b hw_nonneg hw_sum hb_sum
    · have hr2 : 2 ≤ r ∧ r < n := by omega
      exact h2 m n M hr2 hunim weight b hw_nonneg hw_sum hb_sum

end OMA.R_arxiv_2609_39917_R1
