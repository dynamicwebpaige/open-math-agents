import OMAReductions.R_arxiv_2609_39917_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Leake and Mohammadi Yekta Question 1.6 (arXiv:2609.39917)

Proves `OMA.R_arxiv_2609_39917_R1.H1`, establishing the weighted geometric-mean log-concavity
inequality for every unimodular integer matrix `M : Matrix (Fin m) (Fin n) ℤ` with
`rank M = 1` or `rank M = n`:
* Part A (`rank M = n`): injectivity of `M.mulVec` forces `fiberCount M a ≤ 1` for all `a`
  (hence `weightedProduct ≤ 1`), while extracting an invertible `n × n` unimodular submatrix
  `B` (`B.det ∈ {-1, 1}`) and applying `HasSum` linearity shows `B⁻¹ (b ∘ rows)` is a
  nonnegative integer solution to `M y = b`, giving `1 ≤ fiberCount M b`.
* Part B (`rank M = 1`): unimodularity forces every entry `M i j ∈ {-1, 0, 1}`, and rank 1
  yields a factorization `M i j = c i * v j` with `c i, v j ∈ {-1, 0, 1}` and `c i₀ = 1`.
  - If `v` has both `+1` and `-1`, or has a `0` entry, then the fiber of `b` is infinite
    (`fiberCount M b = ⊤`).
  - If `v` is constant `±1`, stars-and-bars gives `fiberCount M a = (k + d).choose d`, and
    the tangent-line inequality for `Real.log` combined with `HasSum` dominance yields
    `∏ a ∈ s, (fiberCount M a) ^ (weight a) ≤ fiberCount M b` for every finite `s`.
-/

open scoped BigOperators ENNReal Matrix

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

private lemma exists_of_fiberCount_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin m → ℤ} (h : fiberCount M a ≠ 0) :
    ∃ y : Fin n → ℕ, M.mulVec (fun j => (y j : ℤ)) = a := by
  by_contra hne
  have hempty :
      ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin n → ℕ)) = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    exact hne ⟨y, hy⟩
  apply h
  rw [fiberCount, hempty]
  simp

private lemma one_le_fiberCount_of_exists {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin m → ℤ} (h : ∃ y : Fin n → ℕ, M.mulVec (fun j => (y j : ℤ)) = a) :
    (1 : ℝ≥0∞) ≤ fiberCount M a := by
  obtain ⟨y, hy⟩ := h
  have hne :
      ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin n → ℕ)).Nonempty :=
    ⟨y, hy⟩
  have h1 :
      (1 : ℕ∞) ≤
        ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin n → ℕ)).encard :=
    Set.one_le_encard_iff_nonempty.mpr hne
  simpa [fiberCount] using (ENat.toENNReal_le.mpr h1)

private lemma fiberCount_eq_top_of_infinite {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin m → ℤ}
    (hinf : ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin n → ℕ)).Infinite) :
    fiberCount M a = ⊤ := by
  simp [fiberCount, hinf.encard_eq]

private lemma hasSum_nonneg_real {α : Type*} {f : α → ℝ} {s : ℝ}
    (hf : HasSum f s) (hnonneg : ∀ a, 0 ≤ f a) : 0 ≤ s := by
  rw [← hf.tsum_eq]
  exact tsum_nonneg hnonneg

private lemma hasSum_mul_linear_int {m : ℕ} {weight : (Fin m → ℤ) → ℝ} {b : Fin m → ℤ}
    (hb : ∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ))
    {ι : Type*} [Fintype ι] (c : ι → ℤ) (idx : ι → Fin m) :
    HasSum (fun a : Fin m → ℤ => weight a * ((∑ k : ι, c k * a (idx k) : ℤ) : ℝ))
      (((∑ k : ι, c k * b (idx k) : ℤ) : ℝ)) := by
  have h1 : ∀ k : ι,
      HasSum (fun a : Fin m → ℤ => (c k : ℝ) * (weight a * (a (idx k) : ℝ)))
        ((c k : ℝ) * (b (idx k) : ℝ)) :=
    fun k => (hb (idx k)).mul_left (c k : ℝ)
  have h2 :
      HasSum (fun a : Fin m → ℤ => ∑ k : ι, (c k : ℝ) * (weight a * (a (idx k) : ℝ)))
        (∑ k : ι, (c k : ℝ) * (b (idx k) : ℝ)) :=
    hasSum_sum (fun k _ => h1 k)
  convert h2 using 1
  · ext a
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  · push_cast
    rfl

-- ============================================================================
-- Part A: Full column rank (`rank M = n`)
-- ============================================================================

private lemma mulVecLin_rat_injective_of_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = n) :
    Function.Injective (M.map fun x : ℤ => (x : ℚ)).mulVecLin := by
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  have hrn := LinearMap.finrank_range_add_finrank_ker Mq.mulVecLin
  have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by simp
  have hr' : Mq.rank = n := hr
  have hker0 : Module.finrank ℚ (LinearMap.ker Mq.mulVecLin) = 0 := by
    change Mq.rank + Module.finrank ℚ (LinearMap.ker Mq.mulVecLin) =
      Module.finrank ℚ (Fin n → ℚ) at hrn
    rw [hr', hdom] at hrn
    omega
  have hker_bot : LinearMap.ker Mq.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hker_bot

private lemma mulVec_nat_injective_of_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = n) :
    Function.Injective (fun y : Fin n → ℕ => M.mulVec (fun j => (y j : ℤ))) := by
  have hinjQ := mulVecLin_rat_injective_of_rank_eq M hr
  intro y₁ y₂ h
  have hQ :
      (M.map fun x : ℤ => (x : ℚ)).mulVecLin (fun j => (y₁ j : ℚ)) =
        (M.map fun x : ℤ => (x : ℚ)).mulVecLin (fun j => (y₂ j : ℚ)) := by
    ext i
    have hi : (M.mulVec (fun j => (y₁ j : ℤ))) i = (M.mulVec (fun j => (y₂ j : ℤ))) i :=
      congrFun h i
    have hiQ :
        (((M.mulVec (fun j => (y₁ j : ℤ))) i : ℤ) : ℚ) =
          (((M.mulVec (fun j => (y₂ j : ℤ))) i : ℤ) : ℚ) :=
      congrArg (Int.cast : ℤ → ℚ) hi
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hiQ
  have hv := hinjQ hQ
  ext j
  exact Nat.cast_injective (congrFun hv j)

private lemma fiberCount_le_one_of_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = n) (a : Fin m → ℤ) :
    fiberCount M a ≤ 1 := by
  have hinj := mulVec_nat_injective_of_rank_eq M hr
  have hsub :
      ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin n → ℕ)).Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    exact hinj (hy₁.trans hy₂.symm)
  have hle :
      ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin n → ℕ)).encard ≤ 1 :=
    Set.encard_le_one_iff_subsingleton.mpr hsub
  simpa [fiberCount] using (ENat.toENNReal_le.mpr hle)

private lemma det_ne_zero_of_linearIndependent_rows {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (hli : LinearIndependent ℚ (fun k : Fin n => B k)) : B.det ≠ 0 := by
  have hker : LinearMap.ker Bᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ k : Fin n, v k • B k = 0 := by
      ext j
      have hj := congrFun hv j
      simpa [Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct, mul_comm] using hj
    have hv0 := Fintype.linearIndependent_iff.mp hli v hsum
    ext k
    exact hv0 k
  have hinj : Function.Injective Bᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective Bᵀ.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  have hunit : IsUnit Bᵀ := by
    let e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := LinearEquiv.ofBijective Bᵀ.mulVecLin ⟨hinj, hsurj⟩
    refine ⟨⟨Bᵀ, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      refine LinearMap.ext (fun v => ?_)
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        Matrix.toLin'_toMatrix']
      exact e.apply_symm_apply v
    · apply Matrix.toLin'.injective
      refine LinearMap.ext (fun v => ?_)
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        Matrix.toLin'_toMatrix']
      exact e.symm_apply_apply v
  have hdet_unit : IsUnit Bᵀ.det := (Matrix.isUnit_iff_isUnit_det Bᵀ).mp hunit
  rw [Matrix.det_transpose] at hdet_unit
  exact hdet_unit.ne_zero

private lemma exists_rows_det_ne_zero_of_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = n) :
    ∃ rows : Fin n ↪ Fin m, (M.submatrix rows id).det ≠ 0 := by
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  have hrankT : Mqᵀ.rank = n := by
    rw [Matrix.rank_transpose]
    exact hr
  have hrange_eq :
      LinearMap.range Mqᵀ.mulVecLin = Submodule.span ℚ (Set.range (fun i : Fin m => Mq i)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hvec : Mqᵀ.mulVecLin v = ∑ i : Fin m, v i • Mq i := by
        ext j
        simp [Matrix.vecMul, dotProduct]
      rw [hvec]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : ℚ), ?_⟩
      ext j
      simp
  have hspan_top : Submodule.span ℚ (Set.range (fun i : Fin m => Mq i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← hrange_eq, Module.finrank_fin_fun]
    exact hrankT
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℚ (Set.range (fun i : Fin m => Mq i))
  have ht_top : Submodule.span ℚ t = ⊤ := ht_span.trans hspan_top
  let b : Module.Basis t ℚ (Fin n → ℚ) := Module.Basis.mk ht_li (by rw [Subtype.range_coe, ht_top])
  have ht_fin : t.Finite := (Set.finite_range (fun i : Fin m => Mq i)).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have hcard : Fintype.card t = n := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin n, ∃ i : Fin m, Mq i = (e k).1 := fun k => ht_sub (e k).2
  choose rowsFn hrowsFn using hex
  have hrows_inj : Function.Injective rowsFn := by
    intro k₁ k₂ h
    have hval : (e k₁).1 = (e k₂).1 := by rw [← hrowsFn k₁, ← hrowsFn k₂, h]
    exact e.injective (Subtype.ext hval)
  let rows : Fin n ↪ Fin m := ⟨rowsFn, hrows_inj⟩
  refine ⟨rows, ?_⟩
  have hli_sub : LinearIndependent ℚ (fun k : Fin n => (Mq.submatrix rows id) k) := by
    have hcomp : LinearIndependent ℚ (fun k : Fin n => ((e k : t) : Fin n → ℚ)) :=
      ht_li.comp e e.injective
    have heq : (fun k : Fin n => (Mq.submatrix rows id) k) =
        (fun k : Fin n => ((e k : t) : Fin n → ℚ)) := by
      ext k j
      exact congrFun (hrowsFn k) j
    rwa [heq]
  have hdetQ : (Mq.submatrix rows id).det ≠ 0 :=
    det_ne_zero_of_linearIndependent_rows (Mq.submatrix rows id) hli_sub
  intro hdetZ
  apply hdetQ
  have hmap :
      RingHom.mapMatrix (Int.castRingHom ℚ) (M.submatrix rows id) = Mq.submatrix rows id := by
    ext k j
    rfl
  rw [← hmap, ← RingHom.map_det, hdetZ, map_zero]

private lemma case_full_column_rank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = n)
    (hunim : IsUnimodular M)
    (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ)
    (hw_nonneg : ∀ a, 0 ≤ weight a)
    (hb_sum : ∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) :
    weightedProduct (fiberCount M) weight ≤ fiberCount M b := by
  classical
  by_cases hzero : ∃ a, 0 < weight a ∧ fiberCount M a = 0
  · simp [weightedProduct, hzero]
  · have hpos_ex : ∀ a, 0 < weight a → ∃ y : Fin n → ℕ, M.mulVec (fun j => (y j : ℤ)) = a := by
      intro a hpos
      refine exists_of_fiberCount_ne_zero ?_
      intro hfc
      exact hzero ⟨a, hpos, hfc⟩
    have hwp_le_one : weightedProduct (fiberCount M) weight ≤ 1 := by
      rw [weightedProduct, if_neg hzero]
      refine iSup_le (fun s => ?_)
      calc
        ∏ a ∈ s, ENNReal.rpow (fiberCount M a) (weight a)
            ≤ ∏ a ∈ s, (1 : ℝ≥0∞) := by
              refine Finset.prod_le_prod' (fun a _ => ?_)
              change (fiberCount M a) ^ (weight a) ≤ 1
              calc
                (fiberCount M a) ^ (weight a)
                    ≤ (1 : ℝ≥0∞) ^ (weight a) :=
                      ENNReal.rpow_le_rpow (fiberCount_le_one_of_rank_eq M hr a) (hw_nonneg a)
                _ = 1 := ENNReal.one_rpow (weight a)
        _ = 1 := Finset.prod_const_one
    obtain ⟨rows, hdet_ne⟩ := exists_rows_det_ne_zero_of_rank_eq M hr
    let B : Matrix (Fin n) (Fin n) ℤ := M.submatrix rows id
    have hdet_mem : B.det ∈ ({-1, 0, 1} : Set ℤ) := by
      let e : Fin (M.map fun x : ℤ => (x : ℚ)).rank ≃ Fin n := finCongr hr
      have h := hunim (e.toEmbedding.trans rows) e.toEmbedding
      have hsub :
          M.submatrix (e.toEmbedding.trans rows) e.toEmbedding = Matrix.reindex e.symm e.symm B :=
        rfl
      rw [hsub, Matrix.det_reindex_self] at h
      exact h
    have hdet_sq : B.det * B.det = 1 := by
      rcases hdet_mem with h1 | h0 | h1
      · rw [h1]; norm_num
      · exact (hdet_ne h0).elim
      · rw [h1]; norm_num
    let Binv : Matrix (Fin n) (Fin n) ℤ := B.det • B.adjugate
    have hBinv_mul : Binv * B = 1 := by
      simp only [Binv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
    let yb : Fin n → ℤ := Binv.mulVec (fun k => b (rows k))
    have hinv_eq : ∀ a : Fin m → ℤ, 0 < weight a →
        ∀ y : Fin n → ℕ, M.mulVec (fun j => (y j : ℤ)) = a →
          Binv.mulVec (fun k => a (rows k)) = fun j => (y j : ℤ) := by
      intro a _ y hy
      have hBy : B.mulVec (fun j => (y j : ℤ)) = fun k => a (rows k) := by
        ext k
        simpa [B, Matrix.mulVec, dotProduct] using congrFun hy (rows k)
      rw [← hBy, Matrix.mulVec_mulVec, hBinv_mul, Matrix.one_mulVec]
    have hyb_nonneg : ∀ j : Fin n, 0 ≤ yb j := by
      intro j
      have hsum := hasSum_mul_linear_int hb_sum (fun k => Binv j k) rows
      have hnonneg : ∀ a : Fin m → ℤ,
          0 ≤ weight a * ((∑ k : Fin n, Binv j k * a (rows k) : ℤ) : ℝ) := by
        intro a
        by_cases hpos : 0 < weight a
        · obtain ⟨y, hy⟩ := hpos_ex a hpos
          have heq := congrFun (hinv_eq a hpos y hy) j
          have hsum_eq : ∑ k : Fin n, Binv j k * a (rows k) = (y j : ℤ) := by
            simpa [Matrix.mulVec, dotProduct] using heq
          rw [hsum_eq]
          positivity
        · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
          simp [hw0]
      have hR : 0 ≤ (((∑ k : Fin n, Binv j k * b (rows k) : ℤ) : ℝ)) :=
        hasSum_nonneg_real hsum hnonneg
      have hZ : 0 ≤ ∑ k : Fin n, Binv j k * b (rows k) := by exact_mod_cast hR
      simpa [yb, Matrix.mulVec, dotProduct] using hZ
    have hMyb : M.mulVec yb = b := by
      ext i
      have hsum := hasSum_mul_linear_int hb_sum (fun k => (M * Binv) i k) rows
      have hfun_eq :
          (fun a : Fin m → ℤ =>
              weight a * ((∑ k : Fin n, (M * Binv) i k * a (rows k) : ℤ) : ℝ)) =
            (fun a : Fin m → ℤ => weight a * (a i : ℝ)) := by
        ext a
        by_cases hpos : 0 < weight a
        · obtain ⟨y, hy⟩ := hpos_ex a hpos
          have h1 :
              ∑ k : Fin n, (M * Binv) i k * a (rows k) =
                (M.mulVec (Binv.mulVec (fun k => a (rows k)))) i := by
            simpa [Matrix.mulVec, dotProduct] using
              (congrFun (Matrix.mulVec_mulVec (fun k => a (rows k)) M Binv) i).symm
          rw [h1, hinv_eq a hpos y hy, hy]
        · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
          simp [hw0]
      rw [hfun_eq] at hsum
      have hR : (((∑ k : Fin n, (M * Binv) i k * b (rows k) : ℤ) : ℝ)) = (b i : ℝ) :=
        hsum.unique (hb_sum i)
      have hZ : ∑ k : Fin n, (M * Binv) i k * b (rows k) = b i := Int.cast_injective hR
      have h2 :
          ∑ k : Fin n, (M * Binv) i k * b (rows k) = (M.mulVec yb) i := by
        simpa [yb, Matrix.mulVec, dotProduct] using
          (congrFun (Matrix.mulVec_mulVec (fun k => b (rows k)) M Binv) i).symm
      exact h2.symm.trans hZ
    have h1_le : (1 : ℝ≥0∞) ≤ fiberCount M b := by
      refine one_le_fiberCount_of_exists ⟨fun j => (yb j).toNat, ?_⟩
      have hcast : (fun j : Fin n => ((yb j).toNat : ℤ)) = yb := by
        ext j
        exact Int.toNat_of_nonneg (hyb_nonneg j)
      rw [hcast]
      exact hMyb
    exact hwp_le_one.trans h1_le

-- ============================================================================
-- Part B: Rank 1 (`rank M = 1`)
-- ============================================================================

private lemma entry_mem_of_rank_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = 1) (hunim : IsUnimodular M)
    (i : Fin m) (j : Fin n) : M i j ∈ ({-1, 0, 1} : Set ℤ) := by
  let e : Fin (M.map fun x : ℤ => (x : ℚ)).rank ≃ Fin 1 := finCongr hr
  let rows : Fin 1 ↪ Fin m := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  let cols : Fin 1 ↪ Fin n := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
  have h := hunim (e.toEmbedding.trans rows) (e.toEmbedding.trans cols)
  have hsub :
      M.submatrix (e.toEmbedding.trans rows) (e.toEmbedding.trans cols) =
        Matrix.reindex e.symm e.symm (M.submatrix rows cols) := rfl
  rw [hsub, Matrix.det_reindex_self, Matrix.det_fin_one] at h
  exact h

private lemma exists_ne_zero_of_rank_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = 1) : ∃ i₀ : Fin m, ∃ j₀ : Fin n, M i₀ j₀ ≠ 0 := by
  by_contra h
  push Not at h
  have hM0 : M = 0 := by
    ext i j
    exact h i j
  have hMq0 : (M.map fun x : ℤ => (x : ℚ)) = 0 := by
    ext i j
    simp [hM0]
  have hr0 : (M.map fun x : ℤ => (x : ℚ)).rank = 0 := by
    rw [hMq0]
    simp [Matrix.rank]
  omega

private lemma rank_one_factorization {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = 1) (hunim : IsUnimodular M) :
    ∃ (i₀ : Fin m) (j₀ : Fin n) (c : Fin m → ℤ) (v : Fin n → ℤ),
      c i₀ = 1 ∧ (v j₀ = 1 ∨ v j₀ = -1) ∧
      (∀ j, v j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ i j, M i j = c i * v j) := by
  obtain ⟨i₀, j₀, hne⟩ := exists_ne_zero_of_rank_one M hr
  let v : Fin n → ℤ := fun j => M i₀ j
  have hv_mem : ∀ j, v j ∈ ({-1, 0, 1} : Set ℤ) := fun j => entry_mem_of_rank_one M hr hunim i₀ j
  have hv0 : v j₀ = 1 ∨ v j₀ = -1 := by
    rcases hv_mem j₀ with h | h | h
    · exact Or.inr h
    · exact (hne h).elim
    · exact Or.inl h
  have hv0_sq : v j₀ * v j₀ = 1 := by
    rcases hv0 with h | h <;> rw [h] <;> norm_num
  let c : Fin m → ℤ := fun i => M i j₀ * v j₀
  have hci0 : c i₀ = 1 := by
    simpa [c, v] using hv0_sq
  refine ⟨i₀, j₀, c, v, hci0, hv0, hv_mem, ?_⟩
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map fun x : ℤ => (x : ℚ)
  let W : Submodule ℚ (Fin m → ℚ) := LinearMap.range Mq.mulVecLin
  have hW_finrank : Module.finrank ℚ W = 1 := hr
  let u : W := ⟨Mq.mulVec (Pi.single j₀ (1 : ℚ)), ⟨Pi.single j₀ 1, rfl⟩⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hval := congrFun (congrArg Subtype.val hu0) i₀
    have hvj0Q : (v j₀ : ℚ) = 0 := by
      simpa [u, Mq, v, Matrix.mulVec, dotProduct, Pi.single_apply] using hval
    exact hne (Int.cast_eq_zero.mp hvj0Q)
  have hspan_top : Submodule.span ℚ ({u} : Set W) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hu_ne, hW_finrank]
  intro i j
  let w : W := ⟨Mq.mulVec (Pi.single j (1 : ℚ)), ⟨Pi.single j 1, rfl⟩⟩
  have hw_mem : w ∈ Submodule.span ℚ ({u} : Set W) := by
    rw [hspan_top]
    trivial
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw_mem
  have ht_coord : ∀ k : Fin m, t * (M k j₀ : ℚ) = (M k j : ℚ) := by
    intro k
    have hk := congrFun (congrArg Subtype.val ht) k
    simpa [u, w, Mq, Matrix.mulVec, dotProduct, Pi.single_apply] using hk
  have ht_eq : t = (v j : ℚ) * (v j₀ : ℚ) := by
    have h0 := ht_coord i₀
    have hv0_sqQ : (v j₀ : ℚ) * (v j₀ : ℚ) = 1 := by exact_mod_cast hv0_sq
    calc
      t = t * ((v j₀ : ℚ) * (v j₀ : ℚ)) := by rw [hv0_sqQ, mul_one]
      _ = (t * (M i₀ j₀ : ℚ)) * (v j₀ : ℚ) := by simp [v, mul_assoc]
      _ = (v j : ℚ) * (v j₀ : ℚ) := by rw [h0]
  have hQ : (M i j : ℚ) = ((c i * v j : ℤ) : ℚ) := by
    have hi := ht_coord i
    rw [ht_eq] at hi
    push_cast [c]
    linarith
  exact Int.cast_injective hQ

private lemma encard_biUnion_finset {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → Set β)
    (hdisj : Set.Pairwise (s : Set α) (fun a b => Disjoint (f a) (f b))) :
    (⋃ a ∈ s, f a).encard = ∑ a ∈ s, (f a).encard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_at : Disjoint (f a) (⋃ b ∈ t, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    rw [Set.encard_union_eq hdisj_at, ih]
    exact hdisj.mono (by simp)

private lemma sum_range_add_choose_eq (d : ℕ) :
    ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (m + d).choose d = (k + d + 1).choose (d + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose_eq d k]
    have h1 : k + 1 + d = k + d + 1 := by omega
    rw [h1]
    simpa [add_comm] using (Nat.choose_succ_succ (k + d + 1) d).symm

private lemma encard_sum_eq_choose :
    ∀ (d k : ℕ),
      ({y : Fin (d + 1) → ℕ | ∑ j : Fin (d + 1), y j = k} : Set (Fin (d + 1) → ℕ)).encard =
        ((k + d).choose d : ℕ∞)
  | 0, k => by
    have hset :
        ({y : Fin 1 → ℕ | ∑ j : Fin 1, y j = k} : Set (Fin 1 → ℕ)) = {fun _ => k} := by
      ext y
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, Set.mem_singleton_iff]
      constructor
      · intro hy
        ext j
        fin_cases j
        exact hy
      · intro hy
        rw [hy]
    rw [hset, Set.encard_singleton]
    simp
  | d + 1, k => by
    let F : ℕ → Set (Fin (d + 1) → ℕ) := fun m => {z | ∑ j : Fin (d + 1), z j = m}
    let consN : ℕ → (Fin (d + 1) → ℕ) → (Fin (d + 2) → ℕ) :=
      fun r z => Fin.cons (α := fun _ => ℕ) r z
    have hunion :
        ({y : Fin (d + 2) → ℕ | ∑ j : Fin (d + 2), y j = k} : Set (Fin (d + 2) → ℕ)) =
          ⋃ r ∈ Finset.range (k + 1), consN r '' F (k - r) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_image, F, consN]
      constructor
      · intro hy
        rw [Fin.sum_univ_succ] at hy
        refine ⟨y 0, by omega, Fin.tail y, ?_, Fin.cons_self_tail y⟩
        change ∑ j : Fin (d + 1), y j.succ = k - y 0
        omega
      · rintro ⟨r, hr, z, hz, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    have hdisj :
        Set.Pairwise (Finset.range (k + 1) : Set ℕ)
          (fun r₁ r₂ => Disjoint (consN r₁ '' F (k - r₁)) (consN r₂ '' F (k - r₂))) := by
      intro r₁ _ r₂ _ hne
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, _, rfl⟩ ⟨z₂, _, h⟩
      have h0 := congrFun h 0
      exact hne (by simpa [consN] using h0.symm)
    have hcons_inj : ∀ r : ℕ, Function.Injective (consN r) := by
      intro r z₁ z₂ h
      ext j
      have hj := congrFun h j.succ
      simpa [consN] using hj
    rw [hunion, encard_biUnion_finset _ _ hdisj]
    have hstep :
        ∑ r ∈ Finset.range (k + 1), (consN r '' F (k - r)).encard =
          ∑ r ∈ Finset.range (k + 1), ((k - r + d).choose d : ℕ∞) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [(hcons_inj r).encard_image]
      exact encard_sum_eq_choose d (k - r)
    rw [hstep]
    have hreflect :
        ∑ r ∈ Finset.range (k + 1), ((k - r + d).choose d : ℕ∞) =
          ∑ m ∈ Finset.range (k + 1), ((m + d).choose d : ℕ∞) := by
      simpa [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun m => ((m + d).choose d : ℕ∞)) (k + 1))
    rw [hreflect, ← Nat.cast_sum, sum_range_add_choose_eq d k, Nat.add_assoc]

private lemma choose_mul_factorial_eq_prod (k : ℕ) :
    ∀ d : ℕ,
      (((k + d).choose d : ℕ) : ℝ) * (d.factorial : ℝ) =
        ∏ j ∈ Finset.range d, ((k : ℝ) + (j : ℝ) + 1)
  | 0 => by simp
  | d + 1 => by
    rw [Finset.prod_range_succ, ← choose_mul_factorial_eq_prod k d]
    have hnat :
        (k + (d + 1)).choose (d + 1) * (d + 1).factorial =
          (k + d).choose d * d.factorial * (k + d + 1) := by
      apply Nat.mul_right_cancel (Nat.factorial_pos k)
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (d + 1) k)
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d k)
      rw [Nat.add_sub_cancel] at h1 h2
      calc
        (k + (d + 1)).choose (d + 1) * (d + 1).factorial * k.factorial
            = (k + (d + 1)).factorial := h1
        _ = (k + d + 1) * (k + d).factorial := by
              rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]
        _ = (k + d + 1) * ((k + d).choose d * d.factorial * k.factorial) := by rw [h2]
        _ = (k + d).choose d * d.factorial * (k + d + 1) * k.factorial := by ring
    have hreal :
        (((k + (d + 1)).choose (d + 1) : ℕ) : ℝ) * ((d + 1).factorial : ℝ) =
          (((k + d).choose d : ℕ) : ℝ) * (d.factorial : ℝ) * ((k + d + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_one] using hreal

private lemma log_choose_le_tangent (d k kb : ℕ) :
    Real.log (((k + d).choose d : ℕ) : ℝ) ≤
      Real.log (((kb + d).choose d : ℕ) : ℝ) +
        (∑ j ∈ Finset.range d, ((kb : ℝ) + (j : ℝ) + 1)⁻¹) * ((k : ℝ) - (kb : ℝ)) := by
  have hlog_eq : ∀ m : ℕ,
      Real.log (((m + d).choose d : ℕ) : ℝ) + Real.log (d.factorial : ℝ) =
        ∑ j ∈ Finset.range d, Real.log ((m : ℝ) + (j : ℝ) + 1) := by
    intro m
    have hchoose_pos : (0 : ℝ) < (((m + d).choose d : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left d m)
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos d
    rw [← Real.log_mul hchoose_pos.ne' hfac_pos.ne', choose_mul_factorial_eq_prod m d,
      Real.log_prod]
    intro j _
    positivity
  have hdiff :
      Real.log (((k + d).choose d : ℕ) : ℝ) - Real.log (((kb + d).choose d : ℕ) : ℝ) =
        ∑ j ∈ Finset.range d,
          (Real.log ((k : ℝ) + (j : ℝ) + 1) - Real.log ((kb : ℝ) + (j : ℝ) + 1)) := by
    rw [Finset.sum_sub_distrib, ← hlog_eq k, ← hlog_eq kb]
    ring
  have hsum_le :
      ∑ j ∈ Finset.range d,
          (Real.log ((k : ℝ) + (j : ℝ) + 1) - Real.log ((kb : ℝ) + (j : ℝ) + 1)) ≤
        ∑ j ∈ Finset.range d, ((kb : ℝ) + (j : ℝ) + 1)⁻¹ * ((k : ℝ) - (kb : ℝ)) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hx : (0 : ℝ) < (k : ℝ) + (j : ℝ) + 1 := by positivity
    have hxb : (0 : ℝ) < (kb : ℝ) + (j : ℝ) + 1 := by positivity
    rw [← Real.log_div hx.ne' hxb.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hx hxb)
    have halg :
        ((k : ℝ) + (j : ℝ) + 1) / ((kb : ℝ) + (j : ℝ) + 1) - 1 =
          ((kb : ℝ) + (j : ℝ) + 1)⁻¹ * ((k : ℝ) - (kb : ℝ)) := by
      field_simp [hxb.ne']
      ring
    linarith
  rw [← Finset.sum_mul] at hsum_le
  linarith

private lemma case_rank_one_const_sign {m d : ℕ} (M : Matrix (Fin m) (Fin (d + 1)) ℤ)
    (i₀ : Fin m) (c : Fin m → ℤ) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hci0 : c i₀ = 1)
    (hM : ∀ i j, M i j = c i * s)
    (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ)
    (hw_nonneg : ∀ a, 0 ≤ weight a) (hw_sum : HasSum weight 1)
    (hb_sum : ∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ))
    (hzero : ¬ ∃ a, 0 < weight a ∧ fiberCount M a = 0)
    (hpos_ray : ∀ a, 0 < weight a → ∀ i, a i = c i * a i₀)
    (hb_ray : ∀ i, b i = c i * b i₀) :
    weightedProduct (fiberCount M) weight ≤ fiberCount M b := by
  classical
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfiber_char : ∀ (a : Fin m → ℤ), (∀ i, a i = c i * a i₀) → 0 ≤ s * a i₀ →
      fiberCount M a = ENNReal.ofReal ((((s * a i₀).toNat + d).choose d : ℕ) : ℝ) := by
    intro a ha_ray ha_nonneg
    have hset :
        ({y : Fin (d + 1) → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set (Fin (d + 1) → ℕ)) =
          {y : Fin (d + 1) → ℕ | ∑ j : Fin (d + 1), y j = (s * a i₀).toNat} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hy
        have hi0 := congrFun hy i₀
        have hsumZ : s * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) = a i₀ := by
          simpa [Matrix.mulVec, dotProduct, hM, hci0, Finset.mul_sum, Nat.cast_sum] using hi0
        have hsumZ' : ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) = s * a i₀ := by
          calc
            ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) = (s * s) * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) := by
              rw [hs_sq, one_mul]
            _ = s * (s * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ)) := by ring
            _ = s * a i₀ := by rw [hsumZ]
        have htoNat : ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) = ((s * a i₀).toNat : ℤ) := by
          rw [hsumZ', Int.toNat_of_nonneg ha_nonneg]
        exact Int.ofNat.inj htoNat
      · intro hy
        ext i
        have hsumZ : ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) = s * a i₀ := by
          rw [hy, Int.toNat_of_nonneg ha_nonneg]
        calc
          (M.mulVec (fun j => (y j : ℤ))) i
              = ∑ j : Fin (d + 1), (c i * s) * (y j : ℤ) := by
                  simp [Matrix.mulVec, dotProduct, hM]
          _ = c i * (s * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ)) := by
                  rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = c i * ((s * s) * a i₀) := by rw [hsumZ]; ring
          _ = c i * a i₀ := by rw [hs_sq, one_mul]
          _ = a i := (ha_ray i).symm
    rw [fiberCount, hset, encard_sum_eq_choose d (s * a i₀).toNat]
    simp [ENNReal.ofReal_natCast]
  have hpos_nonneg : ∀ a : Fin m → ℤ, 0 < weight a → 0 ≤ s * a i₀ := by
    intro a hpos
    have hex : ∃ y : Fin (d + 1) → ℕ, M.mulVec (fun j => (y j : ℤ)) = a :=
      exists_of_fiberCount_ne_zero (fun hfc => hzero ⟨a, hpos, hfc⟩)
    obtain ⟨y, hy⟩ := hex
    have hi0 := congrFun hy i₀
    have hsumZ : s * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) = a i₀ := by
      simpa [Matrix.mulVec, dotProduct, hM, hci0, Finset.mul_sum, Nat.cast_sum] using hi0
    have hsumZ' : s * a i₀ = ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) := by
      calc
        s * a i₀ = s * (s * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ)) := by rw [hsumZ]
        _ = (s * s) * ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) := by ring
        _ = ((∑ j : Fin (d + 1), y j : ℕ) : ℤ) := by rw [hs_sq, one_mul]
    rw [hsumZ']
    exact Int.natCast_nonneg _
  have hb_nonneg : 0 ≤ s * b i₀ := by
    have hsum := (hb_sum i₀).mul_left (s : ℝ)
    have hnonneg : ∀ a : Fin m → ℤ, 0 ≤ (s : ℝ) * (weight a * (a i₀ : ℝ)) := by
      intro a
      by_cases hpos : 0 < weight a
      · have ha0 : (0 : ℝ) ≤ (s : ℝ) * (a i₀ : ℝ) := by exact_mod_cast hpos_nonneg a hpos
        have hw0 : 0 ≤ weight a := hw_nonneg a
        nlinarith
      · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
        simp [hw0]
    have hR : 0 ≤ (s : ℝ) * (b i₀ : ℝ) := hasSum_nonneg_real hsum hnonneg
    exact_mod_cast hR
  let kb : ℕ := (s * b i₀).toNat
  have hkb_cast : (kb : ℝ) = (s : ℝ) * (b i₀ : ℝ) := by
    have hZ : (kb : ℤ) = s * b i₀ := Int.toNat_of_nonneg hb_nonneg
    exact_mod_cast hZ
  let P : ℕ → ℝ := fun k => (((k + d).choose d : ℕ) : ℝ)
  have hP_one_le : ∀ k : ℕ, 1 ≤ P k := by
    intro k
    have h1 : 1 ≤ (k + d).choose d := Nat.choose_pos (Nat.le_add_left d k)
    dsimp only [P]
    exact_mod_cast h1
  have hP_pos : ∀ k : ℕ, 0 < P k := fun k => lt_of_lt_of_le zero_lt_one (hP_one_le k)
  let C : ℝ := ∑ j ∈ Finset.range d, ((kb : ℝ) + (j : ℝ) + 1)⁻¹
  let f : (Fin m → ℤ) → ℝ := fun a =>
    if 0 < weight a then weight a * Real.log (P (s * a i₀).toNat) else 0
  let g : (Fin m → ℤ) → ℝ := fun a =>
    weight a * (Real.log (P kb) + C * ((s : ℝ) * (a i₀ : ℝ) - (kb : ℝ)))
  have hf_nonneg : ∀ a, 0 ≤ f a := by
    intro a
    dsimp only [f]
    split_ifs with hpos
    · exact mul_nonneg (hw_nonneg a) (Real.log_nonneg (hP_one_le _))
    · exact le_refl 0
  have hf_le_g : ∀ a, f a ≤ g a := by
    intro a
    dsimp only [f, g]
    split_ifs with hpos
    · have ha_cast : (((s * a i₀).toNat : ℕ) : ℝ) = (s : ℝ) * (a i₀ : ℝ) := by
        have hZ : ((s * a i₀).toNat : ℤ) = s * a i₀ := Int.toNat_of_nonneg (hpos_nonneg a hpos)
        exact_mod_cast hZ
      have htan := log_choose_le_tangent d (s * a i₀).toNat kb
      rw [ha_cast] at htan
      exact mul_le_mul_of_nonneg_left htan (hw_nonneg a)
    · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
      simp [hw0]
  have hg_nonneg : ∀ a, 0 ≤ g a := fun a => le_trans (hf_nonneg a) (hf_le_g a)
  have hg_sum : HasSum g (Real.log (P kb)) := by
    have hsum1 :
        HasSum (fun a : Fin m → ℤ => (Real.log (P kb) - C * (kb : ℝ)) * weight a)
          ((Real.log (P kb) - C * (kb : ℝ)) * 1) :=
      hw_sum.mul_left (Real.log (P kb) - C * (kb : ℝ))
    have hsum2 :
        HasSum (fun a : Fin m → ℤ => (C * (s : ℝ)) * (weight a * (a i₀ : ℝ)))
          ((C * (s : ℝ)) * (b i₀ : ℝ)) :=
      (hb_sum i₀).mul_left (C * (s : ℝ))
    have hsum12 := hsum1.add hsum2
    have hfun :
        (fun a : Fin m → ℤ =>
            (Real.log (P kb) - C * (kb : ℝ)) * weight a +
              (C * (s : ℝ)) * (weight a * (a i₀ : ℝ))) = g := by
      ext a
      dsimp only [g]
      ring
    have hval :
        (Real.log (P kb) - C * (kb : ℝ)) * 1 + (C * (s : ℝ)) * (b i₀ : ℝ) = Real.log (P kb) := by
      rw [hkb_cast]
      ring
    rwa [hfun, hval] at hsum12
  rw [weightedProduct, if_neg hzero]
  refine iSup_le (fun t => ?_)
  have hsum_le : ∑ a ∈ t, f a ≤ Real.log (P kb) := by
    calc
      ∑ a ∈ t, f a ≤ ∑ a ∈ t, g a := Finset.sum_le_sum (fun a _ => hf_le_g a)
      _ ≤ ∑' a, g a := hg_sum.summable.sum_le_tsum t (fun a _ => hg_nonneg a)
      _ = Real.log (P kb) := hg_sum.tsum_eq
  have hfactor : ∀ a : Fin m → ℤ,
      ENNReal.rpow (fiberCount M a) (weight a) = ENNReal.ofReal (Real.exp (f a)) := by
    intro a
    change (fiberCount M a) ^ (weight a) = ENNReal.ofReal (Real.exp (f a))
    by_cases hpos : 0 < weight a
    · have hfc := hfiber_char a (hpos_ray a hpos) (hpos_nonneg a hpos)
      have hPk : 0 < P (s * a i₀).toNat := hP_pos _
      rw [hfc, ENNReal.ofReal_rpow_of_pos hPk, Real.rpow_def_of_pos hPk]
      simp [f, hpos, mul_comm]
    · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
      simp [f, hw0]
  calc
    ∏ a ∈ t, ENNReal.rpow (fiberCount M a) (weight a)
        = ∏ a ∈ t, ENNReal.ofReal (Real.exp (f a)) := by
            refine Finset.prod_congr rfl (fun a _ => hfactor a)
    _ = ENNReal.ofReal (∏ a ∈ t, Real.exp (f a)) :=
          (ENNReal.ofReal_prod_of_nonneg (fun a _ => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (Real.exp (∑ a ∈ t, f a)) := by rw [← Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (Real.log (P kb))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum_le)
    _ = ENNReal.ofReal (P kb) := by rw [Real.exp_log (hP_pos kb)]
    _ = fiberCount M b := (hfiber_char b hb_ray hb_nonneg).symm

private lemma case_rank_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map fun x : ℤ => (x : ℚ)).rank = 1)
    (hunim : IsUnimodular M)
    (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ)
    (hw_nonneg : ∀ a, 0 ≤ weight a) (hw_sum : HasSum weight 1)
    (hb_sum : ∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) :
    weightedProduct (fiberCount M) weight ≤ fiberCount M b := by
  classical
  by_cases hzero : ∃ a, 0 < weight a ∧ fiberCount M a = 0
  · simp [weightedProduct, hzero]
  · obtain ⟨i₀, j₀, c, v, hci0, hv0, hv_mem, hM⟩ := rank_one_factorization M hr hunim
    have hmul_eq : ∀ (y : Fin n → ℕ) (i : Fin m),
        (M.mulVec (fun j => (y j : ℤ))) i = c i * ∑ j : Fin n, v j * (y j : ℤ) := by
      intro y i
      simp only [Matrix.mulVec, dotProduct, hM, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hpos_ray : ∀ a : Fin m → ℤ, 0 < weight a → ∀ i : Fin m, a i = c i * a i₀ := by
      intro a hpos i
      obtain ⟨y, hy⟩ := exists_of_fiberCount_ne_zero (fun hfc => hzero ⟨a, hpos, hfc⟩)
      have hi := congrFun hy i
      have hi0 := congrFun hy i₀
      rw [hmul_eq] at hi hi0
      rw [hci0, one_mul] at hi0
      rw [← hi, hi0]
    have hb_ray : ∀ i : Fin m, b i = c i * b i₀ := by
      intro i
      have h1 := (hb_sum i₀).mul_left (c i : ℝ)
      have hfun :
          (fun a : Fin m → ℤ => (c i : ℝ) * (weight a * (a i₀ : ℝ))) =
            (fun a : Fin m → ℤ => weight a * (a i : ℝ)) := by
        ext a
        by_cases hpos : 0 < weight a
        · have hai : (a i : ℝ) = (c i : ℝ) * (a i₀ : ℝ) := by
            exact_mod_cast hpos_ray a hpos i
          rw [hai]
          ring
        · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
          simp [hw0]
      rw [hfun] at h1
      have hR : (c i : ℝ) * (b i₀ : ℝ) = (b i : ℝ) := h1.unique (hb_sum i)
      have hZ : c i * b i₀ = b i := by exact_mod_cast hR
      exact hZ.symm
    have hfiber_b : ∀ y : Fin n → ℕ,
        ∑ j : Fin n, v j * (y j : ℤ) = b i₀ → M.mulVec (fun j => (y j : ℤ)) = b := by
      intro y hy
      ext i
      rw [hmul_eq, hy, ← hb_ray i]
    by_cases hboth : (∃ j₁ : Fin n, v j₁ = 1) ∧ (∃ j₂ : Fin n, v j₂ = -1)
    · rcases hboth with ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
      have hne12 : j₁ ≠ j₂ := by
        intro h
        rw [h, hj₂] at hj₁
        omega
      let f : ℕ → (Fin n → ℕ) :=
        if 0 ≤ b i₀ then
          fun r j => if j = j₁ then (b i₀).toNat + r else if j = j₂ then r else 0
        else
          fun r j => if j = j₁ then r else if j = j₂ then (-b i₀).toNat + r else 0
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ h
        dsimp only [f] at h
        split_ifs at h with hsign
        · have := congrFun h j₂
          simpa [hne12.symm] using this
        · have := congrFun h j₁
          simpa using this
      have hf_mem : ∀ r : ℕ, M.mulVec (fun j => (f r j : ℤ)) = b := by
        intro r
        apply hfiber_b
        have hsum :
            ∑ j : Fin n, v j * (f r j : ℤ) =
              v j₁ * (f r j₁ : ℤ) + v j₂ * (f r j₂ : ℤ) := by
          rw [Finset.sum_eq_add j₁ j₂ hne12]
          · intro j _ ⟨hj1, hj2⟩
            dsimp only [f]
            split_ifs <;> simp [hj1, hj2]
          · intro h; exact (h (Finset.mem_univ j₁)).elim
          · intro h; exact (h (Finset.mem_univ j₂)).elim
        rw [hsum, hj₁, hj₂]
        dsimp only [f]
        split_ifs with hsign
        · simp only [if_true, if_neg hne12.symm, one_mul, neg_one_mul]
          have htoNat : ((b i₀).toNat : ℤ) = b i₀ := Int.toNat_of_nonneg hsign
          push_cast
          linarith
        · simp only [if_true, if_neg hne12.symm, one_mul, neg_one_mul]
          have htoNat : ((-b i₀).toNat : ℤ) = -b i₀ := Int.toNat_of_nonneg (by omega)
          push_cast
          linarith
      have hinf :
          ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set (Fin n → ℕ)).Infinite := by
        refine (Set.infinite_range_of_injective hf_inj).mono ?_
        rintro _ ⟨r, rfl⟩
        exact hf_mem r
      rw [fiberCount_eq_top_of_infinite hinf]
      exact le_top
    · let s : ℤ := v j₀
      have hs : s = 1 ∨ s = -1 := hv0
      have hs_sq : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have hv_zero_or_s : ∀ j : Fin n, v j = 0 ∨ v j = s := by
        intro j
        rcases hv_mem j with hj | hj | hj
        · rcases hs with hs1 | hsm1
          · exact (hboth ⟨⟨j₀, hs1⟩, ⟨j, hj⟩⟩).elim
          · exact Or.inr (hj.trans hsm1.symm)
        · exact Or.inl hj
        · rcases hs with hs1 | hsm1
          · exact Or.inr (hj.trans hs1.symm)
          · exact (hboth ⟨⟨j, hj⟩, ⟨j₀, hsm1⟩⟩).elim
      by_cases hhas0 : ∃ j₁ : Fin n, v j₁ = 0
      · obtain ⟨j₁, hj₁⟩ := hhas0
        have hne01 : j₀ ≠ j₁ := by
          intro h
          rw [h, hj₁] at hv0
          rcases hv0 with h0 | h0 <;> omega
        have hpos_nonneg : ∀ a : Fin m → ℤ, 0 < weight a → 0 ≤ s * a i₀ := by
          intro a hpos
          obtain ⟨y, hy⟩ := exists_of_fiberCount_ne_zero (fun hfc => hzero ⟨a, hpos, hfc⟩)
          have hi0 := congrFun hy i₀
          rw [hmul_eq, hci0, one_mul] at hi0
          have hsum_nonneg : 0 ≤ ∑ j : Fin n, (s * v j) * (y j : ℤ) := by
            refine Finset.sum_nonneg (fun j _ => ?_)
            have hsv : 0 ≤ s * v j := by
              rcases hv_zero_or_s j with hj | hj
              · simp [hj]
              · rw [hj, hs_sq]; norm_num
            exact mul_nonneg hsv (Int.natCast_nonneg _)
          have heq : s * a i₀ = ∑ j : Fin n, (s * v j) * (y j : ℤ) := by
            rw [← hi0, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [heq]
          exact hsum_nonneg
        have hb_nonneg : 0 ≤ s * b i₀ := by
          have hsum := (hb_sum i₀).mul_left (s : ℝ)
          have hnonneg : ∀ a : Fin m → ℤ, 0 ≤ (s : ℝ) * (weight a * (a i₀ : ℝ)) := by
            intro a
            by_cases hpos : 0 < weight a
            · have ha0 : (0 : ℝ) ≤ (s : ℝ) * (a i₀ : ℝ) := by exact_mod_cast hpos_nonneg a hpos
              have hw0 : 0 ≤ weight a := hw_nonneg a
              nlinarith
            · have hw0 : weight a = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg a)
              simp [hw0]
          have hR : 0 ≤ (s : ℝ) * (b i₀ : ℝ) := hasSum_nonneg_real hsum hnonneg
          exact_mod_cast hR
        let kb : ℕ := (s * b i₀).toNat
        let f : ℕ → (Fin n → ℕ) := fun r j =>
          if j = j₀ then kb else if j = j₁ then r else 0
        have hf_inj : Function.Injective f := by
          intro r₁ r₂ h
          have := congrFun h j₁
          simpa [f, hne01.symm] using this
        have hf_mem : ∀ r : ℕ, M.mulVec (fun j => (f r j : ℤ)) = b := by
          intro r
          apply hfiber_b
          have hsum : ∑ j : Fin n, v j * (f r j : ℤ) = v j₀ * (kb : ℤ) := by
            rw [Finset.sum_eq_single j₀]
            · simp [f]
            · intro j _ hj0
              by_cases hj1 : j = j₁
              · subst hj1
                simp [hj₁]
              · simp [f, hj0, hj1]
            · intro h; exact (h (Finset.mem_univ j₀)).elim
          rw [hsum]
          have hkbZ : (kb : ℤ) = s * b i₀ := Int.toNat_of_nonneg hb_nonneg
          rw [hkbZ]
          calc
            v j₀ * (s * b i₀) = (s * s) * b i₀ := by simp [s, mul_assoc]
            _ = b i₀ := by rw [hs_sq, one_mul]
        have hinf :
            ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set (Fin n → ℕ)).Infinite := by
          refine (Set.infinite_range_of_injective hf_inj).mono ?_
          rintro _ ⟨r, rfl⟩
          exact hf_mem r
        rw [fiberCount_eq_top_of_infinite hinf]
        exact le_top
      · push Not at hhas0
        have hv_eq_s : ∀ j : Fin n, v j = s := fun j =>
          (hv_zero_or_s j).resolve_left (hhas0 j)
        have hM_s : ∀ i j, M i j = c i * s := fun i j => by
          rw [hM i j, hv_eq_s j]
        cases n with
        | zero => exact Fin.elim0 j₀
        | succ d =>
          exact case_rank_one_const_sign M i₀ c s hs hci0 hM_s weight b
            hw_nonneg hw_sum hb_sum hzero hpos_ray hb_ray

theorem OMA.solution : OMA.R_arxiv_2609_39917_R1.H1 := by
  intro m n M
  dsimp only
  intro hr hunim weight b hw_nonneg hw_sum hb_sum
  rcases hr with hr1 | hrn
  · exact case_rank_one M hr1 hunim weight b hw_nonneg hw_sum hb_sum
  · exact case_full_column_rank M hrn hunim weight b hw_nonneg hb_sum
