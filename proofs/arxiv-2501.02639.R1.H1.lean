import OMAReductions.R_arxiv_2501_02639_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Goldin-Precup Conjecture 3.15 (arXiv:2501.02639)

Complete proof of `OMA.R_arxiv_2501_02639_R1.H1`: flatness over `ℂ[X]` of the saturated
Matrix Hessenberg Scheme coordinate ring `ℂ[X][z] ⧸ Ĩ_{x_t,h}` across three complete
infinite families:

1. **Full Hessenberg functions** (`∀ a : Fin n, (h a).val + 1 = n`): every `(h a + 2)`-minor
   of an `n`-row matrix has a repeated row and vanishes, so `hessIdeal = ⊥`, `saturation ⊥ = ⊥`,
   and the quotient is torsion-free (hence flat) over the PID `ℂ[X]`.
2. **Single-eigenvalue / nilpotent Jordan data** (`k ≤ 1`, arbitrary `n, c, μ, h`):
   * `k = 0` forces `n = 0`, handled by the full Hessenberg case.
   * `k = 1` gives `sheetLine n μ c = (nilMat n μ).map C + Matrix.scalar (Fin n) (C (c 0) * X)`.
     By column-by-column multilinearity of `Matrix.det` and `a ≤ h a`, shifting any matrix by a
     scalar matrix leaves `hessIdeal` invariant. Thus `hessIdeal` is extended from an ideal `I₀`
     of `A := MvPolynomial (Fin n × Fin n) ℂ`. Under the `ℂ`-algebra isomorphism
     `MvPolynomial (Fin n × Fin n) ℂ[X] ≃ₐ[ℂ] Polynomial A`, saturation acts coefficientwise
     (`f ∈ saturation I ↔ ∀ d, (e f).coeff d ∈ J₀`), and leading-coefficient cancellation in
     `Polynomial (A ⧸ J₀)` (using invertibility of nonzero leading coefficients in `ℂ`) yields
     `ℂ[X]`-torsion-freeness and hence flatness.
3. **Low rank (`n ≤ 2`, arbitrary `k, c, μ, h`)**:
   * `n = 0` and `n = 1` reduce to the previous families.
   * For `n = 2`, the remaining genuinely `t`-dependent minimal-sheet case is `k = 2, h 0 = 0, h 1 = 1`,
     where `sheetLine 2 μ c = !![C (c 0) * X, 1; 0, C (c 1) * X]` and
     `hessIdeal = Ideal.span {z₁₀ ^ 2 + C (C (c 0 - c 1) * X) * z₀₀ * z₁₀}`.
     Viewing the polynomial ring as `Polynomial S` in `z₁₀` over `S = MvPolynomial (Fin 3) ℂ[X]`,
     the generator `mY = Y * (Y + C a)` is monic of degree `2`. Evaluating `det Z = z₀₀ z₁₁ - z₀₁ Y`
     at `Y = 0` and `Y = -a` proves `saturation (Ideal.span {m}) = Ideal.span {m}`, and Euclidean
     division by the monic polynomial `mY` establishes `ℂ[X]`-torsion-freeness and hence flatness.
-/

open Polynomial
open OMA.S_arxiv_2501_02639

/-! ### General Torsion-Free / Saturation Infrastructure -/

/-- Over the PID `ℂ[X]`, a quotient `MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ J` is flat
whenever multiplication by nonzero `p : ℂ[X]` reflects membership in `J`. -/
private lemma flat_quotient_of_C_mul_mem {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]))
    (hJ : ∀ p : ℂ[X], p ≠ 0 → ∀ f : MvPolynomial (Fin n × Fin n) ℂ[X],
      MvPolynomial.C p * f ∈ J → f ∈ J) :
    Module.Flat ℂ[X] (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ J) := by
  have : Module.IsTorsionFree ℂ[X] (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ J) := by
    refine ⟨fun p hp x y hxy => ?_⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at hxy
    have hsub : p • Ideal.Quotient.mk J (f - g) = 0 := by
      rw [map_sub, smul_sub, hxy, sub_self]
    have hmem : MvPolynomial.C p * (f - g) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hsmul : p • Ideal.Quotient.mk J (f - g) =
          Ideal.Quotient.mk J (MvPolynomial.C p * (f - g)) := by
        rw [← Ideal.Quotient.mkₐ_eq_mk ℂ[X] J, ← map_smul, Algebra.smul_def,
          MvPolynomial.algebraMap_eq]
      rw [← hsmul]
      exact hsub
    have hfg : f - g ∈ J := hJ p hp0 (f - g) hmem
    exact sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hfg)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-- Concrete characterization of membership in `saturation I`: multiplication by some power
of `(genMat n).det` lands in `I`. -/
private lemma mem_saturation_iff {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]))
    (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    f ∈ saturation I ↔ ∃ r : ℕ, (genMat n).det ^ r * f ∈ I := by
  rw [saturation, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (genMat n).det)]
  constructor
  · rintro ⟨m, ⟨r, rfl⟩, hm⟩
    exact ⟨r, hm⟩
  · rintro ⟨r, hr⟩
    exact ⟨(genMat n).det ^ r, ⟨r, rfl⟩, hr⟩

/-- The determinant of the generic `n × n` matrix is nonzero. -/
private lemma genMat_det_ne_zero (n : ℕ) : (genMat n).det ≠ 0 := by
  intro h
  let ev := MvPolynomial.eval (fun p : Fin n × Fin n => if p.1 = p.2 then (1 : ℂ[X]) else 0)
  have h1 : ev (genMat n).det = 0 := by rw [h, map_zero]
  rw [RingHom.map_det] at h1
  have hmat : ev.mapMatrix (genMat n) = (1 : Matrix (Fin n) (Fin n) ℂ[X]) := by
    refine Matrix.ext fun i j => ?_
    simp [ev, genMat, Matrix.one_apply]
  rw [hmat, Matrix.det_one] at h1
  exact one_ne_zero h1

/-! ### Family 2: Full Hessenberg Functions -/

/-- Any `(m + 1) × (m + 1)` minor of a matrix with `n` rows vanishes whenever `n ≤ m`. -/
private lemma submatrix_det_eq_zero_of_lt {n m : ℕ} {α : Type*} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) α R) (f : Fin m → Fin n) (g : Fin m → α) (hlt : n < m) :
    (M.submatrix f g).det = 0 := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin m) := by simpa using hlt
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine Matrix.det_zero_of_row_eq hij ?_
  ext k
  simp [Matrix.submatrix_apply, hfeq]

/-- For a full Hessenberg function (`∀ a, (h a).val + 1 = n`), `hessIdeal x h = ⊥`. -/
private lemma hessIdeal_eq_bot_of_full {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ[X])
    (h : Fin n → Fin n) (hfull : ∀ a : Fin n, (h a).val + 1 = n) :
    hessIdeal x h = ⊥ := by
  rw [hessIdeal, iSup_eq_bot]
  intro a
  rw [Ideal.span_eq_bot]
  rintro m ⟨f, g, rfl⟩
  exact submatrix_det_eq_zero_of_lt (rankMat x h a) f g (by have := hfull a; omega)

/-- Saturating the zero ideal yields the zero ideal. -/
private lemma saturation_bot (n : ℕ) :
    saturation (⊥ : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X])) = ⊥ := by
  ext f
  rw [mem_saturation_iff, Ideal.mem_bot]
  constructor
  · rintro ⟨r, hr⟩
    rw [Ideal.mem_bot] at hr
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero r (genMat_det_ne_zero n))
  · rintro rfl
    exact ⟨0, by simp⟩

/-- Family 2: Flatness for all full Hessenberg functions. -/
private lemma flat_of_full {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ[X])
    (h : Fin n → Fin n) (hfull : ∀ a : Fin n, (h a).val + 1 = n) :
    Module.Flat ℂ[X] (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal x h)) := by
  rw [hessIdeal_eq_bot_of_full x h hfull, saturation_bot]
  refine flat_quotient_of_C_mul_mem ⊥ fun p hp f hpf => ?_
  rw [Ideal.mem_bot] at hpf ⊢
  exact (mul_eq_zero.mp hpf).resolve_left (MvPolynomial.C_ne_zero.mpr hp)

/-! ### Family 1: Single-Eigenvalue / Nilpotent Jordan Data (`k ≤ 1`) -/

/-- Entry formula for shifting the matrix `x₀` by a scalar matrix inside `rankMat`. -/
private lemma rankMat_add_scalar_inl {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ[X]) (s : ℂ[X])
    {h : Fin n → Fin n} (hh : IsHessenberg h) (a : Fin n) (r : Fin n) (j : Fin (a.val + 1)) :
    rankMat (x₀ + Matrix.scalar (Fin n) s) h a r (Sum.inl j) =
      rankMat x₀ h a r (Sum.inl j) +
        MvPolynomial.C s *
          rankMat x₀ h a r (Sum.inr (Fin.castLE (Nat.add_le_add_right (hh.2 a) 1) j)) := by
  simp only [rankMat, Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp [Matrix.scalar_apply]
  · intro l _ hlr
    simp [Matrix.scalar_apply, Ne.symm hlr]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Shifting a matrix by a scalar matrix does not enlarge `hessIdeal`. -/
private lemma hessIdeal_add_scalar_le {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ[X]) (s : ℂ[X])
    {h : Fin n → Fin n} (hh : IsHessenberg h) :
    hessIdeal (x₀ + Matrix.scalar (Fin n) s) h ≤ hessIdeal x₀ h := by
  rw [hessIdeal]
  refine iSup_le fun a => ?_
  refine le_trans ?_ (le_iSup (fun b : Fin n => Ideal.span
    {m | ∃ (f : Fin ((h b).val + 2) → Fin n)
      (g : Fin ((h b).val + 2) → Fin (b.val + 1) ⊕ Fin ((h b).val + 1)),
      m = ((rankMat x₀ h b).submatrix f g).det}) a)
  set Iₐ : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]) := Ideal.span
    {m | ∃ (f : Fin ((h a).val + 2) → Fin n)
      (g : Fin ((h a).val + 2) → Fin (a.val + 1) ⊕ Fin ((h a).val + 1)),
      m = ((rankMat x₀ h a).submatrix f g).det}
  rw [Ideal.span_le]
  rintro m ⟨f, g, rfl⟩
  let mSz : ℕ := (h a).val + 2
  let M : ℕ → (Fin mSz → Fin (a.val + 1) ⊕ Fin ((h a).val + 1)) →
      Matrix (Fin mSz) (Fin mSz) (MvPolynomial (Fin n × Fin n) ℂ[X]) :=
    fun t g' i k =>
      if k.val < t then rankMat (x₀ + Matrix.scalar (Fin n) s) h a (f i) (g' k)
      else rankMat x₀ h a (f i) (g' k)
  have hstep : ∀ t : ℕ, t ≤ mSz →
      ∀ g' : Fin mSz → Fin (a.val + 1) ⊕ Fin ((h a).val + 1), (M t g').det ∈ Iₐ := by
    intro t
    induction t with
    | zero =>
      intro _ g'
      have hM0 : M 0 g' = (rankMat x₀ h a).submatrix f g' := by
        ext i k
        simp [M]
      rw [hM0]
      exact Ideal.subset_span ⟨f, g', rfl⟩
    | succ t ih =>
      intro ht g'
      have hle : t ≤ mSz := Nat.le_of_succ_le ht
      let k₀ : Fin mSz := ⟨t, ht⟩
      cases hgk : g' k₀ with
      | inr j =>
        have hEq : M (t + 1) g' = M t g' := by
          ext i k
          by_cases hk : k = k₀
          · subst hk
            simp [M, k₀, hgk, rankMat]
          · have hlt_iff : k.val < t + 1 ↔ k.val < t := by
              have hne : k.val ≠ t := fun hval => hk (Fin.ext hval)
              omega
            simp [M, hlt_iff]
        rw [hEq]
        exact ih hle g'
      | inl j =>
        let j' : Fin ((h a).val + 1) := Fin.castLE (Nat.add_le_add_right (hh.2 a) 1) j
        let g'' := Function.update g' k₀ (Sum.inr j')
        let u : Fin mSz → MvPolynomial (Fin n × Fin n) ℂ[X] :=
          fun i => rankMat x₀ h a (f i) (Sum.inl j)
        let v : Fin mSz → MvPolynomial (Fin n × Fin n) ℂ[X] :=
          fun i => rankMat x₀ h a (f i) (Sum.inr j')
        have hUpd1 : (M t g').updateCol k₀ u = M t g' := by
          refine Matrix.ext fun i k => ?_
          by_cases hk : k = k₀
          · subst hk
            rw [Matrix.updateCol_self]
            simp [M, k₀, u, hgk]
          · rw [Matrix.updateCol_ne hk]
        have hUpd2 : (M t g').updateCol k₀ v = M t g'' := by
          refine Matrix.ext fun i k => ?_
          by_cases hk : k = k₀
          · subst hk
            rw [Matrix.updateCol_self]
            simp [M, k₀, v, g'']
          · rw [Matrix.updateCol_ne hk]
            simp [M, g'', Function.update_of_ne hk]
        have hUpdSum : M (t + 1) g' =
            (M t g').updateCol k₀ (u + (MvPolynomial.C s : MvPolynomial (Fin n × Fin n) ℂ[X]) • v) := by
          refine Matrix.ext fun i k => ?_
          by_cases hk : k = k₀
          · subst hk
            rw [Matrix.updateCol_self]
            simp only [M, k₀, Nat.lt_succ_self, ↓reduceIte, hgk,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v, j']
            exact rankMat_add_scalar_inl x₀ s hh a (f i) j
          · rw [Matrix.updateCol_ne hk]
            have hlt_iff : k.val < t + 1 ↔ k.val < t := by
              have hne : k.val ≠ t := fun hval => hk (Fin.ext hval)
              omega
            simp [M, hlt_iff]
        rw [hUpdSum, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hUpd1, hUpd2]
        exact Iₐ.add_mem (ih hle g') (Iₐ.mul_mem_left (MvPolynomial.C s) (ih hle g''))
  have hMm : M mSz g = (rankMat (x₀ + Matrix.scalar (Fin n) s) h a).submatrix f g := by
    refine Matrix.ext fun i k => ?_
    simp [M, k.isLt]
  rw [← hMm]
  exact hstep mSz le_rfl g

/-- Scalar-shift invariance of `hessIdeal`: `hessIdeal (x₀ + s I) h = hessIdeal x₀ h`. -/
private lemma hessIdeal_add_scalar {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ[X]) (s : ℂ[X])
    {h : Fin n → Fin n} (hh : IsHessenberg h) :
    hessIdeal (x₀ + Matrix.scalar (Fin n) s) h = hessIdeal x₀ h := by
  refine le_antisymm (hessIdeal_add_scalar_le x₀ s hh) ?_
  have hback : (x₀ + Matrix.scalar (Fin n) s) + Matrix.scalar (Fin n) (-s) = x₀ := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  have hle := hessIdeal_add_scalar_le (x₀ + Matrix.scalar (Fin n) s) (-s) hh
  rwa [hback] at hle

/-- For `k = 1`, `sheetLine n μ c` is `(nilMat n μ).map C` plus a scalar multiple of the identity. -/
private lemma sheetLine_eq_nil_add_scalar_of_k_eq_one {n : ℕ} (c : Fin 1 → ℂ) (μ : Fin 1 → ℕ → ℕ)
    (hJ : IsJordanData n 1 c μ) :
    sheetLine n μ c =
      (nilMat n μ).map Polynomial.C + Matrix.scalar (Fin n) (Polynomial.C (c 0) * Polynomial.X) := by
  have hbs : blockSize n μ 0 = n := by
    have hsum := hJ.2.2.2.2.1
    simpa using hsum
  have hoff : offset n μ 0 = 0 := by
    unfold offset
    have hfilt : (Finset.univ.filter (· < (0 : Fin 1))) = ∅ := by
      ext j
      simp
    rw [hfilt, Finset.sum_empty]
  refine Matrix.ext fun a b => ?_
  simp only [sheetLine, Matrix.add_apply, Matrix.map_apply, Matrix.scalar_apply, ssMat,
    Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp [hoff, hbs, a.isLt, add_comm]
  · simp [hab]

/-- The generic `n × n` matrix over `MvPolynomial (Fin n × Fin n) ℂ`. -/
private noncomputable def genMatC (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
  fun i j => MvPolynomial.X (i, j)

/-- The rank matrix over `MvPolynomial (Fin n × Fin n) ℂ` for a constant matrix `x₀`. -/
private noncomputable def rankMatC {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → Fin n)
    (a : Fin n) :
    Matrix (Fin n) (Fin (a.val + 1) ⊕ Fin ((h a).val + 1)) (MvPolynomial (Fin n × Fin n) ℂ) :=
  fun r col => match col with
    | Sum.inl j => ((x₀.map MvPolynomial.C : Matrix (Fin n) (Fin n)
        (MvPolynomial (Fin n × Fin n) ℂ)) * genMatC n) r (Fin.castLE (Nat.succ_le_of_lt a.isLt) j)
    | Sum.inr j => genMatC n r (Fin.castLE (Nat.succ_le_of_lt (h a).isLt) j)

/-- The Hessenberg ideal over `MvPolynomial (Fin n × Fin n) ℂ` for a constant matrix `x₀`. -/
private noncomputable def hessIdealC {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → Fin n) :
    Ideal (MvPolynomial (Fin n × Fin n) ℂ) :=
  ⨆ a : Fin n, Ideal.span
    {m | ∃ (f : Fin ((h a).val + 2) → Fin n)
      (g : Fin ((h a).val + 2) → Fin (a.val + 1) ⊕ Fin ((h a).val + 1)),
      m = ((rankMatC x₀ h a).submatrix f g).det}

private lemma map_genMatC (n : ℕ) :
    (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])).mapMatrix (genMatC n) = genMat n := by
  refine Matrix.ext fun i j => ?_
  simp [genMatC, genMat]

private lemma map_rankMatC {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → Fin n)
    (a : Fin n) :
    (rankMatC x₀ h a).map (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])) =
      rankMat (x₀.map Polynomial.C) h a := by
  refine Matrix.ext fun r col => ?_
  cases col with
  | inl j =>
    simp [rankMatC, rankMat, genMatC, genMat, Matrix.mul_apply, map_sum, map_mul]
  | inr j =>
    simp [rankMatC, rankMat, genMatC, genMat]

/-- For a constant matrix `x₀.map Polynomial.C`, `hessIdeal` is extended from `hessIdealC x₀ h`. -/
private lemma hessIdeal_map_C {n : ℕ} (x₀ : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → Fin n) :
    hessIdeal (x₀.map Polynomial.C) h =
      Ideal.map (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])) (hessIdealC x₀ h) := by
  unfold hessIdeal hessIdealC
  rw [Ideal.map_iSup]
  refine iSup_congr fun a => ?_
  rw [Ideal.map_span]
  congr 1
  ext m
  simp only [Set.mem_image]
  constructor
  · rintro ⟨f, g, rfl⟩
    refine ⟨((rankMatC x₀ h a).submatrix f g).det, ⟨f, g, rfl⟩, ?_⟩
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    have hEntry := congrFun (congrFun (map_rankMatC x₀ h a) (f i)) (g j)
    simpa [Matrix.map_apply, Matrix.submatrix_apply] using hEntry
  · rintro ⟨m₀, ⟨f, g, rfl⟩, rfl⟩
    refine ⟨f, g, ?_⟩
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    have hEntry := congrFun (congrFun (map_rankMatC x₀ h a) (f i)) (g j)
    simpa [Matrix.map_apply, Matrix.submatrix_apply] using hEntry

/-- `ℂ`-algebra isomorphism `MvPolynomial (Fin n × Fin n) ℂ[X] ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n × Fin n) ℂ)`. -/
private noncomputable def polyRingEquiv (n : ℕ) :
    MvPolynomial (Fin n × Fin n) ℂ[X] ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n × Fin n) ℂ) :=
  (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).symm.trans
    (MvPolynomial.optionEquivLeft ℂ (Fin n × Fin n))

private lemma polyRingEquiv_X (n : ℕ) (ij : Fin n × Fin n) :
    polyRingEquiv n (MvPolynomial.X ij) = Polynomial.C (MvPolynomial.X ij) := by
  have h1 : (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).symm (MvPolynomial.X ij) =
      MvPolynomial.X (some ij) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.optionEquivRight_X_some]
  simp [polyRingEquiv, h1]

private lemma polyRingEquiv_C_C (n : ℕ) (z : ℂ) :
    polyRingEquiv n (MvPolynomial.C (Polynomial.C z)) = Polynomial.C (MvPolynomial.C z) := by
  have h1 : (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).symm
      (MvPolynomial.C (Polynomial.C z)) = MvPolynomial.C z := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.optionEquivRight_C]
  simp [polyRingEquiv, h1]

private lemma polyRingEquiv_C_X (n : ℕ) :
    polyRingEquiv n (MvPolynomial.C Polynomial.X) = Polynomial.X := by
  have h1 : (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).symm
      (MvPolynomial.C Polynomial.X) = MvPolynomial.X none := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin n × Fin n)).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.optionEquivRight_X_none]
  simp [polyRingEquiv, h1]

private lemma polyRingEquiv_map_C {n : ℕ} (a : MvPolynomial (Fin n × Fin n) ℂ) :
    polyRingEquiv n (MvPolynomial.map Polynomial.C a) = Polynomial.C a := by
  let lhs : MvPolynomial (Fin n × Fin n) ℂ →+* Polynomial (MvPolynomial (Fin n × Fin n) ℂ) :=
    (polyRingEquiv n).toRingHom.comp (MvPolynomial.map Polynomial.C)
  have hEq : lhs = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change polyRingEquiv n (MvPolynomial.map Polynomial.C (MvPolynomial.C z)) =
        Polynomial.C (MvPolynomial.C z)
      rw [MvPolynomial.map_C, polyRingEquiv_C_C]
    · intro ij
      change polyRingEquiv n (MvPolynomial.map Polynomial.C (MvPolynomial.X ij)) =
        Polynomial.C (MvPolynomial.X ij)
      rw [MvPolynomial.map_X, polyRingEquiv_X]
  exact RingHom.congr_fun hEq a

private lemma polyRingEquiv_C {n : ℕ} (p : ℂ[X]) :
    polyRingEquiv n (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p := by
  let lhs : ℂ[X] →+* Polynomial (MvPolynomial (Fin n × Fin n) ℂ) :=
    (polyRingEquiv n).toRingHom.comp MvPolynomial.C
  have hEq : lhs = Polynomial.mapRingHom MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro z
      change polyRingEquiv n (MvPolynomial.C (Polynomial.C z)) =
        Polynomial.map MvPolynomial.C (Polynomial.C z)
      rw [polyRingEquiv_C_C, Polynomial.map_C]
    · change polyRingEquiv n (MvPolynomial.C Polynomial.X) =
        Polynomial.map MvPolynomial.C Polynomial.X
      rw [polyRingEquiv_C_X, Polynomial.map_X]
  exact RingHom.congr_fun hEq p

private lemma polyRingEquiv_genMat_det (n : ℕ) :
    polyRingEquiv n (genMat n).det = Polynomial.C (genMatC n).det := by
  rw [← map_genMatC n, ← RingHom.map_det, polyRingEquiv_map_C]

/-- Membership in `Ideal.map (MvPolynomial.map Polynomial.C) I₀` is equivalent to every
polynomial coefficient under `polyRingEquiv n` belonging to `I₀`. -/
private lemma mem_map_C_iff {n : ℕ} (I₀ : Ideal (MvPolynomial (Fin n × Fin n) ℂ))
    (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    f ∈ Ideal.map (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])) I₀ ↔
      ∀ d : ℕ, (polyRingEquiv n f).coeff d ∈ I₀ := by
  let K₀ : Ideal (Polynomial (MvPolynomial (Fin n × Fin n) ℂ)) :=
    { carrier := {P | ∀ d : ℕ, P.coeff d ∈ I₀}
      add_mem' := fun ha hb d => by rw [Polynomial.coeff_add]; exact I₀.add_mem (ha d) (hb d)
      zero_mem' := fun d => by simp
      smul_mem' := fun Q P hP d => by
        change (Q * P).coeff d ∈ I₀
        rw [Polynomial.coeff_mul]
        exact I₀.sum_mem fun x _ => I₀.mul_mem_left (Q.coeff x.1) (hP x.2) }
  constructor
  · intro hf
    have hle : Ideal.map (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])) I₀ ≤
        Ideal.comap (polyRingEquiv n).toRingHom K₀ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change ∀ d : ℕ, (polyRingEquiv n (MvPolynomial.map Polynomial.C a)).coeff d ∈ I₀
      intro d
      rw [polyRingEquiv_map_C, Polynomial.coeff_C]
      split_ifs
      · exact ha
      · exact I₀.zero_mem
    exact hle hf
  · intro hf
    have hsum : polyRingEquiv n f =
        ∑ d ∈ (polyRingEquiv n f).support,
          Polynomial.C ((polyRingEquiv n f).coeff d) * Polynomial.X ^ d := by
      simpa [Polynomial.sum] using (Polynomial.sum_C_mul_X_pow_eq (polyRingEquiv n f)).symm
    have hpre : f = ∑ d ∈ (polyRingEquiv n f).support,
        MvPolynomial.map Polynomial.C ((polyRingEquiv n f).coeff d) *
          (MvPolynomial.C Polynomial.X) ^ d := by
      apply (polyRingEquiv n).injective
      calc polyRingEquiv n f
        _ = ∑ d ∈ (polyRingEquiv n f).support,
              Polynomial.C ((polyRingEquiv n f).coeff d) * Polynomial.X ^ d := hsum
        _ = polyRingEquiv n (∑ d ∈ (polyRingEquiv n f).support,
              MvPolynomial.map Polynomial.C ((polyRingEquiv n f).coeff d) *
                (MvPolynomial.C Polynomial.X) ^ d) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [map_mul, map_pow, polyRingEquiv_map_C, polyRingEquiv_C_X]
    rw [hpre]
    refine Ideal.sum_mem _ fun d _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hf d))

/-- Saturation of an extended ideal `Ideal.map (MvPolynomial.map Polynomial.C) I₀` acts
coefficientwise under `polyRingEquiv n`. -/
private lemma mem_saturation_map_C_iff {n : ℕ} (I₀ : Ideal (MvPolynomial (Fin n × Fin n) ℂ))
    (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    f ∈ saturation (Ideal.map (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])) I₀) ↔
      ∀ d : ℕ, (polyRingEquiv n f).coeff d ∈
        Ideal.comap (algebraMap _ (Localization.Away (genMatC n).det))
          (Ideal.map (algebraMap _ (Localization.Away (genMatC n).det)) I₀) := by
  have hJ₀ : ∀ a : MvPolynomial (Fin n × Fin n) ℂ,
      a ∈ Ideal.comap (algebraMap _ (Localization.Away (genMatC n).det))
          (Ideal.map (algebraMap _ (Localization.Away (genMatC n).det)) I₀) ↔
        ∃ r : ℕ, (genMatC n).det ^ r * a ∈ I₀ := by
    intro a
    rw [Ideal.mem_comap,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (genMatC n).det)]
    constructor
    · rintro ⟨m, ⟨r, rfl⟩, hm⟩; exact ⟨r, hm⟩
    · rintro ⟨r, hr⟩; exact ⟨(genMatC n).det ^ r, ⟨r, rfl⟩, hr⟩
  rw [mem_saturation_iff]
  constructor
  · rintro ⟨r, hr⟩ d
    rw [mem_map_C_iff] at hr
    rw [hJ₀]
    refine ⟨r, ?_⟩
    have hcd := hr d
    rw [map_mul, map_pow, polyRingEquiv_genMat_det, ← map_pow, Polynomial.coeff_C_mul] at hcd
    exact hcd
  · intro hf
    have hcoeff : ∀ d : ℕ, ∃ r : ℕ, (genMatC n).det ^ r * (polyRingEquiv n f).coeff d ∈ I₀ :=
      fun d => (hJ₀ _).mp (hf d)
    choose r hr using hcoeff
    let N : ℕ := (polyRingEquiv n f).support.sup r
    refine ⟨N, ?_⟩
    rw [mem_map_C_iff]
    intro d
    rw [map_mul, map_pow, polyRingEquiv_genMat_det, ← map_pow, Polynomial.coeff_C_mul]
    by_cases hd : d ∈ (polyRingEquiv n f).support
    · have hle : r d ≤ N := Finset.le_sup hd
      have hpow : (genMatC n).det ^ N = (genMatC n).det ^ (N - r d) * (genMatC n).det ^ (r d) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, mul_assoc]
      exact I₀.mul_mem_left _ (hr d)
    · have hzero : (polyRingEquiv n f).coeff d = 0 := Polynomial.notMem_support_iff.mp hd
      rw [hzero, mul_zero]
      exact I₀.zero_mem

/-- For any ideal `I₀` of `MvPolynomial (Fin n × Fin n) ℂ`, the saturation of its extension to
`MvPolynomial (Fin n × Fin n) ℂ[X]` defines a flat `ℂ[X]`-algebra. -/
private lemma flat_saturation_map_C {n : ℕ} (I₀ : Ideal (MvPolynomial (Fin n × Fin n) ℂ)) :
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸
        saturation (Ideal.map (MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X])) I₀)) := by
  let J₀ : Ideal (MvPolynomial (Fin n × Fin n) ℂ) :=
    Ideal.comap (algebraMap _ (Localization.Away (genMatC n).det))
      (Ideal.map (algebraMap _ (Localization.Away (genMatC n).det)) I₀)
  refine flat_quotient_of_C_mul_mem _ fun p hp f hpf => ?_
  rw [mem_saturation_map_C_iff] at hpf ⊢
  let q : MvPolynomial (Fin n × Fin n) ℂ →+* (MvPolynomial (Fin n × Fin n) ℂ ⧸ J₀) :=
    Ideal.Quotient.mk J₀
  let P : Polynomial (MvPolynomial (Fin n × Fin n) ℂ ⧸ J₀) :=
    Polynomial.map (q.comp MvPolynomial.C) p
  let F : Polynomial (MvPolynomial (Fin n × Fin n) ℂ ⧸ J₀) :=
    Polynomial.map q (polyRingEquiv n f)
  have hPF : P * F = 0 := by
    ext d
    have hd : (polyRingEquiv n (MvPolynomial.C p * f)).coeff d ∈ J₀ := hpf d
    rw [map_mul, polyRingEquiv_C] at hd
    have hq0 : q ((Polynomial.map MvPolynomial.C p * polyRingEquiv n f).coeff d) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hd
    have hmap : Polynomial.map q (Polynomial.map MvPolynomial.C p * polyRingEquiv n f) = P * F := by
      rw [Polynomial.map_mul, Polynomial.map_map]
    rw [← Polynomial.coeff_map, hmap] at hq0
    simpa using hq0
  have hFzero : F = 0 := by
    by_contra hFne
    have hdeg_coeff : (P * F).coeff (p.natDegree + F.natDegree) =
        P.coeff p.natDegree * F.coeff F.natDegree := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_single (p.natDegree, F.natDegree) ?_ ?_
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hgt : p.natDegree < x.1 ∨ F.natDegree < x.2 := by
          by_contra hle
          push Not at hle
          exact hne (Prod.ext (by omega) (by omega))
        rcases hgt with h1 | h2
        · have hP0 : P.coeff x.1 = 0 := by
            rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt h1, map_zero]
          rw [hP0, zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
      · intro hnot
        simp at hnot
    have hprod0 : P.coeff p.natDegree * F.coeff F.natDegree = 0 := by
      rw [← hdeg_coeff, hPF, Polynomial.coeff_zero]
    have hPlead : P.coeff p.natDegree = q (MvPolynomial.C p.leadingCoeff) := by
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
      rfl
    have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hFlead0 : F.coeff F.natDegree = 0 := by
      have hmul := congrArg (fun z => q (MvPolynomial.C p.leadingCoeff⁻¹) * z) hprod0
      simp only [mul_zero, hPlead, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlead_ne, map_one,
        one_mul] at hmul
      exact hmul
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne hFlead0
  intro d
  have hqd : q ((polyRingEquiv n f).coeff d) = 0 := by
    have := congrArg (fun Q => Q.coeff d) hFzero
    simpa [F] using this
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hqd

/-- Family 1: Flatness for all single-eigenvalue / nilpotent Jordan data (`k ≤ 1`). -/
private lemma flat_of_k_le_one {n k : ℕ} (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ)
    (hJ : IsJordanData n k c μ) (h : Fin n → Fin n) (hh : IsHessenberg h) (hk : k ≤ 1) :
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · have hn0 : n = 0 := by
      have hsum := hJ.2.2.2.2.1
      simpa using hsum.symm
    subst hn0
    exact flat_of_full (sheetLine 0 μ c) h (fun a => Fin.elim0 a)
  · rw [sheetLine_eq_nil_add_scalar_of_k_eq_one c μ hJ,
      hessIdeal_add_scalar ((nilMat n μ).map Polynomial.C) _ hh,
      hessIdeal_map_C (nilMat n μ) h]
    exact flat_saturation_map_C (hessIdealC (nilMat n μ) h)

/-! ### Family 3: Low-Rank Cases (`n ≤ 2`), Including the `t`-Dependent Minimal Sheet -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Explicit Jordan data and sheet line for `n = 2, k = 2`. -/
private lemma jordan_two_two_sheetLine (c : Fin 2 → ℂ) (μ : Fin 2 → ℕ → ℕ)
    (hJ : IsJordanData 2 2 c μ) :
    sheetLine 2 μ c = Matrix.of ![![Polynomial.C (c 0) * Polynomial.X, 1],
      ![0, Polynomial.C (c 1) * Polynomial.X]] := by
  have hpos0 : 0 < μ 0 0 := hJ.2.2.1 0
  have hpos1 : 0 < μ 1 0 := hJ.2.2.1 1
  have hbs_def : ∀ i : Fin 2, blockSize 2 μ i = μ i 0 + μ i 1 := fun i => by
    simp [blockSize, Finset.sum_range_succ]
  have hsum : blockSize 2 μ 0 + blockSize 2 μ 1 = 2 := by
    have hs := hJ.2.2.2.2.1
    simpa [Fin.sum_univ_two] using hs
  have hμ00 : μ 0 0 = 1 := by rw [hbs_def 0, hbs_def 1] at hsum; omega
  have hμ01 : μ 0 1 = 0 := by rw [hbs_def 0, hbs_def 1] at hsum; omega
  have hμ10 : μ 1 0 = 1 := by rw [hbs_def 0, hbs_def 1] at hsum; omega
  have hμ11 : μ 1 1 = 0 := by rw [hbs_def 0, hbs_def 1] at hsum; omega
  have hbs0 : blockSize 2 μ 0 = 1 := by rw [hbs_def 0, hμ00, hμ01]
  have hbs1 : blockSize 2 μ 1 = 1 := by rw [hbs_def 1, hμ10, hμ11]
  have hoff0 : offset 2 μ 0 = 0 := by
    unfold offset
    have hfilt : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_empty]
  have hoff1 : offset 2 μ 1 = 1 := by
    unfold offset
    have hfilt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton, hbs0]
  have hlab0 : label 2 μ 0 0 0 = 0 := by
    have hIoo : Finset.Ioo 0 2 = {1} := by decide
    simp [label, hoff0, hIoo, hμ01]
  have hlab1 : label 2 μ 1 0 0 = 1 := by
    have hIoo : Finset.Ioo 0 2 = {1} := by decide
    simp [label, hoff1, hIoo, hμ11]
  have hAdj : ∀ a b : ℕ, Adj 2 μ a b ↔ a = 0 ∧ b = 1 := by
    intro a b
    constructor
    · rintro (⟨i, r, hr, p, _, hp, _, _⟩ | ⟨i, j, r, hr, hij, hi, hj, _, ha, hb⟩)
      · rcases fin2_cases i with rfl | rfl
        · interval_cases r <;> omega
        · interval_cases r <;> omega
      · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · exact absurd hij (lt_irrefl _)
        · interval_cases r
          · rw [hμ00] at ha
            exact ⟨by simpa [hlab0] using ha, by simpa [hlab1] using hb⟩
          · omega
        · simp at hij
        · exact absurd hij (lt_irrefl _)
    · rintro ⟨rfl, rfl⟩
      right
      refine ⟨0, 1, 0, by omega, by decide, by omega, by omega, ?_, ?_, ?_⟩
      · intro l h0l hl1
        rcases fin2_cases l with rfl | rfl <;> simp at h0l hl1
      · simp [hμ00, hlab0]
      · simp [hlab1]
  have hnil : nilMat 2 μ = Matrix.of ![![0, 1], ![0, 0]] := by
    refine Matrix.ext fun i j => ?_
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [nilMat, hAdj]
  have hss : ssMat 2 μ c = Matrix.of ![![c 0, 0], ![0, c 1]] := by
    refine Matrix.ext fun i j => ?_
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [ssMat, Fin.sum_univ_two, hoff0, hoff1, hbs0, hbs1]
  refine Matrix.ext fun i j => ?_
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [sheetLine, hnil, hss]

/-- For `n = 2`, `x = !![C (c 0) * X, 1; 0, C (c 1) * X]`, and `h 0 = 0, h 1 = 1`,
`hessIdeal x h` is the principal ideal generated by
`z₁₀ ^ 2 + C (C (c 0 - c 1) * X) * z₀₀ * z₁₀`. -/
private lemma hessIdeal_two_id (c : Fin 2 → ℂ) (h : Fin 2 → Fin 2)
    (hh0 : h 0 = 0) (hh1 : h 1 = 1) :
    hessIdeal
      (Matrix.of ![![Polynomial.C (c 0) * Polynomial.X, 1],
        ![0, Polynomial.C (c 1) * Polynomial.X]]) h =
      Ideal.span
        {MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) ^ 2 +
          MvPolynomial.C (Polynomial.C (c 0 - c 1) * Polynomial.X) *
            MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) *
            MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))} := by
  let x : Matrix (Fin 2) (Fin 2) ℂ[X] :=
    Matrix.of ![![Polynomial.C (c 0) * Polynomial.X, 1],
      ![0, Polynomial.C (c 1) * Polynomial.X]]
  let m : MvPolynomial (Fin 2 × Fin 2) ℂ[X] :=
    MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) ^ 2 +
      MvPolynomial.C (Polynomial.C (c 0 - c 1) * Polynomial.X) *
        MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) *
        MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))
  have hrm0 : ∀ (r : Fin 2) (col : Fin ((0 : Fin 2).val + 1) ⊕ Fin ((h 0).val + 1)),
      rankMat x h 0 r col =
        match r, col with
        | 0, Sum.inl _ =>
            MvPolynomial.C (Polynomial.C (c 0) * Polynomial.X) * MvPolynomial.X (0, 0) +
              MvPolynomial.X (1, 0)
        | 1, Sum.inl _ =>
            MvPolynomial.C (Polynomial.C (c 1) * Polynomial.X) * MvPolynomial.X (1, 0)
        | 0, Sum.inr _ => MvPolynomial.X (0, 0)
        | 1, Sum.inr _ => MvPolynomial.X (1, 0) := by
    intro r col
    rcases fin2_cases r with rfl | rfl <;> cases col with
    | inl j =>
      have hj : j = 0 := Fin.ext (by have := j.isLt; simp at this; omega)
      subst hj
      simp [rankMat, x, genMat, Matrix.mul_apply, Fin.sum_univ_two]
    | inr j =>
      have hj : j.val = 0 := by
        have hlt := j.isLt
        have h0val : (h 0).val = 0 := congrArg Fin.val hh0
        omega
      have hcast : Fin.castLE (Nat.succ_le_of_lt (h 0).isLt) j = (0 : Fin 2) := Fin.ext hj
      simp [rankMat, genMat, hcast]
  have hdet_core :
      (MvPolynomial.C (Polynomial.C (c 0) * Polynomial.X) * MvPolynomial.X (0, 0) +
          MvPolynomial.X (1, 0)) * MvPolynomial.X (1, 0) -
        MvPolynomial.X (0, 0) *
          (MvPolynomial.C (Polynomial.C (c 1) * Polynomial.X) * MvPolynomial.X (1, 0)) = m := by
    have hsub : (MvPolynomial.C (Polynomial.C (c 0 - c 1) * Polynomial.X) :
          MvPolynomial (Fin 2 × Fin 2) ℂ[X]) =
        MvPolynomial.C (Polynomial.C (c 0) * Polynomial.X) -
          MvPolynomial.C (Polynomial.C (c 1) * Polynomial.X) := by
      rw [map_sub, sub_mul, map_sub]
    dsimp only [m]
    rw [hsub]
    ring
  refine le_antisymm ?_ ?_
  · rw [hessIdeal]
    refine iSup_le fun a => ?_
    rw [Ideal.span_le]
    rintro p ⟨f, g, rfl⟩
    rcases fin2_cases a with rfl | rfl
    · have hsz : (h 0).val + 2 = 2 := by rw [hh0]; rfl
      let f' : Fin 2 → Fin 2 := fun i => f (Fin.cast hsz.symm i)
      let g' : Fin 2 → Fin 1 ⊕ Fin ((h 0).val + 1) := fun i => g (Fin.cast hsz.symm i)
      have hdet_eq : ((rankMat x h 0).submatrix f g).det =
          ((rankMat x h 0).submatrix f' g').det := by
        let e : Fin 2 ≃ Fin ((h 0).val + 2) := finCongr hsz.symm
        have hsubm : (rankMat x h 0).submatrix f' g' =
            ((rankMat x h 0).submatrix f g).submatrix e e := rfl
        rw [hsubm, Matrix.det_submatrix_equiv_self]
      change ((rankMat x h 0).submatrix f g).det ∈ Ideal.span {m}
      rw [hdet_eq, Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply]
      have h0 := hrm0 (f' 0) (g' 0)
      have h1 := hrm0 (f' 0) (g' 1)
      have h2 := hrm0 (f' 1) (g' 0)
      have h3 := hrm0 (f' 1) (g' 1)
      rw [h0, h1, h2, h3]
      rcases fin2_cases (f' 0) with hf0 | hf0 <;> rcases fin2_cases (f' 1) with hf1 | hf1 <;>
        rw [hf0, hf1]
      · cases hg0 : g' 0 <;> cases hg1 : g' 1 <;>
          (dsimp only; convert Ideal.zero_mem (Ideal.span {m}); ring)
      · cases hg0 : g' 0 <;> cases hg1 : g' 1
        · simp
        · dsimp only
          rw [hdet_core]
          exact Ideal.subset_span (Set.mem_singleton m)
        · dsimp only
          have hneg :
              MvPolynomial.X (0, 0) *
                  (MvPolynomial.C (Polynomial.C (c 1) * Polynomial.X) * MvPolynomial.X (1, 0)) -
                (MvPolynomial.C (Polynomial.C (c 0) * Polynomial.X) * MvPolynomial.X (0, 0) +
                  MvPolynomial.X (1, 0)) * MvPolynomial.X (1, 0) = -m := by
            rw [← hdet_core]; ring
          rw [hneg]
          exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_singleton m))
        · simp
      · cases hg0 : g' 0 <;> cases hg1 : g' 1
        · simp
        · dsimp only
          have hneg :
              MvPolynomial.C (Polynomial.C (c 1) * Polynomial.X) * MvPolynomial.X (1, 0) *
                  MvPolynomial.X (0, 0) -
                MvPolynomial.X (1, 0) *
                  (MvPolynomial.C (Polynomial.C (c 0) * Polynomial.X) * MvPolynomial.X (0, 0) +
                    MvPolynomial.X (1, 0)) = -m := by
            rw [← hdet_core]; ring
          rw [hneg]
          exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_singleton m))
        · dsimp only
          have hpos :
              MvPolynomial.X (1, 0) *
                  (MvPolynomial.C (Polynomial.C (c 0) * Polynomial.X) * MvPolynomial.X (0, 0) +
                    MvPolynomial.X (1, 0)) -
                MvPolynomial.C (Polynomial.C (c 1) * Polynomial.X) * MvPolynomial.X (1, 0) *
                  MvPolynomial.X (0, 0) = m := by
            rw [← hdet_core]; ring
          rw [hpos]
          exact Ideal.subset_span (Set.mem_singleton m)
        · simp
      · cases hg0 : g' 0 <;> cases hg1 : g' 1 <;>
          (dsimp only; convert Ideal.zero_mem (Ideal.span {m}); ring)
    · have hzero : ((rankMat x h 1).submatrix f g).det = 0 :=
        submatrix_det_eq_zero_of_lt (rankMat x h 1) f g (by rw [hh1]; decide)
      change ((rankMat x h 1).submatrix f g).det ∈ Ideal.span {m}
      rw [hzero]
      exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem, hessIdeal]
    have hle : Ideal.span
        {p | ∃ (f : Fin ((h 0).val + 2) → Fin 2)
          (g : Fin ((h 0).val + 2) → Fin ((0 : Fin 2).val + 1) ⊕ Fin ((h 0).val + 1)),
          p = ((rankMat x h 0).submatrix f g).det} ≤
        ⨆ b : Fin 2, Ideal.span
          {p | ∃ (f : Fin ((h b).val + 2) → Fin 2)
            (g : Fin ((h b).val + 2) → Fin (b.val + 1) ⊕ Fin ((h b).val + 1)),
            p = ((rankMat x h b).submatrix f g).det} :=
      le_iSup (fun b : Fin 2 => Ideal.span
        {p | ∃ (f : Fin ((h b).val + 2) → Fin 2)
          (g : Fin ((h b).val + 2) → Fin (b.val + 1) ⊕ Fin ((h b).val + 1)),
          p = ((rankMat x h b).submatrix f g).det}) (0 : Fin 2)
    apply hle
    have hsz : (h 0).val + 2 = 2 := by rw [hh0]; rfl
    let e : Fin ((h 0).val + 2) ≃ Fin 2 := finCongr hsz
    let f : Fin ((h 0).val + 2) → Fin 2 := fun i => e i
    let g : Fin ((h 0).val + 2) → Fin ((0 : Fin 2).val + 1) ⊕ Fin ((h 0).val + 1) :=
      fun i => if (e i) = 0 then Sum.inl 0 else Sum.inr ⟨0, Nat.succ_pos _⟩
    refine Ideal.subset_span ⟨f, g, ?_⟩
    have hdet_eq : ((rankMat x h 0).submatrix f g).det =
        ((rankMat x h 0).submatrix (f ∘ e.symm) (g ∘ e.symm)).det := by
      have hsubm : (rankMat x h 0).submatrix (f ∘ e.symm) (g ∘ e.symm) =
          ((rankMat x h 0).submatrix f g).submatrix e.symm e.symm := rfl
      rw [hsubm, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Function.comp_apply, f, g, Equiv.apply_symm_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    rw [hrm0, hrm0, hrm0, hrm0]
    exact hdet_core.symm

/-- Reindexing `Fin 2 × Fin 2` to isolate the variable `(1, 0)` as `none`. -/
private def fin2ProdEquivOptionFin3 : Fin 2 × Fin 2 ≃ Option (Fin 3) where
  toFun
    | (0, 0) => some 0
    | (0, 1) => some 1
    | (1, 0) => none
    | (1, 1) => some 2
  invFun
    | none => (1, 0)
    | some 0 => (0, 0)
    | some 1 => (0, 1)
    | some 2 => (1, 1)
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by
    rintro (_ | i)
    · rfl
    · fin_cases i <;> rfl

/-- `ℂ[X]`-algebra equivalence viewing `MvPolynomial (Fin 2 × Fin 2) ℂ[X]` as univariate
polynomials in `z₁₀` over `S := MvPolynomial (Fin 3) ℂ[X]`. -/
private noncomputable def mvPolyTwoEquiv :
    MvPolynomial (Fin 2 × Fin 2) ℂ[X] ≃ₐ[ℂ[X]] Polynomial (MvPolynomial (Fin 3) ℂ[X]) :=
  (MvPolynomial.renameEquiv ℂ[X] fin2ProdEquivOptionFin3).trans
    (MvPolynomial.optionEquivLeft ℂ[X] (Fin 3))

private lemma mvPolyTwoEquiv_C (p : ℂ[X]) :
    mvPolyTwoEquiv (MvPolynomial.C p) = Polynomial.C (MvPolynomial.C p) := by
  simp [mvPolyTwoEquiv]

private lemma mvPolyTwoEquiv_X00 :
    mvPolyTwoEquiv (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2))) =
      Polynomial.C (MvPolynomial.X (0 : Fin 3)) := by
  simp [mvPolyTwoEquiv, fin2ProdEquivOptionFin3]

private lemma mvPolyTwoEquiv_X01 :
    mvPolyTwoEquiv (MvPolynomial.X ((0 : Fin 2), (1 : Fin 2))) =
      Polynomial.C (MvPolynomial.X (1 : Fin 3)) := by
  simp [mvPolyTwoEquiv, fin2ProdEquivOptionFin3]

private lemma mvPolyTwoEquiv_X10 :
    mvPolyTwoEquiv (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))) = Polynomial.X := by
  simp [mvPolyTwoEquiv, fin2ProdEquivOptionFin3]

private lemma mvPolyTwoEquiv_X11 :
    mvPolyTwoEquiv (MvPolynomial.X ((1 : Fin 2), (1 : Fin 2))) =
      Polynomial.C (MvPolynomial.X (2 : Fin 3)) := by
  simp [mvPolyTwoEquiv, fin2ProdEquivOptionFin3]

/-- Dividing by a monic polynomial over an integral domain reflects multiplication by nonzero constants. -/
private lemma dvd_of_C_mul_dvd_monic {S : Type*} [CommRing S] [IsDomain S]
    {mY q : Polynomial S} (hmY : mY.Monic) {c : S} (hc : c ≠ 0)
    (hdvd : mY ∣ Polynomial.C c * q) : mY ∣ q := by
  have hrem_dvd : mY ∣ Polynomial.C c * (q %ₘ mY) := by
    have hsplit : Polynomial.C c * q =
        Polynomial.C c * (q %ₘ mY) + mY * (Polynomial.C c * (q /ₘ mY)) := by
      calc Polynomial.C c * q
        _ = Polynomial.C c * (q %ₘ mY + mY * (q /ₘ mY)) := by
              rw [Polynomial.modByMonic_add_div q mY]
        _ = Polynomial.C c * (q %ₘ mY) + mY * (Polynomial.C c * (q /ₘ mY)) := by ring
    rw [hsplit] at hdvd
    exact (dvd_add_left (dvd_mul_right mY _)).mp hdvd
  by_cases hrem : q %ₘ mY = 0
  · exact (Polynomial.modByMonic_eq_zero_iff_dvd hmY).mp hrem
  · exfalso
    have hne : Polynomial.C c * (q %ₘ mY) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hrem
    have hle : mY.degree ≤ (Polynomial.C c * (q %ₘ mY)).degree :=
      Polynomial.degree_le_of_dvd hrem_dvd hne
    have hlt : (Polynomial.C c * (q %ₘ mY)).degree < mY.degree := by
      rw [Polynomial.degree_C_mul hc]
      exact Polynomial.degree_modByMonic_lt q hmY
    exact not_lt_of_ge hle hlt

/-- For `mY = Y * (Y + C a)` and `dY = C (z₀₀ z₁₁) - C z₀₁ * Y`, `dY` is a nonzerodivisor
modulo `mY`, so `mY ∣ dY ^ r * q → mY ∣ q`. -/
private lemma dvd_of_det_pow_mul_dvd_two (a : MvPolynomial (Fin 3) ℂ[X]) :
    let mY : Polynomial (MvPolynomial (Fin 3) ℂ[X]) := Polynomial.X * (Polynomial.X + Polynomial.C a)
    let dY : Polynomial (MvPolynomial (Fin 3) ℂ[X]) :=
      Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 2) -
        Polynomial.C (MvPolynomial.X 1) * Polynomial.X
    ∀ (r : ℕ) (q : Polynomial (MvPolynomial (Fin 3) ℂ[X])), mY ∣ dY ^ r * q → mY ∣ q := by
  intro mY dY
  have hd0 : dY.eval 0 ≠ 0 := by
    intro h
    have hev := congrArg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → ℂ[X])) h
    simp [dY] at hev
  have hda : dY.eval (-a) ≠ 0 := by
    intro h
    have hev := congrArg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → ℂ[X])) h
    simp [dY] at hev
  have hstep : ∀ q : Polynomial (MvPolynomial (Fin 3) ℂ[X]), mY ∣ dY * q → mY ∣ q := by
    intro q hmq
    have hX_dvd_dq : Polynomial.X ∣ dY * q := dvd_trans (dvd_mul_right Polynomial.X _) hmq
    have hq0 : q.eval 0 = 0 := by
      have h0 : (dY * q).eval 0 = 0 := by
        obtain ⟨u, hu⟩ := hX_dvd_dq
        simp [hu]
      rw [Polynomial.eval_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hd0
    have hX_dvd_q : Polynomial.X ∣ q := by
      rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]
      exact hq0
    obtain ⟨q₁, rfl⟩ := hX_dvd_q
    have hYa_dvd : (Polynomial.X + Polynomial.C a) ∣ dY * q₁ := by
      have hmul : Polynomial.X * (Polynomial.X + Polynomial.C a) ∣ Polynomial.X * (dY * q₁) := by
        simpa [mY, mul_left_comm] using hmq
      exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hmul
    have hq1a : q₁.eval (-a) = 0 := by
      have ha0 : (dY * q₁).eval (-a) = 0 := by
        obtain ⟨u, hu⟩ := hYa_dvd
        simp [hu]
      rw [Polynomial.eval_mul] at ha0
      exact (mul_eq_zero.mp ha0).resolve_left hda
    have hYa_dvd_q1 : (Polynomial.X + Polynomial.C a) ∣ q₁ := by
      have hsub : Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) := by
        simp [sub_neg_eq_add]
      rw [hsub, Polynomial.dvd_iff_isRoot]
      exact hq1a
    obtain ⟨q₂, rfl⟩ := hYa_dvd_q1
    exact ⟨q₂, by simp [mY, mul_assoc]⟩
  intro r
  induction r with
  | zero =>
    intro q hq
    simpa using hq
  | succ r ih =>
    intro q hq
    rw [pow_succ', mul_assoc] at hq
    exact ih q (hstep (dY ^ r * q) hq)

/-- Family 3: Unconditional flatness for all `n ≤ 2`, including the genuinely `t`-dependent
minimal-sheet family `n = 2, k = 2, h 0 = 0, h 1 = 1`. -/
private lemma flat_of_n_le_two {n k : ℕ} (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ)
    (hJ : IsJordanData n k c μ) (h : Fin n → Fin n) (hh : IsHessenberg h) (hn : n ≤ 2) :
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h)) := by
  interval_cases n
  · exact flat_of_full (sheetLine 0 μ c) h (fun a => Fin.elim0 a)
  · have hk1 : k ≤ 1 := by
      have hsum := hJ.2.2.2.2.1
      have hge : ∀ i : Fin k, 1 ≤ blockSize 1 μ i := fun i => by
        have hp := hJ.2.2.1 i
        simpa [blockSize] using Nat.succ_le_of_lt hp
      have hle : k ≤ ∑ i : Fin k, blockSize 1 μ i := by
        calc k = ∑ _i : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, blockSize 1 μ i := Finset.sum_le_sum fun i _ => hge i
      omega
    exact flat_of_k_le_one c μ hJ h hh hk1
  · by_cases hk1 : k ≤ 1
    · exact flat_of_k_le_one c μ hJ h hh hk1
    · by_cases hh0 : h 0 = 1
      · refine flat_of_full (sheetLine 2 μ c) h fun a => ?_
        rcases fin2_cases a with rfl | rfl
        · simp [hh0]
        · have hle : (1 : ℕ) ≤ (h 1).val := hh.2 1
          have hlt : (h 1).val < 2 := (h 1).isLt
          omega
      · have hk2 : k = 2 := by
          have hsum := hJ.2.2.2.2.1
          have hge : ∀ i : Fin k, 1 ≤ blockSize 2 μ i := fun i => by
            have hp := hJ.2.2.1 i
            have hbs : blockSize 2 μ i = μ i 0 + μ i 1 := by
              simp [blockSize, Finset.sum_range_succ]
            omega
          have hle : k ≤ ∑ i : Fin k, blockSize 2 μ i := by
            calc k = ∑ _i : Fin k, 1 := by simp
              _ ≤ ∑ i : Fin k, blockSize 2 μ i := Finset.sum_le_sum fun i _ => hge i
          omega
        subst hk2
        have h0_eq : h 0 = 0 := by
          have hlt : (h 0).val < 2 := (h 0).isLt
          apply Fin.ext
          have hne : (h 0).val ≠ 1 := fun hv => hh0 (Fin.ext hv)
          omega
        have h1_eq : h 1 = 1 := by
          have hle : (1 : ℕ) ≤ (h 1).val := hh.2 1
          have hlt : (h 1).val < 2 := (h 1).isLt
          exact Fin.ext (by omega)
        rw [jordan_two_two_sheetLine c μ hJ, hessIdeal_two_id c h h0_eq h1_eq]
        let m : MvPolynomial (Fin 2 × Fin 2) ℂ[X] :=
          MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) ^ 2 +
            MvPolynomial.C (Polynomial.C (c 0 - c 1) * Polynomial.X) *
              MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) *
              MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))
        let a : MvPolynomial (Fin 3) ℂ[X] :=
          MvPolynomial.C (Polynomial.C (c 0 - c 1) * Polynomial.X) * MvPolynomial.X (0 : Fin 3)
        let mY : Polynomial (MvPolynomial (Fin 3) ℂ[X]) :=
          Polynomial.X * (Polynomial.X + Polynomial.C a)
        let dY : Polynomial (MvPolynomial (Fin 3) ℂ[X]) :=
          Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 2) -
            Polynomial.C (MvPolynomial.X 1) * Polynomial.X
        have hm_img : mvPolyTwoEquiv m = mY := by
          dsimp only [m, mY, a]
          simp only [map_add, map_mul, map_pow, mvPolyTwoEquiv_C, mvPolyTwoEquiv_X00,
            mvPolyTwoEquiv_X10]
          ring
        have hd_img : mvPolyTwoEquiv (genMat 2).det = dY := by
          rw [Matrix.det_fin_two]
          simp only [genMat, map_sub, map_mul, mvPolyTwoEquiv_X00, mvPolyTwoEquiv_X01,
            mvPolyTwoEquiv_X10, mvPolyTwoEquiv_X11]
          dsimp only [dY]
          rw [map_mul]
        have hsat_eq : saturation (Ideal.span {m}) = Ideal.span {m} := by
          ext f
          rw [mem_saturation_iff]
          constructor
          · rintro ⟨r, hr⟩
            rw [Ideal.mem_span_singleton] at hr ⊢
            have hdvd : mY ∣ dY ^ r * mvPolyTwoEquiv f := by
              obtain ⟨u, hu⟩ := hr
              refine ⟨mvPolyTwoEquiv u, ?_⟩
              have hmap := congrArg mvPolyTwoEquiv hu
              simpa [map_mul, map_pow, hm_img, hd_img] using hmap
            have hdvd_f : mY ∣ mvPolyTwoEquiv f :=
              dvd_of_det_pow_mul_dvd_two a r (mvPolyTwoEquiv f) hdvd
            obtain ⟨v, hv⟩ := hdvd_f
            refine ⟨mvPolyTwoEquiv.symm v, ?_⟩
            apply mvPolyTwoEquiv.injective
            rw [map_mul, hm_img, AlgEquiv.apply_symm_apply]
            exact hv
          · intro hf
            exact ⟨0, by simpa using hf⟩
        rw [hsat_eq]
        refine flat_quotient_of_C_mul_mem (Ideal.span {m}) fun p hp f hpf => ?_
        rw [Ideal.mem_span_singleton] at hpf ⊢
        have hmY_monic : mY.Monic :=
          Polynomial.monic_X.mul (Polynomial.monic_X_add_C a)
        have hdvd_pf : mY ∣ Polynomial.C (MvPolynomial.C p) * mvPolyTwoEquiv f := by
          obtain ⟨u, hu⟩ := hpf
          refine ⟨mvPolyTwoEquiv u, ?_⟩
          have hmap := congrArg mvPolyTwoEquiv hu
          simpa [map_mul, hm_img, mvPolyTwoEquiv_C] using hmap
        have hdvd_f : mY ∣ mvPolyTwoEquiv f :=
          dvd_of_C_mul_dvd_monic hmY_monic (MvPolynomial.C_ne_zero.mpr hp) hdvd_pf
        obtain ⟨v, hv⟩ := hdvd_f
        refine ⟨mvPolyTwoEquiv.symm v, ?_⟩
        apply mvPolyTwoEquiv.injective
        rw [map_mul, hm_img, AlgEquiv.apply_symm_apply]
        exact hv

/-! ### Main Theorem -/

theorem OMA.solution : OMA.R_arxiv_2501_02639_R1.H1 := by
  intro n k c μ hJ h hh hcase
  rcases hcase with hk | hfull | hn
  · exact flat_of_k_le_one c μ hJ h hh hk
  · exact flat_of_full (sheetLine n μ c) h hfull
  · exact flat_of_n_le_two c μ hJ h hh hn
