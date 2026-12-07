import OMAReductions.R_arxiv_2603_16658_R1

-- Credit: @dynamicwebpaige

namespace OMAProof.BoussinesqL3

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open OMA.S_arxiv_2603_16658 (Space IsTest coordDeriv laplace FiniteEnergy WeakSolution)
open scoped BigOperators ContDiff ENNReal NNReal Convolution

private lemma isTest_mul {φ ψ : Space → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    IsTest (fun x => φ x * ψ x) :=
  ⟨hφ.1.mul hψ.1, hψ.2.mul_left⟩

private lemma isTest_mul_of_contDiff {f φ : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : IsTest φ) :
    IsTest (fun x => f x * φ x) :=
  ⟨hf.mul hφ.1, hφ.2.mul_left⟩

private lemma isTest_sq {φ : Space → ℝ} (hφ : IsTest φ) :
    IsTest (fun x => φ x ^ 2) := by
  simpa [sq] using isTest_mul hφ hφ

private lemma isTest_coordDeriv (i : Fin 3) {φ : Space → ℝ} (hφ : IsTest φ) :
    IsTest (coordDeriv i φ) := by
  refine ⟨?_, ?_⟩
  · have hmn : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω) := by
      change (((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      norm_cast
    have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right hmn
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hfd
  · change HasCompactSupport ((fun L : Space →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) ∘ fderiv ℝ φ)
    exact (hφ.2.fderiv ℝ).comp_left (by simp)

private lemma isTest_laplace {φ : Space → ℝ} (hφ : IsTest φ) :
    IsTest (laplace φ) := by
  have h0 : IsTest (coordDeriv 0 (coordDeriv 0 φ)) := isTest_coordDeriv 0 (isTest_coordDeriv 0 hφ)
  have h1 : IsTest (coordDeriv 1 (coordDeriv 1 φ)) := isTest_coordDeriv 1 (isTest_coordDeriv 1 hφ)
  have h2 : IsTest (coordDeriv 2 (coordDeriv 2 φ)) := isTest_coordDeriv 2 (isTest_coordDeriv 2 hφ)
  have heq : laplace φ = fun x =>
      coordDeriv 0 (coordDeriv 0 φ) x + coordDeriv 1 (coordDeriv 1 φ) x +
        coordDeriv 2 (coordDeriv 2 φ) x := by
    ext x
    unfold laplace
    rw [Fin.sum_univ_three]
  rw [heq]
  exact ⟨(h0.1.add h1.1).add h2.1, (h0.2.add h1.2).add h2.2⟩

private lemma isTest_translate_sub {ρ : Space → ℝ} (hρ : IsTest ρ) (x : Space) :
    IsTest (fun y => ρ (x - y)) := by
  refine ⟨hρ.1.comp (contDiff_const.sub contDiff_id), ?_⟩
  have hK : IsCompact ((Homeomorph.subLeft x).symm '' tsupport ρ) :=
    hρ.2.isCompact.image (Homeomorph.subLeft x).symm.continuous
  refine HasCompactSupport.of_support_subset_isCompact hK fun y hy => ?_
  have hmem : x - y ∈ tsupport ρ := subset_tsupport ρ hy
  refine ⟨x - y, hmem, ?_⟩
  simp [Homeomorph.subLeft]

private lemma coordDeriv_mul {f g : Space → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => f y * g y) x =
      coordDeriv i f x * g x + f x * coordDeriv i g x := by
  unfold coordDeriv
  have h := ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) x) (Pi.single i (1 : ℝ)) =
    (fderiv ℝ f x) (Pi.single i (1 : ℝ)) * g x + f x * (fderiv ℝ g x) (Pi.single i (1 : ℝ))
  rw [h]
  simp [mul_comm, add_comm]

private lemma coordDeriv_sq {f : Space → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => f y ^ 2) x = 2 * f x * coordDeriv i f x := by
  have h : (fun y => f y ^ 2) = (fun y => f y * f y) := by
    ext y
    ring
  rw [h, coordDeriv_mul hf hf]
  ring

private lemma coordDeriv_translate_sub {ρ : Space → ℝ} (hρ : Differentiable ℝ ρ)
    (i : Fin 3) (x y : Space) :
    coordDeriv i (fun z => ρ (x - z)) y = -coordDeriv i ρ (x - y) := by
  unfold coordDeriv
  have hsub : HasFDerivAt (fun z : Space => x - z) (-(ContinuousLinearMap.id ℝ Space)) y := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have h := ((hρ (x - y)).hasFDerivAt.comp y hsub).fderiv
  change (fderiv ℝ (ρ ∘ HSub.hSub x) y) (Pi.single i (1 : ℝ)) =
    -(fderiv ℝ ρ (x - y)) (Pi.single i (1 : ℝ))
  rw [h]
  simp

private lemma coordDeriv_const_smul_comp {f : Space → ℝ} (hf : Differentiable ℝ f)
    (c : ℝ) (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => f (c • y)) x = c * coordDeriv i f (c • x) := by
  unfold coordDeriv
  have hsmul : HasFDerivAt (fun y : Space => c • y) (c • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul c
  have h := ((hf (c • x)).hasFDerivAt.comp x hsmul).fderiv
  change (fderiv ℝ (f ∘ HSMul.hSMul c) x) (Pi.single i (1 : ℝ)) =
    c * (fderiv ℝ f (c • x)) (Pi.single i (1 : ℝ))
  rw [h]
  simp

private lemma pointwise_convective_id {f χ : Space → ℝ} (hf : Differentiable ℝ f)
    (hχ : Differentiable ℝ χ) (j : Fin 3) (x : Space) :
    f x * coordDeriv j (fun y => f y * χ y ^ 2) x =
      (1 / 2 : ℝ) * coordDeriv j (fun y => f y ^ 2 * χ y ^ 2) x +
        f x ^ 2 * χ x * coordDeriv j χ x := by
  have hχ2 : Differentiable ℝ (fun y => χ y ^ 2) := hχ.pow 2
  have hf2 : Differentiable ℝ (fun y => f y ^ 2) := hf.pow 2
  rw [coordDeriv_mul hf hχ2, coordDeriv_mul hf2 hχ2, coordDeriv_sq hf, coordDeriv_sq hχ]
  ring

private lemma isTest_bdd {φ : Space → ℝ} (hφ : IsTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, |φ x| ≤ C := by
  have hbdd : BddAbove (Set.range fun x : Space => ‖φ x‖) :=
    hφ.1.continuous.norm.bddAbove_range_of_hasCompactSupport (hφ.2.comp_left norm_zero)
  rcases hbdd with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx : ‖φ x‖ ≤ C := hC ⟨x, rfl⟩
  exact le_trans (by simpa [Real.norm_eq_abs] using hx) (le_max_left _ _)

private lemma isTest_integrable_mul_of_locallyIntegrable {f φ : Space → ℝ}
    (hf : LocallyIntegrable f volume) (hφ : IsTest φ) :
    Integrable (fun x => f x * φ x) volume := by
  rcases isTest_bdd hφ with ⟨C, _, hC⟩
  have hintK : IntegrableOn f (tsupport φ) volume := hf.integrableOn_isCompact hφ.2.isCompact
  have hintInd : Integrable ((tsupport φ).indicator (fun x => C * ‖f x‖)) volume :=
    (integrable_indicator_iff hφ.2.isCompact.measurableSet).mpr (hintK.norm.const_mul C)
  refine hintInd.mono' (hf.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  · rw [Set.indicator_of_notMem hx]
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

private lemma integral_neg_mul_laplace {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hf : MemLp f 6 volume)
    (hg : ∀ i : Fin 3, ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv i φ x) = -(∫ x, g i x * φ x))
    {φ : Space → ℝ} (hφ : IsTest φ) :
    (∫ x, -f x * laplace φ x) = ∑ i : Fin 3, ∫ x, g i x * coordDeriv i φ x := by
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hsum : (fun x => -f x * laplace φ x) =
      fun x => ∑ i : Fin 3, -(f x * coordDeriv i (coordDeriv i φ) x) := by
    ext x
    unfold laplace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_neg, hg i (coordDeriv i φ) (isTest_coordDeriv i hφ), neg_neg]
  · intro i _
    exact (isTest_integrable_mul_of_locallyIntegrable hfloc
      (isTest_coordDeriv i (isTest_coordDeriv i hφ))).neg

private lemma one_le_three_div_two : (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) / 2 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma three_div_two_toReal : ((3 : ℝ≥0∞) / 2).toReal = 3 / 2 := by
  rw [ENNReal.toReal_div]
  norm_num

private lemma holderTriple_2_2_1 : ENNReal.HolderTriple 2 2 1 := by
  refine ⟨?_⟩
  have h : ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa using h

private lemma holderTriple_6_3_2 : ENNReal.HolderTriple 6 3 2 := by
  refine ⟨?_⟩
  have h : ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa using h

private lemma holderTriple_6_6_3 : ENNReal.HolderTriple 6 6 3 := by
  refine ⟨?_⟩
  have h : ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa using h

private lemma holderTriple_3_3_32 : ENNReal.HolderTriple 3 3 ((3 : ℝ≥0∞) / 2) := by
  refine ⟨?_⟩
  have h32 : ((3 : ℝ≥0∞) / 2) = (((3 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [h32]
  have h : ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = (((3 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa using h

private lemma holderTriple_2_6_32 : ENNReal.HolderTriple 2 6 ((3 : ℝ≥0∞) / 2) := by
  refine ⟨?_⟩
  have h32 : ((3 : ℝ≥0∞) / 2) = (((3 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [h32]
  have h : ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ = (((3 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa using h

private lemma holderTriple_32_3_1 : ENNReal.HolderTriple ((3 : ℝ≥0∞) / 2) 3 1 := by
  refine ⟨?_⟩
  have h32 : ((3 : ℝ≥0∞) / 2) = (((3 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [h32]
  have h : (((3 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa using h

private lemma eLpNorm_mul_le' {μ : Measure Space} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] {f g : Space → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  change eLpNorm (f • g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ
  exact eLpNorm_smul_le_mul_eLpNorm hg hf

private lemma abs_integral_le_eLpNorm_one {μ : Measure Space} {f : Space → ℝ}
    (hf : Integrable f μ) :
    |∫ x, f x ∂μ| ≤ (eLpNorm f 1 μ).toReal := by
  have h1 : |∫ x, f x ∂μ| ≤ ∫ x, ‖f x‖ ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have h2 : ∫ x, ‖f x‖ ∂μ = (∫⁻ x, ‖f x‖ₑ ∂μ).toReal :=
    integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm, ← h2]
  exact h1

private lemma integrable_mul_of_memLp_holder {μ : Measure Space} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 1] {f g : Space → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x => f x * g x) μ :=
  memLp_one_iff_integrable.mp (hg.mul' hf)

private lemma memLp_sq_three_of_six {μ : Measure Space} {f : Space → ℝ} (hf : MemLp f 6 μ) :
    MemLp (fun x => f x ^ 2) 3 μ := by
  have : ENNReal.HolderTriple 6 6 3 := holderTriple_6_6_3
  simpa [sq] using hf.mul' hf

private lemma eLpNorm_sq_three_le {μ : Measure Space} {f : Space → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => f x ^ 2) 3 μ ≤ eLpNorm f 6 μ * eLpNorm f 6 μ := by
  have : ENNReal.HolderTriple 6 6 3 := holderTriple_6_6_3
  simpa [sq] using eLpNorm_mul_le' (p := 6) (q := 6) (r := 3) hf hf

private lemma memLp_mul_bdd {μ : Measure Space} {p : ℝ≥0∞} {f h : Space → ℝ}
    (hf : MemLp f p μ) (hhm : AEStronglyMeasurable h μ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    MemLp (fun x => f x * h x) p μ := by
  refine hf.of_le_mul (hf.1.mul hhm) (c := max C 0) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (abs_nonneg _)

private lemma eLpNorm_mul_bdd_le {μ : Measure Space} {p : ℝ≥0∞} {f h : Space → ℝ}
    {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    eLpNorm (fun x => f x * h x) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C) (Eventually.of_forall fun x => ?_) p
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

private lemma volume_closedBall_space (r : ℝ) (hr : 0 ≤ r) :
    volume (closedBall (0 : Space) r) =
      ENNReal.ofReal (r ^ 3) * volume (closedBall (0 : Space) 1) := by
  have hfin : Module.finrank ℝ Space = 3 := by
    simp [Space]
  simpa [hfin] using Measure.addHaar_closedBall' volume (0 : Space) hr

private lemma volume_univ_space : volume (Set.univ : Set Space) = ⊤ := by
  by_contra hne
  have hpos : 0 < volume (closedBall (0 : Space) 1) :=
    measure_closedBall_pos volume 0 one_pos
  have hne0 : volume (closedBall (0 : Space) 1) ≠ 0 := hpos.ne'
  have hfin : volume (closedBall (0 : Space) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVpos : 0 < (volume (closedBall (0 : Space) 1)).toReal :=
    ENNReal.toReal_pos hne0 hfin
  set M : ℝ := (volume (Set.univ : Set Space)).toReal / (volume (closedBall (0 : Space) 1)).toReal
  set r : ℝ := max (M + 1) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr0 : 0 ≤ r := by linarith
  have hle : volume (closedBall (0 : Space) r) ≤ volume (Set.univ : Set Space) :=
    measure_mono (subset_univ _)
  rw [volume_closedBall_space r hr0] at hle
  have hreal : r ^ 3 * (volume (closedBall (0 : Space) 1)).toReal ≤
      (volume (Set.univ : Set Space)).toReal := by
    have h1 := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  have hdiv : r ^ 3 ≤ M := (le_div_iff₀ hVpos).mpr hreal
  have hrM : M + 1 ≤ r := le_max_left _ _
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hr3 : r ≤ r ^ 3 := by nlinarith
  linarith

private noncomputable def epsSeq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  unfold epsSeq
  positivity

private lemma tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 0) := by
  unfold epsSeq
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp h

private noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨epsSeq n / 2, epsSeq n, half_pos (epsSeq_pos n), half_lt_self (epsSeq_pos n)⟩

private noncomputable def mollKernel (n : ℕ) : Space → ℝ :=
  (mollBump n).normed volume

private noncomputable def moll (n : ℕ) (f : Space → ℝ) : Space → ℝ :=
  mollKernel n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private lemma mollKernel_isTest (n : ℕ) : IsTest (mollKernel n) :=
  ⟨(mollBump n).contDiff_normed, (mollBump n).hasCompactSupport_normed⟩

private lemma moll_contDiff (n : ℕ) {f : Space → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (moll n f) :=
  (mollBump n).hasCompactSupport_normed.contDiff_convolution_left _ (mollBump n).contDiff_normed hf

private lemma coordDeriv_moll_eq (n : ℕ) {f : Space → ℝ} (hf : LocallyIntegrable f volume)
    (i : Fin 3) (x : Space) :
    coordDeriv i (moll n f) x = ∫ y, coordDeriv i (mollKernel n) (x - y) * f y := by
  have hflip : moll n f = f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] mollKernel n :=
    (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
  have hsupp : HasCompactSupport (mollKernel n) :=
    (mollBump n).hasCompactSupport_normed (μ := volume)
  have hcd : ContDiff ℝ 1 (mollKernel n) := (mollBump n).contDiff_normed (n := 1)
  have hfd := hsupp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hf hcd x
  unfold coordDeriv
  rw [hflip, hfd.fderiv]
  rw [convolution_precompR_apply (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hf
    (hsupp.fderiv ℝ) (hcd.continuous_fderiv one_ne_zero) x (Pi.single i (1 : ℝ))]
  rw [convolution_def]
  simp [smul_eq_mul]

private lemma coordDeriv_moll_of_weakGrad (n : ℕ) {f g : Space → ℝ} {i : Fin 3}
    (hf : LocallyIntegrable f volume)
    (hg : ∀ φ : Space → ℝ, IsTest φ → (∫ x, f x * coordDeriv i φ x) = -(∫ x, g x * φ x))
    (x : Space) :
    coordDeriv i (moll n f) x = moll n g x := by
  rw [coordDeriv_moll_eq n hf i x]
  have hdiff : Differentiable ℝ (mollKernel n) :=
    (mollKernel_isTest n).1.differentiable (by simp)
  have h1 : (fun y => coordDeriv i (mollKernel n) (x - y) * f y) =
      fun y => -(f y * coordDeriv i (fun z => mollKernel n (x - z)) y) := by
    ext y
    rw [coordDeriv_translate_sub hdiff i x y]
    ring
  rw [h1, integral_neg, hg (fun z => mollKernel n (x - z))
    (isTest_translate_sub (mollKernel_isTest n) x), neg_neg]
  unfold moll
  rw [convolution_lsmul_swap]
  congr 1
  ext y
  simp [smul_eq_mul, mul_comm]

private lemma div_moll_eq_zero (n : ℕ) {u : Space → Space}
    (hu : ∀ i : Fin 3, LocallyIntegrable (fun x => u x i) volume)
    (hdiv : ∀ φ : Space → ℝ, IsTest φ → (∫ x, ∑ j : Fin 3, u x j * coordDeriv j φ x) = 0)
    (x : Space) :
    (∑ j : Fin 3, coordDeriv j (moll n (fun y => u y j)) x) = 0 := by
  have hdiff : Differentiable ℝ (mollKernel n) :=
    (mollKernel_isTest n).1.differentiable (by simp)
  have hφ : IsTest (fun z => mollKernel n (x - z)) :=
    isTest_translate_sub (mollKernel_isTest n) x
  have hstep : (∑ j : Fin 3, coordDeriv j (moll n (fun y => u y j)) x) =
      -(∑ j : Fin 3, ∫ y, u y j * coordDeriv j (fun z => mollKernel n (x - z)) y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordDeriv_moll_eq n (hu j) j x, ← integral_neg]
    congr 1
    ext y
    rw [coordDeriv_translate_sub hdiff j x y]
    ring
  rw [hstep, ← integral_finsetSum]
  · rw [hdiv _ hφ, neg_zero]
  · intro j _
    exact isTest_integrable_mul_of_locallyIntegrable (hu j) (isTest_coordDeriv j hφ)

private lemma lintegral_mollKernel_eq_one (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (mollKernel n t) ∂volume = 1 := by
  unfold mollKernel
  have hnonneg : 0 ≤ᵐ[volume] (mollBump n).normed volume :=
    Eventually.of_forall fun t => (mollBump n).nonneg_normed t
  rw [← ofReal_integral_eq_lintegral_ofReal (mollBump n).integrable_normed hnonneg,
    (mollBump n).integral_normed, ENNReal.ofReal_one]

private lemma lintegral_rpow_convolution_le (n : ℕ) {p : ℝ} (hp : 1 < p)
    {F : Space → Space → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t) ^ p) ≤
      ∫⁻ t, ENNReal.ofReal (mollKernel n t) * (∫⁻ x, F x t ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := by
      rw [div_le_one hp0]
      exact hp.le
    linarith
  have hb : 0 ≤ 1 / p := by positivity
  have hab : (1 - 1 / p) + (1 / p) = 1 := by ring
  have hρm : Measurable (fun t : Space => ENNReal.ofReal (mollKernel n t)) :=
    (mollBump n).continuous_normed.measurable.ennreal_ofReal
  have hpt : ∀ x : Space,
      (∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t) ^ p ≤
        ∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t ^ p := by
    intro x
    have hFx : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
    have hrew : (fun t => ENNReal.ofReal (mollKernel n t) * F x t) =
        fun t => (ENNReal.ofReal (mollKernel n t)) ^ (1 - 1 / p) *
          (ENNReal.ofReal (mollKernel n t) * F x t ^ p) ^ (1 / p) := by
      ext t
      rw [ENNReal.mul_rpow_of_nonneg _ _ hb, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg (1 - 1 / p) (1 / p) ha hb, hab, ENNReal.rpow_one,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hhold : (∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t) ≤
        (∫⁻ t, ENNReal.ofReal (mollKernel n t)) ^ (1 - 1 / p) *
          (∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t ^ p) ^ (1 / p) := by
      rw [hrew]
      exact ENNReal.lintegral_mul_norm_pow_le hρm.aemeasurable
        (hρm.mul (hFx.pow_const p)).aemeasurable ha hb hab
    rw [lintegral_mollKernel_eq_one n, ENNReal.one_rpow, one_mul] at hhold
    calc (∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t) ^ p
        ≤ ((∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hhold hp0.le
      _ = ∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc (∫⁻ x, (∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t) ^ p)
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (mollKernel n t) * F x t ^ p :=
        lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (mollKernel n t) * F x t ^ p := by
        apply lintegral_lintegral_swap
        exact ((hρm.comp measurable_snd).mul (hF.pow_const p)).aemeasurable
    _ = ∫⁻ t, ENNReal.ofReal (mollKernel n t) * (∫⁻ x, F x t ^ p) := by
        refine lintegral_congr fun t => ?_
        have hFt : Measurable (fun x : Space => F x t ^ p) :=
          (hF.comp (measurable_id.prodMk measurable_const)).pow_const p
        exact lintegral_const_mul _ hFt

private lemma moll_congr_ae (n : ℕ) {f g : Space → ℝ} (hfg : f =ᵐ[volume] g) (x : Space) :
    moll n f x = moll n g x := by
  have h := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := mollKernel n) (f' := mollKernel n) EventuallyEq.rfl hfg
  exact congrFun h x

private lemma eLpNorm_moll_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : Space → ℝ} (hf : MemLp f p volume) :
    eLpNorm (moll n f) p volume ≤ eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real : 1 < p.toReal := by
    have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hp1
    simpa using this
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  set f' : Space → ℝ := hf.1.mk f
  have hff' : f =ᵐ[volume] f' := hf.1.ae_eq_mk
  have hf'm : Measurable f' := hf.1.stronglyMeasurable_mk.measurable
  have hρm : Measurable (fun t : Space => ENNReal.ofReal (mollKernel n t)) :=
    (mollBump n).continuous_normed.measurable.ennreal_ofReal
  have hpt : ∀ x : Space,
      ‖moll n f x‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (mollKernel n t) * ‖f' (x - t)‖ₑ := by
    intro x
    rw [moll_congr_ae n hff' x]
    unfold moll
    rw [convolution_lsmul]
    calc ‖∫ t, mollKernel n t • f' (x - t)‖ₑ
        ≤ ∫⁻ t, ‖mollKernel n t • f' (x - t)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t, ENNReal.ofReal (mollKernel n t) * ‖f' (x - t)‖ₑ := by
          refine lintegral_congr fun t => ?_
          rw [smul_eq_mul, enorm_mul]
          unfold mollKernel
          rw [Real.enorm_eq_ofReal ((mollBump n).nonneg_normed t)]
  have hFmeas : Measurable (Function.uncurry fun x t : Space => ‖f' (x - t)‖ₑ) :=
    (hf'm.comp (measurable_fst.sub measurable_snd)).enorm
  have hlint : (∫⁻ x, ‖moll n f x‖ₑ ^ p.toReal) ≤ ∫⁻ x, ‖f' x‖ₑ ^ p.toReal := by
    calc (∫⁻ x, ‖moll n f x‖ₑ ^ p.toReal)
        ≤ ∫⁻ x, (∫⁻ t, ENNReal.ofReal (mollKernel n t) * ‖f' (x - t)‖ₑ) ^ p.toReal :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hp_pos.le
      _ ≤ ∫⁻ t, ENNReal.ofReal (mollKernel n t) * (∫⁻ x, ‖f' (x - t)‖ₑ ^ p.toReal) :=
          lintegral_rpow_convolution_le n hp_real hFmeas
      _ = ∫⁻ t, ENNReal.ofReal (mollKernel n t) * (∫⁻ x, ‖f' x‖ₑ ^ p.toReal) := by
          refine lintegral_congr fun t => ?_
          congr 1
          exact lintegral_sub_right_eq_self (fun x => ‖f' x‖ₑ ^ p.toReal) t
      _ = (∫⁻ t, ENNReal.ofReal (mollKernel n t)) * (∫⁻ x, ‖f' x‖ₑ ^ p.toReal) := by
          exact lintegral_mul_const _ hρm
      _ = ∫⁻ x, ‖f' x‖ₑ ^ p.toReal := by
          rw [lintegral_mollKernel_eq_one n, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top,
    eLpNorm_congr_ae hff', eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  exact ENNReal.rpow_le_rpow hlint (by positivity)

private lemma memLp_moll (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : Space → ℝ} (hf : MemLp f p volume) :
    MemLp (moll n f) p volume := by
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable hp1.le
  refine ⟨(moll_contDiff n hloc).continuous.aestronglyMeasurable, ?_⟩
  exact (eLpNorm_moll_le n hp1 hp_top hf).trans_lt hf.2

private lemma tendsto_eLpNorm_translate_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : Space → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun t : Space => eLpNorm (fun x => f (x - t) - f x) p volume) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  let g : Space → C(Space, Space) := fun t =>
    ⟨fun x => x - t, continuous_id.sub continuous_const⟩
  have hg_cont : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst)
  have hg_tend : Tendsto g (𝓝 0) (𝓝 (ContinuousMap.id Space)) := by
    have h0 : g 0 = ContinuousMap.id Space := by
      ext x
      simp [g]
    rw [← h0]
    exact hg_cont.tendsto 0
  have hmp : ∀ t : Space, MeasurePreserving (g t) volume volume := fun t =>
    measurePreserving_sub_right volume t
  have hlp : Tendsto
      (fun t : Space => Lp.compMeasurePreserving (g t) (hmp t) (hf.toLp f))
      (𝓝 0) (𝓝 (Lp.compMeasurePreserving (ContinuousMap.id Space) (.id volume) (hf.toLp f))) :=
    Filter.Tendsto.compMeasurePreservingLp tendsto_const_nhds hg_tend hmp (.id volume) hp_top
  have hid : Lp.compMeasurePreserving (ContinuousMap.id Space) (.id volume) (hf.toLp f) =
      hf.toLp f := by
    change Lp.compMeasurePreserving id (.id volume) (hf.toLp f) = hf.toLp f
    simp
  rw [hid] at hlp
  have hedist : Tendsto
      (fun t : Space => edist (Lp.compMeasurePreserving (g t) (hmp t) (hf.toLp f)) (hf.toLp f))
      (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def, edist_self] using (continuous_edist.tendsto (hf.toLp f, hf.toLp f)).comp
      (hlp.prodMk_nhds tendsto_const_nhds)
  refine hedist.congr fun t => ?_
  rw [Lp.toLp_compMeasurePreserving hf (hmp t), Lp.edist_toLp_toLp]
  rfl

private lemma tendsto_eLpNorm_moll_sub {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : Space → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => moll n f x - f x) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real : 1 < p.toReal := by
    have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hp1
    simpa using this
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  set f' : Space → ℝ := hf.1.mk f
  have hff' : f =ᵐ[volume] f' := hf.1.ae_eq_mk
  have hf'm : Measurable f' := hf.1.stronglyMeasurable_mk.measurable
  have hf' : MemLp f' p volume := hf.ae_eq hff'
  have hf'loc : LocallyIntegrable f' volume := hf'.locallyIntegrable hp1.le
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have htr := tendsto_eLpNorm_translate_sub hp1.le hp_top hf'
  have hnhds : {t : Space | eLpNorm (fun x => f' (x - t) - f' x) p volume < δ} ∈ 𝓝 (0 : Space) :=
    htr.eventually (gt_mem_nhds hδ)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨η, hη_pos, hη⟩
  have hev : ∀ᶠ n : ℕ in atTop, epsSeq n < η :=
    tendsto_epsSeq.eventually (gt_mem_nhds hη_pos)
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hρm : Measurable (fun t : Space => ENNReal.ofReal (mollKernel n t)) :=
    (mollBump n).continuous_normed.measurable.ennreal_ofReal
  have hpt : ∀ x : Space,
      ‖moll n f x - f' x‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (mollKernel n t) * ‖f' (x - t) - f' x‖ₑ := by
    intro x
    rw [moll_congr_ae n hff' x]
    have hconv : Integrable (fun t => mollKernel n t * f' (x - t)) volume := by
      have hce := ((mollBump n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (mollBump n).continuous_normed hf'loc x
      simpa [mollKernel, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hce.integrable
    have hconst : Integrable (fun t => mollKernel n t * f' x) volume :=
      (mollBump n).integrable_normed.mul_const (f' x)
    have hsub_eq : moll n f' x - f' x = ∫ t, mollKernel n t * (f' (x - t) - f' x) := by
      have h1 : f' x = ∫ t, mollKernel n t * f' x := by
        rw [integral_mul_const]
        unfold mollKernel
        rw [(mollBump n).integral_normed, one_mul]
      unfold moll
      rw [convolution_lsmul]
      simp_rw [smul_eq_mul]
      conv_lhs => rhs; rw [h1]
      rw [← integral_sub hconv hconst]
      congr 1
      ext t
      ring
    rw [hsub_eq]
    calc ‖∫ t, mollKernel n t * (f' (x - t) - f' x)‖ₑ
        ≤ ∫⁻ t, ‖mollKernel n t * (f' (x - t) - f' x)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t, ENNReal.ofReal (mollKernel n t) * ‖f' (x - t) - f' x‖ₑ := by
          refine lintegral_congr fun t => ?_
          rw [enorm_mul]
          unfold mollKernel
          rw [Real.enorm_eq_ofReal ((mollBump n).nonneg_normed t)]
  have hFmeas : Measurable (Function.uncurry fun x t : Space => ‖f' (x - t) - f' x‖ₑ) :=
    ((hf'm.comp (measurable_fst.sub measurable_snd)).sub (hf'm.comp measurable_fst)).enorm
  have hlint : (∫⁻ x, ‖moll n f x - f' x‖ₑ ^ p.toReal) ≤ δ ^ p.toReal := by
    calc (∫⁻ x, ‖moll n f x - f' x‖ₑ ^ p.toReal)
        ≤ ∫⁻ x, (∫⁻ t, ENNReal.ofReal (mollKernel n t) * ‖f' (x - t) - f' x‖ₑ) ^ p.toReal :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hp_pos.le
      _ ≤ ∫⁻ t, ENNReal.ofReal (mollKernel n t) * (∫⁻ x, ‖f' (x - t) - f' x‖ₑ ^ p.toReal) :=
          lintegral_rpow_convolution_le n hp_real hFmeas
      _ ≤ ∫⁻ t, ENNReal.ofReal (mollKernel n t) * δ ^ p.toReal := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ Function.support (mollKernel n)
          · have hball : t ∈ ball (0 : Space) (epsSeq n) := by
              rwa [mollKernel, (mollBump n).support_normed_eq] at ht
            have hballη : t ∈ ball (0 : Space) η := ball_subset_ball (hN n hn).le hball
            have hlt : eLpNorm (fun x => f' (x - t) - f' x) p volume < δ := hη hballη
            have hpow : (∫⁻ x, ‖f' (x - t) - f' x‖ₑ ^ p.toReal) ≤ δ ^ p.toReal := by
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top] at hlt
              calc (∫⁻ x, ‖f' (x - t) - f' x‖ₑ ^ p.toReal)
                  = ((∫⁻ x, ‖f' (x - t) - f' x‖ₑ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
                      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
                _ ≤ δ ^ p.toReal := ENNReal.rpow_le_rpow hlt.le hp_pos.le
            gcongr
          · simp only [Function.mem_support, not_not] at ht
            simp [ht]
      _ = (∫⁻ t, ENNReal.ofReal (mollKernel n t)) * δ ^ p.toReal := by
          exact lintegral_mul_const _ hρm
      _ = δ ^ p.toReal := by
          rw [lintegral_mollKernel_eq_one n, one_mul]
  have hae : (fun x => moll n f x - f x) =ᵐ[volume] (fun x => moll n f x - f' x) := by
    filter_upwards [hff'] with x hx
    simp [hx]
  rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  calc (∫⁻ x, ‖moll n f x - f' x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (δ ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = δ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma tendsto_toReal_eLpNorm_moll_sub {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : Space → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun n : ℕ => (eLpNorm (fun x => moll n f x - f x) p volume).toReal) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_moll_sub hp1 hp_top hf
  simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private lemma ae_eq_zero_of_weakGrad_ae_zero {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hf : MemLp f 6 volume)
    (hg_weak : ∀ i : Fin 3, ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv i φ x) = -(∫ x, g i x * φ x))
    (hg_zero : ∀ i : Fin 3, g i =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 := by
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hmoll_zero : ∀ n : ℕ, ∀ x : Space, moll n f x = 0 := by
    intro n
    have hdiff : Differentiable ℝ (moll n f) :=
      (moll_contDiff n hfloc).differentiable (by simp)
    have hfd_zero : ∀ x : Space, fderiv ℝ (moll n f) x = 0 := by
      intro x
      ext v
      have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      rw [hv, map_sum]
      simp only [map_smul, zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci : coordDeriv i (moll n f) x = 0 := by
        rw [coordDeriv_moll_of_weakGrad n hfloc (hg_weak i) x,
          moll_congr_ae n (hg_zero i) x]
        unfold moll
        simp
      change v i • coordDeriv i (moll n f) x = 0
      simp [hci]
    have hconst : ∀ x : Space, moll n f x = moll n f 0 := by
      intro x
      have hnorm := convex_univ.norm_image_sub_le_of_norm_fderiv_le (C := 0)
        (fun y _ => hdiff y) (fun y _ => by simp [hfd_zero y]) (mem_univ 0) (mem_univ x)
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      exact hnorm
    have hc0 : moll n f 0 = 0 := by
      by_contra hc
      have hmem : MemLp (moll n f) 6 volume := memLp_moll n (by norm_num) (by simp) hf
      have hlt : eLpNorm (moll n f) 6 volume < ⊤ := hmem.2
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)] at hlt
      have hval : (∫⁻ x : Space, ‖moll n f x‖ₑ ^ (6 : ℝ≥0∞).toReal) = ⊤ := by
        have hconst_fn : (fun x : Space => ‖moll n f x‖ₑ ^ (6 : ℝ≥0∞).toReal) =
            fun _ => ‖moll n f 0‖ₑ ^ (6 : ℝ) := by
          ext x
          rw [hconst x]
          norm_num
        rw [hconst_fn, lintegral_const, volume_univ_space]
        have hne : ‖moll n f 0‖ₑ ^ (6 : ℝ) ≠ 0 := by
          have h1 : ‖moll n f 0‖ₑ ≠ 0 := enorm_ne_zero.mpr hc
          exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h1) enorm_ne_top).ne'
        exact ENNReal.mul_top hne
      rw [hval, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl ⊤ hlt
    intro x
    rw [hconst x, hc0]
  have htend := tendsto_eLpNorm_moll_sub (p := 6) (by norm_num) (by simp) hf
  have hconst_eLp : (fun n : ℕ => eLpNorm (fun x => moll n f x - f x) 6 volume) =
      fun _ => eLpNorm f 6 volume := by
    ext n
    have hfun : (fun x => moll n f x - f x) = -f := by
      ext x
      simp [hmoll_zero n x]
    rw [hfun, eLpNorm_neg]
  rw [hconst_eLp] at htend
  have heq : eLpNorm f 6 volume = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact (eLpNorm_eq_zero_iff hf.1 (by norm_num)).mp heq

private noncomputable def cutoffBump : ContDiffBump (0 : Space) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def cutoff (R : ℝ) (x : Space) : ℝ :=
  cutoffBump (R⁻¹ • x)

private lemma cutoff_nonneg (R : ℝ) (x : Space) : 0 ≤ cutoff R x :=
  cutoffBump.nonneg

private lemma cutoff_le_one (R : ℝ) (x : Space) : cutoff R x ≤ 1 :=
  cutoffBump.le_one

private lemma abs_cutoff_le_one (R : ℝ) (x : Space) : |cutoff R x| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg R x)]
  exact cutoff_le_one R x

private lemma cutoff_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R) :
    cutoff R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  change R⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]
  exact hx

private lemma cutoff_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {x : Space} (hx : 2 * R ≤ ‖x‖) :
    cutoff R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  change 2 ≤ R⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hR]
  linarith

private lemma cutoff_isTest {R : ℝ} (hR : 0 < R) : IsTest (cutoff R) := by
  refine ⟨?_, ?_⟩
  · have hlin : ContDiff ℝ ∞ (fun x : Space => R⁻¹ • x) := contDiff_id.const_smul R⁻¹
    exact cutoffBump.contDiff.comp hlin
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2 * R))
      fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    exact hx (cutoff_zero_of_norm_ge hR hlt.le)

private lemma coordDeriv_cutoff_eq (R : ℝ) (i : Fin 3) (x : Space) :
    coordDeriv i (cutoff R) x = R⁻¹ * coordDeriv i cutoffBump (R⁻¹ • x) := by
  have hdiff : Differentiable ℝ (cutoffBump : Space → ℝ) :=
    (cutoffBump.contDiff (n := 1)).differentiable one_ne_zero
  exact coordDeriv_const_smul_comp hdiff R⁻¹ i x

private lemma coordDeriv_cutoff_zero_of_norm_lt {R : ℝ} (hR : 0 < R) {x : Space}
    (hx : ‖x‖ < R) (i : Fin 3) :
    coordDeriv i (cutoff R) x = 0 := by
  have hev : cutoff R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have hmem : ball (0 : Space) R ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [hmem] with y hy
    exact cutoff_one_of_norm_le hR (le_of_lt (by simpa using hy))
  have hfd : fderiv ℝ (cutoff R) x = 0 := by
    rw [hev.fderiv_eq]
    simp
  unfold coordDeriv
  rw [hfd]
  simp

private lemma coordDeriv_cutoff_zero_of_norm_gt {R : ℝ} (hR : 0 < R) {x : Space}
    (hx : 2 * R < ‖x‖) (i : Fin 3) :
    coordDeriv i (cutoff R) x = 0 := by
  have hev : cutoff R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hmem : (closedBall (0 : Space) (2 * R))ᶜ ∈ 𝓝 x :=
      isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using hx)
    filter_upwards [hmem] with y hy
    have hgt : 2 * R < ‖y‖ := by simpa using hy
    exact cutoff_zero_of_norm_ge hR hgt.le
  have hfd : fderiv ℝ (cutoff R) x = 0 := by
    rw [hev.fderiv_eq]
    simp
  unfold coordDeriv
  rw [hfd]
  simp

private lemma exists_cutoff_grad_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ i : Fin 3, ∀ x : Space,
      |coordDeriv i (cutoff R) x| ≤ C / R := by
  have htest : IsTest (cutoffBump : Space → ℝ) := ⟨cutoffBump.contDiff, cutoffBump.hasCompactSupport⟩
  have hbi : ∀ i : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space, |coordDeriv i cutoffBump y| ≤ C :=
    fun i => isTest_bdd (isTest_coordDeriv i htest)
  choose Ci hCi0 hCi using hbi
  let C : ℝ := ∑ i : Fin 3, Ci i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => hCi0 i
  refine ⟨C, hC0, fun R hR i x => ?_⟩
  rw [coordDeriv_cutoff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
  have hle : Ci i ≤ C :=
    Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left ((hCi i (R⁻¹ • x)).trans hle) (inv_nonneg.mpr hR.le)

private lemma tendsto_eLpNorm_tail_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : Space → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun k : ℕ =>
      eLpNorm f p (volume.restrict {x : Space | (k : ℝ) + 1 ≤ ‖x‖})) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let A : ℕ → Set Space := fun k => {x : Space | (k : ℝ) + 1 ≤ ‖x‖}
  have hAmeas : ∀ k : ℕ, MeasurableSet (A k) := fun k =>
    isClosed_le continuous_const continuous_norm |>.measurableSet
  set f' : Space → ℝ := hf.1.mk f
  have hff' : f =ᵐ[volume] f' := hf.1.ae_eq_mk
  have hf'm : Measurable f' := hf.1.stronglyMeasurable_mk.measurable
  have hf' : MemLp f' p volume := hf.ae_eq hff'
  have hbound : (∫⁻ x : Space, ‖f' x‖ₑ ^ p.toReal) ≠ ⊤ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hf'.2).ne
  have hlint : Tendsto
      (fun k : ℕ => ∫⁻ x : Space, (A k).indicator (fun y => ‖f' y‖ₑ ^ p.toReal) x)
      atTop (𝓝 (∫⁻ _ : Space, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => ‖f' x‖ₑ ^ p.toReal) ?_ ?_ hbound ?_
    · intro k
      exact (hf'm.enorm.pow_const p.toReal).indicator (hAmeas k)
    · intro k
      exact Eventually.of_forall fun x => Set.indicator_le_self _ _ x
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor ‖x‖ + 1) fun k hk => ?_
      have hx : x ∉ A k := by
        simp only [A, Set.mem_ofPred_eq, not_le]
        have hfl : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
        have hk' : (Nat.floor ‖x‖ + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact Set.indicator_of_notMem hx _
  simp only [lintegral_zero] at hlint
  have hrpow : Tendsto
      (fun k : ℕ => (∫⁻ x : Space, (A k).indicator (fun y => ‖f' y‖ₑ ^ p.toReal) x) ^ (1 / p.toReal))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hlint
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hrpow
  refine hrpow.congr fun k => ?_
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hff'), eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top,
    lintegral_indicator (hAmeas k)]

private lemma tendsto_viscous_moll {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hf : MemLp f 6 volume) (hg : ∀ i : Fin 3, MemLp (g i) 2 volume)
    (hg_weak : ∀ i : Fin 3, ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv i φ x) = -(∫ x, g i x * φ x))
    {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun n : ℕ => ∑ i : Fin 3,
        ∫ x, g i x * coordDeriv i (fun y => moll n f y * cutoff R y ^ 2) x)
      atTop
      (𝓝 ((∑ i : Fin 3, ∫ x, g i x ^ 2 * cutoff R x ^ 2) +
        2 * ∑ i : Fin 3, ∫ x, g i x * f x * cutoff R x * coordDeriv i (cutoff R) x)) := by
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hχ_test : IsTest (cutoff R) := cutoff_isTest hR
  have hχ_diff : Differentiable ℝ (cutoff R) := hχ_test.1.differentiable (by simp)
  have hχ2_diff : Differentiable ℝ (fun y => cutoff R y ^ 2) := hχ_diff.pow 2
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  rcases isTest_bdd (isTest_coordDeriv i hχ_test) with ⟨Cgrad, hCgrad0, hCgrad⟩
  have hterm1 : Tendsto
      (fun n : ℕ => ∫ x, g i x * moll n (g i) x * cutoff R x ^ 2)
      atTop (𝓝 (∫ x, g i x ^ 2 * cutoff R x ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := tendsto_toReal_eLpNorm_moll_sub (p := 2) (by norm_num) (by simp) (hg i)
    have hbound : Tendsto
        (fun n : ℕ => (eLpNorm (g i) 2 volume).toReal *
          (eLpNorm (fun x => moll n (g i) x - g i x) 2 volume).toReal)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ht)
    rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hm1 : MemLp (moll n (g i)) 2 volume := memLp_moll n (by norm_num) (by simp) (hg i)
    have hint_a : Integrable (fun x => g i x * moll n (g i) x * cutoff R x ^ 2) volume := by
      have hprod : Integrable (fun x => g i x * moll n (g i) x) volume :=
        integrable_mul_of_memLp_holder (hg i) hm1
      refine hprod.norm.mono'
        (hprod.aestronglyMeasurable.mul (hχ_test.1.pow 2).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hsq : |cutoff R x ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [cutoff_nonneg R x, cutoff_le_one R x]
      simpa using mul_le_mul_of_nonneg_left hsq (abs_nonneg (g i x * moll n (g i) x))
    have hint_b : Integrable (fun x => g i x ^ 2 * cutoff R x ^ 2) volume := by
      have hprod : Integrable (fun x => g i x * g i x) volume :=
        integrable_mul_of_memLp_holder (hg i) (hg i)
      refine hprod.norm.mono'
        ((hprod.aestronglyMeasurable.congr (Eventually.of_forall fun x => (sq (g i x)).symm)).mul
          (hχ_test.1.pow 2).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, sq]
      have hsq : |cutoff R x ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [cutoff_nonneg R x, cutoff_le_one R x]
      simpa using mul_le_mul_of_nonneg_left hsq (abs_nonneg (g i x * g i x))
    rw [Real.dist_eq, ← integral_sub hint_a hint_b]
    have hdiff_eq : (fun x => g i x * moll n (g i) x * cutoff R x ^ 2 - g i x ^ 2 * cutoff R x ^ 2) =
        fun x => (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2 := by
      ext x
      ring
    have hint_diff : Integrable (fun x => (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2) volume := by
      rw [← hdiff_eq]
      exact hint_a.sub hint_b
    rw [hdiff_eq]
    have hle1 : |∫ x, (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2| ≤
        (eLpNorm (fun x => (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2) 1 volume).toReal :=
      abs_integral_le_eLpNorm_one hint_diff
    have hle2 : eLpNorm (fun x => (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2) 1 volume ≤
        eLpNorm (g i) 2 volume * eLpNorm (fun x => moll n (g i) x - g i x) 2 volume := by
      calc eLpNorm (fun x => (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2) 1 volume
          ≤ ENNReal.ofReal 1 * eLpNorm (fun x => g i x * (moll n (g i) x - g i x)) 1 volume :=
            eLpNorm_mul_bdd_le fun x => by
              rw [abs_of_nonneg (sq_nonneg _)]
              nlinarith [cutoff_nonneg R x, cutoff_le_one R x]
        _ = eLpNorm (fun x => g i x * (moll n (g i) x - g i x)) 1 volume := by simp
        _ ≤ eLpNorm (g i) 2 volume * eLpNorm (fun x => moll n (g i) x - g i x) 2 volume :=
            eLpNorm_mul_le' (hg i).1 (hm1.sub (hg i)).1
    have hle3 : (eLpNorm (fun x => (g i x * (moll n (g i) x - g i x)) * cutoff R x ^ 2) 1 volume).toReal ≤
        (eLpNorm (g i) 2 volume).toReal *
          (eLpNorm (fun x => moll n (g i) x - g i x) 2 volume).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hg i).2.ne (hm1.sub (hg i)).2.ne) hle2
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hlt
    exact (hle1.trans hle3).trans_lt hlt
  have hterm2 : Tendsto
      (fun n : ℕ => ∫ x, g i x * moll n f x * cutoff R x * coordDeriv i (cutoff R) x)
      atTop (𝓝 (∫ x, g i x * f x * cutoff R x * coordDeriv i (cutoff R) x)) := by
    let B : Set Space := closedBall (0 : Space) (2 * R)
    have hBfin : volume B < ⊤ := measure_closedBall_lt_top
    have ht := tendsto_toReal_eLpNorm_moll_sub (p := 6) (by norm_num) (by simp) hf
    let K : ℝ := Cgrad * (eLpNorm (g i) 2 volume).toReal * ((volume B) ^ (1 / 3 : ℝ)).toReal
    have hK0 : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbound : Tendsto
        (fun n : ℕ => K * (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hm6 : MemLp (moll n f) 6 volume := memLp_moll n (by norm_num) (by simp) hf
    have hprod_int : ∀ h : Space → ℝ, MemLp h 6 volume →
        Integrable (fun x => g i x * h x * cutoff R x * coordDeriv i (cutoff R) x) volume := by
      intro h hh
      have hψ : IsTest (fun x => cutoff R x * coordDeriv i (cutoff R) x) :=
        isTest_mul hχ_test (isTest_coordDeriv i hχ_test)
      have hloc : LocallyIntegrable (fun x => g i x * h x) volume := by
        refine locallyIntegrable_iff.mpr fun K hK => ?_
        have : IsFiniteMeasure (volume.restrict K) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
        have hh2 : MemLp h 2 (volume.restrict K) :=
          (hh.restrict K).mono_exponent (by norm_num)
        exact integrable_mul_of_memLp_holder ((hg i).restrict K) hh2
      simpa [mul_assoc] using isTest_integrable_mul_of_locallyIntegrable hloc hψ
    have hint_a := hprod_int (moll n f) hm6
    have hint_b := hprod_int f hf
    rw [Real.dist_eq, ← integral_sub hint_a hint_b]
    have hdiff_eq :
        (fun x => g i x * moll n f x * cutoff R x * coordDeriv i (cutoff R) x -
          g i x * f x * cutoff R x * coordDeriv i (cutoff R) x) =
        fun x => g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x) := by
      ext x
      ring
    have hint_sub_full : Integrable
        (fun x => g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x))
        volume := by
      rw [← hdiff_eq]
      exact hint_a.sub hint_b
    rw [hdiff_eq]
    have hsupp_zero : ∀ x ∉ B,
        g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x) = 0 := by
      intro x hx
      have hgt : 2 * R < ‖x‖ := by simpa [B] using hx
      rw [cutoff_zero_of_norm_ge hR hgt.le]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero]
    have hle1 : |∫ x in B, g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x)| ≤
        (eLpNorm (fun x => g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x))
          1 (volume.restrict B)).toReal :=
      abs_integral_le_eLpNorm_one hint_sub_full.integrableOn
    have hle2 : eLpNorm (fun x => g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x))
        1 (volume.restrict B) ≤
        ENNReal.ofReal Cgrad * eLpNorm (g i) 2 volume *
          (volume B) ^ (1 / 3 : ℝ) * eLpNorm (fun x => moll n f x - f x) 6 volume := by
      have hsub1 := eLpNorm_mul_bdd_le (μ := volume.restrict B) (p := 1)
        (f := fun x => g i x * (moll n f x - f x))
        (h := fun x => cutoff R x * coordDeriv i (cutoff R) x) (C := Cgrad) fun x => by
          rw [abs_mul]
          calc |cutoff R x| * |coordDeriv i (cutoff R) x|
              ≤ 1 * Cgrad := mul_le_mul (abs_cutoff_le_one R x) (hCgrad x) (abs_nonneg _) zero_le_one
            _ = Cgrad := one_mul _
      have hsub2 : eLpNorm (fun x => g i x * (moll n f x - f x)) 1 (volume.restrict B) ≤
          eLpNorm (g i) 2 (volume.restrict B) *
            eLpNorm (fun x => moll n f x - f x) 2 (volume.restrict B) :=
        eLpNorm_mul_le' ((hg i).1.restrict) ((hm6.sub hf).1.restrict)
      have hsub3 : eLpNorm (fun x => moll n f x - f x) 2 (volume.restrict B) ≤
          eLpNorm (fun x => moll n f x - f x) 6 (volume.restrict B) *
            (volume B) ^ (1 / 3 : ℝ) := by
        have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
          (f := fun x => moll n f x - f x) (p := 2) (q := 6) (by norm_num) ((hm6.sub hf).1.restrict)
        have hexp : (1 : ℝ) / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal = 1 / 3 := by norm_num
        rw [hexp, Measure.restrict_apply_univ] at hcmp
        exact hcmp
      have hsub4 : eLpNorm (g i) 2 (volume.restrict B) ≤ eLpNorm (g i) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hsub5 : eLpNorm (fun x => moll n f x - f x) 6 (volume.restrict B) ≤
          eLpNorm (fun x => moll n f x - f x) 6 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      calc eLpNorm (fun x => g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x))
            1 (volume.restrict B)
          ≤ ENNReal.ofReal Cgrad *
              eLpNorm (fun x => g i x * (moll n f x - f x)) 1 (volume.restrict B) := hsub1
        _ ≤ ENNReal.ofReal Cgrad *
              (eLpNorm (g i) 2 (volume.restrict B) *
                eLpNorm (fun x => moll n f x - f x) 2 (volume.restrict B)) := by gcongr
        _ ≤ ENNReal.ofReal Cgrad *
              (eLpNorm (g i) 2 volume *
                (eLpNorm (fun x => moll n f x - f x) 6 volume * (volume B) ^ (1 / 3 : ℝ))) := by
              gcongr
              exact hsub3.trans (by gcongr)
        _ = ENNReal.ofReal Cgrad * eLpNorm (g i) 2 volume *
              (volume B) ^ (1 / 3 : ℝ) * eLpNorm (fun x => moll n f x - f x) 6 volume := by
              ring
    have hfin_rhs : ENNReal.ofReal Cgrad * eLpNorm (g i) 2 volume *
        (volume B) ^ (1 / 3 : ℝ) * eLpNorm (fun x => moll n f x - f x) 6 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hg i).2.ne) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin.ne))
        (hm6.sub hf).2.ne
    have hle3 : (eLpNorm (fun x => g i x * (moll n f x - f x) * (cutoff R x * coordDeriv i (cutoff R) x))
        1 (volume.restrict B)).toReal ≤
        K * (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal := by
      have htr := ENNReal.toReal_mono hfin_rhs hle2
      simpa [K, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCgrad0, mul_assoc] using htr
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at hlt
    exact (hle1.trans hle3).trans_lt hlt
  have hcomb := hterm1.add (hterm2.const_mul 2)
  refine hcomb.congr fun n => ?_
  have hm_diff : Differentiable ℝ (moll n f) := (moll_contDiff n hfloc).differentiable (by simp)
  have hm1 : MemLp (moll n (g i)) 2 volume := memLp_moll n (by norm_num) (by simp) (hg i)
  have hm6 : MemLp (moll n f) 6 volume := memLp_moll n (by norm_num) (by simp) hf
  have h1 : Integrable (fun x => g i x * moll n (g i) x * cutoff R x ^ 2) volume := by
    have hprod := integrable_mul_of_memLp_holder (hg i) hm1
    refine hprod.norm.mono'
      (hprod.aestronglyMeasurable.mul (hχ_test.1.pow 2).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hsq : |cutoff R x ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [cutoff_nonneg R x, cutoff_le_one R x]
    simpa using mul_le_mul_of_nonneg_left hsq (abs_nonneg (g i x * moll n (g i) x))
  have h2 : Integrable (fun x => 2 * (g i x * moll n f x * cutoff R x * coordDeriv i (cutoff R) x)) volume := by
    have hψ : IsTest (fun x => cutoff R x * coordDeriv i (cutoff R) x) :=
      isTest_mul hχ_test (isTest_coordDeriv i hχ_test)
    have hloc : LocallyIntegrable (fun x => g i x * moll n f x) volume := by
      refine locallyIntegrable_iff.mpr fun K hK => ?_
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact integrable_mul_of_memLp_holder ((hg i).restrict K)
        ((hm6.restrict K).mono_exponent (p := 2) (by norm_num))
    simpa [mul_assoc] using (isTest_integrable_mul_of_locallyIntegrable hloc hψ).const_mul 2
  rw [← integral_const_mul, ← integral_add h1 h2]
  congr 1
  ext x
  rw [coordDeriv_mul hm_diff hχ2_diff, coordDeriv_sq hχ_diff,
    coordDeriv_moll_of_weakGrad n hfloc (hg_weak i) x]
  ring

private lemma tendsto_convective_moll {f : Space → ℝ} {g : Fin 3 → Space → ℝ} {u : Space → Space}
    (hf : MemLp f 6 volume) (hg : ∀ j : Fin 3, MemLp (g j) 2 volume)
    (hg_weak : ∀ j : Fin 3, ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv j φ x) = -(∫ x, g j x * φ x))
    (hu3 : ∀ j : Fin 3, MemLp (fun x => u x j) 3 volume)
    (hdiv : ∀ φ : Space → ℝ, IsTest φ → (∫ x, ∑ j : Fin 3, u x j * coordDeriv j φ x) = 0)
    {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun n : ℕ => ∑ j : Fin 3,
        ∫ x, f x * u x j * coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x)
      atTop
      (𝓝 (∑ j : Fin 3, ∫ x, u x j * f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x)) := by
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hχ_test : IsTest (cutoff R) := cutoff_isTest hR
  have hχ_diff : Differentiable ℝ (cutoff R) := hχ_test.1.differentiable (by simp)
  have hχ2_diff : Differentiable ℝ (fun y => cutoff R y ^ 2) := hχ_diff.pow 2
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
  have : ENNReal.HolderTriple 6 3 2 := holderTriple_6_3_2
  have : ENNReal.HolderTriple 6 6 3 := holderTriple_6_6_3
  have : ENNReal.HolderTriple 3 3 ((3 : ℝ≥0∞) / 2) := holderTriple_3_3_32
  have : ENNReal.HolderTriple 2 6 ((3 : ℝ≥0∞) / 2) := holderTriple_2_6_32
  let B : Set Space := closedBall (0 : Space) (2 * R)
  have hBfin : volume B < ⊤ := measure_closedBall_lt_top
  have hrew : ∀ n : ℕ,
      (∑ j : Fin 3, ∫ x, f x * u x j * coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) =
      (∑ j : Fin 3, ∫ x, (f x - moll n f x) * u x j *
          coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) +
      (∑ j : Fin 3, ∫ x, u x j * moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x) := by
    intro n
    have hm_cd : ContDiff ℝ ∞ (moll n f) := moll_contDiff n hfloc
    have hm_diff : Differentiable ℝ (moll n f) := hm_cd.differentiable (by simp)
    have htest1 : IsTest (fun y => moll n f y * cutoff R y ^ 2) :=
      isTest_mul_of_contDiff hm_cd (isTest_sq hχ_test)
    have htest2 : IsTest (fun y => moll n f y ^ 2 * cutoff R y ^ 2) :=
      isTest_mul_of_contDiff (hm_cd.pow 2) (isTest_sq hχ_test)
    have hm6 : MemLp (moll n f) 6 volume := memLp_moll n (by norm_num) (by simp) hf
    have hdiv_zero :
        (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (fun y => moll n f y ^ 2 * cutoff R y ^ 2) x) = 0 := by
      rw [← integral_finsetSum]
      · exact hdiv _ htest2
      · intro j _
        exact isTest_integrable_mul_of_locallyIntegrable
          ((hu3 j).locallyIntegrable (by norm_num)) (isTest_coordDeriv j htest2)
    have hpart2 :
        (∑ j : Fin 3, ∫ x, moll n f x * u x j *
          coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) =
        ∑ j : Fin 3, ∫ x, u x j * moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x := by
      have hterm : ∀ j : Fin 3,
          (∫ x, moll n f x * u x j * coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) =
          (1 / 2 : ℝ) * (∫ x, u x j * coordDeriv j (fun y => moll n f y ^ 2 * cutoff R y ^ 2) x) +
          ∫ x, u x j * moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x := by
        intro j
        have hi1 : Integrable (fun x => (1 / 2 : ℝ) *
            (u x j * coordDeriv j (fun y => moll n f y ^ 2 * cutoff R y ^ 2) x)) volume :=
          (isTest_integrable_mul_of_locallyIntegrable
            ((hu3 j).locallyIntegrable (by norm_num)) (isTest_coordDeriv j htest2)).const_mul _
        have hi2 : Integrable (fun x => u x j * moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x) volume := by
          have hψ : IsTest (fun x => moll n f x ^ 2 * (cutoff R x * coordDeriv j (cutoff R) x)) :=
            isTest_mul_of_contDiff (hm_cd.pow 2) (isTest_mul hχ_test (isTest_coordDeriv j hχ_test))
          simpa [mul_assoc] using isTest_integrable_mul_of_locallyIntegrable
            ((hu3 j).locallyIntegrable (by norm_num)) hψ
        rw [← integral_const_mul, ← integral_add hi1 hi2]
        congr 1
        ext x
        have hid := pointwise_convective_id hm_diff hχ_diff j x
        calc moll n f x * u x j * coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x
            = u x j * (moll n f x * coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) := by ring
          _ = u x j * ((1 / 2 : ℝ) * coordDeriv j (fun y => moll n f y ^ 2 * cutoff R y ^ 2) x +
                moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x) := by rw [hid]
          _ = (1 / 2 : ℝ) * (u x j * coordDeriv j (fun y => moll n f y ^ 2 * cutoff R y ^ 2) x) +
                u x j * moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv_zero, mul_zero, zero_add]
    rw [← hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiA : Integrable (fun x => (f x - moll n f x) * u x j *
        coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) volume := by
      have hfu : MemLp (fun x => (f x - moll n f x) * u x j) 2 volume :=
        (hu3 j).mul' (hf.sub hm6)
      exact isTest_integrable_mul_of_locallyIntegrable
        (hfu.locallyIntegrable (by norm_num)) (isTest_coordDeriv j htest1)
    have hiB : Integrable (fun x => moll n f x * u x j *
        coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) volume := by
      have hmu : MemLp (fun x => moll n f x * u x j) 2 volume := (hu3 j).mul' hm6
      exact isTest_integrable_mul_of_locallyIntegrable
        (hmu.locallyIntegrable (by norm_num)) (isTest_coordDeriv j htest1)
    rw [← integral_add hiA hiB]
    congr 1
    ext x
    ring
  simp_rw [hrew]
  rw [← zero_add (∑ j : Fin 3, ∫ x, u x j * f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x)]
  refine Tendsto.add ?_ ?_
  · have hzero : (0 : ℝ) = ∑ _j : Fin 3, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    rcases isTest_bdd (isTest_coordDeriv j hχ_test) with ⟨Cgrad, hCgrad0, hCgrad⟩
    have ht := tendsto_toReal_eLpNorm_moll_sub (p := 6) (by norm_num) (by simp) hf
    let K : ℝ := (eLpNorm (fun x => u x j) 3 volume).toReal *
      ((eLpNorm (g j) 2 volume).toReal +
        2 * Cgrad * (eLpNorm f 6 volume).toReal * ((volume B) ^ (1 / 3 : ℝ)).toReal)
    have hK0 : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbound : Tendsto
        (fun n : ℕ => K * (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hm_cd : ContDiff ℝ ∞ (moll n f) := moll_contDiff n hfloc
    have hm_diff : Differentiable ℝ (moll n f) := hm_cd.differentiable (by simp)
    have hm6 : MemLp (moll n f) 6 volume := memLp_moll n (by norm_num) (by simp) hf
    have hmg2 : MemLp (moll n (g j)) 2 volume := memLp_moll n (by norm_num) (by simp) (hg j)
    have hdiff_u : MemLp (fun x => (f x - moll n f x) * u x j) 2 volume :=
      (hu3 j).mul' (hf.sub hm6)
    have hsplit : (fun x => (f x - moll n f x) * u x j *
        coordDeriv j (fun y => moll n f y * cutoff R y ^ 2) x) =
      fun x => ((f x - moll n f x) * u x j) * (moll n (g j) x * cutoff R x ^ 2) +
        2 * (((f x - moll n f x) * u x j * moll n f x) * (cutoff R x * coordDeriv j (cutoff R) x)) := by
      ext x
      rw [coordDeriv_mul hm_diff hχ2_diff, coordDeriv_sq hχ_diff,
        coordDeriv_moll_of_weakGrad n hfloc (hg_weak j) x]
      ring
    have hi1 : Integrable (fun x => ((f x - moll n f x) * u x j) *
        (moll n (g j) x * cutoff R x ^ 2)) volume := by
      have hm_b : MemLp (fun x => moll n (g j) x * cutoff R x ^ 2) 2 volume :=
        memLp_mul_bdd hmg2 (hχ_test.1.pow 2).continuous.aestronglyMeasurable (C := 1) fun x => by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [cutoff_nonneg R x, cutoff_le_one R x]
      exact integrable_mul_of_memLp_holder hdiff_u hm_b
    have hi2 : Integrable (fun x => 2 * (((f x - moll n f x) * u x j * moll n f x) *
        (cutoff R x * coordDeriv j (cutoff R) x))) volume := by
      have hψ : IsTest (fun x => cutoff R x * coordDeriv j (cutoff R) x) :=
        isTest_mul hχ_test (isTest_coordDeriv j hχ_test)
      have h32 : MemLp (fun x => (f x - moll n f x) * u x j * moll n f x) ((3 : ℝ≥0∞) / 2) volume :=
        hm6.mul' hdiff_u
      exact (isTest_integrable_mul_of_locallyIntegrable
        (h32.locallyIntegrable one_le_three_div_two) hψ).const_mul 2
    rw [Real.dist_eq, sub_zero, hsplit, integral_add hi1 hi2]
    have hnorm_sub : eLpNorm (fun x => f x - moll n f x) 6 volume =
        eLpNorm (fun x => moll n f x - f x) 6 volume := by
      have hneg : (fun x => moll n f x - f x) = -(fun x => f x - moll n f x) := by
        ext x
        simp
      rw [hneg, eLpNorm_neg]
    have hb1 : |∫ x, ((f x - moll n f x) * u x j) * (moll n (g j) x * cutoff R x ^ 2)| ≤
        (eLpNorm (fun x => u x j) 3 volume).toReal * (eLpNorm (g j) 2 volume).toReal *
          (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal := by
      have h1 := abs_integral_le_eLpNorm_one hi1
      have h2 : eLpNorm (fun x => ((f x - moll n f x) * u x j) * (moll n (g j) x * cutoff R x ^ 2)) 1 volume ≤
          eLpNorm (fun x => u x j) 3 volume * eLpNorm (g j) 2 volume *
            eLpNorm (fun x => moll n f x - f x) 6 volume := by
        calc eLpNorm (fun x => ((f x - moll n f x) * u x j) * (moll n (g j) x * cutoff R x ^ 2)) 1 volume
            ≤ eLpNorm (fun x => (f x - moll n f x) * u x j) 2 volume *
                eLpNorm (fun x => moll n (g j) x * cutoff R x ^ 2) 2 volume :=
              eLpNorm_mul_le' hdiff_u.1 (hmg2.1.mul (hχ_test.1.pow 2).continuous.aestronglyMeasurable)
          _ ≤ (eLpNorm (fun x => f x - moll n f x) 6 volume * eLpNorm (fun x => u x j) 3 volume) *
                (ENNReal.ofReal 1 * eLpNorm (moll n (g j)) 2 volume) := by
              gcongr
              · exact eLpNorm_mul_le' (hf.sub hm6).1 (hu3 j).1
              · exact eLpNorm_mul_bdd_le fun x => by
                  rw [abs_of_nonneg (sq_nonneg _)]
                  nlinarith [cutoff_nonneg R x, cutoff_le_one R x]
          _ ≤ (eLpNorm (fun x => moll n f x - f x) 6 volume * eLpNorm (fun x => u x j) 3 volume) *
                eLpNorm (g j) 2 volume := by
              rw [hnorm_sub, ENNReal.ofReal_one, one_mul]
              gcongr
              exact eLpNorm_moll_le n (by norm_num) (by simp) (hg j)
          _ = eLpNorm (fun x => u x j) 3 volume * eLpNorm (g j) 2 volume *
                eLpNorm (fun x => moll n f x - f x) 6 volume := by ring
      have hfin : eLpNorm (fun x => u x j) 3 volume * eLpNorm (g j) 2 volume *
          eLpNorm (fun x => moll n f x - f x) 6 volume ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (hu3 j).2.ne (hg j).2.ne) (hm6.sub hf).2.ne
      have h3 := ENNReal.toReal_mono hfin h2
      simp only [ENNReal.toReal_mul] at h3
      exact h1.trans h3
    have hb2 : |∫ x, 2 * (((f x - moll n f x) * u x j * moll n f x) *
          (cutoff R x * coordDeriv j (cutoff R) x))| ≤
        (eLpNorm (fun x => u x j) 3 volume).toReal *
          (2 * Cgrad * (eLpNorm f 6 volume).toReal * ((volume B) ^ (1 / 3 : ℝ)).toReal) *
          (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal := by
      rw [integral_const_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hsupp : ∀ x ∉ B,
          ((f x - moll n f x) * u x j * moll n f x) * (cutoff R x * coordDeriv j (cutoff R) x) = 0 := by
        intro x hx
        have hgt : 2 * R < ‖x‖ := by simpa [B] using hx
        rw [cutoff_zero_of_norm_ge hR hgt.le]
        ring
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have h32 : MemLp (fun x => (f x - moll n f x) * u x j * moll n f x) ((3 : ℝ≥0∞) / 2) volume :=
        hm6.mul' hdiff_u
      have hi2_base : Integrable (fun x => ((f x - moll n f x) * u x j * moll n f x) *
          (cutoff R x * coordDeriv j (cutoff R) x)) volume := by
        have hψ : IsTest (fun x => cutoff R x * coordDeriv j (cutoff R) x) :=
          isTest_mul hχ_test (isTest_coordDeriv j hχ_test)
        exact isTest_integrable_mul_of_locallyIntegrable
          (h32.locallyIntegrable one_le_three_div_two) hψ
      have h1 := abs_integral_le_eLpNorm_one (hi2_base.integrableOn (s := B))
      have h2 : eLpNorm (fun x => ((f x - moll n f x) * u x j * moll n f x) *
            (cutoff R x * coordDeriv j (cutoff R) x)) 1 (volume.restrict B) ≤
          ENNReal.ofReal Cgrad * eLpNorm (fun x => u x j) 3 volume *
            eLpNorm f 6 volume * (volume B) ^ (1 / 3 : ℝ) *
            eLpNorm (fun x => moll n f x - f x) 6 volume := by
        have hsub1 := eLpNorm_mul_bdd_le (μ := volume.restrict B) (p := 1)
          (f := fun x => (f x - moll n f x) * u x j * moll n f x)
          (h := fun x => cutoff R x * coordDeriv j (cutoff R) x) (C := Cgrad) fun x => by
            rw [abs_mul]
            calc |cutoff R x| * |coordDeriv j (cutoff R) x|
                ≤ 1 * Cgrad := mul_le_mul (abs_cutoff_le_one R x) (hCgrad x) (abs_nonneg _) zero_le_one
              _ = Cgrad := one_mul _
        have hsub2 : eLpNorm (fun x => (f x - moll n f x) * u x j * moll n f x) 1 (volume.restrict B) ≤
            eLpNorm (fun x => (f x - moll n f x) * u x j * moll n f x) ((3 : ℝ≥0∞) / 2) (volume.restrict B) *
              (volume B) ^ (1 / 3 : ℝ) := by
          have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
            (f := fun x => (f x - moll n f x) * u x j * moll n f x)
            (p := 1) (q := (3 : ℝ≥0∞) / 2) one_le_three_div_two h32.1.restrict
          have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal = 1 / 3 := by
            rw [three_div_two_toReal]
            norm_num
          rw [hexp, Measure.restrict_apply_univ] at hcmp
          exact hcmp
        have hsub3 : eLpNorm (fun x => (f x - moll n f x) * u x j * moll n f x) ((3 : ℝ≥0∞) / 2) (volume.restrict B) ≤
            eLpNorm (fun x => (f x - moll n f x) * u x j) 2 volume * eLpNorm f 6 volume := by
          calc eLpNorm (fun x => (f x - moll n f x) * u x j * moll n f x) ((3 : ℝ≥0∞) / 2) (volume.restrict B)
              ≤ eLpNorm (fun x => (f x - moll n f x) * u x j * moll n f x) ((3 : ℝ≥0∞) / 2) volume :=
                eLpNorm_mono_measure _ Measure.restrict_le_self
            _ ≤ eLpNorm (fun x => (f x - moll n f x) * u x j) 2 volume * eLpNorm (moll n f) 6 volume :=
                eLpNorm_mul_le' hdiff_u.1 hm6.1
            _ ≤ eLpNorm (fun x => (f x - moll n f x) * u x j) 2 volume * eLpNorm f 6 volume := by
                gcongr
                exact eLpNorm_moll_le n (by norm_num) (by simp) hf
        have hsub4 : eLpNorm (fun x => (f x - moll n f x) * u x j) 2 volume ≤
            eLpNorm (fun x => moll n f x - f x) 6 volume * eLpNorm (fun x => u x j) 3 volume := by
          rw [← hnorm_sub]
          exact eLpNorm_mul_le' (hf.sub hm6).1 (hu3 j).1
        calc eLpNorm (fun x => ((f x - moll n f x) * u x j * moll n f x) *
              (cutoff R x * coordDeriv j (cutoff R) x)) 1 (volume.restrict B)
            ≤ ENNReal.ofReal Cgrad *
                eLpNorm (fun x => (f x - moll n f x) * u x j * moll n f x) 1 (volume.restrict B) := hsub1
          _ ≤ ENNReal.ofReal Cgrad *
                ((eLpNorm (fun x => (f x - moll n f x) * u x j) 2 volume * eLpNorm f 6 volume) *
                  (volume B) ^ (1 / 3 : ℝ)) := by
                gcongr
                exact hsub2.trans (by gcongr)
          _ ≤ ENNReal.ofReal Cgrad *
                (((eLpNorm (fun x => moll n f x - f x) 6 volume * eLpNorm (fun x => u x j) 3 volume) *
                  eLpNorm f 6 volume) * (volume B) ^ (1 / 3 : ℝ)) := by gcongr
          _ = ENNReal.ofReal Cgrad * eLpNorm (fun x => u x j) 3 volume *
                eLpNorm f 6 volume * (volume B) ^ (1 / 3 : ℝ) *
                eLpNorm (fun x => moll n f x - f x) 6 volume := by ring
      have hfin : ENNReal.ofReal Cgrad * eLpNorm (fun x => u x j) 3 volume *
          eLpNorm f 6 volume * (volume B) ^ (1 / 3 : ℝ) *
          eLpNorm (fun x => moll n f x - f x) 6 volume ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top (hu3 j).2.ne) hf.2.ne)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin.ne)) (hm6.sub hf).2.ne
      have h3 := ENNReal.toReal_mono hfin h2
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCgrad0] at h3
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have htot : |(∫ x, ((f x - moll n f x) * u x j) * (moll n (g j) x * cutoff R x ^ 2)) +
        ∫ x, 2 * (((f x - moll n f x) * u x j * moll n f x) *
          (cutoff R x * coordDeriv j (cutoff R) x))| ≤
        K * (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal := by
      have htri := abs_add_le
        (∫ x, ((f x - moll n f x) * u x j) * (moll n (g j) x * cutoff R x ^ 2))
        (∫ x, 2 * (((f x - moll n f x) * u x j * moll n f x) *
          (cutoff R x * coordDeriv j (cutoff R) x)))
      have : (eLpNorm (fun x => u x j) 3 volume).toReal * (eLpNorm (g j) 2 volume).toReal *
            (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal +
          (eLpNorm (fun x => u x j) 3 volume).toReal *
            (2 * Cgrad * (eLpNorm f 6 volume).toReal * ((volume B) ^ (1 / 3 : ℝ)).toReal) *
            (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal =
          K * (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal := by
        dsimp [K]; ring
      linarith
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at hlt
    exact htot.trans_lt hlt
  · refine tendsto_finsetSum Finset.univ fun j _ => ?_
    rcases isTest_bdd (isTest_coordDeriv j hχ_test) with ⟨Cgrad, hCgrad0, hCgrad⟩
    have ht := tendsto_toReal_eLpNorm_moll_sub (p := 6) (by norm_num) (by simp) hf
    let K : ℝ := Cgrad * (eLpNorm (fun x => u x j) 3 volume).toReal *
      (2 * (eLpNorm f 6 volume).toReal) * ((volume B) ^ (1 / 3 : ℝ)).toReal
    have hK0 : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbound : Tendsto
        (fun n : ℕ => K * (eLpNorm (fun x => moll n f x - f x) 6 volume).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hm6 : MemLp (moll n f) 6 volume := memLp_moll n (by norm_num) (by simp) hf
    have hprod_int : ∀ h : Space → ℝ, MemLp h 6 volume →
        Integrable (fun x => u x j * h x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x) volume := by
      intro h hh
      have hψ : IsTest (fun x => cutoff R x * coordDeriv j (cutoff R) x) :=
        isTest_mul hχ_test (isTest_coordDeriv j hχ_test)
      have h32 : MemLp (fun x => u x j * h x ^ 2) ((3 : ℝ≥0∞) / 2) volume :=
        (memLp_sq_three_of_six hh).mul' (hu3 j)
      simpa [mul_assoc] using isTest_integrable_mul_of_locallyIntegrable
        (h32.locallyIntegrable one_le_three_div_two) hψ
    have hiA := hprod_int (moll n f) hm6
    have hiB := hprod_int f hf
    rw [Real.dist_eq, ← integral_sub hiA hiB]
    have hdiff_eq :
        (fun x => u x j * moll n f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x -
          u x j * f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x) =
        fun x => (u x j * ((moll n f x - f x) * (moll n f x + f x))) *
          (cutoff R x * coordDeriv j (cutoff R) x) := by
      ext x
      ring
    have hint_sub_full : Integrable
        (fun x => (u x j * ((moll n f x - f x) * (moll n f x + f x))) *
          (cutoff R x * coordDeriv j (cutoff R) x)) volume := by
      rw [← hdiff_eq]
      exact hiA.sub hiB
    rw [hdiff_eq]
    have hsupp : ∀ x ∉ B,
        (u x j * ((moll n f x - f x) * (moll n f x + f x))) *
          (cutoff R x * coordDeriv j (cutoff R) x) = 0 := by
      intro x hx
      have hgt : 2 * R < ‖x‖ := by simpa [B] using hx
      rw [cutoff_zero_of_norm_ge hR hgt.le]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have h1 := abs_integral_le_eLpNorm_one (hint_sub_full.integrableOn (s := B))
    have hsqdiff : MemLp (fun x => (moll n f x - f x) * (moll n f x + f x)) 3 volume :=
      (hm6.add hf).mul' (hm6.sub hf)
    have h32 : MemLp (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x)))
        ((3 : ℝ≥0∞) / 2) volume := hsqdiff.mul' (hu3 j)
    have h2 : eLpNorm (fun x => (u x j * ((moll n f x - f x) * (moll n f x + f x))) *
          (cutoff R x * coordDeriv j (cutoff R) x)) 1 (volume.restrict B) ≤
        ENNReal.ofReal Cgrad * eLpNorm (fun x => u x j) 3 volume *
          (2 * eLpNorm f 6 volume) * (volume B) ^ (1 / 3 : ℝ) *
          eLpNorm (fun x => moll n f x - f x) 6 volume := by
      have hsub1 := eLpNorm_mul_bdd_le (μ := volume.restrict B) (p := 1)
        (f := fun x => u x j * ((moll n f x - f x) * (moll n f x + f x)))
        (h := fun x => cutoff R x * coordDeriv j (cutoff R) x) (C := Cgrad) fun x => by
          rw [abs_mul]
          calc |cutoff R x| * |coordDeriv j (cutoff R) x|
              ≤ 1 * Cgrad := mul_le_mul (abs_cutoff_le_one R x) (hCgrad x) (abs_nonneg _) zero_le_one
            _ = Cgrad := one_mul _
      have hsub2 : eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x))) 1 (volume.restrict B) ≤
          eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x))) ((3 : ℝ≥0∞) / 2) volume *
            (volume B) ^ (1 / 3 : ℝ) := by
        have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
          (f := fun x => u x j * ((moll n f x - f x) * (moll n f x + f x)))
          (p := 1) (q := (3 : ℝ≥0∞) / 2) one_le_three_div_two h32.1.restrict
        have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal = 1 / 3 := by
          rw [three_div_two_toReal]
          norm_num
        rw [hexp, Measure.restrict_apply_univ] at hcmp
        have hmono : eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x)))
            ((3 : ℝ≥0∞) / 2) (volume.restrict B) ≤
            eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x))) ((3 : ℝ≥0∞) / 2) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        exact hcmp.trans (by gcongr)
      have hadd_le : eLpNorm (fun x => moll n f x + f x) 6 volume ≤ 2 * eLpNorm f 6 volume := by
        calc eLpNorm (fun x => moll n f x + f x) 6 volume
            ≤ eLpNorm (moll n f) 6 volume + eLpNorm f 6 volume :=
              eLpNorm_add_le hm6.1 hf.1 (by norm_num)
          _ ≤ eLpNorm f 6 volume + eLpNorm f 6 volume := by
              gcongr
              exact eLpNorm_moll_le n (by norm_num) (by simp) hf
          _ = 2 * eLpNorm f 6 volume := by rw [two_mul]
      have hsub3 : eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x)))
            ((3 : ℝ≥0∞) / 2) volume ≤
          eLpNorm (fun x => u x j) 3 volume *
            (eLpNorm (fun x => moll n f x - f x) 6 volume * (2 * eLpNorm f 6 volume)) := by
        calc eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x))) ((3 : ℝ≥0∞) / 2) volume
            ≤ eLpNorm (fun x => u x j) 3 volume *
                eLpNorm (fun x => (moll n f x - f x) * (moll n f x + f x)) 3 volume :=
              eLpNorm_mul_le' (hu3 j).1 hsqdiff.1
          _ ≤ eLpNorm (fun x => u x j) 3 volume *
                (eLpNorm (fun x => moll n f x - f x) 6 volume *
                  eLpNorm (fun x => moll n f x + f x) 6 volume) := by
              gcongr
              exact eLpNorm_mul_le' (hm6.sub hf).1 (hm6.add hf).1
          _ ≤ eLpNorm (fun x => u x j) 3 volume *
                (eLpNorm (fun x => moll n f x - f x) 6 volume * (2 * eLpNorm f 6 volume)) := by
              gcongr
      calc eLpNorm (fun x => (u x j * ((moll n f x - f x) * (moll n f x + f x))) *
            (cutoff R x * coordDeriv j (cutoff R) x)) 1 (volume.restrict B)
          ≤ ENNReal.ofReal Cgrad *
              eLpNorm (fun x => u x j * ((moll n f x - f x) * (moll n f x + f x))) 1 (volume.restrict B) := hsub1
        _ ≤ ENNReal.ofReal Cgrad *
              ((eLpNorm (fun x => u x j) 3 volume *
                (eLpNorm (fun x => moll n f x - f x) 6 volume * (2 * eLpNorm f 6 volume))) *
                (volume B) ^ (1 / 3 : ℝ)) := by
              gcongr
              exact hsub2.trans (by gcongr)
        _ = ENNReal.ofReal Cgrad * eLpNorm (fun x => u x j) 3 volume *
              (2 * eLpNorm f 6 volume) * (volume B) ^ (1 / 3 : ℝ) *
              eLpNorm (fun x => moll n f x - f x) 6 volume := by ring
    have hfin : ENNReal.ofReal Cgrad * eLpNorm (fun x => u x j) 3 volume *
        (2 * eLpNorm f 6 volume) * (volume B) ^ (1 / 3 : ℝ) *
        eLpNorm (fun x => moll n f x - f x) 6 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (hu3 j).2.ne) (ENNReal.mul_ne_top (by simp) hf.2.ne))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin.ne)) (hm6.sub hf).2.ne
    have h3 := ENNReal.toReal_mono hfin h2
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCgrad0, h2r] at h3
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at hlt
    exact (h1.trans (by simpa [K, mul_assoc] using h3)).trans_lt hlt

private lemma tendsto_pressure_moll {u : Space → Space} {p : Space → ℝ}
    (hu3 : ∀ i : Fin 3, MemLp (fun x => u x i) 3 volume)
    (hp : MemLp p ((3 : ℝ≥0∞) / 2) volume)
    (hdiv : ∀ φ : Space → ℝ, IsTest φ → (∫ x, ∑ j : Fin 3, u x j * coordDeriv j φ x) = 0)
    {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun n : ℕ => ∑ i : Fin 3,
        ∫ x, p x * coordDeriv i (fun y => moll n (fun z => u z i) y * cutoff R y ^ 2) x)
      atTop
      (𝓝 (2 * ∑ i : Fin 3, ∫ x, p x * u x i * cutoff R x * coordDeriv i (cutoff R) x)) := by
  have huloc : ∀ i : Fin 3, LocallyIntegrable (fun x => u x i) volume :=
    fun i => (hu3 i).locallyIntegrable (by norm_num)
  have hploc : LocallyIntegrable p volume := hp.locallyIntegrable one_le_three_div_two
  have hχ_test : IsTest (cutoff R) := cutoff_isTest hR
  have hχ_diff : Differentiable ℝ (cutoff R) := hχ_test.1.differentiable (by simp)
  have hχ2_diff : Differentiable ℝ (fun y => cutoff R y ^ 2) := hχ_diff.pow 2
  have : ENNReal.HolderTriple ((3 : ℝ≥0∞) / 2) 3 1 := holderTriple_32_3_1
  have hrew : ∀ n : ℕ,
      (∑ i : Fin 3, ∫ x, p x * coordDeriv i (fun y => moll n (fun z => u z i) y * cutoff R y ^ 2) x) =
      2 * ∑ i : Fin 3, ∫ x, p x * moll n (fun z => u z i) x * cutoff R x * coordDeriv i (cutoff R) x := by
    intro n
    have hi_lhs : ∀ i : Fin 3, Integrable
        (fun x => p x * coordDeriv i (fun y => moll n (fun z => u z i) y * cutoff R y ^ 2) x) volume := by
      intro i
      have htest := isTest_mul_of_contDiff (moll_contDiff n (huloc i)) (isTest_sq hχ_test)
      exact isTest_integrable_mul_of_locallyIntegrable hploc (isTest_coordDeriv i htest)
    have hi_rhs : ∀ i : Fin 3, Integrable
        (fun x => 2 * (p x * moll n (fun z => u z i) x * cutoff R x * coordDeriv i (cutoff R) x)) volume := by
      intro i
      have htest := isTest_mul_of_contDiff (moll_contDiff n (huloc i))
        (isTest_mul hχ_test (isTest_coordDeriv i hχ_test))
      simpa [mul_assoc] using (isTest_integrable_mul_of_locallyIntegrable hploc htest).const_mul 2
    rw [Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => hi_lhs i),
      ← integral_finsetSum _ (fun i _ => hi_rhs i)]
    congr 1
    ext x
    have hdiv0 := div_moll_eq_zero n huloc hdiv x
    have hexpand :
        (∑ i : Fin 3, p x * coordDeriv i (fun y => moll n (fun z => u z i) y * cutoff R y ^ 2) x) =
        p x * cutoff R x ^ 2 * (∑ i : Fin 3, coordDeriv i (moll n (fun z => u z i)) x) +
        ∑ i : Fin 3, 2 * (p x * moll n (fun z => u z i) x * cutoff R x * coordDeriv i (cutoff R) x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmd : Differentiable ℝ (moll n (fun z => u z i)) :=
        (moll_contDiff n (huloc i)).differentiable (by simp)
      rw [coordDeriv_mul hmd hχ2_diff, coordDeriv_sq hχ_diff]
      ring
    rw [hexpand, hdiv0, mul_zero, zero_add]
  simp_rw [hrew]
  refine (tendsto_finsetSum Finset.univ fun i _ => ?_).const_mul 2
  rcases isTest_bdd (isTest_coordDeriv i hχ_test) with ⟨Cgrad, hCgrad0, hCgrad⟩
  have ht := tendsto_toReal_eLpNorm_moll_sub (p := 3) (by norm_num) (by simp) (hu3 i)
  let K : ℝ := Cgrad * (eLpNorm p ((3 : ℝ≥0∞) / 2) volume).toReal
  have hK0 : 0 ≤ K := mul_nonneg hCgrad0 ENNReal.toReal_nonneg
  have hbound : Tendsto
      (fun n : ℕ => K * (eLpNorm (fun x => moll n (fun z => u z i) x - u x i) 3 volume).toReal)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hm3 : MemLp (moll n (fun z => u z i)) 3 volume :=
    memLp_moll n (by norm_num) (by simp) (hu3 i)
  have hprod_int : ∀ h : Space → ℝ, MemLp h 3 volume →
      Integrable (fun x => p x * h x * cutoff R x * coordDeriv i (cutoff R) x) volume := by
    intro h hh
    have hph : Integrable (fun x => p x * h x) volume := integrable_mul_of_memLp_holder hp hh
    have hψ : IsTest (fun x => cutoff R x * coordDeriv i (cutoff R) x) :=
      isTest_mul hχ_test (isTest_coordDeriv i hχ_test)
    simpa [mul_assoc] using isTest_integrable_mul_of_locallyIntegrable hph.locallyIntegrable hψ
  have hiA := hprod_int (moll n (fun z => u z i)) hm3
  have hiB := hprod_int (fun z => u z i) (hu3 i)
  rw [Real.dist_eq, ← integral_sub hiA hiB]
  have hdiff_eq :
      (fun x => p x * moll n (fun z => u z i) x * cutoff R x * coordDeriv i (cutoff R) x -
        p x * u x i * cutoff R x * coordDeriv i (cutoff R) x) =
      fun x => (p x * (moll n (fun z => u z i) x - u x i)) * (cutoff R x * coordDeriv i (cutoff R) x) := by
    ext x
    ring
  have hint_diff : Integrable
      (fun x => (p x * (moll n (fun z => u z i) x - u x i)) * (cutoff R x * coordDeriv i (cutoff R) x))
      volume := by
    rw [← hdiff_eq]
    exact hiA.sub hiB
  rw [hdiff_eq]
  have h1 := abs_integral_le_eLpNorm_one hint_diff
  have h2 : eLpNorm (fun x => (p x * (moll n (fun z => u z i) x - u x i)) *
        (cutoff R x * coordDeriv i (cutoff R) x)) 1 volume ≤
      ENNReal.ofReal Cgrad * eLpNorm p ((3 : ℝ≥0∞) / 2) volume *
        eLpNorm (fun x => moll n (fun z => u z i) x - u x i) 3 volume := by
    calc eLpNorm (fun x => (p x * (moll n (fun z => u z i) x - u x i)) *
          (cutoff R x * coordDeriv i (cutoff R) x)) 1 volume
        ≤ ENNReal.ofReal Cgrad *
            eLpNorm (fun x => p x * (moll n (fun z => u z i) x - u x i)) 1 volume :=
          eLpNorm_mul_bdd_le (C := Cgrad) fun x => by
            rw [abs_mul]
            calc |cutoff R x| * |coordDeriv i (cutoff R) x|
                ≤ 1 * Cgrad := mul_le_mul (abs_cutoff_le_one R x) (hCgrad x) (abs_nonneg _) zero_le_one
              _ = Cgrad := one_mul _
      _ ≤ ENNReal.ofReal Cgrad * (eLpNorm p ((3 : ℝ≥0∞) / 2) volume *
            eLpNorm (fun x => moll n (fun z => u z i) x - u x i) 3 volume) := by
          gcongr
          exact eLpNorm_mul_le' hp.1 (hm3.sub (hu3 i)).1
      _ = ENNReal.ofReal Cgrad * eLpNorm p ((3 : ℝ≥0∞) / 2) volume *
            eLpNorm (fun x => moll n (fun z => u z i) x - u x i) 3 volume := by ring
  have hfin : ENNReal.ofReal Cgrad * eLpNorm p ((3 : ℝ≥0∞) / 2) volume *
      eLpNorm (fun x => moll n (fun z => u z i) x - u x i) 3 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.2.ne) (hm3.sub (hu3 i)).2.ne
  have h3 := ENNReal.toReal_mono hfin h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCgrad0] at h3
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at hlt
  have h3' : (eLpNorm (fun x => (p x * (moll n (fun z => u z i) x - u x i)) *
        (cutoff R x * coordDeriv i (cutoff R) x)) 1 volume).toReal ≤
      K * (eLpNorm (fun x => moll n (fun z => u z i) x - u x i) 3 volume).toReal := by
    dsimp [K]
    linarith
  exact (h1.trans h3').trans_lt hlt

private noncomputable def radSeq (k : ℕ) : ℝ := (k : ℝ) + 1

private lemma radSeq_pos (k : ℕ) : 0 < radSeq k := by
  unfold radSeq
  positivity

private lemma tendsto_energy_cutoff {g : Space → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun k : ℕ => ∫ x, g x ^ 2 * cutoff (radSeq k) x ^ 2) atTop (𝓝 (∫ x, g x ^ 2)) := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
  have hg2 : Integrable (fun x => g x ^ 2) volume := by
    simpa [sq] using integrable_mul_of_memLp_holder hg hg
  refine tendsto_integral_of_dominated_convergence (fun x => g x ^ 2) ?_ hg2 ?_ ?_
  · intro k
    exact hg2.aestronglyMeasurable.mul
      ((cutoff_isTest (radSeq_pos k)).1.pow 2).continuous.aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq : cutoff (radSeq k) x ^ 2 ≤ 1 := by
      nlinarith [cutoff_nonneg (radSeq k) x, cutoff_le_one (radSeq k) x]
    simpa using mul_le_mul_of_nonneg_left hsq (sq_nonneg (g x))
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun k hk => ?_
    have hle : ‖x‖ ≤ radSeq k := by
      have hc : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      have hk' : (Nat.ceil ‖x‖ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      unfold radSeq
      linarith
    rw [cutoff_one_of_norm_le (radSeq_pos k) hle]
    ring

private lemma tendsto_error_viscous {g f : Space → ℝ} (hg : MemLp g 2 volume)
    (hf : MemLp f 6 volume) (j : Fin 3) :
    Tendsto (fun k : ℕ => ∫ x, g x * f x * cutoff (radSeq k) x * coordDeriv j (cutoff (radSeq k)) x)
      atTop (𝓝 0) := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
  rcases exists_cutoff_grad_bound with ⟨C, hC0, hC⟩
  let V0 : ℝ≥0∞ := volume (closedBall (0 : Space) 1)
  have hV0fin : V0 ≠ ⊤ := measure_closedBall_lt_top.ne
  have htail := tendsto_eLpNorm_tail_zero (p := 6) (by norm_num) (by simp) hf
  have htailR : Tendsto
      (fun k : ℕ => (eLpNorm f 6 (volume.restrict {x : Space | radSeq k ≤ ‖x‖})).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, radSeq] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail
  let K : ℝ := 2 * C * (eLpNorm g 2 volume).toReal * (V0 ^ (1 / 3 : ℝ)).toReal
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hbound : Tendsto
      (fun k : ℕ => K * (eLpNorm f 6 (volume.restrict {x : Space | radSeq k ≤ ‖x‖})).toReal)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htailR
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  let R : ℝ := radSeq k
  have hR : 0 < R := radSeq_pos k
  let A : Set Space := {x : Space | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  have hA_sub_tail : A ⊆ {x : Space | R ≤ ‖x‖} := fun _ hx => hx.1
  have hA_sub_ball : A ⊆ closedBall (0 : Space) (2 * R) := fun _ hx => by
    simpa [mem_closedBall_zero_iff] using hx.2
  have hsupp : ∀ x ∉ A, g x * f x * cutoff R x * coordDeriv j (cutoff R) x = 0 := by
    intro x hx
    simp only [A, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · rw [coordDeriv_cutoff_zero_of_norm_lt hR hlt j]; ring
    · rw [coordDeriv_cutoff_zero_of_norm_gt hR hgt j]; ring
  rw [Real.dist_eq, sub_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hint : Integrable (fun x => g x * f x * cutoff R x * coordDeriv j (cutoff R) x) volume := by
    have hψ : IsTest (fun x => cutoff R x * coordDeriv j (cutoff R) x) :=
      isTest_mul (cutoff_isTest hR) (isTest_coordDeriv j (cutoff_isTest hR))
    have hloc : LocallyIntegrable (fun x => g x * f x) volume := by
      refine locallyIntegrable_iff.mpr fun K hK => ?_
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact integrable_mul_of_memLp_holder (hg.restrict K)
        ((hf.restrict K).mono_exponent (p := 2) (by norm_num))
    simpa [mul_assoc] using isTest_integrable_mul_of_locallyIntegrable hloc hψ
  have h1 := abs_integral_le_eLpNorm_one (hint.integrableOn (s := A))
  have hvol : (volume A) ^ (1 / 3 : ℝ) ≤ ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ) := by
    calc (volume A) ^ (1 / 3 : ℝ)
        ≤ (volume (closedBall (0 : Space) (2 * R))) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow (measure_mono hA_sub_ball) (by positivity)
      _ = (ENNReal.ofReal ((2 * R) ^ 3) * V0) ^ (1 / 3 : ℝ) := by
          rw [volume_closedBall_space (2 * R) (by positivity)]
      _ = (ENNReal.ofReal ((2 * R) ^ 3)) ^ (1 / 3 : ℝ) * V0 ^ (1 / 3 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ) := by
          rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  have h2 : eLpNorm (fun x => (g x * f x) * (cutoff R x * coordDeriv j (cutoff R) x)) 1 (volume.restrict A) ≤
      ENNReal.ofReal (C / R) * eLpNorm g 2 volume *
        (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)) *
        eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) := by
    have hsub1 := eLpNorm_mul_bdd_le (μ := volume.restrict A) (p := 1)
      (f := fun x => g x * f x) (h := fun x => cutoff R x * coordDeriv j (cutoff R) x)
      (C := C / R) fun x => by
        rw [abs_mul]
        calc |cutoff R x| * |coordDeriv j (cutoff R) x|
            ≤ 1 * (C / R) := mul_le_mul (abs_cutoff_le_one R x) (hC R hR j x) (abs_nonneg _) zero_le_one
          _ = C / R := one_mul _
    have hsub2 : eLpNorm (fun x => g x * f x) 1 (volume.restrict A) ≤
        eLpNorm g 2 volume * (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) * (volume A) ^ (1 / 3 : ℝ)) := by
      have hm1 := eLpNorm_mul_le' (μ := volume.restrict A) (p := 2) (q := 2) (r := 1)
        hg.1.restrict hf.1.restrict
      have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict A)
        (f := f) (p := 2) (q := 6) (by norm_num) hf.1.restrict
      have hexp : (1 : ℝ) / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal = 1 / 3 := by norm_num
      rw [hexp, Measure.restrict_apply_univ] at hcmp
      have hg_le : eLpNorm g 2 (volume.restrict A) ≤ eLpNorm g 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hf_le : eLpNorm f 6 (volume.restrict A) ≤ eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hA_sub_tail le_rfl)
      calc eLpNorm (fun x => g x * f x) 1 (volume.restrict A)
          ≤ eLpNorm g 2 (volume.restrict A) * eLpNorm f 2 (volume.restrict A) := hm1
        _ ≤ eLpNorm g 2 volume * (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) * (volume A) ^ (1 / 3 : ℝ)) := by
            gcongr
            exact hcmp.trans (by gcongr)
    calc eLpNorm (fun x => (g x * f x) * (cutoff R x * coordDeriv j (cutoff R) x)) 1 (volume.restrict A)
        ≤ ENNReal.ofReal (C / R) * eLpNorm (fun x => g x * f x) 1 (volume.restrict A) := hsub1
      _ ≤ ENNReal.ofReal (C / R) *
            (eLpNorm g 2 volume * (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) *
              (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)))) := by
            gcongr
            exact hsub2.trans (by gcongr)
      _ = ENNReal.ofReal (C / R) * eLpNorm g 2 volume *
            (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)) *
            eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) := by ring
  have hfin : ENNReal.ofReal (C / R) * eLpNorm g 2 volume *
      (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)) *
      eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV0fin)))
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hf.2).ne
  have h3 := ENNReal.toReal_mono hfin h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hC0 hR.le),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * R)] at h3
  have hsimp : (C / R) * (eLpNorm g 2 volume).toReal * (2 * R * (V0 ^ (1 / 3 : ℝ)).toReal) *
      (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖})).toReal =
      K * (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖})).toReal := by
    dsimp [K]
    field_simp [hR.ne']
  rw [hsimp] at h3
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at hlt
  have h1' : |∫ x in A, g x * f x * cutoff R x * coordDeriv j (cutoff R) x| ≤
      (eLpNorm (fun x => (g x * f x) * (cutoff R x * coordDeriv j (cutoff R) x))
        1 (volume.restrict A)).toReal := by
    simpa [mul_assoc] using h1
  exact (h1'.trans h3).trans_lt hlt

private lemma tendsto_error_convective {u f : Space → ℝ} (hu : MemLp u 3 volume)
    (hf : MemLp f 6 volume) (j : Fin 3) :
    Tendsto (fun k : ℕ => ∫ x, u x * f x ^ 2 * cutoff (radSeq k) x * coordDeriv j (cutoff (radSeq k)) x)
      atTop (𝓝 0) := by
  have : ENNReal.HolderTriple 3 3 ((3 : ℝ≥0∞) / 2) := holderTriple_3_3_32
  rcases exists_cutoff_grad_bound with ⟨C, hC0, hC⟩
  let V0 : ℝ≥0∞ := volume (closedBall (0 : Space) 1)
  have hV0fin : V0 ≠ ⊤ := measure_closedBall_lt_top.ne
  have htail := tendsto_eLpNorm_tail_zero (p := 6) (by norm_num) (by simp) hf
  have htailR : Tendsto
      (fun k : ℕ => (eLpNorm f 6 (volume.restrict {x : Space | radSeq k ≤ ‖x‖})).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, radSeq] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail
  let K : ℝ := 2 * C * (eLpNorm u 3 volume).toReal * (V0 ^ (1 / 3 : ℝ)).toReal *
    (eLpNorm f 6 volume).toReal
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hbound : Tendsto
      (fun k : ℕ => K * (eLpNorm f 6 (volume.restrict {x : Space | radSeq k ≤ ‖x‖})).toReal)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htailR
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  let R : ℝ := radSeq k
  have hR : 0 < R := radSeq_pos k
  let A : Set Space := {x : Space | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  have hA_sub_tail : A ⊆ {x : Space | R ≤ ‖x‖} := fun _ hx => hx.1
  have hA_sub_ball : A ⊆ closedBall (0 : Space) (2 * R) := fun _ hx => by
    simpa [mem_closedBall_zero_iff] using hx.2
  have hsupp : ∀ x ∉ A, u x * f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x = 0 := by
    intro x hx
    simp only [A, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · rw [coordDeriv_cutoff_zero_of_norm_lt hR hlt j]; ring
    · rw [coordDeriv_cutoff_zero_of_norm_gt hR hgt j]; ring
  rw [Real.dist_eq, sub_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have h32 : MemLp (fun x => u x * f x ^ 2) ((3 : ℝ≥0∞) / 2) volume :=
    (memLp_sq_three_of_six hf).mul' hu
  have hint : Integrable (fun x => u x * f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x) volume := by
    have hψ : IsTest (fun x => cutoff R x * coordDeriv j (cutoff R) x) :=
      isTest_mul (cutoff_isTest hR) (isTest_coordDeriv j (cutoff_isTest hR))
    simpa [mul_assoc] using isTest_integrable_mul_of_locallyIntegrable
      (h32.locallyIntegrable one_le_three_div_two) hψ
  have h1 := abs_integral_le_eLpNorm_one (hint.integrableOn (s := A))
  have hvol : (volume A) ^ (1 / 3 : ℝ) ≤ ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ) := by
    calc (volume A) ^ (1 / 3 : ℝ)
        ≤ (volume (closedBall (0 : Space) (2 * R))) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow (measure_mono hA_sub_ball) (by positivity)
      _ = (ENNReal.ofReal ((2 * R) ^ 3) * V0) ^ (1 / 3 : ℝ) := by
          rw [volume_closedBall_space (2 * R) (by positivity)]
      _ = (ENNReal.ofReal ((2 * R) ^ 3)) ^ (1 / 3 : ℝ) * V0 ^ (1 / 3 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ) := by
          rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  have h2 : eLpNorm (fun x => (u x * f x ^ 2) * (cutoff R x * coordDeriv j (cutoff R) x))
      1 (volume.restrict A) ≤
      ENNReal.ofReal (C / R) * eLpNorm u 3 volume *
        (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)) * eLpNorm f 6 volume *
        eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) := by
    have hsub1 := eLpNorm_mul_bdd_le (μ := volume.restrict A) (p := 1)
      (f := fun x => u x * f x ^ 2) (h := fun x => cutoff R x * coordDeriv j (cutoff R) x)
      (C := C / R) fun x => by
        rw [abs_mul]
        calc |cutoff R x| * |coordDeriv j (cutoff R) x|
            ≤ 1 * (C / R) := mul_le_mul (abs_cutoff_le_one R x) (hC R hR j x) (abs_nonneg _) zero_le_one
          _ = C / R := one_mul _
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict A)
      (f := fun x => u x * f x ^ 2) (p := 1) (q := (3 : ℝ≥0∞) / 2)
      one_le_three_div_two h32.1.restrict
    have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal = 1 / 3 := by
      rw [three_div_two_toReal]
      norm_num
    rw [hexp, Measure.restrict_apply_univ] at hcmp
    have hsub2 : eLpNorm (fun x => u x * f x ^ 2) ((3 : ℝ≥0∞) / 2) (volume.restrict A) ≤
        eLpNorm u 3 volume * (eLpNorm f 6 volume *
          eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖})) := by
      have hm1 := eLpNorm_mul_le' (μ := volume.restrict A) (p := 3) (q := 3) (r := (3 : ℝ≥0∞) / 2)
        hu.1.restrict (memLp_sq_three_of_six hf).1.restrict
      have hsq := eLpNorm_sq_three_le (μ := volume.restrict A) hf.1.restrict
      have hu_le : eLpNorm u 3 (volume.restrict A) ≤ eLpNorm u 3 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hf_le1 : eLpNorm f 6 (volume.restrict A) ≤ eLpNorm f 6 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hf_le2 : eLpNorm f 6 (volume.restrict A) ≤ eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hA_sub_tail le_rfl)
      calc eLpNorm (fun x => u x * f x ^ 2) ((3 : ℝ≥0∞) / 2) (volume.restrict A)
          ≤ eLpNorm u 3 (volume.restrict A) * eLpNorm (fun x => f x ^ 2) 3 (volume.restrict A) := hm1
        _ ≤ eLpNorm u 3 volume * (eLpNorm f 6 volume *
              eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖})) := by
            gcongr
            exact hsq.trans (by gcongr)
    calc eLpNorm (fun x => (u x * f x ^ 2) * (cutoff R x * coordDeriv j (cutoff R) x))
          1 (volume.restrict A)
        ≤ ENNReal.ofReal (C / R) * eLpNorm (fun x => u x * f x ^ 2) 1 (volume.restrict A) := hsub1
      _ ≤ ENNReal.ofReal (C / R) *
            ((eLpNorm u 3 volume * (eLpNorm f 6 volume *
              eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}))) *
              (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ))) := by
            gcongr
            exact hcmp.trans (by gcongr)
      _ = ENNReal.ofReal (C / R) * eLpNorm u 3 volume *
            (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)) * eLpNorm f 6 volume *
            eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) := by ring
  have hfin : ENNReal.ofReal (C / R) * eLpNorm u 3 volume *
      (ENNReal.ofReal (2 * R) * V0 ^ (1 / 3 : ℝ)) * eLpNorm f 6 volume *
      eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖}) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hu.2.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV0fin)))
      hf.2.ne)
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hf.2).ne
  have h3 := ENNReal.toReal_mono hfin h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hC0 hR.le),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * R)] at h3
  have hsimp : (C / R) * (eLpNorm u 3 volume).toReal * (2 * R * (V0 ^ (1 / 3 : ℝ)).toReal) *
      (eLpNorm f 6 volume).toReal * (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖})).toReal =
      K * (eLpNorm f 6 (volume.restrict {x : Space | R ≤ ‖x‖})).toReal := by
    dsimp [K]
    field_simp [hR.ne']
  rw [hsimp] at h3
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)] at hlt
  have h1' : |∫ x in A, u x * f x ^ 2 * cutoff R x * coordDeriv j (cutoff R) x| ≤
      (eLpNorm (fun x => (u x * f x ^ 2) * (cutoff R x * coordDeriv j (cutoff R) x))
        1 (volume.restrict A)).toReal := by
    simpa [mul_assoc] using h1
  exact (h1'.trans h3).trans_lt hlt

private lemma tendsto_error_pressure {p u : Space → ℝ}
    (hp : MemLp p ((3 : ℝ≥0∞) / 2) volume) (hu : MemLp u 3 volume) (i : Fin 3) :
    Tendsto (fun k : ℕ => ∫ x, p x * u x * cutoff (radSeq k) x * coordDeriv i (cutoff (radSeq k)) x)
      atTop (𝓝 0) := by
  have : ENNReal.HolderTriple ((3 : ℝ≥0∞) / 2) 3 1 := holderTriple_32_3_1
  rcases exists_cutoff_grad_bound with ⟨C, hC0, hC⟩
  let K : ℝ := C * (eLpNorm p ((3 : ℝ≥0∞) / 2) volume).toReal * (eLpNorm u 3 volume).toReal
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hinv : Tendsto (fun k : ℕ => (radSeq k)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto radSeq atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h
  have hbound : Tendsto (fun k : ℕ => K * (radSeq k)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hbound ε hε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  let R : ℝ := radSeq k
  have hR : 0 < R := radSeq_pos k
  have hint : Integrable (fun x => (p x * u x) * (cutoff R x * coordDeriv i (cutoff R) x)) volume := by
    have hpu : Integrable (fun x => p x * u x) volume := integrable_mul_of_memLp_holder hp hu
    have hψ : IsTest (fun x => cutoff R x * coordDeriv i (cutoff R) x) :=
      isTest_mul (cutoff_isTest hR) (isTest_coordDeriv i (cutoff_isTest hR))
    exact isTest_integrable_mul_of_locallyIntegrable hpu.locallyIntegrable hψ
  rw [Real.dist_eq, sub_zero]
  have h1 : |∫ x, p x * u x * cutoff R x * coordDeriv i (cutoff R) x| ≤
      (eLpNorm (fun x => (p x * u x) * (cutoff R x * coordDeriv i (cutoff R) x)) 1 volume).toReal := by
    simpa [mul_assoc] using abs_integral_le_eLpNorm_one hint
  have h2 : eLpNorm (fun x => (p x * u x) * (cutoff R x * coordDeriv i (cutoff R) x)) 1 volume ≤
      ENNReal.ofReal (C / R) * eLpNorm p ((3 : ℝ≥0∞) / 2) volume * eLpNorm u 3 volume := by
    calc eLpNorm (fun x => (p x * u x) * (cutoff R x * coordDeriv i (cutoff R) x)) 1 volume
        ≤ ENNReal.ofReal (C / R) * eLpNorm (fun x => p x * u x) 1 volume :=
          eLpNorm_mul_bdd_le (C := C / R) fun x => by
            rw [abs_mul]
            calc |cutoff R x| * |coordDeriv i (cutoff R) x|
                ≤ 1 * (C / R) := mul_le_mul (abs_cutoff_le_one R x) (hC R hR i x) (abs_nonneg _) zero_le_one
              _ = C / R := one_mul _
      _ ≤ ENNReal.ofReal (C / R) * (eLpNorm p ((3 : ℝ≥0∞) / 2) volume * eLpNorm u 3 volume) := by
          gcongr
          exact eLpNorm_mul_le' hp.1 hu.1
      _ = ENNReal.ofReal (C / R) * eLpNorm p ((3 : ℝ≥0∞) / 2) volume * eLpNorm u 3 volume := by ring
  have hfin : ENNReal.ofReal (C / R) * eLpNorm p ((3 : ℝ≥0∞) / 2) volume * eLpNorm u 3 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.2.ne) hu.2.ne
  have h3 := ENNReal.toReal_mono hfin h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hC0 hR.le)] at h3
  have hsimp : (C / R) * (eLpNorm p ((3 : ℝ≥0∞) / 2) volume).toReal * (eLpNorm u 3 volume).toReal =
      K * R⁻¹ := by
    dsimp [K]
    ring
  rw [hsimp] at h3
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 (inv_nonneg.mpr hR.le))] at hlt
  exact (h1.trans h3).trans_lt hlt

private lemma temperature_ae_zero_of_memLp_three
    {gravity velocity : Space → Space} {temperature pressure : Space → ℝ}
    (hu3 : ∀ i : Fin 3, MemLp (fun x => velocity x i) 3 volume)
    (hT : FiniteEnergy temperature)
    (hw : WeakSolution gravity velocity temperature pressure) :
    temperature =ᵐ[volume] 0 := by
  rcases hT with ⟨hT6, hTgrad⟩
  choose g hg2 hg_weak using hTgrad
  have hTloc : LocallyIntegrable temperature volume := hT6.locallyIntegrable (by norm_num)
  have hdiv : ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, ∑ j : Fin 3, velocity x j * coordDeriv j φ x) = 0 :=
    fun φ hφ => (hw.2 φ hφ).1
  have hR_id : ∀ k : ℕ,
      (∑ i : Fin 3, ∫ x, g i x ^ 2 * cutoff (radSeq k) x ^ 2) =
      -2 * (∑ i : Fin 3, ∫ x, g i x * temperature x * cutoff (radSeq k) x *
          coordDeriv i (cutoff (radSeq k)) x) +
      (∑ j : Fin 3, ∫ x, velocity x j * temperature x ^ 2 * cutoff (radSeq k) x *
          coordDeriv j (cutoff (radSeq k)) x) := by
    intro k
    let R : ℝ := radSeq k
    have hR : 0 < R := radSeq_pos k
    have heq_n : ∀ n : ℕ,
        (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (fun y => moll n temperature y * cutoff R y ^ 2) x) =
        (∑ j : Fin 3, ∫ x, temperature x * velocity x j *
          coordDeriv j (fun y => moll n temperature y * cutoff R y ^ 2) x) := by
      intro n
      let φ : Space → ℝ := fun y => moll n temperature y * cutoff R y ^ 2
      have hφ : IsTest φ := isTest_mul_of_contDiff (moll_contDiff n hTloc) (isTest_sq (cutoff_isTest hR))
      have hTeq := (hw.2 φ hφ).2.1
      have hi1 : Integrable (fun x => -temperature x * laplace φ x) volume := by
        simpa [neg_mul] using (isTest_integrable_mul_of_locallyIntegrable hTloc (isTest_laplace hφ)).neg
      have hi2 : Integrable (fun x => ∑ j : Fin 3, temperature x * velocity x j * coordDeriv j φ x) volume := by
        have : ENNReal.HolderTriple 6 3 2 := holderTriple_6_3_2
        refine integrable_finsetSum Finset.univ fun j _ => ?_
        have hTu : MemLp (fun x => temperature x * velocity x j) 2 volume := (hu3 j).mul' hT6
        exact isTest_integrable_mul_of_locallyIntegrable
          (hTu.locallyIntegrable (by norm_num)) (isTest_coordDeriv j hφ)
      rw [integral_sub hi1 hi2, sub_eq_zero] at hTeq
      rw [← integral_neg_mul_laplace hT6 hg_weak hφ, hTeq, integral_finsetSum]
      intro j _
      have : ENNReal.HolderTriple 6 3 2 := holderTriple_6_3_2
      have hTu : MemLp (fun x => temperature x * velocity x j) 2 volume := (hu3 j).mul' hT6
      exact isTest_integrable_mul_of_locallyIntegrable
        (hTu.locallyIntegrable (by norm_num)) (isTest_coordDeriv j hφ)
    have ht1 := tendsto_viscous_moll hT6 hg2 hg_weak hR
    have ht2 := tendsto_convective_moll hT6 hg2 hg_weak hu3 hdiv hR
    have ht1' : Tendsto
        (fun n : ℕ => ∑ j : Fin 3, ∫ x, temperature x * velocity x j *
          coordDeriv j (fun y => moll n temperature y * cutoff R y ^ 2) x)
        atTop
        (𝓝 ((∑ i : Fin 3, ∫ x, g i x ^ 2 * cutoff R x ^ 2) +
          2 * ∑ i : Fin 3, ∫ x, g i x * temperature x * cutoff R x * coordDeriv i (cutoff R) x)) :=
      ht1.congr heq_n
    have huniq := tendsto_nhds_unique ht1' ht2
    linarith
  have ht_lhs : Tendsto
      (fun k : ℕ => ∑ i : Fin 3, ∫ x, g i x ^ 2 * cutoff (radSeq k) x ^ 2)
      atTop (𝓝 (∑ i : Fin 3, ∫ x, g i x ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ => tendsto_energy_cutoff (hg2 i)
  have ht_rhs : Tendsto
      (fun k : ℕ =>
        -2 * (∑ i : Fin 3, ∫ x, g i x * temperature x * cutoff (radSeq k) x *
            coordDeriv i (cutoff (radSeq k)) x) +
        (∑ j : Fin 3, ∫ x, velocity x j * temperature x ^ 2 * cutoff (radSeq k) x *
            coordDeriv j (cutoff (radSeq k)) x))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun k : ℕ => ∑ i : Fin 3, ∫ x, g i x * temperature x * cutoff (radSeq k) x *
          coordDeriv i (cutoff (radSeq k)) x)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_error_viscous (hg2 i) hT6 i
    have h2 : Tendsto
        (fun k : ℕ => ∑ j : Fin 3, ∫ x, velocity x j * temperature x ^ 2 * cutoff (radSeq k) x *
          coordDeriv j (cutoff (radSeq k)) x)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_error_convective (hu3 j) hT6 j
    simpa using (h1.const_mul (-2)).add h2
  have hsum_zero : (∑ i : Fin 3, ∫ x, g i x ^ 2) = 0 :=
    tendsto_nhds_unique (ht_lhs.congr hR_id) ht_rhs
  have hg_zero : ∀ i : Fin 3, g i =ᵐ[volume] 0 := by
    intro i
    have hgi_zero : (∫ x, g i x ^ 2) = 0 := by
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ∫ x, g j x ^ 2 :=
        fun j _ => integral_nonneg fun x => sq_nonneg (g j x)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
    have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
    have hsq_int : Integrable (fun x => g i x ^ 2) volume := by
      simpa [sq] using integrable_mul_of_memLp_holder (hg2 i) (hg2 i)
    have hsq_ae : (fun x => g i x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (g i x)) hsq_int).mp hgi_zero
    filter_upwards [hsq_ae] with x hx
    simpa [sq_eq_zero_iff] using hx
  exact ae_eq_zero_of_weakGrad_ae_zero hT6 hg_weak hg_zero

private lemma velocity_ae_zero_of_memLp
    {gravity velocity : Space → Space} {temperature pressure : Space → ℝ}
    (hu3 : ∀ i : Fin 3, MemLp (fun x => velocity x i) 3 volume)
    (hp : MemLp pressure ((3 : ℝ≥0∞) / 2) volume)
    (huFE : ∀ i : Fin 3, FiniteEnergy (fun x => velocity x i))
    (hT0 : temperature =ᵐ[volume] 0)
    (hw : WeakSolution gravity velocity temperature pressure) :
    ∀ᵐ x ∂volume, velocity x = 0 := by
  have hu6 : ∀ i : Fin 3, MemLp (fun x => velocity x i) 6 volume := fun i => (huFE i).1
  have hu_grad : ∀ i j : Fin 3, ∃ g : Space → ℝ, MemLp g 2 volume ∧
      ∀ φ : Space → ℝ, IsTest φ →
        (∫ x, velocity x i * coordDeriv j φ x) = -(∫ x, g x * φ x) :=
    fun i j => (huFE i).2 j
  choose g hg2 hg_weak using hu_grad
  have huloc : ∀ i : Fin 3, LocallyIntegrable (fun x => velocity x i) volume :=
    fun i => (hu6 i).locallyIntegrable (by norm_num)
  have hdiv : ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, ∑ j : Fin 3, velocity x j * coordDeriv j φ x) = 0 :=
    fun φ hφ => (hw.2 φ hφ).1
  have hR_id : ∀ k : ℕ,
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x ^ 2 * cutoff (radSeq k) x ^ 2) =
      -2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x * velocity x i * cutoff (radSeq k) x *
          coordDeriv j (cutoff (radSeq k)) x) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, velocity x j * velocity x i ^ 2 * cutoff (radSeq k) x *
          coordDeriv j (cutoff (radSeq k)) x) +
      2 * (∑ i : Fin 3, ∫ x, pressure x * velocity x i * cutoff (radSeq k) x *
          coordDeriv i (cutoff (radSeq k)) x) := by
    intro k
    let R : ℝ := radSeq k
    have hR : 0 < R := radSeq_pos k
    have heq_n : ∀ n : ℕ,
        (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, g i j x * coordDeriv j (fun y => moll n (fun z => velocity z i) y * cutoff R y ^ 2) x) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, velocity x i * velocity x j *
            coordDeriv j (fun y => moll n (fun z => velocity z i) y * cutoff R y ^ 2) x) +
        (∑ i : Fin 3,
          ∫ x, pressure x * coordDeriv i (fun y => moll n (fun z => velocity z i) y * cutoff R y ^ 2) x) := by
      intro n
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      let φ : Space → ℝ := fun y => moll n (fun z => velocity z i) y * cutoff R y ^ 2
      have hφ : IsTest φ :=
        isTest_mul_of_contDiff (moll_contDiff n (huloc i)) (isTest_sq (cutoff_isTest hR))
      have hmom := (hw.2 φ hφ).2.2 i
      have hrhs0 : (∫ x, temperature x * gravity x i * φ x) = 0 := by
        have hae : (fun x => temperature x * gravity x i * φ x) =ᵐ[volume] fun _ => (0 : ℝ) := by
          filter_upwards [hT0] with x hx
          simp [hx]
        rw [integral_congr_ae hae, integral_zero]
      rw [hrhs0] at hmom
      have hi1 : Integrable (fun x => -velocity x i * laplace φ x) volume := by
        simpa [neg_mul] using (isTest_integrable_mul_of_locallyIntegrable (huloc i) (isTest_laplace hφ)).neg
      have hi2 : Integrable (fun x => ∑ j : Fin 3, velocity x i * velocity x j * coordDeriv j φ x) volume := by
        have : ENNReal.HolderTriple 6 3 2 := holderTriple_6_3_2
        refine integrable_finsetSum Finset.univ fun j _ => ?_
        have huu : MemLp (fun x => velocity x i * velocity x j) 2 volume := (hu3 j).mul' (hu6 i)
        exact isTest_integrable_mul_of_locallyIntegrable
          (huu.locallyIntegrable (by norm_num)) (isTest_coordDeriv j hφ)
      have hi3 : Integrable (fun x => pressure x * coordDeriv i φ x) volume :=
        isTest_integrable_mul_of_locallyIntegrable hw.1 (isTest_coordDeriv i hφ)
      have hi12 : Integrable (fun x => -velocity x i * laplace φ x -
          ∑ j : Fin 3, velocity x i * velocity x j * coordDeriv j φ x) volume := hi1.sub hi2
      rw [integral_sub hi12 hi3, integral_sub hi1 hi2] at hmom
      rw [← integral_neg_mul_laplace (hu6 i) (hg_weak i) hφ]
      have hconv_sum : (∫ x, ∑ j : Fin 3, velocity x i * velocity x j * coordDeriv j φ x) =
          ∑ j : Fin 3, ∫ x, velocity x i * velocity x j * coordDeriv j φ x := by
        rw [integral_finsetSum]
        intro j _
        have : ENNReal.HolderTriple 6 3 2 := holderTriple_6_3_2
        have huu : MemLp (fun x => velocity x i * velocity x j) 2 volume := (hu3 j).mul' (hu6 i)
        exact isTest_integrable_mul_of_locallyIntegrable
          (huu.locallyIntegrable (by norm_num)) (isTest_coordDeriv j hφ)
      rw [← hconv_sum]
      linarith
    have ht_visc : Tendsto
        (fun n : ℕ => ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, g i j x * coordDeriv j (fun y => moll n (fun z => velocity z i) y * cutoff R y ^ 2) x)
        atTop
        (𝓝 ((∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x ^ 2 * cutoff R x ^ 2) +
          2 * ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, g i j x * velocity x i * cutoff R x * coordDeriv j (cutoff R) x)) := by
      have hsum := tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_viscous_moll (hu6 i) (hg2 i) (hg_weak i) hR
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum
    have ht_conv : Tendsto
        (fun n : ℕ => ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, velocity x i * velocity x j *
            coordDeriv j (fun y => moll n (fun z => velocity z i) y * cutoff R y ^ 2) x)
        atTop
        (𝓝 (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, velocity x j * velocity x i ^ 2 * cutoff R x * coordDeriv j (cutoff R) x)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_convective_moll (hu6 i) (hg2 i) (hg_weak i) hu3 hdiv hR
    have ht_pres := tendsto_pressure_moll hu3 hp hdiv hR
    have ht_rhs := ht_conv.add ht_pres
    have huniq := tendsto_nhds_unique (ht_visc.congr heq_n) ht_rhs
    linarith
  have ht_lhs : Tendsto
      (fun k : ℕ => ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x ^ 2 * cutoff (radSeq k) x ^ 2)
      atTop (𝓝 (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => tendsto_energy_cutoff (hg2 i j)
  have ht_rhs : Tendsto
      (fun k : ℕ =>
        -2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x * velocity x i * cutoff (radSeq k) x *
            coordDeriv j (cutoff (radSeq k)) x) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, velocity x j * velocity x i ^ 2 * cutoff (radSeq k) x *
            coordDeriv j (cutoff (radSeq k)) x) +
        2 * (∑ i : Fin 3, ∫ x, pressure x * velocity x i * cutoff (radSeq k) x *
            coordDeriv i (cutoff (radSeq k)) x))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun k : ℕ => ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x * velocity x i * cutoff (radSeq k) x *
            coordDeriv j (cutoff (radSeq k)) x)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => tendsto_error_viscous (hg2 i j) (hu6 i) j
    have h2 : Tendsto
        (fun k : ℕ => ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, velocity x j * velocity x i ^ 2 *
            cutoff (radSeq k) x * coordDeriv j (cutoff (radSeq k)) x)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => tendsto_error_convective (hu3 j) (hu6 i) j
    have h3 : Tendsto
        (fun k : ℕ => ∑ i : Fin 3, ∫ x, pressure x * velocity x i * cutoff (radSeq k) x *
            coordDeriv i (cutoff (radSeq k)) x)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_error_pressure hp (hu3 i) i
    simpa using ((h1.const_mul (-2)).add h2).add (h3.const_mul 2)
  have hsum_zero : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, g i j x ^ 2) = 0 :=
    tendsto_nhds_unique (ht_lhs.congr hR_id) ht_rhs
  have hu_comp_zero : ∀ i : Fin 3, (fun x => velocity x i) =ᵐ[volume] 0 := by
    intro i
    have hsum_i : (∑ j : Fin 3, ∫ x, g i j x ^ 2) = 0 := by
      have hnonneg : ∀ i' ∈ (Finset.univ : Finset (Fin 3)),
          0 ≤ ∑ j : Fin 3, ∫ x, g i' j x ^ 2 :=
        fun i' _ => Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg (g i' j x)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
    have hg_zero : ∀ j : Fin 3, g i j =ᵐ[volume] 0 := by
      intro j
      have hgj_zero : (∫ x, g i j x ^ 2) = 0 := by
        have hnonneg : ∀ j' ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ∫ x, g i j' x ^ 2 :=
          fun j' _ => integral_nonneg fun x => sq_nonneg (g i j' x)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_i j (Finset.mem_univ j)
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
      have hsq_int : Integrable (fun x => g i j x ^ 2) volume := by
        simpa [sq] using integrable_mul_of_memLp_holder (hg2 i j) (hg2 i j)
      have hsq_ae : (fun x => g i j x ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (g i j x))
          hsq_int).mp hgj_zero
      filter_upwards [hsq_ae] with x hx
      simpa [sq_eq_zero_iff] using hx
    exact ae_eq_zero_of_weakGrad_ae_zero (hu6 i) (hg_weak i) hg_zero
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin 3, velocity x i = 0 := ae_all_iff.mpr hu_comp_zero
  filter_upwards [hall] with x hx
  ext i
  exact hx i

end OMAProof.BoussinesqL3

open MeasureTheory OMAProof.BoussinesqL3 in
theorem OMA.solution : OMA.R_arxiv_2603_16658_R1.H1 := by
  intro r _hr gravity velocity temperature pressure hcase _hgrav huFE hTFE hweak
  rcases hcase with hu0 | ⟨hu3, hp⟩
  · have hu3 : ∀ i : Fin 3, MemLp (fun x => velocity x i) 3 volume := by
      intro i
      have hi0 : (fun x => velocity x i) =ᵐ[volume] (0 : OMA.S_arxiv_2603_16658.Space → ℝ) := by
        filter_upwards [hu0] with x hx
        simp [hx]
      exact (MemLp.zero (p := 3) (μ := volume)).ae_eq hi0.symm
    have hT0 : temperature =ᵐ[volume] 0 :=
      temperature_ae_zero_of_memLp_three hu3 hTFE hweak
    filter_upwards [hu0, hT0] with x hxu hxT
    exact ⟨hxu, hxT⟩
  · have hT0 : temperature =ᵐ[volume] 0 :=
      temperature_ae_zero_of_memLp_three hu3 hTFE hweak
    have hu0 : ∀ᵐ x ∂volume, velocity x = 0 :=
      velocity_ae_zero_of_memLp hu3 hp huFE hT0 hweak
    filter_upwards [hu0, hT0] with x hxu hxT
    exact ⟨hxu, hxT⟩
