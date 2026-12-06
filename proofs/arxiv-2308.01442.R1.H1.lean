-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2308_01442_R1

/-!
Proof of `OMA.R_arxiv_2308_01442_R1.H1` for arXiv:2308.01442 (Rubio de Francia's conjecture):
1. Unconditional necessity: if `T^Ω` is bounded on `L²(w)` uniformly over countable collections `Ω`
   of pairwise disjoint intervals, then `w ∈ A_1`.
2. Sufficiency for uniformly bounded weights: if `0 < m ≤ w ≤ M`, then `T^Ω` is bounded on `L²(w)`.
-/

namespace OMA.Proof_arxiv_2308_01442_R1_H1

open MeasureTheory FourierTransform Set Filter OMA.S_arxiv_2308_01442
open scoped Topology ENNReal RealInnerProductSpace

/-! ### Part 2: Uniformly bounded weights -/

private lemma rubioDeFranciaSquareFunction_rpow_two (Ω : Set (Set ℝ))
    (hΩ : ∀ ω ∈ Ω, ω.OrdConnected) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    rubioDeFranciaSquareFunction Ω hΩ f x ^ (2 : ℝ) =
      ∑' ω : Ω, ‖fourierRestriction ω.1 (hΩ ω.1 ω.2) f x‖ₑ ^ (2 : ℝ) := by
  unfold rubioDeFranciaSquareFunction
  rw [← ENNReal.rpow_mul]
  norm_num

private lemma lintegral_enorm_rpow_two_eq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) = ‖g‖ₑ ^ (2 : ℝ) := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

private lemma lintegral_fourierTransformₗᵢ_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ ξ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) ξ‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
  rw [lintegral_enorm_rpow_two_eq, lintegral_enorm_rpow_two_eq]
  congr 1
  rw [← ofReal_norm, ← ofReal_norm, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]

private lemma lintegral_fourierTransformₗᵢ_symm_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ x, ‖((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) x‖ₑ ^ (2 : ℝ) = ∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ) := by
  rw [lintegral_enorm_rpow_two_eq, lintegral_enorm_rpow_two_eq]
  congr 1
  rw [← ofReal_norm, ← ofReal_norm, (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map]

private lemma lintegral_fourierRestriction_eq (ω : Set ℝ) (hω : ω.OrdConnected)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ x, ‖fourierRestriction ω hω f x‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ in ω, ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) ξ‖ₑ ^ (2 : ℝ) := by
  unfold fourierRestriction
  rw [lintegral_fourierTransformₗᵢ_symm_eq]
  have hae : (MemLp.toLp (ω.indicator (Lp.fourierTransformₗᵢ ℝ ℂ f))
      ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).indicator hω.measurableSet) : ℝ → ℂ)
      =ᵐ[volume] ω.indicator (Lp.fourierTransformₗᵢ ℝ ℂ f) :=
    MemLp.coeFn_toLp _
  calc ∫⁻ ξ, ‖(MemLp.toLp (ω.indicator (Lp.fourierTransformₗᵢ ℝ ℂ f))
        ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).indicator hω.measurableSet)) ξ‖ₑ ^ (2 : ℝ)
      = ∫⁻ ξ, ‖ω.indicator (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [hξ]
    _ = ∫⁻ ξ, ω.indicator (fun t => ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) t‖ₑ ^ (2 : ℝ)) ξ := by
        refine lintegral_congr fun ξ => ?_
        by_cases hξ : ξ ∈ ω <;> simp [hξ]
    _ = ∫⁻ ξ in ω, ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_indicator hω.measurableSet _

private lemma rubio_bounded_of_uniform_bounds {w : ℝ → ℝ}
    (_hw : IsWeight w) (hb : ∃ m M : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ w x ∧ w x ≤ M) :
    RubioDeFranciaBoundedOnL2Weighted w := by
  rcases hb with ⟨m, M, hm, hbounds⟩
  have hM_nonneg : 0 ≤ M := le_trans hm.le ((hbounds 0).1.trans (hbounds 0).2)
  refine ⟨ENNReal.ofReal (M / m), ENNReal.ofReal_ne_top, fun Ω hΩ hΩc hΩd f => ?_⟩
  have : Countable Ω := hΩc.to_subtype
  have htsum : ∫⁻ x, rubioDeFranciaSquareFunction Ω hΩ f x ^ (2 : ℝ) ≤
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
    simp_rw [rubioDeFranciaSquareFunction_rpow_two]
    rw [lintegral_tsum fun ω => ((Lp.aestronglyMeasurable _).enorm).pow_const (2 : ℝ)]
    simp_rw [lintegral_fourierRestriction_eq]
    have hdisj : Pairwise (Function.onFun Disjoint fun ω : Ω => ω.1) := fun ω₁ ω₂ hne =>
      hΩd ω₁.2 ω₂.2 (fun heq => hne (Subtype.ext heq))
    rw [← lintegral_iUnion (fun ω : Ω => (hΩ ω.1 ω.2).measurableSet) hdisj]
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_fourierTransformₗᵢ_eq f).le
  have hM_mul : ENNReal.ofReal M = ENNReal.ofReal (M / m) * ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_mul (div_nonneg hM_nonneg hm.le), div_mul_cancel₀ M hm.ne']
  calc ∫⁻ x, rubioDeFranciaSquareFunction Ω hΩ f x ^ (2 : ℝ) * ENNReal.ofReal (w x)
      ≤ ∫⁻ x, rubioDeFranciaSquareFunction Ω hΩ f x ^ (2 : ℝ) * ENNReal.ofReal M := by
        refine lintegral_mono fun x => ?_
        gcongr
        exact (hbounds x).2
    _ = ENNReal.ofReal M * ∫⁻ x, rubioDeFranciaSquareFunction Ω hΩ f x ^ (2 : ℝ) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    _ ≤ ENNReal.ofReal M * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (M / m) * (ENNReal.ofReal m * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) := by
        rw [hM_mul, mul_assoc]
    _ = ENNReal.ofReal (M / m) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal m := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm (ENNReal.ofReal m)]
    _ ≤ ENNReal.ofReal (M / m) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w x) := by
        gcongr with x
        exact (hbounds x).1

/-! ### Part 1a: L¹ ∩ L² compatibility for the L² Fourier transform -/

private lemma fourierTransformₗᵢ_ae_eq_fourier (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : Integrable (f : ℝ → ℂ) volume) :
    (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
  have hloc₁ : LocallyIntegrable (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 (f : ℝ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hloc₂ : LocallyIntegrable (𝓕 (f : ℝ → ℂ)) volume := hcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc₁ hloc₂ fun g hg_diff hg_cpt => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let gs : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
  have h1 : ∫ ξ, g ξ • (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ =
      Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ ℝ ℂ f) gs := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp [gs, Complex.real_smul]
  have h2 : Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ ℝ ℂ f) gs =
      ∫ x, (𝓕 (gs : ℝ → ℂ) x) • (f : ℝ → ℂ) x := by
    change Lp.toTemperedDistribution (𝓕 f) gs = _
    rw [← Lp.fourier_toTemperedDistribution_eq f, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    rfl
  have h3 : ∫ x, (𝓕 (gs : ℝ → ℂ) x) • (f : ℝ → ℂ) x =
      ∫ ξ, (gs : ℝ → ℂ) ξ • (𝓕 (f : ℝ → ℂ)) ξ := by
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner gs.integrable hf
    simpa [VectorFourier.fourierIntegral, Real.fourier_eq, LinearMap.flip_apply,
      real_inner_comm] using hflip
  have h4 : ∫ ξ, (gs : ℝ → ℂ) ξ • (𝓕 (f : ℝ → ℂ)) ξ =
      ∫ ξ, g ξ • (𝓕 (f : ℝ → ℂ)) ξ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp [gs, Complex.real_smul]
  rw [h1, h2, h3, h4]

private lemma fourierTransformₗᵢ_symm_ae_eq_fourierInv (h : Lp ℂ 2 (volume : Measure ℝ))
    (hh : Integrable (h : ℝ → ℂ) volume) :
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (h : ℝ → ℂ) := by
  have hloc₁ : LocallyIntegrable ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h : ℝ → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕⁻ (h : ℝ → ℂ)) := by
    have hrewrite : (𝓕⁻ (h : ℝ → ℂ)) = fun x => 𝓕 (h : ℝ → ℂ) (-x) := by
      ext x
      exact Real.fourierInv_eq_fourier_neg _ x
    rw [hrewrite]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hh).comp continuous_neg
  have hloc₂ : LocallyIntegrable (𝓕⁻ (h : ℝ → ℂ)) volume := hcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc₁ hloc₂ fun g hg_diff hg_cpt => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let gs : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
  have h1 : ∫ x, g x • ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h : ℝ → ℂ) x =
      Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h) gs := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [gs, Complex.real_smul]
  have h2 : Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h) gs =
      ∫ ξ, (𝓕⁻ (gs : ℝ → ℂ) ξ) • (h : ℝ → ℂ) ξ := by
    change Lp.toTemperedDistribution (𝓕⁻ h) gs = _
    rw [← Lp.fourierInv_toTemperedDistribution_eq h, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    rw [SchwartzMap.fourierInv_coe]
  have h3 : ∫ ξ, (𝓕⁻ (gs : ℝ → ℂ) ξ) • (h : ℝ → ℂ) ξ =
      ∫ x, (gs : ℝ → ℂ) x • (𝓕⁻ (h : ℝ → ℂ)) x := by
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (L := -innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner.neg gs.integrable hh
    refine hflip.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, neg_neg, innerₗ_apply_apply]
    rw [real_inner_comm]
  have h4 : ∫ x, (gs : ℝ → ℂ) x • (𝓕⁻ (h : ℝ → ℂ)) x =
      ∫ x, g x • (𝓕⁻ (h : ℝ → ℂ)) x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [gs, Complex.real_smul]
  rw [h1, h2, h3, h4]

/-! ### Part 1b: Explicit Fourier bounds on indicator test functions -/

private lemma half_le_cos_of_abs_le_pi_div_three {t : ℝ} (ht : |t| ≤ Real.pi / 3) :
    (1 : ℝ) / 2 ≤ Real.cos t := by
  rw [← Real.cos_abs t, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos]) ht

private lemma exp_mul_fourier_indicator_Icc (x₀ r ξ : ℝ) (hr : 0 < r) :
    Complex.exp (↑(2 * Real.pi * (x₀ * ξ)) * Complex.I) *
      𝓕 ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))) ξ =
      ((∫ u in (-r)..r, Real.cos (2 * Real.pi * (u * ξ)) : ℝ) : ℂ) := by
  have hfour : 𝓕 ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))) ξ =
      ∫ y in (x₀ - r)..(x₀ + r), Complex.exp (↑(-2 * Real.pi * (y * ξ)) * Complex.I) := by
    rw [Real.fourier_eq']
    have h1 : (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I) •
        (Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ)) y) =
        (Set.Icc (x₀ - r) (x₀ + r)).indicator
          (fun y => Complex.exp (↑(-2 * Real.pi * (y * ξ)) * Complex.I)) := by
      ext y
      by_cases hy : y ∈ Set.Icc (x₀ - r) (x₀ + r)
      · simp [hy]
        ring_nf
      · simp [hy]
    rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hfour, ← intervalIntegral.integral_const_mul]
  have hshift :
      (∫ y in (x₀ - r)..(x₀ + r),
        Complex.exp (↑(2 * Real.pi * (x₀ * ξ)) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * (y * ξ)) * Complex.I)) =
      ∫ u in (-r)..r, Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => Complex.exp (↑(-2 * Real.pi * ((y - x₀) * ξ)) * Complex.I))
      (a := -r) (b := r) x₀
    have hcomb : ∀ y : ℝ,
        Complex.exp (↑(2 * Real.pi * (x₀ * ξ)) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * (y * ξ)) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * ((y - x₀) * ξ)) * Complex.I) := by
      intro y
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hcomb]
    rw [show x₀ - r = -r + x₀ by ring, show x₀ + r = r + x₀ by ring, ← hcomp]
    congr 1
    ext u
    ring_nf
  rw [hshift]
  have hint : IntervalIntegrable
      (fun u : ℝ => Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)) volume (-r) r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rw [show (∫ u in (-r)..r, Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)).re =
        RCLike.re (∫ u in (-r)..r, Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)) from rfl]
    rw [← intervalIntegral.intervalIntegral_re hint]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change (Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re, show -2 * Real.pi * (u * ξ) = -(2 * Real.pi * (u * ξ)) by ring,
      Real.cos_neg]
  · simp only [Complex.ofReal_im]
    rw [show (∫ u in (-r)..r, Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)).im =
        RCLike.im (∫ u in (-r)..r, Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)) from rfl]
    rw [← intervalIntegral.intervalIntegral_im hint]
    have hre : (∫ u in (-r)..r, RCLike.im (Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I))) =
        ∫ u in (-r)..r, Real.sin (-2 * Real.pi * (u * ξ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      change (Complex.exp (↑(-2 * Real.pi * (u * ξ)) * Complex.I)).im = _
      exact Complex.exp_ofReal_mul_I_im _
    rw [hre]
    have hneg : ∫ u in (-r)..r, Real.sin (-2 * Real.pi * ((-u) * ξ)) =
        ∫ u in (-r)..r, Real.sin (-2 * Real.pi * (u * ξ)) := by
      simpa using intervalIntegral.integral_comp_neg
        (f := fun u : ℝ => Real.sin (-2 * Real.pi * (u * ξ))) (a := -r) (b := r)
    have hodd : (fun u : ℝ => Real.sin (-2 * Real.pi * ((-u) * ξ))) =
        fun u : ℝ => -Real.sin (-2 * Real.pi * (u * ξ)) := by
      ext u
      rw [show -2 * Real.pi * ((-u) * ξ) = -(-2 * Real.pi * (u * ξ)) by ring, Real.sin_neg]
    rw [hodd, intervalIntegral.integral_neg] at hneg
    linarith

private lemma r_le_integral_cos {r ξ : ℝ} (hr : 0 < r) (hξ : |ξ| ≤ 1 / (8 * r)) :
    r ≤ ∫ u in (-r)..r, Real.cos (2 * Real.pi * (u * ξ)) := by
  have h1 : ∫ _u in (-r)..r, ((1 : ℝ) / 2) = r := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hcont_cos : Continuous (fun u : ℝ => Real.cos (2 * Real.pi * (u * ξ))) := by fun_prop
  calc r = ∫ _u in (-r)..r, ((1 : ℝ) / 2) := h1.symm
    _ ≤ ∫ u in (-r)..r, Real.cos (2 * Real.pi * (u * ξ)) := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hcont_cos.intervalIntegrable (μ := volume) (-r) r) fun u hu => ?_
        apply half_le_cos_of_abs_le_pi_div_three
        have hu_abs : |u| ≤ r := abs_le.mpr ⟨hu.1, hu.2⟩
        calc |2 * Real.pi * (u * ξ)|
            = 2 * Real.pi * (|u| * |ξ|) := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul]
          _ ≤ 2 * Real.pi * (r * (1 / (8 * r))) := by
              gcongr
          _ = Real.pi / 4 := by
              field_simp
              ring
          _ ≤ Real.pi / 3 := by
              linarith [Real.pi_pos]

private lemma norm_fourierInv_indicator_lower_bound {a b x₀ r ξ₀ δ x : ℝ}
    (hab : a < b) (hr : 0 < r) (hδ : 0 < δ)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hδ_le : δ ≤ 1 / (16 * (b - a)))
    (hfreq : ∀ η ∈ Set.Icc (-δ) δ, |η + ξ₀| ≤ 1 / (8 * r)) :
    δ * r ≤ ‖𝓕⁻ ((Set.Ico (ξ₀ - δ) (ξ₀ + δ)).indicator
      (𝓕 ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))))) x‖ := by
  let J : Set ℝ := Set.Icc (x₀ - r) (x₀ + r)
  let f₀ : ℝ → ℂ := J.indicator (fun _ => (1 : ℂ))
  let ω : Set ℝ := Set.Ico (ξ₀ - δ) (ξ₀ + δ)
  let g : ℝ → ℝ := fun ξ => ∫ u in (-r)..r, Real.cos (2 * Real.pi * (u * ξ))
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  have hF_cont : Continuous (𝓕 f₀) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf₀_int
  have hg_cont : Continuous g := by
    have hgeq : g = fun ξ =>
        (Complex.exp (↑(2 * Real.pi * (x₀ * ξ)) * Complex.I) * 𝓕 f₀ ξ).re := by
      ext ξ
      rw [exp_mul_fourier_indicator_Icc x₀ r ξ hr]
      rfl
    rw [hgeq]
    fun_prop
  let θ : ℝ := -2 * Real.pi * ((x - x₀) * ξ₀)
  have hnorm_eq :
      ‖𝓕⁻ (ω.indicator (𝓕 f₀)) x‖ =
        ‖Complex.exp (↑θ * Complex.I) * 𝓕⁻ (ω.indicator (𝓕 f₀)) x‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq]
  refine le_trans ?_ (Complex.re_le_norm _)
  have hinv : 𝓕⁻ (ω.indicator (𝓕 f₀)) x =
      ∫ ξ in (ξ₀ - δ)..(ξ₀ + δ), Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * 𝓕 f₀ ξ := by
    rw [Real.fourierInv_eq']
    have h1 : (fun ξ : ℝ => Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) •
        ω.indicator (𝓕 f₀) ξ) =
        ω.indicator (fun ξ => Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * 𝓕 f₀ ξ) := by
      ext ξ
      by_cases hξ : ξ ∈ ω
      · simp [hξ]
        left
        ring_nf
      · simp [hξ]
    rw [h1, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hinv, ← intervalIntegral.integral_const_mul]
  have hshift :
      (∫ ξ in (ξ₀ - δ)..(ξ₀ + δ),
        Complex.exp (↑θ * Complex.I) *
          (Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * 𝓕 f₀ ξ)) =
      ∫ η in (-δ)..δ,
        Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ) := by
    have hcomb : ∀ ξ : ℝ,
        Complex.exp (↑θ * Complex.I) *
          (Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * 𝓕 f₀ ξ) =
        Complex.exp (↑(2 * Real.pi * ((x - x₀) * (ξ - ξ₀))) * Complex.I) *
          (Complex.exp (↑(2 * Real.pi * (x₀ * ξ)) * Complex.I) * 𝓕 f₀ ξ) := by
      intro ξ
      rw [← mul_assoc (Complex.exp _), ← Complex.exp_add,
        ← mul_assoc (Complex.exp _), ← Complex.exp_add]
      congr 2
      simp only [θ]
      push_cast
      ring
    have hexp_f₀ : ∀ ξ : ℝ,
        Complex.exp (↑(2 * Real.pi * (x₀ * ξ)) * Complex.I) * 𝓕 f₀ ξ = (g ξ : ℂ) :=
      fun ξ => exp_mul_fourier_indicator_Icc x₀ r ξ hr
    simp_rw [hcomb, hexp_f₀]
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun ξ : ℝ =>
        Complex.exp (↑(2 * Real.pi * ((x - x₀) * (ξ - ξ₀))) * Complex.I) * (g ξ : ℂ))
      (a := -δ) (b := δ) ξ₀
    rw [show ξ₀ - δ = -δ + ξ₀ by ring, show ξ₀ + δ = δ + ξ₀ by ring, ← hcomp]
    congr 1
    ext η
    simp [add_sub_cancel_right]
  rw [hshift]
  have hint : IntervalIntegrable
      (fun η : ℝ => Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ))
      volume (-δ) δ := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hg_shift : Continuous (fun η : ℝ => g (η + ξ₀)) := hg_cont.comp (continuous_id.add continuous_const)
    fun_prop
  rw [show (∫ η in (-δ)..δ,
      Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ)).re =
      RCLike.re (∫ η in (-δ)..δ,
        Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ)) from rfl]
  rw [← intervalIntegral.intervalIntegral_re hint]
  have hconst : ∫ _η in (-δ)..δ, ((1 : ℝ) / 2 * r) = δ * r := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hconst]
  have hint_re : IntervalIntegrable
      (fun η : ℝ => RCLike.re
        (Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ)))
      volume (-δ) δ := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hg_shift : Continuous (fun η : ℝ => g (η + ξ₀)) := hg_cont.comp (continuous_id.add continuous_const)
    have hcont_prod : Continuous (fun η : ℝ =>
        Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ)) := by
      fun_prop
    exact Complex.continuous_re.comp hcont_prod
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_re fun η hη => ?_
  change (1 : ℝ) / 2 * r ≤
    (Complex.exp (↑(2 * Real.pi * ((x - x₀) * η)) * Complex.I) * (g (η + ξ₀) : ℂ)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  have hcos : (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * ((x - x₀) * η)) := by
    apply half_le_cos_of_abs_le_pi_div_three
    have hdiff : |x - x₀| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hx₀.2], by linarith [hx.2, hx₀.1]⟩
    have hη_abs : |η| ≤ δ := abs_le.mpr ⟨hη.1, hη.2⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    calc |2 * Real.pi * ((x - x₀) * η)|
        = 2 * Real.pi * (|x - x₀| * |η|) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul]
      _ ≤ 2 * Real.pi * ((b - a) * (1 / (16 * (b - a)))) := by
          gcongr
          exact hη_abs.trans hδ_le
      _ = Real.pi / 8 := by
          field_simp
          ring
      _ ≤ Real.pi / 3 := by
          linarith [Real.pi_pos]
  have hg_ge : r ≤ g (η + ξ₀) := r_le_integral_cos hr (hfreq η hη)
  exact mul_le_mul hcos hg_ge hr.le (by linarith)

/-! ### Part 1c: Finding a Lebesgue point and tiny cube `J` -/

private lemma exists_lebesgue_interval {w : ℝ → ℝ} (hw : IsWeight w) {a b α₀ ε : ℝ}
    (hab : a < b) (hα₀ : 0 ≤ α₀) (hε : 0 < ε)
    (hα : essInf (fun x => ENNReal.ofReal (w x)) (volume.restrict (Set.Icc a b)) =
      ENNReal.ofReal α₀) :
    ∃ x₀ r : ℝ, x₀ ∈ Set.Ioo a b ∧ 0 < r ∧ r ≤ (b - a) / 8 ∧
      ∫⁻ x in Set.Icc (x₀ - r) (x₀ + r), ENNReal.ofReal (w x) ≤
        ENNReal.ofReal (2 * r * (α₀ + ε)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let F : ℝ → ℝ := fun y => ∫ t in a..y, w t
  let S : Set ℝ := {x : ℝ | ENNReal.ofReal (w x) < ENNReal.ofReal (α₀ + ε / 2)}
  have hS_pos : μ S ≠ 0 := by
    intro hzero
    have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (α₀ + ε / 2) ≤ ENNReal.ofReal (w x) := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ ENNReal.ofReal (α₀ + ε / 2) ≤ ENNReal.ofReal (w x)} = S := by
        ext x
        simp [S]
      rw [hset]
      exact hzero
    have hle : ENNReal.ofReal (α₀ + ε / 2) ≤
        essInf (fun x => ENNReal.ofReal (w x)) μ :=
      le_essInf_of_ae_le _ hae
    rw [hα] at hle
    have hlt : ENNReal.ofReal α₀ < ENNReal.ofReal (α₀ + ε / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge hle hlt
  have hderiv_ae : ∀ᵐ x ∂μ, HasDerivAt F (w x) x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw.2] with x hx
    exact hx a
  have hIoo_ae : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b := by
    have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := ae_restrict_mem measurableSet_Icc
    have hne_a : ∀ᵐ x ∂μ, x ≠ a := ae_restrict_of_ae (by simp [ae_iff])
    have hne_b : ∀ᵐ x ∂μ, x ≠ b := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [hmem, hne_a, hne_b] with x hx hxa hxb
    exact ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩
  have hex : ∃ x₀ : ℝ, x₀ ∈ Set.Ioo a b ∧ HasDerivAt F (w x₀) x₀ ∧ x₀ ∈ S := by
    by_contra hnone
    push Not at hnone
    have hae_notS : ∀ᵐ x ∂μ, x ∉ S := by
      filter_upwards [hIoo_ae, hderiv_ae] with x hx hdx
      exact hnone x hx hdx
    rw [ae_iff] at hae_notS
    have hS0 : μ S = 0 := by simpa using hae_notS
    exact hS_pos hS0
  rcases hex with ⟨x₀, hx₀_Ioo, hderiv, hx₀_S⟩
  have hwx₀_lt : w x₀ < α₀ + ε / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hx₀_S
  have hslope_r : Tendsto (fun r : ℝ => r⁻¹ * (F (x₀ + r) - F x₀)) (𝓝[>] 0) (𝓝 (w x₀)) := by
    have h0 := hderiv.tendsto_slope_zero
    have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun r hr => ne_of_gt hr
    simpa [smul_eq_mul] using h0.mono_left hle
  have hslope_l : Tendsto (fun r : ℝ => (-r)⁻¹ * (F (x₀ + (-r)) - F x₀)) (𝓝[>] 0) (𝓝 (w x₀)) := by
    have h0 := hderiv.tendsto_slope_zero
    have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun r hr => neg_ne_zero.mpr (ne_of_gt hr)
    simpa [smul_eq_mul, Function.comp_def] using h0.comp hneg
  have hslope_sym : Tendsto (fun r : ℝ => (F (x₀ + r) - F (x₀ - r)) / r)
      (𝓝[>] 0) (𝓝 (2 * w x₀)) := by
    have hadd := hslope_r.add hslope_l
    rw [show w x₀ + w x₀ = 2 * w x₀ by ring] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr0 : r ≠ 0 := ne_of_gt hr
    simp only [sub_eq_add_neg]
    field_simp [hr0]
    ring
  have hev₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (F (x₀ + r) - F (x₀ - r)) / r < 2 * (α₀ + ε) :=
    hslope_sym.eventually (gt_mem_nhds (by linarith))
  have hev₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 ((b - a) / 8) := Ioo_mem_nhdsGT (by linarith)
  rcases (hev₁.and hev₂).exists with ⟨r, hr_bound, hr_pos, hr_lt⟩
  have hr_eighth : r ≤ (b - a) / 8 := le_of_lt hr_lt
  have hint_diff : F (x₀ + r) - F (x₀ - r) = ∫ t in Set.Icc (x₀ - r) (x₀ + r), w t := by
    have hi1 : IntervalIntegrable w volume a (x₀ - r) :=
      (hw.2.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hi2 : IntervalIntegrable w volume a (x₀ + r) :=
      (hw.2.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hsub := intervalIntegral.integral_interval_sub_left hi2 hi1
    dsimp only [F]
    rw [hsub, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hint_le : ∫ t in Set.Icc (x₀ - r) (x₀ + r), w t ≤ 2 * r * (α₀ + ε) := by
    rw [← hint_diff]
    have hmul := (div_lt_iff₀ hr_pos).mp hr_bound
    linarith
  have hlint_eq : ∫⁻ x in Set.Icc (x₀ - r) (x₀ + r), ENNReal.ofReal (w x) =
      ENNReal.ofReal (∫ t in Set.Icc (x₀ - r) (x₀ + r), w t) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal
      (hw.2.integrableOn_isCompact isCompact_Icc)
      (Filter.Eventually.of_forall fun x => (hw.1 x).le)
  refine ⟨x₀, r, hx₀_Ioo, hr_pos, hr_eighth, ?_⟩
  rw [hlint_eq]
  exact ENNReal.ofReal_le_ofReal hint_le

/-! ### Part 1d: Unconditional necessity `RubioDeFranciaBoundedOnL2Weighted w → IsA1 w` -/

private lemma fourierRestriction_indicator_ae_eq (x₀ r c d : ℝ)
    (hf₀_memLp : MemLp ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))) 2 volume) :
    (fourierRestriction (Set.Ico c d) Set.ordConnected_Ico (hf₀_memLp.toLp _) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ ((Set.Ico c d).indicator
        (𝓕 ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))))) := by
  set f₀ : ℝ → ℂ := (Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))
  set f : Lp ℂ 2 (volume : Measure ℝ) := hf₀_memLp.toLp f₀
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  have hf_ae : (f : ℝ → ℂ) =ᵐ[volume] f₀ := MemLp.coeFn_toLp hf₀_memLp
  have hf_int : Integrable (f : ℝ → ℂ) volume := hf₀_int.congr hf_ae.symm
  have hFf_ae : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] 𝓕 f₀ := by
    filter_upwards [fourierTransformₗᵢ_ae_eq_fourier f hf_int] with ξ hξ
    rw [hξ]
    exact Real.fourier_congr_ae hf_ae ξ
  have hFf₀_cont : Continuous (𝓕 f₀) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf₀_int
  have hmem : MemLp ((Set.Ico c d).indicator (Lp.fourierTransformₗᵢ ℝ ℂ f)) 2 volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).indicator Set.ordConnected_Ico.measurableSet
  set h : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _
  have hh_ae : (h : ℝ → ℂ) =ᵐ[volume] (Set.Ico c d).indicator (𝓕 f₀) := by
    filter_upwards [MemLp.coeFn_toLp hmem, hFf_ae] with ξ h1 h2
    rw [h1]
    by_cases hξ : ξ ∈ Set.Ico c d <;> simp [hξ, h2]
  have hω_int : Integrable ((Set.Ico c d).indicator (𝓕 f₀)) volume := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact (hFf₀_cont.integrableOn_Icc (a := c) (b := d)).mono_set Set.Ico_subset_Icc_self
  have hh_int : Integrable (h : ℝ → ℂ) volume := hω_int.congr hh_ae.symm
  change ((Lp.fourierTransformₗᵢ ℝ ℂ).symm h : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [fourierTransformₗᵢ_symm_ae_eq_fourierInv h hh_int] with x hx
  rw [hx, Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae hh_ae (-x)

private lemma exists_disjoint_intervals_lower_bound {a b x₀ r : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b) (hr : 0 < r) (hr_eighth : r ≤ (b - a) / 8)
    (hf₀_memLp : MemLp ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))) 2 volume) :
    ∃ (Ω : Set (Set ℝ)) (hΩ : ∀ s ∈ Ω, s.OrdConnected),
      Ω.Countable ∧ Ω.PairwiseDisjoint id ∧
      ∀ᵐ x ∂volume, x ∈ Set.Icc a b →
        ENNReal.ofReal (r / (256 * (b - a))) ≤
          rubioDeFranciaSquareFunction Ω hΩ (hf₀_memLp.toLp _) x ^ (2 : ℝ) := by
  let L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  let δ : ℝ := 1 / (16 * L)
  have hδ_pos : 0 < δ := by positivity
  let N : ℕ := ⌊2 * L / r⌋₊
  have hN_le : (N : ℝ) ≤ 2 * L / r := Nat.floor_le (by positivity)
  have hN_ge : L / r ≤ (N : ℝ) := by
    have hlt : 2 * L / r < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : 2 * L / r = 2 * (L / r) := by ring
    have h1 : 1 ≤ L / r := by
      rw [one_le_div hr]
      linarith
    linarith
  let ξc : Fin N → ℝ := fun k => -1 / (8 * r) + ((k.1 : ℝ) + 1 / 2) * (2 * δ)
  let ω : Fin N → Set ℝ := fun k => Set.Ico (ξc k - δ) (ξc k + δ)
  let Ω : Set (Set ℝ) := Set.range ω
  have hΩ_ord : ∀ s ∈ Ω, s.OrdConnected := by
    rintro s ⟨k, rfl⟩
    exact Set.ordConnected_Ico
  have hω_disj : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → Disjoint (ω k₁) (ω k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have hstep : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hy₁' : y < ξc k₁ + δ := hy₁.2
      have hy₂' : ξc k₂ - δ ≤ y := hy₂.1
      simp only [ξc] at hy₁' hy₂'
      nlinarith [hδ_pos]
    · have hstep : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hy₁' : ξc k₁ - δ ≤ y := hy₁.1
      have hy₂' : y < ξc k₂ + δ := hy₂.2
      simp only [ξc] at hy₁' hy₂'
      nlinarith [hδ_pos]
  have hω_inj : Function.Injective ω := by
    intro k₁ k₂ heq
    by_contra hne
    have hdisj := hω_disj k₁ k₂ hne
    rw [heq, disjoint_self] at hdisj
    have hne_mem : (ξc k₂ - δ) ∈ ω k₂ := ⟨le_refl _, by linarith⟩
    rw [hdisj] at hne_mem
    exact hne_mem
  have hΩ_disj : Ω.PairwiseDisjoint id := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    exact hω_disj k₁ k₂ (fun h => hne (congrArg ω h))
  refine ⟨Ω, hΩ_ord, Set.countable_range ω, hΩ_disj, ?_⟩
  have hHk_ae : ∀ k : Fin N,
      (fourierRestriction (ω k) (hΩ_ord (ω k) ⟨k, rfl⟩) (hf₀_memLp.toLp _) : ℝ → ℂ) =ᵐ[volume]
        𝓕⁻ ((ω k).indicator
          (𝓕 ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))))) :=
    fun k => fourierRestriction_indicator_ae_eq x₀ r (ξc k - δ) (ξc k + δ) hf₀_memLp
  have hall : ∀ᵐ x ∂volume, ∀ k : Fin N,
      fourierRestriction (ω k) (hΩ_ord (ω k) ⟨k, rfl⟩) (hf₀_memLp.toLp _) x =
        𝓕⁻ ((ω k).indicator
          (𝓕 ((Set.Icc (x₀ - r) (x₀ + r)).indicator (fun _ => (1 : ℂ))))) x :=
    ae_all_iff.mpr hHk_ae
  filter_upwards [hall] with x hx_all hx_Icc
  rw [rubioDeFranciaSquareFunction_rpow_two]
  let e : Fin N ≃ Ω := Equiv.ofInjective ω hω_inj
  rw [← Equiv.tsum_eq e, tsum_fintype]
  have hterm : ∀ k : Fin N,
      ENNReal.ofReal ((δ * r) ^ 2) ≤
        ‖fourierRestriction (e k).1 (hΩ_ord (e k).1 (e k).2) (hf₀_memLp.toLp _) x‖ₑ ^ (2 : ℝ) := by
    intro k
    have hfreq : ∀ η ∈ Set.Icc (-δ) δ, |η + ξc k| ≤ 1 / (8 * r) := by
      intro η hη
      have hk_lt : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
      have hNδ : (N : ℝ) * (2 * δ) ≤ 1 / (4 * r) := by
        calc (N : ℝ) * (2 * δ)
            ≤ (2 * L / r) * (2 * (1 / (16 * L))) := by gcongr
          _ = 1 / (4 * r) := by field_simp; ring
      have hlo : -1 / (8 * r) ≤ η + ξc k := by
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
        simp only [ξc]
        nlinarith [hη.1, hδ_pos]
      have hhi : η + ξc k ≤ 1 / (8 * r) := by
        have hstep : ((k.1 : ℝ) + 1) * (2 * δ) ≤ (N : ℝ) * (2 * δ) :=
          mul_le_mul_of_nonneg_right hk_lt (by linarith)
        have hhalf : -1 / (8 * r) + 1 / (4 * r) = 1 / (8 * r) := by ring
        simp only [ξc]
        linarith [hη.2, hstep, hNδ, hhalf]
      have hneg8 : -(1 / (8 * r)) = -1 / (8 * r) := by ring
      exact abs_le.mpr ⟨by linarith [hlo, hneg8], hhi⟩
    have hnorm_ge : δ * r ≤
        ‖fourierRestriction (e k).1 (hΩ_ord (e k).1 (e k).2) (hf₀_memLp.toLp _) x‖ := by
      change δ * r ≤ ‖fourierRestriction (ω k) (hΩ_ord (ω k) ⟨k, rfl⟩) (hf₀_memLp.toLp _) x‖
      rw [hx_all k]
      exact norm_fourierInv_indicator_lower_bound hab hr hδ_pos hx₀ hx_Icc (le_refl _) hfreq
    have hen_ge : ENNReal.ofReal (δ * r) ≤
        ‖fourierRestriction (e k).1 (hΩ_ord (e k).1 (e k).2) (hf₀_memLp.toLp _) x‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm_ge
    calc ENNReal.ofReal ((δ * r) ^ 2)
        = ENNReal.ofReal (δ * r) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, ENNReal.ofReal_pow (mul_pos hδ_pos hr).le]
      _ ≤ ‖fourierRestriction (e k).1 (hΩ_ord (e k).1 (e k).2) (hf₀_memLp.toLp _) x‖ₑ ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hen_ge (by norm_num)
  have hsum_ge : ENNReal.ofReal (r / (256 * L)) ≤
      ∑ k : Fin N, ENNReal.ofReal ((δ * r) ^ 2) := by
    calc ENNReal.ofReal (r / (256 * L))
        ≤ ENNReal.ofReal ((N : ℝ) * (δ * r) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc r / (256 * L)
              = (L / r) * ((1 / (16 * L)) * r) ^ 2 := by field_simp; ring
            _ ≤ (N : ℝ) * (δ * r) ^ 2 := by gcongr
      _ = (N : ENNReal) * ENNReal.ofReal ((δ * r) ^ 2) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ = ∑ _k : Fin N, ENNReal.ofReal ((δ * r) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hsum_ge.trans (Finset.sum_le_sum fun k _ => hterm k)

private lemma isA1_of_rubio_bounded {w : ℝ → ℝ} (hw : IsWeight w)
    (hbdd : RubioDeFranciaBoundedOnL2Weighted w) :
    IsA1 w := by
  rcases hbdd with ⟨C, hC_top, hC_ineq⟩
  let K : ENNReal := 512 * max C 1
  have hK_top : K ≠ ⊤ := by
    have hmax : max C 1 ≠ ⊤ := max_ne_top hC_top ENNReal.one_ne_top
    exact ENNReal.mul_ne_top (by norm_num) hmax
  have hK_pos : 0 < K := by
    have h1 : (1 : ENNReal) ≤ max C 1 := le_max_right C 1
    have h512 : (512 : ENNReal) ≤ K := by
      calc (512 : ENNReal) = 512 * 1 := (mul_one 512).symm
        _ ≤ 512 * max C 1 := by gcongr
    exact lt_of_lt_of_le (by norm_num) h512
  refine ⟨K, hK_top, fun a b hab => ?_⟩
  let α : ENNReal := essInf (fun x => ENNReal.ofReal (w x)) (volume.restrict (Set.Icc a b))
  by_cases hα_top : α = ⊤
  · change _ ≤ K * α
    rw [hα_top, ENNReal.mul_top hK_pos.ne']
    exact le_top
  let α₀ : ℝ := α.toReal
  have hα₀_nonneg : 0 ≤ α₀ := ENNReal.toReal_nonneg
  have hα_eq : α = ENNReal.ofReal α₀ := (ENNReal.ofReal_toReal hα_top).symm
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x)) / ENNReal.ofReal (b - a) ≤
        K * ENNReal.ofReal (α₀ + ε) := by
    intro ε hε
    rcases exists_lebesgue_interval hw hab hα₀_nonneg hε hα_eq with
      ⟨x₀, r, hx₀_Ioo, hr_pos, hr_eighth, hJ_w⟩
    have hL_pos : 0 < b - a := sub_pos.mpr hab
    let J : Set ℝ := Set.Icc (x₀ - r) (x₀ + r)
    have hf₀_memLp : MemLp (J.indicator (fun _ => (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_Icc (1 : ℂ) (Or.inr (by simp [Real.volume_Icc]))
    rcases exists_disjoint_intervals_lower_bound hab (Set.Ioo_subset_Icc_self hx₀_Ioo)
        hr_pos hr_eighth hf₀_memLp with ⟨Ω, hΩ_ord, hΩ_cnt, hΩ_disj, hT_lower⟩
    let f : Lp ℂ 2 (volume : Measure ℝ) := hf₀_memLp.toLp _
    have hRHS_eq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w x) =
        ∫⁻ x in J, ENNReal.ofReal (w x) := by
      calc ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w x)
          = ∫⁻ x, J.indicator (fun y => ENNReal.ofReal (w y)) x := by
            refine lintegral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hf₀_memLp] with x hx
            rw [hx]
            by_cases hmem : x ∈ J <;> simp [hmem]
        _ = ∫⁻ x in J, ENNReal.ofReal (w x) :=
            lintegral_indicator measurableSet_Icc _
    have hineq : ENNReal.ofReal (r / (256 * (b - a))) * ∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x) ≤
        C * ENNReal.ofReal (2 * r * (α₀ + ε)) := by
      calc ENNReal.ofReal (r / (256 * (b - a))) * ∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x)
          = ∫⁻ x in Set.Icc a b, ENNReal.ofReal (r / (256 * (b - a))) * ENNReal.ofReal (w x) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ x in Set.Icc a b,
              rubioDeFranciaSquareFunction Ω hΩ_ord f x ^ (2 : ℝ) * ENNReal.ofReal (w x) := by
            refine lintegral_mono_ae ?_
            have hres : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
                ENNReal.ofReal (r / (256 * (b - a))) ≤
                  rubioDeFranciaSquareFunction Ω hΩ_ord f x ^ (2 : ℝ) :=
              (ae_restrict_iff' measurableSet_Icc).mpr hT_lower
            filter_upwards [hres] with x hx
            gcongr
        _ ≤ ∫⁻ x, rubioDeFranciaSquareFunction Ω hΩ_ord f x ^ (2 : ℝ) * ENNReal.ofReal (w x) :=
            setLIntegral_le_lintegral _ _
        _ ≤ C * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w x) :=
            hC_ineq Ω hΩ_ord hΩ_cnt hΩ_disj f
        _ = C * ∫⁻ x in J, ENNReal.ofReal (w x) := by
            rw [hRHS_eq]
        _ ≤ C * ENNReal.ofReal (2 * r * (α₀ + ε)) := by
            gcongr
    have hmul : ENNReal.ofReal (256 / r) *
        (ENNReal.ofReal (r / (256 * (b - a))) * ∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x)) ≤
        ENNReal.ofReal (256 / r) * (C * ENNReal.ofReal (2 * r * (α₀ + ε))) := by
      gcongr
    have hlhs : ENNReal.ofReal (256 / r) *
        (ENNReal.ofReal (r / (256 * (b - a))) * ∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x)) =
        (∫⁻ x in Set.Icc a b, ENNReal.ofReal (w x)) / ENNReal.ofReal (b - a) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hcancel : (256 / r) * (r / (256 * (b - a))) = (b - a)⁻¹ := by
        field_simp
      rw [hcancel, ENNReal.ofReal_inv_of_pos hL_pos, div_eq_mul_inv, mul_comm]
    have hrhs : ENNReal.ofReal (256 / r) * (C * ENNReal.ofReal (2 * r * (α₀ + ε))) ≤
        K * ENNReal.ofReal (α₀ + ε) := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      have hcancel : (256 / r) * (2 * r * (α₀ + ε)) = 512 * (α₀ + ε) := by
        field_simp
        ring
      rw [hcancel, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc,
        mul_comm C 512]
      have hC_le : 512 * C ≤ K := by
        change 512 * C ≤ 512 * max C 1
        gcongr
        exact le_max_left C 1
      gcongr
    rw [hlhs] at hmul
    exact hmul.trans hrhs
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  let Kr : ℝ := K.toReal
  have hK_eq : K = ENNReal.ofReal Kr := (ENNReal.ofReal_toReal hK_top).symm
  have hKr_nonneg : 0 ≤ Kr := ENNReal.toReal_nonneg
  let ε : ℝ := (δ : ℝ) / (Kr + 1)
  have hε_pos : 0 < ε := div_pos (NNReal.coe_pos.mpr hδ) (by linarith)
  have hstep := hfor_eps ε hε_pos
  have hsplit : K * ENNReal.ofReal (α₀ + ε) = K * α + K * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_add hα₀_nonneg hε_pos.le, ← hα_eq, mul_add]
  have hsmall : K * ENNReal.ofReal ε ≤ (δ : ENNReal) := by
    rw [hK_eq, ← ENNReal.ofReal_mul hKr_nonneg, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden : 0 < Kr + 1 := by linarith
    calc Kr * ((δ : ℝ) / (Kr + 1))
        = (Kr / (Kr + 1)) * (δ : ℝ) := by ring
      _ ≤ 1 * (δ : ℝ) := by
          gcongr
          rw [div_le_one hden]
          linarith
      _ = (δ : ℝ) := one_mul _
  exact hstep.trans (by rw [hsplit]; change K * α + K * ENNReal.ofReal ε ≤ K * α + ↑δ; gcongr)

end OMA.Proof_arxiv_2308_01442_R1_H1

theorem OMA.solution : OMA.R_arxiv_2308_01442_R1.H1 :=
  ⟨fun _ hw hbdd => OMA.Proof_arxiv_2308_01442_R1_H1.isA1_of_rubio_bounded hw hbdd,
   fun _ hw hb => OMA.Proof_arxiv_2308_01442_R1_H1.rubio_bounded_of_uniform_bounds hw hb⟩
