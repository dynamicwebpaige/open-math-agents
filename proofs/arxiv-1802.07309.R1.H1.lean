-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_1802_07309_R1

namespace OMA.Proof_arxiv_1802_07309_R1_H1

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309
open scoped ENNReal NNReal Real

/-! ### Part 1: Gaussian shift identities, non-asymptotic KL bound on `psi`, and `α * β ^ 2 < 1` -/

private lemma gaussianPDFReal_shift_zero_one (a y : ℝ) :
    gaussianPDFReal a 1 y = gaussianPDFReal 0 1 y * Real.exp (y * a - a ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma gaussianReal_shift_eq_withDensity (a : ℝ) :
    (gaussianReal 0 1).map (a + ·) =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (y * a - a ^ 2 / 2))) := by
  rw [gaussianReal_map_const_add, zero_add,
    gaussianReal_of_var_ne_zero a one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  ext y
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_shift_zero_one]

private lemma lintegral_gaussianReal_const_add (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (a + w) ∂(gaussianReal 0 1) =
      ∫⁻ y, f y * ENNReal.ofReal (Real.exp (y * a - a ^ 2 / 2)) ∂(gaussianReal 0 1) := by
  rw [← lintegral_map hf (measurable_const_add a), gaussianReal_shift_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  congr 1
  ext y
  exact mul_comm _ _

private lemma gaussianPDFReal_scale_zero_one {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    gaussianPDFReal 0 (1 + r).toNNReal y =
      gaussianPDFReal 0 1 y *
        ((Real.sqrt (1 + r))⁻¹ * Real.exp (r / (2 * (1 + r)) * y ^ 2)) := by
  have h1r : 0 < 1 + r := by linarith
  have hcoe : ((1 + r).toNNReal : ℝ) = 1 + r := Real.coe_toNNReal (1 + r) h1r.le
  simp only [gaussianPDFReal, hcoe, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) (1 + r), mul_inv_rev]
  have hmul :
      (Real.sqrt (1 + r))⁻¹ * (Real.sqrt (2 * π))⁻¹ * Real.exp (-y ^ 2 / (2 * (1 + r))) =
        (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (1 + r))⁻¹ *
          (Real.exp (-y ^ 2 / 2) * Real.exp (r / (2 * (1 + r)) * y ^ 2)) := by
    rw [← Real.exp_add]
    have hexp : -y ^ 2 / (2 * (1 + r)) = -y ^ 2 / 2 + r / (2 * (1 + r)) * y ^ 2 := by
      field_simp [h1r.ne']
      ring
    rw [hexp]
    ring
  linarith [hmul]

private lemma gaussianReal_one_add_eq_withDensity {r : ℝ} (hr : 0 ≤ r) :
    gaussianReal 0 (1 + r).toNNReal =
      (gaussianReal 0 1).withDensity
        (fun y => ENNReal.ofReal ((Real.sqrt (1 + r))⁻¹ * Real.exp (r / (2 * (1 + r)) * y ^ 2))) := by
  have h1r : 0 < 1 + r := by linarith
  have hne : (1 + r).toNNReal ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    rw [Real.coe_toNNReal _ h1r.le, NNReal.coe_zero] at this
    linarith
  rw [gaussianReal_of_var_ne_zero 0 hne, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  ext y
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_scale_zero_one hr]

private lemma integral_sq_gaussianReal_zero_one :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

private lemma psi_S_measurable (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ) :
    Measurable (fun y : ℝ => ∫ x, Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ∂P) := by
  have hsm : StronglyMeasurable
      (fun p : ℝ × ℝ => Real.exp (Real.sqrt r * p.1 * p.2 - r / 2 * p.2 ^ 2)) := by
    fun_prop
  exact hsm.integral_prod_right'.measurable

private lemma psi_S_integrable_and_bounds {P : Measure ℝ} [IsProbabilityMeasure P]
    {r K : ℝ} (hr : 0 ≤ r) (hPK : ∀ᵐ x ∂P, |x| ≤ K) (y : ℝ) :
    Integrable (fun x => Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2)) P ∧
      Real.exp (-Real.sqrt r * |y| * K - r / 2 * K ^ 2) ≤
        ∫ x, Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ∂P ∧
      ∫ x, Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ∂P ≤
        Real.exp (Real.sqrt r * |y| * K) := by
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hae_le : ∀ᵐ x ∂P,
      Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ≤ Real.exp (Real.sqrt r * |y| * K) := by
    filter_upwards [hPK] with x hx
    apply Real.exp_le_exp.mpr
    have h1 : Real.sqrt r * y * x ≤ Real.sqrt r * |y| * K := by
      have hxy : y * x ≤ |y| * K :=
        (le_abs_self (y * x)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg y))
      calc Real.sqrt r * y * x = Real.sqrt r * (y * x) := by ring
        _ ≤ Real.sqrt r * (|y| * K) := mul_le_mul_of_nonneg_left hxy hsr
        _ = Real.sqrt r * |y| * K := by ring
    have h2 : 0 ≤ r / 2 * x ^ 2 := by positivity
    linarith
  have hae_ge : ∀ᵐ x ∂P,
      Real.exp (-Real.sqrt r * |y| * K - r / 2 * K ^ 2) ≤
        Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) := by
    filter_upwards [hPK] with x hx
    apply Real.exp_le_exp.mpr
    have h1 : -Real.sqrt r * |y| * K ≤ Real.sqrt r * y * x := by
      have hxy : -(|y| * K) ≤ y * x := by
        have habs : |y * x| ≤ |y| * K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg y)
        exact (neg_le_neg habs).trans (neg_abs_le (y * x))
      calc -Real.sqrt r * |y| * K = Real.sqrt r * (-(|y| * K)) := by ring
        _ ≤ Real.sqrt r * (y * x) := mul_le_mul_of_nonneg_left hxy hsr
        _ = Real.sqrt r * y * x := by ring
    have hsq : x ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h2 : r / 2 * x ^ 2 ≤ r / 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hint : Integrable (fun x => Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2)) P := by
    refine Integrable.mono' (integrable_const (Real.exp (Real.sqrt r * |y| * K))) (by fun_prop) ?_
    filter_upwards [hae_le] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hx
  refine ⟨hint, ?_, ?_⟩
  · have h := integral_mono_ae (integrable_const _) hint hae_ge
    simpa using h
  · have h := integral_mono_ae hint (integrable_const _) hae_le
    simpa using h

private lemma psi_law_eq_withDensity {P : Measure ℝ} [IsProbabilityMeasure P]
    {r K : ℝ} (hr : 0 ≤ r) (hPK : ∀ᵐ x ∂P, |x| ≤ K) :
    (P.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => Real.sqrt r * p.1 + p.2) =
      (gaussianReal 0 1).withDensity
        (fun y => ENNReal.ofReal (∫ x, Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ∂P)) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator_one (hs.preimage (by fun_prop))]
  have hpre : (fun p : ℝ × ℝ => ((fun p : ℝ × ℝ => Real.sqrt r * p.1 + p.2) ⁻¹' s).indicator 1 p) =
      fun p : ℝ × ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (Real.sqrt r * p.1 + p.2) := by
    ext p
    by_cases hp : Real.sqrt r * p.1 + p.2 ∈ s <;> simp [Set.indicator, hp]
  rw [hpre, lintegral_prod _ (by fun_prop)]
  have hshift :
      (∫⁻ xs, ∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (Real.sqrt r * xs + z) ∂(gaussianReal 0 1) ∂P) =
        ∫⁻ xs, ∫⁻ y, s.indicator (1 : ℝ → ℝ≥0∞) y *
          ENNReal.ofReal (Real.exp (Real.sqrt r * y * xs - r / 2 * xs ^ 2))
          ∂(gaussianReal 0 1) ∂P := by
    refine lintegral_congr fun xs => ?_
    rw [lintegral_gaussianReal_const_add (Real.sqrt r * xs) (measurable_one.indicator hs)]
    refine lintegral_congr fun y => ?_
    congr 3
    have hsq : (Real.sqrt r * xs) ^ 2 / 2 = r / 2 * xs ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr]
      ring
    rw [hsq]
    ring
  rw [hshift, lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  have hof :
      ∫⁻ x, ENNReal.ofReal (Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2)) ∂P =
        ENNReal.ofReal (∫ x, Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ∂P) := by
    have hint := (psi_S_integrable_and_bounds hr hPK y).1
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  rw [hof]
  by_cases hy : y ∈ s <;> simp [Set.indicator, hy]

private lemma psi_ge_half_sub_log {P : Measure ℝ} (hP : IsAdmissiblePrior P) {r : ℝ} (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * (r - Real.log (1 + r)) ≤ psi P r := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨K0, hPK0⟩ := hP.2.2.2
  let K : ℝ := max K0 0
  have hK : 0 ≤ K := le_max_right K0 0
  have hPK : ∀ᵐ x ∂P, |x| ≤ K := by
    filter_upwards [hPK0] with x hx
    exact hx.trans (le_max_left K0 0)
  let γ : Measure ℝ := gaussianReal 0 1
  let S : ℝ → ℝ := fun y => ∫ x, Real.exp (Real.sqrt r * y * x - r / 2 * x ^ 2) ∂P
  let g : ℝ → ℝ := fun y => (Real.sqrt (1 + r))⁻¹ * Real.exp (r / (2 * (1 + r)) * y ^ 2)
  let φ : ℝ × ℝ → ℝ := fun p => Real.sqrt r * p.1 + p.2
  let ν : Measure ℝ := (P.prod γ).map φ
  have h1r : 0 < 1 + r := by linarith
  have hν_eq : ν = γ.withDensity (fun y => ENNReal.ofReal (S y)) :=
    psi_law_eq_withDensity hr hPK
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have hS_meas : Measurable S := psi_S_measurable P r
  have hS_pos : ∀ y, 0 < S y := fun y =>
    lt_of_lt_of_le (Real.exp_pos _) (psi_S_integrable_and_bounds hr hPK y).2.1
  have hg_pos : ∀ y, 0 < g y := fun y => by
    dsimp only [g]
    positivity
  have hS_int : Integrable S γ := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
    rw [hν_eq, integrable_withDensity_iff (hS_meas.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hS_pos y).le]
  have hS_integral : ∫ y, S y ∂γ = 1 := by
    have h1 : ∫ y, (1 : ℝ) ∂ν = 1 := by simp
    rw [hν_eq, integral_withDensity_eq_integral_toReal_smul (hS_meas.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [smul_eq_mul, ENNReal.toReal_ofReal (hS_pos _).le] using h1
  have hg_law : gaussianReal 0 (1 + r).toNNReal = γ.withDensity (fun y => ENNReal.ofReal (g y)) :=
    gaussianReal_one_add_eq_withDensity hr
  have hg_int : Integrable g γ := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 (1 + r).toNNReal) :=
      integrable_const 1
    rw [hg_law, integrable_withDensity_iff (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hg_pos y).le]
  have hg_integral : ∫ y, g y ∂γ = 1 := by
    have h1 : ∫ y, (1 : ℝ) ∂(gaussianReal 0 (1 + r).toNNReal) = 1 := by simp
    rw [hg_law, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [smul_eq_mul, ENNReal.toReal_ofReal (hg_pos _).le] using h1
  have hlogS_bound : ∀ y, |Real.log (S y)| ≤ Real.sqrt r * K * |y| + r / 2 * K ^ 2 := by
    intro y
    have hb := psi_S_integrable_and_bounds hr hPK y
    have hle : Real.log (S y) ≤ Real.sqrt r * |y| * K := by
      calc Real.log (S y) ≤ Real.log (Real.exp (Real.sqrt r * |y| * K)) :=
            Real.log_le_log (hS_pos y) hb.2.2
        _ = Real.sqrt r * |y| * K := Real.log_exp _
    have hge : -Real.sqrt r * |y| * K - r / 2 * K ^ 2 ≤ Real.log (S y) := by
      calc -Real.sqrt r * |y| * K - r / 2 * K ^ 2
          = Real.log (Real.exp (-Real.sqrt r * |y| * K - r / 2 * K ^ 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (S y) := Real.log_le_log (Real.exp_pos _) hb.2.1
    rw [abs_le]
    have hnn : 0 ≤ r / 2 * K ^ 2 := by positivity
    constructor <;> linarith
  have hlogS_prod_int : Integrable (fun p : ℝ × ℝ => Real.log (S (φ p))) (P.prod γ) := by
    have hz_int : Integrable (fun p : ℝ × ℝ => |p.2|) (P.prod γ) := by
      have hid : Integrable (fun z : ℝ => |z|) γ :=
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
      exact hid.comp_snd P
    have hdom : Integrable (fun p : ℝ × ℝ => Real.sqrt r * K * |p.2| + (r * K ^ 2 + r / 2 * K ^ 2))
        (P.prod γ) :=
      (hz_int.const_mul (Real.sqrt r * K)).add (integrable_const _)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.log (S (φ p))) (P.prod γ) :=
      (Real.measurable_log.comp (hS_meas.comp (by fun_prop))).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(P.prod γ), |p.1| ≤ K :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hPK
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs]
    have habs : |φ p| ≤ Real.sqrt r * K + |p.2| := by
      calc |Real.sqrt r * p.1 + p.2| ≤ |Real.sqrt r * p.1| + |p.2| := abs_add_le _ _
        _ = Real.sqrt r * |p.1| + |p.2| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
        _ ≤ Real.sqrt r * K + |p.2| := by
          gcongr
    have hsrK : 0 ≤ Real.sqrt r * K := by positivity
    calc |Real.log (S (φ p))| ≤ Real.sqrt r * K * |φ p| + r / 2 * K ^ 2 := hlogS_bound (φ p)
      _ ≤ Real.sqrt r * K * (Real.sqrt r * K + |p.2|) + r / 2 * K ^ 2 := by gcongr
      _ = Real.sqrt r * K * |p.2| + (r * K ^ 2 + r / 2 * K ^ 2) := by
        have hsq : Real.sqrt r * K * (Real.sqrt r * K) = r * K ^ 2 := by
          calc Real.sqrt r * K * (Real.sqrt r * K) = (Real.sqrt r) ^ 2 * K ^ 2 := by ring
            _ = r * K ^ 2 := by rw [Real.sq_sqrt hr]
        linarith [hsq]
  have hSlogS_int : Integrable (fun y => S y * Real.log (S y)) γ := by
    have hν_int : Integrable (fun y => Real.log (S y)) ν := by
      change Integrable (Real.log ∘ S) ((P.prod γ).map φ)
      rw [integrable_map_measure (Real.measurable_log.comp hS_meas).aestronglyMeasurable
        (by fun_prop : AEMeasurable φ (P.prod γ))]
      exact hlogS_prod_int
    rw [hν_eq, integrable_withDensity_iff hS_meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hν_int
    refine hν_int.congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hS_pos y).le, mul_comm]
  have hSlogS_integral : ∫ y, S y * Real.log (S y) ∂γ = psi P r := by
    have h1 : ∫ y, Real.log (S y) ∂ν = ∫ y, S y * Real.log (S y) ∂γ := by
      rw [hν_eq, integral_withDensity_eq_integral_toReal_smul hS_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp [smul_eq_mul, ENNReal.toReal_ofReal (hS_pos _).le]
    rw [← h1]
    change ∫ y, (Real.log ∘ S) y ∂((P.prod γ).map φ) = psi P r
    rw [integral_map (by fun_prop : AEMeasurable φ (P.prod γ))
      (Real.measurable_log.comp hS_meas).aestronglyMeasurable]
    simp only [Function.comp_apply]
    rw [integral_prod_symm _ hlogS_prod_int]
    unfold psi
    have hfun_eq :
        (fun z : ℝ => ∫ xs, Real.log (S (φ (xs, z))) ∂P) =
          fun z : ℝ => ∫ xs, Real.log (∫ x, Real.exp (Real.sqrt r * z * x + r * x * xs - r / 2 * x ^ 2) ∂P) ∂P := by
      ext z
      congr 1
      ext xs
      congr 1
      dsimp only [S, φ]
      congr 1
      ext x
      congr 1
      have hsq : Real.sqrt r * (Real.sqrt r * xs) = r * xs := by
        rw [← mul_assoc, Real.mul_self_sqrt hr]
      calc Real.sqrt r * (Real.sqrt r * xs + z) * x - r / 2 * x ^ 2
          = Real.sqrt r * (Real.sqrt r * xs) * x + Real.sqrt r * z * x - r / 2 * x ^ 2 := by ring
        _ = r * xs * x + Real.sqrt r * z * x - r / 2 * x ^ 2 := by rw [hsq]
        _ = Real.sqrt r * z * x + r * x * xs - r / 2 * x ^ 2 := by ring
    exact congrArg (fun F => ∫ z, F z ∂(gaussianReal 0 1)) hfun_eq
  have hlogg_eq : ∀ y, Real.log (g y) = -(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r)) * y ^ 2 := by
    intro y
    dsimp only [g]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt h1r.le,
      Real.log_exp]
    ring
  have hlogg_prod_int : Integrable (fun p : ℝ × ℝ => Real.log (g (φ p))) (P.prod γ) := by
    have hx_int : Integrable (fun x : ℝ => x) P := by
      refine (integrable_const K).mono' (by fun_prop) ?_
      filter_upwards [hPK] with x hx
      simpa [Real.norm_eq_abs] using hx
    have hx2_int : Integrable (fun x : ℝ => x ^ 2) P := by
      refine (integrable_const (K ^ 2)).mono' (by fun_prop) ?_
      filter_upwards [hPK] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg x), ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hz_int : Integrable (fun z : ℝ => z) γ :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hz2_int : Integrable (fun z : ℝ => z ^ 2) γ :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have hsq_int : Integrable (fun p : ℝ × ℝ => (φ p) ^ 2) (P.prod γ) := by
      have hexp : (fun p : ℝ × ℝ => (φ p) ^ 2) =
          fun p => r * p.1 ^ 2 + (2 * Real.sqrt r) * (p.1 * p.2) + p.2 ^ 2 := by
        ext p
        dsimp only [φ]
        have hsr : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr
        nlinarith [hsr]
      rw [hexp]
      exact (((hx2_int.comp_fst γ).const_mul r).add
        ((hx_int.mul_prod hz_int).const_mul (2 * Real.sqrt r))).add (hz2_int.comp_snd P)
    have hfun : (fun p : ℝ × ℝ => Real.log (g (φ p))) =
        fun p => -(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r)) * (φ p) ^ 2 := by
      ext p; exact hlogg_eq (φ p)
    rw [hfun]
    exact (integrable_const _).add (hsq_int.const_mul _)
  have hlogg_meas : Measurable (fun y => Real.log (g y)) :=
    Real.measurable_log.comp (by fun_prop : Measurable g)
  have hSlogg_int : Integrable (fun y => S y * Real.log (g y)) γ := by
    have hν_int : Integrable (fun y => Real.log (g y)) ν := by
      change Integrable (fun y => Real.log (g y)) ((P.prod γ).map φ)
      rw [integrable_map_measure hlogg_meas.aestronglyMeasurable
        (by fun_prop : AEMeasurable φ (P.prod γ))]
      exact hlogg_prod_int
    rw [hν_eq, integrable_withDensity_iff hS_meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hν_int
    refine hν_int.congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hS_pos y).le, mul_comm]
  have hSlogg_integral : ∫ y, S y * Real.log (g y) ∂γ = (1 / 2 : ℝ) * (r - Real.log (1 + r)) := by
    have h1 : ∫ y, Real.log (g y) ∂ν = ∫ y, S y * Real.log (g y) ∂γ := by
      rw [hν_eq, integral_withDensity_eq_integral_toReal_smul hS_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp [smul_eq_mul, ENNReal.toReal_ofReal (hS_pos _).le]
    rw [← h1]
    change ∫ y, Real.log (g y) ∂((P.prod γ).map φ) = (1 / 2 : ℝ) * (r - Real.log (1 + r))
    rw [integral_map (by fun_prop : AEMeasurable φ (P.prod γ)) hlogg_meas.aestronglyMeasurable,
      integral_prod _ hlogg_prod_int]
    have hinner : ∀ xs : ℝ,
        ∫ z, Real.log (g (φ (xs, z))) ∂γ =
          -(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r)) * (r * xs ^ 2 + 1) := by
      intro xs
      have hz_int : Integrable (fun z : ℝ => z) γ :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      have hz2_int : Integrable (fun z : ℝ => z ^ 2) γ :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      have hfun : (fun z => Real.log (g (φ (xs, z)))) =
          fun z => (-(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r)) * (r * xs ^ 2)) +
            (r / (2 * (1 + r)) * (2 * Real.sqrt r * xs)) * z + (r / (2 * (1 + r))) * z ^ 2 := by
        ext z
        rw [hlogg_eq]
        dsimp only [φ]
        have hsq : (Real.sqrt r * xs + z) ^ 2 = r * xs ^ 2 + 2 * Real.sqrt r * xs * z + z ^ 2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt hr]
          ring
        rw [hsq]
        ring
      have hi1 : Integrable (fun z : ℝ =>
          (-(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r)) * (r * xs ^ 2)) +
            (r / (2 * (1 + r)) * (2 * Real.sqrt r * xs)) * z) γ :=
        (integrable_const _).add (hz_int.const_mul _)
      have hi2 : Integrable (fun z : ℝ => (r / (2 * (1 + r))) * z ^ 2) γ :=
        hz2_int.const_mul _
      rw [hfun, integral_add hi1 hi2,
        integral_add (integrable_const _) (hz_int.const_mul _),
        integral_const, integral_const_mul, integral_const_mul]
      simp only [γ, probReal_univ, one_smul, integral_id_gaussianReal,
        integral_sq_gaussianReal_zero_one]
      ring
    simp_rw [hinner]
    have hx2_int : Integrable (fun x : ℝ => x ^ 2) P := by
      refine (integrable_const (K ^ 2)).mono' (by fun_prop) ?_
      filter_upwards [hPK] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg x), ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hfun2 : (fun xs : ℝ => -(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r)) * (r * xs ^ 2 + 1)) =
        fun xs => (-(1 / 2 : ℝ) * Real.log (1 + r) + r / (2 * (1 + r))) +
          (r ^ 2 / (2 * (1 + r))) * xs ^ 2 := by
      ext xs; ring
    rw [hfun2, integral_add (integrable_const _) (hx2_int.const_mul _),
      integral_const, integral_const_mul, hP.2.2.1]
    simp only [probReal_univ, one_smul]
    field_simp [h1r.ne']
    ring
  have hpt : ∀ y, S y - g y ≤ S y * Real.log (S y) - S y * Real.log (g y) := by
    intro y
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hg_pos y) (hS_pos y))
    rw [Real.log_div (hg_pos y).ne' (hS_pos y).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hS_pos y).le
    have hdiv : S y * (g y / S y - 1) = g y - S y := by
      field_simp [(hS_pos y).ne']
    linarith [hmul, hdiv]
  have hmono := integral_mono (hS_int.sub hg_int) (hSlogS_int.sub hSlogg_int) hpt
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hS_int hg_int, integral_sub hSlogS_int hSlogg_int,
    hS_integral, hg_integral, hSlogS_integral, hSlogg_integral] at hmono
  linarith

private lemma mul_sq_le_one_of_mem_Gamma {Pu Pv : Measure ℝ}
    (hPu : IsAdmissiblePrior Pu) (hPv : IsAdmissiblePrior Pv)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hG : (α, β) ∈ Gamma Pu Pv) :
    α * β ^ 2 ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let T : ℝ := min (α / 2) ((α * β ^ 2 - 1) / (2 * β * (1 + β)))
  have hT_pos : 0 < T := lt_min (by positivity) (by positivity)
  have hT_lt_α : T < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hT_le_frac : T ≤ (α * β ^ 2 - 1) / (2 * β * (1 + β)) := min_le_right _ _
  let G : ℝ → ℝ := fun t => β * t - Real.log (1 + β * t) + t + α * Real.log (1 - t / α)
  let G' : ℝ → ℝ := fun t => β - β / (1 + β * t) + 1 - 1 / (1 - t / α)
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt G (G' t) t := by
    intro t ht
    have h1 : 0 < 1 + β * t := by nlinarith [ht.1]
    have h2 : 0 < 1 - t / α := by
      have : t / α < 1 := (div_lt_one hα).mpr (lt_of_le_of_lt ht.2 hT_lt_α)
      linarith
    have hd1 : HasDerivAt (fun x => β * x) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    have hd2 : HasDerivAt (fun x => Real.log (1 + β * x)) (β / (1 + β * t)) t := by
      have hlin : HasDerivAt (fun x => 1 + β * x) β t := hd1.const_add 1
      exact hlin.log h1.ne'
    have hd3 : HasDerivAt (fun x => x) 1 t := hasDerivAt_id t
    have hd4 : HasDerivAt (fun x => α * Real.log (1 - x / α)) (-(1 / (1 - t / α))) t := by
      have hdiv : HasDerivAt (fun x => x / α) (1 / α) t := (hasDerivAt_id t).div_const α
      have hlin : HasDerivAt (fun x => 1 - x / α) (-(1 / α)) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hdiv
      have hlog : HasDerivAt (fun x => Real.log (1 - x / α)) ((-(1 / α)) / (1 - t / α)) t :=
        hlin.log h2.ne'
      have hmul : HasDerivAt (fun x => α * Real.log (1 - x / α))
          (α * ((-(1 / α)) / (1 - t / α))) t := hlog.const_mul α
      have hval : α * ((-(1 / α)) / (1 - t / α)) = -(1 / (1 - t / α)) := by
        field_simp [hα.ne', h2.ne']
      rwa [hval] at hmul
    have htot := ((hd1.fun_sub hd2).fun_add hd3).fun_add hd4
    have hval : β - β / (1 + β * t) + 1 + -(1 / (1 - t / α)) = G' t := by
      dsimp only [G']
      ring
    rwa [hval] at htot
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := fun t ht =>
    (hG_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope G G' hT_pos hG_cont (fun t ht => hG_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_pos : 0 < c := hc.1
  have hc_lt_T : c < T := hc.2
  have h1c : 0 < 1 + β * c := by nlinarith
  have h2c : 0 < α - c := by linarith
  have hG'_pos : 0 < G' c := by
    have hfrac : 1 - c / α = (α - c) / α := by field_simp [hα.ne']
    have heq : G' c = c * ((α * β ^ 2 - 1) - β * (1 + β) * c) / ((1 + β * c) * (α - c)) := by
      dsimp only [G']
      rw [hfrac]
      field_simp [h1c.ne', h2c.ne', hα.ne']
      ring
    rw [heq]
    have hnum : 0 < (α * β ^ 2 - 1) - β * (1 + β) * c := by
      have h1 : β * (1 + β) * c < β * (1 + β) * T := by nlinarith
      have h2 : β * (1 + β) * T ≤ (α * β ^ 2 - 1) / 2 := by
        have hdenom : 0 < 2 * β * (1 + β) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hT_le_frac hdenom.le
        rw [mul_div_cancel₀ _ hdenom.ne'] at hmul
        linarith
      linarith
    positivity
  have hG0 : G 0 = 0 := by simp [G]
  have hGT_pos : 0 < G T := by
    rw [hG0, sub_zero, sub_zero] at hslope
    have hmul : G T = T * G' c := by
      rw [hslope]
      field_simp [hT_pos.ne']
    rw [hmul]
    positivity
  have hF_lower : ∀ qu : ℝ, 0 ≤ qu → (1 / 2 : ℝ) * G T ≤ rsPotential Pu Pv α β qu T := by
    intro qu hqu
    have hpu := psi_ge_half_sub_log hPu (show 0 ≤ β * T by positivity)
    have hpv := psi_ge_half_sub_log hPv (show 0 ≤ β * qu by positivity)
    have hlog_qu :
        T + α * Real.log (1 - T / α) ≤ (α - T) * (β * qu) - α * Real.log (1 + β * qu) := by
      have h1x : 0 < 1 + β * qu := by nlinarith
      have ha : 0 < α - T := by linarith
      have hratio : 0 < (α - T) / α * (1 + β * qu) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_mul (by positivity) h1x.ne', Real.log_div ha.ne' hα.ne'] at hlog
      have h1sub : 1 - T / α = (α - T) / α := by field_simp [hα.ne']
      rw [h1sub, Real.log_div ha.ne' hα.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog hα.le
      have hsimp : α * ((α - T) / α * (1 + β * qu) - 1) = (α - T) * (β * qu) - T := by
        field_simp [hα.ne']
        ring
      linarith [hmul, hsimp]
    unfold rsPotential
    dsimp only [G]
    nlinarith [hpu, hpv, hlog_qu]
  have hphi : phiRS Pu Pv α β = 0 := hG.2.2
  have hinf_le :
      (⨅ qu ∈ Set.Ici (0 : ℝ), ((rsPotential Pu Pv α β qu T : ℝ) : EReal)) ≤ 0 := by
    rw [← hphi]
    unfold phiRS
    exact le_iSup₂_of_le T (Set.mem_Ici.mpr hT_pos.le) le_rfl
  have hinf_ge :
      (((1 / 2 : ℝ) * G T : ℝ) : EReal) ≤
        ⨅ qu ∈ Set.Ici (0 : ℝ), ((rsPotential Pu Pv α β qu T : ℝ) : EReal) := by
    refine le_iInf₂ fun qu hqu => ?_
    exact EReal.coe_le_coe_iff.mpr (hF_lower qu hqu)
  have hle0 : (((1 / 2 : ℝ) * G T : ℝ) : EReal) ≤ 0 := hinf_ge.trans hinf_le
  have hle0' : (1 / 2 : ℝ) * G T ≤ 0 := EReal.coe_le_coe_iff.mp hle0
  linarith

private lemma interior_Gamma_bounds {Pu Pv : Measure ℝ}
    (hPu : IsAdmissiblePrior Pu) (hPv : IsAdmissiblePrior Pv)
    {α β : ℝ} (h : (α, β) ∈ interior (Gamma Pu Pv)) :
    0 < α ∧ 0 < β ∧ α * β ^ 2 < 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (α, β) h
  have hsub : Metric.ball (α, β) δ ⊆ Gamma Pu Pv := hball.trans interior_subset
  have hmem_a : (α - δ / 2, β) ∈ Gamma Pu Pv := by
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [abs_of_pos hδ]
    linarith
  have hmem_b : (α, β - δ / 2) ∈ Gamma Pu Pv := by
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [abs_of_pos hδ]
    linarith
  have hmem_ap : (α + δ / 2, β) ∈ Gamma Pu Pv := by
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [abs_of_pos hδ]
    linarith
  have hα : 0 < α := by linarith [hmem_a.1]
  have hβ : 0 < β := by linarith [hmem_b.2.1]
  have hle : (α + δ / 2) * β ^ 2 ≤ 1 :=
    mul_sq_le_one_of_mem_Gamma hPu hPv (by linarith) hβ hmem_ap
  refine ⟨hα, hβ, ?_⟩
  have hpos : 0 < (δ / 2) * β ^ 2 := by positivity
  linarith

/-! ### Part 2: Product Gaussian shift and Radon-Nikodym identity for `spikedLaw` -/

private lemma lintegral_pi_gaussianReal_const_add :
    ∀ (k : ℕ) (a : Fin k → ℝ) {f : (Fin k → ℝ) → ℝ≥0∞}, Measurable f →
      ∫⁻ w, f (fun j => a j + w j) ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1) =
        ∫⁻ y, f y * ENNReal.ofReal (Real.exp (∑ j, (y j * a j - a j ^ 2 / 2)))
          ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1)
  | 0, a, f, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      refine lintegral_congr fun w => ?_
      congr 1
      ext j
      exact j.elim0
  | k + 1, a, f, hf => by
      let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => gaussianReal 0 1
      let μsucc : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).symm
      have he_add : ∀ (w₀ : ℝ) (w' : Fin k → ℝ),
          (fun j : Fin (k + 1) => a j + e.symm (w₀, w') j) =
            e.symm (a 0 + w₀, fun i => a i.succ + w' i) := by
        intro w₀ w'
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hadd_meas : Measurable (fun w : Fin (k + 1) → ℝ => fun j => a j + w j) :=
        measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
      have hf_lhs : Measurable (fun w : Fin (k + 1) → ℝ => f (fun j => a j + w j)) :=
        hf.comp hadd_meas
      have hcomp := hmp.lintegral_comp hf_lhs
      have hcomp_meas : Measurable (fun p : ℝ × (Fin k → ℝ) => f (fun j => a j + e.symm p j)) :=
        hf_lhs.comp e.symm.measurable
      rw [← hcomp, lintegral_prod _ hcomp_meas.aemeasurable]
      have hstep1 :
          (∫⁻ w₀, ∫⁻ w', f (fun j => a j + e.symm (w₀, w') j) ∂μk ∂(gaussianReal 0 1)) =
            ∫⁻ w₀, ∫⁻ y', f (e.symm (a 0 + w₀, y')) *
              ENNReal.ofReal (Real.exp (∑ i : Fin k, (y' i * a i.succ - a i.succ ^ 2 / 2)))
              ∂μk ∂(gaussianReal 0 1) := by
        refine lintegral_congr fun w₀ => ?_
        simp_rw [he_add w₀]
        have hf_w₀ : Measurable (fun w' : Fin k → ℝ => f (e.symm (a 0 + w₀, w'))) :=
          hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        exact lintegral_pi_gaussianReal_const_add k (fun i => a i.succ) hf_w₀
      rw [hstep1]
      have hm_swap : AEMeasurable
          (Function.uncurry fun (w₀ : ℝ) (y' : Fin k → ℝ) =>
            f (e.symm (a 0 + w₀, y')) *
              ENNReal.ofReal (Real.exp (∑ i : Fin k, (y' i * a i.succ - a i.succ ^ 2 / 2))))
          ((gaussianReal 0 1).prod μk) := by
        refine Measurable.aemeasurable ?_
        have h1 : Measurable (fun p : ℝ × (Fin k → ℝ) => f (e.symm (a 0 + p.1, p.2))) :=
          hf.comp (e.symm.measurable.comp ((measurable_const_add (a 0)).comp measurable_fst |>.prodMk measurable_snd))
        have h2 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
            ENNReal.ofReal (Real.exp (∑ i : Fin k, (p.2 i * a i.succ - a i.succ ^ 2 / 2)))) := by
          fun_prop
        exact h1.mul h2
      rw [lintegral_lintegral_swap hm_swap]
      have hstep2 :
          (∫⁻ y', ∫⁻ w₀, f (e.symm (a 0 + w₀, y')) *
            ENNReal.ofReal (Real.exp (∑ i : Fin k, (y' i * a i.succ - a i.succ ^ 2 / 2)))
            ∂(gaussianReal 0 1) ∂μk) =
          ∫⁻ y', ∫⁻ y₀, f (e.symm (y₀, y')) *
            ENNReal.ofReal (Real.exp (∑ j : Fin (k + 1), (e.symm (y₀, y') j * a j - a j ^ 2 / 2)))
            ∂(gaussianReal 0 1) ∂μk := by
        refine lintegral_congr fun y' => ?_
        have hm1 : Measurable (fun w₀ : ℝ => f (e.symm (a 0 + w₀, y'))) :=
          hf.comp (e.symm.measurable.comp ((measurable_const_add (a 0)).prodMk measurable_const))
        have hm2 : Measurable (fun y₀ : ℝ => f (e.symm (y₀, y'))) :=
          hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
        have hm3 : Measurable (fun y₀ : ℝ =>
            f (e.symm (y₀, y')) * ENNReal.ofReal (Real.exp (y₀ * a 0 - a 0 ^ 2 / 2))) :=
          hm2.mul (by fun_prop)
        rw [lintegral_mul_const _ hm1, lintegral_gaussianReal_const_add (a 0) hm2,
          ← lintegral_mul_const _ hm3]
        refine lintegral_congr fun y₀ => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        rw [Fin.sum_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hstep2]
      have hm_swap2 : AEMeasurable
          (Function.uncurry fun (y' : Fin k → ℝ) (y₀ : ℝ) =>
            f (e.symm (y₀, y')) *
              ENNReal.ofReal (Real.exp (∑ j : Fin (k + 1), (e.symm (y₀, y') j * a j - a j ^ 2 / 2))))
          (μk.prod (gaussianReal 0 1)) := by
        refine Measurable.aemeasurable ?_
        have hcomp : Measurable (fun p : (Fin k → ℝ) × ℝ => e.symm (p.2, p.1)) :=
          e.symm.measurable.comp (measurable_snd.prodMk measurable_fst)
        exact (hf.comp hcomp).mul (Measurable.ennreal_ofReal (Real.measurable_exp.comp
          (Finset.measurable_sum _ fun j _ =>
            (((measurable_pi_apply j).comp hcomp).mul measurable_const).sub measurable_const)))
      rw [lintegral_lintegral_swap hm_swap2]
      have hm_prod : AEMeasurable
          (fun p : ℝ × (Fin k → ℝ) =>
            f (e.symm p) *
              ENNReal.ofReal (Real.exp (∑ j : Fin (k + 1), (e.symm p j * a j - a j ^ 2 / 2))))
          ((gaussianReal 0 1).prod μk) := by
        refine Measurable.aemeasurable ?_
        exact (hf.comp e.symm.measurable).mul (Measurable.ennreal_ofReal (Real.measurable_exp.comp
          (Finset.measurable_sum _ fun j _ =>
            (((measurable_pi_apply j).comp e.symm.measurable).mul measurable_const).sub measurable_const)))
      rw [← lintegral_prod _ hm_prod]
      have hf_rhs : Measurable
          (fun y : Fin (k + 1) → ℝ =>
            f y * ENNReal.ofReal (Real.exp (∑ j : Fin (k + 1), (y j * a j - a j ^ 2 / 2)))) :=
        hf.mul (Measurable.ennreal_ofReal (Real.measurable_exp.comp
          (Finset.measurable_sum _ fun j _ =>
            ((measurable_pi_apply j).mul measurable_const).sub measurable_const)))
      exact hmp.lintegral_comp hf_rhs

private lemma isProbabilityMeasure_nullLaw (N M : ℕ) :
    IsProbabilityMeasure (nullLaw N M) := by
  unfold nullLaw
  infer_instance

private lemma lintegral_nullLaw_const_add :
    ∀ (N M : ℕ) (A : Fin N → Fin M → ℝ) {f : (Fin N → Fin M → ℝ) → ℝ≥0∞}, Measurable f →
      ∫⁻ W, f (fun i j => A i j + W i j) ∂(nullLaw N M) =
        ∫⁻ Y, f Y * ENNReal.ofReal (Real.exp (∑ i, ∑ j, (Y i j * A i j - A i j ^ 2 / 2)))
          ∂(nullLaw N M)
  | 0, M, A, f, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      refine lintegral_congr fun W => ?_
      congr 1
      ext i
      exact i.elim0
  | N + 1, M, A, f, hf => by
      have : IsProbabilityMeasure (nullLaw N M) := isProbabilityMeasure_nullLaw N M
      let row : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => gaussianReal 0 1
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Fin M → ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => row) 0).symm
      have he_add : ∀ (w₀ : Fin M → ℝ) (W' : Fin N → Fin M → ℝ),
          (fun i j => A i j + e.symm (w₀, W') i j) =
            e.symm (fun j => A 0 j + w₀ j, fun i j => A i.succ j + W' i j) := by
        intro w₀ W'
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hadd_meas : Measurable (fun W : Fin (N + 1) → Fin M → ℝ => fun i j => A i j + W i j) := by
        refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
        exact measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply i))
      change ∫⁻ W, f (fun i j => A i j + W i j) ∂(Measure.pi fun _ : Fin (N + 1) => row) =
        ∫⁻ Y, f Y * ENNReal.ofReal (Real.exp (∑ i, ∑ j, (Y i j * A i j - A i j ^ 2 / 2)))
          ∂(Measure.pi fun _ : Fin (N + 1) => row)
      have hf_lhs : Measurable (fun W : Fin (N + 1) → Fin M → ℝ => f (fun i j => A i j + W i j)) :=
        hf.comp hadd_meas
      have hcomp := hmp.lintegral_comp hf_lhs
      have hcomp_meas : Measurable
          (fun p : (Fin M → ℝ) × (Fin N → Fin M → ℝ) => f (fun i j => A i j + e.symm p i j)) :=
        hf_lhs.comp e.symm.measurable
      rw [← hcomp, lintegral_prod _ hcomp_meas.aemeasurable]
      have hstep1 :
          (∫⁻ w₀, ∫⁻ W', f (fun i j => A i j + e.symm (w₀, W') i j) ∂(nullLaw N M) ∂row) =
            ∫⁻ w₀, ∫⁻ Y', f (e.symm (fun j => A 0 j + w₀ j, Y')) *
              ENNReal.ofReal (Real.exp (∑ i : Fin N, ∑ j : Fin M,
                (Y' i j * A i.succ j - A i.succ j ^ 2 / 2)))
              ∂(nullLaw N M) ∂row := by
        refine lintegral_congr fun w₀ => ?_
        simp_rw [he_add w₀]
        have hf_w₀ : Measurable (fun W' : Fin N → Fin M → ℝ =>
            f (e.symm (fun j => A 0 j + w₀ j, W'))) :=
          hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        exact lintegral_nullLaw_const_add N M (fun i => A i.succ) hf_w₀
      have hpi_eq : (Measure.pi fun _ : Fin N => row) = nullLaw N M := rfl
      rw [hpi_eq, hstep1]
      have hrow_add : Measurable (fun w₀ : Fin M → ℝ => fun j => A 0 j + w₀ j) :=
        measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
      have hexp_meas : Measurable
          (fun Y : Fin (N + 1) → Fin M → ℝ =>
            ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1), ∑ j : Fin M,
              (Y i j * A i j - A i j ^ 2 / 2)))) := by
        fun_prop
      have hf_rhs : Measurable
          (fun Y : Fin (N + 1) → Fin M → ℝ =>
            f Y * ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1), ∑ j : Fin M,
              (Y i j * A i j - A i j ^ 2 / 2)))) :=
        hf.mul hexp_meas
      have hm_swap : AEMeasurable
          (Function.uncurry fun (w₀ : Fin M → ℝ) (Y' : Fin N → Fin M → ℝ) =>
            f (e.symm (fun j => A 0 j + w₀ j, Y')) *
              ENNReal.ofReal (Real.exp (∑ i : Fin N, ∑ j : Fin M,
                (Y' i j * A i.succ j - A i.succ j ^ 2 / 2))))
          (row.prod (nullLaw N M)) := by
        refine Measurable.aemeasurable ?_
        have h1 : Measurable (fun p : (Fin M → ℝ) × (Fin N → Fin M → ℝ) =>
            f (e.symm (fun j => A 0 j + p.1 j, p.2))) :=
          hf.comp (e.symm.measurable.comp ((hrow_add.comp measurable_fst).prodMk measurable_snd))
        have h2 : Measurable (fun p : (Fin M → ℝ) × (Fin N → Fin M → ℝ) =>
            ENNReal.ofReal (Real.exp (∑ i : Fin N, ∑ j : Fin M,
              (p.2 i j * A i.succ j - A i.succ j ^ 2 / 2)))) := by
          fun_prop
        exact h1.mul h2
      rw [lintegral_lintegral_swap hm_swap]
      have hstep2 :
          (∫⁻ Y', ∫⁻ w₀, f (e.symm (fun j => A 0 j + w₀ j, Y')) *
            ENNReal.ofReal (Real.exp (∑ i : Fin N, ∑ j : Fin M,
              (Y' i j * A i.succ j - A i.succ j ^ 2 / 2)))
            ∂row ∂(nullLaw N M)) =
          ∫⁻ Y', ∫⁻ y₀, f (e.symm (y₀, Y')) *
            ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1), ∑ j : Fin M,
              (e.symm (y₀, Y') i j * A i j - A i j ^ 2 / 2)))
            ∂row ∂(nullLaw N M) := by
        refine lintegral_congr fun Y' => ?_
        have hm1 : Measurable (fun w₀ : Fin M → ℝ => f (e.symm (fun j => A 0 j + w₀ j, Y'))) :=
          hf.comp (e.symm.measurable.comp (hrow_add.prodMk measurable_const))
        have hm2 : Measurable (fun y₀ : Fin M → ℝ => f (e.symm (y₀, Y'))) :=
          hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
        have hm3 : Measurable (fun y₀ : Fin M → ℝ =>
            f (e.symm (y₀, Y')) *
              ENNReal.ofReal (Real.exp (∑ j : Fin M, (y₀ j * A 0 j - A 0 j ^ 2 / 2)))) :=
          hm2.mul (by fun_prop)
        rw [lintegral_mul_const _ hm1, lintegral_pi_gaussianReal_const_add M (A 0) hm2,
          ← lintegral_mul_const _ hm3]
        refine lintegral_congr fun y₀ => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        rw [Fin.sum_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hstep2]
      have hm_swap2 : AEMeasurable
          (Function.uncurry fun (Y' : Fin N → Fin M → ℝ) (y₀ : Fin M → ℝ) =>
            f (e.symm (y₀, Y')) *
              ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1), ∑ j : Fin M,
                (e.symm (y₀, Y') i j * A i j - A i j ^ 2 / 2))))
          ((nullLaw N M).prod row) :=
        (hf_rhs.comp (e.symm.measurable.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
      rw [lintegral_lintegral_swap hm_swap2]
      have hm_prod : AEMeasurable
          (fun p : (Fin M → ℝ) × (Fin N → Fin M → ℝ) =>
            f (e.symm p) *
              ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1), ∑ j : Fin M,
                (e.symm p i j * A i j - A i j ^ 2 / 2))))
          (row.prod (nullLaw N M)) :=
        (hf_rhs.comp e.symm.measurable).aemeasurable
      rw [← lintegral_prod _ hm_prod]
      exact hmp.lintegral_comp hf_rhs

private lemma ae_pi_abs_le {P : Measure ℝ} [IsProbabilityMeasure P] {K : ℝ}
    (hPK : ∀ᵐ x ∂P, |x| ≤ K) (k : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin k => P), ∀ i : Fin k, |u i| ≤ K := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin k => P) i).quasiMeasurePreserving.ae hPK

private lemma measurable_likelihoodRatio (Pu Pv : Measure ℝ)
    [IsProbabilityMeasure Pu] [IsProbabilityMeasure Pv] (β : ℝ) (N M : ℕ) :
    Measurable (likelihoodRatio Pu Pv β N M) := by
  have hcont : Continuous
      (fun q : ((Fin N → Fin M → ℝ) × (Fin N → ℝ)) × (Fin M → ℝ) =>
        Real.exp (∑ i, ∑ j,
          (Real.sqrt (β / N) * q.1.1 i j * q.1.2 i * q.2 j -
            β / (2 * N) * q.1.2 i ^ 2 * q.2 j ^ 2))) := by
    fun_prop
  have h1 : StronglyMeasurable
      (fun p : (Fin N → Fin M → ℝ) × (Fin N → ℝ) =>
        ∫ v, Real.exp (∑ i, ∑ j,
          (Real.sqrt (β / N) * p.1 i j * p.2 i * v j -
            β / (2 * N) * p.2 i ^ 2 * v j ^ 2))
          ∂(Measure.pi fun _ : Fin M => Pv)) :=
    hcont.stronglyMeasurable.integral_prod_right'
  exact h1.integral_prod_right'.measurable

private lemma likelihoodRatio_pos_and_ofReal {Pu Pv : Measure ℝ}
    (hPu : IsAdmissiblePrior Pu) (hPv : IsAdmissiblePrior Pv)
    {β : ℝ} (hβ : 0 ≤ β) (N M : ℕ) (Y : Fin N → Fin M → ℝ) :
    0 < likelihoodRatio Pu Pv β N M Y ∧
      ENNReal.ofReal (likelihoodRatio Pu Pv β N M Y) =
        ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Real.exp (∑ i, ∑ j,
          (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2)))
          ∂(Measure.pi fun _ : Fin M => Pv) ∂(Measure.pi fun _ : Fin N => Pu) := by
  have : IsProbabilityMeasure Pu := hPu.1
  have : IsProbabilityMeasure Pv := hPv.1
  obtain ⟨Ku0, hKu0⟩ := hPu.2.2.2
  obtain ⟨Kv0, hKv0⟩ := hPv.2.2.2
  let Ku : ℝ := max Ku0 0
  let Kv : ℝ := max Kv0 0
  have hKu : 0 ≤ Ku := le_max_right _ _
  have hKv : 0 ≤ Kv := le_max_right _ _
  have hae_u : ∀ᵐ u ∂(Measure.pi fun _ : Fin N => Pu), ∀ i, |u i| ≤ Ku :=
    ae_pi_abs_le (hKu0.mono fun x hx => hx.trans (le_max_left _ _)) N
  have hae_v : ∀ᵐ v ∂(Measure.pi fun _ : Fin M => Pv), ∀ j, |v j| ≤ Kv :=
    ae_pi_abs_le (hKv0.mono fun x hx => hx.trans (le_max_left _ _)) M
  let μu : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => Pu
  let μv : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => Pv
  let C : ℝ := ∑ i : Fin N, ∑ j : Fin M,
    (Real.sqrt (β / N) * |Y i j| * Ku * Kv + β / (2 * N) * Ku ^ 2 * Kv ^ 2)
  have hbound : ∀ (u : Fin N → ℝ) (v : Fin M → ℝ), (∀ i, |u i| ≤ Ku) → (∀ j, |v j| ≤ Kv) →
      -C ≤ ∑ i, ∑ j, (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2) ∧
      ∑ i, ∑ j, (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2) ≤ C := by
    intro u v hu hv
    have habs :
        |∑ i, ∑ j, (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2)| ≤ C := by
      calc |∑ i, ∑ j, (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2)|
          ≤ ∑ i, |∑ j, (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ C := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 : |Real.sqrt (β / N) * Y i j * u i * v j| ≤
                Real.sqrt (β / N) * |Y i j| * Ku * Kv := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              have h_uv : |u i| * |v j| ≤ Ku * Kv :=
                mul_le_mul (hu i) (hv j) (abs_nonneg _) hKu
              calc Real.sqrt (β / N) * |Y i j| * |u i| * |v j|
                  = Real.sqrt (β / N) * |Y i j| * (|u i| * |v j|) := by ring
                _ ≤ Real.sqrt (β / N) * |Y i j| * (Ku * Kv) :=
                    mul_le_mul_of_nonneg_left h_uv (by positivity)
                _ = Real.sqrt (β / N) * |Y i j| * Ku * Kv := by ring
            have h2 : |β / (2 * N) * u i ^ 2 * v j ^ 2| ≤ β / (2 * N) * Ku ^ 2 * Kv ^ 2 := by
              rw [abs_of_nonneg (by positivity)]
              have hu2 : u i ^ 2 ≤ Ku ^ 2 := by
                rw [← sq_abs (u i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
              have hv2 : v j ^ 2 ≤ Kv ^ 2 := by
                rw [← sq_abs (v j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
              have huv2 : u i ^ 2 * v j ^ 2 ≤ Ku ^ 2 * Kv ^ 2 :=
                mul_le_mul hu2 hv2 (sq_nonneg _) (sq_nonneg _)
              calc β / (2 * N) * u i ^ 2 * v j ^ 2 = β / (2 * N) * (u i ^ 2 * v j ^ 2) := by ring
                _ ≤ β / (2 * N) * (Ku ^ 2 * Kv ^ 2) :=
                    mul_le_mul_of_nonneg_left huv2 (by positivity)
                _ = β / (2 * N) * Ku ^ 2 * Kv ^ 2 := by ring
            calc |Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2|
                ≤ |Real.sqrt (β / N) * Y i j * u i * v j| + |β / (2 * N) * u i ^ 2 * v j ^ 2| :=
                  abs_sub _ _
              _ ≤ Real.sqrt (β / N) * |Y i j| * Ku * Kv + β / (2 * N) * Ku ^ 2 * Kv ^ 2 :=
                  add_le_add h1 h2
    exact abs_le.mp habs
  let F : (Fin N → ℝ) → (Fin M → ℝ) → ℝ := fun u v =>
    Real.exp (∑ i, ∑ j, (Real.sqrt (β / N) * Y i j * u i * v j - β / (2 * N) * u i ^ 2 * v j ^ 2))
  have hinner_int : ∀ u, (∀ i, |u i| ≤ Ku) → Integrable (F u) μv := by
    intro u hu
    refine (integrable_const (Real.exp C)).mono' (by fun_prop) ?_
    filter_upwards [hae_v] with v hv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hbound u v hu hv).2
  have hinner_bounds : ∀ u, (∀ i, |u i| ≤ Ku) →
      Real.exp (-C) ≤ ∫ v, F u v ∂μv ∧ ∫ v, F u v ∂μv ≤ Real.exp C := by
    intro u hu
    have hint := hinner_int u hu
    constructor
    · have h := integral_mono_ae (integrable_const (Real.exp (-C))) hint
        (hae_v.mono fun v hv => Real.exp_le_exp.mpr (hbound u v hu hv).1)
      simpa using h
    · have h := integral_mono_ae hint (integrable_const (Real.exp C))
        (hae_v.mono fun v hv => Real.exp_le_exp.mpr (hbound u v hu hv).2)
      simpa using h
  have houter_meas : StronglyMeasurable (fun u => ∫ v, F u v ∂μv) := by
    have hcont : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) => F p.1 p.2) := by
      dsimp only [F]; fun_prop
    exact hcont.stronglyMeasurable.integral_prod_right'
  have houter_int : Integrable (fun u => ∫ v, F u v ∂μv) μu := by
    refine (integrable_const (Real.exp C)).mono' houter_meas.aestronglyMeasurable ?_
    filter_upwards [hae_u] with u hu
    have hb := hinner_bounds u hu
    rw [Real.norm_of_nonneg (le_trans (Real.exp_pos _).le hb.1)]
    exact hb.2
  have hpos : 0 < likelihoodRatio Pu Pv β N M Y := by
    have h := integral_mono_ae (integrable_const (Real.exp (-C))) houter_int
      (hae_u.mono fun u hu => (hinner_bounds u hu).1)
    have hge : Real.exp (-C) ≤ likelihoodRatio Pu Pv β N M Y := by
      simpa [likelihoodRatio, F, μu, μv] using h
    exact lt_of_lt_of_le (Real.exp_pos (-C)) hge
  refine ⟨hpos, ?_⟩
  have hae_nonneg : 0 ≤ᵐ[μu] fun u => ∫ v, F u v ∂μv :=
    hae_u.mono fun u hu => le_trans (Real.exp_pos _).le (hinner_bounds u hu).1
  rw [show likelihoodRatio Pu Pv β N M Y = ∫ u, (∫ v, F u v ∂μv) ∂μu from rfl,
    ofReal_integral_eq_lintegral_ofReal houter_int hae_nonneg]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_u] with u hu
  exact ofReal_integral_eq_lintegral_ofReal (hinner_int u hu)
    (ae_of_all _ fun v => (Real.exp_pos _).le)

private lemma spikedLaw_eq_withDensity {Pu Pv : Measure ℝ}
    (hPu : IsAdmissiblePrior Pu) (hPv : IsAdmissiblePrior Pv)
    {β : ℝ} (hβ : 0 ≤ β) (N M : ℕ) :
    spikedLaw Pu Pv β N M =
      (nullLaw N M).withDensity (fun Y => ENNReal.ofReal (likelihoodRatio Pu Pv β N M Y)) := by
  have : IsProbabilityMeasure Pu := hPu.1
  have : IsProbabilityMeasure Pv := hPv.1
  have : IsProbabilityMeasure (nullLaw N M) := isProbabilityMeasure_nullLaw N M
  let μu : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => Pu
  let μv : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => Pv
  let Φ : ((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ) → (Fin N → Fin M → ℝ) :=
    fun p i j => Real.sqrt (β / N) * p.1.1 i * p.1.2 j + p.2 i j
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact ((measurable_const.mul ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_fst))).mul
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
  ext s hs
  rw [spikedLaw, Measure.map_apply hΦ_meas hs, withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator_one (hs.preimage hΦ_meas)]
  have hpre :
      (fun p : ((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ) =>
        (Φ ⁻¹' s).indicator (1 : (((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ)) → ℝ≥0∞) p) =
      fun p => s.indicator (1 : (Fin N → Fin M → ℝ) → ℝ≥0∞) (Φ p) := by
    ext p
    by_cases hp : Φ p ∈ s <;> simp [Set.indicator, hp]
  have hcomp_meas : Measurable
      (fun p : ((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ) =>
        s.indicator (1 : (Fin N → Fin M → ℝ) → ℝ≥0∞) (Φ p)) :=
    (measurable_one.indicator hs).comp hΦ_meas
  rw [hpre, lintegral_prod _ hcomp_meas.aemeasurable]
  have hinner :
      (fun uv : (Fin N → ℝ) × (Fin M → ℝ) =>
        ∫⁻ W, s.indicator (1 : (Fin N → Fin M → ℝ) → ℝ≥0∞) (Φ (uv, W)) ∂(nullLaw N M)) =
      fun uv =>
        ∫⁻ Y, s.indicator (1 : (Fin N → Fin M → ℝ) → ℝ≥0∞) Y *
          ENNReal.ofReal (Real.exp (∑ i, ∑ j,
            (Real.sqrt (β / N) * Y i j * uv.1 i * uv.2 j -
              β / (2 * N) * uv.1 i ^ 2 * uv.2 j ^ 2)))
          ∂(nullLaw N M) := by
    ext uv
    rw [lintegral_nullLaw_const_add N M (fun i j => Real.sqrt (β / N) * uv.1 i * uv.2 j)
      (measurable_one.indicator hs)]
    refine lintegral_congr fun Y => ?_
    congr 3
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (Real.sqrt (β / N)) ^ 2 = β / N := Real.sq_sqrt (by positivity)
    have hterm : (Real.sqrt (β / N) * uv.1 i * uv.2 j) ^ 2 / 2 =
        β / (2 * N) * uv.1 i ^ 2 * uv.2 j ^ 2 := by
      calc (Real.sqrt (β / N) * uv.1 i * uv.2 j) ^ 2 / 2
          = (Real.sqrt (β / N)) ^ 2 * uv.1 i ^ 2 * uv.2 j ^ 2 / 2 := by ring
        _ = (β / N) * uv.1 i ^ 2 * uv.2 j ^ 2 / 2 := by rw [hsq]
        _ = β / (2 * N) * uv.1 i ^ 2 * uv.2 j ^ 2 := by ring
    rw [hterm]
    ring
  rw [hinner]
  have hm_swap : AEMeasurable
      (Function.uncurry fun (uv : (Fin N → ℝ) × (Fin M → ℝ)) (Y : Fin N → Fin M → ℝ) =>
        s.indicator (1 : (Fin N → Fin M → ℝ) → ℝ≥0∞) Y *
          ENNReal.ofReal (Real.exp (∑ i, ∑ j,
            (Real.sqrt (β / N) * Y i j * uv.1 i * uv.2 j -
              β / (2 * N) * uv.1 i ^ 2 * uv.2 j ^ 2))))
      ((μu.prod μv).prod (nullLaw N M)) := by
    refine Measurable.aemeasurable ?_
    have h1 : Measurable (fun p : ((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ) =>
        s.indicator (1 : (Fin N → Fin M → ℝ) → ℝ≥0∞) p.2) :=
      (measurable_one.indicator hs).comp measurable_snd
    have h2 : Measurable (fun p : ((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ) =>
        ENNReal.ofReal (Real.exp (∑ i, ∑ j,
          (Real.sqrt (β / N) * p.2 i j * p.1.1 i * p.1.2 j -
            β / (2 * N) * p.1.1 i ^ 2 * p.1.2 j ^ 2)))) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => by fun_prop))
    exact h1.mul h2
  rw [lintegral_lintegral_swap hm_swap]
  refine lintegral_congr fun Y => ?_
  have h2Y : Measurable (fun uv : (Fin N → ℝ) × (Fin M → ℝ) =>
      ENNReal.ofReal (Real.exp (∑ i, ∑ j,
        (Real.sqrt (β / N) * Y i j * uv.1 i * uv.2 j -
          β / (2 * N) * uv.1 i ^ 2 * uv.2 j ^ 2)))) :=
    Measurable.ennreal_ofReal (Real.measurable_exp.comp
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => by fun_prop))
  rw [lintegral_const_mul _ h2Y, lintegral_prod _ h2Y.aemeasurable,
    ← (likelihoodRatio_pos_and_ofReal hPu hPv hβ N M Y).2]
  by_cases hY : Y ∈ s <;> simp [Set.indicator, hY]

private lemma integral_spikedLaw_eq {Pu Pv : Measure ℝ}
    (hPu : IsAdmissiblePrior Pu) (hPv : IsAdmissiblePrior Pv)
    {β : ℝ} (hβ : 0 ≤ β) (N M : ℕ) (g : (Fin N → Fin M → ℝ) → ℝ) :
    ∫ Y, g Y ∂(spikedLaw Pu Pv β N M) =
      ∫ Y, likelihoodRatio Pu Pv β N M Y * g Y ∂(nullLaw N M) := by
  have : IsProbabilityMeasure Pu := hPu.1
  have : IsProbabilityMeasure Pv := hPv.1
  rw [spikedLaw_eq_withDensity hPu hPv hβ N M,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_likelihoodRatio Pu Pv β N M).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  have hpos := (likelihoodRatio_pos_and_ofReal hPu hPv hβ N M Y).1
  simp [smul_eq_mul, ENNReal.toReal_ofReal hpos.le]

private lemma integrable_and_integral_likelihoodRatio {Pu Pv : Measure ℝ}
    (hPu : IsAdmissiblePrior Pu) (hPv : IsAdmissiblePrior Pv)
    {β : ℝ} (hβ : 0 ≤ β) (N M : ℕ) :
    Integrable (likelihoodRatio Pu Pv β N M) (nullLaw N M) ∧
      ∫ Y, likelihoodRatio Pu Pv β N M Y ∂(nullLaw N M) = 1 := by
  have : IsProbabilityMeasure Pu := hPu.1
  have : IsProbabilityMeasure Pv := hPv.1
  have : IsProbabilityMeasure (nullLaw N M) := isProbabilityMeasure_nullLaw N M
  have hΦ_meas : Measurable
      (fun p : ((Fin N → ℝ) × (Fin M → ℝ)) × (Fin N → Fin M → ℝ) =>
        fun i j => Real.sqrt (β / N) * p.1.1 i * p.1.2 j + p.2 i j) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact ((measurable_const.mul ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_fst))).mul
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
  have : IsProbabilityMeasure (spikedLaw Pu Pv β N M) :=
    Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
  have hint : Integrable (likelihoodRatio Pu Pv β N M) (nullLaw N M) := by
    have h1 : Integrable (fun _ : Fin N → Fin M → ℝ => (1 : ℝ)) (spikedLaw Pu Pv β N M) :=
      integrable_const 1
    rw [spikedLaw_eq_withDensity hPu hPv hβ N M,
      integrable_withDensity_iff (measurable_likelihoodRatio Pu Pv β N M).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun Y => ?_)
    have hpos := (likelihoodRatio_pos_and_ofReal hPu hPv hβ N M Y).1
    simp [ENNReal.toReal_ofReal hpos.le]
  have heq : ∫ Y, likelihoodRatio Pu Pv β N M Y ∂(nullLaw N M) = 1 := by
    have h1 := integral_spikedLaw_eq hPu hPv hβ N M (fun _ => (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
    exact h1.symm
  exact ⟨hint, heq⟩

/-! ### Part 3: Gaussian tilt and Le Cam third lemma via truncation -/

private lemma gaussianPDFReal_tilt {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal ((v : ℝ) / 2) v x = gaussianPDFReal (-(v : ℝ) / 2) v x * Real.exp x := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [gaussianPDFReal]
  rw [mul_assoc (Real.sqrt (2 * π * (v : ℝ)))⁻¹, ← Real.exp_add]
  congr 2
  field_simp [hv_pos.ne']
  ring

private lemma gaussianReal_tilt_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal ((v : ℝ) / 2) v =
      (gaussianReal (-(v : ℝ) / 2) v).withDensity (fun x => ENNReal.ofReal (Real.exp x)) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF _ v) (by fun_prop)]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ v x), gaussianPDFReal_tilt hv]

private lemma integral_gaussianReal_tilt {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal ((v : ℝ) / 2) v) =
      ∫ x, Real.exp x * f x ∂(gaussianReal (-(v : ℝ) / 2) v) := by
  rw [gaussianReal_tilt_eq_withDensity hv,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma integrable_and_integral_exp_gaussianReal_neg_half {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable Real.exp (gaussianReal (-(v : ℝ) / 2) v) ∧
      ∫ x, Real.exp x ∂(gaussianReal (-(v : ℝ) / 2) v) = 1 := by
  have hint : Integrable Real.exp (gaussianReal (-(v : ℝ) / 2) v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := -(v : ℝ) / 2) (v := v) 1
  have heq : ∫ x, Real.exp x ∂(gaussianReal (-(v : ℝ) / 2) v) = 1 := by
    have h1 := integral_gaussianReal_tilt hv (fun _ => (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
    exact h1.symm
  exact ⟨hint, heq⟩

private lemma truncExp_tendsto_one {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => ∫ x, min (Real.exp x) (n : ℝ) ∂(gaussianReal (-(v : ℝ) / 2) v))
      atTop (𝓝 1) := by
  obtain ⟨hexp_int, hexp_one⟩ := integrable_and_integral_exp_gaussianReal_neg_half hv
  rw [← hexp_one]
  refine tendsto_integral_of_dominated_convergence Real.exp
    (fun n => (Real.continuous_exp.min continuous_const).aestronglyMeasurable)
    hexp_int ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos x).le (Nat.cast_nonneg n))]
    exact min_le_left _ _
  · refine ae_of_all _ fun x => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Real.exp x)) fun n hn => ?_
    exact min_eq_left ((Nat.le_ceil (Real.exp x)).trans (Nat.cast_le.mpr hn))

end OMA.Proof_arxiv_1802_07309_R1_H1

theorem OMA.solution : OMA.R_arxiv_1802_07309_R1.H1 := by
  open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309
    OMA.Proof_arxiv_1802_07309_R1_H1 in
  intro Pu Pv hPu hPv α β hαβ M _ hnull f
  have : IsProbabilityMeasure Pu := hPu.1
  have : IsProbabilityMeasure Pv := hPv.1
  obtain ⟨hα, hβ, hαβ2⟩ := interior_Gamma_bounds hPu hPv hαβ
  have h1sub_pos : 0 < 1 - α * β ^ 2 := by linarith
  have h1sub_lt : 1 - α * β ^ 2 < 1 := by
    have : 0 < α * β ^ 2 := by positivity
    linarith
  have hlog_neg : Real.log (1 - α * β ^ 2) < 0 := Real.log_neg h1sub_pos h1sub_lt
  set v : NNReal := Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))
  have hv_real : (v : ℝ) = -(1 / 2) * Real.log (1 - α * β ^ 2) :=
    Real.coe_toNNReal _ (by linarith)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv_pos
    exact lt_irrefl 0 hv_pos
  have hμ₀ : (1 / 4 : ℝ) * Real.log (1 - α * β ^ 2) = -(v : ℝ) / 2 := by linarith
  have hμ₁ : -(1 / 4 : ℝ) * Real.log (1 - α * β ^ 2) = (v : ℝ) / 2 := by linarith
  rw [hμ₁]
  have hnull' : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N : ℕ => ∫ Y, h (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
          ∂(nullLaw N (M N))) atTop
        (𝓝 (∫ x, h x ∂(gaussianReal (-(v : ℝ) / 2) v))) := by
    intro h
    simpa only [← hμ₀] using hnull h
  let γ₀ : Measure ℝ := gaussianReal (-(v : ℝ) / 2) v
  let γ₁ : Measure ℝ := gaussianReal ((v : ℝ) / 2) v
  obtain ⟨hexp_int, hexp_one⟩ := integrable_and_integral_exp_gaussianReal_neg_half hv_ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := ‖f‖ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ‖f‖ := norm_nonneg f
    linarith
  have hf_bound : ∀ x, |f x| ≤ C := fun x => by
    have h1 : |f x| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    linarith
  obtain ⟨n₀, hn₀⟩ :=
    (Metric.tendsto_atTop.mp (truncExp_tendsto_one hv_ne)) (ε / (4 * C)) (by positivity)
  let R : ℝ := (n₀ : ℝ)
  have hR_nonneg : 0 ≤ R := Nat.cast_nonneg n₀
  let gR : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (Real.exp x) R)
      (Real.continuous_exp.min continuous_const) R (fun x => by
        rw [Real.norm_of_nonneg (le_min (Real.exp_pos x).le hR_nonneg)]
        exact min_le_right _ _)
  let hR : BoundedContinuousFunction ℝ ℝ := f * gR
  have hgR_tail_small : 1 - ∫ x, gR x ∂γ₀ < ε / (4 * C) := by
    have hdist := hn₀ n₀ le_rfl
    rw [Real.dist_eq] at hdist
    have hle : ∫ x, gR x ∂γ₀ ≤ 1 := by
      rw [← hexp_one]
      exact integral_mono (gR.integrable γ₀) hexp_int (fun x => min_le_left _ _)
    have hsub : |∫ x, gR x ∂γ₀ - 1| = 1 - ∫ x, gR x ∂γ₀ := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [← hsub]
    simpa [gR, R, γ₀] using hdist
  have htarget_err : |∫ x, f x ∂γ₁ - ∫ x, hR x ∂γ₀| < ε / 4 := by
    have htilt : ∫ x, f x ∂γ₁ = ∫ x, Real.exp x * f x ∂γ₀ :=
      integral_gaussianReal_tilt hv_ne f
    have hprod_int : Integrable (fun x => Real.exp x * f x) γ₀ := by
      refine (hexp_int.const_mul C).mono' (Real.continuous_exp.mul f.continuous).aestronglyMeasurable ?_
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos x).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_bound x) (Real.exp_pos x).le
    have hdiff : ∫ x, f x ∂γ₁ - ∫ x, hR x ∂γ₀ =
        ∫ x, f x * (Real.exp x - gR x) ∂γ₀ := by
      rw [htilt, ← integral_sub hprod_int (hR.integrable γ₀)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [hR]
      ring
    rw [hdiff]
    have hstep1 : |∫ x, f x * (Real.exp x - gR x) ∂γ₀| ≤
        ∫ x, C * (Real.exp x - gR x) ∂γ₀ := by
      calc |∫ x, f x * (Real.exp x - gR x) ∂γ₀|
          ≤ ∫ x, |f x * (Real.exp x - gR x)| ∂γ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ x, C * (Real.exp x - gR x) ∂γ₀ := by
            refine integral_mono ?_ ((hexp_int.sub (gR.integrable γ₀)).const_mul C) ?_
            · have hsub_int : Integrable (fun x => f x * (Real.exp x - gR x)) γ₀ := by
                have heq : (fun x => f x * (Real.exp x - gR x)) =
                    fun x => Real.exp x * f x - hR x := by
                  ext x; simp [hR]; ring
                rw [heq]
                exact hprod_int.sub (hR.integrable γ₀)
              exact hsub_int.abs
            · intro x
              dsimp only
              have hnn : 0 ≤ Real.exp x - gR x := sub_nonneg.mpr (min_le_left _ _)
              rw [abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right (hf_bound x) hnn
    rw [integral_const_mul, integral_sub hexp_int (gR.integrable γ₀), hexp_one] at hstep1
    have hmul : C * (1 - ∫ x, gR x ∂γ₀) < ε / 4 := by
      have h := mul_lt_mul_of_pos_left hgR_tail_small hC_pos
      have hsimp : C * (ε / (4 * C)) = ε / 4 := by field_simp [hC_pos.ne']
      linarith [h, hsimp]
    linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hnull' gR)) (ε / (4 * C)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hnull' hR)) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have h2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hgR_conv := hN₁ N h1
  have hhR_conv := hN₂ N h2
  rw [Real.dist_eq] at hgR_conv hhR_conv ⊢
  let L : (Fin N → Fin (M N) → ℝ) → ℝ := likelihoodRatio Pu Pv β N (M N)
  let ℙ₀ : Measure (Fin N → Fin (M N) → ℝ) := nullLaw N (M N)
  have : IsProbabilityMeasure ℙ₀ := isProbabilityMeasure_nullLaw N (M N)
  have hL_pos : ∀ Y, 0 < L Y := fun Y => (likelihoodRatio_pos_and_ofReal hPu hPv hβ.le N (M N) Y).1
  have hL_meas : Measurable L := measurable_likelihoodRatio Pu Pv β N (M N)
  obtain ⟨hL_int, hL_one⟩ := integrable_and_integral_likelihoodRatio hPu hPv hβ.le N (M N)
  have hspiked_eq : ∫ Y, f (Real.log (L Y)) ∂(spikedLaw Pu Pv β N (M N)) =
      ∫ Y, L Y * f (Real.log (L Y)) ∂ℙ₀ :=
    integral_spikedLaw_eq hPu hPv hβ.le N (M N) (fun Y => f (Real.log (L Y)))
  have hcomp_int : ∀ (k : BoundedContinuousFunction ℝ ℝ),
      Integrable (fun Y => k (Real.log (L Y))) ℙ₀ := by
    intro k
    refine (integrable_const ‖k‖).mono'
      (k.continuous.measurable.comp (Real.measurable_log.comp hL_meas)).aestronglyMeasurable ?_
    exact ae_of_all _ fun Y => k.norm_coe_le_norm _
  have hLf_int : Integrable (fun Y => L Y * f (Real.log (L Y))) ℙ₀ := by
    refine (hL_int.const_mul C).mono'
      (hL_meas.mul (f.continuous.measurable.comp (Real.measurable_log.comp hL_meas))).aestronglyMeasurable ?_
    refine ae_of_all _ fun Y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_pos Y).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bound _) (hL_pos Y).le
  have hfinite_err :
      |∫ Y, f (Real.log (L Y)) ∂(spikedLaw Pu Pv β N (M N)) -
        ∫ Y, hR (Real.log (L Y)) ∂ℙ₀| ≤
      C * (1 - ∫ Y, gR (Real.log (L Y)) ∂ℙ₀) := by
    have hdiff :
        ∫ Y, f (Real.log (L Y)) ∂(spikedLaw Pu Pv β N (M N)) -
          ∫ Y, hR (Real.log (L Y)) ∂ℙ₀ =
        ∫ Y, f (Real.log (L Y)) * (L Y - gR (Real.log (L Y))) ∂ℙ₀ := by
      rw [hspiked_eq, ← integral_sub hLf_int (hcomp_int hR)]
      refine integral_congr_ae (ae_of_all _ fun Y => ?_)
      simp [hR]
      ring
    rw [hdiff]
    calc |∫ Y, f (Real.log (L Y)) * (L Y - gR (Real.log (L Y))) ∂ℙ₀|
        ≤ ∫ Y, |f (Real.log (L Y)) * (L Y - gR (Real.log (L Y)))| ∂ℙ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ Y, C * (L Y - gR (Real.log (L Y))) ∂ℙ₀ := by
          refine integral_mono ?_ ((hL_int.sub (hcomp_int gR)).const_mul C) ?_
          · have hsub_int : Integrable (fun Y => f (Real.log (L Y)) * (L Y - gR (Real.log (L Y)))) ℙ₀ := by
              have heq : (fun Y => f (Real.log (L Y)) * (L Y - gR (Real.log (L Y)))) =
                  fun Y => L Y * f (Real.log (L Y)) - hR (Real.log (L Y)) := by
                ext Y; simp [hR]; ring
              rw [heq]
              exact hLf_int.sub (hcomp_int hR)
            exact hsub_int.abs
          · intro Y
            dsimp only
            have hnn : 0 ≤ L Y - gR (Real.log (L Y)) := by
              have hle : gR (Real.log (L Y)) ≤ Real.exp (Real.log (L Y)) := min_le_left _ _
              rw [Real.exp_log (hL_pos Y)] at hle
              linarith
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right (hf_bound _) hnn
      _ = C * (1 - ∫ Y, gR (Real.log (L Y)) ∂ℙ₀) := by
          rw [integral_const_mul, integral_sub hL_int (hcomp_int gR), hL_one]
  have hfinite_small : C * (1 - ∫ Y, gR (Real.log (L Y)) ∂ℙ₀) < ε / 2 := by
    have htail : 1 - ∫ Y, gR (Real.log (L Y)) ∂ℙ₀ < ε / (2 * C) := by
      have h1 : ∫ x, gR x ∂γ₀ - ∫ Y, gR (Real.log (L Y)) ∂ℙ₀ < ε / (4 * C) := by
        have := (abs_lt.mp hgR_conv).1
        dsimp only [γ₀, ℙ₀, L]
        linarith
      have hhalf : ε / (4 * C) + ε / (4 * C) = ε / (2 * C) := by
        field_simp [hC_pos.ne']
        ring
      linarith [hgR_tail_small, h1, hhalf]
    have hmul := mul_lt_mul_of_pos_left htail hC_pos
    have hsimp : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
    linarith [hmul, hsimp]
  have htri :
      |∫ Y, f (Real.log (L Y)) ∂(spikedLaw Pu Pv β N (M N)) - ∫ x, f x ∂γ₁| ≤
        |∫ Y, f (Real.log (L Y)) ∂(spikedLaw Pu Pv β N (M N)) - ∫ Y, hR (Real.log (L Y)) ∂ℙ₀| +
        |∫ Y, hR (Real.log (L Y)) ∂ℙ₀ - ∫ x, hR x ∂γ₀| +
        |∫ x, hR x ∂γ₀ - ∫ x, f x ∂γ₁| := by
    have h1 := abs_sub_le
      (∫ Y, f (Real.log (L Y)) ∂(spikedLaw Pu Pv β N (M N)))
      (∫ Y, hR (Real.log (L Y)) ∂ℙ₀)
      (∫ x, f x ∂γ₁)
    have h2 := abs_sub_le
      (∫ Y, hR (Real.log (L Y)) ∂ℙ₀)
      (∫ x, hR x ∂γ₀)
      (∫ x, f x ∂γ₁)
    linarith
  rw [abs_sub_comm (∫ x, hR x ∂γ₀) (∫ x, f x ∂γ₁)] at htri
  linarith
