-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_387490

open MeasureTheory Set Filter Topology
open OMA.S_mo_387490 (IsLogConcaveDensity phi bConst laplace)

namespace Mo387490Proof

/-! ### Section 1: Elementary exponential integrals and weighted AM-GM -/

private lemma hasDerivAt_neg_exp_div (α : ℝ) (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => -(Real.exp (-α * t) / α)) (Real.exp (-α * x)) x := by
  have h1 : HasDerivAt (fun t => -α * t) (-α) x := by
    simpa using (hasDerivAt_id x).const_mul (-α)
  have h2 : HasDerivAt (fun t => Real.exp (-α * t)) (Real.exp (-α * x) * (-α)) x :=
    h1.exp
  have h3 : HasDerivAt (fun t => -(Real.exp (-α * t) / α)) (-(Real.exp (-α * x) * (-α) / α)) x :=
    (h2.div_const α).neg
  convert h3 using 1
  field_simp [hα]

private lemma tendsto_neg_exp_div_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t => -(Real.exp (-α * t) / α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => -α * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
  have h2 : Tendsto (fun t => Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 : Tendsto (fun t => -(Real.exp (-α * t) / α)) atTop (𝓝 (-(0 / α))) :=
    (h2.div_const α).neg
  simpa using h3

private lemma integrableOn_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) (a : ℝ) :
    IntegrableOn (fun t => Real.exp (-α * t)) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => hasDerivAt_neg_exp_div α hα.ne' x)
    (fun _ _ => (Real.exp_pos _).le)
    (tendsto_neg_exp_div_atTop hα)

private lemma integral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-α * t) = Real.exp (-α * a) / α := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (fun x _ => hasDerivAt_neg_exp_div α hα.ne' x)
    (fun _ _ => (Real.exp_pos _).le)
    (tendsto_neg_exp_div_atTop hα)
  simpa using h

private lemma lintegral_ofReal_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-α * t)) =
      ENNReal.ofReal (Real.exp (-α * a) / α) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi hα a)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_mul_Ioi hα a]

private lemma integral_exp_mul_Ioc {α : ℝ} (hα : α ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ioc a b, Real.exp (α * t) = (Real.exp (α * b) - Real.exp (α * a)) / α := by
  rw [← intervalIntegral.integral_of_le hab]
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Real.exp (α * t) / α) (Real.exp (α * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
    have h2 : HasDerivAt (fun t => Real.exp (α * t) / α) (Real.exp (α * x) * α / α) x :=
      h1.exp.div_const α
    rwa [mul_div_cancel_right₀ _ hα] at h2
  have hi : IntervalIntegrable (fun t => Real.exp (α * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

private lemma intervalIntegral_exp_mul {α : ℝ} (hα : α ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (α * t) = (Real.exp (α * b) - Real.exp (α * a)) / α := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Real.exp (α * t) / α) (Real.exp (α * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
    have h2 : HasDerivAt (fun t => Real.exp (α * t) / α) (Real.exp (α * x) * α / α) x :=
      h1.exp.div_const α
    rwa [mul_div_cancel_right₀ _ hα] at h2
  have hi : IntervalIntegrable (fun t => Real.exp (α * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

private lemma setIntegral_comp_neg_Iic (f : ℝ → ℝ) (c : ℝ) :
    ∫ y in Iic c, f (-y) = ∫ u in Ici (-c), f u := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
    ← MeasureTheory.integral_neg_eq_self]
  congr 1
  ext u
  by_cases h : -c ≤ u
  · have h' : -u ≤ c := by linarith
    simp [h, h']
  · have h' : ¬ (-u ≤ c) := by linarith
    simp [h, h']

private lemma setIntegral_comp_add_right_Iic (f : ℝ → ℝ) (c d : ℝ) :
    ∫ t in Iic c, f (t + d) = ∫ y in Iic (c + d), f y := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← MeasureTheory.integral_add_right_eq_self ((Iic (c + d)).indicator f) d]
  congr 1
  ext t
  by_cases h : t ≤ c
  · have h' : t + d ≤ c + d := by linarith
    simp [h, h']
  · have h' : ¬ (t + d ≤ c + d) := by linarith
    simp [h, h']

private lemma setIntegral_comp_add_left_Ioi (f : ℝ → ℝ) (c d : ℝ) :
    ∫ t in Ioi c, f (d + t) = ∫ y in Ioi (d + c), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_left_eq_self ((Ioi (d + c)).indicator f) d]
  congr 1
  ext t
  by_cases h : c < t
  · have h' : d + c < d + t := by linarith
    simp [h, h']
  · have h' : ¬ (d + c < d + t) := by linarith
    simp [h, h']

private lemma weighted_holder_two {q₁ q₂ w₁ w₂ c : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hc0 : 0 < c) (hc1 : c < 1) :
    q₁ ^ c * w₁ ^ (1 - c) + q₂ ^ c * w₂ ^ (1 - c) ≤ (q₁ + q₂) ^ c := by
  set Q := q₁ + q₂ with hQ_def
  have hQ : 0 < Q := add_pos hq₁ hq₂
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1.le
  have h1 := Real.geom_mean_le_arith_mean2_weighted hc0.le h1c
    (div_nonneg hq₁.le hQ.le) hw₁ (by ring)
  have h2 := Real.geom_mean_le_arith_mean2_weighted hc0.le h1c
    (div_nonneg hq₂.le hQ.le) hw₂ (by ring)
  have hsum : (q₁ / Q) ^ c * w₁ ^ (1 - c) + (q₂ / Q) ^ c * w₂ ^ (1 - c) ≤ 1 := by
    calc (q₁ / Q) ^ c * w₁ ^ (1 - c) + (q₂ / Q) ^ c * w₂ ^ (1 - c)
        ≤ (c * (q₁ / Q) + (1 - c) * w₁) + (c * (q₂ / Q) + (1 - c) * w₂) := add_le_add h1 h2
      _ = c * ((q₁ + q₂) / Q) + (1 - c) * (w₁ + w₂) := by ring
      _ = 1 := by rw [← hQ_def, div_self hQ.ne', hw]; ring
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hQ.le c)
  rw [one_mul, add_mul] at hmul
  have heq1 : (q₁ / Q) ^ c * w₁ ^ (1 - c) * Q ^ c = q₁ ^ c * w₁ ^ (1 - c) := by
    rw [Real.div_rpow hq₁.le hQ.le]
    have hQc : Q ^ c ≠ 0 := (Real.rpow_pos_of_pos hQ c).ne'
    field_simp [hQc]
  have heq2 : (q₂ / Q) ^ c * w₂ ^ (1 - c) * Q ^ c = q₂ ^ c * w₂ ^ (1 - c) := by
    rw [Real.div_rpow hq₂.le hQ.le]
    have hQc : Q ^ c ≠ 0 := (Real.rpow_pos_of_pos hQ c).ne'
    field_simp [hQc]
  linarith

/-! ### Section 2: Basic properties of log-concave densities and their CDF -/

private lemma lc_integrable {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) :
    Integrable f volume := by
  refine ⟨hf.1.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ x, ‖f x‖ₑ) = ∫⁻ x, ENNReal.ofReal (f x) := by
    refine lintegral_congr fun x => ?_
    exact Real.enorm_eq_ofReal (hf.2.1 x)
  rw [heq, hf.2.2.2]
  exact ENNReal.one_lt_top

private lemma lc_integral_eq_one {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) :
    ∫ x, f x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf.2.1) hf.1.aestronglyMeasurable,
    hf.2.2.2]
  simp

private lemma lc_neg {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) :
    IsLogConcaveDensity (fun x => f (-x)) := by
  refine ⟨hf.1.comp measurable_neg, fun x => hf.2.1 (-x), ?_, ?_⟩
  · intro x y t ht0 ht1
    have h := hf.2.2.1 (-x) (-y) t ht0 ht1
    have heq : (1 - t) * -x + t * -y = -((1 - t) * x + t * y) := by ring
    rwa [heq] at h
  · change ∫⁻ x, ENNReal.ofReal (f (-x)) = 1
    rw [lintegral_neg_eq_self (f := fun x => ENNReal.ofReal (f x))]
    exact hf.2.2.2

private noncomputable def cdf (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Iic x, f y

private lemma cdf_nonneg {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    0 ≤ cdf f x :=
  setIntegral_nonneg measurableSet_Iic fun y _ => hf.2.1 y

private lemma cdf_le_one {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    cdf f x ≤ 1 := by
  rw [← lc_integral_eq_one hf]
  exact setIntegral_le_integral (lc_integrable hf) (Eventually.of_forall hf.2.1)

private lemma cdf_mono {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) {a b : ℝ} (hab : a ≤ b) :
    cdf f a ≤ cdf f b :=
  setIntegral_mono_set (lc_integrable hf).integrableOn
    (Eventually.of_forall hf.2.1) (Eventually.of_forall (Iic_subset_Iic.mpr hab))

private lemma integral_Ioi_eq_one_sub_cdf {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    ∫ y in Ioi x, f y = 1 - cdf f x := by
  have hint := lc_integrable hf
  have hunion : Iic x ∪ Ioi x = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
  have h := setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn
  rw [hunion, setIntegral_univ, lc_integral_eq_one hf] at h
  change 1 = cdf f x + ∫ y in Ioi x, f y at h
  linarith

private lemma intervalIntegral_eq_cdf_sub {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, f y = cdf f b - cdf f a := by
  rw [intervalIntegral.integral_of_le hab]
  have hint := lc_integrable hf
  have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  have h := setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn
  rw [hunion] at h
  change cdf f b = cdf f a + ∫ y in Ioc a b, f y at h
  linarith

private lemma cdf_neg {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    cdf (fun t => f (-t)) (-x) = 1 - cdf f x := by
  rw [cdf, ← integral_Ioi_eq_one_sub_cdf hf x]
  have hmap : ∫ y in Iic (-x), f (-y) = ∫ u in Ici x, f u := by
    simpa only [neg_neg] using setIntegral_comp_neg_Iic f (-x)
  rw [hmap, integral_Ici_eq_integral_Ioi]

private lemma exists_pos_lt_of_cdf_pos {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a : ℝ} (ha : 0 < cdf f a) : ∃ x₁ < a, 0 < f x₁ := by
  by_contra hall
  push Not at hall
  have hzero : ∫ y in Iio a, f y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    exact le_antisymm (hall y hy) (hf.2.1 y)
  have heq : cdf f a = ∫ y in Iio a, f y := by
    rw [cdf, integral_Iic_eq_integral_Iio]
  linarith

private lemma exists_pos_gt_of_cdf_lt_one {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {b : ℝ} (hb : cdf f b < 1) : ∃ x₂ > b, 0 < f x₂ := by
  by_contra hall
  push Not at hall
  have hzero : ∫ y in Ioi b, f y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    exact le_antisymm (hall y hy) (hf.2.1 y)
  rw [integral_Ioi_eq_one_sub_cdf hf b] at hzero
  linarith

private lemma pos_on_Ioo_of_lc {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {x₁ x₂ : ℝ} (hx₁ : 0 < f x₁) (hx₂ : 0 < f x₂) {y : ℝ} (hy : y ∈ Ioo x₁ x₂) :
    0 < f y := by
  have hlen : 0 < x₂ - x₁ := sub_pos.mpr (hy.1.trans hy.2)
  set t := (y - x₁) / (x₂ - x₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1.le) hlen.le
  have ht1 : t ≤ 1 := (div_le_one hlen).mpr (sub_le_sub_right hy.2.le x₁)
  have hcomb : (1 - t) * x₁ + t * x₂ = y := by
    dsimp [t]; field_simp [hlen.ne']; ring
  have hlc := hf.2.2.1 x₁ x₂ t ht0 ht1
  rw [hcomb] at hlc
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx₁ _) (Real.rpow_pos_of_pos hx₂ _)) hlc

private lemma log_concaveOn_Ioo {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {x₁ x₂ : ℝ} (hx₁ : 0 < f x₁) (hx₂ : 0 < f x₂) :
    ConcaveOn ℝ (Ioo x₁ x₂) (fun y => Real.log (f y)) := by
  refine ⟨convex_Ioo x₁ x₂, ?_⟩
  intro x hx y hy u v hu hv huv
  have hfx : 0 < f x := pos_on_Ioo_of_lc hf hx₁ hx₂ hx
  have hfy : 0 < f y := pos_on_Ioo_of_lc hf hx₁ hx₂ hy
  have hxy_mem : u * x + v * y ∈ Ioo x₁ x₂ := convex_Ioo x₁ x₂ hx hy hu hv huv
  have hfxy : 0 < f (u * x + v * y) := pos_on_Ioo_of_lc hf hx₁ hx₂ hxy_mem
  have hv1 : v ≤ 1 := by linarith
  have hu_eq : u = 1 - v := by linarith
  have hlc := hf.2.2.1 x y v hv hv1
  rw [← hu_eq] at hlc
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hfx u) (Real.rpow_pos_of_pos hfy v)) hlc
  rw [Real.log_mul (Real.rpow_pos_of_pos hfx u).ne' (Real.rpow_pos_of_pos hfy v).ne',
    Real.log_rpow hfx, Real.log_rpow hfy] at hlog
  simpa [smul_eq_mul] using hlog

private lemma continuousOn_Ioo_of_lc {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {x₁ x₂ : ℝ} (hx₁ : 0 < f x₁) (hx₂ : 0 < f x₂) :
    ContinuousOn f (Ioo x₁ x₂) := by
  have hcont_log : ContinuousOn (fun y => Real.log (f y)) (Ioo x₁ x₂) :=
    (log_concaveOn_Ioo hf hx₁ hx₂).continuousOn isOpen_Ioo
  have hcont_exp : ContinuousOn (fun y => Real.exp (Real.log (f y))) (Ioo x₁ x₂) :=
    Real.continuous_exp.comp_continuousOn hcont_log
  refine hcont_exp.congr fun y hy => ?_
  exact (Real.exp_log (pos_on_Ioo_of_lc hf hx₁ hx₂ hy)).symm

private lemma hasDerivAt_cdf_of_lc {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {x₁ x₂ : ℝ} (hx₁ : 0 < f x₁) (hx₂ : 0 < f x₂) {y : ℝ} (hy : y ∈ Ioo x₁ x₂) :
    HasDerivAt (cdf f) (f y) y := by
  have hcont : ContinuousAt f y :=
    (continuousOn_Ioo_of_lc hf hx₁ hx₂).continuousAt (isOpen_Ioo.mem_nhds hy)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 y) :=
    hf.1.stronglyMeasurable.stronglyMeasurableAtFilter
  have hint : IntervalIntegrable f volume x₁ y :=
    (lc_integrable hf).intervalIntegrable
  have hd : HasDerivAt (fun u => ∫ t in x₁..u, f t) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hconst : HasDerivAt (fun u => cdf f x₁ + ∫ t in x₁..u, f t) (f y) y := by
    simpa using hd.const_add (cdf f x₁)
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
  rw [intervalIntegral_eq_cdf_sub hf hu.1.le]
  ring

private lemma continuous_cdf {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) :
    Continuous (cdf f) := by
  have h0 : Continuous (fun x => ∫ y in (0 : ℝ)..x, f y) :=
    intervalIntegral.continuous_primitive (fun a b => (lc_integrable hf).intervalIntegrable) 0
  have heq : cdf f = fun x => cdf f 0 + ∫ y in (0 : ℝ)..x, f y := by
    ext x
    rcases le_total 0 x with h | h
    · rw [intervalIntegral_eq_cdf_sub hf h]; ring
    · rw [intervalIntegral.integral_symm, intervalIntegral_eq_cdf_sub hf h]; ring
  rw [heq]
  exact continuous_const.add h0

/-! ### Section 3: Monotonicity of hazard rates -/

private lemma hazard_left_mono {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a y : ℝ} (hay : a ≤ y) :
    f y * cdf f a ≤ f a * cdf f y := by
  rcases eq_or_lt_of_le hay with rfl | hlt
  · exact le_rfl
  have hpt : ∀ t ∈ Iic a, f y * f t ≤ f a * f (t + (y - a)) := by
    intro t ht
    have hta : t ≤ a := ht
    have hty : 0 < y - t := sub_pos.mpr (lt_of_le_of_lt hta hlt)
    set θ := (a - t) / (y - t)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hta) hty.le
    have hθ1 : θ ≤ 1 := (div_le_one hty).mpr (sub_le_sub_right hlt.le t)
    have hc1 : (1 - θ) * t + θ * y = a := by
      dsimp [θ]; field_simp [hty.ne']; ring
    have hc2 : (1 - (1 - θ)) * t + (1 - θ) * y = t + (y - a) := by
      dsimp [θ]; field_simp [hty.ne']; ring
    by_cases hft : f t = 0
    · rw [hft, mul_zero]; exact mul_nonneg (hf.2.1 a) (hf.2.1 _)
    by_cases hfy : f y = 0
    · rw [hfy, zero_mul]; exact mul_nonneg (hf.2.1 a) (hf.2.1 _)
    have hft_pos : 0 < f t := lt_of_le_of_ne (hf.2.1 t) (Ne.symm hft)
    have hfy_pos : 0 < f y := lt_of_le_of_ne (hf.2.1 y) (Ne.symm hfy)
    have hlc1 := hf.2.2.1 t y θ hθ0 hθ1
    rw [hc1] at hlc1
    have hlc2 := hf.2.2.1 t y (1 - θ) (sub_nonneg.mpr hθ1) (sub_le_self 1 hθ0)
    rw [hc2] at hlc2
    have hmul := mul_le_mul hlc1 hlc2
      (mul_nonneg (Real.rpow_nonneg hft_pos.le _) (Real.rpow_nonneg hfy_pos.le _)) (hf.2.1 a)
    have hlhs : f t ^ (1 - θ) * f y ^ θ * (f t ^ (1 - (1 - θ)) * f y ^ (1 - θ)) = f y * f t := by
      calc f t ^ (1 - θ) * f y ^ θ * (f t ^ (1 - (1 - θ)) * f y ^ (1 - θ))
          = (f y ^ θ * f y ^ (1 - θ)) * (f t ^ (1 - θ) * f t ^ (1 - (1 - θ))) := by ring
        _ = f y ^ (θ + (1 - θ)) * f t ^ ((1 - θ) + (1 - (1 - θ))) := by
            rw [← Real.rpow_add hfy_pos, ← Real.rpow_add hft_pos]
        _ = f y * f t := by simp
    linarith
  have hint1 : IntegrableOn (fun t => f y * f t) (Iic a) :=
    ((lc_integrable hf).const_mul (f y)).integrableOn
  have hint_shift : IntegrableOn (fun t => f (t + (y - a))) (Iic a) :=
    ((lc_integrable hf).comp_add_right (y - a)).integrableOn
  have hint2 : IntegrableOn (fun t => f a * f (t + (y - a))) (Iic a) :=
    hint_shift.const_mul (f a)
  have hint_le := setIntegral_mono_on hint1 hint2 measurableSet_Iic hpt
  rw [integral_const_mul, integral_const_mul] at hint_le
  have hshift : ∫ t in Iic a, f (t + (y - a)) = cdf f y := by
    rw [cdf, setIntegral_comp_add_right_Iic, add_sub_cancel]
  rw [hshift] at hint_le
  exact hint_le

private lemma hazard_right_mono {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {y b : ℝ} (hyb : y ≤ b) :
    f y * (1 - cdf f b) ≤ f b * (1 - cdf f y) := by
  have h := hazard_left_mono (lc_neg hf) (neg_le_neg hyb)
  simp only [neg_neg, cdf_neg hf] at h
  exact h

/-! ### Section 4: Tail bound via Tonelli -/

private lemma tail_bound_right {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {b h_minus D c : ℝ} (hq : 0 < 1 - cdf f b) (hfb : 0 < f b)
    (hhm : 0 < h_minus) (hD : 0 ≤ D) (hc0 : 0 < c) (hc1 : c < 1) :
    let q := 1 - cdf f b
    let h_plus := f b / q
    let w_plus := h_minus / (h_minus + h_plus)
    let w_minus := h_plus / (h_minus + h_plus)
    let lam_plus := w_plus + c * w_minus
    let lam_minus := w_minus + c * w_plus
    ∫⁻ y in Ioi b, ENNReal.ofReal
        ((lam_plus * Real.exp (c * h_plus * (y - b)) +
          lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * (y - b))) * f y) ≤
      ENNReal.ofReal (q * (lam_plus / (1 - c) + w_minus * Real.exp (-c * h_minus * D))) := by
  intro q h_plus w_plus w_minus lam_plus lam_minus
  have hhp : 0 < h_plus := div_pos hfb hq
  have hsum_h : 0 < h_minus + h_plus := add_pos hhm hhp
  have hwp : 0 < w_plus := div_pos hhm hsum_h
  have hwm : 0 < w_minus := div_pos hhp hsum_h
  have hw_sum : w_plus + w_minus = 1 := by
    dsimp [w_plus, w_minus]; field_simp [hsum_h.ne']
  have hlp : 0 < lam_plus := by positivity
  have hlm : 0 < lam_minus := by positivity
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  -- Normalized tail density g(t) = f(b + t) / q on Ioi 0
  let g : ℝ → ℝ := fun t => f (b + t) / q
  have hg_meas : Measurable g := (hf.1.comp (measurable_const.add measurable_id)).div_const q
  have hg_nn : ∀ t, 0 ≤ g t := fun t => div_nonneg (hf.2.1 _) hq.le
  have hg_int : IntegrableOn g (Ioi 0) :=
    (((lc_integrable hf).comp_add_left b).div_const q).integrableOn
  have hg_lint : ∫⁻ t in Ioi 0, ENNReal.ofReal (g t) = 1 := by
    have h_int : ∫ t in Ioi 0, g t = 1 := by
      have h1 : ∫ t in Ioi (0 : ℝ), f (b + t) = ∫ y in Ioi b, f y := by
        simpa using setIntegral_comp_add_left_Ioi f 0 b
      rw [show (∫ t in Ioi (0 : ℝ), g t) = (∫ t in Ioi (0 : ℝ), f (b + t)) / q from
        integral_div q (fun t => f (b + t)), h1, integral_Ioi_eq_one_sub_cdf hf b,
        div_self hq.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn), h_int,
      ENNReal.ofReal_one]
  -- Survival function S(t) = ∫ s in Ioi t, g s
  let S : ℝ → ℝ := fun t => ∫ s in Ioi t, g s
  have hS_eq : ∀ t, S t = (1 - cdf f (b + t)) / q := by
    intro t
    have h1 : ∫ s in Ioi t, f (b + s) = ∫ y in Ioi (b + t), f y :=
      setIntegral_comp_add_left_Ioi f t b
    rw [show S t = (∫ s in Ioi t, f (b + s)) / q from integral_div q (fun s => f (b + s)),
      h1, integral_Ioi_eq_one_sub_cdf hf (b + t)]
  have hS_nn : ∀ t, 0 ≤ S t := fun t => setIntegral_nonneg measurableSet_Ioi fun s _ => hg_nn s
  have hS_meas : Measurable S := by
    have heq : S = fun t => (1 - cdf f (b + t)) / q := funext hS_eq
    rw [heq]
    exact (continuous_const.sub ((continuous_cdf hf).comp (continuous_const.add continuous_id))).div_const q |>.measurable
  have hS_lint : ∀ t, ENNReal.ofReal (S t) = ∫⁻ s in Ioi t, ENNReal.ofReal (g s) := by
    intro t
    have hint_t : IntegrableOn g (Ioi t) :=
      (((lc_integrable hf).comp_add_left b).div_const q).integrableOn
    exact ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall hg_nn)
  -- Hazard rate inequality: h_plus * S u ≤ g u for u ≥ 0
  have hhaz : ∀ u ≥ 0, h_plus * S u ≤ g u := by
    intro u hu
    rw [hS_eq u]
    have h := hazard_right_mono hf (le_add_of_nonneg_right hu : b ≤ b + u)
    dsimp [h_plus, g, q]
    have hq2 : 0 < (1 - cdf f b) * (1 - cdf f b) := mul_pos hq hq
    rw [div_mul_div_comm, div_le_div_iff₀ hq2 hq]
    nlinarith
  -- Step 1: Tonelli identity for r(t) = 1 - exp(h_plus * t) * S(t)
  let d : ℝ → ℝ := fun u => Real.exp (h_plus * u) * (g u - h_plus * S u)
  have hd_meas : Measurable d :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (hg_meas.sub (measurable_const.mul hS_meas))
  have hd_nn : ∀ u ≥ 0, 0 ≤ d u := fun u hu =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hhaz u hu))
  have hr_eq : ∀ t ≥ 0,
      ENNReal.ofReal (1 - Real.exp (h_plus * t) * S t) =
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (d u) ∧
      0 ≤ 1 - Real.exp (h_plus * t) * S t ∧
      1 - Real.exp (h_plus * t) * S t ≤ 1 := by
    intro t ht
    -- Swap ∫⁻_{u ∈ Ioc 0 t} h_plus * exp(h_plus * u) * ∫⁻_{s ∈ Ioi u} g s
    have hswap :
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u) =
          ∫⁻ s in Ioi 0, ENNReal.ofReal (g s) *
            ENNReal.ofReal (Real.exp (h_plus * min t s) - 1) := by
      have h1 :
          ∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u) =
            ∫⁻ u in Ioc 0 t, ∫⁻ s in Ioi 0,
              (Ioi u).indicator (fun s => ENNReal.ofReal (h_plus * Real.exp (h_plus * u)) *
                ENNReal.ofReal (g s)) s := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg hhp.le (Real.exp_pos _).le), hS_lint u,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi hu.1.le)]
      rw [h1, lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h_ind : ∫⁻ u in Ioc 0 t,
            (Ioi u).indicator (fun s => ENNReal.ofReal (h_plus * Real.exp (h_plus * u)) *
              ENNReal.ofReal (g s)) s =
            ENNReal.ofReal (g s) *
              ∫⁻ u in Ioc 0 (min t s), ENNReal.ofReal (h_plus * Real.exp (h_plus * u)) := by
          have hset : ∀ u, (Ioi u).indicator (fun s => ENNReal.ofReal (h_plus * Real.exp (h_plus * u)) *
              ENNReal.ofReal (g s)) s =
              (Iio s).indicator (fun u => ENNReal.ofReal (g s) *
                ENNReal.ofReal (h_plus * Real.exp (h_plus * u))) u := by
            intro u
            by_cases hus : u < s
            · simp [hus, mul_comm]
            · simp [hus]
          simp_rw [hset]
          rw [lintegral_indicator measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio]
          have hmeas_eq : volume.restrict (Iio s ∩ Ioc 0 t) = volume.restrict (Ioc 0 (min t s)) := by
            rcases eq_or_lt_of_le ht with rfl | ht_pos
            · rw [min_eq_left hs.out.le]; simp
            · apply Measure.restrict_congr_set
              have hinter : (Iio s ∩ Ioc 0 t : Set ℝ) = Ioo 0 (min t s) ∪ (if t < s then {t} else ∅) := by
                ext u
                by_cases hts : t < s
                · simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_union, mem_Ioo, lt_min_iff,
                    if_pos hts, mem_singleton_iff]
                  constructor
                  · rintro ⟨hus, hu0, hut⟩
                    rcases eq_or_lt_of_le hut with rfl | hlt
                    · exact Or.inr rfl
                    · exact Or.inl ⟨hu0, hlt, hus⟩
                  · rintro (⟨hu0, hut, hus⟩ | rfl)
                    · exact ⟨hus, hu0, hut.le⟩
                    · exact ⟨hts, ht_pos, le_rfl⟩
                · simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo, lt_min_iff,
                    if_neg hts, union_empty]
                  push Not at hts
                  constructor
                  · rintro ⟨hus, hu0, hut⟩
                    exact ⟨hu0, lt_of_lt_of_le hus hts, hus⟩
                  · rintro ⟨hu0, hut, hus⟩
                    exact ⟨hus, hu0, hut.le⟩
              have h1' : (Iio s ∩ Ioc 0 t : Set ℝ) =ᵐ[volume] Ioo 0 (min t s) := by
                rw [hinter]
                split_ifs
                · exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (measure_singleton t))
                · rw [union_empty]
                  exact EventuallyEq.rfl
              exact h1'.trans Ioo_ae_eq_Ioc
          rw [hmeas_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [h_ind]
        congr 1
        have hmin0 : 0 ≤ min t s := le_min ht (le_of_lt hs)
        have hint_e : IntegrableOn (fun u => h_plus * Real.exp (h_plus * u)) (Ioc 0 (min t s)) :=
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 (min t s)).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_e
          (Eventually.of_forall fun u => mul_nonneg hhp.le (Real.exp_pos _).le)]
        rw [integral_const_mul, integral_exp_mul_Ioc hhp.ne' hmin0]
        congr 1
        simp only [mul_zero, Real.exp_zero]
        field_simp [hhp.ne']
      · -- AEMeasurable of uncurried indicator
        have hm1 : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (h_plus * Real.exp (h_plus * p.1)) * ENNReal.ofReal (g p.2)) :=
          ((measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_fst))).ennreal_ofReal).mul
            (hg_meas.comp measurable_snd).ennreal_ofReal
        have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
          measurableSet_lt measurable_fst measurable_snd
        have heq_ind : Function.uncurry (fun u s =>
            (Ioi u).indicator (fun s => ENNReal.ofReal (h_plus * Real.exp (h_plus * u)) *
              ENNReal.ofReal (g s)) s) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p =>
              ENNReal.ofReal (h_plus * Real.exp (h_plus * p.1)) * ENNReal.ofReal (g p.2)) := by
          ext ⟨u, s⟩
          by_cases h : u < s <;> simp [h]
        rw [heq_ind]
        exact (hm1.indicator hm2).aemeasurable
    -- Split RHS at t and add 1 = ∫⁻_{Ioi 0} g
    have hrhs_add :
        (∫⁻ s in Ioi 0, ENNReal.ofReal (g s) * ENNReal.ofReal (Real.exp (h_plus * min t s) - 1)) + 1 =
          (∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (h_plus * s) * g s)) +
            ENNReal.ofReal (Real.exp (h_plus * t) * S t) := by
      conv_lhs => rw [← hg_lint]
      have hm_g : Measurable (fun s => ENNReal.ofReal (g s)) := hg_meas.ennreal_ofReal
      rw [← lintegral_add_right _ hm_g]
      have hcomb : ∫⁻ s in Ioi 0,
          (ENNReal.ofReal (g s) * ENNReal.ofReal (Real.exp (h_plus * min t s) - 1) +
            ENNReal.ofReal (g s)) =
          ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (h_plus * min t s) * g s) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hmin0 : 0 ≤ min t s := le_min ht hs.out.le
        have hexp1 : 0 ≤ Real.exp (h_plus * min t s) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hhp.le hmin0))
        rw [← ENNReal.ofReal_mul (hg_nn s), ← ENNReal.ofReal_add (mul_nonneg (hg_nn s) hexp1) (hg_nn s)]
        congr 1; ring
      rw [hcomb]
      have hunion : Ioc 0 t ∪ Ioi t = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi ht
      have hdisj : Disjoint (Ioc 0 t) (Ioi t) := Ioc_disjoint_Ioi le_rfl
      rw [← hunion, lintegral_union measurableSet_Ioi hdisj]
      congr 1
      · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [min_eq_right hs.2]
      · calc ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (h_plus * min t s) * g s)
            = ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (h_plus * t)) * ENNReal.ofReal (g s) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
              rw [min_eq_left hs.out.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
          _ = ENNReal.ofReal (Real.exp (h_plus * t)) * ∫⁻ s in Ioi t, ENNReal.ofReal (g s) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (Real.exp (h_plus * t) * S t) := by
              rw [← hS_lint t, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have htotal :
        (∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u)) + 1 =
          (∫⁻ u in Ioc 0 t, ENNReal.ofReal (Real.exp (h_plus * u) * g u)) +
            ENNReal.ofReal (Real.exp (h_plus * t) * S t) := by
      rw [hswap, hrhs_add]
    have hsplit :
        (∫⁻ u in Ioc 0 t, ENNReal.ofReal (Real.exp (h_plus * u) * g u)) =
          (∫⁻ u in Ioc 0 t, ENNReal.ofReal (d u)) +
            (∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u)) := by
      have hm_S : Measurable (fun u => ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u)) :=
        ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).mul hS_meas).ennreal_ofReal
      rw [← lintegral_add_right _ hm_S]
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [← ENNReal.ofReal_add (hd_nn u hu.1.le)
        (mul_nonneg (mul_nonneg hhp.le (Real.exp_pos _).le) (hS_nn u))]
      congr 1; dsimp [d]; ring
    have hfin : (∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u)) ≠ ⊤ := by
      have hle : ∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u) ≤
          ∫⁻ _ in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * t) * 1) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
        have hSu1 : S u ≤ 1 := by
          have : ∫⁻ s in Ioi u, ENNReal.ofReal (g s) ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (g s) :=
            lintegral_mono_set (Ioi_subset_Ioi hu.1.le)
          rw [← hS_lint u, hg_lint, ← ENNReal.ofReal_one] at this
          exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hhp.le)) hhp.le)
          hSu1 (hS_nn u) (mul_nonneg hhp.le (Real.exp_pos _).le)
      refine ne_top_of_le_ne_top ?_ hle
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    rw [hsplit, add_assoc] at htotal
    have hcancel : (1 : ENNReal) =
        (∫⁻ u in Ioc 0 t, ENNReal.ofReal (d u)) + ENNReal.ofReal (Real.exp (h_plus * t) * S t) := by
      have h' : (∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u)) + 1 =
          (∫⁻ u in Ioc 0 t, ENNReal.ofReal (h_plus * Real.exp (h_plus * u) * S u)) +
            ((∫⁻ u in Ioc 0 t, ENNReal.ofReal (d u)) + ENNReal.ofReal (Real.exp (h_plus * t) * S t)) := by
        rw [htotal]; ac_rfl
      exact (ENNReal.add_right_inj hfin).mp h'
    have hle1 : Real.exp (h_plus * t) * S t ≤ 1 := by
      have h1 : ENNReal.ofReal (Real.exp (h_plus * t) * S t) ≤ ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_one, hcancel]
        exact le_add_self
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
    have hsub_nn : 0 ≤ 1 - Real.exp (h_plus * t) * S t := sub_nonneg.mpr hle1
    have hsub_le : 1 - Real.exp (h_plus * t) * S t ≤ 1 :=
      sub_le_self 1 (mul_nonneg (Real.exp_pos _).le (hS_nn t))
    refine ⟨?_, hsub_nn, hsub_le⟩
    have hadd_eq : ENNReal.ofReal (1 - Real.exp (h_plus * t) * S t) +
        ENNReal.ofReal (Real.exp (h_plus * t) * S t) =
        (∫⁻ u in Ioc 0 t, ENNReal.ofReal (d u)) + ENNReal.ofReal (Real.exp (h_plus * t) * S t) := by
      rw [← ENNReal.ofReal_add hsub_nn (mul_nonneg (Real.exp_pos _).le (hS_nn t)),
        sub_add_cancel, ENNReal.ofReal_one, hcancel]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hadd_eq
  -- Step 2: Define K₁, K₂ and r
  let K₁ : ℝ → ℝ := fun s => c * h_plus * lam_plus * Real.exp (-(1 - c) * h_plus * s)
  let K₂ : ℝ → ℝ := fun s =>
    c * h_minus * lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-(h_plus + c * h_minus) * s)
  let r : ℝ → ℝ := fun s => 1 - Real.exp (h_plus * s) * S s
  have hK₁_nn : ∀ s, 0 ≤ K₁ s := fun s => by positivity
  have hK₂_nn : ∀ s, 0 ≤ K₂ s := fun s => by positivity
  have hK₁_meas : Measurable K₁ :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hK₂_meas : Measurable K₂ :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hK₁_tail : ∀ u, ∫⁻ s in Ioi u, ENNReal.ofReal (K₁ s) =
      ENNReal.ofReal (c * lam_plus / (1 - c) * Real.exp (-(1 - c) * h_plus * u)) := by
    intro u
    have hα : 0 < (1 - c) * h_plus := mul_pos h1c hhp
    have heq : ∀ s, ENNReal.ofReal (K₁ s) =
        ENNReal.ofReal (c * h_plus * lam_plus) * ENNReal.ofReal (Real.exp (-((1 - c) * h_plus) * s)) := by
      intro s
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [K₁]; congr 2; ring
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_exp_neg_mul_Ioi hα u, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.exp (-((1 - c) * h_plus) * u) = Real.exp (-(1 - c) * h_plus * u) := by
      congr 1; ring
    rw [this]; field_simp [hhp.ne', h1c.ne']
  have hK₂_tail : ∀ u, ∫⁻ s in Ioi u, ENNReal.ofReal (K₂ s) =
      ENNReal.ofReal (c * w_plus * Real.exp (-c * h_minus * D) *
        Real.exp (-(h_plus + c * h_minus) * u)) := by
    intro u
    have hβ : 0 < h_plus + c * h_minus := by positivity
    have heq : ∀ s, ENNReal.ofReal (K₂ s) =
        ENNReal.ofReal (c * h_minus * lam_minus * Real.exp (-c * h_minus * D)) *
          ENNReal.ofReal (Real.exp (-(h_plus + c * h_minus) * s)) := by
      intro s
      rw [← ENNReal.ofReal_mul (by positivity)]
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_exp_neg_mul_Ioi hβ u, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcoeff : h_minus * lam_minus / (h_plus + c * h_minus) = w_plus := by
      dsimp [lam_minus, w_plus, w_minus]
      field_simp [hsum_h.ne', hβ.ne']
    calc c * h_minus * lam_minus * Real.exp (-c * h_minus * D) *
            (Real.exp (-(h_plus + c * h_minus) * u) / (h_plus + c * h_minus))
        = c * (h_minus * lam_minus / (h_plus + c * h_minus)) *
            Real.exp (-c * h_minus * D) * Real.exp (-(h_plus + c * h_minus) * u) := by ring
      _ = _ := by rw [hcoeff]
  -- Pointwise tail dominance: ∫_{Ioi u} K₂ ≤ ∫_{Ioi u} K₁ for all u ≥ 0
  have hK_tail_le : ∀ u ≥ 0,
      ∫⁻ s in Ioi u, ENNReal.ofReal (K₂ s) ≤ ∫⁻ s in Ioi u, ENNReal.ofReal (K₁ s) := by
    intro u hu
    rw [hK₂_tail u, hK₁_tail u]
    apply ENNReal.ofReal_le_ofReal
    have hc1' : c * w_plus ≤ c * lam_plus / (1 - c) := by
      rw [le_div_iff₀ h1c]
      have : w_plus * (1 - c) ≤ lam_plus := by
        dsimp [lam_plus]; nlinarith
      nlinarith
    have hexp : Real.exp (-c * h_minus * D) * Real.exp (-(h_plus + c * h_minus) * u) ≤
        Real.exp (-(1 - c) * h_plus * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ c * h_minus * D + c * (h_plus + h_minus) * u := by positivity
      linarith
    calc c * w_plus * Real.exp (-c * h_minus * D) * Real.exp (-(h_plus + c * h_minus) * u)
        = (c * w_plus) * (Real.exp (-c * h_minus * D) * Real.exp (-(h_plus + c * h_minus) * u)) := by ring
      _ ≤ (c * lam_plus / (1 - c)) * Real.exp (-(1 - c) * h_plus * u) :=
          mul_le_mul hc1' hexp (by positivity) (by positivity)
  -- Swap integrals: ∫⁻_{Ioi 0} K₂ * r ≤ ∫⁻_{Ioi 0} K₁ * r
  have hKr_swap : ∀ (K : ℝ → ℝ), Measurable K → (∀ s, 0 ≤ K s) →
      ∫⁻ s in Ioi 0, ENNReal.ofReal (K s * r s) =
        ∫⁻ u in Ioi 0, ENNReal.ofReal (d u) * ∫⁻ s in Ioi u, ENNReal.ofReal (K s) := by
    intro K hKm hKnn
    have h1 : ∫⁻ s in Ioi 0, ENNReal.ofReal (K s * r s) =
        ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0,
          (Iic s).indicator (fun u => ENNReal.ofReal (K s) * ENNReal.ofReal (d u)) u := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [ENNReal.ofReal_mul (hKnn s), (hr_eq s hs.out.le).1,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, inter_comm]
      rfl
    rw [h1, lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have h2 : ∀ s, (Iic s).indicator (fun u => ENNReal.ofReal (K s) * ENNReal.ofReal (d u)) u =
          (Ici u).indicator (fun s => ENNReal.ofReal (d u) * ENNReal.ofReal (K s)) s := by
        intro s
        by_cases h : u ≤ s
        · simp [h, mul_comm]
        · simp [h]
      simp_rw [h2]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr (Ici_subset_Ioi.mpr hu),
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (K p.1) * ENNReal.ofReal (d p.2)) :=
        (hKm.comp measurable_fst).ennreal_ofReal.mul (hd_meas.comp measurable_snd).ennreal_ofReal
      have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have heq_ind : Function.uncurry (fun s u =>
          (Iic s).indicator (fun u => ENNReal.ofReal (K s) * ENNReal.ofReal (d u)) u) =
          {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => ENNReal.ofReal (K p.1) * ENNReal.ofReal (d p.2)) := by
        ext ⟨s, u⟩
        by_cases h : u ≤ s <;> simp [h]
      rw [heq_ind]
      exact (hm1.indicator hm2).aemeasurable
  have hKr_le : ∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * r s) ≤
      ∫⁻ s in Ioi 0, ENNReal.ofReal (K₁ s * r s) := by
    rw [hKr_swap K₂ hK₂_meas hK₂_nn, hKr_swap K₁ hK₁_meas hK₁_nn]
    exact setLIntegral_mono' measurableSet_Ioi fun u hu =>
      mul_le_mul' le_rfl (hK_tail_le u hu.out.le)
  -- Step 3: Tonelli for W₁ and W₂ on Ioi 0
  have hW1_eq : ∫⁻ t in Ioi 0, ENNReal.ofReal (lam_plus * Real.exp (c * h_plus * t) * g t) =
      ENNReal.ofReal lam_plus +
        ∫⁻ s in Ioi 0, ENNReal.ofReal (K₁ s * (Real.exp (h_plus * s) * S s)) := by
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (lam_plus * Real.exp (c * h_plus * t) * g t) =
          ENNReal.ofReal lam_plus * ENNReal.ofReal (g t) +
            ∫⁻ s in Ioi 0, (Iic t).indicator
              (fun s => ENNReal.ofReal (K₁ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) s := by
      intro t ht
      have hint_s : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (K₁ s * Real.exp (h_plus * s)) =
          ENNReal.ofReal (lam_plus * (Real.exp (c * h_plus * t) - 1)) := by
        have hchp : c * h_plus ≠ 0 := (mul_pos hc0 hhp).ne'
        have heq : ∀ s, K₁ s * Real.exp (h_plus * s) =
            (c * h_plus * lam_plus) * Real.exp ((c * h_plus) * s) := by
          intro s; dsimp [K₁]; rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring
        simp_rw [heq]
        have hint : IntegrableOn (fun s => (c * h_plus * lam_plus) * Real.exp ((c * h_plus) * s))
            (Ioc 0 t) :=
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 t).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => by positivity),
          integral_const_mul, integral_exp_mul_Ioc hchp ht.out.le]
        congr 1; simp only [mul_zero, Real.exp_zero]; field_simp [hchp]
      have h1e : 0 ≤ Real.exp (c * h_plus * t) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hc0.le hhp.le) ht.out.le))
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioi_inter_Iic, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        hint_s, ← ENNReal.ofReal_mul hlp.le,
        ← ENNReal.ofReal_mul (mul_nonneg hlp.le h1e),
        ← ENNReal.ofReal_add (mul_nonneg hlp.le (hg_nn t))
          (mul_nonneg (mul_nonneg hlp.le h1e) (hg_nn t))]
      congr 1; ring
    have hm_lg : Measurable (fun t => ENNReal.ofReal lam_plus * ENNReal.ofReal (g t)) :=
      measurable_const.mul hg_meas.ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_add_left hm_lg,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg_lint, mul_one]
    congr 1
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have h2 : ∀ t, (Iic t).indicator
          (fun s => ENNReal.ofReal (K₁ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) s =
          (Ici s).indicator
            (fun t => ENNReal.ofReal (K₁ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) t := by
        intro t; by_cases h : s ≤ t <;> simp [h]
      simp_rw [h2]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr (Ici_subset_Ioi.mpr hs),
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hS_lint s,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hm1 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (K₁ p.2 * Real.exp (h_plus * p.2)) * ENNReal.ofReal (g p.1)) :=
        ((hK₁_meas.comp measurable_snd).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))).ennreal_ofReal.mul
          (hg_meas.comp measurable_fst).ennreal_ofReal
      have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have heq_ind : Function.uncurry (fun t s =>
          (Iic t).indicator (fun s => ENNReal.ofReal (K₁ s * Real.exp (h_plus * s)) *
            ENNReal.ofReal (g t)) s) =
          {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p =>
            ENNReal.ofReal (K₁ p.2 * Real.exp (h_plus * p.2)) * ENNReal.ofReal (g p.1)) := by
        ext ⟨t, s⟩; by_cases h : s ≤ t <;> simp [h]
      rw [heq_ind]
      exact (hm1.indicator hm2).aemeasurable
  have hW2_eq :
      (∫⁻ t in Ioi 0, ENNReal.ofReal
        (lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * t) * g t)) +
      (∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * (Real.exp (h_plus * s) * S s))) =
      ENNReal.ofReal (lam_minus * Real.exp (-c * h_minus * D)) := by
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * t) * g t) +
          (∫⁻ s in Ioi 0, (Iic t).indicator
            (fun s => ENNReal.ofReal (K₂ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) s) =
          ENNReal.ofReal (lam_minus * Real.exp (-c * h_minus * D)) * ENNReal.ofReal (g t) := by
      intro t ht
      have hint_s : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (K₂ s * Real.exp (h_plus * s)) =
          ENNReal.ofReal (lam_minus * Real.exp (-c * h_minus * D) * (1 - Real.exp (-c * h_minus * t))) := by
        have hchm : -c * h_minus ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc0.ne') hhm.ne'
        have heq : ∀ s, K₂ s * Real.exp (h_plus * s) =
            (c * h_minus * lam_minus * Real.exp (-c * h_minus * D)) * Real.exp ((-c * h_minus) * s) := by
          intro s; dsimp [K₂]; rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring
        simp_rw [heq]
        have hint : IntegrableOn (fun s => (c * h_minus * lam_minus * Real.exp (-c * h_minus * D)) *
            Real.exp ((-c * h_minus) * s)) (Ioc 0 t) :=
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 t).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => by positivity),
          integral_const_mul, integral_exp_mul_Ioc hchm ht.out.le]
        congr 1
        simp only [mul_zero, Real.exp_zero]
        field_simp [hchm]
        ring
      have h1e : 0 ≤ 1 - Real.exp (-c * h_minus * t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.out, mul_pos hc0 hhm]))
      have hc_nn : 0 ≤ lam_minus * Real.exp (-c * h_minus * D) := by positivity
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioi_inter_Iic, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        hint_s,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn h1e),
        ← ENNReal.ofReal_mul hc_nn,
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hg_nn t))
          (mul_nonneg (mul_nonneg hc_nn h1e) (hg_nn t))]
      congr 1; ring
    have hswap2 :
        ∫⁻ t in Ioi 0, ∫⁻ s in Ioi 0, (Iic t).indicator
          (fun s => ENNReal.ofReal (K₂ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) s =
        ∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * (Real.exp (h_plus * s) * S s)) := by
      rw [lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h2 : ∀ t, (Iic t).indicator
            (fun s => ENNReal.ofReal (K₂ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) s =
            (Ici s).indicator
              (fun t => ENNReal.ofReal (K₂ s * Real.exp (h_plus * s)) * ENNReal.ofReal (g t)) t := by
          intro t; by_cases h : s ≤ t <;> simp [h]
        simp_rw [h2]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          inter_eq_left.mpr (Ici_subset_Ioi.mpr hs),
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hS_lint s,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · have hm1 : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (K₂ p.2 * Real.exp (h_plus * p.2)) * ENNReal.ofReal (g p.1)) :=
          ((hK₂_meas.comp measurable_snd).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))).ennreal_ofReal.mul
            (hg_meas.comp measurable_fst).ennreal_ofReal
        have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          measurableSet_le measurable_snd measurable_fst
        have heq_ind : Function.uncurry (fun t s =>
            (Iic t).indicator (fun s => ENNReal.ofReal (K₂ s * Real.exp (h_plus * s)) *
              ENNReal.ofReal (g t)) s) =
            {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p =>
              ENNReal.ofReal (K₂ p.2 * Real.exp (h_plus * p.2)) * ENNReal.ofReal (g p.1)) := by
          ext ⟨t, s⟩; by_cases h : s ≤ t <;> simp [h]
        rw [heq_ind]
        exact (hm1.indicator hm2).aemeasurable
    have hm_w2 : Measurable (fun t => ENNReal.ofReal
        (lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * t) * g t)) :=
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).mul hg_meas).ennreal_ofReal
    rw [← hswap2, ← lintegral_add_left hm_w2, setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg_lint, mul_one]
  -- Step 4: Combine W₁, W₂, K₁, K₂ in ENNReal!
  have hK1_split :
      (∫⁻ s in Ioi 0, ENNReal.ofReal (K₁ s * (Real.exp (h_plus * s) * S s))) +
      (∫⁻ s in Ioi 0, ENNReal.ofReal (K₁ s * r s)) =
      ENNReal.ofReal (c * lam_plus / (1 - c)) := by
    have hm_K1S : Measurable (fun s => ENNReal.ofReal (K₁ s * (Real.exp (h_plus * s) * S s))) :=
      (hK₁_meas.mul ((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).mul hS_meas)).ennreal_ofReal
    rw [← lintegral_add_left hm_K1S]
    have hpt : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (K₁ s * (Real.exp (h_plus * s) * S s)) + ENNReal.ofReal (K₁ s * r s) =
          ENNReal.ofReal (K₁ s) := by
      intro s hs
      rw [← ENNReal.ofReal_add (mul_nonneg (hK₁_nn s) (mul_nonneg (Real.exp_pos _).le (hS_nn s)))
        (mul_nonneg (hK₁_nn s) (hr_eq s hs.out.le).2.1)]
      congr 1
      change K₁ s * (Real.exp (h_plus * s) * S s) + K₁ s * (1 - Real.exp (h_plus * s) * S s) = K₁ s
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, hK₁_tail 0]
    simp
  have hK2_split :
      (∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * (Real.exp (h_plus * s) * S s))) +
      (∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * r s)) =
      ENNReal.ofReal (c * w_plus * Real.exp (-c * h_minus * D)) := by
    have hm_K2S : Measurable (fun s => ENNReal.ofReal (K₂ s * (Real.exp (h_plus * s) * S s))) :=
      (hK₂_meas.mul ((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).mul hS_meas)).ennreal_ofReal
    rw [← lintegral_add_left hm_K2S]
    have hpt : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (K₂ s * (Real.exp (h_plus * s) * S s)) + ENNReal.ofReal (K₂ s * r s) =
          ENNReal.ofReal (K₂ s) := by
      intro s hs
      rw [← ENNReal.ofReal_add (mul_nonneg (hK₂_nn s) (mul_nonneg (Real.exp_pos _).le (hS_nn s)))
        (mul_nonneg (hK₂_nn s) (hr_eq s hs.out.le).2.1)]
      congr 1
      change K₂ s * (Real.exp (h_plus * s) * S s) + K₂ s * (1 - Real.exp (h_plus * s) * S s) = K₂ s
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, hK₂_tail 0]
    simp
  -- Now prove the normalized inequality on Ioi 0 in ENNReal by adding finite terms
  set A1 := ∫⁻ t in Ioi 0, ENNReal.ofReal (lam_plus * Real.exp (c * h_plus * t) * g t)
  set A2 := ∫⁻ t in Ioi 0, ENNReal.ofReal
    (lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * t) * g t)
  set B1 := ∫⁻ s in Ioi 0, ENNReal.ofReal (K₁ s * (Real.exp (h_plus * s) * S s))
  set B2 := ∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * (Real.exp (h_plus * s) * S s))
  set R1 := ∫⁻ s in Ioi 0, ENNReal.ofReal (K₁ s * r s)
  set R2 := ∫⁻ s in Ioi 0, ENNReal.ofReal (K₂ s * r s)
  have hB2_ne : B2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK2_split ▸ le_self_add)
  have hR1_ne : R1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK1_split ▸ le_add_self)
  have hsum_le : A1 + A2 ≤ ENNReal.ofReal (lam_plus / (1 - c) + w_minus * Real.exp (-c * h_minus * D)) := by
    have h1 : (A1 + A2) + (B2 + R1) =
        ENNReal.ofReal lam_plus + (B1 + R1) + (A2 + B2) := by
      rw [hW1_eq]; ring
    have h2 : (A1 + A2) + (B2 + R1) =
        ENNReal.ofReal (lam_plus / (1 - c)) +
          ENNReal.ofReal (lam_minus * Real.exp (-c * h_minus * D)) := by
      rw [h1, hW2_eq, hK1_split]
      have hlam_add : ENNReal.ofReal lam_plus + ENNReal.ofReal (c * lam_plus / (1 - c)) =
          ENNReal.ofReal (lam_plus / (1 - c)) := by
        rw [← ENNReal.ofReal_add hlp.le (by positivity)]
        congr 1; field_simp [h1c.ne']; ring
      rw [hlam_add]
    have h3 : ENNReal.ofReal (lam_minus * Real.exp (-c * h_minus * D)) =
        ENNReal.ofReal (w_minus * Real.exp (-c * h_minus * D)) +
          ENNReal.ofReal (c * w_plus * Real.exp (-c * h_minus * D)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      change (w_minus + c * w_plus) * Real.exp (-c * h_minus * D) = _
      ring
    have h4 : (A1 + A2) + (B2 + R1) ≤
        ENNReal.ofReal (lam_plus / (1 - c) + w_minus * Real.exp (-c * h_minus * D)) + (B2 + R1) := by
      rw [h2, h3, ENNReal.ofReal_add (by positivity) (by positivity), add_assoc, ← hK2_split]
      gcongr
    exact ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.mpr ⟨hB2_ne, hR1_ne⟩) h4
  -- Translate from Ioi 0 back to Ioi b and multiply by q
  have htrans : ∫⁻ y in Ioi b, ENNReal.ofReal
        ((lam_plus * Real.exp (c * h_plus * (y - b)) +
          lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * (y - b))) * f y) =
      ENNReal.ofReal q * (A1 + A2) := by
    have h_add : A1 + A2 = ∫⁻ t in Ioi 0, ENNReal.ofReal
        ((lam_plus * Real.exp (c * h_plus * t) +
          lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * t)) * g t) := by
      have hm_A1 : Measurable (fun t => ENNReal.ofReal (lam_plus * Real.exp (c * h_plus * t) * g t)) :=
        ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).mul hg_meas).ennreal_ofReal
      rw [← lintegral_add_left hm_A1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (hg_nn t))
        (mul_nonneg (by positivity) (hg_nn t))]
      congr 1; ring
    rw [h_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmul_g : ∫⁻ t in Ioi 0, ENNReal.ofReal q * ENNReal.ofReal
        ((lam_plus * Real.exp (c * h_plus * t) +
          lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * t)) * g t) =
        ∫⁻ t in Ioi 0, ENNReal.ofReal
        ((lam_plus * Real.exp (c * h_plus * ((b + t) - b)) +
          lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * ((b + t) - b))) *
          f (b + t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← ENNReal.ofReal_mul hq.le]
      congr 1
      dsimp [g, q]
      rw [add_sub_cancel_left]
      field_simp [hq.ne']
    rw [hmul_g]
    symm
    have hcomp := lintegral_add_left_eq_self (μ := volume)
      (f := (Ioi b).indicator fun y => ENNReal.ofReal
        ((lam_plus * Real.exp (c * h_plus * (y - b)) +
          lam_minus * Real.exp (-c * h_minus * D) * Real.exp (-c * h_minus * (y - b))) * f y)) b
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, ← hcomp]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · have hbt : b < b + t := lt_add_of_pos_right b ht
      simp [ht, hbt]
    · have hbt : ¬ (b < b + t) := by linarith
      simp [ht, hbt]
  rw [htrans]
  calc ENNReal.ofReal q * (A1 + A2)
      ≤ ENNReal.ofReal q * ENNReal.ofReal (lam_plus / (1 - c) + w_minus * Real.exp (-c * h_minus * D)) := by
        gcongr
    _ = ENNReal.ofReal (q * (lam_plus / (1 - c) + w_minus * Real.exp (-c * h_minus * D))) :=
        (ENNReal.ofReal_mul hq.le).symm

private lemma tail_bound_left {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a h_plus D c : ℝ} (hq : 0 < cdf f a) (hfa : 0 < f a)
    (hhp : 0 < h_plus) (hD : 0 ≤ D) (hc0 : 0 < c) (hc1 : c < 1) :
    let q := cdf f a
    let h_minus := f a / q
    let w_plus := h_minus / (h_minus + h_plus)
    let w_minus := h_plus / (h_minus + h_plus)
    let lam_plus := w_plus + c * w_minus
    let lam_minus := w_minus + c * w_plus
    ∫⁻ y in Iic a, ENNReal.ofReal
        ((lam_plus * Real.exp (-c * h_plus * D) * Real.exp (c * h_plus * (y - a)) +
          lam_minus * Real.exp (-c * h_minus * (y - a))) * f y) ≤
      ENNReal.ofReal (q * (lam_minus / (1 - c) + w_plus * Real.exp (-c * h_plus * D))) := by
  intro q h_minus w_plus w_minus lam_plus lam_minus
  have hneg := lc_neg hf
  have hq' : 0 < 1 - cdf (fun t => f (-t)) (-a) := by
    rw [cdf_neg hf a]; simpa using hq
  have hfa' : 0 < (fun t => f (-t)) (-a) := by simpa using hfa
  have hR := tail_bound_right hneg hq' hfa' hhp hD hc0 hc1
  dsimp only at hR
  simp only [cdf_neg hf a, sub_sub_cancel, neg_neg] at hR
  -- Rewrite LHS via y ↦ -y
  have hchange :
      ∫⁻ y in Iic a, ENNReal.ofReal
        ((lam_plus * Real.exp (-c * h_plus * D) * Real.exp (c * h_plus * (y - a)) +
          lam_minus * Real.exp (-c * h_minus * (y - a))) * f y) =
      ∫⁻ x in Ioi (-a), ENNReal.ofReal
        ((lam_minus * Real.exp (c * h_minus * (x - -a)) +
          lam_plus * Real.exp (-c * h_plus * D) * Real.exp (-c * h_plus * (x - -a))) * f (-x)) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : -a < x
    · have hnx : -x < a := by linarith
      simp only [mem_Iio, mem_Ioi, hx, hnx, indicator_of_mem]
      congr 1; congr 1; ring_nf
    · have hnx : ¬ (-x < a) := by linarith
      simp [hx, hnx]
  rw [hchange]
  dsimp only [q, h_minus, w_plus, w_minus, lam_plus, lam_minus]
  simpa only [add_comm h_plus (f a / cdf f a)] using hR

/-! ### Section 5: Asymmetric Laplace quantile comparison on `[a, b]` -/

private noncomputable def asymDensity (hm hp x : ℝ) : ℝ :=
  if x ≤ 0 then (hm * hp / (hm + hp)) * Real.exp (hm * x)
  else (hm * hp / (hm + hp)) * Real.exp (-hp * x)

private noncomputable def asymQuantile (hm hp u : ℝ) : ℝ :=
  let wm := hp / (hm + hp)
  let wp := hm / (hm + hp)
  if u ≤ wm then Real.log (u / wm) / hm
  else -Real.log ((1 - u) / wp) / hp

private lemma asymDensity_continuous {hm hp : ℝ} : Continuous (asymDensity hm hp) := by
  unfold asymDensity
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  · intro x hx; simp [hx]

private lemma asymDensity_comp_asymQuantile {hm hp u : ℝ} (hhm : 0 < hm) (hhp : 0 < hp)
    (hu0 : 0 < u) (hu1 : u < 1) :
    asymDensity hm hp (asymQuantile hm hp u) = min (hm * u) (hp * (1 - u)) := by
  have hsum : 0 < hm + hp := add_pos hhm hhp
  set wm := hp / (hm + hp)
  set wp := hm / (hm + hp)
  have hwm : 0 < wm := div_pos hhp hsum
  have hwp : 0 < wp := div_pos hhm hsum
  have hM : hm * hp / (hm + hp) = hm * wm := by dsimp [wm]; ring
  have hM' : hm * hp / (hm + hp) = hp * wp := by dsimp [wp]; ring
  unfold asymQuantile asymDensity
  dsimp only
  by_cases hu : u ≤ wm
  · have hlog : Real.log (u / wm) ≤ 0 := Real.log_nonpos (div_nonneg hu0.le hwm.le) ((div_le_one hwm).mpr hu)
    have hqle : Real.log (u / wm) / hm ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hhm.le
    rw [if_pos hu, if_pos hqle]
    have hexp : Real.exp (hm * (Real.log (u / wm) / hm)) = u / wm := by
      rw [mul_div_cancel₀ _ hhm.ne', Real.exp_log (div_pos hu0 hwm)]
    rw [hexp, hM, mul_assoc, mul_div_cancel₀ _ hwm.ne']
    have hle : hm * u ≤ hp * (1 - u) := by
      have : u * (hm + hp) ≤ hp := (le_div_iff₀ hsum).mp hu
      linarith
    exact (min_eq_left hle).symm
  · push Not at hu
    have h1u : 1 - u < wp := by
      have : wm + wp = 1 := by dsimp [wm, wp]; field_simp [hsum.ne']; ring
      linarith
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
    have hlog : Real.log ((1 - u) / wp) < 0 :=
      Real.log_neg (div_pos h1u_pos hwp) ((div_lt_one hwp).mpr h1u)
    have hqgt : ¬ (-Real.log ((1 - u) / wp) / hp ≤ 0) := by
      push Not; exact div_pos (neg_pos.mpr hlog) hhp
    rw [if_neg (not_le.mpr hu), if_neg hqgt]
    have hexp : Real.exp (-hp * (-Real.log ((1 - u) / wp) / hp)) = (1 - u) / wp := by
      have : -hp * (-Real.log ((1 - u) / wp) / hp) = Real.log ((1 - u) / wp) := by
        field_simp [hhp.ne']
      rw [this, Real.exp_log (div_pos h1u_pos hwp)]
    rw [hexp, hM', mul_assoc, mul_div_cancel₀ _ hwp.ne']
    have hle : hp * (1 - u) ≤ hm * u := by
      have : hp < u * (hm + hp) := (div_lt_iff₀ hsum).mp hu
      linarith
    exact (min_eq_right hle).symm

private lemma hasDerivAt_asymQuantile {hm hp u : ℝ} (hhm : 0 < hm) (hhp : 0 < hp)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (asymQuantile hm hp) (1 / min (hm * u) (hp * (1 - u))) u := by
  have hsum : 0 < hm + hp := add_pos hhm hhp
  set wm := hp / (hm + hp)
  set wp := hm / (hm + hp)
  have hwm : 0 < wm := div_pos hhp hsum
  have hwp : 0 < wp := div_pos hhm hsum
  have hw_sum : wm + wp = 1 := by dsimp [wm, wp]; field_simp [hsum.ne']; ring
  let gL : ℝ → ℝ := fun v => Real.log (v / wm) / hm
  let gR : ℝ → ℝ := fun v => -Real.log ((1 - v) / wp) / hp
  have hdL : ∀ v, 0 < v → HasDerivAt gL (1 / (hm * v)) v := by
    intro v hv
    have h1 : HasDerivAt (fun t => t / wm) (1 / wm) v := by
      simpa using (hasDerivAt_id v).div_const wm
    have h2 : HasDerivAt (fun t => Real.log (t / wm)) ((1 / wm) / (v / wm)) v :=
      h1.log (div_pos hv hwm).ne'
    have h3 : HasDerivAt gL (((1 / wm) / (v / wm)) / hm) v := h2.div_const hm
    convert h3 using 1
    field_simp [hwm.ne', hv.ne', hhm.ne']
  have hdR : ∀ v, v < 1 → HasDerivAt gR (1 / (hp * (1 - v))) v := by
    intro v hv
    have h1v : 0 < 1 - v := sub_pos.mpr hv
    have h1 : HasDerivAt (fun t => (1 - t) / wp) ((-1) / wp) v := by
      simpa using ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).div_const wp
    have h2 : HasDerivAt (fun t => Real.log ((1 - t) / wp)) (((-1) / wp) / ((1 - v) / wp)) v :=
      h1.log (div_pos h1v hwp).ne'
    have h3 : HasDerivAt gR (-(((-1) / wp) / ((1 - v) / wp)) / hp) v := h2.neg.div_const hp
    convert h3 using 1
    field_simp [hwp.ne', h1v.ne', hhp.ne']
  rcases lt_trichotomy u wm with hlt | heq | hgt
  · have hmin : min (hm * u) (hp * (1 - u)) = hm * u := by
      apply min_eq_left
      have : u * (hm + hp) < hp := (lt_div_iff₀ hsum).mp hlt
      linarith
    rw [hmin]
    refine (hdL u hu0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with v hv
    unfold asymQuantile; dsimp only; rw [if_pos hv.out.le]
  · subst heq
    have hmin : min (hm * wm) (hp * (1 - wm)) = hm * wm := by
      have : hm * wm = hp * (1 - wm) := by dsimp [wm]; field_simp [hsum.ne']; ring
      rw [this, min_self]
    rw [hmin]
    have heq_deriv : 1 / (hp * (1 - wm)) = 1 / (hm * wm) := by
      have : hm * wm = hp * (1 - wm) := by dsimp [wm]; field_simp [hsum.ne']; ring
      rw [this]
    have hleft : HasDerivWithinAt (asymQuantile hm hp) (1 / (hm * wm)) (Iic wm) wm := by
      refine (hdL wm hwm).hasDerivWithinAt.congr (fun v hv => ?_) ?_
      · unfold asymQuantile; dsimp only
        have hv' : v ≤ hp / (hm + hp) := hv
        rw [if_pos hv']
      · unfold asymQuantile; dsimp only; rw [if_pos le_rfl]
    have hright : HasDerivWithinAt (asymQuantile hm hp) (1 / (hm * wm)) (Ici wm) wm := by
      rw [← heq_deriv]
      refine (hdR wm (by linarith)).hasDerivWithinAt.congr (fun v hv => ?_) ?_
      · rcases eq_or_lt_of_le (mem_Ici.mp hv) with rfl | hlt
        · unfold asymQuantile; dsimp only [gR]; rw [if_pos le_rfl]
          have h1w : 1 - wm = wp := by linarith
          rw [div_self hwm.ne', h1w, div_self hwp.ne', Real.log_one]; simp
        · unfold asymQuantile; dsimp only
          have hlt' : hp / (hm + hp) < v := hlt
          rw [if_neg (not_le.mpr hlt')]
      · unfold asymQuantile; dsimp only [gR]; rw [if_pos le_rfl]
        have h1w : 1 - wm = wp := by linarith
        rw [div_self hwm.ne', h1w, div_self hwp.ne', Real.log_one]; simp
    have hunion : HasDerivWithinAt (asymQuantile hm hp) (1 / (hm * wm)) univ wm := by
      rw [← Iic_union_Ici (a := wm)]
      exact hleft.union hright
    exact hasDerivWithinAt_univ.mp hunion
  · have hmin : min (hm * u) (hp * (1 - u)) = hp * (1 - u) := by
      apply min_eq_right
      have : hp < u * (hm + hp) := (div_lt_iff₀ hsum).mp hgt
      linarith
    rw [hmin]
    refine (hdR u hu1).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with v hv
    unfold asymQuantile; dsimp only; rw [if_neg (not_le.mpr hv.out)]

private lemma middle_comparison {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a b c : ℝ} (hab : a < b) (hqa : 0 < cdf f a) (hqb : cdf f b < 1)
    (hc0 : 0 < c) :
    let qm := cdf f a
    let qp := 1 - cdf f b
    let hm := f a / qm
    let hp := f b / qp
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let a' := asymQuantile hm hp qm
    let b' := asymQuantile hm hp (1 - qp)
    let W := fun y => lp * Real.exp (c * hp * (y - b)) + lm * Real.exp (-c * hm * (y - a))
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    b' - a' ≤ b - a ∧
      ∫⁻ y in Ioc a b, ENNReal.ofReal (W y * f y) ≤
        ENNReal.ofReal (∫ x in a'..b', W' x * asymDensity hm hp x) := by
  intro qm qp hm hp wp wm lp lm a' b' W W'
  obtain ⟨x₁, hx₁a, hfx₁⟩ := exists_pos_lt_of_cdf_pos hf hqa
  obtain ⟨x₂, hx₂b, hfx₂⟩ := exists_pos_gt_of_cdf_lt_one hf hqb
  have hsub : Icc a b ⊆ Ioo x₁ x₂ := fun y hy => ⟨lt_of_lt_of_le hx₁a hy.1, lt_of_le_of_lt hy.2 hx₂b⟩
  have hfa : 0 < f a := pos_on_Ioo_of_lc hf hfx₁ hfx₂ (hsub ⟨le_rfl, hab.le⟩)
  have hfb : 0 < f b := pos_on_Ioo_of_lc hf hfx₁ hfx₂ (hsub ⟨hab.le, le_rfl⟩)
  have hqp : 0 < qp := sub_pos.mpr hqb
  have hhm : 0 < hm := div_pos hfa hqa
  have hhp : 0 < hp := div_pos hfb hqp
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have hlp : 0 < lp := by dsimp [lp, wp, wm]; positivity
  have hlm : 0 < lm := by dsimp [lm, wp, wm]; positivity
  have hf_cont : ContinuousOn f (Icc a b) :=
    (continuousOn_Ioo_of_lc hf hfx₁ hfx₂).mono hsub
  have hcdf_Ioo : ∀ y ∈ Icc a b, cdf f y ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    exact ⟨lt_of_lt_of_le hqa (cdf_mono hf hy.1), lt_of_le_of_lt (cdf_mono hf hy.2) hqb⟩
  -- Define ψ(y) = asymQuantile hm hp (cdf f y)
  let ψ : ℝ → ℝ := fun y => asymQuantile hm hp (cdf f y)
  let ψ' : ℝ → ℝ := fun y => f y / min (hm * cdf f y) (hp * (1 - cdf f y))
  have hψ_deriv : ∀ y ∈ Icc a b, HasDerivAt ψ (ψ' y) y := by
    intro y hy
    have hF := hasDerivAt_cdf_of_lc hf hfx₁ hfx₂ (hsub hy)
    have hQ := hasDerivAt_asymQuantile hhm hhp (hcdf_Ioo y hy).1 (hcdf_Ioo y hy).2
    have hcomp : HasDerivAt ψ (1 / min (hm * cdf f y) (hp * (1 - cdf f y)) * f y) y :=
      hQ.comp y hF
    have heq : 1 / min (hm * cdf f y) (hp * (1 - cdf f y)) * f y = ψ' y := by
      dsimp [ψ']; ring
    rwa [heq] at hcomp
  have hψ'_le_one : ∀ y ∈ Icc a b, ψ' y ≤ 1 := by
    intro y hy
    have hmin_pos : 0 < min (hm * cdf f y) (hp * (1 - cdf f y)) :=
      lt_min (mul_pos hhm (hcdf_Ioo y hy).1) (mul_pos hhp (sub_pos.mpr (hcdf_Ioo y hy).2))
    rw [div_le_one hmin_pos]
    refine le_min ?_ ?_
    · have h := hazard_left_mono hf hy.1
      dsimp [hm, qm]
      rw [div_mul_eq_mul_div, le_div_iff₀ hqa]
      linarith
    · have h := hazard_right_mono hf hy.2
      dsimp [hp, qp]
      rw [div_mul_eq_mul_div, le_div_iff₀ hqp]
      linarith
  have hψ_lip : ∀ y₁ y₂, y₁ ∈ Icc a b → y₂ ∈ Icc a b → y₁ ≤ y₂ → ψ y₂ - ψ y₁ ≤ y₂ - y₁ := by
    intro y₁ y₂ hy₁ hy₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    have hsub12 : Icc y₁ y₂ ⊆ Icc a b := Icc_subset_Icc hy₁.1 hy₂.2
    have hcont : ContinuousOn ψ (Icc y₁ y₂) := fun y hy =>
      (hψ_deriv y (hsub12 hy)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ ψ (Ioo y₁ y₂) := fun y hy =>
      (hψ_deriv y (hsub12 ⟨hy.1.le, hy.2.le⟩)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ψ hlt hcont hdiff
    have hξ_mem : ξ ∈ Icc a b := hsub12 ⟨hξ.1.le, hξ.2.le⟩
    have hd_eq : deriv ψ ξ = ψ' ξ := (hψ_deriv ξ hξ_mem).deriv
    rw [hd_eq] at hslope
    have h1 := hψ'_le_one ξ hξ_mem
    have hpos : 0 < y₂ - y₁ := sub_pos.mpr hlt
    rw [hslope, div_le_one hpos] at h1
    exact h1
  have hψa : ψ a = a' := rfl
  have hψb : ψ b = b' := by
    dsimp [ψ, b', qp]; congr 1; ring
  have hD_le : b' - a' ≤ b - a := by
    rw [← hψa, ← hψb]
    exact hψ_lip a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  refine ⟨hD_le, ?_⟩
  -- Pointwise bound W(y) ≤ W'(ψ(y)) on [a, b]
  have hW_le : ∀ y ∈ Icc a b, W y * f y ≤ W' (ψ y) * f y := by
    intro y hy
    refine mul_le_mul_of_nonneg_right ?_ (hf.2.1 y)
    have h1 : ψ y - a' ≤ y - a := by
      rw [← hψa]; exact hψ_lip a y ⟨le_rfl, hab.le⟩ hy hy.1
    have h2 : b' - ψ y ≤ b - y := by
      rw [← hψb]; exact hψ_lip y b hy ⟨hab.le, le_rfl⟩ hy.2
    dsimp [W, W']
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlp.le
      have : y - b ≤ ψ y - b' := by linarith
      exact mul_le_mul_of_nonneg_left this (mul_nonneg hc0.le hhp.le)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlm.le
      nlinarith [mul_pos hc0 hhm]
  -- Change of variables: ∫ y in a..b, W'(ψ y) * f y = ∫ x in a'..b', W' x * asymDensity hm hp x
  have hW_cont : Continuous W :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have hW'_cont : Continuous W' :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have hψ'_cont : ContinuousOn ψ' (Icc a b) := by
    refine hf_cont.div ?_ fun y hy => ?_
    · exact ((continuous_const.mul (continuous_cdf hf)).min
        (continuous_const.mul (continuous_const.sub (continuous_cdf hf)))).continuousOn
    · exact (lt_min (mul_pos hhm (hcdf_Ioo y hy).1)
        (mul_pos hhp (sub_pos.mpr (hcdf_Ioo y hy).2))).ne'
  have hcov : ∫ y in a..b, W' (ψ y) * f y = ∫ x in a'..b', W' x * asymDensity hm hp x := by
    have heq_integrand : ∀ y ∈ Icc a b,
        W' (ψ y) * f y = (W' (ψ y) * asymDensity hm hp (ψ y)) * ψ' y := by
      intro y hy
      have hd_eq := asymDensity_comp_asymQuantile hhm hhp (hcdf_Ioo y hy).1 (hcdf_Ioo y hy).2
      have hmin_pos : 0 < min (hm * cdf f y) (hp * (1 - cdf f y)) :=
        lt_min (mul_pos hhm (hcdf_Ioo y hy).1) (mul_pos hhp (sub_pos.mpr (hcdf_Ioo y hy).2))
      change W' (ψ y) * f y = (W' (ψ y) * asymDensity hm hp (asymQuantile hm hp (cdf f y))) *
        (f y / min (hm * cdf f y) (hp * (1 - cdf f y)))
      rw [hd_eq]
      field_simp [hmin_pos.ne']
    rw [intervalIntegral.integral_congr (fun y hy => heq_integrand y (by rwa [uIcc_of_le hab.le] at hy))]
    have hsub_uIcc : ∀ y ∈ uIcc a b, HasDerivAt ψ (ψ' y) y := by
      intro y hy; rw [uIcc_of_le hab.le] at hy; exact hψ_deriv y hy
    have hcont_uIcc : ContinuousOn ψ' (uIcc a b) := by
      rw [uIcc_of_le hab.le]; exact hψ'_cont
    have hg_cont : Continuous (fun x => W' x * asymDensity hm hp x) :=
      hW'_cont.mul asymDensity_continuous
    have h := intervalIntegral.integral_comp_mul_deriv hsub_uIcc hcont_uIcc hg_cont
    simpa only [Function.comp_def, hψa, hψb] using h
  -- Conclude lintegral inequality
  have hint_Wf : IntegrableOn (fun y => W y * f y) (Ioc a b) :=
    ((hW_cont.continuousOn.mul hf_cont).intervalIntegrable_of_Icc hab.le).1
  have hint_W'f : IntegrableOn (fun y => W' (ψ y) * f y) (Ioc a b) := by
    have hψ_cont : ContinuousOn ψ (Icc a b) := fun y hy =>
      (hψ_deriv y hy).continuousAt.continuousWithinAt
    exact (((hW'_cont.comp_continuousOn hψ_cont).mul hf_cont).intervalIntegrable_of_Icc hab.le).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Wf
    (Eventually.of_forall fun y => mul_nonneg (by dsimp [W]; positivity) (hf.2.1 y))]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le hab.le, ← hcov]
  refine intervalIntegral.integral_mono_on hab.le
    ((hW_cont.continuousOn.mul hf_cont).intervalIntegrable_of_Icc hab.le)
    (by
      have hψ_cont : ContinuousOn ψ (Icc a b) := fun y hy =>
        (hψ_deriv y hy).continuousAt.continuousWithinAt
      exact (hW'_cont.comp_continuousOn hψ_cont).mul hf_cont |>.intervalIntegrable_of_Icc hab.le)
    hW_le

/-! ### Section 6: Exact evaluation and algebraic bound for asymmetric Laplace -/

private lemma asym_integral_neg {hm hp c a' b' : ℝ}
    (hhm : 0 < hm) (hhp : 0 < hp) (hc0 : 0 < c) (hc1 : c < 1) (u v : ℝ) :
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    ∫ x in u..v, W' x * ((hm * hp / (hm + hp)) * Real.exp (hm * x)) =
      wp * wm * Real.exp (-c * hp * b') *
        (Real.exp ((hm + c * hp) * v) - Real.exp ((hm + c * hp) * u)) +
      (lm * wm / (1 - c)) * Real.exp (c * hm * a') *
        (Real.exp ((1 - c) * hm * v) - Real.exp ((1 - c) * hm * u)) := by
  intro wp wm lp lm W'
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hM : hm * hp / (hm + hp) = hm * wm := by dsimp [wm]; ring
  have hsplit : ∀ x, W' x * ((hm * hp / (hm + hp)) * Real.exp (hm * x)) =
      (lp * (hm * wm) * Real.exp (-c * hp * b')) * Real.exp ((hm + c * hp) * x) +
      (lm * (hm * wm) * Real.exp (c * hm * a')) * Real.exp (((1 - c) * hm) * x) := by
    intro x
    dsimp [W']
    rw [hM]
    have e1 : Real.exp (c * hp * (x - b')) * Real.exp (hm * x) =
        Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-c * hm * (x - a')) * Real.exp (hm * x) =
        Real.exp (c * hm * a') * Real.exp (((1 - c) * hm) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))) *
            (hm * wm * Real.exp (hm * x))
        = lp * (hm * wm) * (Real.exp (c * hp * (x - b')) * Real.exp (hm * x)) +
          lm * (hm * wm) * (Real.exp (-c * hm * (x - a')) * Real.exp (hm * x)) := by ring
      _ = _ := by rw [e1, e2]; ring
  simp_rw [hsplit]
  have hi1 : IntervalIntegrable
      (fun x => (lp * (hm * wm) * Real.exp (-c * hp * b')) * Real.exp ((hm + c * hp) * x))
      volume u v :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable u v
  have hi2 : IntervalIntegrable
      (fun x => (lm * (hm * wm) * Real.exp (c * hm * a')) * Real.exp (((1 - c) * hm) * x))
      volume u v :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable u v
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_mul (by positivity : hm + c * hp ≠ 0),
    intervalIntegral_exp_mul (by positivity : (1 - c) * hm ≠ 0)]
  have hc1' : lp * (hm * wm) / (hm + c * hp) = wp * wm := by
    dsimp [lp, wp, wm]; field_simp [hsum.ne', (by positivity : hm + c * hp ≠ 0)]
  have hc2' : lm * (hm * wm) / ((1 - c) * hm) = lm * wm / (1 - c) := by
    field_simp [hhm.ne', h1c.ne']
  calc lp * (hm * wm) * Real.exp (-c * hp * b') *
          ((Real.exp ((hm + c * hp) * v) - Real.exp ((hm + c * hp) * u)) / (hm + c * hp)) +
        lm * (hm * wm) * Real.exp (c * hm * a') *
          ((Real.exp ((1 - c) * hm * v) - Real.exp ((1 - c) * hm * u)) / ((1 - c) * hm))
      = (lp * (hm * wm) / (hm + c * hp)) * Real.exp (-c * hp * b') *
          (Real.exp ((hm + c * hp) * v) - Real.exp ((hm + c * hp) * u)) +
        (lm * (hm * wm) / ((1 - c) * hm)) * Real.exp (c * hm * a') *
          (Real.exp ((1 - c) * hm * v) - Real.exp ((1 - c) * hm * u)) := by ring
    _ = _ := by rw [hc1', hc2']

private lemma asym_integral_pos {hm hp c a' b' : ℝ}
    (hhm : 0 < hm) (hhp : 0 < hp) (hc0 : 0 < c) (hc1 : c < 1) (u v : ℝ) :
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    ∫ x in u..v, W' x * ((hm * hp / (hm + hp)) * Real.exp (-hp * x)) =
      (lp * wp / (1 - c)) * Real.exp (-c * hp * b') *
        (Real.exp (-(1 - c) * hp * u) - Real.exp (-(1 - c) * hp * v)) +
      wm * wp * Real.exp (c * hm * a') *
        (Real.exp (-(hp + c * hm) * u) - Real.exp (-(hp + c * hm) * v)) := by
  intro wp wm lp lm W'
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hM' : hm * hp / (hm + hp) = hp * wp := by dsimp [wp]; ring
  have hsplit : ∀ x, W' x * ((hm * hp / (hm + hp)) * Real.exp (-hp * x)) =
      (lp * (hp * wp) * Real.exp (-c * hp * b')) * Real.exp ((-(1 - c) * hp) * x) +
      (lm * (hp * wp) * Real.exp (c * hm * a')) * Real.exp ((-(hp + c * hm)) * x) := by
    intro x
    dsimp [W']
    rw [hM']
    have e1 : Real.exp (c * hp * (x - b')) * Real.exp (-hp * x) =
        Real.exp (-c * hp * b') * Real.exp ((-(1 - c) * hp) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-c * hm * (x - a')) * Real.exp (-hp * x) =
        Real.exp (c * hm * a') * Real.exp ((-(hp + c * hm)) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))) *
            (hp * wp * Real.exp (-hp * x))
        = lp * (hp * wp) * (Real.exp (c * hp * (x - b')) * Real.exp (-hp * x)) +
          lm * (hp * wp) * (Real.exp (-c * hm * (x - a')) * Real.exp (-hp * x)) := by ring
      _ = _ := by rw [e1, e2]; ring
  simp_rw [hsplit]
  have hi1 : IntervalIntegrable
      (fun x => (lp * (hp * wp) * Real.exp (-c * hp * b')) * Real.exp ((-(1 - c) * hp) * x))
      volume u v :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable u v
  have hi2 : IntervalIntegrable
      (fun x => (lm * (hp * wp) * Real.exp (c * hm * a')) * Real.exp ((-(hp + c * hm)) * x))
      volume u v :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable u v
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_mul (by nlinarith [mul_pos h1c hhp] : -(1 - c) * hp ≠ 0),
    intervalIntegral_exp_mul (by linarith [add_pos hhp (mul_pos hc0 hhm)] : -(hp + c * hm) ≠ 0)]
  have hc1' : lp * (hp * wp) / ((1 - c) * hp) = lp * wp / (1 - c) := by
    field_simp [hhp.ne', h1c.ne']
  have hc2' : lm * (hp * wp) / (hp + c * hm) = wm * wp := by
    dsimp [lm, wp, wm]; field_simp [hsum.ne', (by positivity : hp + c * hm ≠ 0)]
  have hne1 : (1 - c) * hp ≠ 0 := by positivity
  have hne2 : hp + c * hm ≠ 0 := by positivity
  calc lp * (hp * wp) * Real.exp (-c * hp * b') *
          ((Real.exp (-(1 - c) * hp * v) - Real.exp (-(1 - c) * hp * u)) / (-(1 - c) * hp)) +
        lm * (hp * wp) * Real.exp (c * hm * a') *
          ((Real.exp (-(hp + c * hm) * v) - Real.exp (-(hp + c * hm) * u)) / -(hp + c * hm))
      = (lp * (hp * wp) / ((1 - c) * hp)) * Real.exp (-c * hp * b') *
          (Real.exp (-(1 - c) * hp * u) - Real.exp (-(1 - c) * hp * v)) +
        (lm * (hp * wp) / (hp + c * hm)) * Real.exp (c * hm * a') *
          (Real.exp (-(hp + c * hm) * u) - Real.exp (-(hp + c * hm) * v)) := by
            field_simp [hne1, hne2]; ring
    _ = _ := by rw [hc1', hc2']

private lemma asym_laplace_caseA {qm qp hm hp c : ℝ}
    (hqm : 0 < qm) (hqp : 0 < qp)
    (hhm : 0 < hm) (hhp : 0 < hp) (hc0 : 0 < c) (hc1 : c < 1)
    (hA1 : qm ≤ hp / (hm + hp)) (hA2 : qp ≤ hm / (hm + hp)) :
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let a' := asymQuantile hm hp qm
    let b' := asymQuantile hm hp (1 - qp)
    let D' := b' - a'
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
      (∫ x in a'..b', W' x * asymDensity hm hp x) +
      qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) ≤
      (qm + qp) ^ c / (1 - c) := by
  intro wp wm lp lm a' b' D' W'
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have hwp : 0 < wp := div_pos hhm hsum
  have hwm : 0 < wm := div_pos hhp hsum
  have hw_sum : wp + wm = 1 := by dsimp [wp, wm]; field_simp [hsum.ne']
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have ha'_eq : a' = Real.log (qm / wm) / hm := by
    unfold a' asymQuantile; dsimp only; rw [if_pos hA1]
  have hb'_eq : b' = -Real.log (qp / wp) / hp := by
    unfold b' asymQuantile; dsimp only
    by_cases h1 : 1 - qp ≤ wm
    · have heq : qp = wp := by linarith
      rw [if_pos h1, heq, div_self hwp.ne', Real.log_one]
      have : 1 - wp = wm := by linarith
      rw [this, div_self hwm.ne', Real.log_one]; simp
    · rw [if_neg h1, sub_sub_cancel]
  have ha'_le : a' ≤ 0 := by
    rw [ha'_eq]
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg hqm.le hwm.le) ((div_le_one hwm).mpr hA1)) hhm.le
  have hb'_ge : 0 ≤ b' := by
    rw [hb'_eq]
    exact div_nonneg (neg_nonneg.mpr
      (Real.log_nonpos (div_nonneg hqp.le hwp.le) ((div_le_one hwp).mpr hA2))) hhp.le
  have hea : Real.exp (hm * a') = qm / wm := by
    rw [ha'_eq, mul_div_cancel₀ _ hhm.ne', Real.exp_log (div_pos hqm hwm)]
  have heb : Real.exp (-hp * b') = qp / wp := by
    rw [hb'_eq, show -hp * (-Real.log (qp / wp) / hp) = Real.log (qp / wp) by field_simp [hhp.ne'],
      Real.exp_log (div_pos hqp hwp)]
  have heca : Real.exp (c * hm * a') = (qm / wm) ^ c := by
    rw [show c * hm * a' = (hm * a') * c by ring, Real.exp_mul, hea]
  have hecb : Real.exp (-c * hp * b') = (qp / wp) ^ c := by
    rw [show -c * hp * b' = (-hp * b') * c by ring, Real.exp_mul, heb]
  have hint_cont : Continuous (fun x => W' x * asymDensity hm hp x) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))).mul
      asymDensity_continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_cont.intervalIntegrable a' 0) (hint_cont.intervalIntegrable 0 b')]
  have hI1 : ∫ x in a'..0, W' x * asymDensity hm hp x =
      ∫ x in a'..0, W' x * ((hm * hp / (hm + hp)) * Real.exp (hm * x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha'_le] at hx
    unfold asymDensity; rw [if_pos hx.2]
  have hI2 : ∫ x in 0..b', W' x * asymDensity hm hp x =
      ∫ x in 0..b', W' x * ((hm * hp / (hm + hp)) * Real.exp (-hp * x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hb'_ge] at hx
    by_cases hx0 : x = 0
    · subst hx0; unfold asymDensity; simp
    · unfold asymDensity; rw [if_neg (not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hx0)))]
  rw [hI1, hI2, asym_integral_neg hhm hhp hc0 hc1 a' 0, asym_integral_pos hhm hhp hc0 hc1 0 b']
  have h_e1 : Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * a') =
      (qm / wm) * Real.exp (-c * hp * D') := by
    rw [← Real.exp_add, show -c * hp * b' + (hm + c * hp) * a' = hm * a' + (-c * hp * D') by dsimp [D']; ring,
      Real.exp_add, hea]
  have h_e2 : Real.exp (c * hm * a') * Real.exp ((1 - c) * hm * a') = qm / wm := by
    rw [← Real.exp_add, show c * hm * a' + (1 - c) * hm * a' = hm * a' by ring, hea]
  have h_e3 : Real.exp (-c * hp * b') * Real.exp (-(1 - c) * hp * b') = qp / wp := by
    rw [← Real.exp_add, show -c * hp * b' + -(1 - c) * hp * b' = -hp * b' by ring, heb]
  have h_e4 : Real.exp (c * hm * a') * Real.exp (-(hp + c * hm) * b') =
      (qp / wp) * Real.exp (-c * hm * D') := by
    rw [← Real.exp_add, show c * hm * a' + -(hp + c * hm) * b' = -hp * b' + (-c * hm * D') by dsimp [D']; ring,
      Real.exp_add, heb]
  have htot :
      qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
        (wp * wm * Real.exp (-c * hp * b') * (Real.exp ((hm + c * hp) * 0) - Real.exp ((hm + c * hp) * a')) +
          lm * wm / (1 - c) * Real.exp (c * hm * a') *
            (Real.exp ((1 - c) * hm * 0) - Real.exp ((1 - c) * hm * a')) +
        (lp * wp / (1 - c) * Real.exp (-c * hp * b') *
            (Real.exp (-(1 - c) * hp * 0) - Real.exp (-(1 - c) * hp * b')) +
          wm * wp * Real.exp (c * hm * a') *
            (Real.exp (-(hp + c * hm) * 0) - Real.exp (-(hp + c * hm) * b')))) +
        qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) =
      (qm ^ c * wm ^ (1 - c) + qp ^ c * wp ^ (1 - c)) / (1 - c) := by
    simp only [mul_zero, Real.exp_zero]
    have heq1 : wp * wm * Real.exp (-c * hp * b') * (1 - Real.exp ((hm + c * hp) * a')) =
        wp * wm * (qp / wp) ^ c - qm * wp * Real.exp (-c * hp * D') := by
      calc wp * wm * Real.exp (-c * hp * b') * (1 - Real.exp ((hm + c * hp) * a'))
          = wp * wm * Real.exp (-c * hp * b') -
              wp * wm * (Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * a')) := by ring
        _ = wp * wm * (qp / wp) ^ c - wp * wm * ((qm / wm) * Real.exp (-c * hp * D')) := by
              rw [h_e1, hecb]
        _ = _ := by field_simp [hwm.ne']
    have heq2 : lm * wm / (1 - c) * Real.exp (c * hm * a') * (1 - Real.exp ((1 - c) * hm * a')) =
        lm * wm / (1 - c) * (qm / wm) ^ c - qm * lm / (1 - c) := by
      calc lm * wm / (1 - c) * Real.exp (c * hm * a') * (1 - Real.exp ((1 - c) * hm * a'))
          = lm * wm / (1 - c) * Real.exp (c * hm * a') -
              lm * wm / (1 - c) * (Real.exp (c * hm * a') * Real.exp ((1 - c) * hm * a')) := by ring
        _ = lm * wm / (1 - c) * (qm / wm) ^ c - lm * wm / (1 - c) * (qm / wm) := by
              rw [h_e2, heca]
        _ = _ := by field_simp [hwm.ne', h1c.ne']
    have heq3 : lp * wp / (1 - c) * Real.exp (-c * hp * b') * (1 - Real.exp (-(1 - c) * hp * b')) =
        lp * wp / (1 - c) * (qp / wp) ^ c - qp * lp / (1 - c) := by
      calc lp * wp / (1 - c) * Real.exp (-c * hp * b') * (1 - Real.exp (-(1 - c) * hp * b'))
          = lp * wp / (1 - c) * Real.exp (-c * hp * b') -
              lp * wp / (1 - c) * (Real.exp (-c * hp * b') * Real.exp (-(1 - c) * hp * b')) := by ring
        _ = lp * wp / (1 - c) * (qp / wp) ^ c - lp * wp / (1 - c) * (qp / wp) := by
              rw [h_e3, hecb]
        _ = _ := by field_simp [hwp.ne', h1c.ne']
    have heq4 : wm * wp * Real.exp (c * hm * a') * (1 - Real.exp (-(hp + c * hm) * b')) =
        wm * wp * (qm / wm) ^ c - qp * wm * Real.exp (-c * hm * D') := by
      calc wm * wp * Real.exp (c * hm * a') * (1 - Real.exp (-(hp + c * hm) * b'))
          = wm * wp * Real.exp (c * hm * a') -
              wm * wp * (Real.exp (c * hm * a') * Real.exp (-(hp + c * hm) * b')) := by ring
        _ = wm * wp * (qm / wm) ^ c - wm * wp * ((qp / wp) * Real.exp (-c * hm * D')) := by
              rw [h_e4, heca]
        _ = _ := by field_simp [hwp.ne']
    rw [heq1, heq2, heq3, heq4]
    have hpow_m : wm * (qm / wm) ^ c = qm ^ c * wm ^ (1 - c) := by
      rw [Real.div_rpow hqm.le hwm.le, Real.rpow_sub hwm, Real.rpow_one]
      have hwc : wm ^ c ≠ 0 := (Real.rpow_pos_of_pos hwm c).ne'
      field_simp [hwc]
    have hpow_p : wp * (qp / wp) ^ c = qp ^ c * wp ^ (1 - c) := by
      rw [Real.div_rpow hqp.le hwp.le, Real.rpow_sub hwp, Real.rpow_one]
      have hwc : wp ^ c ≠ 0 := (Real.rpow_pos_of_pos hwp c).ne'
      field_simp [hwc]
    have hcm : lm / (1 - c) + wp = 1 / (1 - c) := by
      have hwm_eq : wm = 1 - wp := by linarith
      dsimp [lm]; rw [hwm_eq]; field_simp [h1c.ne']; ring
    have hcp : lp / (1 - c) + wm = 1 / (1 - c) := by
      have hwp_eq : wp = 1 - wm := by linarith
      dsimp [lp]; rw [hwp_eq]; field_simp [h1c.ne']; ring
    calc qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
          (wp * wm * (qp / wp) ^ c - qm * wp * Real.exp (-c * hp * D') +
            (lm * wm / (1 - c) * (qm / wm) ^ c - qm * lm / (1 - c)) +
          (lp * wp / (1 - c) * (qp / wp) ^ c - qp * lp / (1 - c) +
            (wm * wp * (qm / wm) ^ c - qp * wm * Real.exp (-c * hm * D')))) +
          qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D'))
        = (lm / (1 - c) + wp) * (wm * (qm / wm) ^ c) +
          (lp / (1 - c) + wm) * (wp * (qp / wp) ^ c) := by ring
      _ = (1 / (1 - c)) * (qm ^ c * wm ^ (1 - c)) + (1 / (1 - c)) * (qp ^ c * wp ^ (1 - c)) := by
          rw [hcm, hcp, hpow_m, hpow_p]
      _ = (qm ^ c * wm ^ (1 - c) + qp ^ c * wp ^ (1 - c)) / (1 - c) := by ring
  rw [htot]
  exact div_le_div_of_nonneg_right
    (weighted_holder_two hqm hqp hwm.le hwp.le (by linarith) hc0 hc1) h1c.le

private lemma asym_laplace_caseB {qm qp hm hp c : ℝ}
    (hqm : 0 < qm) (hqp : 0 < qp) (hqsum : qm + qp < 1)
    (hhm : 0 < hm) (hhp : 0 < hp) (hc0 : 0 < c) (hc1 : c < 1)
    (hA1 : qm ≤ hp / (hm + hp)) (hA2 : hm / (hm + hp) < qp) :
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let a' := asymQuantile hm hp qm
    let b' := asymQuantile hm hp (1 - qp)
    let D' := b' - a'
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
      (∫ x in a'..b', W' x * asymDensity hm hp x) +
      qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) ≤
      (qm + qp) ^ c / (1 - c) := by
  intro wp wm lp lm a' b' D' W'
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have hwm : 0 < wm := div_pos hhp hsum
  have hw_sum : wp + wm = 1 := by dsimp [wp, wm]; field_simp [hsum.ne']
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h1qp : 0 < 1 - qp := by linarith
  have h_qm_lt : qm < 1 - qp := by linarith
  have h1qp_le : 1 - qp ≤ wm := by linarith
  have ha'_eq : a' = Real.log (qm / wm) / hm := by
    unfold a' asymQuantile; dsimp only; rw [if_pos hA1]
  have hb'_eq : b' = Real.log ((1 - qp) / wm) / hm := by
    unfold b' asymQuantile; dsimp only; rw [if_pos h1qp_le]
  have ha'_le : a' ≤ b' := by
    rw [ha'_eq, hb'_eq]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hqm hwm) (div_le_div_of_nonneg_right h_qm_lt.le hwm.le)) hhm.le
  have hb'_le : b' ≤ 0 := by
    rw [hb'_eq]
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg h1qp.le hwm.le) ((div_le_one hwm).mpr h1qp_le)) hhm.le
  have hI : ∫ x in a'..b', W' x * asymDensity hm hp x =
      ∫ x in a'..b', W' x * ((hm * hp / (hm + hp)) * Real.exp (hm * x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha'_le] at hx
    unfold asymDensity; rw [if_pos (hx.2.trans hb'_le)]
  rw [hI, asym_integral_neg hhm hhp hc0 hc1 a' b']
  have hea : Real.exp (hm * a') = qm / wm := by
    rw [ha'_eq, mul_div_cancel₀ _ hhm.ne', Real.exp_log (div_pos hqm hwm)]
  have heb : Real.exp (hm * b') = (1 - qp) / wm := by
    rw [hb'_eq, mul_div_cancel₀ _ hhm.ne', Real.exp_log (div_pos h1qp hwm)]
  have heD : Real.exp (-c * hm * D') = (qm / (1 - qp)) ^ c := by
    have h1 : Real.exp (-hm * D') = qm / (1 - qp) := by
      rw [show -hm * D' = hm * a' - hm * b' by dsimp [D']; ring, Real.exp_sub, hea, heb]
      field_simp [hwm.ne', h1qp.ne']
    rw [show -c * hm * D' = (-hm * D') * c by ring, Real.exp_mul, h1]
  have he_ab1 : Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * b') = (1 - qp) / wm := by
    rw [← Real.exp_add, show -c * hp * b' + (hm + c * hp) * b' = hm * b' by ring, heb]
  have he_ab2 : Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * a') =
      (qm / wm) * Real.exp (-c * hp * D') := by
    rw [← Real.exp_add, show -c * hp * b' + (hm + c * hp) * a' = hm * a' + (-c * hp * D') by dsimp [D']; ring,
      Real.exp_add, hea]
  have he_ab3 : Real.exp (c * hm * a') * Real.exp ((1 - c) * hm * b') =
      ((1 - qp) / wm) * (qm / (1 - qp)) ^ c := by
    rw [← Real.exp_add, show c * hm * a' + (1 - c) * hm * b' = hm * b' + (-c * hm * D') by dsimp [D']; ring,
      Real.exp_add, heb, heD]
  have he_ab4 : Real.exp (c * hm * a') * Real.exp ((1 - c) * hm * a') = qm / wm := by
    rw [← Real.exp_add, show c * hm * a' + (1 - c) * hm * a' = hm * a' by ring, hea]
  set t := (qm / (1 - qp)) ^ c
  have ht_lt1 : t < 1 := Real.rpow_lt_one (div_nonneg hqm.le h1qp.le) ((div_lt_one h1qp).mpr h_qm_lt) hc0
  have htot :
      qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
        (wp * wm * Real.exp (-c * hp * b') *
          (Real.exp ((hm + c * hp) * b') - Real.exp ((hm + c * hp) * a')) +
        lm * wm / (1 - c) * Real.exp (c * hm * a') *
          (Real.exp ((1 - c) * hm * b') - Real.exp ((1 - c) * hm * a'))) +
        qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) =
      (c * qp + (1 - c) * wp + t * (c * (1 - qp) + (1 - c) * wm)) / (1 - c) := by
    have h1 : wp * wm * Real.exp (-c * hp * b') *
        (Real.exp ((hm + c * hp) * b') - Real.exp ((hm + c * hp) * a')) =
        wp * (1 - qp) - qm * wp * Real.exp (-c * hp * D') := by
      calc wp * wm * Real.exp (-c * hp * b') *
              (Real.exp ((hm + c * hp) * b') - Real.exp ((hm + c * hp) * a'))
          = wp * wm * (Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * b')) -
              wp * wm * (Real.exp (-c * hp * b') * Real.exp ((hm + c * hp) * a')) := by ring
        _ = wp * wm * ((1 - qp) / wm) - wp * wm * ((qm / wm) * Real.exp (-c * hp * D')) := by
              rw [he_ab1, he_ab2]
        _ = _ := by field_simp [hwm.ne']
    have h2 : lm * wm / (1 - c) * Real.exp (c * hm * a') *
        (Real.exp ((1 - c) * hm * b') - Real.exp ((1 - c) * hm * a')) =
        lm / (1 - c) * (1 - qp) * t - qm * lm / (1 - c) := by
      calc lm * wm / (1 - c) * Real.exp (c * hm * a') *
              (Real.exp ((1 - c) * hm * b') - Real.exp ((1 - c) * hm * a'))
          = lm * wm / (1 - c) * (Real.exp (c * hm * a') * Real.exp ((1 - c) * hm * b')) -
              lm * wm / (1 - c) * (Real.exp (c * hm * a') * Real.exp ((1 - c) * hm * a')) := by ring
        _ = lm * wm / (1 - c) * (((1 - qp) / wm) * t) - lm * wm / (1 - c) * (qm / wm) := by
              rw [he_ab3, he_ab4]
        _ = _ := by field_simp [hwm.ne', h1c.ne']
    rw [h1, h2, heD]
    have hwm_eq : wm = 1 - wp := by linarith
    have hlp_eq : lp = wp + c * (1 - wp) := by dsimp [lp]; rw [hwm_eq]
    have hlm_eq : lm = (1 - wp) + c * wp := by dsimp [lm]; rw [hwm_eq]
    rw [hlp_eq, hlm_eq, hwm_eq]
    field_simp [h1c.ne']
    ring
  rw [htot]
  apply div_le_div_of_nonneg_right _ h1c.le
  have hmono : c * qp + (1 - c) * wp + t * (c * (1 - qp) + (1 - c) * wm) ≤
      qp + t * (1 - qp) := by
    have hwm_eq : wm = 1 - wp := by linarith
    rw [hwm_eq]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
    nlinarith [mul_pos h1c h1mt]
  refine hmono.trans ?_
  have ht_eq : t * (1 - qp) = qm ^ c * (1 - qp) ^ (1 - c) := by
    dsimp [t]
    rw [Real.div_rpow hqm.le h1qp.le, Real.rpow_sub h1qp, Real.rpow_one]
    have hne : (1 - qp) ^ c ≠ 0 := (Real.rpow_pos_of_pos h1qp c).ne'
    field_simp [hne]
  have hqp_eq : qp = qp ^ c * qp ^ (1 - c) := by
    rw [← Real.rpow_add hqp]; simp
  rw [ht_eq]
  calc qp + qm ^ c * (1 - qp) ^ (1 - c)
      = qm ^ c * (1 - qp) ^ (1 - c) + qp ^ c * qp ^ (1 - c) := by rw [← hqp_eq]; ring
    _ ≤ (qm + qp) ^ c :=
        weighted_holder_two hqm hqp h1qp.le hqp.le (by ring) hc0 hc1

private lemma asym_laplace_caseC {qm qp hm hp c : ℝ}
    (hqm : 0 < qm) (hqp : 0 < qp) (hqsum : qm + qp < 1)
    (hhm : 0 < hm) (hhp : 0 < hp) (hc0 : 0 < c) (hc1 : c < 1)
    (hA1 : hp / (hm + hp) < qm) :
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let a' := asymQuantile hm hp qm
    let b' := asymQuantile hm hp (1 - qp)
    let D' := b' - a'
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
      (∫ x in a'..b', W' x * asymDensity hm hp x) +
      qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) ≤
      (qm + qp) ^ c / (1 - c) := by
  intro wp wm lp lm a' b' D' W'
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have hwp : 0 < wp := div_pos hhm hsum
  have hw_sum : wp + wm = 1 := by dsimp [wp, wm]; field_simp [hsum.ne']
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h_qm_lt : qm < 1 - qp := by linarith
  have h1qp_gt : wm < 1 - qp := lt_trans hA1 h_qm_lt
  have ha'_eq : a' = -Real.log ((1 - qm) / wp) / hp := by
    unfold a' asymQuantile; dsimp only; rw [if_neg (not_le.mpr hA1)]
  have hb'_eq : b' = -Real.log (qp / wp) / hp := by
    unfold b' asymQuantile; dsimp only; rw [if_neg (not_le.mpr h1qp_gt), sub_sub_cancel]
  have h1qm : 0 < 1 - qm := by linarith
  have h1qm_lt : 1 - qm < wp := by linarith
  have ha'_ge : 0 ≤ a' := by
    rw [ha'_eq]
    exact div_nonneg (neg_nonneg.mpr
      (Real.log_nonpos (div_nonneg h1qm.le hwp.le) ((div_le_one hwp).mpr h1qm_lt.le))) hhp.le
  have ha'_le : a' ≤ b' := by
    rw [ha'_eq, hb'_eq]
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hhp.le
    exact Real.log_le_log (div_pos hqp hwp) (div_le_div_of_nonneg_right (by linarith) hwp.le)
  have hI : ∫ x in a'..b', W' x * asymDensity hm hp x =
      ∫ x in a'..b', W' x * ((hm * hp / (hm + hp)) * Real.exp (-hp * x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha'_le] at hx
    by_cases hx0 : x = 0
    · subst hx0; unfold asymDensity; simp
    · unfold asymDensity; rw [if_neg (not_le.mpr (lt_of_le_of_ne (ha'_ge.trans hx.1) (Ne.symm hx0)))]
  rw [hI, asym_integral_pos hhm hhp hc0 hc1 a' b']
  have hea : Real.exp (-hp * a') = (1 - qm) / wp := by
    rw [ha'_eq, show -hp * (-Real.log ((1 - qm) / wp) / hp) = Real.log ((1 - qm) / wp) by field_simp [hhp.ne'],
      Real.exp_log (div_pos h1qm hwp)]
  have heb : Real.exp (-hp * b') = qp / wp := by
    rw [hb'_eq, show -hp * (-Real.log (qp / wp) / hp) = Real.log (qp / wp) by field_simp [hhp.ne'],
      Real.exp_log (div_pos hqp hwp)]
  have heD : Real.exp (-c * hp * D') = (qp / (1 - qm)) ^ c := by
    have h1 : Real.exp (-hp * D') = qp / (1 - qm) := by
      rw [show -hp * D' = -hp * b' - (-hp * a') by dsimp [D']; ring, Real.exp_sub, heb, hea]
      field_simp [hwp.ne', h1qm.ne']
    rw [show -c * hp * D' = (-hp * D') * c by ring, Real.exp_mul, h1]
  have he_ab1 : Real.exp (-c * hp * b') * Real.exp (-(1 - c) * hp * a') =
      ((1 - qm) / wp) * (qp / (1 - qm)) ^ c := by
    rw [← Real.exp_add, show -c * hp * b' + -(1 - c) * hp * a' = -hp * a' + (-c * hp * D') by dsimp [D']; ring,
      Real.exp_add, hea, heD]
  have he_ab2 : Real.exp (-c * hp * b') * Real.exp (-(1 - c) * hp * b') = qp / wp := by
    rw [← Real.exp_add, show -c * hp * b' + -(1 - c) * hp * b' = -hp * b' by ring, heb]
  have he_ab3 : Real.exp (c * hm * a') * Real.exp (-(hp + c * hm) * a') = (1 - qm) / wp := by
    rw [← Real.exp_add, show c * hm * a' + -(hp + c * hm) * a' = -hp * a' by ring, hea]
  have he_ab4 : Real.exp (c * hm * a') * Real.exp (-(hp + c * hm) * b') =
      (qp / wp) * Real.exp (-c * hm * D') := by
    rw [← Real.exp_add, show c * hm * a' + -(hp + c * hm) * b' = -hp * b' + (-c * hm * D') by dsimp [D']; ring,
      Real.exp_add, heb]
  set t := (qp / (1 - qm)) ^ c
  have ht_lt1 : t < 1 := Real.rpow_lt_one (div_nonneg hqp.le h1qm.le) ((div_lt_one h1qm).mpr (by linarith)) hc0
  have htot :
      qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
        (lp * wp / (1 - c) * Real.exp (-c * hp * b') *
          (Real.exp (-(1 - c) * hp * a') - Real.exp (-(1 - c) * hp * b')) +
        wm * wp * Real.exp (c * hm * a') *
          (Real.exp (-(hp + c * hm) * a') - Real.exp (-(hp + c * hm) * b'))) +
        qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) =
      (c * qm + (1 - c) * wm + t * (c * (1 - qm) + (1 - c) * wp)) / (1 - c) := by
    have h1 : lp * wp / (1 - c) * Real.exp (-c * hp * b') *
        (Real.exp (-(1 - c) * hp * a') - Real.exp (-(1 - c) * hp * b')) =
        lp / (1 - c) * (1 - qm) * t - qp * lp / (1 - c) := by
      calc lp * wp / (1 - c) * Real.exp (-c * hp * b') *
              (Real.exp (-(1 - c) * hp * a') - Real.exp (-(1 - c) * hp * b'))
          = lp * wp / (1 - c) * (Real.exp (-c * hp * b') * Real.exp (-(1 - c) * hp * a')) -
              lp * wp / (1 - c) * (Real.exp (-c * hp * b') * Real.exp (-(1 - c) * hp * b')) := by ring
        _ = lp * wp / (1 - c) * (((1 - qm) / wp) * t) - lp * wp / (1 - c) * (qp / wp) := by
              rw [he_ab1, he_ab2]
        _ = _ := by field_simp [hwp.ne', h1c.ne']
    have h2 : wm * wp * Real.exp (c * hm * a') *
        (Real.exp (-(hp + c * hm) * a') - Real.exp (-(hp + c * hm) * b')) =
        wm * (1 - qm) - qp * wm * Real.exp (-c * hm * D') := by
      calc wm * wp * Real.exp (c * hm * a') *
              (Real.exp (-(hp + c * hm) * a') - Real.exp (-(hp + c * hm) * b'))
          = wm * wp * (Real.exp (c * hm * a') * Real.exp (-(hp + c * hm) * a')) -
              wm * wp * (Real.exp (c * hm * a') * Real.exp (-(hp + c * hm) * b')) := by ring
        _ = wm * wp * ((1 - qm) / wp) - wm * wp * ((qp / wp) * Real.exp (-c * hm * D')) := by
              rw [he_ab3, he_ab4]
        _ = _ := by field_simp [hwp.ne']
    rw [h1, h2, heD]
    have hwp_eq : wp = 1 - wm := by linarith
    have hlp_eq : lp = (1 - wm) + c * wm := by dsimp [lp]; rw [hwp_eq]
    have hlm_eq : lm = wm + c * (1 - wm) := by dsimp [lm]; rw [hwp_eq]
    rw [hlp_eq, hlm_eq, hwp_eq]
    field_simp [h1c.ne']
    ring
  rw [htot]
  apply div_le_div_of_nonneg_right _ h1c.le
  have hmono : c * qm + (1 - c) * wm + t * (c * (1 - qm) + (1 - c) * wp) ≤
      qm + t * (1 - qm) := by
    have hwp_eq : wp = 1 - wm := by linarith
    rw [hwp_eq]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
    nlinarith [mul_pos h1c h1mt]
  refine hmono.trans ?_
  have ht_eq : t * (1 - qm) = qp ^ c * (1 - qm) ^ (1 - c) := by
    dsimp [t]
    rw [Real.div_rpow hqp.le h1qm.le, Real.rpow_sub h1qm, Real.rpow_one]
    have hne : (1 - qm) ^ c ≠ 0 := (Real.rpow_pos_of_pos h1qm c).ne'
    field_simp [hne]
  have hqm_eq : qm = qm ^ c * qm ^ (1 - c) := by
    rw [← Real.rpow_add hqm]; simp
  rw [ht_eq]
  calc qm + qp ^ c * (1 - qm) ^ (1 - c)
      = qm ^ c * qm ^ (1 - c) + qp ^ c * (1 - qm) ^ (1 - c) := by rw [← hqm_eq]
    _ ≤ (qm + qp) ^ c :=
        weighted_holder_two hqm hqp hqm.le h1qm.le (by ring) hc0 hc1

private lemma asym_laplace_algebraic_bound {qm qp hm hp c : ℝ}
    (hqm : 0 < qm) (hqp : 0 < qp) (hqsum : qm + qp < 1)
    (hhm : 0 < hm) (hhp : 0 < hp) (hc0 : 0 < c) (hc1 : c < 1) :
    let wp := hm / (hm + hp)
    let wm := hp / (hm + hp)
    let lp := wp + c * wm
    let lm := wm + c * wp
    let a' := asymQuantile hm hp qm
    let b' := asymQuantile hm hp (1 - qp)
    let D' := b' - a'
    let W' := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
    qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
      (∫ x in a'..b', W' x * asymDensity hm hp x) +
      qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) ≤
      (qm + qp) ^ c / (1 - c) := by
  by_cases hA1 : qm ≤ hp / (hm + hp)
  · by_cases hA2 : qp ≤ hm / (hm + hp)
    · exact asym_laplace_caseA hqm hqp hhm hhp hc0 hc1 hA1 hA2
    · exact asym_laplace_caseB hqm hqp hqsum hhm hhp hc0 hc1 hA1 (not_le.mp hA2)
  · exact asym_laplace_caseC hqm hqp hqsum hhm hhp hc0 hc1 (not_le.mp hA1)

/-! ### Section 7: Key two-point inequality and Laplace phi formula -/

private lemma phi_eq_zero_of_cdf_eq_one {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {b : ℝ} (hb : cdf f b = 1) : phi f b = 0 := by
  have hzero_right : ∫⁻ y in Ioi b, ENNReal.ofReal (f y) = 0 := by
    have hint := (lc_integrable hf).integrableOn (s := Ioi b)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf.2.1),
      integral_Ioi_eq_one_sub_cdf hf b, hb, sub_self, ENNReal.ofReal_zero]
  have hae_zero : ∀ᵐ y ∂(volume.restrict (Ioi b)), f y = 0 := by
    have h := (lintegral_eq_zero_iff hf.1.ennreal_ofReal).mp hzero_right
    filter_upwards [h] with y hy
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (hf.2.1 y)
  have hle_eps : ∀ ε > 0, phi f b ≤ ENNReal.ofReal (cdf f b - cdf f (b - ε)) := by
    intro ε hε
    have hfor_c : ∀ c > 0, phi f b ≤
        ENNReal.ofReal (Real.exp (-c * ε)) + ENNReal.ofReal (cdf f b - cdf f (b - ε)) := by
      intro c hc
      refine (iInf_le _ c).trans ?_
      have hunion1 : Iic b ∪ Ioi b = univ := Iic_union_Ioi
      have hunion2 : Iic (b - ε) ∪ Ioc (b - ε) b = Iic b := Iic_union_Ioc_eq_Iic (by linarith)
      rw [← setLIntegral_univ, ← hunion1,
        lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
      have hIoi0 : ∫⁻ y in Ioi b, ENNReal.ofReal (Real.exp (c * (y - b)) * f y) = 0 := by
        have hm : Measurable (fun y => ENNReal.ofReal (Real.exp (c * (y - b)) * f y)) :=
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_id.sub measurable_const))).mul hf.1).ennreal_ofReal
        rw [lintegral_eq_zero_iff hm]
        filter_upwards [hae_zero] with y hy
        simp [hy]
      rw [hIoi0, add_zero, ← hunion2,
        lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
      refine add_le_add ?_ ?_
      · calc ∫⁻ y in Iic (b - ε), ENNReal.ofReal (Real.exp (c * (y - b)) * f y)
            ≤ ∫⁻ y in Iic (b - ε), ENNReal.ofReal (Real.exp (-c * ε)) * ENNReal.ofReal (f y) := by
              refine setLIntegral_mono' measurableSet_Iic fun y hy => ?_
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf.2.1 y))
              have : y - b ≤ -ε := by linarith [hy.out]
              nlinarith
          _ = ENNReal.ofReal (Real.exp (-c * ε)) * ∫⁻ y in Iic (b - ε), ENNReal.ofReal (f y) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (Real.exp (-c * ε)) * 1 := by
              gcongr; exact hf.2.2.2 ▸ setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (Real.exp (-c * ε)) := mul_one _
      · calc ∫⁻ y in Ioc (b - ε) b, ENNReal.ofReal (Real.exp (c * (y - b)) * f y)
            ≤ ∫⁻ y in Ioc (b - ε) b, ENNReal.ofReal (f y) := by
              refine setLIntegral_mono' measurableSet_Ioc fun y hy => ENNReal.ofReal_le_ofReal ?_
              have : Real.exp (c * (y - b)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hy.2))
              nlinarith [hf.2.1 y]
          _ = ENNReal.ofReal (cdf f b - cdf f (b - ε)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal (lc_integrable hf).integrableOn
                (Eventually.of_forall hf.2.1),
                ← intervalIntegral.integral_of_le (by linarith : b - ε ≤ b),
                intervalIntegral_eq_cdf_sub hf (by linarith)]
    have htend : Tendsto (fun c : ℝ =>
        ENNReal.ofReal (Real.exp (-c * ε)) + ENNReal.ofReal (cdf f b - cdf f (b - ε)))
        atTop (𝓝 (0 + ENNReal.ofReal (cdf f b - cdf f (b - ε)))) := by
      have h1 : Tendsto (fun c : ℝ => -c * ε) atTop atBot := by
        simpa [mul_comm] using Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) tendsto_id
      have h2 : Tendsto (fun c : ℝ => Real.exp (-c * ε)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      have h3 : Tendsto (fun c : ℝ => ENNReal.ofReal (Real.exp (-c * ε))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h2
      exact h3.add tendsto_const_nhds
    rw [zero_add] at htend
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun c hc => hfor_c c (by linarith)⟩)
  have htend0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (cdf f b - cdf f (b - ε))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ => cdf f b - cdf f (b - ε)) :=
      continuous_const.sub ((continuous_cdf hf).comp (continuous_const.sub continuous_id))
    have h0 : Tendsto (fun ε : ℝ => cdf f b - cdf f (b - ε)) (𝓝[>] 0) (𝓝 0) := by
      have := hcont.tendsto 0
      simp only [sub_zero, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  exact le_antisymm (ge_of_tendsto htend0 (eventually_nhdsWithin_of_forall fun ε hε => hle_eps ε hε))
    bot_le

private lemma phi_neg_eq {f : ℝ → ℝ} (x : ℝ) :
    phi (fun t => f (-t)) (-x) = phi f x := by
  unfold phi
  refine le_antisymm ?_ ?_
  · refine le_iInf fun c => (iInf_le _ (-c)).trans ?_
    rw [← lintegral_neg_eq_self]
    refine le_of_eq (lintegral_congr fun y => ?_)
    dsimp only
    rw [neg_neg]
    congr 3; ring
  · refine le_iInf fun c => (iInf_le _ (-c)).trans ?_
    rw [← lintegral_neg_eq_self]
    refine le_of_eq (lintegral_congr fun y => ?_)
    dsimp only
    congr 3; ring

private lemma phi_eq_zero_of_cdf_eq_zero {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a : ℝ} (ha : cdf f a = 0) : phi f a = 0 := by
  rw [← phi_neg_eq]
  apply phi_eq_zero_of_cdf_eq_one (lc_neg hf)
  rw [cdf_neg hf a, ha, sub_zero]

private lemma two_point_bound_for_c {f : ℝ → ℝ} (hf : IsLogConcaveDensity f)
    {a b c : ℝ} (hab : a < b) (hc0 : 0 < c) (hc1 : c < 1) :
    min (phi f a) (phi f b) ≤
      ENNReal.ofReal ((1 - (cdf f b - cdf f a)) ^ c / (1 - c ^ 2)) := by
  by_cases hqa : cdf f a = 0
  · rw [phi_eq_zero_of_cdf_eq_zero hf hqa, zero_min]; exact bot_le
  by_cases hqb : cdf f b = 1
  · rw [phi_eq_zero_of_cdf_eq_one hf hqb, min_zero]; exact bot_le
  have hqa_pos : 0 < cdf f a := lt_of_le_of_ne (cdf_nonneg hf a) (Ne.symm hqa)
  have hqb_lt : cdf f b < 1 := lt_of_le_of_ne (cdf_le_one hf b) hqb
  set qm := cdf f a
  set qp := 1 - cdf f b
  have hqp_pos : 0 < qp := sub_pos.mpr hqb_lt
  obtain ⟨x₁, hx₁a, hfx₁⟩ := exists_pos_lt_of_cdf_pos hf hqa_pos
  obtain ⟨x₂, hx₂b, hfx₂⟩ := exists_pos_gt_of_cdf_lt_one hf hqb_lt
  have hfa : 0 < f a := pos_on_Ioo_of_lc hf hfx₁ hfx₂ ⟨hx₁a, hab.trans hx₂b⟩
  have hfb : 0 < f b := pos_on_Ioo_of_lc hf hfx₁ hfx₂ ⟨hx₁a.trans hab, hx₂b⟩
  have hqsum_lt : qm + qp < 1 := by
    have hpos_mid : 0 < ∫ y in a..b, f y := by
      have hcont := (continuousOn_Ioo_of_lc hf hfx₁ hfx₂).mono
        (fun y hy => ⟨lt_of_lt_of_le hx₁a hy.1, lt_of_le_of_lt hy.2 hx₂b⟩ : Icc a b ⊆ Ioo x₁ x₂)
      exact intervalIntegral.integral_pos hab hcont
        (fun y hy => (pos_on_Ioo_of_lc hf hfx₁ hfx₂ ⟨hx₁a.trans hy.1, lt_of_le_of_lt hy.2 hx₂b⟩).le)
        ⟨a, ⟨le_rfl, hab.le⟩, hfa⟩
    rw [intervalIntegral_eq_cdf_sub hf hab.le] at hpos_mid
    dsimp [qm, qp]; linarith
  set hm := f a / qm
  set hp := f b / qp
  have hhm : 0 < hm := div_pos hfa hqa_pos
  have hhp : 0 < hp := div_pos hfb hqp_pos
  set wp := hm / (hm + hp)
  set wm := hp / (hm + hp)
  set lp := wp + c * wm
  set lm := wm + c * wp
  have hsum : 0 < hm + hp := add_pos hhm hhp
  have hwp : 0 < wp := div_pos hhm hsum
  have hwm : 0 < wm := div_pos hhp hsum
  have hw_sum : wp + wm = 1 := by dsimp [wp, wm]; field_simp [hsum.ne']
  have hlp : 0 < lp := by positivity
  have hlm : 0 < lm := by positivity
  have hlam_sum : lp + lm = 1 + c := by dsimp [lp, lm]; nlinarith [hw_sum]
  set D := b - a
  have hD : 0 ≤ D := sub_nonneg.mpr hab.le
  let W : ℝ → ℝ := fun y => lp * Real.exp (c * hp * (y - b)) + lm * Real.exp (-c * hm * (y - a))
  -- Lower bound: (1 + c) * min(phi a, phi b) ≤ ∫⁻ W * f
  have hlower : ENNReal.ofReal (1 + c) * min (phi f a) (phi f b) ≤
      ∫⁻ y, ENNReal.ofReal (W y * f y) := by
    rw [← hlam_sum, ENNReal.ofReal_add hlp.le hlm.le, add_mul]
    have hsplit : ∫⁻ y, ENNReal.ofReal (W y * f y) =
        ENNReal.ofReal lp * (∫⁻ y, ENNReal.ofReal (Real.exp ((c * hp) * (y - b)) * f y)) +
        ENNReal.ofReal lm * (∫⁻ y, ENNReal.ofReal (Real.exp ((-c * hm) * (y - a)) * f y)) := by
      have hm1 : Measurable (fun y =>
          ENNReal.ofReal lp * ENNReal.ofReal (Real.exp ((c * hp) * (y - b)) * f y)) :=
        measurable_const.mul ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.sub measurable_const))).mul hf.1).ennreal_ofReal
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_left hm1]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul hlp.le, ← ENNReal.ofReal_mul hlm.le,
        ← ENNReal.ofReal_add (mul_nonneg hlp.le (mul_nonneg (Real.exp_pos _).le (hf.2.1 y)))
          (mul_nonneg hlm.le (mul_nonneg (Real.exp_pos _).le (hf.2.1 y)))]
      congr 1; dsimp [W]; ring
    rw [hsplit]
    refine add_le_add ?_ ?_
    · gcongr; exact (min_le_right _ _).trans (iInf_le _ (c * hp))
    · gcongr; exact (min_le_left _ _).trans (iInf_le _ (-c * hm))
  -- Upper bound: split ∫⁻ W * f into Iic a, Ioc a b, Ioi b
  have hsplit3 : ∫⁻ y, ENNReal.ofReal (W y * f y) =
      (∫⁻ y in Iic a, ENNReal.ofReal (W y * f y)) +
      (∫⁻ y in Ioc a b, ENNReal.ofReal (W y * f y)) +
      (∫⁻ y in Ioi b, ENNReal.ofReal (W y * f y)) := by
    rw [← setLIntegral_univ, ← Iic_union_Ioi (a := b),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
      ← Iic_union_Ioc_eq_Iic hab.le,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
  have hL : ∫⁻ y in Iic a, ENNReal.ofReal (W y * f y) ≤
      ENNReal.ofReal (qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D))) := by
    have h := tail_bound_left hf hqa_pos hfa hhp hD hc0 hc1
    refine (le_of_eq ?_).trans h
    refine setLIntegral_congr_fun measurableSet_Iic fun y _ => ?_
    congr 1; congr 1
    dsimp [W, D, hm, qm, wp, wm, lp, lm]
    have : Real.exp (c * hp * (y - b)) = Real.exp (-c * hp * (b - a)) * Real.exp (c * hp * (y - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hR : ∫⁻ y in Ioi b, ENNReal.ofReal (W y * f y) ≤
      ENNReal.ofReal (qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D))) := by
    have h := tail_bound_right hf hqp_pos hfb hhm hD hc0 hc1
    refine (le_of_eq ?_).trans h
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    congr 1; congr 1
    dsimp [W, D, hp, qp, wp, wm, lp, lm]
    have : Real.exp (-c * hm * (y - a)) = Real.exp (-c * hm * (b - a)) * Real.exp (-c * hm * (y - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have ⟨hD_le, hM⟩ := middle_comparison hf hab hqa_pos hqb_lt hc0
  set a' := asymQuantile hm hp qm
  set b' := asymQuantile hm hp (1 - qp)
  set D' := b' - a'
  let W' : ℝ → ℝ := fun x => lp * Real.exp (c * hp * (x - b')) + lm * Real.exp (-c * hm * (x - a'))
  have hupper : ∫⁻ y, ENNReal.ofReal (W y * f y) ≤ ENNReal.ofReal ((qm + qp) ^ c / (1 - c)) := by
    rw [hsplit3]
    have hL' : qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D)) ≤
        qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) := by
      have hexp : Real.exp (-c * hp * D) ≤ Real.exp (-c * hp * D') :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos hc0 hhp])
      gcongr
    have hR' : qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D)) ≤
        qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D')) := by
      have hexp : Real.exp (-c * hm * D) ≤ Real.exp (-c * hm * D') :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos hc0 hhm])
      gcongr
    have hM_nn : 0 ≤ ∫ x in a'..b', W' x * asymDensity hm hp x := by
      have ha'b' : a' ≤ b' := by
        by_contra hlt
        push Not at hlt
        have hpos_int : 0 < ∫ x in b'..a', W' x * asymDensity hm hp x := by
          have hcont : Continuous (fun x => W' x * asymDensity hm hp x) :=
            ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).add
              (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))).mul
              asymDensity_continuous
          have hd_pos : ∀ x, 0 < asymDensity hm hp x := by
            intro x; unfold asymDensity; split_ifs <;> positivity
          exact intervalIntegral.integral_pos hlt hcont.continuousOn
            (fun x _ => mul_nonneg (by dsimp [W']; positivity) (hd_pos x).le)
            ⟨b', ⟨le_rfl, hlt.le⟩, mul_pos (by dsimp [W']; positivity) (hd_pos b')⟩
        have hneg_int : ∫ x in a'..b', W' x * asymDensity hm hp x < 0 := by
          rw [intervalIntegral.integral_symm]; linarith
        have h0 : ENNReal.ofReal (∫ x in a'..b', W' x * asymDensity hm hp x) = 0 :=
          ENNReal.ofReal_eq_zero.mpr hneg_int.le
        rw [h0] at hM
        have hpos_mid : 0 < ∫⁻ y in Ioc a b, ENNReal.ofReal (W y * f y) := by
          have hW_pos : ∀ y, 0 < W y := fun y => by dsimp [W]; positivity
          have hint_Wf : IntegrableOn (fun y => W y * f y) (Ioc a b) := by
            have hW_cont : Continuous W :=
              (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).add
                (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
            have hf_cont : ContinuousOn f (Icc a b) :=
              (continuousOn_Ioo_of_lc hf hfx₁ hfx₂).mono (fun y hy => ⟨lt_of_lt_of_le hx₁a hy.1, lt_of_le_of_lt hy.2 hx₂b⟩)
            exact ((hW_cont.continuousOn.mul hf_cont).intervalIntegrable_of_Icc hab.le).1
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Wf
            (Eventually.of_forall fun y => mul_nonneg (hW_pos y).le (hf.2.1 y)),
            ENNReal.ofReal_pos, ← intervalIntegral.integral_of_le hab.le]
          have hW_cont : Continuous W :=
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).add
              (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
          have hf_cont : ContinuousOn f (Icc a b) :=
            (continuousOn_Ioo_of_lc hf hfx₁ hfx₂).mono (fun y hy => ⟨lt_of_lt_of_le hx₁a hy.1, lt_of_le_of_lt hy.2 hx₂b⟩)
          exact intervalIntegral.integral_pos hab (hW_cont.continuousOn.mul hf_cont)
            (fun y _ => mul_nonneg (hW_pos y).le (hf.2.1 y))
            ⟨a, ⟨le_rfl, hab.le⟩, mul_pos (hW_pos a) hfa⟩
        exact not_lt_of_ge hM hpos_mid
      rw [intervalIntegral.integral_of_le ha'b']
      refine setIntegral_nonneg measurableSet_Ioc fun x _ => ?_
      have hd_nn : 0 ≤ asymDensity hm hp x := by unfold asymDensity; split_ifs <;> positivity
      exact mul_nonneg (by dsimp [W']; positivity) hd_nn
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    calc (∫⁻ y in Iic a, ENNReal.ofReal (W y * f y)) +
          (∫⁻ y in Ioc a b, ENNReal.ofReal (W y * f y)) +
          (∫⁻ y in Ioi b, ENNReal.ofReal (W y * f y))
        ≤ ENNReal.ofReal (qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D'))) +
          ENNReal.ofReal (∫ x in a'..b', W' x * asymDensity hm hp x) +
          ENNReal.ofReal (qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D'))) :=
            add_le_add (add_le_add (hL.trans (ENNReal.ofReal_le_ofReal hL')) hM)
              (hR.trans (ENNReal.ofReal_le_ofReal hR'))
      _ = ENNReal.ofReal (qm * (lm / (1 - c) + wp * Real.exp (-c * hp * D')) +
            (∫ x in a'..b', W' x * asymDensity hm hp x) +
            qp * (lp / (1 - c) + wm * Real.exp (-c * hm * D'))) := by
            rw [← ENNReal.ofReal_add (by positivity) hM_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((qm + qp) ^ c / (1 - c)) :=
            ENNReal.ofReal_le_ofReal (asym_laplace_algebraic_bound hqa_pos hqp_pos hqsum_lt hhm hhp hc0 hc1)
  -- Divide by (1 + c)
  have hcomb := hlower.trans hupper
  have h1pc : 0 < 1 + c := by linarith
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hdiv : (1 - (cdf f b - cdf f a)) ^ c / (1 - c ^ 2) =
      ((qm + qp) ^ c / (1 - c)) / (1 + c) := by
    have hqeq : 1 - (cdf f b - cdf f a) = qm + qp := by dsimp [qm, qp]; ring
    have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith
    rw [hqeq]
    field_simp [h1c.ne', h1pc.ne', h1c2]
    ring
  rw [hdiv]
  have hmul_eq : ENNReal.ofReal ((qm + qp) ^ c / (1 - c)) =
      ENNReal.ofReal (1 + c) * ENNReal.ofReal (((qm + qp) ^ c / (1 - c)) / (1 + c)) := by
    rw [← ENNReal.ofReal_mul h1pc.le, mul_div_cancel₀ _ h1pc.ne']
  rw [hmul_eq] at hcomb
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h1pc).ne' ENNReal.ofReal_ne_top).mp hcomb

/-! ### Section 8: Standard Laplace calculations -/

private lemma laplace_is_lc : IsLogConcaveDensity laplace := by
  refine ⟨(Real.continuous_exp.comp continuous_abs.neg).div_const 2 |>.measurable,
    fun x => by unfold laplace; positivity, ?_, ?_⟩
  · intro x y t ht0 ht1
    unfold laplace
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    rw [Real.div_rpow (Real.exp_pos _).le zero_le_two,
      Real.div_rpow (Real.exp_pos _).le zero_le_two,
      ← Real.exp_mul, ← Real.exp_mul]
    have hden : (2 : ℝ) ^ (1 - t) * (2 : ℝ) ^ t = 2 := by
      rw [← Real.rpow_add zero_lt_two]; simp
    calc Real.exp (-|x| * (1 - t)) / 2 ^ (1 - t) * (Real.exp (-|y| * t) / 2 ^ t)
        = Real.exp (-|x| * (1 - t) + -|y| * t) / (2 ^ (1 - t) * 2 ^ t) := by
          rw [div_mul_div_comm, ← Real.exp_add]
      _ = Real.exp (-((1 - t) * |x| + t * |y|)) / 2 := by rw [hden]; congr 2; ring
      _ ≤ Real.exp (-|(1 - t) * x + t * y|) / 2 := by
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
          calc |(1 - t) * x + t * y| ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
            _ = (1 - t) * |x| + t * |y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
  · rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have hpos : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (laplace x) = ENNReal.ofReal (1 / 2) := by
      have heq : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (laplace x) =
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-1 * x)) := by
        intro x hx
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        unfold laplace; rw [abs_of_pos hx, show -x = -1 * x by ring]; congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi heq,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_ofReal_exp_neg_mul_Ioi zero_lt_one 0]
      simp
    have hneg : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (laplace x) = ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← lintegral_indicator measurableSet_Iio,
        ← lintegral_neg_eq_self]
      have heq : ∀ x, (Iio (0 : ℝ)).indicator (fun y => ENNReal.ofReal (laplace y)) (-x) =
          (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (laplace y)) x := by
        intro x; by_cases hx : 0 < x
        · have hnx : -x < 0 := by linarith
          simp [hx, hnx, laplace, abs_neg]
        · have hnx : ¬ (-x < 0) := by linarith
          simp [hx, hnx]
      simp_rw [heq]
      rw [lintegral_indicator measurableSet_Ioi]
      exact hpos
    rw [hneg, hpos, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma laplace_mgf_eq {c x : ℝ} (hc : |c| < 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) =
      ENNReal.ofReal (Real.exp (-c * x) / (1 - c ^ 2)) := by
  have hc1 : 0 < 1 - c := by linarith [(abs_lt.mp hc).2]
  have hc2 : 0 < 1 + c := by linarith [(abs_lt.mp hc).1]
  rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
  have hpos : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) =
      ENNReal.ofReal (Real.exp (-c * x) / (2 * (1 - c))) := by
    have heq : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) =
        ENNReal.ofReal (Real.exp (-c * x) / 2) * ENNReal.ofReal (Real.exp (-(1 - c) * y)) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      unfold laplace; rw [abs_of_pos hy]
      congr 1
      calc Real.exp (c * (y - x)) * (Real.exp (-y) / 2)
          = Real.exp (c * (y - x) + -y) / 2 := by rw [← mul_div_assoc, ← Real.exp_add]
        _ = Real.exp (-c * x + -(1 - c) * y) / 2 := by congr 2; ring
        _ = Real.exp (-c * x) / 2 * Real.exp (-(1 - c) * y) := by rw [Real.exp_add]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi heq,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_exp_neg_mul_Ioi hc1 0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [mul_zero, Real.exp_zero]; field_simp [hc1.ne']
  have hneg : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) =
      ENNReal.ofReal (Real.exp (-c * x) / (2 * (1 + c))) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_neg_eq_self]
    have heq : ∀ y, (Iio (0 : ℝ)).indicator
        (fun t => ENNReal.ofReal (Real.exp (c * (t - x)) * laplace t)) (-y) =
        (Ioi (0 : ℝ)).indicator
          (fun t => ENNReal.ofReal (Real.exp (-c * x) / 2) * ENNReal.ofReal (Real.exp (-(1 + c) * t))) y := by
      intro y
      by_cases hy : 0 < y
      · have hny : -y < 0 := by linarith
        simp only [mem_Iio, mem_Ioi, hy, hny, indicator_of_mem]
        rw [← ENNReal.ofReal_mul (by positivity)]
        unfold laplace; rw [abs_neg, abs_of_pos hy]
        congr 1
        calc Real.exp (c * (-y - x)) * (Real.exp (-y) / 2)
            = Real.exp (c * (-y - x) + -y) / 2 := by rw [← mul_div_assoc, ← Real.exp_add]
          _ = Real.exp (-c * x + -(1 + c) * y) / 2 := by congr 2; ring
          _ = Real.exp (-c * x) / 2 * Real.exp (-(1 + c) * y) := by rw [Real.exp_add]; ring
      · have hny : ¬ (-y < 0) := by linarith
        simp [hy, hny]
    simp_rw [heq]
    rw [lintegral_indicator measurableSet_Ioi,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_exp_neg_mul_Ioi hc2 0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [mul_zero, Real.exp_zero]; field_simp [hc2.ne']
  rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith
  field_simp [hc1.ne', hc2.ne', h1c2]
  ring

private lemma laplace_mgf_top_of_abs_ge_one {c x : ℝ} (hc : 1 ≤ |c|) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) = ⊤ := by
  rcases le_or_gt 1 c with hc1 | hc1
  · have hge : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) / 2) ≤
        ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      unfold laplace; rw [abs_of_pos hy]
      have : Real.exp (-c * x) ≤ Real.exp (c * (y - x)) * Real.exp (-y) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [hy.out]
      linarith
    have hinf : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) / 2) = ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact eq_top_iff.mpr (hinf ▸ (setLIntegral_mono' measurableSet_Ioi hge).trans (setLIntegral_le_lintegral _ _))
  · have hcm1 : c ≤ -1 := by
      rcases le_abs.mp hc with h | h
      · linarith
      · linarith
    have hge : ∀ y ∈ Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) / 2) ≤
        ENNReal.ofReal (Real.exp (c * (y - x)) * laplace y) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      unfold laplace; rw [abs_of_neg hy]
      have : Real.exp (-c * x) ≤ Real.exp (c * (y - x)) * Real.exp (-(-y)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [hy.out]
      linarith
    have hinf : ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) / 2) = ⊤ := by
      rw [setLIntegral_const, Real.volume_Iio, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact eq_top_iff.mpr (hinf ▸ (setLIntegral_mono' measurableSet_Iio hge).trans (setLIntegral_le_lintegral _ _))

private lemma phi_laplace_ge_iInf {L : ℝ} (hL : 0 ≤ L) :
    (⨅ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-c * L) / (1 - c ^ 2))) ≤ phi laplace L := by
  unfold phi
  refine le_iInf fun c => ?_
  by_cases habs : |c| < 1
  · rw [laplace_mgf_eq habs]
    by_cases hc0 : 0 < c
    · exact iInf₂_le c ⟨hc0, (abs_lt.mp habs).2⟩
    · push Not at hc0
      have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp (-c * L) / (1 - c ^ 2)) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hden : 0 < 1 - c ^ 2 := by nlinarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
        rw [one_le_div hden]
        have h1e : 1 ≤ Real.exp (-c * L) := Real.one_le_exp (by nlinarith)
        nlinarith
      refine le_trans ?_ h1
      -- Show inf over (0, 1) is ≤ 1 by taking c → 0+
      have htend : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-t * L) / (1 - t ^ 2)))
          (𝓝[>] 0) (𝓝 1) := by
        have hcont : ContinuousAt (fun t : ℝ => Real.exp (-t * L) / (1 - t ^ 2)) 0 := by
          refine (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt.div
            (continuous_const.sub (continuous_pow 2)).continuousAt (by norm_num)
        have h0 : Tendsto (fun t : ℝ => Real.exp (-t * L) / (1 - t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
          have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using this
        simpa only [Function.comp_def, ENNReal.ofReal_one] using
          (ENNReal.continuous_ofReal.tendsto 1).comp h0
      exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (by
        filter_upwards [Iio_mem_nhds zero_lt_one] with t ht ht0
        exact iInf₂_le t ⟨ht0, ht⟩))
  · push Not at habs
    rw [laplace_mgf_top_of_abs_ge_one habs]
    exact le_top

private lemma phi_laplace_even (x : ℝ) : phi laplace (-x) = phi laplace x := by
  have heq : (fun t => laplace (-t)) = laplace := by
    ext t; unfold laplace; rw [abs_neg]
  have h := phi_neg_eq (f := laplace) x
  rwa [heq] at h

private lemma laplace_measure_Icc {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ x in Icc (-L) L, ENNReal.ofReal (laplace x) = ENNReal.ofReal (1 - Real.exp (-L)) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hL) hL,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hpos : ∫⁻ x in Ioc (0 : ℝ) L, ENNReal.ofReal (laplace x) =
      ENNReal.ofReal ((1 - Real.exp (-L)) / 2) := by
    have hint : IntegrableOn laplace (Ioc 0 L) := (lc_integrable laplace_is_lc).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall laplace_is_lc.2.1)]
    congr 1
    have heq : ∫ x in Ioc 0 L, laplace x = (1 / 2) * ∫ x in Ioc 0 L, Real.exp ((-1) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold laplace; rw [abs_of_pos hx.1, show -x = (-1) * x by ring]; ring
    rw [heq, integral_exp_mul_Ioc (by norm_num : (-1 : ℝ) ≠ 0) hL]
    simp; ring
  have hneg : ∫⁻ x in Ioc (-L) 0, ENNReal.ofReal (laplace x) =
      ENNReal.ofReal ((1 - Real.exp (-L)) / 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self]
    have heq : ∀ x, (Ioo (-L) 0).indicator (fun t => ENNReal.ofReal (laplace t)) (-x) =
        (Ioo 0 L).indicator (fun t => ENNReal.ofReal (laplace t)) x := by
      intro x
      by_cases hx : x ∈ Ioo 0 L
      · have hnx : -x ∈ Ioo (-L) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simp [hx, hnx, laplace, abs_neg]
      · have hnx : -x ∉ Ioo (-L) 0 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [hx, hnx]
    simp_rw [heq]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hpos
  rw [hneg, hpos, ← ENNReal.ofReal_add (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)])
    (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)])]
  congr 1; ring

/-! ### Section 9: Quasiconcavity, measurability, and layer-cake finish -/

private lemma phi_le_one {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    phi f x ≤ 1 := by
  refine (iInf_le _ (0 : ℝ)).trans ?_
  simp only [zero_mul, Real.exp_zero, one_mul, hf.2.2.2, le_rfl]

private lemma phi_quasiconcave {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    min (phi f a) (phi f b) ≤ phi f x := by
  unfold phi
  refine le_iInf fun c => ?_
  rcases le_total 0 c with hc | hc
  · refine (min_le_right _ _).trans ((iInf_le _ c).trans ?_)
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hf_nn y)
  · refine (min_le_left _ _).trans ((iInf_le _ c).trans ?_)
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hf_nn y)

private lemma convex_preimage_Ioi_phi {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (t : ENNReal) :
    Convex ℝ {x : ℝ | t < phi f x} := by
  rw [convex_iff_ordConnected]
  refine ⟨fun a ha b hb x hx => ?_⟩
  exact lt_of_lt_of_le (lt_min ha hb) (phi_quasiconcave hf_nn hx.1 hx.2)

private lemma measurable_phi {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) : Measurable (phi f) := by
  refine measurable_of_Ioi fun t => ?_
  have hord : OrdConnected {x : ℝ | t < phi f x} :=
    (convex_preimage_Ioi_phi hf_nn t).ordConnected
  exact hord.measurableSet

private lemma measure_le_iSup_Icc {μ : Measure ℝ} [NullSingletonClass μ]
    (S : Set ℝ) :
    μ S ≤ ⨆ (a ∈ S) (b ∈ S), if a < b then μ (Icc a b) else 0 := by
  by_cases hsub : S.Subsingleton
  · have h0 : μ S = 0 := hsub.measure_zero μ
    rw [h0]; exact bot_le
  rw [Set.not_subsingleton_iff] at hsub
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := hsub
  have hne_lt : ∃ p q, p ∈ S ∧ q ∈ S ∧ p < q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x₀, y₀, hx₀, hy₀, h⟩
    · exact ⟨y₀, x₀, hy₀, hx₀, h⟩
  obtain ⟨p, q, hpS, hqS, hpq⟩ := hne_lt
  set M := ⨆ (a ∈ S) (b ∈ S), if a < b then μ (Icc a b) else 0
  have hle_M : ∀ a ∈ S, ∀ b ∈ S, a < b → μ (Icc a b) ≤ M := by
    intro a ha b hb hab
    have h1 : (if a < b then μ (Icc a b) else 0) ≤ M :=
      le_iSup₂_of_le a ha (le_iSup₂_of_le b hb le_rfl)
    simpa [hab] using h1
  -- Exhaust S \ {endpoints} by an increasing sequence of closed intervals [a_n, b_n] ⊆ S
  have hex_left : ∃ a : ℕ → ℝ, (∀ n, a n ∈ S) ∧ (∀ n, a n ≤ p) ∧ Antitone a ∧
      ∀ x ∈ S, (∃ z ∈ S, z < x) → ∃ n, a n < x := by
    by_cases hbdd : BddBelow S
    · set α := sInf S
      have hα_le : α ≤ p := csInf_le hbdd hpS
      have hex_n : ∀ n : ℕ, ∃ y ∈ S, y ≤ p ∧ y < α + 1 / (n + 1 : ℝ) := by
        intro n
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt ⟨p, hpS⟩ (lt_add_of_pos_right α hpos)
        by_cases hyp : y ≤ p
        · exact ⟨y, hyS, hyp, hylt⟩
        · exact ⟨p, hpS, le_rfl, lt_trans (not_le.mp hyp) hylt⟩
      choose u huS hup hult using hex_n
      let a : ℕ → ℝ := fun n => Finset.inf' (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
      refine ⟨a, ?_, ?_, ?_, ?_⟩
      · intro n
        obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_inf'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
        rw [show a n = u k from hkeq]; exact huS k
      · intro n
        exact (Finset.inf'_le u (Finset.mem_range.mpr (Nat.zero_lt_succ n))).trans (hup 0)
      · intro m n hmn
        exact Finset.inf'_mono u (Finset.range_mono (Nat.add_le_add_right hmn 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
      · intro x _ ⟨z, hzS, hzx⟩
        have hαx : α < x := lt_of_le_of_lt (csInf_le hbdd hzS) hzx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hαx)
        refine ⟨n, ?_⟩
        have hle : a n ≤ u n := Finset.inf'_le u (Finset.mem_range.mpr (Nat.lt_succ_self n))
        have hlt : u n < α + 1 / (n + 1 : ℝ) := hult n
        linarith
    · rw [not_bddBelow_iff] at hbdd
      have hex_n : ∀ n : ℕ, ∃ y ∈ S, y ≤ p ∧ y < -(n : ℝ) := by
        intro n
        obtain ⟨y, hyS, hylt⟩ := hbdd (min p (-(n : ℝ)))
        exact ⟨y, hyS, (lt_min_iff.mp hylt).1.le, (lt_min_iff.mp hylt).2⟩
      choose u huS hup hult using hex_n
      let a : ℕ → ℝ := fun n => Finset.inf' (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
      refine ⟨a, ?_, ?_, ?_, ?_⟩
      · intro n
        obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_inf'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
        rw [show a n = u k from hkeq]; exact huS k
      · intro n
        exact (Finset.inf'_le u (Finset.mem_range.mpr (Nat.zero_lt_succ n))).trans (hup 0)
      · intro m n hmn
        exact Finset.inf'_mono u (Finset.range_mono (Nat.add_le_add_right hmn 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
      · intro x _ _
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        refine ⟨n, ?_⟩
        have hle : a n ≤ u n := Finset.inf'_le u (Finset.mem_range.mpr (Nat.lt_succ_self n))
        have hlt : u n < -(n : ℝ) := hult n
        linarith
  have hex_right : ∃ b : ℕ → ℝ, (∀ n, b n ∈ S) ∧ (∀ n, q ≤ b n) ∧ Monotone b ∧
      ∀ x ∈ S, (∃ z ∈ S, x < z) → ∃ n, x < b n := by
    by_cases hbdd : BddAbove S
    · set β := sSup S
      have hex_n : ∀ n : ℕ, ∃ y ∈ S, q ≤ y ∧ β - 1 / (n + 1 : ℝ) < y := by
        intro n
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup ⟨q, hqS⟩ (sub_lt_self β hpos)
        by_cases hqy : q ≤ y
        · exact ⟨y, hyS, hqy, hylt⟩
        · exact ⟨q, hqS, le_rfl, lt_trans hylt (not_le.mp hqy)⟩
      choose u huS hqu hult using hex_n
      let b : ℕ → ℝ := fun n => Finset.sup' (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
      refine ⟨b, ?_, ?_, ?_, ?_⟩
      · intro n
        obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
        rw [show b n = u k from hkeq]; exact huS k
      · intro n
        exact (hqu 0).trans (Finset.le_sup' u (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
      · intro m n hmn
        exact Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hmn 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
      · intro x _ ⟨z, hzS, hxz⟩
        have hxβ : x < β := lt_of_lt_of_le hxz (le_csSup hbdd hzS)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxβ)
        refine ⟨n, ?_⟩
        have hle : u n ≤ b n := Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self n))
        have hlt : β - 1 / (n + 1 : ℝ) < u n := hult n
        linarith
    · rw [not_bddAbove_iff] at hbdd
      have hex_n : ∀ n : ℕ, ∃ y ∈ S, q ≤ y ∧ (n : ℝ) < y := by
        intro n
        obtain ⟨y, hyS, hylt⟩ := hbdd (max q (n : ℝ))
        exact ⟨y, hyS, (max_lt_iff.mp hylt).1.le, (max_lt_iff.mp hylt).2⟩
      choose u huS hqu hult using hex_n
      let b : ℕ → ℝ := fun n => Finset.sup' (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
      refine ⟨b, ?_, ?_, ?_, ?_⟩
      · intro n
        obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ u
        rw [show b n = u k from hkeq]; exact huS k
      · intro n
        exact (hqu 0).trans (Finset.le_sup' u (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
      · intro m n hmn
        exact Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hmn 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
      · intro x _ _
        obtain ⟨n, hn⟩ := exists_nat_gt x
        refine ⟨n, ?_⟩
        have hle : u n ≤ b n := Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self n))
        have hlt : (n : ℝ) < u n := hult n
        linarith
  obtain ⟨a, haS, hap, ha_anti, ha_cov⟩ := hex_left
  obtain ⟨b, hbS, hqb, hb_mono, hb_cov⟩ := hex_right
  set U := ⋃ n : ℕ, Icc (a n) (b n)
  -- S \ U has at most 2 elements (any min and max of S), hence measure 0!
  have hdiff_sub : S \ U ⊆ {x ∈ S | ∀ z ∈ S, x ≤ z} ∪ {x ∈ S | ∀ z ∈ S, z ≤ x} := by
    intro x ⟨hxS, hxU⟩
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hnot
    obtain ⟨z₁, hz₁S, hz₁x⟩ := hnot.1 hxS
    obtain ⟨z₂, hz₂S, hxz₂⟩ := hnot.2 hxS
    obtain ⟨n₁, hn₁⟩ := ha_cov x hxS ⟨z₁, hz₁S, hz₁x⟩
    obtain ⟨n₂, hn₂⟩ := hb_cov x hxS ⟨z₂, hz₂S, hxz₂⟩
    set n := max n₁ n₂
    have han : a n ≤ x := (ha_anti (le_max_left n₁ n₂)).trans hn₁.le
    have hbn : x ≤ b n := hn₂.le.trans (hb_mono (le_max_right n₁ n₂))
    exact hxU (mem_iUnion.mpr ⟨n, han, hbn⟩)
  have hmin_sub : ({x ∈ S | ∀ z ∈ S, x ≤ z} : Set ℝ).Subsingleton := by
    intro x hx y hy; exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hmax_sub : ({x ∈ S | ∀ z ∈ S, z ≤ x} : Set ℝ).Subsingleton := by
    intro x hx y hy; exact le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hdiff0 : μ (S \ U) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    exact measure_union_null (hmin_sub.measure_zero μ) (hmax_sub.measure_zero μ)
  have hS_le_U : μ S ≤ μ U := by
    calc μ S ≤ μ (U ∪ (S \ U)) := measure_mono (fun x hx => by
          by_cases h : x ∈ U
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩)
      _ ≤ μ U + μ (S \ U) := measure_union_le _ _
      _ = μ U := by rw [hdiff0, add_zero]
  have hU_mono : Monotone (fun n => Icc (a n) (b n)) := fun m n hmn =>
    Icc_subset_Icc (ha_anti hmn) (hb_mono hmn)
  have hU_eq : μ U = ⨆ n : ℕ, μ (Icc (a n) (b n)) := hU_mono.measure_iUnion
  refine hS_le_U.trans ?_
  rw [hU_eq]
  refine iSup_le fun n => ?_
  have hab_n : a n < b n := lt_of_le_of_lt (hap n) (lt_of_lt_of_le hpq (hqb n))
  exact hle_M (a n) (haS n) (b n) (hbS n) hab_n

private lemma stoch_dom {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (fun x => ENNReal.ofReal (f x)) {x | t < (phi f x).toReal} ≤
      volume.withDensity (fun x => ENNReal.ofReal (laplace x)) {x | t < (phi laplace x).toReal} := by
  set μf := volume.withDensity (fun x => ENNReal.ofReal (f x))
  set μL := volume.withDensity (fun x => ENNReal.ofReal (laplace x))
  have : NullSingletonClass μf := ⟨fun x => by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton',
      lintegral_zero_measure]⟩
  have heq_f : {x | t < (phi f x).toReal} = {x | ENNReal.ofReal t < phi f x} := by
    ext x
    change t < (phi f x).toReal ↔ ENNReal.ofReal t < phi f x
    have hfin : phi f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (phi_le_one hf x)
    rw [ENNReal.ofReal_lt_iff_lt_toReal ht.le hfin]
  have heq_L : {x | t < (phi laplace x).toReal} = {x | ENNReal.ofReal t < phi laplace x} := by
    ext x
    change t < (phi laplace x).toReal ↔ ENNReal.ofReal t < phi laplace x
    have hfin : phi laplace x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (phi_le_one laplace_is_lc x)
    rw [ENNReal.ofReal_lt_iff_lt_toReal ht.le hfin]
  rw [heq_f, heq_L]
  set Sf := {x | ENNReal.ofReal t < phi f x}
  set SL := {x | ENNReal.ofReal t < phi laplace x}
  refine (measure_le_iSup_Icc Sf).trans ?_
  refine iSup₂_le fun a ha => iSup₂_le fun b hb => ?_
  split_ifs with hab
  · -- Show μf (Icc a b) ≤ μL SL
    set p := cdf f b - cdf f a
    have hp_nn : 0 ≤ p := sub_nonneg.mpr (cdf_mono hf hab.le)
    have hp_lt1 : p < 1 := by
      by_contra hge
      push Not at hge
      have hqa0 : cdf f a = 0 := by linarith [cdf_nonneg hf a, cdf_le_one hf b]
      have h0 : phi f a = 0 := phi_eq_zero_of_cdf_eq_zero hf hqa0
      have ha' : ENNReal.ofReal t < 0 := h0 ▸ ha
      exact not_lt_zero ha'
    have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt1
    set L := -Real.log (1 - p)
    have hL_nn : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos h1mp.le (by linarith))
    have hexpL : Real.exp (-L) = 1 - p := by
      dsimp [L]; rw [neg_neg, Real.exp_log h1mp]
    have hphi_le : min (phi f a) (phi f b) ≤ phi laplace L := by
      refine le_trans ?_ (phi_laplace_ge_iInf hL_nn)
      refine le_iInf₂ fun c hc => ?_
      have h2 := two_point_bound_for_c hf hab hc.1 hc.2
      have heq : (1 - p) ^ c = Real.exp (-c * L) := by
        rw [← hexpL, ← Real.exp_mul]; congr 1; ring
      rwa [heq] at h2
    have hL_in : ENNReal.ofReal t < phi laplace L :=
      lt_of_lt_of_le (lt_min ha hb) hphi_le
    have hIcc_sub : Icc (-L) L ⊆ SL := by
      intro x hx
      have h_ev : phi laplace (-L) = phi laplace L := phi_laplace_even L
      have hq := phi_quasiconcave laplace_is_lc.2.1 hx.1 hx.2
      rw [h_ev, min_self] at hq
      exact lt_of_lt_of_le hL_in hq
    have hμf_Icc : μf (Icc a b) = ENNReal.ofReal p := by
      rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← ofReal_integral_eq_lintegral_ofReal (lc_integrable hf).integrableOn
          (Eventually.of_forall hf.2.1),
        ← intervalIntegral.integral_of_le hab.le, intervalIntegral_eq_cdf_sub hf hab.le]
    have hμL_Icc : μL (Icc (-L) L) = ENNReal.ofReal p := by
      rw [withDensity_apply _ measurableSet_Icc, laplace_measure_Icc hL_nn, hexpL]
      congr 1; ring
    rw [hμf_Icc, ← hμL_Icc]
    exact measure_mono hIcc_sub
  · exact bot_le

private lemma bConst_eq_layercake {f : ℝ → ℝ} (hf : IsLogConcaveDensity f) :
    bConst f = ∫⁻ t in Ioi (0 : ℝ),
      volume.withDensity (fun x => ENNReal.ofReal (f x)) {x | t < (phi f x).toReal} := by
  set μf := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have h1 : bConst f = ∫⁻ x, ENNReal.ofReal (phi f x).toReal ∂μf := by
    unfold bConst
    rw [lintegral_withDensity_eq_lintegral_mul volume hf.1.ennreal_ofReal
      (measurable_phi hf.2.1).ennreal_toReal.ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    dsimp only [Pi.mul_apply]
    rw [mul_comm, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (phi_le_one hf x))]
  rw [h1]
  exact lintegral_eq_lintegral_meas_lt μf
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (measurable_phi hf.2.1).ennreal_toReal.aemeasurable

end Mo387490Proof

theorem OMA.solution : type_of% @OMA.S_mo_387490.main := by
  intro f hf
  rw [Mo387490Proof.bConst_eq_layercake hf,
    Mo387490Proof.bConst_eq_layercake Mo387490Proof.laplace_is_lc]
  exact MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht =>
    Mo387490Proof.stoch_dom hf ht

