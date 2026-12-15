-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_125135

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace HLS

lemma hls_exp1 {n α p q : ℝ} (hn : 0 < n) (hαn : 0 < n - α) (hp : 0 < p) (hq : 0 < q)
    (hinv : 1 / q = 1 / p - α / n) :
    -(n / (n - α)) + (q / p) * (1 - p) * (n / (n - α) - 1) + (q - 1) =
      (q / p) * (p - 1) - 1 := by
  have h1 : n * p = q * (n - α * p) := by
    field_simp [hq.ne', hp.ne', hn.ne'] at hinv
    linarith
  field_simp [hp.ne', hαn.ne']
  nlinarith

lemma hls_exp2 {n α p q p₂ q₂ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hinv : 1 / q = 1 / p - α / n) (hinv₂ : 1 / q₂ = 1 / p₂ - α / n) :
    -q₂ + (q / p) * (p₂ - p) * (q₂ / p₂ - 1) + (q - 1) =
      -((q / p) * (p₂ - p)) - 1 := by
  have hdiff : 1 / q - 1 / q₂ = 1 / p - 1 / p₂ := by linarith
  have hmul : (q₂ - q) * (p * p₂) = (p₂ - p) * (q * q₂) := by
    field_simp [hq.ne', hq₂.ne', hp.ne', hp₂.ne'] at hdiff
    linarith
  field_simp [hp.ne', hp₂.ne']
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `ℝ≥0∞`-valued Riesz potential of order `α`. -/
def rieszL (α : ℝ) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ))) * f y

omit [FiniteDimensional ℝ E] in
lemma measurable_rieszKernel (α : ℝ) :
    Measurable (fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (α - (Module.finrank ℝ E : ℝ)))) :=
  (continuous_norm.measurable.pow_const _).ennreal_ofReal

lemma measurable_rieszL (α : ℝ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rieszL α f) := by
  unfold rieszL
  have h : Measurable (fun p : E × E ↦
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (α - (Module.finrank ℝ E : ℝ))) * f p.2) :=
    ((continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _).ennreal_ofReal.mul
      (hf.comp measurable_snd)
  exact h.lintegral_prod_right'

/-- Radial integral of `‖x‖ ^ β` on `ball 0 R` when `-n < β`. -/
lemma lintegral_ball_norm_rpow [Nontrivial E] {R β : ℝ} (hR : 0 < R)
    (hβ : -(Module.finrank ℝ E : ℝ) < β) :
    ∫⁻ x in ball (0 : E) R, ENNReal.ofReal (‖x‖ ^ β) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1) /
        (β + Module.finrank ℝ E) * R ^ (β + Module.finrank ℝ E)) := by
  set n : ℕ := Module.finrank ℝ E
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt Module.finrank_pos
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
  have hpow_exp : -1 < (n : ℝ) - 1 + β := by linarith
  have hIoo_int : IntegrableOn (fun y : ℝ ↦ y ^ (n - 1) • y ^ β) (Ioo 0 R) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + β)) (Ioo 0 R) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hpow_exp
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy.1, hn_cast]
  have hint_ball : IntegrableOn (fun x : E ↦ ‖x‖ ^ β) (ball 0 R) :=
    (integrableOn_fun_norm_addHaar (volume : Measure E)).2 hIoo_int
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ball
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) _)]
  congr 1
  have hind : (ball (0 : E) R).indicator (fun x : E ↦ ‖x‖ ^ β) =
      fun x : E ↦ (Iio R).indicator (fun r : ℝ ↦ r ^ β) ‖x‖ := by
    ext x
    by_cases hx : x ∈ ball (0 : E) R
    · rw [indicator_of_mem hx, indicator_of_mem (mem_Iio.2 (mem_ball_zero_iff.1 hx))]
    · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa [mem_ball_zero_iff] using hx)]
  rw [← integral_indicator measurableSet_ball, hind, integral_fun_norm_addHaar]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hIoi : ∫ y : ℝ in Ioi 0, y ^ (n - 1) * (Iio R).indicator (fun r : ℝ ↦ r ^ β) y =
      ∫ y : ℝ in Ioo 0 R, y ^ ((n : ℝ) - 1 + β) := by
    have hEq : (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y ^ (n - 1) * (Iio R).indicator (fun r : ℝ ↦ r ^ β) y) =
        (Ioo (0 : ℝ) R).indicator (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + β)) := by
      ext y
      by_cases hy0 : 0 < y
      · by_cases hyR : y < R
        · simp only [mem_Ioi, mem_Ioo, hy0, hyR, and_self, indicator_of_mem, mem_Iio]
          rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0, hn_cast]
        · simp [hy0, hyR]
      · simp [hy0]
    rw [← integral_indicator measurableSet_Ioi, hEq, integral_indicator measurableSet_Ioo]
  rw [hIoi, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl hpow_exp)]
  have hadd : (n : ℝ) - 1 + β + 1 = β + n := by ring
  rw [hadd, Real.zero_rpow (by linarith), sub_zero]
  ring

/-- Radial integral of `‖x‖ ^ β` on `(ball 0 R)ᶜ` when `β < -n`. -/
lemma lintegral_compl_ball_norm_rpow [Nontrivial E] {R β : ℝ} (hR : 0 < R)
    (hβ : β < -(Module.finrank ℝ E : ℝ)) :
    ∫⁻ x in (ball (0 : E) R)ᶜ, ENNReal.ofReal (‖x‖ ^ β) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1) /
        (-(β + Module.finrank ℝ E)) * R ^ (β + Module.finrank ℝ E)) := by
  set n : ℕ := Module.finrank ℝ E
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt Module.finrank_pos
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
  have hpow_exp : (n : ℝ) - 1 + β < -1 := by linarith
  have hIoi_int : IntegrableOn (fun y : ℝ ↦ y ^ (n - 1) • (Ici R).indicator (fun r : ℝ ↦ r ^ β) y)
      (Ioi 0) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + β)) (Ioi R) :=
      integrableOn_Ioi_rpow_of_lt hpow_exp hR
    have h2 : IntegrableOn (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + β)) (Ici R) :=
      h1.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← integrable_indicator_iff measurableSet_Ici] at h2
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h2.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hyR : R ≤ y
    · have hy0 : 0 < y := hR.trans_le hyR
      simp only [mem_Ici, mem_Ioi, hyR, hy0, indicator_of_mem, smul_eq_mul]
      rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0, hn_cast]
    · by_cases hy0 : 0 < y
      · simp [hy0, hyR]
      · simp [hy0, hyR]
  have hind : (ball (0 : E) R)ᶜ.indicator (fun x : E ↦ ‖x‖ ^ β) =
      fun x : E ↦ (Ici R).indicator (fun r : ℝ ↦ r ^ β) ‖x‖ := by
    ext x
    by_cases hx : x ∈ (ball (0 : E) R)ᶜ
    · have hge : R ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
      rw [indicator_of_mem hx, indicator_of_mem (mem_Ici.2 hge)]
    · have hlt : ¬ R ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
      rw [indicator_of_notMem hx, indicator_of_notMem (by simpa [mem_Ici] using hlt)]
  have hint_compl : IntegrableOn (fun x : E ↦ ‖x‖ ^ β) (ball 0 R)ᶜ := by
    rw [← integrable_indicator_iff measurableSet_ball.compl, hind]
    exact (integrable_fun_norm_addHaar (volume : Measure E)).2 hIoi_int
  rw [← ofReal_integral_eq_lintegral_ofReal hint_compl
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) _)]
  congr 1
  rw [← integral_indicator measurableSet_ball.compl, hind, integral_fun_norm_addHaar]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hIoi : ∫ y : ℝ in Ioi 0, y ^ (n - 1) * (Ici R).indicator (fun r : ℝ ↦ r ^ β) y =
      ∫ y : ℝ in Ioi R, y ^ ((n : ℝ) - 1 + β) := by
    rw [← integral_Ici_eq_integral_Ioi (x := R), ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ici]
    congr 1
    ext y
    by_cases hyR : R ≤ y
    · have hy0 : 0 < y := hR.trans_le hyR
      simp only [mem_Ioi, mem_Ici, hy0, hyR, indicator_of_mem]
      rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0, hn_cast]
    · by_cases hy0 : 0 < y <;> simp [hy0, hyR]
  rw [hIoi, integral_Ioi_rpow_of_lt hpow_exp hR]
  have hadd : (n : ℝ) - 1 + β + 1 = β + n := by ring
  rw [hadd, div_neg]
  ring

/-- Young's `L¹ * Lʳ → Lʳ` convolution inequality in `ℝ≥0∞`. -/
lemma lintegral_conv_rpow_le {r : ℝ} (hr : 1 ≤ r) {K g : E → ℝ≥0∞}
    (hK : Measurable K) (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, K (x - y) * g y) ^ r ≤ (∫⁻ z, K z) ^ r * ∫⁻ y, g y ^ r := by
  have hmeas_Kg : Measurable (fun p : E × E ↦ K (p.1 - p.2) * g p.2 ^ r) :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const r)
  have hstep : ∫⁻ x, ∫⁻ y, K (x - y) * g y ^ r = (∫⁻ z, K z) * ∫⁻ y, g y ^ r := by
    rw [lintegral_lintegral_swap hmeas_Kg.aemeasurable]
    calc ∫⁻ y, ∫⁻ x, K (x - y) * g y ^ r
        = ∫⁻ y, (∫⁻ x, K (x - y)) * g y ^ r := by
            refine lintegral_congr fun y ↦ ?_
            exact lintegral_mul_const _ (hK.comp (measurable_id.sub measurable_const))
      _ = ∫⁻ y, (∫⁻ z, K z) * g y ^ r := by
            refine lintegral_congr fun y ↦ ?_
            rw [lintegral_sub_right_eq_self K y]
      _ = (∫⁻ z, K z) * ∫⁻ y, g y ^ r := lintegral_const_mul _ (hg.pow_const r)
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simpa using hstep.le
  · have hr0 : 0 < r := by linarith
    have hr_sub : 0 < r - 1 := by linarith
    set q : ℝ := r / (r - 1)
    have hq_pos : 0 < q := div_pos hr0 hr_sub
    have hq_conj : q.HolderConjugate r := by
      have h1 : r.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr1, ?_⟩
        simp only [q]
        field_simp [hr_sub.ne', hr0.ne']
        ring
      exact h1.symm
    have hpw : ∀ x : E, (∫⁻ y, K (x - y) * g y) ^ r ≤
        (∫⁻ z, K z) ^ (r - 1) * ∫⁻ y, K (x - y) * g y ^ r := by
      intro x
      have hK' : Measurable (fun y ↦ K (x - y)) := hK.comp (measurable_const.sub measurable_id)
      have hsplit : (fun y ↦ K (x - y) * g y) =
          (fun y ↦ K (x - y) ^ (1 / q)) * (fun y ↦ K (x - y) ^ (1 / r) * g y) := by
        ext y
        simp only [Pi.mul_apply]
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / r) (by positivity) (by positivity)]
        have hsum : 1 / q + 1 / r = 1 := by simpa [one_div] using hq_conj.inv_add_inv_eq_one
        rw [hsum, ENNReal.rpow_one]
      have hhol : ∫⁻ y, K (x - y) * g y ≤
          (∫⁻ y, (K (x - y) ^ (1 / q)) ^ q) ^ (1 / q) *
            (∫⁻ y, (K (x - y) ^ (1 / r) * g y) ^ r) ^ (1 / r) := by
        rw [hsplit]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hq_conj
          (hK'.pow_const (1 / q)).aemeasurable ((hK'.pow_const (1 / r)).mul hg).aemeasurable
      have h1 : ∀ y, (K (x - y) ^ (1 / q)) ^ q = K (x - y) := fun y ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      have h2 : ∀ y, (K (x - y) ^ (1 / r) * g y) ^ r = K (x - y) * g y ^ r := fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      simp_rw [h1, h2] at hhol
      have htrans : ∫⁻ y, K (x - y) = ∫⁻ z, K z := lintegral_sub_left_eq_self K x
      rw [htrans] at hhol
      calc (∫⁻ y, K (x - y) * g y) ^ r
          ≤ ((∫⁻ z, K z) ^ (1 / q) * (∫⁻ y, K (x - y) * g y ^ r) ^ (1 / r)) ^ r :=
            ENNReal.rpow_le_rpow hhol hr0.le
        _ = ((∫⁻ z, K z) ^ (1 / q)) ^ r * ((∫⁻ y, K (x - y) * g y ^ r) ^ (1 / r)) ^ r :=
            ENNReal.mul_rpow_of_nonneg _ _ hr0.le
        _ = (∫⁻ z, K z) ^ (r - 1) * ∫⁻ y, K (x - y) * g y ^ r := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
            congr 2
            simp only [q]
            field_simp [hr_sub.ne', hr0.ne']
    calc ∫⁻ x, (∫⁻ y, K (x - y) * g y) ^ r
        ≤ ∫⁻ x, (∫⁻ z, K z) ^ (r - 1) * ∫⁻ y, K (x - y) * g y ^ r := lintegral_mono hpw
      _ = (∫⁻ z, K z) ^ (r - 1) * ∫⁻ x, ∫⁻ y, K (x - y) * g y ^ r :=
            lintegral_const_mul _ hmeas_Kg.lintegral_prod_right'
      _ = (∫⁻ z, K z) ^ (r - 1) * ((∫⁻ z, K z) * ∫⁻ y, g y ^ r) := by rw [hstep]
      _ = (∫⁻ z, K z) ^ r * ∫⁻ y, g y ^ r := by
            rw [← mul_assoc]
            congr 1
            calc (∫⁻ z, K z) ^ (r - 1) * ∫⁻ z, K z
                = (∫⁻ z, K z) ^ (r - 1) * (∫⁻ z, K z) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
              _ = (∫⁻ z, K z) ^ (r - 1 + 1) :=
                  (ENNReal.rpow_add_of_nonneg (r - 1) 1 hr_sub.le zero_le_one).symm
              _ = (∫⁻ z, K z) ^ r := by rw [sub_add_cancel]

/-- Weak `(1, n/(n-α))` inequality for `rieszL α`. -/
lemma weak_type_one_rieszL [Nontrivial E] {α : ℝ} (hα0 : 0 < α)
    (hαn : α < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ≥0∞), Measurable g → ∀ t : ℝ, 0 < t →
      (volume : Measure E) {x | ENNReal.ofReal t < rieszL α g x} ≤
        ENNReal.ofReal C * ENNReal.ofReal (t ^ (-(Module.finrank ℝ E / (Module.finrank ℝ E - α)))) *
          (∫⁻ y, g y) ^ (Module.finrank ℝ E / (Module.finrank ℝ E - α)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  have hnα : 0 < n - α := sub_pos.2 hαn
  set q₁ : ℝ := n / (n - α)
  have hq₁_pos : 0 < q₁ := div_pos hn_pos hnα
  set ω : ℝ := n * (volume : Measure E).real (ball 0 1)
  have hω_pos : 0 < ω := mul_pos hn_pos (by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨measure_ball_pos volume 0 zero_lt_one, measure_ball_lt_top⟩)
  set c_ball : ℝ := ω / α
  have hc_ball : 0 < c_ball := div_pos hω_pos hα0
  refine ⟨c_ball * (2 : ℝ) ^ q₁, by positivity, fun g hg t ht ↦ ?_⟩
  set M : ℝ≥0∞ := ∫⁻ y, g y
  by_cases hM0 : M = 0
  · have hg0 : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg).1 hM0
    have hrz0 : ∀ x, rieszL α g x = 0 := fun x ↦ by
      unfold rieszL
      have hm : Measurable (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n)) * g y) :=
        ((measurable_rieszKernel α).comp (measurable_const.sub measurable_id)).mul hg
      rw [lintegral_eq_zero_iff hm]
      filter_upwards [hg0] with y hy using by simp [hy]
    have hempty : {x : E | ENNReal.ofReal t < rieszL α g x} = ∅ := by
      ext x; simp [hrz0]
    simp [hempty]
  by_cases hMtop : M = ⊤
  · rw [hMtop, ENNReal.top_rpow_of_pos hq₁_pos, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)).ne'
  set Mr : ℝ := M.toReal
  have hMr_pos : 0 < Mr := ENNReal.toReal_pos hM0 hMtop
  have hM_eq : M = ENNReal.ofReal Mr := (ENNReal.ofReal_toReal hMtop).symm
  set R : ℝ := (2 * Mr / t) ^ (1 / (n - α))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let K₀ : E → ℝ≥0∞ := (ball (0 : E) R).indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (α - n)))
  let Kinf : E → ℝ≥0∞ := (ball (0 : E) R)ᶜ.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (α - n)))
  have hK₀_m : Measurable K₀ := (measurable_rieszKernel α).indicator measurableSet_ball
  have hKinf_m : Measurable Kinf := (measurable_rieszKernel α).indicator measurableSet_ball.compl
  have hsplit : ∀ x, rieszL α g x = (∫⁻ y, K₀ (x - y) * g y) + (∫⁻ y, Kinf (x - y) * g y) := by
    intro x
    unfold rieszL
    have hm₀ : Measurable (fun y ↦ K₀ (x - y) * g y) :=
      (hK₀_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [← lintegral_add_left hm₀]
    refine lintegral_congr fun y ↦ ?_
    rw [← add_mul]
    congr 1
    by_cases hy : x - y ∈ ball (0 : E) R <;> simp [K₀, Kinf, hy, n]
  have hKinf_le : ∀ x, ∫⁻ y, Kinf (x - y) * g y ≤ ENNReal.ofReal (t / 2) := by
    intro x
    have hpt : ∀ y, Kinf (x - y) * g y ≤ ENNReal.ofReal (R ^ (α - n)) * g y := by
      intro y
      gcongr
      simp only [Kinf]
      by_cases hy : x - y ∈ (ball (0 : E) R)ᶜ
      · rw [indicator_of_mem hy]
        apply ENNReal.ofReal_le_ofReal
        have hge : R ≤ ‖x - y‖ := by simpa [mem_ball_zero_iff] using hy
        exact Real.rpow_le_rpow_of_nonpos hR_pos hge (by linarith)
      · rw [indicator_of_notMem hy]; exact bot_le
    calc ∫⁻ y, Kinf (x - y) * g y
        ≤ ∫⁻ y, ENNReal.ofReal (R ^ (α - n)) * g y := lintegral_mono hpt
      _ = ENNReal.ofReal (R ^ (α - n)) * M := lintegral_const_mul _ hg
      _ = ENNReal.ofReal (R ^ (α - n) * Mr) := by
            rw [hM_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _)]
      _ = ENNReal.ofReal (t / 2) := by
            congr 1
            have hRpow : R ^ (α - n) = (2 * Mr / t)⁻¹ := by
              simp only [R]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : 1 / (n - α) * (α - n) = -1 := by field_simp [hnα.ne']; ring
              rw [hexp, Real.rpow_neg_one]
            rw [hRpow]; field_simp [hMr_pos.ne', ht.ne']
  have hsub : {x : E | ENNReal.ofReal t < rieszL α g x} ⊆
      {x : E | ENNReal.ofReal (t / 2) ≤ ∫⁻ y, K₀ (x - y) * g y} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hsplit x] at hx
    by_contra hlt
    push Not at hlt
    have hsum : (∫⁻ y, K₀ (x - y) * g y) + (∫⁻ y, Kinf (x - y) * g y) ≤ ENNReal.ofReal t := by
      calc (∫⁻ y, K₀ (x - y) * g y) + (∫⁻ y, Kinf (x - y) * g y)
          ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hlt.le (hKinf_le x)
        _ = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact not_lt_of_ge hsum hx
  have hK₀_int : ∫⁻ z, K₀ z = ENNReal.ofReal (c_ball * R ^ α) := by
    rw [lintegral_indicator measurableSet_ball,
      lintegral_ball_norm_rpow hR_pos (by linarith)]
    congr 1
    simp only [c_ball, ω, n]
    have hα_eq : α - (Module.finrank ℝ E : ℝ) + Module.finrank ℝ E = α := by ring
    rw [hα_eq]
  have hconv_m : Measurable (fun x : E ↦ ∫⁻ y, K₀ (x - y) * g y) :=
    ((hK₀_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hcheb : ENNReal.ofReal (t / 2) *
      (volume : Measure E) {x | ENNReal.ofReal (t / 2) ≤ ∫⁻ y, K₀ (x - y) * g y} ≤
      ∫⁻ x, ∫⁻ y, K₀ (x - y) * g y :=
    mul_meas_ge_le_lintegral₀ hconv_m.aemeasurable (ENNReal.ofReal (t / 2))
  have hI₀ : ∫⁻ x, ∫⁻ y, K₀ (x - y) * g y ≤ ENNReal.ofReal (c_ball * R ^ α) * M := by
    have hy := lintegral_conv_rpow_le le_rfl hK₀_m hg
    simpa [hK₀_int] using hy
  have hpos_t2 : ENNReal.ofReal (t / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have htop_t2 : ENNReal.ofReal (t / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep2 : (volume : Measure E) {x | ENNReal.ofReal (t / 2) ≤ ∫⁻ y, K₀ (x - y) * g y} ≤
      (ENNReal.ofReal (t / 2))⁻¹ * ∫⁻ x, ∫⁻ y, K₀ (x - y) * g y := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hpos_t2) (Or.inl htop_t2),
      mul_comm]
    exact hcheb
  calc (volume : Measure E) {x | ENNReal.ofReal t < rieszL α g x}
      ≤ (volume : Measure E) {x | ENNReal.ofReal (t / 2) ≤ ∫⁻ y, K₀ (x - y) * g y} :=
        measure_mono hsub
    _ ≤ (ENNReal.ofReal (t / 2))⁻¹ * ∫⁻ x, ∫⁻ y, K₀ (x - y) * g y := hstep2
    _ ≤ (ENNReal.ofReal (t / 2))⁻¹ * (ENNReal.ofReal (c_ball * R ^ α) * M) := by gcongr
    _ = ENNReal.ofReal (c_ball * (2 : ℝ) ^ q₁) * ENNReal.ofReal (t ^ (-q₁)) * M ^ q₁ := by
        rw [hM_eq, ENNReal.ofReal_rpow_of_pos hMr_pos,
          ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hRα : R ^ α = (2 : ℝ) ^ (α / (n - α)) * Mr ^ (α / (n - α)) * t ^ (-(α / (n - α))) := by
          simp only [R]
          rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
            Real.div_rpow (by positivity) ht.le, Real.mul_rpow (by norm_num) hMr_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg ht.le]
        have hq₁_eq : 1 + α / (n - α) = q₁ := by
          simp only [q₁]; field_simp [hnα.ne']; ring
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (α / (n - α)) = (2 : ℝ) ^ q₁ := by
          calc (2 : ℝ) * (2 : ℝ) ^ (α / (n - α))
              = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (α / (n - α)) := by rw [Real.rpow_one]
            _ = (2 : ℝ) ^ q₁ := by rw [← Real.rpow_add two_pos, hq₁_eq]
        have hMr_pow : Mr * Mr ^ (α / (n - α)) = Mr ^ q₁ := by
          calc Mr * Mr ^ (α / (n - α))
              = Mr ^ (1 : ℝ) * Mr ^ (α / (n - α)) := by rw [Real.rpow_one]
            _ = Mr ^ q₁ := by rw [← Real.rpow_add hMr_pos, hq₁_eq]
        have ht_pow : t⁻¹ * t ^ (-(α / (n - α))) = t ^ (-q₁) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
          congr 1; linarith
        rw [hRα, inv_div]
        calc (2 / t) * (c_ball * ((2 : ℝ) ^ (α / (n - α)) * Mr ^ (α / (n - α)) * t ^ (-(α / (n - α)))) * Mr)
            = c_ball * ((2 : ℝ) * (2 : ℝ) ^ (α / (n - α))) * (t⁻¹ * t ^ (-(α / (n - α)))) *
                (Mr * Mr ^ (α / (n - α))) := by ring
          _ = c_ball * (2 : ℝ) ^ q₁ * t ^ (-q₁) * Mr ^ q₁ := by rw [h2, ht_pow, hMr_pow]

/-- Weak `(p, q)` inequality for `rieszL α` when `1 < p < n / α` and `1/q = 1/p - α/n`. -/
lemma weak_type_p_rieszL [Nontrivial E] {α p : ℝ} (hα0 : 0 < α)
    (hp1 : 1 < p) (hpn : p < Module.finrank ℝ E / α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ≥0∞), Measurable g → ∀ t : ℝ, 0 < t →
      (volume : Measure E) {x | ENNReal.ofReal t < rieszL α g x} ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (t ^ (-(1 / (1 / p - α / Module.finrank ℝ E)))) *
          (∫⁻ y, g y ^ p) ^ ((1 / (1 / p - α / Module.finrank ℝ E)) / p) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  have hp_pos : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hαp_lt_n : α * p < n := by rwa [lt_div_iff₀ hα0, mul_comm] at hpn
  have hαn : α < n := by nlinarith
  set q : ℝ := 1 / (1 / p - α / n)
  have hinv_q_pos : 0 < 1 / p - α / n := by
    rw [sub_pos, div_lt_div_iff₀ hn_pos hp_pos]
    simpa [mul_comm] using hαp_lt_n
  have hq_pos : 0 < q := one_div_pos.2 hinv_q_pos
  have hinv_q : 1 / q = 1 / p - α / n := one_div_one_div _
  set p' : ℝ := p / (p - 1)
  have hp_conj : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    simp only [p']
    field_simp [hp_sub.ne', hp_pos.ne']
    ring
  have hp'_conj : p'.HolderConjugate p := hp_conj.symm
  have hp'_pos : 0 < p' := hp'_conj.pos
  set ω : ℝ := n * (volume : Measure E).real (ball 0 1)
  have hω_pos : 0 < ω := mul_pos hn_pos (by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨measure_ball_pos volume 0 zero_lt_one, measure_ball_lt_top⟩)
  set c_ball : ℝ := ω / α
  have hc_ball : 0 < c_ball := div_pos hω_pos hα0
  set β : ℝ := (α - n) * p'
  have hβ_add : β + n = (α * p - n) / (p - 1) := by
    simp only [β, p']; field_simp [hp_sub.ne']; ring
  have hβ_lt : β < -n := by
    have : β + n < 0 := by rw [hβ_add]; exact div_neg_of_neg_of_pos (by linarith) hp_sub
    linarith
  have hneg_β_pos : 0 < -(β + n) := by linarith
  set c_inf : ℝ := (ω / (-(β + n))) ^ (1 / p')
  have hc_inf : 0 < c_inf := Real.rpow_pos_of_pos (div_pos hω_pos hneg_β_pos) _
  set C : ℝ := (2 * c_ball * (2 * c_inf) ^ (α * q / n)) ^ p
  refine ⟨C, by positivity, fun g hg t ht ↦ ?_⟩
  set M_pow : ℝ≥0∞ := ∫⁻ y, g y ^ p
  by_cases hM0 : M_pow = 0
  · have hg0 : (fun y ↦ g y ^ p) =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hg.pow_const p)).1 hM0
    have hg0' : g =ᵐ[volume] 0 := by
      filter_upwards [hg0] with y hy
      simpa [ENNReal.rpow_eq_zero_iff, hp_pos, not_lt.2 hp_pos.le] using hy
    have hrz0 : ∀ x, rieszL α g x = 0 := fun x ↦ by
      unfold rieszL
      have hm : Measurable (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n)) * g y) :=
        ((measurable_rieszKernel α).comp (measurable_const.sub measurable_id)).mul hg
      rw [lintegral_eq_zero_iff hm]
      filter_upwards [hg0'] with y hy using by simp [hy]
    have hempty : {x : E | ENNReal.ofReal t < rieszL α g x} = ∅ := by
      ext x; simp [hrz0]
    simp [hempty]
  by_cases hMtop : M_pow = ⊤
  · rw [hMtop, ENNReal.top_rpow_of_pos (div_pos hq_pos hp_pos), ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)).ne'
  set M : ℝ≥0∞ := M_pow ^ (1 / p)
  have hM_ne0 : M ≠ 0 := by simp [M, hM0, hMtop, ENNReal.rpow_eq_zero_iff, hp_pos]
  have hM_netop : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hMtop
  set Mr : ℝ := M.toReal
  have hMr_pos : 0 < Mr := ENNReal.toReal_pos hM_ne0 hM_netop
  have hM_eq : M = ENNReal.ofReal Mr := (ENNReal.ofReal_toReal hM_netop).symm
  have hMpow_eq : M_pow = ENNReal.ofReal (Mr ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_pos hMr_pos, ← hM_eq]
    simp only [M, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  set R : ℝ := (2 * c_inf * Mr / t) ^ (q / n)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let K₀ : E → ℝ≥0∞ := (ball (0 : E) R).indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (α - n)))
  let Kinf : E → ℝ≥0∞ := (ball (0 : E) R)ᶜ.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (α - n)))
  have hK₀_m : Measurable K₀ := (measurable_rieszKernel α).indicator measurableSet_ball
  have hKinf_m : Measurable Kinf := (measurable_rieszKernel α).indicator measurableSet_ball.compl
  have hsplit : ∀ x, rieszL α g x = (∫⁻ y, K₀ (x - y) * g y) + (∫⁻ y, Kinf (x - y) * g y) := by
    intro x
    unfold rieszL
    have hm₀ : Measurable (fun y ↦ K₀ (x - y) * g y) :=
      (hK₀_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [← lintegral_add_left hm₀]
    refine lintegral_congr fun y ↦ ?_
    rw [← add_mul]
    congr 1
    by_cases hy : x - y ∈ ball (0 : E) R <;> simp [K₀, Kinf, hy, n]
  have hKinf_norm : (∫⁻ z, Kinf z ^ p') ^ (1 / p') = ENNReal.ofReal (c_inf * R ^ (-n / q)) := by
    have hpow_ind : (fun z : E ↦ Kinf z ^ p') =
        (ball (0 : E) R)ᶜ.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ β)) := by
      ext z
      by_cases hz : z ∈ (ball (0 : E) R)ᶜ
      · rw [indicator_of_mem hz]
        simp only [Kinf, indicator_of_mem hz]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _) hp'_pos.le,
          ← Real.rpow_mul (norm_nonneg z)]
      · simp [Kinf, hz, ENNReal.zero_rpow_of_pos hp'_pos]
    rw [hpow_ind, lintegral_indicator measurableSet_ball.compl,
      lintegral_compl_ball_norm_rpow hR_pos hβ_lt]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_mul hR_pos.le]
    congr 1
    have hexp : (β + n) * (1 / p') = -n / q := by
      rw [hβ_add]
      simp only [p', q]
      field_simp [hp_sub.ne', hp_pos.ne', hn_pos.ne', hinv_q_pos.ne']
      ring
    rw [hexp]
  have hKinf_le : ∀ x, ∫⁻ y, Kinf (x - y) * g y ≤ ENNReal.ofReal (t / 2) := by
    intro x
    have hKinf' : Measurable (fun y ↦ Kinf (x - y)) := hKinf_m.comp (measurable_const.sub measurable_id)
    have hhol : ∫⁻ y, Kinf (x - y) * g y ≤
        (∫⁻ y, Kinf (x - y) ^ p') ^ (1 / p') * M :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hp'_conj
        hKinf'.aemeasurable hg.aemeasurable
    have htrans : ∫⁻ y, Kinf (x - y) ^ p' = ∫⁻ z, Kinf z ^ p' :=
      lintegral_sub_left_eq_self (fun z ↦ Kinf z ^ p') x
    calc ∫⁻ y, Kinf (x - y) * g y
        ≤ (∫⁻ y, Kinf (x - y) ^ p') ^ (1 / p') * M := hhol
      _ = ENNReal.ofReal (c_inf * R ^ (-n / q)) * ENNReal.ofReal Mr := by rw [htrans, hKinf_norm, hM_eq]
      _ = ENNReal.ofReal (c_inf * R ^ (-n / q) * Mr) := by rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (t / 2) := by
            congr 1
            have hRpow : R ^ (-n / q) = (2 * c_inf * Mr / t)⁻¹ := by
              simp only [R]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : q / n * (-n / q) = -1 := by field_simp [hq_pos.ne', hn_pos.ne']
              rw [hexp, Real.rpow_neg_one]
            rw [hRpow]; field_simp [hc_inf.ne', hMr_pos.ne', ht.ne']
  have hsub : {x : E | ENNReal.ofReal t < rieszL α g x} ⊆
      {x : E | ENNReal.ofReal ((t / 2) ^ p) ≤ (∫⁻ y, K₀ (x - y) * g y) ^ p} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hsplit x] at hx
    have hle : ENNReal.ofReal (t / 2) ≤ ∫⁻ y, K₀ (x - y) * g y := by
      by_contra hlt
      push Not at hlt
      have hsum : (∫⁻ y, K₀ (x - y) * g y) + (∫⁻ y, Kinf (x - y) * g y) ≤ ENNReal.ofReal t := by
        calc (∫⁻ y, K₀ (x - y) * g y) + (∫⁻ y, Kinf (x - y) * g y)
            ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hlt.le (hKinf_le x)
          _ = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      exact not_lt_of_ge hsum hx
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.rpow_le_rpow hle hp_pos.le
  have hK₀_int : ∫⁻ z, K₀ z = ENNReal.ofReal (c_ball * R ^ α) := by
    rw [lintegral_indicator measurableSet_ball, lintegral_ball_norm_rpow hR_pos (by linarith)]
    congr 1
    simp only [c_ball, ω, n]
    have hα_eq : α - (Module.finrank ℝ E : ℝ) + Module.finrank ℝ E = α := by ring
    rw [hα_eq]
  have hconv_m : Measurable (fun x : E ↦ (∫⁻ y, K₀ (x - y) * g y) ^ p) :=
    (((hK₀_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right').pow_const p
  have hcheb : ENNReal.ofReal ((t / 2) ^ p) *
      (volume : Measure E) {x | ENNReal.ofReal ((t / 2) ^ p) ≤ (∫⁻ y, K₀ (x - y) * g y) ^ p} ≤
      ∫⁻ x, (∫⁻ y, K₀ (x - y) * g y) ^ p :=
    mul_meas_ge_le_lintegral₀ hconv_m.aemeasurable (ENNReal.ofReal ((t / 2) ^ p))
  have hyoung := lintegral_conv_rpow_le hp1.le hK₀_m hg
  rw [hK₀_int] at hyoung
  have hpos_tp : ENNReal.ofReal ((t / 2) ^ p) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have htop_tp : ENNReal.ofReal ((t / 2) ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep2 : (volume : Measure E) {x | ENNReal.ofReal ((t / 2) ^ p) ≤ (∫⁻ y, K₀ (x - y) * g y) ^ p} ≤
      (ENNReal.ofReal ((t / 2) ^ p))⁻¹ * ∫⁻ x, (∫⁻ y, K₀ (x - y) * g y) ^ p := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hpos_tp) (Or.inl htop_tp),
      mul_comm]
    exact hcheb
  calc (volume : Measure E) {x | ENNReal.ofReal t < rieszL α g x}
      ≤ (volume : Measure E) {x | ENNReal.ofReal ((t / 2) ^ p) ≤ (∫⁻ y, K₀ (x - y) * g y) ^ p} :=
        measure_mono hsub
    _ ≤ (ENNReal.ofReal ((t / 2) ^ p))⁻¹ * ∫⁻ x, (∫⁻ y, K₀ (x - y) * g y) ^ p := hstep2
    _ ≤ (ENNReal.ofReal ((t / 2) ^ p))⁻¹ * ((ENNReal.ofReal (c_ball * R ^ α)) ^ p * M_pow) := by
        gcongr
    _ = ENNReal.ofReal C * ENNReal.ofReal (t ^ (-q)) * M_pow ^ (q / p) := by
        rw [hMpow_eq,
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : ((t / 2) ^ p)⁻¹ * ((c_ball * R ^ α) ^ p * Mr ^ p) =
            (2 / t * c_ball * R ^ α * Mr) ^ p := by
          rw [← Real.inv_rpow (by positivity), inv_div, ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
        have hRα : R ^ α = (2 * c_inf) ^ (α * q / n) * Mr ^ (α * q / n) * t ^ (-(α * q / n)) := by
          simp only [R]
          rw [← Real.rpow_mul (by positivity)]
          have hexp : q / n * α = α * q / n := by ring
          rw [hexp, Real.div_rpow (by positivity) ht.le, Real.mul_rpow (by positivity) hMr_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg ht.le]
        have hpow_q : (1 + α * q / n) * p = q := by
          have : 1 / q + α / n = 1 / p := by linarith [hinv_q]
          field_simp [hq_pos.ne', hn_pos.ne', hp_pos.ne'] at this ⊢
          linarith
        have hMr_p : (Mr ^ p) ^ (q / p) = Mr ^ q := by
          rw [← Real.rpow_mul hMr_pos.le, mul_div_cancel₀ _ hp_pos.ne']
        rw [h1, hRα, hMr_p]
        have hbase : 2 / t * c_ball * ((2 * c_inf) ^ (α * q / n) * Mr ^ (α * q / n) * t ^ (-(α * q / n))) * Mr =
            (2 * c_ball * (2 * c_inf) ^ (α * q / n)) *
              (t ^ (-(1 + α * q / n))) * (Mr ^ (1 + α * q / n)) := by
          have ht1 : t⁻¹ * t ^ (-(α * q / n)) = t ^ (-(1 + α * q / n)) := by
            rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
          have hm1 : Mr ^ (α * q / n) * Mr = Mr ^ (1 + α * q / n) := by
            calc Mr ^ (α * q / n) * Mr
                = Mr ^ (α * q / n) * Mr ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = Mr ^ (1 + α * q / n) := by rw [← Real.rpow_add hMr_pos]; congr 1; ring
          calc 2 / t * c_ball * ((2 * c_inf) ^ (α * q / n) * Mr ^ (α * q / n) * t ^ (-(α * q / n))) * Mr
              = (2 * c_ball * (2 * c_inf) ^ (α * q / n)) * (t⁻¹ * t ^ (-(α * q / n))) *
                  (Mr ^ (α * q / n) * Mr) := by ring
            _ = _ := by rw [ht1, hm1]
        rw [hbase, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul ht.le, ← Real.rpow_mul hMr_pos.le]
        simp only [C, neg_mul, hpow_q]

/-- Helper: 1D power integral on `(0, a^(1/γ))` used in off-diagonal interpolation. -/
lemma hls_1d_low {γ p : ℝ} (hγ : 0 < γ) (hp1 : 1 < p) {f₀ : E → ℝ≥0∞} (hf₀_m : Measurable f₀)
    (hf₀_norm : ∫⁻ y, f₀ y ^ p = 1) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y,
      (if ENNReal.ofReal (t ^ γ) < f₀ y then f₀ y else 0) * ENNReal.ofReal (t ^ (γ * (p - 1) - 1)) =
      ENNReal.ofReal (γ * (p - 1))⁻¹ := by
  have hp_pos : 0 < p := by linarith
  set E₁ : ℝ := γ * (p - 1)
  have hE₁_pos : 0 < E₁ := mul_pos hγ (by linarith)
  have hmeas : Measurable (fun pr : ℝ × E ↦
      (if ENNReal.ofReal (pr.1 ^ γ) < f₀ pr.2 then f₀ pr.2 else 0) *
        ENNReal.ofReal (pr.1 ^ (E₁ - 1))) :=
    (Measurable.ite (measurableSet_lt ((measurable_fst.pow_const γ).ennreal_ofReal)
      (hf₀_m.comp measurable_snd)) (hf₀_m.comp measurable_snd) measurable_const).mul
      ((measurable_fst.pow_const _).ennreal_ofReal)
  have hf₀_ae_fin : ∀ᵐ y ∂(volume : Measure E), f₀ y ≠ ⊤ := by
    refine (ae_lt_top (hf₀_m.pow_const p) (by rw [hf₀_norm]; exact ENNReal.one_ne_top)).mono fun y hy ↦ ?_
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hy
    exact lt_irrefl ⊤ hy
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hae : (fun y ↦ ∫⁻ t in Ioi (0 : ℝ),
      (if ENNReal.ofReal (t ^ γ) < f₀ y then f₀ y else 0) * ENNReal.ofReal (t ^ (E₁ - 1))) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal E₁⁻¹ * f₀ y ^ p := by
    filter_upwards [hf₀_ae_fin] with y hy
    by_cases hy0 : f₀ y = 0
    · simp [hy0, ENNReal.zero_rpow_of_pos hp_pos]
    · set a : ℝ := (f₀ y).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos hy0 hy
      have hf₀_eq : f₀ y = ENNReal.ofReal a := (ENNReal.ofReal_toReal hy).symm
      set b : ℝ := a ^ (1 / γ)
      have hb_pos : 0 < b := Real.rpow_pos_of_pos ha_pos _
      have hind : ∀ t ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal (t ^ γ) < f₀ y then f₀ y else 0) * ENNReal.ofReal (t ^ (E₁ - 1)) =
            f₀ y * (Ioo (0 : ℝ) b).indicator (fun t ↦ ENNReal.ofReal (t ^ (E₁ - 1))) t := by
        intro t ht
        have ht_pos : 0 < t := mem_Ioi.1 ht
        have hiff : ENNReal.ofReal (t ^ γ) < f₀ y ↔ t < b := by
          rw [hf₀_eq, ENNReal.ofReal_lt_ofReal_iff ha_pos]
          constructor
          · intro hlt
            calc t = (t ^ γ) ^ (1 / γ) := by
                  rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
              _ < a ^ (1 / γ) := Real.rpow_lt_rpow (Real.rpow_nonneg ht_pos.le _) hlt (one_div_pos.2 hγ)
          · intro hlt
            calc t ^ γ < b ^ γ := Real.rpow_lt_rpow ht_pos.le hlt hγ
              _ = a := by
                  simp only [b, ← Real.rpow_mul ha_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
        by_cases h : t < b
        · simp [hiff.2 h, indicator_of_mem (show t ∈ Ioo 0 b from ⟨ht, h⟩)]
        · simp [mt hiff.1 h, indicator_of_notMem (show t ∉ Ioo 0 b from fun hm ↦ h hm.2)]
      have hm_ind : Measurable ((Ioo (0 : ℝ) b).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (E₁ - 1)))) :=
        ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioo
      rw [setLIntegral_congr_fun measurableSet_Ioi hind,
        lintegral_const_mul _ hm_ind,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 Ioo_subset_Ioi_self]
      have hint : IntegrableOn (fun t : ℝ ↦ t ^ (E₁ - 1)) (Ioo 0 b) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff hb_pos).2 (by linarith)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb_pos.le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hE₁_pos.ne', sub_zero]
      rw [hf₀_eq, ENNReal.ofReal_rpow_of_pos ha_pos,
        ← ENNReal.ofReal_mul ha_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hbE : b ^ E₁ = a ^ (p - 1) := by
        simp only [b, E₁, ← Real.rpow_mul ha_pos.le]
        congr 1; field_simp [hγ.ne']
      calc a * (b ^ E₁ / E₁) = E₁⁻¹ * (a ^ (1 : ℝ) * a ^ (p - 1)) := by
            rw [hbE, Real.rpow_one]; ring
        _ = E₁⁻¹ * a ^ p := by rw [← Real.rpow_add ha_pos, add_sub_cancel]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (hf₀_m.pow_const p), hf₀_norm, mul_one]

/-- Helper: 1D power integral on `[a^(1/γ), ∞)` used in off-diagonal interpolation. -/
lemma hls_1d_high {γ p p₂ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hp₂ : p < p₂)
    {f₀ : E → ℝ≥0∞} (hf₀_m : Measurable f₀) (hf₀_norm : ∫⁻ y, f₀ y ^ p = 1) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y,
      (if f₀ y ≤ ENNReal.ofReal (t ^ γ) then f₀ y else 0) ^ p₂ *
        ENNReal.ofReal (t ^ (-(γ * (p₂ - p)) - 1)) =
      ENNReal.ofReal (γ * (p₂ - p))⁻¹ := by
  have hp₂_pos : 0 < p₂ := hp.trans hp₂
  set E₂ : ℝ := γ * (p₂ - p)
  have hE₂_pos : 0 < E₂ := mul_pos hγ (by linarith)
  have hmeas : Measurable (fun pr : ℝ × E ↦
      (if f₀ pr.2 ≤ ENNReal.ofReal (pr.1 ^ γ) then f₀ pr.2 else 0) ^ p₂ *
        ENNReal.ofReal (pr.1 ^ (-E₂ - 1))) :=
    ((Measurable.ite (measurableSet_le (hf₀_m.comp measurable_snd)
      ((measurable_fst.pow_const γ).ennreal_ofReal))
      (hf₀_m.comp measurable_snd) measurable_const).pow_const p₂).mul
      ((measurable_fst.pow_const _).ennreal_ofReal)
  have hf₀_ae_fin : ∀ᵐ y ∂(volume : Measure E), f₀ y ≠ ⊤ := by
    refine (ae_lt_top (hf₀_m.pow_const p) (by rw [hf₀_norm]; exact ENNReal.one_ne_top)).mono fun y hy ↦ ?_
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hy
    exact lt_irrefl ⊤ hy
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hae : (fun y ↦ ∫⁻ t in Ioi (0 : ℝ),
      (if f₀ y ≤ ENNReal.ofReal (t ^ γ) then f₀ y else 0) ^ p₂ *
        ENNReal.ofReal (t ^ (-E₂ - 1))) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal E₂⁻¹ * f₀ y ^ p := by
    filter_upwards [hf₀_ae_fin] with y hy
    by_cases hy0 : f₀ y = 0
    · simp [hy0, ENNReal.zero_rpow_of_pos hp₂_pos, ENNReal.zero_rpow_of_pos hp]
    · set a : ℝ := (f₀ y).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos hy0 hy
      have hf₀_eq : f₀ y = ENNReal.ofReal a := (ENNReal.ofReal_toReal hy).symm
      set b : ℝ := a ^ (1 / γ)
      have hb_pos : 0 < b := Real.rpow_pos_of_pos ha_pos _
      have hind : ∀ t ∈ Ioi (0 : ℝ),
          (if f₀ y ≤ ENNReal.ofReal (t ^ γ) then f₀ y else 0) ^ p₂ *
              ENNReal.ofReal (t ^ (-E₂ - 1)) =
            f₀ y ^ p₂ * (Ici b).indicator (fun t ↦ ENNReal.ofReal (t ^ (-E₂ - 1))) t := by
        intro t ht
        have ht_pos : 0 < t := mem_Ioi.1 ht
        have hiff : f₀ y ≤ ENNReal.ofReal (t ^ γ) ↔ b ≤ t := by
          rw [hf₀_eq, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ht_pos.le _)]
          constructor
          · intro hle
            calc b = a ^ (1 / γ) := rfl
              _ ≤ (t ^ γ) ^ (1 / γ) := Real.rpow_le_rpow ha_pos.le hle (by positivity)
              _ = t := by
                  rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
          · intro hle
            calc a = b ^ γ := by
                  simp only [b, ← Real.rpow_mul ha_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
              _ ≤ t ^ γ := Real.rpow_le_rpow hb_pos.le hle hγ.le
        by_cases h : b ≤ t
        · simp [hiff.2 h, indicator_of_mem (show t ∈ Ici b from h)]
        · simp [mt hiff.1 h, ENNReal.zero_rpow_of_pos hp₂_pos,
            indicator_of_notMem (show t ∉ Ici b from h)]
      have hm_ind : Measurable ((Ici b).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-E₂ - 1)))) :=
        ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ici
      rw [setLIntegral_congr_fun measurableSet_Ioi hind,
        lintegral_const_mul _ hm_ind,
        lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.2 (Ici_subset_Ioi.2 hb_pos), Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-E₂ - 1)) (Ioi b) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hb_pos
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ Real.rpow_nonneg (hb_pos.trans ht).le _),
        integral_Ioi_rpow_of_lt (by linarith) hb_pos]
      rw [hf₀_eq, ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos ha_pos,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hadd : -E₂ - 1 + 1 = -E₂ := by ring
      have hbE : b ^ (-E₂) = a ^ (p - p₂) := by
        simp only [b, E₂, ← Real.rpow_mul ha_pos.le]
        congr 1; field_simp [hγ.ne']; ring
      rw [hadd, hbE, neg_div_neg_eq, div_eq_mul_inv, mul_comm (a ^ (p - p₂)), ← mul_assoc,
        mul_comm (a ^ p₂), mul_assoc, ← Real.rpow_add ha_pos, add_sub_cancel]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (hf₀_m.pow_const p), hf₀_norm, mul_one]

/-- Strong `(p, q)` Hardy-Littlewood-Sobolev inequality in `ℝ≥0∞`. -/
theorem strong_type_rieszL [Nontrivial E] {α p : ℝ} (hα0 : 0 < α)
    (hp1 : 1 < p) (hpn : p < Module.finrank ℝ E / α) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : E → ℝ≥0∞), Measurable f →
      (∫⁻ x, rieszL α f x ^ (1 / (1 / p - α / Module.finrank ℝ E))) ^
          (1 / (1 / (1 / p - α / Module.finrank ℝ E))) ≤
        (C : ℝ≥0∞) * (∫⁻ y, f y ^ p) ^ (1 / p) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  have hp_pos : 0 < p := by linarith
  have hαp_lt_n : α * p < n := by rwa [lt_div_iff₀ hα0, mul_comm] at hpn
  have hαn : α < n := by nlinarith
  have hnα : 0 < n - α := sub_pos.2 hαn
  set q : ℝ := 1 / (1 / p - α / n)
  have hinv_q_pos : 0 < 1 / p - α / n := by
    rw [sub_pos, div_lt_div_iff₀ hn_pos hp_pos]
    simpa [mul_comm] using hαp_lt_n
  have hq_pos : 0 < q := one_div_pos.2 hinv_q_pos
  have hinv_q : 1 / q = 1 / p - α / n := one_div_one_div _
  set p₂ : ℝ := (p + n / α) / 2
  have hp_lt_p₂ : p < p₂ := by simp only [p₂]; linarith
  have hp₂_lt : p₂ < n / α := by simp only [p₂]; linarith
  have hp₂_1 : 1 < p₂ := hp1.trans hp_lt_p₂
  have hp₂_pos : 0 < p₂ := by linarith
  set q₁ : ℝ := n / (n - α)
  have hq₁_gt1 : 1 < q₁ := by simp only [q₁]; rw [one_lt_div hnα]; linarith
  have hq₁_pos : 0 < q₁ := by linarith
  set q₂ : ℝ := 1 / (1 / p₂ - α / n)
  have hinv_q₂_pos : 0 < 1 / p₂ - α / n := by
    rw [sub_pos, div_lt_div_iff₀ hn_pos hp₂_pos]
    have : α * p₂ < n := by rwa [lt_div_iff₀ hα0, mul_comm] at hp₂_lt
    linarith
  have hq₂_pos : 0 < q₂ := one_div_pos.2 hinv_q₂_pos
  have hinv_q₂ : 1 / q₂ = 1 / p₂ - α / n := one_div_one_div _
  have hq₂_gt_p₂ : p₂ < q₂ := by
    have : 1 / q₂ < 1 / p₂ := by rw [hinv_q₂]; linarith [div_pos hα0 hn_pos]
    rwa [one_div_lt_one_div hq₂_pos hp₂_pos] at this
  have hq₂_div_p₂ : 1 < q₂ / p₂ := (one_lt_div hp₂_pos).2 hq₂_gt_p₂
  obtain ⟨C₁, hC₁, hweak₁⟩ := weak_type_one_rieszL (E := E) hα0 hαn
  obtain ⟨C₂, hC₂, hweak₂⟩ := weak_type_p_rieszL (E := E) hα0 hp₂_1 hp₂_lt
  set γ : ℝ := q / p
  have hγ_pos : 0 < γ := div_pos hq_pos hp_pos
  set E₁ : ℝ := γ * (p - 1)
  have hE₁_pos : 0 < E₁ := mul_pos hγ_pos (by linarith)
  set E₂ : ℝ := γ * (p₂ - p)
  have hE₂_pos : 0 < E₂ := mul_pos hγ_pos (by linarith)
  set K_const : ℝ := q * (C₁ * (2 : ℝ) ^ q₁ / E₁ + C₂ * (2 : ℝ) ^ q₂ / E₂)
  have hK_pos : 0 < K_const := by positivity
  set C_nn : ℝ≥0 := (K_const ^ (1 / q)).toNNReal
  have hC_pos : 0 < C_nn := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK_pos _)
  have hC_eq : (C_nn : ℝ≥0∞) = ENNReal.ofReal (K_const ^ (1 / q)) := rfl
  refine ⟨C_nn, hC_pos, fun f hf ↦ ?_⟩
  set N_pow : ℝ≥0∞ := ∫⁻ y, f y ^ p
  by_cases hN0 : N_pow = 0
  · have hf0 : (fun y ↦ f y ^ p) =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hf.pow_const p)).1 hN0
    have hf0' : f =ᵐ[volume] 0 := by
      filter_upwards [hf0] with y hy
      simpa [ENNReal.rpow_eq_zero_iff, hp_pos, not_lt.2 hp_pos.le] using hy
    have hrz0 : ∀ x, rieszL α f x = 0 := fun x ↦ by
      unfold rieszL
      have hm : Measurable (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n)) * f y) :=
        ((measurable_rieszKernel α).comp (measurable_const.sub measurable_id)).mul hf
      rw [lintegral_eq_zero_iff hm]
      filter_upwards [hf0'] with y hy using by simp [hy]
    simp [hrz0, ENNReal.zero_rpow_of_pos hq_pos, ENNReal.zero_rpow_of_pos (inv_pos.2 hq_pos)]
  by_cases hNtop : N_pow = ⊤
  · rw [hNtop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp_pos), ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.coe_pos.2 hC_pos).ne'
  set M : ℝ≥0∞ := N_pow ^ (1 / p)
  have hM_ne0 : M ≠ 0 := by simp [M, hN0, hNtop, ENNReal.rpow_eq_zero_iff, hp_pos]
  have hM_netop : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hNtop
  let f₀ : E → ℝ≥0∞ := fun y ↦ M⁻¹ * f y
  have hf₀_m : Measurable f₀ := measurable_const.mul hf
  have hf₀_norm : ∫⁻ y, f₀ y ^ p = 1 := by
    have hpow : ∀ y, f₀ y ^ p = M⁻¹ ^ p * f y ^ p := fun y ↦
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    simp_rw [hpow]
    rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.inv_rpow,
      show M ^ p = N_pow by
        simp only [M, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]]
    exact ENNReal.inv_mul_cancel hN0 hNtop
  suffices hmain : ∫⁻ x, rieszL α f₀ x ^ q ≤ ENNReal.ofReal K_const by
    have hhom : ∀ x, rieszL α f x = M * rieszL α f₀ x := by
      intro x
      unfold rieszL
      have hm : Measurable (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n)) * f₀ y) :=
        ((measurable_rieszKernel α).comp (measurable_const.sub measurable_id)).mul hf₀_m
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr fun y ↦ ?_
      simp only [f₀, n]
      calc ENNReal.ofReal (‖x - y‖ ^ (α - ↑(Module.finrank ℝ E))) * f y
          = ENNReal.ofReal (‖x - y‖ ^ (α - ↑(Module.finrank ℝ E))) * ((M * M⁻¹) * f y) := by
            rw [ENNReal.mul_inv_cancel hM_ne0 hM_netop, one_mul]
        _ = M * (ENNReal.ofReal (‖x - y‖ ^ (α - ↑(Module.finrank ℝ E))) * (M⁻¹ * f y)) := by ring
    have hpow : ∫⁻ x, rieszL α f x ^ q = M ^ q * ∫⁻ x, rieszL α f₀ x ^ q := by
      have : ∀ x, rieszL α f x ^ q = M ^ q * rieszL α f₀ x ^ q := fun x ↦ by
        rw [hhom x, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      simp_rw [this]
      exact lintegral_const_mul _ ((measurable_rieszL α hf₀_m).pow_const q)
    rw [hpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, mul_comm, hC_eq,
      ← ENNReal.ofReal_rpow_of_pos hK_pos]
    gcongr
  let f₁ : ℝ → E → ℝ≥0∞ := fun t y ↦ if ENNReal.ofReal (t ^ γ) < f₀ y then f₀ y else 0
  let f₂ : ℝ → E → ℝ≥0∞ := fun t y ↦ if f₀ y ≤ ENNReal.ofReal (t ^ γ) then f₀ y else 0
  have hf₁_m : ∀ t, Measurable (f₁ t) := fun t ↦
    Measurable.ite (measurableSet_lt measurable_const hf₀_m) hf₀_m measurable_const
  have hf₂_m : ∀ t, Measurable (f₂ t) := fun t ↦
    Measurable.ite (measurableSet_le hf₀_m measurable_const) hf₀_m measurable_const
  have hsplit_f₀ : ∀ t x, rieszL α f₀ x = rieszL α (f₁ t) x + rieszL α (f₂ t) x := by
    intro t x
    unfold rieszL
    have hm₁ : Measurable (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n)) * f₁ t y) :=
      ((measurable_rieszKernel α).comp (measurable_const.sub measurable_id)).mul (hf₁_m t)
    rw [← lintegral_add_left hm₁]
    refine lintegral_congr fun y ↦ ?_
    rw [← mul_add]
    congr 1
    by_cases h : ENNReal.ofReal (t ^ γ) < f₀ y
    · simp [f₁, f₂, h, not_le.2 h]
    · simp [f₁, f₂, h, not_lt.1 h]
  have hf₁_int_le : ∀ t : ℝ, 0 < t → ∫⁻ y, f₁ t y ≤ ENNReal.ofReal (t ^ (γ * (1 - p))) := by
    intro t ht
    have hpt : ∀ y, f₁ t y ≤ ENNReal.ofReal (t ^ (γ * (1 - p))) * f₀ y ^ p := by
      intro y
      simp only [f₁]
      split_ifs with h
      · have hlam_pos : 0 < ENNReal.ofReal (t ^ γ) := ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)
        have hlam_top : ENNReal.ofReal (t ^ γ) ≠ ⊤ := ENNReal.ofReal_ne_top
        have hpow_le : ENNReal.ofReal (t ^ γ) ^ (p - 1) * f₀ y ≤ f₀ y ^ p := by
          calc ENNReal.ofReal (t ^ γ) ^ (p - 1) * f₀ y
              ≤ f₀ y ^ (p - 1) * f₀ y := by gcongr
            _ = f₀ y ^ (p - 1) * f₀ y ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = f₀ y ^ p := by
                rw [← ENNReal.rpow_add_of_nonneg (p - 1) 1 (by linarith) zero_le_one, sub_add_cancel]
        have hinv_eq : ENNReal.ofReal (t ^ (γ * (1 - p))) = (ENNReal.ofReal (t ^ γ) ^ (p - 1))⁻¹ := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _),
            ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
          congr 2; ring
        rw [hinv_eq]
        have h1 : ENNReal.ofReal (t ^ γ) ^ (p - 1) ≠ 0 :=
          (ENNReal.rpow_pos hlam_pos hlam_top).ne'
        have h2 : ENNReal.ofReal (t ^ γ) ^ (p - 1) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by linarith) hlam_top
        calc f₀ y = (ENNReal.ofReal (t ^ γ) ^ (p - 1))⁻¹ * (ENNReal.ofReal (t ^ γ) ^ (p - 1) * f₀ y) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h1 h2, one_mul]
          _ ≤ (ENNReal.ofReal (t ^ γ) ^ (p - 1))⁻¹ * f₀ y ^ p := by gcongr
      · exact bot_le
    calc ∫⁻ y, f₁ t y ≤ ∫⁻ y, ENNReal.ofReal (t ^ (γ * (1 - p))) * f₀ y ^ p := lintegral_mono hpt
      _ = ENNReal.ofReal (t ^ (γ * (1 - p))) * ∫⁻ y, f₀ y ^ p :=
          lintegral_const_mul _ (hf₀_m.pow_const p)
      _ = ENNReal.ofReal (t ^ (γ * (1 - p))) := by rw [hf₀_norm, mul_one]
  have hf₂_int_le : ∀ t : ℝ, 0 < t → ∫⁻ y, f₂ t y ^ p₂ ≤ ENNReal.ofReal (t ^ (γ * (p₂ - p))) := by
    intro t ht
    have hpt : ∀ y, f₂ t y ^ p₂ ≤ ENNReal.ofReal (t ^ (γ * (p₂ - p))) * f₀ y ^ p := by
      intro y
      simp only [f₂]
      split_ifs with h
      · have hlam_pow : ENNReal.ofReal (t ^ (γ * (p₂ - p))) = ENNReal.ofReal (t ^ γ) ^ (p₂ - p) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]
        rw [hlam_pow]
        calc f₀ y ^ p₂ = f₀ y ^ (p₂ - p) * f₀ y ^ p := by
              rw [← ENNReal.rpow_add_of_nonneg (p₂ - p) p (by linarith) hp_pos.le, sub_add_cancel]
          _ ≤ ENNReal.ofReal (t ^ γ) ^ (p₂ - p) * f₀ y ^ p := by gcongr
      · simp [ENNReal.zero_rpow_of_pos hp₂_pos]
    calc ∫⁻ y, f₂ t y ^ p₂ ≤ ∫⁻ y, ENNReal.ofReal (t ^ (γ * (p₂ - p))) * f₀ y ^ p := lintegral_mono hpt
      _ = ENNReal.ofReal (t ^ (γ * (p₂ - p))) * ∫⁻ y, f₀ y ^ p :=
          lintegral_const_mul _ (hf₀_m.pow_const p)
      _ = ENNReal.ofReal (t ^ (γ * (p₂ - p))) := by rw [hf₀_norm, mul_one]
  have hae_fin : ∀ᵐ x ∂(volume : Measure E), rieszL α f₀ x ≠ ⊤ := by
    rw [ae_iff]
    simp only [not_not]
    have hle_k : ∀ k : ℕ, 1 ≤ k →
        (volume : Measure E) {x | rieszL α f₀ x = ⊤} ≤
          ENNReal.ofReal (C₁ * (k : ℝ) ^ (-q₁) + C₂ * (k : ℝ) ^ (-q₂)) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have hsub : {x : E | rieszL α f₀ x = ⊤} ⊆
          {x : E | ENNReal.ofReal (k : ℝ) < rieszL α (f₁ 1) x} ∪
            {x : E | ENNReal.ofReal (k : ℝ) < rieszL α (f₂ 1) x} := by
        intro x hx
        simp only [mem_ofPred_eq, mem_union] at hx ⊢
        rw [hsplit_f₀ 1 x] at hx
        by_contra h
        push Not at h
        have hlt : rieszL α (f₁ 1) x + rieszL α (f₂ 1) x < ⊤ :=
          ENNReal.add_lt_top.2 ⟨h.1.trans_lt ENNReal.ofReal_lt_top, h.2.trans_lt ENNReal.ofReal_lt_top⟩
        exact hlt.ne hx
      have h1 : ∫⁻ y, f₁ 1 y ≤ 1 := by
        simpa [Real.one_rpow] using hf₁_int_le 1 zero_lt_one
      have h2 : ∫⁻ y, f₂ 1 y ^ p₂ ≤ 1 := by
        simpa [Real.one_rpow] using hf₂_int_le 1 zero_lt_one
      calc (volume : Measure E) {x | rieszL α f₀ x = ⊤}
          ≤ (volume : Measure E) {x | ENNReal.ofReal (k : ℝ) < rieszL α (f₁ 1) x} +
              (volume : Measure E) {x | ENNReal.ofReal (k : ℝ) < rieszL α (f₂ 1) x} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ((k : ℝ) ^ (-q₁)) * (∫⁻ y, f₁ 1 y) ^ q₁ +
              ENNReal.ofReal C₂ * ENNReal.ofReal ((k : ℝ) ^ (-q₂)) *
                (∫⁻ y, f₂ 1 y ^ p₂) ^ (q₂ / p₂) :=
            add_le_add (hweak₁ (f₁ 1) (hf₁_m 1) k hk_pos) (hweak₂ (f₂ 1) (hf₂_m 1) k hk_pos)
        _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ((k : ℝ) ^ (-q₁)) * 1 ^ q₁ +
              ENNReal.ofReal C₂ * ENNReal.ofReal ((k : ℝ) ^ (-q₂)) * 1 ^ (q₂ / p₂) := by
            gcongr
        _ = ENNReal.ofReal (C₁ * (k : ℝ) ^ (-q₁) + C₂ * (k : ℝ) ^ (-q₂)) := by
            rw [ENNReal.one_rpow, ENNReal.one_rpow, mul_one, mul_one,
              ← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul hC₂.le,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C₁ * (k : ℝ) ^ (-q₁) + C₂ * (k : ℝ) ^ (-q₂)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-q₁)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hq₁_pos).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-q₂)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hq₂_pos).comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun k : ℕ ↦ C₁ * (k : ℝ) ^ (-q₁) + C₂ * (k : ℝ) ^ (-q₂)) atTop (𝓝 0) := by
        simpa using (h1.const_mul C₁).add (h2.const_mul C₂)
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h4
    exact le_antisymm (ge_of_tendsto htend (eventually_atTop.2 ⟨1, hle_k⟩)) bot_le
  let F : E → ℝ := fun x ↦ (rieszL α f₀ x).toReal
  have hF_m : Measurable F := (measurable_rieszL α hf₀_m).ennreal_toReal
  have hF_nn : 0 ≤ᵐ[volume] F := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hF_rpow : (fun x ↦ rieszL α f₀ x ^ q) =ᵐ[volume] fun x ↦ ENNReal.ofReal (F x ^ q) := by
    filter_upwards [hae_fin] with x hx
    simp only [F]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
      ENNReal.ofReal_toReal hx]
  rw [lintegral_congr_ae hF_rpow,
    lintegral_rpow_eq_lintegral_meas_lt_mul volume hF_nn hF_m.aemeasurable hq_pos]
  have hexp1 : -q₁ + γ * (1 - p) * (q₁ - 1) + (q - 1) = E₁ - 1 :=
    hls_exp1 hn_pos hnα hp_pos hq_pos hinv_q
  have hexp2 : -q₂ + γ * (p₂ - p) * (q₂ / p₂ - 1) + (q - 1) = -E₂ - 1 :=
    hls_exp2 hp_pos hq_pos hp₂_pos hq₂_pos hinv_q hinv_q₂
  have htail : ∀ t : ℝ, 0 < t →
      (volume : Measure E) {x | t < F x} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) *
          (∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1))) +
        ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) *
          (∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1))) := by
    intro t ht
    have hsub : {x : E | t < F x} ⊆
        {x : E | ENNReal.ofReal (t / 2) < rieszL α (f₁ t) x} ∪
          {x : E | ENNReal.ofReal (t / 2) < rieszL α (f₂ t) x} := by
      intro x hx
      simp only [mem_ofPred_eq, mem_union] at hx ⊢
      have hgt : ENNReal.ofReal t < rieszL α f₀ x := by
        by_cases htop : rieszL α f₀ x = ⊤
        · rw [htop]; exact ENNReal.ofReal_lt_top
        · rwa [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
            (fun h0 ↦ by simp [F, h0] at hx; linarith) htop)]
      rw [hsplit_f₀ t x] at hgt
      by_contra h
      push Not at h
      have hsum : rieszL α (f₁ t) x + rieszL α (f₂ t) x ≤ ENNReal.ofReal t := by
        calc rieszL α (f₁ t) x + rieszL α (f₂ t) x
            ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add h.1 h.2
          _ = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      exact not_lt_of_ge hsum hgt
    have hterm1 : (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₁ t) x} *
        ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) * ∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1)) := by
      have hw := hweak₁ (f₁ t) (hf₁_m t) (t / 2) (half_pos ht)
      have hpow_split : (∫⁻ y, f₁ t y) ^ q₁ = (∫⁻ y, f₁ t y) * (∫⁻ y, f₁ t y) ^ (q₁ - 1) := by
        calc (∫⁻ y, f₁ t y) ^ q₁
            = (∫⁻ y, f₁ t y) ^ ((1 : ℝ) + (q₁ - 1)) := by rw [add_sub_cancel]
          _ = (∫⁻ y, f₁ t y) ^ (1 : ℝ) * (∫⁻ y, f₁ t y) ^ (q₁ - 1) :=
              ENNReal.rpow_add_of_nonneg 1 (q₁ - 1) zero_le_one (by linarith)
          _ = (∫⁻ y, f₁ t y) * (∫⁻ y, f₁ t y) ^ (q₁ - 1) := by rw [ENNReal.rpow_one]
      have hpow_le : (∫⁻ y, f₁ t y) ^ q₁ ≤
          (∫⁻ y, f₁ t y) * ENNReal.ofReal (t ^ (γ * (1 - p) * (q₁ - 1))) := by
        rw [hpow_split]
        gcongr
        calc (∫⁻ y, f₁ t y) ^ (q₁ - 1)
            ≤ ENNReal.ofReal (t ^ (γ * (1 - p))) ^ (q₁ - 1) :=
              ENNReal.rpow_le_rpow (hf₁_int_le t ht) (by linarith)
          _ = ENNReal.ofReal (t ^ (γ * (1 - p) * (q₁ - 1))) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]
      calc (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₁ t) x} *
            ENNReal.ofReal (t ^ (q - 1))
          ≤ (ENNReal.ofReal C₁ * ENNReal.ofReal ((t / 2) ^ (-q₁)) * (∫⁻ y, f₁ t y) ^ q₁) *
              ENNReal.ofReal (t ^ (q - 1)) := by gcongr
        _ ≤ (ENNReal.ofReal C₁ * ENNReal.ofReal ((t / 2) ^ (-q₁)) *
              ((∫⁻ y, f₁ t y) * ENNReal.ofReal (t ^ (γ * (1 - p) * (q₁ - 1))))) *
              ENNReal.ofReal (t ^ (q - 1)) := by gcongr
        _ = ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) *
              ((∫⁻ y, f₁ t y) * ENNReal.ofReal (t ^ (E₁ - 1))) := by
            have ht2 : (t / 2) ^ (-q₁) = (2 : ℝ) ^ q₁ * t ^ (-q₁) := by
              rw [Real.div_rpow ht.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
                neg_neg, mul_comm]
            rw [ht2, ENNReal.ofReal_mul (by positivity)]
            have hmerge : ENNReal.ofReal (t ^ (-q₁)) *
                ENNReal.ofReal (t ^ (γ * (1 - p) * (q₁ - 1))) * ENNReal.ofReal (t ^ (q - 1)) =
                ENNReal.ofReal (t ^ (E₁ - 1)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_add ht, ← Real.rpow_add ht, hexp1]
            rw [ENNReal.ofReal_mul hC₁.le]
            calc ENNReal.ofReal C₁ * (ENNReal.ofReal ((2 : ℝ) ^ q₁) * ENNReal.ofReal (t ^ (-q₁))) *
                  ((∫⁻ y, f₁ t y) * ENNReal.ofReal (t ^ (γ * (1 - p) * (q₁ - 1)))) *
                  ENNReal.ofReal (t ^ (q - 1))
                = (ENNReal.ofReal C₁ * ENNReal.ofReal ((2 : ℝ) ^ q₁)) *
                    ((∫⁻ y, f₁ t y) * (ENNReal.ofReal (t ^ (-q₁)) *
                      ENNReal.ofReal (t ^ (γ * (1 - p) * (q₁ - 1))) *
                      ENNReal.ofReal (t ^ (q - 1)))) := by ring
              _ = _ := by rw [hmerge]
        _ = ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) *
              ∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1)) := by
            rw [lintegral_mul_const _ (hf₁_m t)]
    have hterm2 : (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₂ t) x} *
        ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) *
          ∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)) := by
      have hw := hweak₂ (f₂ t) (hf₂_m t) (t / 2) (half_pos ht)
      have hpow_split : (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂) =
          (∫⁻ y, f₂ t y ^ p₂) * (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂ - 1) := by
        calc (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂)
            = (∫⁻ y, f₂ t y ^ p₂) ^ ((1 : ℝ) + (q₂ / p₂ - 1)) := by rw [add_sub_cancel]
          _ = (∫⁻ y, f₂ t y ^ p₂) ^ (1 : ℝ) * (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂ - 1) :=
              ENNReal.rpow_add_of_nonneg 1 (q₂ / p₂ - 1) zero_le_one (by linarith)
          _ = (∫⁻ y, f₂ t y ^ p₂) * (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂ - 1) := by rw [ENNReal.rpow_one]
      have hpow_le : (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂) ≤
          (∫⁻ y, f₂ t y ^ p₂) * ENNReal.ofReal (t ^ (γ * (p₂ - p) * (q₂ / p₂ - 1))) := by
        rw [hpow_split]
        gcongr
        calc (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂ - 1)
            ≤ ENNReal.ofReal (t ^ (γ * (p₂ - p))) ^ (q₂ / p₂ - 1) :=
              ENNReal.rpow_le_rpow (hf₂_int_le t ht) (by linarith)
          _ = ENNReal.ofReal (t ^ (γ * (p₂ - p) * (q₂ / p₂ - 1))) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]
      calc (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₂ t) x} *
            ENNReal.ofReal (t ^ (q - 1))
          ≤ (ENNReal.ofReal C₂ * ENNReal.ofReal ((t / 2) ^ (-q₂)) *
              (∫⁻ y, f₂ t y ^ p₂) ^ (q₂ / p₂)) *
              ENNReal.ofReal (t ^ (q - 1)) := by gcongr
        _ ≤ (ENNReal.ofReal C₂ * ENNReal.ofReal ((t / 2) ^ (-q₂)) *
              ((∫⁻ y, f₂ t y ^ p₂) * ENNReal.ofReal (t ^ (γ * (p₂ - p) * (q₂ / p₂ - 1))))) *
              ENNReal.ofReal (t ^ (q - 1)) := by gcongr
        _ = ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) *
              ((∫⁻ y, f₂ t y ^ p₂) * ENNReal.ofReal (t ^ (-E₂ - 1))) := by
            have ht2 : (t / 2) ^ (-q₂) = (2 : ℝ) ^ q₂ * t ^ (-q₂) := by
              rw [Real.div_rpow ht.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
                neg_neg, mul_comm]
            rw [ht2, ENNReal.ofReal_mul (by positivity)]
            have hmerge : ENNReal.ofReal (t ^ (-q₂)) *
                ENNReal.ofReal (t ^ (γ * (p₂ - p) * (q₂ / p₂ - 1))) *
                ENNReal.ofReal (t ^ (q - 1)) = ENNReal.ofReal (t ^ (-E₂ - 1)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_add ht, ← Real.rpow_add ht, hexp2]
            rw [ENNReal.ofReal_mul hC₂.le]
            calc ENNReal.ofReal C₂ * (ENNReal.ofReal ((2 : ℝ) ^ q₂) * ENNReal.ofReal (t ^ (-q₂))) *
                  ((∫⁻ y, f₂ t y ^ p₂) * ENNReal.ofReal (t ^ (γ * (p₂ - p) * (q₂ / p₂ - 1)))) *
                  ENNReal.ofReal (t ^ (q - 1))
                = (ENNReal.ofReal C₂ * ENNReal.ofReal ((2 : ℝ) ^ q₂)) *
                    ((∫⁻ y, f₂ t y ^ p₂) * (ENNReal.ofReal (t ^ (-q₂)) *
                      ENNReal.ofReal (t ^ (γ * (p₂ - p) * (q₂ / p₂ - 1))) *
                      ENNReal.ofReal (t ^ (q - 1)))) := by ring
              _ = _ := by rw [hmerge]
        _ = ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) *
              ∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)) := by
            rw [lintegral_mul_const _ ((hf₂_m t).pow_const p₂)]
    calc (volume : Measure E) {x | t < F x} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ((volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₁ t) x} +
            (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₂ t) x}) *
            ENNReal.ofReal (t ^ (q - 1)) := by
          gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
      _ = (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₁ t) x} *
            ENNReal.ofReal (t ^ (q - 1)) +
          (volume : Measure E) {x | ENNReal.ofReal (t / 2) < rieszL α (f₂ t) x} *
            ENNReal.ofReal (t ^ (q - 1)) := add_mul _ _ _
      _ ≤ _ := add_le_add hterm1 hterm2
  have hmeas_g1 : Measurable (fun pr : ℝ × E ↦ f₁ pr.1 pr.2 * ENNReal.ofReal (pr.1 ^ (E₁ - 1))) :=
    (Measurable.ite (measurableSet_lt ((measurable_fst.pow_const γ).ennreal_ofReal)
      (hf₀_m.comp measurable_snd)) (hf₀_m.comp measurable_snd) measurable_const).mul
      ((measurable_fst.pow_const _).ennreal_ofReal)
  have hmeas_g2 : Measurable (fun pr : ℝ × E ↦ f₂ pr.1 pr.2 ^ p₂ * ENNReal.ofReal (pr.1 ^ (-E₂ - 1))) :=
    ((Measurable.ite (measurableSet_le (hf₀_m.comp measurable_snd)
      ((measurable_fst.pow_const γ).ennreal_ofReal))
      (hf₀_m.comp measurable_snd) measurable_const).pow_const p₂).mul
      ((measurable_fst.pow_const _).ennreal_ofReal)
  have hm1_t : Measurable (fun t : ℝ ↦ ∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1))) :=
    hmeas_g1.lintegral_prod_right'
  have hm2_t : Measurable (fun t : ℝ ↦ ∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1))) :=
    hmeas_g2.lintegral_prod_right'
  have hI1_eval : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1)) =
      ENNReal.ofReal E₁⁻¹ := hls_1d_low hγ_pos hp1 hf₀_m hf₀_norm
  have hI2_eval : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)) =
      ENNReal.ofReal E₂⁻¹ := hls_1d_high hγ_pos hp_pos hp_lt_p₂ hf₀_m hf₀_norm
  calc ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), (volume : Measure E) {a | t < F a} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) * (∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1))) +
           ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) * (∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)))) := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using htail t ht
    _ = ENNReal.ofReal q *
          (ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) * (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1))) +
           ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) * (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)))) := by
        congr 1
        have hadd : ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) * (∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1))) +
             ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) * (∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)))) =
            (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C₁ * (2 : ℝ) ^ q₁) * (∫⁻ y, f₁ t y * ENNReal.ofReal (t ^ (E₁ - 1)))) +
            (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C₂ * (2 : ℝ) ^ q₂) * (∫⁻ y, f₂ t y ^ p₂ * ENNReal.ofReal (t ^ (-E₂ - 1)))) :=
          lintegral_add_left (measurable_const.mul hm1_t) _
        rw [hadd, lintegral_const_mul _ hm1_t, lintegral_const_mul _ hm2_t]
    _ = ENNReal.ofReal K_const := by
        rw [hI1_eval, hI2_eval,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hq_pos.le]
        simp only [K_const, div_eq_mul_inv]

/-- Bochner-integral Hardy-Littlewood-Sobolev `MemLp` and `eLpNorm` bound. -/
theorem hls_memLp [Nontrivial E] {α p : ℝ} (hα0 : 0 < α)
    (hp1 : 1 < p) (hpn : p < Module.finrank ℝ E / α) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → ℝ, MemLp f (ENNReal.ofReal p) volume →
      MemLp (fun x ↦ ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * f y)
        (ENNReal.ofReal (1 / (1 / p - α / Module.finrank ℝ E))) volume ∧
      eLpNorm (fun x ↦ ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * f y)
        (ENNReal.ofReal (1 / (1 / p - α / Module.finrank ℝ E))) volume ≤
          (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  have hp_pos : 0 < p := by linarith
  have hαp_lt_n : α * p < n := by rwa [lt_div_iff₀ hα0, mul_comm] at hpn
  set q : ℝ := 1 / (1 / p - α / n)
  have hinv_q_pos : 0 < 1 / p - α / n := by
    rw [sub_pos, div_lt_div_iff₀ hn_pos hp_pos]
    simpa [mul_comm] using hαp_lt_n
  have hq_pos : 0 < q := one_div_pos.2 hinv_q_pos
  obtain ⟨C, hC, hstrong⟩ := strong_type_rieszL (E := E) hα0 hp1 hpn
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hmeas_prod : AEStronglyMeasurable
      (fun xy : E × E ↦ ‖xy.1 - xy.2‖ ^ (α - n) * f xy.2) (volume.prod volume) := by
    have hK : Measurable (fun xy : E × E ↦ ‖xy.1 - xy.2‖ ^ (α - n)) :=
      (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _
    exact hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hmeas_int : AEStronglyMeasurable (fun x ↦ ∫ y, ‖x - y‖ ^ (α - n) * f y) volume :=
    hmeas_prod.integral_prod_right'
  obtain ⟨g, hg_m, hg_ae⟩ := hf.aestronglyMeasurable.enorm
  have hpw : ∀ x : E, ‖∫ y, ‖x - y‖ ^ (α - n) * f y‖ₑ ≤ rieszL α g x := fun x ↦ by
    calc ‖∫ y, ‖x - y‖ ^ (α - n) * f y‖ₑ
        ≤ ∫⁻ y, ‖‖x - y‖ ^ (α - n) * f y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - n)) * ‖f y‖ₑ := by
          refine lintegral_congr fun y ↦ ?_
          rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      _ = rieszL α g x := by
          unfold rieszL
          refine lintegral_congr_ae ?_
          filter_upwards [hg_ae] with y hy using by rw [hy]
  have heLp_le : eLpNorm (fun x ↦ ∫ y, ‖x - y‖ ^ (α - n) * f y) (ENNReal.ofReal q) volume ≤
      (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
    have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
    have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_netop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_netop,
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le]
    calc (∫⁻ x, ‖∫ y, ‖x - y‖ ^ (α - n) * f y‖ₑ ^ q) ^ (1 / q)
        ≤ (∫⁻ x, rieszL α g x ^ q) ^ (1 / q) := by
          gcongr with x; exact hpw x
      _ ≤ (C : ℝ≥0∞) * (∫⁻ y, g y ^ p) ^ (1 / p) := hstrong g hg_m
      _ = (C : ℝ≥0∞) * (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
          congr 2
          refine lintegral_congr_ae ?_
          filter_upwards [hg_ae] with y hy using by rw [hy]
  refine ⟨⟨hmeas_int, ?_⟩, heLp_le⟩
  exact heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)

end HLS

end


open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian

noncomputable section

namespace IBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate derivative along standard orthonormal basis vector `i`. -/
def pderiv (f : E → ℝ) (i : Fin (Module.finrank ℝ E)) (x : E) : ℝ :=
  fderiv ℝ f x ((stdOrthonormalBasis ℝ E) i)

lemma pderiv_eq_deriv_line (f : E → ℝ) (hf : Differentiable ℝ f)
    (i : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv f i x = deriv (fun t : ℝ ↦ f (x + t • (stdOrthonormalBasis ℝ E) i)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (stdOrthonormalBasis ℝ E) i)
      ((stdOrthonormalBasis ℝ E) i) 0 := by
    have hs : HasDerivAt (fun t : ℝ ↦ t • (stdOrthonormalBasis ℝ E) i)
        ((1 : ℝ) • (stdOrthonormalBasis ℝ E) i) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const ((stdOrthonormalBasis ℝ E) i)
    simpa using hs.const_add x
  have h2 : HasDerivAt (fun t : ℝ ↦ f (x + t • (stdOrthonormalBasis ℝ E) i))
      (fderiv ℝ f (x + (0 : ℝ) • (stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i)) 0 :=
    (hf _).hasFDerivAt.comp_hasDerivAt 0 h1
  simpa [pderiv] using h2.deriv.symm

lemma contDiff_pderiv {f : E → ℝ} {m : WithTop ℕ∞} (hf : ContDiff ℝ (m + 1) f)
    (i : Fin (Module.finrank ℝ E)) : ContDiff ℝ m (pderiv f i) := by
  unfold pderiv
  exact (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).contDiff.comp
    (hf.fderiv_right le_rfl)

lemma contDiff_infty_pderiv {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (pderiv f i) :=
  contDiff_pderiv (m := ∞) (by simpa using hf) i

lemma tsupport_pderiv_subset (f : E → ℝ) (i : Fin (Module.finrank ℝ E)) :
    tsupport (pderiv f i) ⊆ tsupport f := by
  have hsub : tsupport (pderiv f i) ⊆ tsupport (fderiv ℝ f) :=
    closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [pderiv, h0]))
      (isClosed_tsupport _)
  exact hsub.trans (tsupport_fderiv_subset ℝ)

lemma hasCompactSupport_pderiv {f : E → ℝ} (hf : HasCompactSupport f)
    (i : Fin (Module.finrank ℝ E)) : HasCompactSupport (pderiv f i) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_pderiv_subset f i)

lemma pderiv_pderiv_eq_bilinear {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv (pderiv f j) i x =
      bilinearIteratedFDerivTwo ℝ f x ((stdOrthonormalBasis ℝ E) i)
        ((stdOrthonormalBasis ℝ E) j) := by
  unfold pderiv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) j)).hasFDerivAt.comp x
    hdiff.hasFDerivAt).fderiv
  change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) j) ∘ fderiv ℝ f) x)
      ((stdOrthonormalBasis ℝ E) i) = _
  rw [hcomp]
  rfl

lemma pderiv_comm {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv (pderiv f j) i x = pderiv (pderiv f i) j x := by
  rw [pderiv_pderiv_eq_bilinear hf, pderiv_pderiv_eq_bilinear hf]
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hsym.eq ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j)

lemma laplacian_eq_sum_pderiv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (Δ f) x = ∑ i, pderiv (pderiv f i) i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_pderiv_eq_bilinear hf, bilinearIteratedFDerivTwo_eq_iteratedFDeriv]

lemma laplacian_eq_sum_bilinear (f : E → ℝ) (x : E) :
    (Δ f) x = ∑ i, bilinearIteratedFDerivTwo ℝ f x
      ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bilinearIteratedFDerivTwo_eq_iteratedFDeriv]

lemma contDiff_laplacian_of_nat {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (k + 2 : ℕ) f) :
    ContDiff ℝ (k : ℕ) (Δ f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast Nat.le_add_left 2 k)
  have heq : Δ f = fun x ↦ ∑ i, pderiv (pderiv f i) i x := funext (laplacian_eq_sum_pderiv hf2)
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ?_
  have hf' : ContDiff ℝ ((((k : WithTop ℕ∞) + 1) + 1)) f := by
    convert hf using 1
    norm_cast
  exact contDiff_pderiv (contDiff_pderiv hf' i) i

lemma contDiff_infty_laplacian {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have heq : Δ f = fun x ↦ ∑ i, pderiv (pderiv f i) i x := funext (laplacian_eq_sum_pderiv hf2)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_infty_pderiv (contDiff_infty_pderiv hf i) i

lemma tsupport_laplacian_subset (f : E → ℝ) :
    tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hnot
  have hnhds : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
  have hlap : Δ f =ᶠ[𝓝 x] Δ (0 : E → ℝ) := InnerProductSpace.laplacian_congr_nhds hnhds
  have hzero : (Δ (0 : E → ℝ)) x = 0 := by
    change (Δ (fun _ : E ↦ (0 : ℝ))) x = 0
    rw [InnerProductSpace.laplacian_const]; rfl
  exact hx (hlap.eq_of_nhds.trans hzero)

lemma hasCompactSupport_laplacian {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f)

lemma pderiv_sum {ι : Type*} (s : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ k ∈ s, Differentiable ℝ (F k)) (i : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv (fun y ↦ ∑ k ∈ s, F k y) i x = ∑ k ∈ s, pderiv (F k) i x := by
  unfold pderiv
  have h : HasFDerivAt (fun y ↦ ∑ k ∈ s, F k y) (∑ k ∈ s, fderiv ℝ (F k) x) x :=
    HasFDerivAt.fun_sum fun k hk ↦ (hF k hk x).hasFDerivAt
  rw [h.fderiv, sum_apply]

lemma pderiv_laplacian {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (i : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv (Δ f) i x = (Δ (pderiv f i)) x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hp2 : ContDiff ℝ 2 (pderiv f i) := contDiff_pderiv (m := 2) (by norm_num; exact hf) i
  rw [show Δ f = fun y ↦ ∑ j, pderiv (pderiv f j) j y from funext (laplacian_eq_sum_pderiv hf2),
    laplacian_eq_sum_pderiv hp2, pderiv_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpj2 : ContDiff ℝ 2 (pderiv f j) := contDiff_pderiv (m := 2) (by norm_num; exact hf) j
    rw [pderiv_comm hpj2 i j x]
    have hEq : pderiv (pderiv f j) i = pderiv (pderiv f i) j := funext (pderiv_comm hf2 i j)
    rw [hEq]
  · intro j _
    exact (contDiff_pderiv (m := 1) (contDiff_pderiv (m := 2) (by norm_num; exact hf) j) j).differentiable
      one_ne_zero

lemma pderiv_mul {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv (fun y ↦ f y * g y) i x = pderiv f i x * g x + f x * pderiv g i x := by
  unfold pderiv
  have h := ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) x) ((stdOrthonormalBasis ℝ E) i) = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma laplacian_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    (Δ (fun y ↦ f y * g y)) x =
      (Δ f) x * g x + 2 * (∑ i, pderiv f i x * pderiv g i x) + f x * (Δ g) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfg2 : ContDiff ℝ 2 (fun y ↦ f y * g y) := hf.mul hg
  rw [laplacian_eq_sum_pderiv hfg2, laplacian_eq_sum_pderiv hf, laplacian_eq_sum_pderiv hg]
  have hterm : ∀ i, pderiv (pderiv (fun y ↦ f y * g y) i) i x =
      pderiv (pderiv f i) i x * g x + 2 * (pderiv f i x * pderiv g i x) +
        f x * pderiv (pderiv g i) i x := by
    intro i
    have hEq : pderiv (fun y ↦ f y * g y) i = fun y ↦ pderiv f i y * g y + f y * pderiv g i y :=
      funext fun y ↦ pderiv_mul hf1 hg1 i y
    have hpf1 : Differentiable ℝ (pderiv f i) :=
      (contDiff_pderiv (m := 1) hf i).differentiable one_ne_zero
    have hpg1 : Differentiable ℝ (pderiv g i) :=
      (contDiff_pderiv (m := 1) hg i).differentiable one_ne_zero
    rw [hEq]
    have hadd : pderiv (fun y ↦ pderiv f i y * g y + f y * pderiv g i y) i x =
        pderiv (fun y ↦ pderiv f i y * g y) i x + pderiv (fun y ↦ f y * pderiv g i y) i x := by
      have hfd : HasFDerivAt (fun y ↦ pderiv f i y * g y + f y * pderiv g i y)
          (fderiv ℝ (fun y ↦ pderiv f i y * g y) x + fderiv ℝ (fun y ↦ f y * pderiv g i y) x) x :=
        ((hpf1 x).mul (hg1 x)).hasFDerivAt.add ((hf1 x).mul (hpg1 x)).hasFDerivAt
      change (fderiv ℝ (fun y ↦ pderiv f i y * g y + f y * pderiv g i y) x)
          ((stdOrthonormalBasis ℝ E) i) = _
      rw [hfd.fderiv, add_apply]
      rfl
    rw [hadd, pderiv_mul hpf1 hg1 i x, pderiv_mul hf1 hpg1 i x]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

section IntegralIBP

variable [MeasurableSpace E] [BorelSpace E]

/-- Integral of a 1D `C¹` compactly supported function's derivative is zero. -/
lemma integral_deriv_eq_zero_of_hasCompactSupport {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ t : ℝ, deriv h t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by positivity
  have hzero : ∀ t, M ≤ |t| → h t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport h := subset_tsupport h hne
    have hle : ‖t‖ ≤ R := mem_closedBall_zero_iff.1 (hR hmem)
    rw [Real.norm_eq_abs] at hle
    have : R < M := lt_of_le_of_lt (le_max_left R 1) (lt_add_one _)
    linarith
  have hderiv_zero : ∀ t, t ∉ Ioc (-M) M → deriv h t = 0 := by
    intro t ht
    have habs : M ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · exact (le_abs_self t).trans' h2.le
    by_cases hstrict : M < |t|
    · have hnhds : h =ᶠ[𝓝 t] 0 := by
        have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hstrict] with s hs using hzero s hs.le
      exact (hnhds.deriv_eq).trans (by simp)
    · have heq : |t| = M := le_antisymm (not_lt.1 hstrict) habs
      have hcont : Continuous (deriv h) := hh.continuous_deriv le_rfl
      rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
      · have htend : Tendsto (fun n : ℕ ↦ M + 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add h0
        have hseq : ∀ n : ℕ, deriv h (M + 1 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hgt : M < |M + 1 / ((n : ℝ) + 1)| := by
            rw [abs_of_pos (by linarith)]; linarith
          have hnhds : h =ᶠ[𝓝 (M + 1 / ((n : ℝ) + 1))] 0 := by
            have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
            filter_upwards [hopen.mem_nhds hgt] with s hs using hzero s hs.le
          exact (hnhds.deriv_eq).trans (by simp)
        have hlim := (hcont.tendsto M).comp htend
        simp_rw [Function.comp_def, hseq] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · have htend : Tendsto (fun n : ℕ ↦ -M - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-M)) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub h0
        have hseq : ∀ n : ℕ, deriv h (-M - 1 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hgt : M < |-M - 1 / ((n : ℝ) + 1)| := by
            rw [abs_of_neg (by linarith)]; linarith
          have hnhds : h =ᶠ[𝓝 (-M - 1 / ((n : ℝ) + 1))] 0 := by
            have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
            filter_upwards [hopen.mem_nhds hgt] with s hs using hzero s hs.le
          exact (hnhds.deriv_eq).trans (by simp)
        have hlim := (hcont.tendsto (-M)).comp htend
        simp_rw [Function.comp_def, hseq] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_zero,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hh.differentiable one_ne_zero x))
      ((hh.continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [hzero M (by rw [abs_of_pos hM_pos]), hzero (-M) (by rw [abs_neg, abs_of_pos hM_pos]), sub_self]

/-- Integral of directional derivative of a `C¹` compactly supported function on `E` is zero. -/
lemma integral_pderiv_eq_zero {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h)
    (i : Fin (Module.finrank ℝ E)) :
    ∫ x : E, pderiv h i x = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ E = m + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let b := stdOrthonormalBasis ℝ E
  let e1 : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)).symm.trans
      b.repr.symm.toContinuousLinearEquiv
  have hmp1 : MeasurePreserving e1 volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ E)))
  let e_fin : Fin (m + 1) ≃ Fin (Module.finrank ℝ E) := finCongr hm.symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (Module.finrank ℝ E) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_fin
  have hmp2 : MeasurePreserving e2 volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin (Module.finrank ℝ E) ↦ (volume : Measure ℝ)) e_fin
  let i' : Fin (m + 1) := e_fin.symm i
  let e3 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i'
  have hmp3 : MeasurePreserving e3.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm
  let Φ : ℝ × (Fin m → ℝ) ≃ᵐ E := e3.symm.trans (e2.trans e1.toHomeomorph.toMeasurableEquiv)
  have hmpΦ : MeasurePreserving Φ volume volume := hmp1.comp (hmp2.comp hmp3)
  have hint_pderiv : Integrable (pderiv h i) volume :=
    (contDiff_pderiv (m := 0) hh i).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv hsupp i)
  have hint_comp : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ pderiv h i (Φ p)) (volume.prod volume) :=
    hmpΦ.integrable_comp_of_integrable hint_pderiv
  rw [← hmpΦ.integral_comp' (g := pderiv h i), Measure.volume_eq_prod, integral_prod_symm _ hint_comp]
  have hslice : ∀ y : Fin m → ℝ, ∫ t : ℝ, pderiv h i (Φ (t, y)) = 0 := by
    intro y
    have hshift : ∀ t : ℝ, Φ (t, y) = Φ (0, y) + t • b i := by
      intro t
      have hcoord : ∀ j : Fin (Module.finrank ℝ E), (e2 (e3.symm (t, y))) j =
          (e2 (e3.symm (0, y))) j + if j = i then t else 0 := by
        intro j
        have happly : ∀ s : ℝ, (e2 (e3.symm (s, y))) j =
            Fin.insertNth (α := fun _ ↦ ℝ) i' s y (e_fin.symm j) := fun s ↦ by
          have := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e_fin
            (Fin.insertNth (α := fun _ ↦ ℝ) i' s y) (e_fin.symm j)
          rw [e_fin.apply_symm_apply] at this
          exact this
        rw [happly t, happly 0]
        by_cases hj : e_fin.symm j = i'
        · have hj' : j = i := by
            have := congrArg e_fin hj
            simpa [i'] using this
          rw [hj, Fin.insertNth_apply_same, Fin.insertNth_apply_same, if_pos hj', zero_add]
        · have hj' : j ≠ i := fun h ↦ hj (by simp [i', h])
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
          rw [← hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, if_neg hj', add_zero]
      have hvec : e2 (e3.symm (t, y)) = e2 (e3.symm (0, y)) + t • Pi.single i 1 := by
        ext j
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          hcoord j]
      have hΦ_eq : ∀ s : ℝ, Φ (s, y) = e1 (e2 (e3.symm (s, y))) := fun _ ↦ rfl
      rw [hΦ_eq t, hΦ_eq 0, hvec, map_add, map_smul]
      congr 2
      change b.repr.symm (WithLp.toLp 2 (Pi.single i 1)) = b i
      apply b.repr.injective
      ext j
      simp [OrthonormalBasis.repr_self]
    have hsmooth : ContDiff ℝ 1 (fun s : ℝ ↦ h (Φ (s, y))) := by
      have hEq : (fun s : ℝ ↦ h (Φ (s, y))) = fun s ↦ h (Φ (0, y) + s • b i) :=
        funext fun s ↦ by rw [hshift s]
      rw [hEq]
      exact hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hfun : (fun t : ℝ ↦ pderiv h i (Φ (t, y))) = deriv (fun t : ℝ ↦ h (Φ (t, y))) := by
      ext t
      have hline : (fun s : ℝ ↦ h (Φ (t, y) + s • b i)) = fun s : ℝ ↦ h (Φ (t + s, y)) := by
        ext s; rw [hshift t, hshift (t + s), add_smul, add_assoc]
      rw [pderiv_eq_deriv_line h (hh.differentiable one_ne_zero) i (Φ (t, y)), hline]
      have h1 : HasDerivAt (fun s : ℝ ↦ h (Φ (s, y)))
          (deriv (fun s : ℝ ↦ h (Φ (s, y))) t) (t + 0) := by
        simpa using (hsmooth.differentiable one_ne_zero t).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ h (Φ (t + s, y)))
          (deriv (fun s : ℝ ↦ h (Φ (s, y))) t) 0 := by
        simpa only [Function.comp_def, mul_one] using h1.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
      exact h2.deriv
    rw [hfun]
    have hcsupp : HasCompactSupport (fun t : ℝ ↦ h (Φ (t, y))) := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + ‖Φ (0, y)‖)) fun t ht ↦ ?_
      by_contra hne
      have hmem : Φ (t, y) ∈ tsupport h := subset_tsupport h hne
      have hle : ‖Φ (t, y)‖ ≤ R := mem_closedBall_zero_iff.1 (hR hmem)
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      have hnorm : |t| ≤ ‖Φ (t, y)‖ + ‖Φ (0, y)‖ := by
        have hsub : t • b i = Φ (t, y) - Φ (0, y) := by rw [hshift t]; abel
        calc |t| = ‖t • b i‖ := by rw [norm_smul, Real.norm_eq_abs, hbi, mul_one]
          _ = ‖Φ (t, y) - Φ (0, y)‖ := by rw [hsub]
          _ ≤ ‖Φ (t, y)‖ + ‖Φ (0, y)‖ := norm_sub_le _ _
      exact ht (mem_closedBall_zero_iff.2 (by rw [Real.norm_eq_abs]; linarith))
    exact integral_deriv_eq_zero_of_hasCompactSupport hsmooth hcsupp
  simp [hslice]

/-- Classical 1st-order integration by parts on `E`. -/
theorem ibp_pderiv {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (i : Fin (Module.finrank ℝ E)) :
    ∫ x : E, f x * pderiv g i x = - ∫ x : E, pderiv f i x * g x := by
  have h1 : Integrable (fun x ↦ f x * pderiv g i x) volume :=
    (hf.continuous.mul (contDiff_pderiv (m := 0) hg i).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pderiv hsupp i).mul_left)
  have h2 : Integrable (fun x ↦ pderiv f i x * g x) volume :=
    ((contDiff_pderiv (m := 0) hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hsupp.mul_left)
  have hzero := integral_pderiv_eq_zero (hf.mul hg) hsupp.mul_left i
  have hprod : pderiv (fun x ↦ f x * g x) i = fun x ↦ pderiv f i x * g x + f x * pderiv g i x :=
    funext fun x ↦ pderiv_mul (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero) i x
  rw [hprod, integral_add h2 h1] at hzero
  linarith

/-- Classical 2nd-order (Green / Laplacian) integration by parts on `E`. -/
theorem ibp_laplacian {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hsupp : HasCompactSupport g) :
    ∫ x : E, f x * (Δ g) x = ∫ x : E, (Δ f) x * g x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hsum_r : ∀ x, f x * (Δ g) x = ∑ i, f x * pderiv (pderiv g i) i x := fun x ↦ by
    rw [laplacian_eq_sum_pderiv hg, Finset.mul_sum]
  have hsum_l : ∀ x, (Δ f) x * g x = ∑ i, pderiv (pderiv f i) i x * g x := fun x ↦ by
    rw [laplacian_eq_sum_pderiv hf, Finset.sum_mul]
  simp_rw [hsum_r, hsum_l]
  rw [integral_finsetSum (s := Finset.univ) (f := fun i x ↦ f x * pderiv (pderiv g i) i x) fun i _ ↦
      (hf.continuous.mul (contDiff_pderiv (m := 0) (contDiff_pderiv (m := 1) hg i) i).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_pderiv (hasCompactSupport_pderiv hsupp i) i).mul_left),
    integral_finsetSum (s := Finset.univ) (f := fun i x ↦ pderiv (pderiv f i) i x * g x) fun i _ ↦
      ((contDiff_pderiv (m := 0) (contDiff_pderiv (m := 1) hf i) i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
        (hsupp.mul_left)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ibp_pderiv hf1 (contDiff_pderiv (m := 1) hg i) (hasCompactSupport_pderiv hsupp i) i,
    ibp_pderiv (contDiff_pderiv (m := 1) hf i) hg1 hsupp i, neg_neg]

end IntegralIBP

end IBP

end


noncomputable section

namespace FundSol

open IBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma pderiv_comp_add_right (f : E → ℝ) (y : E) (i : Fin (Module.finrank ℝ E)) (x : E) :
    pderiv (fun z ↦ f (z + y)) i x = pderiv f i (x + y) := by
  unfold pderiv
  rw [fderiv_comp_add_right]

lemma laplacian_comp_add_right {f : E → ℝ} (hf : ContDiff ℝ 2 f) (y x : E) :
    (Δ (fun z ↦ f (z + y))) x = (Δ f) (x + y) := by
  have hfc : ContDiff ℝ 2 (fun z ↦ f (z + y)) := hf.comp (contDiff_id.add contDiff_const)
  rw [laplacian_eq_sum_pderiv hfc, laplacian_eq_sum_pderiv hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hEq : pderiv (fun z ↦ f (z + y)) i = fun z ↦ pderiv f i (z + y) :=
    funext fun z ↦ pderiv_comp_add_right f y i z
  rw [hEq, pderiv_comp_add_right]

/-- Regularized radial power `(‖x‖² + ε²)ᵖ`. -/
def regPow (p ε : ℝ) (x : E) : ℝ :=
  (‖x‖ ^ 2 + ε ^ 2) ^ p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma regPow_base_pos {ε : ℝ} (hε : ε ≠ 0) (x : E) : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma regPow_nonneg (p ε : ℝ) (x : E) : 0 ≤ regPow p ε x :=
  Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _

omit [FiniteDimensional ℝ E] in
lemma contDiff_regPow (p : ℝ) {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (regPow p ε : E → ℝ) := by
  unfold regPow
  exact ((contDiff_id.norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun x ↦
    (regPow_base_pos hε x).ne'

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_regPow_of_ne (p ε : ℝ) {x : E} (hx : ‖x‖ ^ 2 + ε ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (regPow p ε) x := by
  unfold regPow
  exact (((contDiff_id.norm_sq ℝ).add contDiff_const).contDiffAt).rpow_const_of_ne hx

omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_regPow (p ε : ℝ) {x : E} (hx : ‖x‖ ^ 2 + ε ^ 2 ≠ 0) :
    HasFDerivAt (regPow p ε)
      ((2 * p * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
      simpa only [add_zero] using
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fun_add (hasFDerivAt_const (ε ^ 2) x)
    convert h0 using 1
    rw [two_nsmul, two_smul]
  have h2 := h1.rpow_const (p := p) (Or.inl hx)
  unfold regPow
  convert h2 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

lemma pderiv_regPow (p ε : ℝ) {x : E} (hx : ‖x‖ ^ 2 + ε ^ 2 ≠ 0)
    (i : Fin (Module.finrank ℝ E)) :
    pderiv (regPow p ε) i x =
      2 * p * inner ℝ x ((stdOrthonormalBasis ℝ E) i) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) := by
  unfold pderiv
  rw [(hasFDerivAt_regPow p ε hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

lemma hasFDerivAt_inner_basis (i : Fin (Module.finrank ℝ E)) (x : E) :
    HasFDerivAt (fun y : E ↦ inner ℝ y ((stdOrthonormalBasis ℝ E) i))
      (innerSL ℝ ((stdOrthonormalBasis ℝ E) i)) x := by
  have h : (fun y : E ↦ inner ℝ y ((stdOrthonormalBasis ℝ E) i)) =
      fun y : E ↦ innerSL ℝ ((stdOrthonormalBasis ℝ E) i) y := by
    ext y; simp [real_inner_comm]
  rw [h]
  exact (innerSL ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt

lemma pderiv_pderiv_regPow (p ε : ℝ) {x : E} (hx : ‖x‖ ^ 2 + ε ^ 2 ≠ 0)
    (i j : Fin (Module.finrank ℝ E)) :
    pderiv (pderiv (regPow p ε) i) j x =
      2 * p * (if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) +
      4 * p * (p - 1) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
        inner ℝ x ((stdOrthonormalBasis ℝ E) j) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) := by
  have hopen : IsOpen {y : E | ‖y‖ ^ 2 + ε ^ 2 ≠ 0} :=
    isOpen_ne.preimage ((continuous_norm.pow 2).add continuous_const)
  have hnhds : pderiv (regPow p ε) i =ᶠ[𝓝 x]
      fun y ↦ (2 * p * inner ℝ y ((stdOrthonormalBasis ℝ E) i)) * regPow (p - 1) ε y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact pderiv_regPow p ε hy i
  have hf1 : HasFDerivAt (fun y : E ↦ 2 * p * inner ℝ y ((stdOrthonormalBasis ℝ E) i))
      ((2 * p) • innerSL ℝ ((stdOrthonormalBasis ℝ E) i)) x :=
    (hasFDerivAt_inner_basis i x).const_mul (2 * p)
  have hf2 : HasFDerivAt (regPow (p - 1) ε)
      ((2 * (p - 1) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1 - 1)) • innerSL ℝ x) x :=
    hasFDerivAt_regPow (p - 1) ε hx
  have hprod := hf1.fun_mul hf2
  have hder : fderiv ℝ (pderiv (regPow p ε) i) x = fderiv ℝ
      (fun y ↦ (2 * p * inner ℝ y ((stdOrthonormalBasis ℝ E) i)) * regPow (p - 1) ε y) x :=
    hnhds.fderiv_eq
  change (fderiv ℝ (pderiv (regPow p ε) i) x) ((stdOrthonormalBasis ℝ E) j) = _
  rw [hder, hprod.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, regPow]
  have hortho : inner ℝ ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) =
      if i = j then (1 : ℝ) else 0 := by
    rw [orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ E).orthonormal i j]
  rw [hortho]
  have hsub2 : p - 1 - 1 = p - 2 := by ring
  rw [hsub2]
  ring

lemma laplacian_regPow (p ε : ℝ) {x : E} (hx : ‖x‖ ^ 2 + ε ^ 2 ≠ 0) :
    (Δ (regPow (E := E) p ε)) x =
      2 * p * ((Module.finrank ℝ E : ℝ) + 2 * (p - 1)) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) -
      4 * p * (p - 1) * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) := by
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hx.symm
  have hcd2 : ContDiffAt ℝ 2 (regPow p ε) x :=
    (contDiffAt_regPow_of_ne p ε hx).of_le (WithTop.coe_le_coe.2 le_top)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      iteratedFDeriv ℝ 2 (regPow p ε) x
        ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i] =
        2 * p * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) +
        4 * p * (p - 1) * (inner ℝ x ((stdOrthonormalBasis ℝ E) i)) ^ 2 *
          (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) := by
    intro i
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (regPow p ε)) x :=
      ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    have hEq : pderiv (pderiv (regPow p ε) i) i x =
        bilinearIteratedFDerivTwo ℝ (regPow p ε) x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
      change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i) ∘
          fderiv ℝ (regPow p ε)) x) ((stdOrthonormalBasis ℝ E) i) = _
      rw [hcomp]; rfl
    rw [← hEq, pderiv_pderiv_regPow p ε hx i i]
    simp only [↓reduceIte, mul_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have hparseval : ∑ i : Fin (Module.finrank ℝ E),
      (inner ℝ x ((stdOrthonormalBasis ℝ E) i)) ^ 2 = ‖x‖ ^ 2 := by
    simpa [real_inner_comm] using (stdOrthonormalBasis ℝ E).sum_sq_inner_right x
  rw [hparseval]
  have hsplit_norm : ‖x‖ ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) =
      (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) - ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) := by
    have hrpow : (‖x‖ ^ 2 + ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) = (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) := by
      calc (‖x‖ ^ 2 + ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2)
          = (‖x‖ ^ 2 + ε ^ 2) ^ (1 : ℝ) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) := by rw [Real.rpow_one]
        _ = (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) := by rw [← Real.rpow_add hpos]; congr 1; ring
    linarith [show (‖x‖ ^ 2 + ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) =
      ‖x‖ ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) + ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2) by ring]
  calc (Module.finrank ℝ E : ℝ) * (2 * p * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1)) +
        4 * p * (p - 1) * ‖x‖ ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2)
      = (Module.finrank ℝ E : ℝ) * (2 * p * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1)) +
        4 * p * (p - 1) * (‖x‖ ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2)) := by ring
    _ = (Module.finrank ℝ E : ℝ) * (2 * p * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 1)) +
        4 * p * (p - 1) * ((‖x‖ ^ 2 + ε ^ 2) ^ (p - 1) - ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (p - 2)) := by
        rw [hsplit_norm]
    _ = _ := by ring

lemma laplacian_regPow_E2 {ε : ℝ} (hε : ε ≠ 0) (x : E) :
    (Δ (regPow (E := E) ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε)) x =
      -(Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) * ε ^ 2 *
        (‖x‖ ^ 2 + ε ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) := by
  rw [laplacian_regPow _ _ (regPow_base_pos hε x).ne']
  have h1 : (Module.finrank ℝ E : ℝ) + 2 * ((2 - (Module.finrank ℝ E : ℝ)) / 2 - 1) = 0 := by ring
  have h2 : (2 - (Module.finrank ℝ E : ℝ)) / 2 - 2 = -((Module.finrank ℝ E : ℝ) + 2) / 2 := by ring
  rw [h1, h2]
  ring

lemma laplacian_regPow_E4 {ε : ℝ} (hε : ε ≠ 0) (x : E) :
    (Δ (regPow (E := E) ((4 - (Module.finrank ℝ E : ℝ)) / 2) ε)) x =
      -2 * ((Module.finrank ℝ E : ℝ) - 4) * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε x -
      ((Module.finrank ℝ E : ℝ) - 4) * ((Module.finrank ℝ E : ℝ) - 2) * ε ^ 2 *
        (‖x‖ ^ 2 + ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [laplacian_regPow _ _ (regPow_base_pos hε x).ne']
  unfold regPow
  have h1 : (4 - (Module.finrank ℝ E : ℝ)) / 2 - 1 = (2 - (Module.finrank ℝ E : ℝ)) / 2 := by ring
  have h2 : (4 - (Module.finrank ℝ E : ℝ)) / 2 - 2 = -(Module.finrank ℝ E : ℝ) / 2 := by ring
  rw [h1, h2]
  ring

section FundamentalSolutions

variable [MeasurableSpace E] [BorelSpace E]

/-- Normalization constant for `E₂`. -/
def c2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : ℝ :=
  (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
    ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)

lemma integrable_approxId_kernel :
    Integrable (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) volume :=
  integrable_rpow_neg_one_add_norm_sq (by linarith)

lemma c2_pos (hn : 4 ≤ Module.finrank ℝ E) : 0 < c2 E := by
  unfold c2
  have hn' : (4 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hcont : Continuous (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  have hint_pos : 0 < ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) :=
    integral_pos_of_integrable_nonneg_nonzero hcont integrable_approxId_kernel
      (fun z ↦ Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)
      (x := (0 : E)) (by simp)
  have hfac : 0 < (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) := by nlinarith
  exact mul_pos hfac hint_pos

/-- Fundamental solution `E₂(x) = -c₂⁻¹ ‖x‖^{2 - n}` of `Δ` on `E` (`n ≥ 4`). -/
def E2 (x : E) : ℝ := -(c2 E)⁻¹ * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))

/-- Normalization constant for `E₄` (`n ≥ 5`). -/
def c4 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : ℝ :=
  2 * ((Module.finrank ℝ E : ℝ) - 4) * c2 E

lemma c4_pos (hn : 5 ≤ Module.finrank ℝ E) : 0 < c4 E := by
  unfold c4
  have hn' : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) (by omega)
  nlinarith

/-- Fundamental solution `E₄(x) = c₄⁻¹ ‖x‖^{4 - n}` of `Δ²` on `E` (`n ≥ 5`). -/
def E4 (x : E) : ℝ := (c4 E)⁻¹ * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ))

/-- First partial derivative `∂ᵢ E₄` away from `0`. -/
def dE4 (i : Fin (Module.finrank ℝ E)) (x : E) : ℝ :=
  (c4 E)⁻¹ * (4 - (Module.finrank ℝ E : ℝ)) *
    inner ℝ x ((stdOrthonormalBasis ℝ E) i) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))

/-- First partial derivative `∂ᵢ E₂` away from `0`. -/
def dE2 (i : Fin (Module.finrank ℝ E)) (x : E) : ℝ :=
  -(c2 E)⁻¹ * (2 - (Module.finrank ℝ E : ℝ)) *
    inner ℝ x ((stdOrthonormalBasis ℝ E) i) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))

/-- Second partial derivative `∂ⱼ ∂ᵢ E₄` away from `0`. -/
def ddE4 (i j : Fin (Module.finrank ℝ E)) (x : E) : ℝ :=
  (c4 E)⁻¹ * (4 - (Module.finrank ℝ E : ℝ)) *
    ((if i = j then (1 : ℝ) else 0) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) +
     (2 - (Module.finrank ℝ E : ℝ)) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
       inner ℝ x ((stdOrthonormalBasis ℝ E) j) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_rpow_eq_regPow_zero (p : ℝ) (x : E) :
    ‖x‖ ^ (2 * p) = regPow p 0 x := by
  unfold regPow
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  norm_cast

lemma E2_eq_regPow_zero (x : E) :
    E2 x = -(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) 0 x := by
  unfold E2
  rw [← norm_rpow_eq_regPow_zero]
  congr 2; ring

lemma E4_eq_regPow_zero (x : E) :
    E4 x = (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0 x := by
  unfold E4
  rw [← norm_rpow_eq_regPow_zero]
  congr 2; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma regPow_le_norm_rpow {p : ℝ} (hp : p ≤ 0) (ε : ℝ) {x : E} (hx : x ≠ 0) :
    regPow p ε x ≤ ‖x‖ ^ (2 * p) := by
  rw [norm_rpow_eq_regPow_zero]
  unfold regPow
  have hpos : 0 < ‖x‖ ^ 2 + 0 ^ 2 := by simpa using sq_pos_of_pos (norm_pos_iff.2 hx)
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith [sq_nonneg ε]) hp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tendsto_regPow_zero (p : ℝ) {x : E} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦ regPow p (1 / ((k : ℝ) + 1)) x) atTop (𝓝 (‖x‖ ^ (2 * p))) := by
  rw [norm_rpow_eq_regPow_zero]
  unfold regPow
  have hpos : 0 < ‖x‖ ^ 2 + (0 : ℝ) ^ 2 := by simpa using sq_pos_of_pos (norm_pos_iff.2 hx)
  have hε : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbase : Tendsto (fun k : ℕ ↦ ‖x‖ ^ 2 + ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop
      (𝓝 (‖x‖ ^ 2 + (0 : ℝ) ^ 2)) :=
    tendsto_const_nhds.add (hε.pow 2)
  exact (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto.comp hbase

lemma locallyIntegrable_norm_rpow_neg {β : ℝ} (hn : 1 ≤ Module.finrank ℝ E)
    (hβ : β < Module.finrank ℝ E) :
    LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (-β)) volume := by
  refine locallyIntegrable_of_norm_le_rpow hn hβ (C := 1) ?_
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]

lemma locallyIntegrable_const_mul {f : E → ℝ} (c : ℝ) (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ c * f x) volume :=
  fun x ↦ let ⟨s, hs, h⟩ := hf x; ⟨s, hs, h.const_mul c⟩

lemma locallyIntegrable_E2 (hn : 4 ≤ Module.finrank ℝ E) :
    LocallyIntegrable (E2 : E → ℝ) volume := by
  have h : (E2 : E → ℝ) = fun x ↦ -(c2 E)⁻¹ * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
    ext x; unfold E2; congr 2; ring
  rw [h]
  exact locallyIntegrable_const_mul _
    (locallyIntegrable_norm_rpow_neg (E := E) (β := (Module.finrank ℝ E : ℝ) - 2) (by omega) (by
      have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
      linarith))

lemma locallyIntegrable_E4 (hn : 5 ≤ Module.finrank ℝ E) :
    LocallyIntegrable (E4 : E → ℝ) volume := by
  have h : (E4 : E → ℝ) = fun x ↦ (c4 E)⁻¹ * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 4)) := by
    ext x; unfold E4; congr 2; ring
  rw [h]
  exact locallyIntegrable_const_mul _
    (locallyIntegrable_norm_rpow_neg (E := E) (β := (Module.finrank ℝ E : ℝ) - 4) (by omega) (by
      have : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
      linarith))

lemma abs_dE4_le (hn : 5 ≤ Module.finrank ℝ E) (i : Fin (Module.finrank ℝ E)) (x : E) :
    |dE4 i x| ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ)) := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc4 := c4_pos hn
  have hc4_nn : 0 ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) :=
    mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)
  unfold dE4
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_left, mul_zero, zero_mul, abs_zero]
    exact mul_nonneg hc4_nn (Real.rpow_nonneg (norm_nonneg _) _)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hbi : ‖(stdOrthonormalBasis ℝ E) i‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 i
    have hcs : |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| ≤ ‖x‖ := by
      simpa [hbi] using abs_real_inner_le_norm x ((stdOrthonormalBasis ℝ E) i)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc4),
      abs_of_neg (by linarith : 4 - (Module.finrank ℝ E : ℝ) < 0), neg_sub,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    calc (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| *
            ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))
        ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hc4_nn)
            (Real.rpow_nonneg (norm_nonneg x) _)
      _ = (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ)) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring

lemma locallyIntegrable_dE4 (hn : 5 ≤ Module.finrank ℝ E) (i : Fin (Module.finrank ℝ E)) :
    LocallyIntegrable (dE4 i : E → ℝ) volume := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hm : Measurable (dE4 i : E → ℝ) := by
    unfold dE4
    have hinner : Measurable (fun x : E ↦ inner ℝ x ((stdOrthonormalBasis ℝ E) i)) := by
      have : (fun x : E ↦ inner ℝ x ((stdOrthonormalBasis ℝ E) i)) =
          fun x : E ↦ innerSL ℝ ((stdOrthonormalBasis ℝ E) i) x := by
        ext x; simp [real_inner_comm]
      rw [this]
      exact (innerSL ℝ ((stdOrthonormalBasis ℝ E) i)).continuous.measurable
    exact (measurable_const.mul hinner).mul (continuous_norm.measurable.pow_const _)
  refine locallyIntegrable_of_norm_le_rpow (by omega)
    (α := (Module.finrank ℝ E : ℝ) - 3) (by linarith)
    (C := (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4)) ?_ hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, show -((Module.finrank ℝ E : ℝ) - 3) = 3 - (Module.finrank ℝ E : ℝ) by ring]
  exact abs_dE4_le hn i x

lemma abs_dE2_le (hn : 4 ≤ Module.finrank ℝ E) (i : Fin (Module.finrank ℝ E)) (x : E) :
    |dE2 i x| ≤ (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
  have hn' : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos hn
  have hc2_nn : 0 ≤ (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) :=
    mul_nonneg (inv_nonneg.2 hc2.le) (by linarith)
  unfold dE2
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_left, mul_zero, zero_mul, abs_zero]
    exact mul_nonneg hc2_nn (Real.rpow_nonneg (norm_nonneg _) _)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hbi : ‖(stdOrthonormalBasis ℝ E) i‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 i
    have hcs : |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| ≤ ‖x‖ := by
      simpa [hbi] using abs_real_inner_le_norm x ((stdOrthonormalBasis ℝ E) i)
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
      abs_of_neg (by linarith : 2 - (Module.finrank ℝ E : ℝ) < 0), neg_sub,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    calc (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) * |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| *
            ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))
        ≤ (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hc2_nn)
            (Real.rpow_nonneg (norm_nonneg x) _)
      _ = (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
          rw [← Real.rpow_add hx_pos,
            show (1 : ℝ) + -(Module.finrank ℝ E : ℝ) = 1 - (Module.finrank ℝ E : ℝ) by ring]

lemma abs_ddE4_le (hn : 5 ≤ Module.finrank ℝ E) (i j : Fin (Module.finrank ℝ E)) (x : E) :
    |ddE4 i j x| ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ((Module.finrank ℝ E : ℝ) - 1) *
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc4 := c4_pos hn
  have hc4_nn : 0 ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) :=
    mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)
  unfold ddE4
  by_cases hx : x = 0
  · subst hx
    have h1 : (2 - (Module.finrank ℝ E : ℝ)) ≠ 0 := by linarith
    simp [Real.zero_rpow h1]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hbi : ‖(stdOrthonormalBasis ℝ E) i‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 i
    have hbj : ‖(stdOrthonormalBasis ℝ E) j‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 j
    have hcsi : |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| ≤ ‖x‖ := by
      simpa [hbi] using abs_real_inner_le_norm x ((stdOrthonormalBasis ℝ E) i)
    have hcsj : |inner ℝ x ((stdOrthonormalBasis ℝ E) j)| ≤ ‖x‖ := by
      simpa [hbj] using abs_real_inner_le_norm x ((stdOrthonormalBasis ℝ E) j)
    have hite : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc4),
      abs_of_neg (by linarith : 4 - (Module.finrank ℝ E : ℝ) < 0), neg_sub]
    have htri : |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) +
        (2 - (Module.finrank ℝ E : ℝ)) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
          inner ℝ x ((stdOrthonormalBasis ℝ E) j) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))| ≤
        ((Module.finrank ℝ E : ℝ) - 1) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
      have hterm1 : |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))| ≤
          1 * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        exact mul_le_mul_of_nonneg_right hite (Real.rpow_nonneg (norm_nonneg x) _)
      have hterm2 : |(2 - (Module.finrank ℝ E : ℝ)) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
            inner ℝ x ((stdOrthonormalBasis ℝ E) j) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))| ≤
          ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ * ‖x‖ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_neg (by linarith : 2 - (Module.finrank ℝ E : ℝ) < 0), neg_sub,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        have h12 : ((Module.finrank ℝ E : ℝ) - 2) * |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| ≤
            ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ :=
          mul_le_mul_of_nonneg_left hcsi (by linarith)
        have h123 : ((Module.finrank ℝ E : ℝ) - 2) * |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| *
              |inner ℝ x ((stdOrthonormalBasis ℝ E) j)| ≤
            ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ * ‖x‖ :=
          mul_le_mul h12 hcsj (abs_nonneg _) (mul_nonneg (by linarith) (norm_nonneg x))
        exact mul_le_mul_of_nonneg_right h123 (Real.rpow_nonneg (norm_nonneg x) _)
      have hpow : ‖x‖ * ‖x‖ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) =
          ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
        calc ‖x‖ * ‖x‖ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))
            = ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) := by rw [Real.rpow_two, sq]
          _ = ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
              rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
      calc _ ≤ |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))| +
              |(2 - (Module.finrank ℝ E : ℝ)) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
                inner ℝ x ((stdOrthonormalBasis ℝ E) j) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))| :=
            abs_add_le _ _
        _ ≤ 1 * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) +
              ((Module.finrank ℝ E : ℝ) - 2) * ‖x‖ * ‖x‖ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) :=
            add_le_add hterm1 hterm2
        _ = 1 * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) +
              ((Module.finrank ℝ E : ℝ) - 2) * (‖x‖ * ‖x‖ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))) := by ring
        _ = ((Module.finrank ℝ E : ℝ) - 1) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
            rw [hpow]; ring
    calc (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
            |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) +
              (2 - (Module.finrank ℝ E : ℝ)) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
                inner ℝ x ((stdOrthonormalBasis ℝ E) j) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ))|
        ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
            (((Module.finrank ℝ E : ℝ) - 1) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) :=
          mul_le_mul_of_nonneg_left htri hc4_nn
      _ = _ := by ring

lemma locallyIntegrable_abs {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ |f x|) volume :=
  fun x ↦ by simpa [Real.norm_eq_abs] using (hf x).norm

lemma integrable_mul_of_locallyIntegrable_hasCompactSupport {f g : E → ℝ}
    (hf : LocallyIntegrable f volume) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x ↦ f x * g x) volume := by
  have := hf.integrable_smul_left_of_hasCompactSupport hg_cont hg_supp
  simpa [smul_eq_mul, mul_comm] using this

/-- Sequence limit for the approximate identity `(Δ f_k) * ψ → ψ 0`. -/
lemma tendsto_integral_regPow_E2_mul_laplacian (hn : 4 ≤ Module.finrank ℝ E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Tendsto (fun k : ℕ ↦
      ∫ x : E, (-(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) x) * (Δ ψ) x)
      atTop (𝓝 (ψ 0)) := by
  have hn' : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos hn
  have hε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have heq : ∀ k : ℕ,
      ∫ x : E, (-(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) x) * (Δ ψ) x =
      (c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
        ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) *
          ψ ((1 / ((k : ℝ) + 1)) • z) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := hε_pos k
    let fk : E → ℝ := fun x ↦ -(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε x
    have hfk_cd : ContDiff ℝ 2 fk :=
      (contDiff_regPow _ hε.ne').const_smul (-(c2 E)⁻¹) |>.of_le (WithTop.coe_le_coe.2 le_top)
    have hibp := ibp_laplacian hfk_cd hψ hsupp
    have hlap : ∀ x : E, (Δ fk) x =
        (c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) * ε ^ 2 *
          (‖x‖ ^ 2 + ε ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) := by
      intro x
      have hcd_reg : ContDiffAt ℝ 2 (regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε) x :=
        ((contDiff_regPow _ hε.ne').of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      have hfk_eq : fk = (-(c2 E)⁻¹) • regPow (E := E) ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε := rfl
      have hsm : (Δ fk) x =
          -(c2 E)⁻¹ * (Δ (regPow (E := E) ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε)) x := by
        rw [hfk_eq, InnerProductSpace.laplacian_smul (-(c2 E)⁻¹) hcd_reg, smul_eq_mul]
      rw [hsm, laplacian_regPow_E2 hε.ne']
      ring
    rw [hibp]
    simp_rw [hlap]
    set g : E → ℝ := fun x ↦
      ((c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) * ε ^ 2 *
        (‖x‖ ^ 2 + ε ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) * ψ x
    have hchg := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E)) g ε (hR := hε.le)
    simp only [smul_eq_mul] at hchg
    have hscale : ∫ x : E, g x = ε ^ Module.finrank ℝ E * ∫ z : E, g (ε • z) := by
      have hne : (ε ^ Module.finrank ℝ E) ≠ 0 := (pow_pos hε _).ne'
      rw [hchg]
      field_simp [hne]
    rw [hscale, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [g]
    have hnorm : ‖ε • z‖ ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖z‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow]; ring
    have hrpow : (‖ε • z‖ ^ 2 + ε ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) =
        ε ^ (-((Module.finrank ℝ E : ℝ) + 2)) *
          (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) := by
      rw [hnorm, Real.mul_rpow (sq_nonneg ε) (add_nonneg zero_le_one (sq_nonneg ‖z‖)),
        ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      congr 2; push_cast; ring
    have hε_cancel : ε ^ Module.finrank ℝ E * ε ^ 2 * ε ^ (-((Module.finrank ℝ E : ℝ) + 2)) = 1 := by
      rw [← Real.rpow_natCast ε (Module.finrank ℝ E), ← Real.rpow_natCast ε 2,
        ← Real.rpow_add hε, ← Real.rpow_add hε]
      have : (Module.finrank ℝ E : ℝ) + (2 : ℕ) + -((Module.finrank ℝ E : ℝ) + 2) = 0 := by
        push_cast; ring
      rw [this, Real.rpow_zero]
    rw [hrpow]
    calc ε ^ Module.finrank ℝ E * ((c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) *
            ((Module.finrank ℝ E : ℝ) - 2) * ε ^ 2 *
            (ε ^ (-((Module.finrank ℝ E : ℝ) + 2)) *
              (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) * ψ (ε • z))
        = (c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
            (ε ^ Module.finrank ℝ E * ε ^ 2 * ε ^ (-((Module.finrank ℝ E : ℝ) + 2))) *
            ((1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) * ψ (ε • z)) := by ring
      _ = (c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
            ((1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) * ψ (ε • z)) := by
            rw [hε_cancel, mul_one]
  simp_rw [heq]
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hsupp
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  have hbound_int : Integrable
      (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) * M) volume :=
    integrable_approxId_kernel.mul_const M
  have hlim_int : Tendsto (fun k : ℕ ↦
      ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) *
        ψ ((1 / ((k : ℝ) + 1)) • z))
      atTop (𝓝 (∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) * ψ 0)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) * M)
      (fun k ↦ ?_) hbound_int (fun k ↦ ?_) ?_
    · have hc1 : Continuous (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
          Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
      have hc2 : Continuous (fun z : E ↦ ψ ((1 / ((k : ℝ) + 1)) • z)) :=
        hψ.continuous.comp (continuous_const.smul continuous_id)
      exact (hc1.mul hc2).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)
    · filter_upwards with z
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.smul_const z
      rw [zero_smul] at h0
      exact tendsto_const_nhds.mul ((hψ.continuous.tendsto 0).comp h0)
  have hval : (c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
      ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) * ψ 0 = ψ 0 := by
    rw [integral_mul_const]
    have hdef : (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
        ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) = c2 E := rfl
    calc (c2 E)⁻¹ * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
          ((∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) * ψ 0)
        = (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
          ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) * ψ 0 := by ring
      _ = (c2 E)⁻¹ * c2 E * ψ 0 := by rw [hdef]
      _ = ψ 0 := by rw [inv_mul_cancel₀ hc2.ne', one_mul]
  rw [← hval]
  exact hlim_int.const_mul _

/-- Fundamental solution identity for `E₂` (`n ≥ 4`): `∫ E₂(x - y) Δψ(x) dx = ψ(y)`. -/
theorem integral_E2_mul_laplacian (hn : 4 ≤ Module.finrank ℝ E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) (y : E) :
    ∫ x : E, E2 (x - y) * (Δ ψ) x = ψ y := by
  have hn' : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos hn
  -- Reduce to `y = 0` by translation
  suffices h0 : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x : E, E2 x * (Δ φ) x = φ 0 by
    have hφ_cd : ContDiff ℝ 2 (fun z ↦ ψ (z + y)) := hψ.comp (contDiff_id.add contDiff_const)
    have hφ_supp : HasCompactSupport (fun z ↦ ψ (z + y)) := hsupp.comp_homeomorph (Homeomorph.addRight y)
    have htr := h0 (fun z ↦ ψ (z + y)) hφ_cd hφ_supp
    have hsub : ∫ x : E, E2 (x - y) * (Δ ψ) x = ∫ z : E, E2 z * (Δ (fun w ↦ ψ (w + y))) z := by
      calc ∫ x : E, E2 (x - y) * (Δ ψ) x
          = ∫ z : E, E2 (z + y - y) * (Δ ψ) (z + y) :=
            (integral_add_right_eq_self (fun x ↦ E2 (x - y) * (Δ ψ) x) y).symm
        _ = ∫ z : E, E2 z * (Δ (fun w ↦ ψ (w + y))) z := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            simp [laplacian_comp_add_right hψ y z]
    simpa [hsub] using htr
  intro φ hφ hφ_supp
  have hlim1 := tendsto_integral_regPow_E2_mul_laplacian hn hφ hφ_supp
  have hlap_cont : Continuous (Δ φ) := (contDiff_laplacian_of_nat (k := 0) hφ).continuous
  have hlap_supp : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφ_supp
  have hbound_int : Integrable (fun x : E ↦ |E2 x| * |(Δ φ) x|) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport
      (locallyIntegrable_abs (locallyIntegrable_E2 hn)) hlap_cont.abs hlap_supp.abs
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [ae_iff]; simp
  have hlim2 : Tendsto (fun k : ℕ ↦
      ∫ x : E, (-(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) x) * (Δ φ) x)
      atTop (𝓝 (∫ x : E, E2 x * (Δ φ) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |E2 x| * |(Δ φ) x|)
      (fun k ↦ ?_) hbound_int (fun k ↦ ?_) ?_
    · have hcont : Continuous (fun x : E ↦ -(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) x) :=
        continuous_const.mul ((contDiff_regPow _ (by positivity)).continuous)
      exact (hcont.mul hlap_cont).aestronglyMeasurable
    · filter_upwards [hae_ne] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
        abs_of_nonneg (regPow_nonneg _ _ _)]
      have hle : regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x ≤
          ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
          regPow_le_norm_rpow (p := (2 - (Module.finrank ℝ E : ℝ)) / 2) (by linarith)
            (1 / ((k : ℝ) + 1)) hx
      have hE2_abs : |E2 x| = (c2 E)⁻¹ * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
        unfold E2
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      rw [hE2_abs]
      gcongr
    · filter_upwards [hae_ne] with x hx
      have ht := tendsto_regPow_zero ((2 - (Module.finrank ℝ E : ℝ)) / 2) hx
      rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at ht
      exact (ht.const_mul (-(c2 E)⁻¹)).mul_const ((Δ φ) x)
  exact tendsto_nhds_unique hlim2 hlim1

/-- Fundamental solution identity for `E₄` (`n ≥ 5`): `∫ E₄(x - y) Δ²ψ(x) dx = ψ(y)`. -/
theorem integral_E4_mul_biharmonic (hn : 5 ≤ Module.finrank ℝ E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 4 ψ) (hsupp : HasCompactSupport ψ) (y : E) :
    ∫ x : E, E4 (x - y) * (Δ (Δ ψ)) x = ψ y := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) (by omega)
  have hc4 := c4_pos hn
  suffices h0 : ∀ φ : E → ℝ, ContDiff ℝ 4 φ → HasCompactSupport φ →
      ∫ x : E, E4 x * (Δ (Δ φ)) x = φ 0 by
    have hφ_cd : ContDiff ℝ 4 (fun z ↦ ψ (z + y)) := hψ.comp (contDiff_id.add contDiff_const)
    have hφ_supp : HasCompactSupport (fun z ↦ ψ (z + y)) := hsupp.comp_homeomorph (Homeomorph.addRight y)
    have htr := h0 (fun z ↦ ψ (z + y)) hφ_cd hφ_supp
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
    have hlap_cd : ContDiff ℝ 2 (Δ ψ) := contDiff_laplacian_of_nat (k := 2) hψ
    have hsub : ∫ x : E, E4 (x - y) * (Δ (Δ ψ)) x =
        ∫ z : E, E4 z * (Δ (Δ (fun w ↦ ψ (w + y)))) z := by
      calc ∫ x : E, E4 (x - y) * (Δ (Δ ψ)) x
          = ∫ z : E, E4 (z + y - y) * (Δ (Δ ψ)) (z + y) :=
            (integral_add_right_eq_self (fun x ↦ E4 (x - y) * (Δ (Δ ψ)) x) y).symm
        _ = ∫ z : E, E4 z * (Δ (Δ (fun w ↦ ψ (w + y)))) z := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            have h1 : Δ (fun w ↦ ψ (w + y)) = fun w ↦ (Δ ψ) (w + y) :=
              funext fun w ↦ laplacian_comp_add_right hψ2 y w
            simp [h1, laplacian_comp_add_right hlap_cd y z]
    simpa [hsub] using htr
  intro φ hφ hφ_supp
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hlap_cd : ContDiff ℝ 2 (Δ φ) := contDiff_laplacian_of_nat (k := 2) hφ
  have hlap_cont : Continuous (Δ φ) := hlap_cd.continuous
  have hlap_supp : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφ_supp
  have hbi_cont : Continuous (Δ (Δ φ)) := (contDiff_laplacian_of_nat (k := 0) hlap_cd).continuous
  have hbi_supp : HasCompactSupport (Δ (Δ φ)) := hasCompactSupport_laplacian hlap_supp
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [ae_iff]; simp
  -- Step 1: LHS limit via DCT
  have hbound_E4 : Integrable (fun x : E ↦ |E4 x| * |(Δ (Δ φ)) x|) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport
      (locallyIntegrable_abs (locallyIntegrable_E4 hn)) hbi_cont.abs hbi_supp.abs
  have hlim_lhs : Tendsto (fun k : ℕ ↦
      ∫ x : E, ((c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) x) * (Δ (Δ φ)) x)
      atTop (𝓝 (∫ x : E, E4 x * (Δ (Δ φ)) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |E4 x| * |(Δ (Δ φ)) x|)
      (fun k ↦ ?_) hbound_E4 (fun k ↦ ?_) ?_
    · have hcont : Continuous (fun x : E ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) x) :=
        continuous_const.mul ((contDiff_regPow _ (by positivity)).continuous)
      exact (hcont.mul hbi_cont).aestronglyMeasurable
    · filter_upwards [hae_ne] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc4),
        abs_of_nonneg (regPow_nonneg _ _ _)]
      have hle : regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x ≤
          ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
          regPow_le_norm_rpow (p := (4 - (Module.finrank ℝ E : ℝ)) / 2) (by linarith)
            (1 / ((k : ℝ) + 1)) hx
      have hE4_abs : |E4 x| = (c4 E)⁻¹ * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        unfold E4
        rw [abs_mul, abs_of_pos (inv_pos.2 hc4),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      rw [hE4_abs]
      gcongr
    · filter_upwards [hae_ne] with x hx
      have ht := tendsto_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2) hx
      rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at ht
      exact (ht.const_mul (c4 E)⁻¹).mul_const ((Δ (Δ φ)) x)
  -- Step 2: IBP identity for each `k`
  have hibp_k : ∀ k : ℕ,
      ∫ x : E, ((c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) x) * (Δ (Δ φ)) x =
      (∫ x : E, (-(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) x) * (Δ φ) x) -
      (((Module.finrank ℝ E : ℝ) - 2) / (2 * c2 E)) *
        ∫ x : E, ((1 / ((k : ℝ) + 1)) ^ 2 *
          (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * (Δ φ) x := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let gk : E → ℝ := fun x ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) ε x
    have hgk_cd : ContDiff ℝ 2 gk :=
      ((contDiff_regPow _ hε.ne').const_smul (c4 E)⁻¹).of_le (WithTop.coe_le_coe.2 le_top)
    rw [ibp_laplacian hgk_cd hlap_cd hlap_supp]
    have hlap : ∀ x : E, (Δ gk) x * (Δ φ) x =
        (-(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε x) * (Δ φ) x -
        (((Module.finrank ℝ E : ℝ) - 2) / (2 * c2 E)) *
          ((ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * (Δ φ) x) := by
      intro x
      have hcd_reg : ContDiffAt ℝ 2 (regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) ε) x :=
        ((contDiff_regPow _ hε.ne').of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      have hgk_eq : gk = (c4 E)⁻¹ • regPow (E := E) ((4 - (Module.finrank ℝ E : ℝ)) / 2) ε := rfl
      have hsm : (Δ gk) x =
          (c4 E)⁻¹ * (Δ (regPow (E := E) ((4 - (Module.finrank ℝ E : ℝ)) / 2) ε)) x := by
        rw [hgk_eq, InnerProductSpace.laplacian_smul (c4 E)⁻¹ hcd_reg, smul_eq_mul]
      rw [hsm, laplacian_regPow_E4 hε.ne']
      unfold c4
      have hn4 : (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
      field_simp [hn4, hc2.ne']
    simp_rw [hlap]
    have hi1 : Integrable (fun x : E ↦
        (-(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) ε x) * (Δ φ) x) volume :=
      ((continuous_const.mul (contDiff_regPow _ hε.ne').continuous).mul hlap_cont).integrable_of_hasCompactSupport
        hlap_supp.mul_left
    have hi2 : Integrable (fun x : E ↦
        (((Module.finrank ℝ E : ℝ) - 2) / (2 * c2 E)) *
          ((ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * (Δ φ) x)) volume := by
      have hc_err : Continuous (fun x : E ↦ ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
        continuous_const.mul ((contDiff_regPow _ hε.ne').continuous)
      exact ((continuous_const.mul (hc_err.mul hlap_cont)).integrable_of_hasCompactSupport
        (hlap_supp.mul_left.mul_left))
    rw [integral_sub hi1 hi2, integral_const_mul]
  -- Step 3: Remainder integral tends to 0 via DCT
  have hbound_rem : Integrable (fun x : E ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * |(Δ φ) x|) volume := by
    have hli : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) volume := by
      have : (fun x : E ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) =
          fun x : E ↦ ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by ext x; congr 1; ring
      rw [this]
      exact locallyIntegrable_norm_rpow_neg (by omega) (by linarith)
    exact integrable_mul_of_locallyIntegrable_hasCompactSupport hli hlap_cont.abs hlap_supp.abs
  have hlim_rem : Tendsto (fun k : ℕ ↦
      ∫ x : E, ((1 / ((k : ℝ) + 1)) ^ 2 *
        (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * (Δ φ) x)
      atTop (𝓝 0) := by
    have hzero : ∫ _ : E, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * |(Δ φ) x|)
      (fun k ↦ ?_) hbound_rem (fun k ↦ ?_) ?_
    · have hcont : Continuous (fun x : E ↦
          (1 / ((k : ℝ) + 1)) ^ 2 *
            (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
        continuous_const.mul ((contDiff_regPow _ (by positivity)).continuous)
      exact (hcont.mul hlap_cont).aestronglyMeasurable
    · filter_upwards [hae_ne] with x hx
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hbase_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := regPow_base_pos hε.ne' x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hε),
        abs_of_nonneg (Real.rpow_nonneg hbase_pos.le _)]
      have hfrac : ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤
          ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
        have hsplit : (‖x‖ ^ 2 + ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
            (‖x‖ ^ 2 + ε ^ 2)⁻¹ * (‖x‖ ^ 2 + ε ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2) := by
          rw [← Real.rpow_neg_one (‖x‖ ^ 2 + ε ^ 2), ← Real.rpow_add hbase_pos]
          congr 1; ring
        rw [hsplit, ← mul_assoc]
        have hratio : ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hbase_pos]
          linarith [sq_nonneg ‖x‖]
        have hreg : (‖x‖ ^ 2 + ε ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2) ≤
            ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
          simpa [regPow, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
            regPow_le_norm_rpow (p := (2 - (Module.finrank ℝ E : ℝ)) / 2) (by linarith) ε hx
        calc ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2)⁻¹ *
              (‖x‖ ^ 2 + ε ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2)
            ≤ 1 * (‖x‖ ^ 2 + ε ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2) := by
              gcongr
          _ ≤ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by simpa using hreg
      gcongr
    · filter_upwards [hae_ne] with x hx
      have hε : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht := tendsto_regPow_zero (-(Module.finrank ℝ E : ℝ) / 2) hx
      have hprod := ((hε.pow 2).mul ht).mul_const ((Δ φ) x)
      simpa [regPow] using hprod
  -- Step 4: Combine limits
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      ∫ x : E, ((c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) x) * (Δ (Δ φ)) x)
      atTop (𝓝 (φ 0)) := by
    simp_rw [hibp_k]
    have h1 := tendsto_integral_regPow_E2_mul_laplacian (by omega) hφ2 hφ_supp
    have h2 := hlim_rem.const_mul (((Module.finrank ℝ E : ℝ) - 2) / (2 * c2 E))
    simpa using h1.sub h2
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Fundamental solution identity for `∂ᵢ E₄` (`n ≥ 5`): `∫ (∂ᵢ E₄)(x - y) Δ²ψ(x) dx = -∂ᵢψ(y)`. -/
theorem integral_dE4_mul_biharmonic (hn : 5 ≤ Module.finrank ℝ E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 5 ψ) (hsupp : HasCompactSupport ψ)
    (i : Fin (Module.finrank ℝ E)) (y : E) :
    ∫ x : E, dE4 i (x - y) * (Δ (Δ ψ)) x = - pderiv ψ i y := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc4 := c4_pos hn
  suffices h0 : ∀ φ : E → ℝ, ContDiff ℝ 5 φ → HasCompactSupport φ →
      ∫ x : E, dE4 i x * (Δ (Δ φ)) x = - pderiv φ i 0 by
    have hφ_cd : ContDiff ℝ 5 (fun z ↦ ψ (z + y)) := hψ.comp (contDiff_id.add contDiff_const)
    have hφ_supp : HasCompactSupport (fun z ↦ ψ (z + y)) := hsupp.comp_homeomorph (Homeomorph.addRight y)
    have htr := h0 (fun z ↦ ψ (z + y)) hφ_cd hφ_supp
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
    have hlap_cd : ContDiff ℝ 2 (Δ ψ) := contDiff_laplacian_of_nat (k := 2) (hψ.of_le (by norm_num))
    have hsub : ∫ x : E, dE4 i (x - y) * (Δ (Δ ψ)) x =
        ∫ z : E, dE4 i z * (Δ (Δ (fun w ↦ ψ (w + y)))) z := by
      calc ∫ x : E, dE4 i (x - y) * (Δ (Δ ψ)) x
          = ∫ z : E, dE4 i (z + y - y) * (Δ (Δ ψ)) (z + y) :=
            (integral_add_right_eq_self (fun x ↦ dE4 i (x - y) * (Δ (Δ ψ)) x) y).symm
        _ = ∫ z : E, dE4 i z * (Δ (Δ (fun w ↦ ψ (w + y)))) z := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            have h1 : Δ (fun w ↦ ψ (w + y)) = fun w ↦ (Δ ψ) (w + y) :=
              funext fun w ↦ laplacian_comp_add_right hψ2 y w
            simp [h1, laplacian_comp_add_right hlap_cd y z]
    rw [hsub, htr, pderiv_comp_add_right, zero_add]
  intro φ hφ hφ_supp
  have hlap_cd3 : ContDiff ℝ 3 (Δ φ) := contDiff_laplacian_of_nat (k := 3) hφ
  have hbi_cd1 : ContDiff ℝ 1 (Δ (Δ φ)) := contDiff_laplacian_of_nat (k := 1) hlap_cd3
  have hbi_cont : Continuous (Δ (Δ φ)) := hbi_cd1.continuous
  have hbi_supp : HasCompactSupport (Δ (Δ φ)) :=
    hasCompactSupport_laplacian (hasCompactSupport_laplacian hφ_supp)
  have hpφ_cd4 : ContDiff ℝ 4 (pderiv φ i) := contDiff_pderiv (m := 4) (hφ.of_le (by norm_num)) i
  have hpφ_supp : HasCompactSupport (pderiv φ i) := hasCompactSupport_pderiv hφ_supp i
  have hcomm_bi : pderiv (Δ (Δ φ)) i = Δ (Δ (pderiv φ i)) := by
    ext x
    rw [pderiv_laplacian hlap_cd3 i x]
    have h1 : pderiv (Δ φ) i = Δ (pderiv φ i) := funext fun z ↦ pderiv_laplacian (hφ.of_le (by norm_num)) i z
    rw [h1]
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [ae_iff]; simp
  -- Step 1: LHS limit via DCT
  have hbound_dE4 : Integrable (fun x : E ↦
      ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ))) *
        |(Δ (Δ φ)) x|) volume := by
    have hli : LocallyIntegrable (fun x : E ↦
        (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ))) volume := by
      have : (fun x : E ↦ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
          ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ))) =
          fun x : E ↦ ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4)) *
            ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 3)) := by ext x; congr 2; ring
      rw [this]
      exact locallyIntegrable_const_mul _
        (locallyIntegrable_norm_rpow_neg (E := E) (β := (Module.finrank ℝ E : ℝ) - 3)
          (by omega) (by linarith))
    exact integrable_mul_of_locallyIntegrable_hasCompactSupport hli hbi_cont.abs hbi_supp.abs
  have hlim_lhs : Tendsto (fun k : ℕ ↦
      ∫ x : E, pderiv (fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) z) i x * (Δ (Δ φ)) x)
      atTop (𝓝 (∫ x : E, dE4 i x * (Δ (Δ φ)) x)) := by
    have hp_eq : ∀ (k : ℕ) (x : E),
        pderiv (fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) z) i x =
        (c4 E)⁻¹ * (4 - (Module.finrank ℝ E : ℝ)) * inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
          regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x := by
      intro k x
      have hε : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
      have h1 : pderiv (fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) z) i x =
          (c4 E)⁻¹ * pderiv (regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1))) i x := by
        unfold pderiv
        have hf := ((contDiff_regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) hε).differentiable
            (by simp) x).hasFDerivAt.const_mul (c4 E)⁻¹
        rw [hf.fderiv, smul_apply, smul_eq_mul]
      rw [h1, pderiv_regPow _ _ (regPow_base_pos hε x).ne' i]
      unfold regPow
      have hsub : (4 - (Module.finrank ℝ E : ℝ)) / 2 - 1 = (2 - (Module.finrank ℝ E : ℝ)) / 2 := by ring
      rw [hsub]; ring
    simp_rw [hp_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ))) *
        |(Δ (Δ φ)) x|)
      (fun k ↦ ?_) hbound_dE4 (fun k ↦ ?_) ?_
    · have hc_in : Continuous (fun x : E ↦ inner ℝ x ((stdOrthonormalBasis ℝ E) i)) := by
        have : (fun x : E ↦ inner ℝ x ((stdOrthonormalBasis ℝ E) i)) =
            fun x : E ↦ innerSL ℝ ((stdOrthonormalBasis ℝ E) i) x := by ext x; simp [real_inner_comm]
        rw [this]; exact (innerSL ℝ ((stdOrthonormalBasis ℝ E) i)).continuous
      have hc : Continuous (fun x : E ↦ (c4 E)⁻¹ * (4 - (Module.finrank ℝ E : ℝ)) *
          inner ℝ x ((stdOrthonormalBasis ℝ E) i) *
          regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x) :=
        ((continuous_const.mul hc_in).mul (contDiff_regPow _ (by positivity)).continuous)
      exact (hc.mul hbi_cont).aestronglyMeasurable
    · filter_upwards [hae_ne] with x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hbi : ‖(stdOrthonormalBasis ℝ E) i‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 i
      have hcs : |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| ≤ ‖x‖ := by
        simpa [hbi] using abs_real_inner_le_norm x ((stdOrthonormalBasis ℝ E) i)
      have hreg : regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x ≤
          ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
          regPow_le_norm_rpow (p := (2 - (Module.finrank ℝ E : ℝ)) / 2) (by linarith)
            (1 / ((k : ℝ) + 1)) hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.2 hc4),
        abs_of_neg (by linarith : 4 - (Module.finrank ℝ E : ℝ) < 0), neg_sub,
        abs_of_nonneg (regPow_nonneg _ _ _)]
      have hc4_nn : 0 ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) :=
        mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)
      have hfac : (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
            |inner ℝ x ((stdOrthonormalBasis ℝ E) i)| *
            regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x ≤
          (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ)) := by
        calc _ ≤ (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ *
                ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcs hc4_nn) hreg
                (regPow_nonneg _ _ _) (mul_nonneg hc4_nn (norm_nonneg x))
          _ = (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
                (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ)) := by
              rw [← Real.rpow_add hx_pos]; congr 2; ring
      gcongr
    · filter_upwards [hae_ne] with x hx
      have ht := tendsto_regPow_zero ((2 - (Module.finrank ℝ E : ℝ)) / 2) hx
      rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at ht
      exact (ht.const_mul _).mul_const ((Δ (Δ φ)) x)
  -- Step 2: IBP + RHS limit via DCT and `integral_E4_mul_biharmonic`
  have hibp_eq : ∀ k : ℕ,
      ∫ x : E, pderiv (fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) z) i x * (Δ (Δ φ)) x =
      - ∫ x : E, ((c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) x) * (Δ (Δ (pderiv φ i))) x := by
    intro k
    have hgk_cd : ContDiff ℝ 1 (fun z : E ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) z) :=
      ((contDiff_regPow (E := E) ((4 - (Module.finrank ℝ E : ℝ)) / 2) (by positivity)).const_smul
        (c4 E)⁻¹).of_le (WithTop.coe_le_coe.2 le_top)
    have h := ibp_pderiv hgk_cd hbi_cd1 hbi_supp i
    rw [hcomm_bi] at h
    linarith
  have hbi_p_cont : Continuous (Δ (Δ (pderiv φ i))) :=
    (contDiff_laplacian_of_nat (k := 0) (contDiff_laplacian_of_nat (k := 2) hpφ_cd4)).continuous
  have hbi_p_supp : HasCompactSupport (Δ (Δ (pderiv φ i))) :=
    hasCompactSupport_laplacian (hasCompactSupport_laplacian hpφ_supp)
  have hbound_E4 : Integrable (fun x : E ↦ |E4 x| * |(Δ (Δ (pderiv φ i))) x|) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport
      (locallyIntegrable_abs (locallyIntegrable_E4 hn)) hbi_p_cont.abs hbi_p_supp.abs
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      ∫ x : E, pderiv (fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
        (1 / ((k : ℝ) + 1)) z) i x * (Δ (Δ φ)) x)
      atTop (𝓝 (- ∫ x : E, E4 x * (Δ (Δ (pderiv φ i))) x)) := by
    simp_rw [hibp_eq]
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |E4 x| * |(Δ (Δ (pderiv φ i))) x|)
      (fun k ↦ ?_) hbound_E4 (fun k ↦ ?_) ?_
    · have hcont : Continuous (fun x : E ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2)
          (1 / ((k : ℝ) + 1)) x) :=
        continuous_const.mul ((contDiff_regPow _ (by positivity)).continuous)
      exact (hcont.mul hbi_p_cont).aestronglyMeasurable
    · filter_upwards [hae_ne] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc4),
        abs_of_nonneg (regPow_nonneg _ _ _)]
      have hle : regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) (1 / ((k : ℝ) + 1)) x ≤
          ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
          regPow_le_norm_rpow (p := (4 - (Module.finrank ℝ E : ℝ)) / 2) (by linarith)
            (1 / ((k : ℝ) + 1)) hx
      have hE4_abs : |E4 x| = (c4 E)⁻¹ * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        unfold E4
        rw [abs_mul, abs_of_pos (inv_pos.2 hc4),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      rw [hE4_abs]
      gcongr
    · filter_upwards [hae_ne] with x hx
      have ht := tendsto_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2) hx
      rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at ht
      exact (ht.const_mul (c4 E)⁻¹).mul_const ((Δ (Δ (pderiv φ i))) x)
  have hval := integral_E4_mul_biharmonic hn hpφ_cd4 hpφ_supp 0
  simp only [sub_zero] at hval
  rw [hval] at hlim_rhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Away from `0`, `E₂` is smooth with derivative `dE2`. -/
lemma contDiffAt_E2_of_ne {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (E2 : E → ℝ) x := by
  have h : (E2 : E → ℝ) = fun z ↦ -(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) 0 z :=
    funext E2_eq_regPow_zero
  rw [h]
  exact contDiffAt_const.mul (contDiffAt_regPow_of_ne _ 0 (by simpa using sq_pos_of_pos (norm_pos_iff.2 hx) |>.ne'))

lemma pderiv_E2_of_ne {x : E} (hx : x ≠ 0) (i : Fin (Module.finrank ℝ E)) :
    pderiv E2 i x = dE2 i x := by
  have h : (E2 : E → ℝ) = fun z ↦ -(c2 E)⁻¹ * regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) 0 z :=
    funext E2_eq_regPow_zero
  have hne : ‖x‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using (sq_pos_of_pos (norm_pos_iff.2 hx)).ne'
  rw [h]
  unfold pderiv
  have hf := (hasFDerivAt_regPow ((2 - (Module.finrank ℝ E : ℝ)) / 2) 0 hne).const_mul (-(c2 E)⁻¹)
  rw [hf.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hrpow : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2 - 1) =
      ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
    have h1 := norm_rpow_eq_regPow_zero ((2 - (Module.finrank ℝ E : ℝ)) / 2 - 1) x
    unfold regPow at h1
    rw [← h1]; congr 1; ring
  rw [hrpow]; unfold dE2; ring

/-- Away from `0`, `E₄` is smooth with `∂ᵢ E₄ = dE4 i`, `∂ⱼ ∂ᵢ E₄ = ddE4 i j`, `Δ E₄ = E₂`. -/
lemma contDiffAt_E4_of_ne {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (E4 : E → ℝ) x := by
  have h : (E4 : E → ℝ) = fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0 z :=
    funext E4_eq_regPow_zero
  rw [h]
  exact contDiffAt_const.mul (contDiffAt_regPow_of_ne _ 0 (by simpa using (sq_pos_of_pos (norm_pos_iff.2 hx)).ne'))

lemma pderiv_E4_of_ne {x : E} (hx : x ≠ 0) (i : Fin (Module.finrank ℝ E)) :
    pderiv E4 i x = dE4 i x := by
  have h : (E4 : E → ℝ) = fun z ↦ (c4 E)⁻¹ * regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0 z :=
    funext E4_eq_regPow_zero
  have hne : ‖x‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using (sq_pos_of_pos (norm_pos_iff.2 hx)).ne'
  rw [h]
  unfold pderiv
  have hf := (hasFDerivAt_regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0 hne).const_mul (c4 E)⁻¹
  rw [hf.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hrpow : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) =
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    have h1 := norm_rpow_eq_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) x
    unfold regPow at h1
    rw [← h1]; congr 1; ring
  rw [hrpow]; unfold dE4; ring

lemma pderiv_dE4_of_ne {x : E} (hx : x ≠ 0) (i j : Fin (Module.finrank ℝ E)) :
    pderiv (dE4 i) j x = ddE4 i j x := by
  have hne : ‖x‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using (sq_pos_of_pos (norm_pos_iff.2 hx)).ne'
  have hnhds : dE4 i =ᶠ[𝓝 x]
      fun z ↦ (c4 E)⁻¹ * pderiv (regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0) i z := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    have hne' : ‖z‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using (sq_pos_of_pos (norm_pos_iff.2 hz)).ne'
    rw [pderiv_regPow _ _ hne' i]
    have hrpow : (‖z‖ ^ 2 + (0 : ℝ) ^ 2) ^ ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) =
        ‖z‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
      have h1 := norm_rpow_eq_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) z
      unfold regPow at h1; rw [← h1]; congr 1; ring
    rw [hrpow]; unfold dE4; ring
  have hcd2 : ContDiffAt ℝ 2 (regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0) x :=
    (contDiffAt_regPow_of_ne _ 0 hne).of_le (WithTop.coe_le_coe.2 le_top)
  have hdiff : DifferentiableAt ℝ (pderiv (regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0) i) x := by
    have h1 := (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp x
      h1.hasFDerivAt).differentiableAt
  unfold pderiv
  rw [hnhds.fderiv_eq, (hdiff.hasFDerivAt.const_mul (c4 E)⁻¹).fderiv, smul_apply, smul_eq_mul]
  change (c4 E)⁻¹ * pderiv (pderiv (regPow ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0) i) j x = _
  rw [pderiv_pderiv_regPow _ _ hne i j]
  have hr1 : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) =
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    have h1 := norm_rpow_eq_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) x
    unfold regPow at h1; rw [← h1]; congr 1; ring
  have hr2 : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 2) =
      ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
    have h1 := norm_rpow_eq_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 2) x
    unfold regPow at h1; rw [← h1]; congr 1; ring
  rw [hr1, hr2]; unfold ddE4; ring

lemma laplacian_E4_of_ne (hn : 5 ≤ Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    (Δ (E4 : E → ℝ)) x = E2 x := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) (by omega)
  have hne : ‖x‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using (sq_pos_of_pos (norm_pos_iff.2 hx)).ne'
  have h : (E4 : E → ℝ) = (c4 E)⁻¹ • regPow (E := E) ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0 :=
    funext E4_eq_regPow_zero
  have hcd2 : ContDiffAt ℝ 2 (regPow (E := E) ((4 - (Module.finrank ℝ E : ℝ)) / 2) 0) x :=
    (contDiffAt_regPow_of_ne _ 0 hne).of_le (WithTop.coe_le_coe.2 le_top)
  rw [h, InnerProductSpace.laplacian_smul (c4 E)⁻¹ hcd2, smul_eq_mul, laplacian_regPow _ _ hne]
  have hr1 : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) =
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    have h1 := norm_rpow_eq_regPow_zero ((4 - (Module.finrank ℝ E : ℝ)) / 2 - 1) x
    unfold regPow at h1; rw [← h1]; congr 1; ring
  rw [hr1]
  unfold c4 E2
  have hn4 : (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
  field_simp [hn4, hc2.ne']
  ring

end FundamentalSolutions

end FundSol


noncomputable section

namespace Potential

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian Convolution
open IBP FundSol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Section 4A: General kernel convolutions -/

/-- Convolution of a kernel `K` with a function `g`: `(K * g)(x) = ∫ y, K(x - y) * g(y)`. -/
def convK (K g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, K (x - y) * g y

/-- Shear homeomorphism `(x, y) ↦ (x - y, y)` on `E × E`. -/
def shearSubHomeo (E : Type*) [NormedAddCommGroup E] : E × E ≃ₜ E × E where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd

lemma integrable_prod_convK_mul {K g φ : E → ℝ} {x₀ : E} {R S M : ℝ}
    (hM : 0 ≤ M)
    (hK : LocallyIntegrable K volume) (hg : Integrable g volume)
    (hg_supp : ∀ y : E, y ∉ closedBall x₀ R → g y = 0)
    (hφ_meas : Measurable φ)
    (hφ_bdd : ∀ x : E, |φ x| ≤ M)
    (hφ_supp : ∀ x : E, x ∉ closedBall (0 : E) S → φ x = 0) :
    Integrable (fun p : E × E ↦ K (p.1 - p.2) * g p.2 * φ p.1) (volume.prod volume) := by
  let G : E × E → ℝ := fun q ↦ K q.1 * g q.2 * φ (q.1 + q.2)
  have hcomp : (fun p : E × E ↦ K (p.1 - p.2) * g p.2 * φ p.1) = G ∘ shearSubHomeo E := by
    ext ⟨x, y⟩
    simp [G, shearSubHomeo]
  rw [hcomp]
  have hmp : MeasurePreserving (shearSubHomeo E) (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod (μ := (volume : Measure E)) (ν := (volume : Measure E))
  rw [hmp.integrable_comp_emb (shearSubHomeo E).toMeasurableEquiv.measurableEmbedding]
  let B : Set E := closedBall (0 : E) (S + ‖x₀‖ + R)
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_int : Integrable (B.indicator fun w : E ↦ ‖K w‖) volume := by
    rw [integrable_indicator_iff hB_meas]
    exact (hK.integrableOn_isCompact (isCompact_closedBall (0 : E) (S + ‖x₀‖ + R))).norm
  have hdom : Integrable (fun q : E × E ↦ (B.indicator (fun w : E ↦ ‖K w‖) q.1) * (M * ‖g q.2‖))
      (volume.prod volume) :=
    hB_int.mul_prod (hg.norm.const_mul M)
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    ((hK.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)).mul
      (hφ_meas.comp measurable_add).aestronglyMeasurable
  refine hdom.mono' hG_meas (Eventually.of_forall fun ⟨z, y⟩ ↦ ?_)
  by_cases hy : y ∈ closedBall x₀ R
  · by_cases hzy : z + y ∈ closedBall (0 : E) S
    · have hzB : z ∈ B := by
        rw [mem_closedBall_zero_iff] at hzy ⊢
        rw [mem_closedBall, dist_eq_norm] at hy
        have hy_norm : ‖y‖ ≤ ‖x₀‖ + R := by
          calc ‖y‖ = ‖(y - x₀) + x₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ R + ‖x₀‖ := by linarith
            _ = ‖x₀‖ + R := by ring
        calc ‖z‖ = ‖(z + y) - y‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖z + y‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ S + (‖x₀‖ + R) := add_le_add hzy hy_norm
          _ = S + ‖x₀‖ + R := by ring
      simp only [G, indicator_of_mem hzB, norm_mul, Real.norm_eq_abs]
      calc |K z| * |g y| * |φ (z + y)|
          ≤ |K z| * |g y| * M :=
            mul_le_mul_of_nonneg_left (hφ_bdd (z + y)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |K z| * (M * |g y|) := by ring
    · simp only [G, hφ_supp (z + y) hzy, mul_zero, norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
        (mul_nonneg hM (norm_nonneg _))
  · simp only [G, hg_supp y hy, mul_zero, zero_mul, norm_zero, le_rfl]

lemma locallyIntegrable_convK {K g : E → ℝ} {x₀ : E} {R : ℝ}
    (hK : LocallyIntegrable K volume) (hg : Integrable g volume)
    (hg_supp : ∀ y : E, y ∉ closedBall x₀ R → g y = 0) :
    LocallyIntegrable (convK K g) volume := by
  intro a
  let φ : E → ℝ := (closedBall a 1).indicator (fun _ ↦ (1 : ℝ))
  have hprod : Integrable (fun p : E × E ↦ K (p.1 - p.2) * g p.2 * φ p.1) (volume.prod volume) := by
    refine integrable_prod_convK_mul (R := R) (S := ‖a‖ + 1) zero_le_one
      hK hg hg_supp (measurable_const.indicator isClosed_closedBall.measurableSet)
      (fun x ↦ ?_) (fun x hx ↦ ?_)
    · by_cases h : x ∈ closedBall a 1 <;> simp [φ, h]
    · have hna : x ∉ closedBall a 1 := by
        intro h
        apply hx
        rw [mem_closedBall_zero_iff]
        rw [mem_closedBall, dist_eq_norm] at h
        calc ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
          _ ≤ 1 + ‖a‖ := by linarith
          _ = ‖a‖ + 1 := by ring
      simp [φ, hna]
  have hint : Integrable (fun x : E ↦ (closedBall a 1).indicator (convK K g) x) volume := by
    have h1 := hprod.integral_prod_left
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    change (∫ y : E, K (x - y) * g y * φ x) = (closedBall a 1).indicator (convK K g) x
    rw [integral_mul_const]
    by_cases hx : x ∈ closedBall a 1 <;> simp [φ, convK, hx]
  refine ⟨closedBall a 1, closedBall_mem_nhds a zero_lt_one, ?_⟩
  rwa [← integrable_indicator_iff isClosed_closedBall.measurableSet]

lemma integral_convK_mul {K g φ : E → ℝ} {x₀ : E} {R : ℝ}
    (hK : LocallyIntegrable K volume) (hg : Integrable g volume)
    (hg_supp : ∀ y : E, y ∉ closedBall x₀ R → g y = 0)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : E, convK K g x * φ x = ∫ y : E, g y * ∫ x : E, K (x - y) * φ x := by
  obtain ⟨S, hS_sub⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hM_nn : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  have hprod : Integrable (fun p : E × E ↦ K (p.1 - p.2) * g p.2 * φ p.1) (volume.prod volume) := by
    refine integrable_prod_convK_mul (R := R) (S := max S 0) hM_nn hK hg hg_supp
      hφ_cont.measurable (fun x ↦ by simpa [Real.norm_eq_abs] using hM x) (fun x hx ↦ ?_)
    have hnt : x ∉ tsupport φ := fun ht ↦ hx (closedBall_subset_closedBall (le_max_left S 0) (hS_sub ht))
    exact image_eq_zero_of_notMem_tsupport hnt
  have hswap := integral_integral_swap
    (show Integrable (Function.uncurry fun x y : E ↦ K (x - y) * g y * φ x) (volume.prod volume) from hprod)
  calc ∫ x : E, convK K g x * φ x
      = ∫ x : E, ∫ y : E, K (x - y) * g y * φ x := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [convK, ← integral_mul_const]
    _ = ∫ y : E, ∫ x : E, K (x - y) * g y * φ x := hswap
    _ = ∫ y : E, g y * ∫ x : E, K (x - y) * φ x := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          ring

/-- Pointwise bound on `convK K g x` when `x` is at distance at least `δ > 0` from the support of `g`. -/
lemma abs_convK_le_of_sep {K g : E → ℝ} {C β δ : ℝ} {x : E}
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hK_bound : ∀ z : E, z ≠ 0 → |K z| ≤ C * ‖z‖ ^ (-β))
    (hg : Integrable g volume)
    (hsep : ∀ y : E, g y ≠ 0 → δ ≤ ‖x - y‖) :
    |convK K g x| ≤ (C * δ ^ (-β)) * ∫ y : E, |g y| := by
  have hint_dom : Integrable (fun y : E ↦ (C * δ ^ (-β)) * |g y|) volume := by
    simpa [Real.norm_eq_abs] using hg.norm.const_mul (C * δ ^ (-β))
  have hle : ‖∫ y : E, K (x - y) * g y‖ ≤ ∫ y : E, (C * δ ^ (-β)) * |g y| := by
    refine norm_integral_le_of_norm_le hint_dom (Eventually.of_forall fun y ↦ ?_)
    by_cases hgy : g y = 0
    · simp only [hgy, mul_zero, norm_zero, abs_zero]
      exact le_rfl
    · have hdist : δ ≤ ‖x - y‖ := hsep y hgy
      have hne : x - y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hdist
        linarith
      have hK_le : |K (x - y)| ≤ C * δ ^ (-β) := by
        calc |K (x - y)| ≤ C * ‖x - y‖ ^ (-β) := hK_bound (x - y) hne
          _ ≤ C * δ ^ (-β) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hδ hdist (by linarith)) hC
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)
  rw [convK, ← Real.norm_eq_abs]
  exact hle.trans (by rw [integral_const_mul])

/-- Far-field decay bound on `convK K g x` for `2 * R ≤ ‖x - x₀‖`. -/
lemma abs_convK_le_of_far {K g : E → ℝ} {x₀ x : E} {R C β : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hK_bound : ∀ z : E, z ≠ 0 → |K z| ≤ C * ‖z‖ ^ (-β))
    (hg : Integrable g volume)
    (hg_supp : ∀ y : E, y ∉ closedBall x₀ R → g y = 0)
    (hx : 2 * R ≤ ‖x - x₀‖) :
    |convK K g x| ≤ (C * (2 : ℝ) ^ β * ∫ y : E, |g y|) * ‖x - x₀‖ ^ (-β) := by
  have hδ : 0 < ‖x - x₀‖ / 2 := by linarith
  have hsep : ∀ y : E, g y ≠ 0 → ‖x - x₀‖ / 2 ≤ ‖x - y‖ := by
    intro y hgy
    have hy : y ∈ closedBall x₀ R := by
      by_contra h
      exact hgy (hg_supp y h)
    rw [mem_closedBall, dist_eq_norm] at hy
    have htri : ‖x - x₀‖ ≤ ‖x - y‖ + ‖y - x₀‖ := by
      calc ‖x - x₀‖ = ‖(x - y) + (y - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - y‖ + ‖y - x₀‖ := norm_add_le _ _
    linarith
  have h := abs_convK_le_of_sep hC hβ hδ hK_bound hg hsep
  have hrpow : (‖x - x₀‖ / 2) ^ (-β) = (2 : ℝ) ^ β * ‖x - x₀‖ ^ (-β) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
  rw [hrpow] at h
  calc |convK K g x| ≤ C * ((2 : ℝ) ^ β * ‖x - x₀‖ ^ (-β)) * ∫ y : E, |g y| := h
    _ = (C * (2 : ℝ) ^ β * ∫ y : E, |g y|) * ‖x - x₀‖ ^ (-β) := by ring

/-! ### Section 4B: Smoothness and derivatives of `convK K φ` -/

lemma convK_eq_convolution (K φ : E → ℝ) :
    convK K φ = K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ := by
  ext x
  simp only [convK, convolution_def, ContinuousLinearMap.mul_apply']
  have := integral_sub_left_eq_self (fun y : E ↦ K y * φ (x - y)) volume x
  simpa only [sub_sub_cancel] using this

lemma contDiff_convK {K φ : E → ℝ} (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ContDiff ℝ ∞ (convK K φ) := by
  rw [convK_eq_convolution]
  exact hφ_supp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hφ

lemma pderiv_convK {K φ : E → ℝ} (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (i : Fin (Module.finrank ℝ E)) :
    pderiv (convK K φ) i = convK K (pderiv φ i) := by
  ext x
  rw [convK_eq_convolution, convK_eq_convolution]
  unfold pderiv
  have hfd := hφ_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)) x
  rw [hfd.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hK (hφ_supp.fderiv ℝ)
    (hφ.continuous_fderiv (by simp)) x ((stdOrthonormalBasis ℝ E) i)

lemma laplacian_convK {K φ : E → ℝ} (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Δ (convK K φ) = convK K (Δ φ) := by
  ext x
  have hcd2 : ContDiff ℝ 2 (convK K φ) :=
    (contDiff_convK hK hφ hφ_supp).of_le (WithTop.coe_le_coe.2 le_top)
  rw [laplacian_eq_sum_pderiv hcd2]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      pderiv (pderiv (convK K φ) i) i x = convK K (pderiv (pderiv φ i) i) x := by
    intro i
    rw [pderiv_convK hK hφ hφ_supp i,
      pderiv_convK hK (contDiff_infty_pderiv hφ i) (hasCompactSupport_pderiv hφ_supp i) i]
  simp_rw [hterm, convK]
  have hint : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun y : E ↦ K (x - y) * pderiv (pderiv φ i) i y) volume := by
    intro i
    have hcd_p := (contDiff_infty_pderiv (contDiff_infty_pderiv hφ i) i).continuous
    have hsupp_p := hasCompactSupport_pderiv (hasCompactSupport_pderiv hφ_supp i) i
    have h1 : Integrable (fun z : E ↦ K z * pderiv (pderiv φ i) i (x - z)) volume :=
      integrable_mul_of_locallyIntegrable_hasCompactSupport hK
        (hcd_p.comp (continuous_const.sub continuous_id))
        (hsupp_p.comp_homeomorph (Homeomorph.subLeft x))
    have hmp : MeasurePreserving (Homeomorph.subLeft x) (volume : Measure E) volume := by
      have h1 : (Homeomorph.subLeft x : E → E) = (fun z ↦ x + z) ∘ (fun z ↦ -z) := by
        ext z; simp [sub_eq_add_neg]
      rw [h1]
      exact (measurePreserving_add_left (volume : Measure E) x).comp
        (Measure.measurePreserving_neg (volume : Measure E))
    have hcomp := (hmp.integrable_comp_emb (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding).2 h1
    simpa only [Function.comp_def, Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply,
      sub_sub_cancel] using hcomp
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [laplacian_eq_sum_pderiv (hφ.of_le (WithTop.coe_le_coe.2 le_top)), Finset.mul_sum]

lemma E2_symm (x y : E) : E2 (x - y) = E2 (y - x) := by
  unfold E2; rw [norm_sub_rev]

lemma E4_symm (x y : E) : E4 (x - y) = E4 (y - x) := by
  unfold E4; rw [norm_sub_rev]

lemma laplacian_convK_E2 (hn : 4 ≤ Module.finrank ℝ E) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Δ (convK E2 φ) = φ := by
  ext x
  rw [laplacian_convK (locallyIntegrable_E2 hn) hφ hφ_supp, convK]
  simp_rw [E2_symm x]
  exact integral_E2_mul_laplacian hn (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ_supp x

lemma biharmonic_convK_E4 (hn : 5 ≤ Module.finrank ℝ E) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Δ (Δ (convK E4 φ)) = φ := by
  ext x
  rw [laplacian_convK (locallyIntegrable_E4 hn) hφ hφ_supp,
    laplacian_convK (locallyIntegrable_E4 hn) (contDiff_infty_laplacian hφ)
      (hasCompactSupport_laplacian hφ_supp), convK]
  simp_rw [E4_symm x]
  exact integral_E4_mul_biharmonic hn (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ_supp x

/-! ### Section 4B.2: Far-field derivative identities for `convK E2 φ` and `convK E4 φ` -/

omit [MeasurableSpace E] [BorelSpace E] in
lemma pderiv_comp_sub_left {f : E → ℝ} {x y : E} (hf : DifferentiableAt ℝ f (x - y))
    (i : Fin (Module.finrank ℝ E)) :
    pderiv (fun z ↦ f (x - z)) i y = - pderiv f i (x - y) := by
  unfold pderiv
  have hsub : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
  have hcomp := hf.hasFDerivAt.comp y hsub
  change (fderiv ℝ (f ∘ fun z ↦ x - z) y) ((stdOrthonormalBasis ℝ E) i) = _
  rw [hcomp.fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
lemma laplacian_comp_sub_left {f : E → ℝ} {x y : E} (hf : ContDiffAt ℝ 2 f (x - y)) :
    (Δ (fun z ↦ f (x - z))) y = (Δ f) (x - y) := by
  have hcd_sub : ContDiffAt ℝ 2 (fun z : E ↦ f (x - z)) y :=
    hf.comp y ((contDiffAt_const (𝕜 := ℝ) (c := x)).sub contDiffAt_id)
  have hnhds : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f (x - z) :=
    (continuousAt_const.sub continuousAt_id).eventually (hf.eventually (by simp))
  have hfd_eq : ∀ i : Fin (Module.finrank ℝ E),
      pderiv (fun z ↦ f (x - z)) i =ᶠ[𝓝 y] fun z ↦ - pderiv f i (x - z) := by
    intro i
    filter_upwards [hnhds] with z hz
    exact pderiv_comp_sub_left (hz.differentiableAt (by norm_num)) i
  have hp_diff : ∀ i : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (pderiv f i) (x - y) := by
    intro i
    have h1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp (x - y)
      h1.hasFDerivAt).differentiableAt
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  have hleft : pderiv (pderiv (fun z ↦ f (x - z)) i) i y =
      bilinearIteratedFDerivTwo ℝ (fun z ↦ f (x - z)) y
        ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
    have hdiff := (hcd_sub.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp y
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i) ∘
        fderiv ℝ (fun z ↦ f (x - z))) y) ((stdOrthonormalBasis ℝ E) i) = _
    rw [hcomp]; rfl
  have hright : pderiv (pderiv f i) i (x - y) =
      bilinearIteratedFDerivTwo ℝ f (x - y)
        ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
    have hdiff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp (x - y)
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i) ∘
        fderiv ℝ f) (x - y)) ((stdOrthonormalBasis ℝ E) i) = _
    rw [hcomp]; rfl
  rw [← hleft, ← hright]
  change (fderiv ℝ (pderiv (fun z ↦ f (x - z)) i) y) ((stdOrthonormalBasis ℝ E) i) =
    (fderiv ℝ (pderiv f i) (x - y)) ((stdOrthonormalBasis ℝ E) i)
  rw [(hfd_eq i).fderiv_eq]
  have hsub : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
  have hcomp := ((hp_diff i).hasFDerivAt.comp y hsub).neg
  change (fderiv ℝ (-(pderiv f i ∘ fun w ↦ x - w)) y) ((stdOrthonormalBasis ℝ E) i) = _
  rw [hcomp.fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Cutoff helper: given `K` smooth away from `0`, `x` with `2 * S ≤ ‖x‖`, and `S > 0`,
multiplying `y ↦ K (x - y)` by a smooth bump supported in `ball 0 (3 * S / 2)` equal to `1` on
`closedBall 0 (5 * S / 4)` yields a globally smooth function agreeing with `K (x - ·)` near `closedBall 0 S`. -/
lemma exists_smooth_cutoff_kernel {K : E → ℝ} {S : ℝ} (hS : 0 < S)
    (hK_smooth : ∀ z : E, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    {x : E} (hx : 2 * S ≤ ‖x‖) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧
      ∀ y ∈ closedBall (0 : E) S, F =ᶠ[𝓝 y] fun z ↦ K (x - z) := by
  let ρ : ContDiffBump (0 : E) := ⟨5 * S / 4, 3 * S / 2, by linarith, by linarith⟩
  refine ⟨fun z ↦ ρ z * K (x - z), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 7 * S / 4
    · have hne : x - y ≠ 0 := by
        intro h0
        have heq : x = y := sub_eq_zero.1 h0
        rw [heq] at hx
        linarith
      exact ρ.contDiffAt.mul ((hK_smooth (x - y) hne).comp y (contDiffAt_const.sub contDiffAt_id))
    · push Not at hy
      have hev : (fun z ↦ ρ z * K (x - z)) =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {z : E | 3 * S / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : 3 * S / 2 < ‖y‖)] with z hz
        have hρ0 : ρ z = 0 := ρ.zero_of_le_dist (by simpa [dist_zero_right] using hz.le)
        simp [hρ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    have hmem : y ∈ ball (0 : E) ρ.rIn := by
      rw [mem_ball_zero_iff]; change ‖y‖ < 5 * S / 4; linarith
    filter_upwards [ρ.eventuallyEq_one_of_mem_ball hmem] with z hz
    simp [hz]

lemma pderiv_convK_E2_of_far (hn : 4 ≤ Module.finrank ℝ E) {φ : E → ℝ} {S : ℝ} (hS : 0 < S)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ closedBall (0 : E) S)
    {x : E} (hx : 2 * S ≤ ‖x‖) (i : Fin (Module.finrank ℝ E)) :
    pderiv (convK E2 φ) i x = convK (dE2 i) φ x := by
  obtain ⟨F, hF_cd, hF_eq⟩ := exists_smooth_cutoff_kernel hS (fun _ hz ↦ contDiffAt_E2_of_ne hz) hx
  rw [pderiv_convK (locallyIntegrable_E2 hn) hφ hφ_supp i, convK, convK]
  have h1 : ∫ y : E, E2 (x - y) * pderiv φ i y = ∫ y : E, F y * pderiv φ i y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : E) S
    · rw [(hF_eq y hy).eq_of_nhds]
    · have hnt : y ∉ tsupport (pderiv φ i) := fun h ↦ hy (hφ_sub (tsupport_pderiv_subset φ i h))
      simp [image_eq_zero_of_notMem_tsupport hnt]
  rw [h1, ibp_pderiv (hF_cd.of_le (WithTop.coe_le_coe.2 le_top))
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ_supp i, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) S
  · have hne : x - y ≠ 0 := by
      rw [mem_closedBall_zero_iff] at hy
      intro h0; have : x = y := sub_eq_zero.1 h0; rw [this] at hx; linarith
    have hp : pderiv F i y = - dE2 i (x - y) := by
      have hfd : pderiv F i y = pderiv (fun z ↦ E2 (x - z)) i y := by
        unfold pderiv; rw [(hF_eq y hy).fderiv_eq]
      rw [hfd, pderiv_comp_sub_left ((contDiffAt_E2_of_ne hne).differentiableAt (by simp)) i,
        pderiv_E2_of_ne hne i]
    rw [hp]; ring
  · have hnt : y ∉ tsupport φ := fun h ↦ hy (hφ_sub h)
    simp [image_eq_zero_of_notMem_tsupport hnt]

lemma pderiv_convK_E4_of_far (hn : 5 ≤ Module.finrank ℝ E) {φ : E → ℝ} {S : ℝ} (hS : 0 < S)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ closedBall (0 : E) S)
    {x : E} (hx : 2 * S ≤ ‖x‖) (i : Fin (Module.finrank ℝ E)) :
    pderiv (convK E4 φ) i x = convK (dE4 i) φ x := by
  obtain ⟨F, hF_cd, hF_eq⟩ := exists_smooth_cutoff_kernel hS (fun _ hz ↦ contDiffAt_E4_of_ne hz) hx
  rw [pderiv_convK (locallyIntegrable_E4 hn) hφ hφ_supp i, convK, convK]
  have h1 : ∫ y : E, E4 (x - y) * pderiv φ i y = ∫ y : E, F y * pderiv φ i y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : E) S
    · rw [(hF_eq y hy).eq_of_nhds]
    · have hnt : y ∉ tsupport (pderiv φ i) := fun h ↦ hy (hφ_sub (tsupport_pderiv_subset φ i h))
      simp [image_eq_zero_of_notMem_tsupport hnt]
  rw [h1, ibp_pderiv (hF_cd.of_le (WithTop.coe_le_coe.2 le_top))
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ_supp i, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) S
  · have hne : x - y ≠ 0 := by
      rw [mem_closedBall_zero_iff] at hy
      intro h0; have : x = y := sub_eq_zero.1 h0; rw [this] at hx; linarith
    have hp : pderiv F i y = - dE4 i (x - y) := by
      have hfd : pderiv F i y = pderiv (fun z ↦ E4 (x - z)) i y := by
        unfold pderiv; rw [(hF_eq y hy).fderiv_eq]
      rw [hfd, pderiv_comp_sub_left ((contDiffAt_E4_of_ne hne).differentiableAt (by simp)) i,
        pderiv_E4_of_ne hne i]
    rw [hp]; ring
  · have hnt : y ∉ tsupport φ := fun h ↦ hy (hφ_sub h)
    simp [image_eq_zero_of_notMem_tsupport hnt]

lemma contDiffAt_dE4_of_ne {x : E} (hx : x ≠ 0) (i : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (dE4 i : E → ℝ) x := by
  have hev : dE4 i =ᶠ[𝓝 x] pderiv E4 i := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact (pderiv_E4_of_ne hz i).symm
  have hp_cd : ContDiffAt ℝ ∞ (pderiv E4 i) x := by
    have hfd := (contDiffAt_E4_of_ne hx).fderiv_right (m := ∞) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).contDiff.contDiffAt.comp x hfd
  exact hp_cd.congr_of_eventuallyEq hev

lemma pderiv_pderiv_convK_E4_of_far (hn : 5 ≤ Module.finrank ℝ E) {φ : E → ℝ} {S : ℝ} (hS : 0 < S)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ closedBall (0 : E) S)
    {x : E} (hx : 2 * S ≤ ‖x‖) (i j : Fin (Module.finrank ℝ E)) :
    pderiv (pderiv (convK E4 φ) i) j x = convK (ddE4 i j) φ x := by
  have hstep1 : pderiv (pderiv (convK E4 φ) i) j x = convK (dE4 i) (pderiv φ j) x := by
    rw [pderiv_convK (locallyIntegrable_E4 hn) hφ hφ_supp i,
      pderiv_convK (locallyIntegrable_E4 hn) (contDiff_infty_pderiv hφ i)
        (hasCompactSupport_pderiv hφ_supp i) j]
    have hcomm : pderiv (pderiv φ i) j = pderiv (pderiv φ j) i := by
      ext z; exact (pderiv_comm (hφ.of_le (WithTop.coe_le_coe.2 le_top)) i j z).symm
    have hsub_j : tsupport (pderiv φ j) ⊆ closedBall (0 : E) S :=
      (tsupport_pderiv_subset φ j).trans hφ_sub
    have h := pderiv_convK_E4_of_far hn hS (contDiff_infty_pderiv hφ j)
      (hasCompactSupport_pderiv hφ_supp j) hsub_j hx i
    rw [pderiv_convK (locallyIntegrable_E4 hn) (contDiff_infty_pderiv hφ j)
      (hasCompactSupport_pderiv hφ_supp j) i] at h
    rw [hcomm, h]
  rw [hstep1]
  obtain ⟨F, hF_cd, hF_eq⟩ := exists_smooth_cutoff_kernel hS (fun _ hz ↦ contDiffAt_dE4_of_ne hz i) hx
  rw [convK, convK]
  have h1 : ∫ y : E, dE4 i (x - y) * pderiv φ j y = ∫ y : E, F y * pderiv φ j y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : E) S
    · rw [(hF_eq y hy).eq_of_nhds]
    · have hnt : y ∉ tsupport (pderiv φ j) := fun h ↦ hy (hφ_sub (tsupport_pderiv_subset φ j h))
      simp [image_eq_zero_of_notMem_tsupport hnt]
  rw [h1, ibp_pderiv (hF_cd.of_le (WithTop.coe_le_coe.2 le_top))
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ_supp j, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) S
  · have hne : x - y ≠ 0 := by
      rw [mem_closedBall_zero_iff] at hy
      intro h0; have : x = y := sub_eq_zero.1 h0; rw [this] at hx; linarith
    have hp : pderiv F j y = - ddE4 i j (x - y) := by
      have hfd : pderiv F j y = pderiv (fun z ↦ dE4 i (x - z)) j y := by
        unfold pderiv; rw [(hF_eq y hy).fderiv_eq]
      rw [hfd, pderiv_comp_sub_left ((contDiffAt_dE4_of_ne hne i).differentiableAt (by simp)) j,
        pderiv_dE4_of_ne hne i j]
    rw [hp]; ring
  · have hnt : y ∉ tsupport φ := fun h ↦ hy (hφ_sub h)
    simp [image_eq_zero_of_notMem_tsupport hnt]

lemma laplacian_convK_E4_of_far (hn : 5 ≤ Module.finrank ℝ E) {φ : E → ℝ} {S : ℝ} (hS : 0 < S)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ closedBall (0 : E) S)
    {x : E} (hx : 2 * S ≤ ‖x‖) :
    (Δ (convK E4 φ)) x = convK E2 φ x := by
  obtain ⟨F, hF_cd, hF_eq⟩ := exists_smooth_cutoff_kernel hS (fun _ hz ↦ contDiffAt_E4_of_ne hz) hx
  rw [laplacian_convK (locallyIntegrable_E4 hn) hφ hφ_supp, convK, convK]
  have h1 : ∫ y : E, E4 (x - y) * (Δ φ) y = ∫ y : E, F y * (Δ φ) y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : E) S
    · rw [(hF_eq y hy).eq_of_nhds]
    · have hnt : y ∉ tsupport (Δ φ) := fun h ↦ hy (hφ_sub (tsupport_laplacian_subset φ h))
      simp [image_eq_zero_of_notMem_tsupport hnt]
  rw [h1, ibp_laplacian (hF_cd.of_le (WithTop.coe_le_coe.2 le_top))
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ_supp]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) S
  · have hne : x - y ≠ 0 := by
      rw [mem_closedBall_zero_iff] at hy
      intro h0; have : x = y := sub_eq_zero.1 h0; rw [this] at hx; linarith
    have hlap_eq : (Δ F) y = (Δ (fun z ↦ E4 (x - z))) y := by
      have h2 := hF_eq y hy
      have hcdF2 : ContDiffAt ℝ 2 F y := (hF_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      have hcdG2 : ContDiffAt ℝ 2 (fun z ↦ E4 (x - z)) y :=
        ((contDiffAt_E4_of_ne hne).of_le (WithTop.coe_le_coe.2 le_top)).comp y
          ((contDiffAt_const (𝕜 := ℝ) (c := x)).sub contDiffAt_id)
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
      have hL : pderiv (pderiv F i) i y =
          bilinearIteratedFDerivTwo ℝ F y ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
        have hd := (hcdF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hc := ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp y
          hd.hasFDerivAt).fderiv
        change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i) ∘ fderiv ℝ F) y) _ = _
        rw [hc]; rfl
      have hR' : pderiv (pderiv (fun z ↦ E4 (x - z)) i) i y =
          bilinearIteratedFDerivTwo ℝ (fun z ↦ E4 (x - z)) y
            ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
        have hd := (hcdG2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hc := ((ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i)).hasFDerivAt.comp y
          hd.hasFDerivAt).fderiv
        change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ ((stdOrthonormalBasis ℝ E) i) ∘
          fderiv ℝ (fun z ↦ E4 (x - z))) y) _ = _
        rw [hc]; rfl
      rw [← hL, ← hR']
      have hp_eq : pderiv F i =ᶠ[𝓝 y] pderiv (fun z ↦ E4 (x - z)) i := by
        filter_upwards [h2.eventuallyEq_nhds] with z hz
        unfold pderiv; rw [hz.fderiv_eq]
      change (fderiv ℝ (pderiv F i) y) ((stdOrthonormalBasis ℝ E) i) =
        (fderiv ℝ (pderiv (fun z ↦ E4 (x - z)) i) y) ((stdOrthonormalBasis ℝ E) i)
      rw [hp_eq.fderiv_eq]
    rw [hlap_eq, laplacian_comp_sub_left ((contDiffAt_E4_of_ne hne).of_le (WithTop.coe_le_coe.2 le_top)),
      laplacian_E4_of_ne hn hne]
  · have hnt : y ∉ tsupport φ := fun h ↦ hy (hφ_sub h)
    simp [image_eq_zero_of_notMem_tsupport hnt]

lemma pderiv_laplacian_convK_E4_of_far (hn : 5 ≤ Module.finrank ℝ E) {φ : E → ℝ} {S : ℝ} (hS : 0 < S)
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ closedBall (0 : E) S)
    {x : E} (hx : 2 * S < ‖x‖) (i : Fin (Module.finrank ℝ E)) :
    pderiv (Δ (convK E4 φ)) i x = convK (dE2 i) φ x := by
  have hev : Δ (convK E4 φ) =ᶠ[𝓝 x] convK E2 φ := by
    have hopen : IsOpen {z : E | 2 * S < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact laplacian_convK_E4_of_far hn hS hφ hφ_supp hφ_sub hz.le
  have h1 : pderiv (Δ (convK E4 φ)) i x = pderiv (convK E2 φ) i x := by
    unfold pderiv; rw [hev.fderiv_eq]
  rw [h1]
  exact pderiv_convK_E2_of_far (by omega) hS hφ hφ_supp hφ_sub hx.le i

/-! ### Section 4C: Biharmonic product rule, scaled cutoffs, and Liouville uniqueness -/

omit [MeasurableSpace E] [BorelSpace E] in
lemma laplacian_add_eq {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    (Δ (fun z ↦ f z + g z)) x = (Δ f) x + (Δ g) x := by
  rw [laplacian_eq_sum_pderiv (hf.add hg), laplacian_eq_sum_pderiv hf, laplacian_eq_sum_pderiv hg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : pderiv (fun z ↦ f z + g z) i = fun z ↦ pderiv f i z + pderiv g i z := by
    ext z; unfold pderiv
    rw [((hf.differentiable (by norm_num) z).hasFDerivAt.fun_add
      (hg.differentiable (by norm_num) z).hasFDerivAt).fderiv, add_apply]
  rw [h1]
  change (fderiv ℝ (fun z ↦ pderiv f i z + pderiv g i z) x) ((stdOrthonormalBasis ℝ E) i) = _
  rw [(((contDiff_pderiv (m := 1) hf i).differentiable one_ne_zero x).hasFDerivAt.fun_add
    ((contDiff_pderiv (m := 1) hg i).differentiable one_ne_zero x).hasFDerivAt).fderiv, add_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma laplacian_finsetSum_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : E) :
    (Δ (fun z ↦ ∑ i ∈ s, f i z)) x = ∑ i ∈ s, (Δ (f i)) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ContDiff ℝ 2 (fun _ : E ↦ (0 : ℝ)) := contDiff_const
    rw [laplacian_eq_sum_pderiv h0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hp0 : pderiv (fun _ : E ↦ (0 : ℝ)) i = fun _ : E ↦ (0 : ℝ) := by
      ext z; unfold pderiv; rw [fderiv_const_apply]; simp
    rw [hp0]; unfold pderiv; rw [fderiv_const_apply]; simp
  | @insert a s ha ih =>
    have ha_cd : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cd : ContDiff ℝ 2 (fun z ↦ ∑ i ∈ s, f i z) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, laplacian_add_eq ha_cd hs_cd x, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [MeasurableSpace E] [BorelSpace E] in
lemma biharmonic_mul {f g : E → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : E) :
    (Δ (Δ (fun z ↦ f z * g z))) x =
      f x * (Δ (Δ g)) x +
      4 * (∑ i, pderiv f i x * pderiv (Δ g) i x) +
      2 * (Δ f) x * (Δ g) x +
      4 * (∑ i, ∑ j, pderiv (pderiv f i) j x * pderiv (pderiv g i) j x) +
      4 * (∑ i, pderiv (Δ f) i x * pderiv g i x) +
      (Δ (Δ f)) x * g x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hg3 : ContDiff ℝ 3 g := hg.of_le (by norm_num)
  have hlap_fg : Δ (fun z ↦ f z * g z) =
      fun z ↦ (f z * (Δ g) z + 2 * ∑ i, pderiv f i z * pderiv g i z) + (Δ f) z * g z := by
    ext z
    rw [laplacian_mul hf2 hg2 z]; ring
  have hcd_A : ContDiff ℝ 2 (fun z ↦ f z * (Δ g) z) :=
    hf2.mul (contDiff_laplacian_of_nat (k := 2) hg)
  have hcd_Bi : ∀ i : Fin (Module.finrank ℝ E), ContDiff ℝ 2 (fun z ↦ pderiv f i z * pderiv g i z) :=
    fun i ↦ (contDiff_pderiv (m := 2) hf3 i).mul (contDiff_pderiv (m := 2) hg3 i)
  have hcd_B : ContDiff ℝ 2 (fun z ↦ ∑ i, pderiv f i z * pderiv g i z) :=
    ContDiff.sum fun i _ ↦ hcd_Bi i
  have hcd_2B : ContDiff ℝ 2 (fun z ↦ 2 * ∑ i, pderiv f i z * pderiv g i z) :=
    contDiff_const.mul hcd_B
  have hcd_C : ContDiff ℝ 2 (fun z ↦ (Δ f) z * g z) :=
    (contDiff_laplacian_of_nat (k := 2) hf).mul hg2
  rw [hlap_fg, laplacian_add_eq (hcd_A.add hcd_2B) hcd_C x, laplacian_add_eq hcd_A hcd_2B x]
  have hlap_2B : (Δ (fun z ↦ 2 * ∑ i, pderiv f i z * pderiv g i z)) x =
      2 * (Δ (fun z ↦ ∑ i, pderiv f i z * pderiv g i z)) x := by
    change (Δ ((2 : ℝ) • fun z ↦ ∑ i, pderiv f i z * pderiv g i z)) x = _
    rw [InnerProductSpace.laplacian_smul (2 : ℝ) hcd_B.contDiffAt, smul_eq_mul]
  rw [hlap_2B]
  have hlap_sum : (Δ (fun z ↦ ∑ i, pderiv f i z * pderiv g i z)) x =
      ∑ i, (Δ (fun z ↦ pderiv f i z * pderiv g i z)) x :=
    laplacian_finsetSum_eq Finset.univ (fun i z ↦ pderiv f i z * pderiv g i z)
      (fun i _ ↦ hcd_Bi i) x
  rw [hlap_sum,
    laplacian_mul hf2 (contDiff_laplacian_of_nat (k := 2) hg) x,
    laplacian_mul (contDiff_laplacian_of_nat (k := 2) hf) hg2 x]
  have hmid : ∀ i : Fin (Module.finrank ℝ E),
      (Δ (fun z ↦ pderiv f i z * pderiv g i z)) x =
        pderiv f i x * pderiv (Δ g) i x +
        2 * (∑ j, pderiv (pderiv f i) j x * pderiv (pderiv g i) j x) +
        pderiv (Δ f) i x * pderiv g i x := by
    intro i
    rw [laplacian_mul (contDiff_pderiv (m := 2) hf3 i) (contDiff_pderiv (m := 2) hg3 i) x,
      ← pderiv_laplacian hg3 i x, ← pderiv_laplacian hf3 i x]
    ring
  simp_rw [hmid, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Standard unit annulus cutoff bump function: `1` on `closedBall 0 1`, `0` outside `ball 0 2`. -/
def unitBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ContDiffBump (0 : E) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Scaled cutoff `χ_M(x) = unitBump (M⁻¹ • x)`. -/
def scaledBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : ℝ) (x : E) : ℝ :=
  unitBump E (M⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma contDiff_scaledBump (M : ℝ) : ContDiff ℝ ∞ (scaledBump E M) :=
  (unitBump E).contDiff.comp (contDiff_const.smul contDiff_id)

omit [MeasurableSpace E] [BorelSpace E] in
lemma hasCompactSupport_scaledBump {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledBump E M) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * M)) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  have hge : (unitBump E).rOut ≤ dist (M⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
    change (2 : ℝ) ≤ M⁻¹ * ‖x‖
    rw [inv_mul_eq_div, le_div_iff₀ hM]
    linarith
  exact (unitBump E).zero_of_le_dist hge

omit [MeasurableSpace E] [BorelSpace E] in
lemma scaledBump_eq_one {M : ℝ} (hM : 0 < M) {x : E} (hx : ‖x‖ ≤ M) :
    scaledBump E M x = 1 := by
  apply (unitBump E).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
  change M⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_eq_div, div_le_one hM]
  exact hx

omit [MeasurableSpace E] [BorelSpace E] in
lemma pderiv_comp_smul {f : E → ℝ} {c : ℝ} {x : E} (hf : DifferentiableAt ℝ f (c • x))
    (i : Fin (Module.finrank ℝ E)) :
    pderiv (fun z ↦ f (c • z)) i x = c * pderiv f i (c • x) := by
  unfold pderiv
  have hsm : HasFDerivAt (fun z : E ↦ c • z) (c • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul c
  change (fderiv ℝ (f ∘ fun z ↦ c • z) x) ((stdOrthonormalBasis ℝ E) i) = _
  rw [(hf.hasFDerivAt.comp x hsm).fderiv]
  simp [smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
lemma laplacian_comp_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    (Δ (fun z ↦ f (c • z))) x = c ^ 2 * (Δ f) (c • x) := by
  have hfc : ContDiff ℝ 2 (fun z : E ↦ f (c • z)) := hf.comp (contDiff_const.smul contDiff_id)
  rw [laplacian_eq_sum_pderiv hfc, laplacian_eq_sum_pderiv hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : pderiv (fun z ↦ f (c • z)) i = fun z ↦ c * pderiv f i (c • z) :=
    funext fun z ↦ pderiv_comp_smul ((hf.differentiable (by norm_num)) (c • z)) i
  rw [h1]
  have hdiff : DifferentiableAt ℝ (fun z : E ↦ pderiv f i (c • z)) x :=
    (((contDiff_pderiv (m := 1) hf i).differentiable one_ne_zero) (c • x)).comp x
      (differentiableAt_id.const_smul c)
  have hmul : pderiv (fun z ↦ c * pderiv f i (c • z)) i x =
      c * pderiv (fun z ↦ pderiv f i (c • z)) i x := by
    change (fderiv ℝ (fun z ↦ c * pderiv f i (c • z)) x) ((stdOrthonormalBasis ℝ E) i) = _
    rw [(hdiff.hasFDerivAt.const_mul c).fderiv]
    simp [smul_eq_mul, pderiv]
  rw [hmul, pderiv_comp_smul (((contDiff_pderiv (m := 1) hf i).differentiable one_ne_zero) (c • x)) i]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
lemma unitBump_const_on_annulus_compl {y : E} (hy : ‖y‖ < 1 ∨ 2 < ‖y‖) :
    ∃ c : ℝ, (unitBump E : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ c := by
  rcases hy with h1 | h2
  · refine ⟨1, ?_⟩
    exact (unitBump E).eventuallyEq_one_of_mem_ball (by simpa [unitBump] using h1)
  · refine ⟨0, ?_⟩
    have hopen : IsOpen {z : E | (2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact (unitBump E).zero_of_le_dist (by simpa [unitBump, dist_zero_right] using hz.le)

omit [MeasurableSpace E] [BorelSpace E] in
lemma pderiv_eq_zero_of_eventually_const {f : E → ℝ} {y : E} {c : ℝ}
    (h : f =ᶠ[𝓝 y] fun _ ↦ c) (i : Fin (Module.finrank ℝ E)) :
    pderiv f i y = 0 := by
  unfold pderiv
  rw [h.fderiv_eq, fderiv_const_apply]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
lemma pderiv_unitBump_eq_zero_of_compl {y : E} (hy : ‖y‖ < 1 ∨ 2 < ‖y‖)
    (i : Fin (Module.finrank ℝ E)) :
    pderiv (unitBump E) i y = 0 := by
  obtain ⟨c, hc⟩ := unitBump_const_on_annulus_compl hy
  exact pderiv_eq_zero_of_eventually_const hc i

omit [MeasurableSpace E] [BorelSpace E] in
lemma pderiv_pderiv_unitBump_eq_zero_of_compl {y : E} (hy : ‖y‖ < 1 ∨ 2 < ‖y‖)
    (i j : Fin (Module.finrank ℝ E)) :
    pderiv (pderiv (unitBump E) i) j y = 0 := by
  have hopen : IsOpen {z : E | ‖z‖ < 1 ∨ (2 : ℝ) < ‖z‖} :=
    (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
  have hev : pderiv (unitBump E) i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact pderiv_unitBump_eq_zero_of_compl hz i
  exact pderiv_eq_zero_of_eventually_const hev j

omit [MeasurableSpace E] [BorelSpace E] in
lemma laplacian_unitBump_eq_zero_of_compl {y : E} (hy : ‖y‖ < 1 ∨ 2 < ‖y‖) :
    (Δ (unitBump E : E → ℝ)) y = 0 := by
  rw [laplacian_eq_sum_pderiv ((unitBump E).contDiff.of_le (WithTop.coe_le_coe.2 le_top))]
  exact Finset.sum_eq_zero fun i _ ↦ pderiv_pderiv_unitBump_eq_zero_of_compl hy i i

omit [MeasurableSpace E] [BorelSpace E] in
lemma pderiv_laplacian_unitBump_eq_zero_of_compl {y : E} (hy : ‖y‖ < 1 ∨ 2 < ‖y‖)
    (i : Fin (Module.finrank ℝ E)) :
    pderiv (Δ (unitBump E : E → ℝ)) i y = 0 := by
  have hopen : IsOpen {z : E | ‖z‖ < 1 ∨ (2 : ℝ) < ‖z‖} :=
    (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
  have hev : Δ (unitBump E : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact laplacian_unitBump_eq_zero_of_compl hz
  exact pderiv_eq_zero_of_eventually_const hev i

omit [MeasurableSpace E] [BorelSpace E] in
lemma biharmonic_unitBump_eq_zero_of_compl {y : E} (hy : ‖y‖ < 1 ∨ 2 < ‖y‖) :
    (Δ (Δ (unitBump E : E → ℝ))) y = 0 := by
  have hopen : IsOpen {z : E | ‖z‖ < 1 ∨ (2 : ℝ) < ‖z‖} :=
    (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
  have hlap_cd : ContDiff ℝ 2 (Δ (unitBump E : E → ℝ)) :=
    (contDiff_infty_laplacian (unitBump E).contDiff).of_le (WithTop.coe_le_coe.2 le_top)
  rw [laplacian_eq_sum_pderiv hlap_cd]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hev : pderiv (Δ (unitBump E : E → ℝ)) i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact pderiv_laplacian_unitBump_eq_zero_of_compl hz i
  exact pderiv_eq_zero_of_eventually_const hev i

omit [MeasurableSpace E] [BorelSpace E] in
lemma scaledBump_derivs {M : ℝ} (x : E) (i j : Fin (Module.finrank ℝ E)) :
    pderiv (scaledBump E M) i x = M⁻¹ * pderiv (unitBump E) i (M⁻¹ • x) ∧
    pderiv (pderiv (scaledBump E M) i) j x = M⁻¹ ^ 2 * pderiv (pderiv (unitBump E) i) j (M⁻¹ • x) ∧
    (Δ (scaledBump E M)) x = M⁻¹ ^ 2 * (Δ (unitBump E : E → ℝ)) (M⁻¹ • x) ∧
    pderiv (Δ (scaledBump E M)) i x = M⁻¹ ^ 3 * pderiv (Δ (unitBump E : E → ℝ)) i (M⁻¹ • x) ∧
    (Δ (Δ (scaledBump E M))) x = M⁻¹ ^ 4 * (Δ (Δ (unitBump E : E → ℝ))) (M⁻¹ • x) := by
  have hcd : ContDiff ℝ ∞ (unitBump E) := (unitBump E).contDiff
  have h1 : ∀ z : E, pderiv (scaledBump E M) i z = M⁻¹ * pderiv (unitBump E) i (M⁻¹ • z) :=
    fun z ↦ pderiv_comp_smul ((hcd.differentiable (by simp)) (M⁻¹ • z)) i
  have h2 : pderiv (pderiv (scaledBump E M) i) j x =
      M⁻¹ ^ 2 * pderiv (pderiv (unitBump E) i) j (M⁻¹ • x) := by
    have hf_eq : pderiv (scaledBump E M) i = fun z ↦ M⁻¹ * pderiv (unitBump E) i (M⁻¹ • z) :=
      funext h1
    rw [hf_eq]
    have hdiff : DifferentiableAt ℝ (fun z : E ↦ pderiv (unitBump E) i (M⁻¹ • z)) x :=
      (((contDiff_infty_pderiv hcd i).differentiable (by simp)) (M⁻¹ • x)).comp x
        (differentiableAt_id.const_smul M⁻¹)
    have hmul : pderiv (fun z ↦ M⁻¹ * pderiv (unitBump E) i (M⁻¹ • z)) j x =
        M⁻¹ * pderiv (fun z ↦ pderiv (unitBump E) i (M⁻¹ • z)) j x := by
      change (fderiv ℝ (fun z ↦ M⁻¹ * pderiv (unitBump E) i (M⁻¹ • z)) x) ((stdOrthonormalBasis ℝ E) j) = _
      rw [(hdiff.hasFDerivAt.const_mul M⁻¹).fderiv]; simp [smul_eq_mul, pderiv]
    rw [hmul, pderiv_comp_smul (((contDiff_infty_pderiv hcd i).differentiable (by simp)) (M⁻¹ • x)) j]
    ring
  have h3 : ∀ z : E, (Δ (scaledBump E M)) z = M⁻¹ ^ 2 * (Δ (unitBump E : E → ℝ)) (M⁻¹ • z) :=
    fun z ↦ laplacian_comp_smul (hcd.of_le (WithTop.coe_le_coe.2 le_top)) M⁻¹ z
  have h4 : pderiv (Δ (scaledBump E M)) i x = M⁻¹ ^ 3 * pderiv (Δ (unitBump E : E → ℝ)) i (M⁻¹ • x) := by
    have hf_eq : Δ (scaledBump E M) = fun z ↦ M⁻¹ ^ 2 * (Δ (unitBump E : E → ℝ)) (M⁻¹ • z) :=
      funext h3
    rw [hf_eq]
    have hdiff : DifferentiableAt ℝ (fun z : E ↦ (Δ (unitBump E : E → ℝ)) (M⁻¹ • z)) x :=
      (((contDiff_infty_laplacian hcd).differentiable (by simp)) (M⁻¹ • x)).comp x
        (differentiableAt_id.const_smul M⁻¹)
    have hmul : pderiv (fun z ↦ M⁻¹ ^ 2 * (Δ (unitBump E : E → ℝ)) (M⁻¹ • z)) i x =
        M⁻¹ ^ 2 * pderiv (fun z ↦ (Δ (unitBump E : E → ℝ)) (M⁻¹ • z)) i x := by
      change (fderiv ℝ (fun z ↦ M⁻¹ ^ 2 * (Δ (unitBump E : E → ℝ)) (M⁻¹ • z)) x) ((stdOrthonormalBasis ℝ E) i) = _
      rw [(hdiff.hasFDerivAt.const_mul (M⁻¹ ^ 2)).fderiv]; simp [smul_eq_mul, pderiv]
    rw [hmul, pderiv_comp_smul (((contDiff_infty_laplacian hcd).differentiable (by simp)) (M⁻¹ • x)) i]
    ring
  have h5 : (Δ (Δ (scaledBump E M))) x = M⁻¹ ^ 4 * (Δ (Δ (unitBump E : E → ℝ))) (M⁻¹ • x) := by
    have hf_eq : Δ (scaledBump E M) = (M⁻¹ ^ 2) • (fun z ↦ (Δ (unitBump E : E → ℝ)) (M⁻¹ • z)) :=
      funext h3
    have hcd2 : ContDiff ℝ 2 (fun z : E ↦ (Δ (unitBump E : E → ℝ)) (M⁻¹ • z)) :=
      ((contDiff_infty_laplacian hcd).comp (contDiff_const.smul contDiff_id)).of_le
        (WithTop.coe_le_coe.2 le_top)
    rw [hf_eq, InnerProductSpace.laplacian_smul (M⁻¹ ^ 2) hcd2.contDiffAt, smul_eq_mul,
      laplacian_comp_smul ((contDiff_infty_laplacian hcd).of_le (WithTop.coe_le_coe.2 le_top)) M⁻¹ x]
    ring
  exact ⟨h1 x, h2, h3 x, h4, h5⟩

/-- Uniform supremum bound over all derivatives of `unitBump E` up to order 4. -/
lemma exists_unitBump_deriv_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (y : E), |pderiv (unitBump E) i y| ≤ B) ∧
      (∀ (i j : Fin (Module.finrank ℝ E)) (y : E), |pderiv (pderiv (unitBump E) i) j y| ≤ B) ∧
      (∀ y : E, |(Δ (unitBump E : E → ℝ)) y| ≤ B) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (y : E), |pderiv (Δ (unitBump E : E → ℝ)) i y| ≤ B) ∧
      (∀ y : E, |(Δ (Δ (unitBump E : E → ℝ))) y| ≤ B) := by
  have hcd : ContDiff ℝ ∞ (unitBump E) := (unitBump E).contDiff
  have hsupp := (unitBump E).hasCompactSupport
  have h1 : ∀ i, ∃ B₁ : ℝ, ∀ y : E, |pderiv (unitBump E) i y| ≤ B₁ := fun i ↦ by
    obtain ⟨B₁, hB₁⟩ := (contDiff_infty_pderiv hcd i).continuous.bounded_above_of_compact_support
      (hasCompactSupport_pderiv hsupp i)
    exact ⟨B₁, fun y ↦ by simpa [Real.norm_eq_abs] using hB₁ y⟩
  have h2 : ∀ i j, ∃ B₂ : ℝ, ∀ y : E, |pderiv (pderiv (unitBump E) i) j y| ≤ B₂ := fun i j ↦ by
    obtain ⟨B₂, hB₂⟩ := (contDiff_infty_pderiv (contDiff_infty_pderiv hcd i) j).continuous.bounded_above_of_compact_support
      (hasCompactSupport_pderiv (hasCompactSupport_pderiv hsupp i) j)
    exact ⟨B₂, fun y ↦ by simpa [Real.norm_eq_abs] using hB₂ y⟩
  obtain ⟨B₃, hB₃⟩ := (contDiff_infty_laplacian hcd).continuous.bounded_above_of_compact_support
    (hasCompactSupport_laplacian hsupp)
  have h4 : ∀ i, ∃ B₄ : ℝ, ∀ y : E, |pderiv (Δ (unitBump E : E → ℝ)) i y| ≤ B₄ := fun i ↦ by
    obtain ⟨B₄, hB₄⟩ := (contDiff_infty_pderiv (contDiff_infty_laplacian hcd) i).continuous.bounded_above_of_compact_support
      (hasCompactSupport_pderiv (hasCompactSupport_laplacian hsupp) i)
    exact ⟨B₄, fun y ↦ by simpa [Real.norm_eq_abs] using hB₄ y⟩
  obtain ⟨B₅, hB₅⟩ := (contDiff_infty_laplacian (contDiff_infty_laplacian hcd)).continuous.bounded_above_of_compact_support
    (hasCompactSupport_laplacian (hasCompactSupport_laplacian hsupp))
  choose b1 hb1 using h1
  choose b2 hb2 using h2
  choose b4 hb4 using h4
  let S1 : ℝ := ∑ i : Fin (Module.finrank ℝ E), max (b1 i) 0
  let S2 : ℝ := ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E), max (b2 i j) 0
  let S4 : ℝ := ∑ i : Fin (Module.finrank ℝ E), max (b4 i) 0
  let B' : ℝ := max (max S1 S2) (max S4 (max (max B₃ B₅) 0))
  refine ⟨B', le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i y
    calc |pderiv (unitBump E) i y| ≤ b1 i := hb1 i y
      _ ≤ max (b1 i) 0 := le_max_left _ _
      _ ≤ S1 := Finset.single_le_sum (fun k _ ↦ le_max_right _ _) (Finset.mem_univ i)
      _ ≤ max S1 S2 := le_max_left _ _
      _ ≤ B' := le_max_left _ _
  · intro i j y
    have hinner : max (b2 i j) 0 ≤ ∑ k : Fin (Module.finrank ℝ E), max (b2 i k) 0 :=
      Finset.single_le_sum (fun k _ ↦ le_max_right _ _) (Finset.mem_univ j)
    have houter : (∑ k : Fin (Module.finrank ℝ E), max (b2 i k) 0) ≤ S2 :=
      Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ le_max_right _ _) (Finset.mem_univ i)
    calc |pderiv (pderiv (unitBump E) i) j y| ≤ b2 i j := hb2 i j y
      _ ≤ max (b2 i j) 0 := le_max_left _ _
      _ ≤ S2 := hinner.trans houter
      _ ≤ max S1 S2 := le_max_right _ _
      _ ≤ B' := le_max_left _ _
  · intro y
    calc |(Δ (unitBump E : E → ℝ)) y| ≤ B₃ := by simpa [Real.norm_eq_abs] using hB₃ y
      _ ≤ max B₃ B₅ := le_max_left _ _
      _ ≤ max (max B₃ B₅) 0 := le_max_left _ _
      _ ≤ max S4 (max (max B₃ B₅) 0) := le_max_right _ _
      _ ≤ B' := le_max_right _ _
  · intro i y
    calc |pderiv (Δ (unitBump E : E → ℝ)) i y| ≤ b4 i := hb4 i y
      _ ≤ max (b4 i) 0 := le_max_left _ _
      _ ≤ S4 := Finset.single_le_sum (fun k _ ↦ le_max_right _ _) (Finset.mem_univ i)
      _ ≤ max S4 (max (max B₃ B₅) 0) := le_max_left _ _
      _ ≤ B' := le_max_right _ _
  · intro y
    calc |(Δ (Δ (unitBump E : E → ℝ))) y| ≤ B₅ := by simpa [Real.norm_eq_abs] using hB₅ y
      _ ≤ max B₃ B₅ := le_max_right _ _
      _ ≤ max (max B₃ B₅) 0 := le_max_left _ _
      _ ≤ max S4 (max (max B₃ B₅) 0) := le_max_right _ _
      _ ≤ B' := le_max_right _ _

/-- Bound on `|∫ h * R|` when `R` vanishes outside `closedBall 0 (2 * M)` and `|h * R| ≤ K` there. -/
lemma abs_integral_le_of_support_closedBall {f : E → ℝ} {M K : ℝ}
    (hM : 0 < M)
    (hsupp : ∀ x : E, x ∉ closedBall (0 : E) (2 * M) → f x = 0)
    (hbound : ∀ x ∈ closedBall (0 : E) (2 * M), |f x| ≤ K) :
    |∫ x : E, f x| ≤ K * (2 * M) ^ Module.finrank ℝ E * volume.real (closedBall (0 : E) 1) := by
  have hind : f = (closedBall (0 : E) (2 * M)).indicator f := by
    ext x
    by_cases hx : x ∈ closedBall (0 : E) (2 * M)
    · simp [hx]
    · simp [hx, hsupp x hx]
  have hdom : Integrable ((closedBall (0 : E) (2 * M)).indicator fun _ : E ↦ K) volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have hle : ‖∫ x : E, f x‖ ≤ ∫ x : E, (closedBall (0 : E) (2 * M)).indicator (fun _ : E ↦ K) x := by
    refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : E) (2 * M)
    · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hbound x hx
    · rw [indicator_of_notMem hx, hsupp x hx, norm_zero]
  rw [← Real.norm_eq_abs]
  refine hle.trans ?_
  rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
    Measure.real, Measure.addHaar_closedBall' (μ := (volume : Measure E)) (0 : E) (by linarith : 0 ≤ 2 * M),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  change (2 * M) ^ Module.finrank ℝ E * volume.real (closedBall (0 : E) 1) * K ≤ _
  linarith

/-- Liouville uniqueness for `Δ` (`n ≥ 4`): a locally integrable harmonic function decaying like
`‖x‖^{2 - n}` at infinity vanishes almost everywhere. -/
theorem ae_eq_zero_of_harmonic_decay (hn : 4 ≤ Module.finrank ℝ E) {h : E → ℝ}
    (hh_li : LocallyIntegrable h volume)
    (hh_decay : ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ ∀ x : E, R₀ ≤ ‖x‖ →
      |h x| ≤ C * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)))
    (hh_harm : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x : E, h x * (Δ ψ) x = 0) :
    h =ᵐ[volume] 0 := by
  have hn' : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) hn
  obtain ⟨R₀, Ch, hR₀_pos, hCh_nn, hh_dec⟩ := hh_decay
  obtain ⟨B, hB_nn, hB1, _, hB3, _, _⟩ := exists_unitBump_deriv_bound E
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_li fun φ hφ hφ_supp ↦ ?_
  obtain ⟨S₀, hS₀_sub⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : E)
  let S : ℝ := max S₀ 1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right S₀ 1)
  have hφ_sub : tsupport φ ⊆ closedBall (0 : E) S :=
    hS₀_sub.trans (closedBall_subset_closedBall (le_max_left S₀ 1))
  have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφ_supp
  let Φ : E → ℝ := convK E2 φ
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_convK (locallyIntegrable_E2 hn) hφ hφ_supp
  -- Decay constants for Φ and ∂ᵢ Φ on `2 * S ≤ ‖x‖`
  let A₀ : ℝ := (c2 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2) * ∫ y : E, |φ y|
  let A₁ : ℝ := (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) *
    (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * ∫ y : E, |φ y|
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by positivity))
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have hA₁_nn : 0 ≤ A₁ := mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by linarith))
    (by positivity)) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hΦ_dec : ∀ x : E, 2 * S ≤ ‖x‖ → |Φ x| ≤ A₀ * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    intro x hx
    have hE2_b : ∀ z : E, z ≠ 0 → |E2 z| ≤ (c2 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
      intro z _
      unfold E2
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring]
    have h := abs_convK_le_of_far (x₀ := (0 : E)) hS_pos (inv_nonneg.2 hc2.le) (by linarith)
      hE2_b hφ_int (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hφ_sub ht))
      (by simpa using hx)
    simpa [Φ, A₀, show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring] using h
  have hdΦ_dec : ∀ (i : Fin (Module.finrank ℝ E)) (x : E), 2 * S ≤ ‖x‖ →
      |pderiv Φ i x| ≤ A₁ * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
    intro i x hx
    rw [pderiv_convK_E2_of_far hn hS_pos hφ hφ_supp hφ_sub hx i]
    have hd_b : ∀ z : E, z ≠ 0 → |dE2 i z| ≤
        ((c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 1)) := by
      intro z _
      rw [show -((Module.finrank ℝ E : ℝ) - 1) = 1 - (Module.finrank ℝ E : ℝ) by ring]
      exact abs_dE2_le hn i z
    have h := abs_convK_le_of_far (x₀ := (0 : E)) hS_pos
      (mul_nonneg (inv_nonneg.2 hc2.le) (by linarith)) (by linarith)
      hd_b hφ_int (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hφ_sub ht))
      (by simpa using hx)
    simpa [A₁, show -((Module.finrank ℝ E : ℝ) - 1) = 1 - (Module.finrank ℝ E : ℝ) by ring] using h
  -- Total error constant
  let C_R : ℝ := 2 * (Module.finrank ℝ E : ℝ) * B * A₁ + B * A₀
  have hCR_nn : 0 ≤ C_R := by positivity
  let C_tot : ℝ := Ch * C_R * (2 : ℝ) ^ Module.finrank ℝ E * volume.real (closedBall (0 : E) 1)
  have hbound_M : ∀ M : ℝ, max (3 * S) R₀ ≤ M →
      |∫ x : E, h x * φ x| ≤ C_tot * M ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    intro M hM_ge
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hM_ge)
    have hM_S : 3 * S ≤ M := le_trans (le_max_left _ _) hM_ge
    have hM_R₀ : R₀ ≤ M := le_trans (le_max_right _ _) hM_ge
    let ψM : E → ℝ := fun x ↦ scaledBump E M x * Φ x
    have hψM_cd : ContDiff ℝ ∞ ψM := (contDiff_scaledBump M).mul hΦ_cd
    have hψM_supp : HasCompactSupport ψM := (hasCompactSupport_scaledBump hM_pos).mul_right
    have hzero := hh_harm ψM hψM_cd hψM_supp
    let RM : E → ℝ := fun x ↦
      2 * (∑ i, pderiv (scaledBump E M) i x * pderiv Φ i x) + (Δ (scaledBump E M)) x * Φ x
    have hsplit : ∀ x : E, (Δ ψM) x = φ x + RM x := by
      intro x
      have hlap := laplacian_mul ((contDiff_scaledBump M).of_le (WithTop.coe_le_coe.2 le_top))
        (hΦ_cd.of_le (WithTop.coe_le_coe.2 le_top)) x
      rw [hlap, laplacian_convK_E2 hn hφ hφ_supp]
      have hφ_eq : scaledBump E M x * φ x = φ x := by
        by_cases hx : x ∈ closedBall (0 : E) S
        · rw [mem_closedBall_zero_iff] at hx
          rw [scaledBump_eq_one hM_pos (by linarith), one_mul]
        · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hφ_sub ht)
          simp [h0]
      rw [hφ_eq]; dsimp only [RM]; ring
    have hRM_supp : ∀ x : E, x ∉ closedBall (0 : E) (2 * M) → h x * RM x = 0 := by
      intro x hx
      rw [mem_closedBall_zero_iff, not_le] at hx
      have hgt : 2 < ‖M⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_mul_eq_div,
          lt_div_iff₀ hM_pos]
        linarith
      have hRM0 : RM x = 0 := by
        have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
        dsimp only [RM]
        have hsum0 : ∑ i : Fin (Module.finrank ℝ E), pderiv (scaledBump E M) i x * pderiv Φ i x = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [(scaledBump_derivs x i i).1, pderiv_unitBump_eq_zero_of_compl (Or.inr hgt) i]
            ring
        have hlap0 : (Δ (scaledBump E M)) x = 0 := by
          rw [(scaledBump_derivs x h0 h0).2.2.1,
            laplacian_unitBump_eq_zero_of_compl (Or.inr hgt), mul_zero]
        rw [hsum0, hlap0]; ring
      rw [hRM0, mul_zero]
    have hRM_int : Integrable (fun x : E ↦ h x * RM x) volume := by
      have hRM_cont : Continuous RM := by
        refine (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          ((contDiff_infty_pderiv (contDiff_scaledBump M) i).continuous).mul
            ((contDiff_infty_pderiv hΦ_cd i).continuous))).add
          (((contDiff_infty_laplacian (contDiff_scaledBump M)).continuous).mul hΦ_cd.continuous)
      have hRM_csupp : HasCompactSupport RM :=
        HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * M)) fun x hx ↦ by
          rw [mem_closedBall_zero_iff, not_le] at hx
          have hgt : 2 < ‖M⁻¹ • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_mul_eq_div,
              lt_div_iff₀ hM_pos]; linarith
          have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
          dsimp only [RM]
          have hsum0 : ∑ i : Fin (Module.finrank ℝ E), pderiv (scaledBump E M) i x * pderiv Φ i x = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [(scaledBump_derivs x i i).1, pderiv_unitBump_eq_zero_of_compl (Or.inr hgt) i]
              ring
          have hlap0 : (Δ (scaledBump E M)) x = 0 := by
            rw [(scaledBump_derivs x h0 h0).2.2.1,
              laplacian_unitBump_eq_zero_of_compl (Or.inr hgt), mul_zero]
          rw [hsum0, hlap0]; ring
      exact integrable_mul_of_locallyIntegrable_hasCompactSupport hh_li hRM_cont hRM_csupp
    have hφ_h_int : Integrable (fun x : E ↦ h x * φ x) volume :=
      integrable_mul_of_locallyIntegrable_hasCompactSupport hh_li hφ.continuous hφ_supp
    have heq_neg : ∫ x : E, h x * φ x = - ∫ x : E, h x * RM x := by
      have hadd : (∫ x : E, h x * φ x) + (∫ x : E, h x * RM x) = 0 := by
        rw [← integral_add hφ_h_int hRM_int]
        simpa only [hsplit, mul_add] using hzero
      linarith
    rw [heq_neg, abs_neg]
    have hpt : ∀ x ∈ closedBall (0 : E) (2 * M),
        |h x * RM x| ≤ (Ch * C_R * M ^ (2 - 2 * (Module.finrank ℝ E : ℝ))) := by
      intro x _
      by_cases hxM : ‖x‖ < M
      · have hlt : ‖M⁻¹ • x‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_mul_eq_div,
            div_lt_one hM_pos]; exact hxM
        have hRM0 : RM x = 0 := by
          have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
          dsimp only [RM]
          have hsum0 : ∑ i : Fin (Module.finrank ℝ E), pderiv (scaledBump E M) i x * pderiv Φ i x = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [(scaledBump_derivs x i i).1, pderiv_unitBump_eq_zero_of_compl (Or.inl hlt) i]
              ring
          have hlap0 : (Δ (scaledBump E M)) x = 0 := by
            rw [(scaledBump_derivs x h0 h0).2.2.1,
              laplacian_unitBump_eq_zero_of_compl (Or.inl hlt), mul_zero]
          rw [hsum0, hlap0]; ring
        rw [hRM0, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hCh_nn hCR_nn) (Real.rpow_nonneg hM_pos.le _)
      · push Not at hxM
        have hx2S : 2 * S ≤ ‖x‖ := by linarith
        have hxR₀ : R₀ ≤ ‖x‖ := by linarith
        have hh_b : |h x| ≤ Ch * M ^ (2 - (Module.finrank ℝ E : ℝ)) :=
          (hh_dec x hxR₀).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hCh_nn)
        have hRM_b : |RM x| ≤ C_R * M ^ (-(Module.finrank ℝ E : ℝ)) := by
          have hterm1 : |2 * ∑ i, pderiv (scaledBump E M) i x * pderiv Φ i x| ≤
              2 * (Module.finrank ℝ E : ℝ) * B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
            rw [abs_mul, abs_of_pos zero_lt_two]
            have hsum_le : |∑ i, pderiv (scaledBump E M) i x * pderiv Φ i x| ≤
                ∑ i : Fin (Module.finrank ℝ E), B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [abs_mul, (scaledBump_derivs x i i).1, abs_mul,
                abs_of_pos (inv_pos.2 hM_pos)]
              have hd_le : |pderiv Φ i x| ≤ A₁ * M ^ (1 - (Module.finrank ℝ E : ℝ)) :=
                (hdΦ_dec i x hx2S).trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₁_nn)
              have hmul_le := mul_le_mul
                (mul_le_mul_of_nonneg_left (hB1 i (M⁻¹ • x)) (inv_nonneg.2 hM_pos.le))
                hd_le (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hM_pos.le) hB_nn)
              have hpow : M⁻¹ * M ^ (1 - (Module.finrank ℝ E : ℝ)) = M ^ (-(Module.finrank ℝ E : ℝ)) := by
                rw [← Real.rpow_neg_one M, ← Real.rpow_add hM_pos]; congr 1; ring
              calc M⁻¹ * |pderiv (unitBump E) i (M⁻¹ • x)| * |pderiv Φ i x|
                  ≤ M⁻¹ * B * (A₁ * M ^ (1 - (Module.finrank ℝ E : ℝ))) := hmul_le
                _ = B * A₁ * (M⁻¹ * M ^ (1 - (Module.finrank ℝ E : ℝ))) := by ring
                _ = B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
            calc 2 * |∑ i, pderiv (scaledBump E M) i x * pderiv Φ i x|
                ≤ 2 * ((Module.finrank ℝ E : ℝ) * (B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hsum_le zero_le_two
              _ = _ := by ring
          have hterm2 : |(Δ (scaledBump E M)) x * Φ x| ≤
              B * A₀ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
            have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
            rw [abs_mul, (scaledBump_derivs x h0 h0).2.2.1,
              abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.2 hM_pos))]
            have hΦ_le : |Φ x| ≤ A₀ * M ^ (2 - (Module.finrank ℝ E : ℝ)) :=
              (hΦ_dec x hx2S).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₀_nn)
            have hmul_le := mul_le_mul
              (mul_le_mul_of_nonneg_left (hB3 (M⁻¹ • x)) (sq_nonneg M⁻¹))
              hΦ_le (abs_nonneg _) (mul_nonneg (sq_nonneg M⁻¹) hB_nn)
            have hpow : M⁻¹ ^ 2 * M ^ (2 - (Module.finrank ℝ E : ℝ)) = M ^ (-(Module.finrank ℝ E : ℝ)) := by
              rw [inv_pow, ← Real.rpow_natCast M 2, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos]
              congr 1; push_cast; ring
            calc M⁻¹ ^ 2 * |(Δ (unitBump E : E → ℝ)) (M⁻¹ • x)| * |Φ x|
                ≤ M⁻¹ ^ 2 * B * (A₀ * M ^ (2 - (Module.finrank ℝ E : ℝ))) := hmul_le
              _ = B * A₀ * (M⁻¹ ^ 2 * M ^ (2 - (Module.finrank ℝ E : ℝ))) := by ring
              _ = B * A₀ * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow]
          calc |RM x| ≤ |2 * ∑ i, pderiv (scaledBump E M) i x * pderiv Φ i x| +
                  |(Δ (scaledBump E M)) x * Φ x| := abs_add_le _ _
            _ ≤ 2 * (Module.finrank ℝ E : ℝ) * B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) +
                  B * A₀ * M ^ (-(Module.finrank ℝ E : ℝ)) := add_le_add hterm1 hterm2
            _ = C_R * M ^ (-(Module.finrank ℝ E : ℝ)) := by dsimp only [C_R]; ring
        rw [abs_mul]
        have hpow : M ^ (2 - (Module.finrank ℝ E : ℝ)) * M ^ (-(Module.finrank ℝ E : ℝ)) =
            M ^ (2 - 2 * (Module.finrank ℝ E : ℝ)) := by
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        calc |h x| * |RM x|
            ≤ (Ch * M ^ (2 - (Module.finrank ℝ E : ℝ))) * (C_R * M ^ (-(Module.finrank ℝ E : ℝ))) :=
              mul_le_mul hh_b hRM_b (abs_nonneg _) (mul_nonneg hCh_nn (Real.rpow_nonneg hM_pos.le _))
          _ = Ch * C_R * (M ^ (2 - (Module.finrank ℝ E : ℝ)) * M ^ (-(Module.finrank ℝ E : ℝ))) := by ring
          _ = Ch * C_R * M ^ (2 - 2 * (Module.finrank ℝ E : ℝ)) := by rw [hpow]
    have hint_le := abs_integral_le_of_support_closedBall hM_pos hRM_supp hpt
    have hpow_tot : M ^ (2 - 2 * (Module.finrank ℝ E : ℝ)) * M ^ Module.finrank ℝ E =
        M ^ (2 - (Module.finrank ℝ E : ℝ)) := by
      rw [← Real.rpow_natCast M (Module.finrank ℝ E), ← Real.rpow_add hM_pos]
      congr 1; ring
    calc |∫ x : E, h x * RM x|
        ≤ Ch * C_R * M ^ (2 - 2 * (Module.finrank ℝ E : ℝ)) * (2 * M) ^ Module.finrank ℝ E *
            volume.real (closedBall (0 : E) 1) := hint_le
      _ = C_tot * (M ^ (2 - 2 * (Module.finrank ℝ E : ℝ)) * M ^ Module.finrank ℝ E) := by
            rw [mul_pow]; dsimp only [C_tot]; ring
      _ = C_tot * M ^ (2 - (Module.finrank ℝ E : ℝ)) := by rw [hpow_tot]
  have htend : Tendsto (fun M : ℝ ↦ C_tot * M ^ (2 - (Module.finrank ℝ E : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 by linarith)).const_mul C_tot
        |>.congr (fun M ↦ by congr 2; ring)
  have hzero_abs : |∫ x : E, h x * φ x| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    exact ge_of_tendsto htend (eventually_atTop.2 ⟨max (3 * S) R₀, hbound_M⟩)
  have hzero_int : ∫ x : E, h x * φ x = 0 := abs_eq_zero.1 hzero_abs
  simpa only [smul_eq_mul, mul_comm (φ _)] using hzero_int

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper bounding the 5 remainder terms in `Δ²(χ_M * Φ₄) - χ_M * φ` on the annulus `M ≤ ‖x‖ ≤ 2 M`. -/
lemma abs_biharmonic_rem_le (hn : 5 ≤ Module.finrank ℝ E)
    {Φ : E → ℝ} {M B A₀ A₁ A₂ A₂L A₃ : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hB1 : ∀ (i : Fin (Module.finrank ℝ E)) (y : E), |pderiv (unitBump E) i y| ≤ B)
    (hB2 : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E), |pderiv (pderiv (unitBump E) i) j y| ≤ B)
    (hB3 : ∀ y : E, |(Δ (unitBump E : E → ℝ)) y| ≤ B)
    (hB4 : ∀ (i : Fin (Module.finrank ℝ E)) (y : E), |pderiv (Δ (unitBump E : E → ℝ)) i y| ≤ B)
    (hB5 : ∀ y : E, |(Δ (Δ (unitBump E : E → ℝ))) y| ≤ B)
    {x : E}
    (hΦ₀ : |Φ x| ≤ A₀ * M ^ (4 - (Module.finrank ℝ E : ℝ)))
    (hΦ₁ : ∀ i, |pderiv Φ i x| ≤ A₁ * M ^ (3 - (Module.finrank ℝ E : ℝ)))
    (hΦ₂ : ∀ i j, |pderiv (pderiv Φ i) j x| ≤ A₂ * M ^ (2 - (Module.finrank ℝ E : ℝ)))
    (hΦ₂L : |(Δ Φ) x| ≤ A₂L * M ^ (2 - (Module.finrank ℝ E : ℝ)))
    (hΦ₃ : ∀ i, |pderiv (Δ Φ) i x| ≤ A₃ * M ^ (1 - (Module.finrank ℝ E : ℝ))) :
    |4 * (∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x) +
      2 * (Δ (scaledBump E M)) x * (Δ Φ) x +
      4 * (∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x) +
      4 * (∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x) +
      (Δ (Δ (scaledBump E M))) x * Φ x| ≤
    (4 * (Module.finrank ℝ E : ℝ) * B * A₃ +
      2 * B * A₂L +
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * B * A₂ +
      4 * (Module.finrank ℝ E : ℝ) * B * A₁ +
      B * A₀) * M ^ (-(Module.finrank ℝ E : ℝ)) := by
  have hpow1 : M⁻¹ * M ^ (1 - (Module.finrank ℝ E : ℝ)) = M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_neg_one M, ← Real.rpow_add hM]; congr 1; ring
  have hpow2 : M⁻¹ ^ 2 * M ^ (2 - (Module.finrank ℝ E : ℝ)) = M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast M 2, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
    congr 1; push_cast; ring
  have hpow3 : M⁻¹ ^ 3 * M ^ (3 - (Module.finrank ℝ E : ℝ)) = M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast M 3, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
    congr 1; push_cast; ring
  have hpow4 : M⁻¹ ^ 4 * M ^ (4 - (Module.finrank ℝ E : ℝ)) = M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast M 4, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
    congr 1; push_cast; ring
  have ht1 : |4 * ∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x| ≤
      4 * (Module.finrank ℝ E : ℝ) * B * A₃ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hs : |∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x| ≤
        ∑ _i : Fin (Module.finrank ℝ E), B * A₃ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, (scaledBump_derivs x i i).1, abs_mul, abs_of_pos (inv_pos.2 hM)]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hB1 i (M⁻¹ • x)) (inv_nonneg.2 hM.le))
        (hΦ₃ i) (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hM.le) hB)
      calc _ ≤ M⁻¹ * B * (A₃ * M ^ (1 - (Module.finrank ℝ E : ℝ))) := hm
        _ = B * A₃ * (M⁻¹ * M ^ (1 - (Module.finrank ℝ E : ℝ))) := by ring
        _ = B * A₃ * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 4 * |∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x|
        ≤ 4 * ((Module.finrank ℝ E : ℝ) * (B * A₃ * M ^ (-(Module.finrank ℝ E : ℝ)))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have ht2 : |2 * (Δ (scaledBump E M)) x * (Δ Φ) x| ≤
      2 * B * A₂L * M ^ (-(Module.finrank ℝ E : ℝ)) := by
    have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, (scaledBump_derivs x h0 h0).2.2.1,
      abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.2 hM))]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hB3 (M⁻¹ • x)) (sq_nonneg M⁻¹))
      hΦ₂L (abs_nonneg _) (mul_nonneg (sq_nonneg M⁻¹) hB)
    calc 2 * (M⁻¹ ^ 2 * |(Δ (unitBump E : E → ℝ)) (M⁻¹ • x)|) * |(Δ Φ) x|
        = 2 * (M⁻¹ ^ 2 * |(Δ (unitBump E : E → ℝ)) (M⁻¹ • x)| * |(Δ Φ) x|) := by ring
      _ ≤ 2 * (M⁻¹ ^ 2 * B * (A₂L * M ^ (2 - (Module.finrank ℝ E : ℝ)))) :=
          mul_le_mul_of_nonneg_left hm zero_le_two
      _ = 2 * B * A₂L * (M⁻¹ ^ 2 * M ^ (2 - (Module.finrank ℝ E : ℝ))) := by ring
      _ = 2 * B * A₂L * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow2]
  have ht3 : |4 * ∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x| ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * B * A₂ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hs : |∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x| ≤
        ∑ _i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E),
          B * A₂ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, (scaledBump_derivs x i j).2.1, abs_mul,
        abs_of_pos (sq_pos_of_pos (inv_pos.2 hM))]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hB2 i j (M⁻¹ • x)) (sq_nonneg M⁻¹))
        (hΦ₂ i j) (abs_nonneg _) (mul_nonneg (sq_nonneg M⁻¹) hB)
      calc _ ≤ M⁻¹ ^ 2 * B * (A₂ * M ^ (2 - (Module.finrank ℝ E : ℝ))) := hm
        _ = B * A₂ * (M⁻¹ ^ 2 * M ^ (2 - (Module.finrank ℝ E : ℝ))) := by ring
        _ = B * A₂ * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 4 * |∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x|
        ≤ 4 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
            (B * A₂ * M ^ (-(Module.finrank ℝ E : ℝ))))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have ht4 : |4 * ∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x| ≤
      4 * (Module.finrank ℝ E : ℝ) * B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hs : |∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x| ≤
        ∑ _i : Fin (Module.finrank ℝ E), B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, (scaledBump_derivs x i i).2.2.2.1, abs_mul,
        abs_of_pos (pow_pos (inv_pos.2 hM) 3)]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hB4 i (M⁻¹ • x)) (pow_nonneg (inv_nonneg.2 hM.le) 3))
        (hΦ₁ i) (abs_nonneg _) (mul_nonneg (pow_nonneg (inv_nonneg.2 hM.le) 3) hB)
      calc _ ≤ M⁻¹ ^ 3 * B * (A₁ * M ^ (3 - (Module.finrank ℝ E : ℝ))) := hm
        _ = B * A₁ * (M⁻¹ ^ 3 * M ^ (3 - (Module.finrank ℝ E : ℝ))) := by ring
        _ = B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 4 * |∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x|
        ≤ 4 * ((Module.finrank ℝ E : ℝ) * (B * A₁ * M ^ (-(Module.finrank ℝ E : ℝ)))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have ht5 : |(Δ (Δ (scaledBump E M))) x * Φ x| ≤ B * A₀ * M ^ (-(Module.finrank ℝ E : ℝ)) := by
    have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    rw [abs_mul, (scaledBump_derivs x h0 h0).2.2.2.2, abs_mul,
      abs_of_pos (pow_pos (inv_pos.2 hM) 4)]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hB5 (M⁻¹ • x)) (pow_nonneg (inv_nonneg.2 hM.le) 4))
      hΦ₀ (abs_nonneg _) (mul_nonneg (pow_nonneg (inv_nonneg.2 hM.le) 4) hB)
    calc _ ≤ M⁻¹ ^ 4 * B * (A₀ * M ^ (4 - (Module.finrank ℝ E : ℝ))) := hm
      _ = B * A₀ * (M⁻¹ ^ 4 * M ^ (4 - (Module.finrank ℝ E : ℝ))) := by ring
      _ = B * A₀ * M ^ (-(Module.finrank ℝ E : ℝ)) := by rw [hpow4]
  have htri1 := abs_add_le
    (4 * (∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x) +
      2 * (Δ (scaledBump E M)) x * (Δ Φ) x +
      4 * (∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x) +
      4 * (∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x))
    ((Δ (Δ (scaledBump E M))) x * Φ x)
  have htri2 := abs_add_le
    (4 * (∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x) +
      2 * (Δ (scaledBump E M)) x * (Δ Φ) x +
      4 * (∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x))
    (4 * (∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x))
  have htri3 := abs_add_le
    (4 * (∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x) +
      2 * (Δ (scaledBump E M)) x * (Δ Φ) x)
    (4 * (∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x))
  have htri4 := abs_add_le
    (4 * (∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x))
    (2 * (Δ (scaledBump E M)) x * (Δ Φ) x)
  linarith

/-- Liouville uniqueness for `Δ²` (`n ≥ 5`): a locally integrable biharmonic function decaying like
`‖x‖^{4 - n}` at infinity vanishes almost everywhere. -/
theorem ae_eq_zero_of_biharmonic_decay (hn : 5 ≤ Module.finrank ℝ E) {h : E → ℝ}
    (hh_li : LocallyIntegrable h volume)
    (hh_decay : ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ ∀ x : E, R₀ ≤ ‖x‖ →
      |h x| ≤ C * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)))
    (hh_biharm : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x : E, h x * (Δ (Δ ψ)) x = 0) :
    h =ᵐ[volume] 0 := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) (by omega)
  have hc4 := c4_pos (E := E) hn
  obtain ⟨R₀, Ch, hR₀_pos, hCh_nn, hh_dec⟩ := hh_decay
  obtain ⟨B, hB_nn, hB1, hB2, hB3, hB4, hB5⟩ := exists_unitBump_deriv_bound E
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_li fun φ hφ hφ_supp ↦ ?_
  obtain ⟨S₀, hS₀_sub⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : E)
  let S : ℝ := max S₀ 1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right S₀ 1)
  have hφ_sub : tsupport φ ⊆ closedBall (0 : E) S :=
    hS₀_sub.trans (closedBall_subset_closedBall (le_max_left S₀ 1))
  have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφ_supp
  have hφ_abs_nn : 0 ≤ ∫ y : E, |φ y| := integral_nonneg fun _ ↦ abs_nonneg _
  have hφ_zero_out : ∀ y : E, y ∉ closedBall (0 : E) S → φ y = 0 :=
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hφ_sub ht)
  let Φ : E → ℝ := convK E4 φ
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_convK (locallyIntegrable_E4 hn) hφ hφ_supp
  -- Decay constants for derivatives of Φ on `2 * S < ‖x‖`
  let A₀ : ℝ := (c4 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) * ∫ y : E, |φ y|
  let A₁ : ℝ := (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
    (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 3) * ∫ y : E, |φ y|
  let A₂ : ℝ := (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ((Module.finrank ℝ E : ℝ) - 1) *
    (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2) * ∫ y : E, |φ y|
  let A₂L : ℝ := (c2 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2) * ∫ y : E, |φ y|
  let A₃ : ℝ := (c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2) *
    (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * ∫ y : E, |φ y|
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by positivity)) hφ_abs_nn
  have hA₁_nn : 0 ≤ A₁ := mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith))
    (by positivity)) hφ_abs_nn
  have hA₂_nn : 0 ≤ A₂ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le)
    (by linarith)) (by linarith)) (by positivity)) hφ_abs_nn
  have hA₂L_nn : 0 ≤ A₂L := mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by positivity)) hφ_abs_nn
  have hA₃_nn : 0 ≤ A₃ := mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by linarith))
    (by positivity)) hφ_abs_nn
  have hΦ₀_dec : ∀ x : E, 2 * S < ‖x‖ → |Φ x| ≤ A₀ * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
    intro x hx
    have hE4_b : ∀ z : E, z ≠ 0 → |E4 z| ≤ (c4 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 4)) := by
      intro z _; unfold E4
      rw [abs_mul, abs_of_pos (inv_pos.2 hc4), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring]
    simpa [Φ, A₀, show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far (x₀ := (0 : E)) hS_pos (inv_nonneg.2 hc4.le) (by linarith)
        hE4_b hφ_int hφ_zero_out (by simpa using hx.le)
  have hΦ₁_dec : ∀ (i : Fin (Module.finrank ℝ E)) (x : E), 2 * S < ‖x‖ →
      |pderiv Φ i x| ≤ A₁ * ‖x‖ ^ (3 - (Module.finrank ℝ E : ℝ)) := by
    intro i x hx
    rw [pderiv_convK_E4_of_far hn hS_pos hφ hφ_supp hφ_sub hx.le i]
    have hb : ∀ z : E, z ≠ 0 → |dE4 i z| ≤
        ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 3)) := by
      intro z _; rw [show -((Module.finrank ℝ E : ℝ) - 3) = 3 - (Module.finrank ℝ E : ℝ) by ring]
      exact abs_dE4_le hn i z
    simpa [A₁, show -((Module.finrank ℝ E : ℝ) - 3) = 3 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far (x₀ := (0 : E)) hS_pos
        (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)) (by linarith)
        hb hφ_int hφ_zero_out (by simpa using hx.le)
  have hΦ₂_dec : ∀ (i j : Fin (Module.finrank ℝ E)) (x : E), 2 * S < ‖x‖ →
      |pderiv (pderiv Φ i) j x| ≤ A₂ * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    intro i j x hx
    rw [pderiv_pderiv_convK_E4_of_far hn hS_pos hφ hφ_supp hφ_sub hx.le i j]
    have hb : ∀ z : E, z ≠ 0 → |ddE4 i j z| ≤
        ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) * ((Module.finrank ℝ E : ℝ) - 1)) *
          ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
      intro z _; rw [show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring]
      exact abs_ddE4_le hn i j z
    simpa [A₂, show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far (x₀ := (0 : E)) hS_pos
        (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)) (by linarith)) (by linarith)
        hb hφ_int hφ_zero_out (by simpa using hx.le)
  have hΦ₂L_dec : ∀ x : E, 2 * S < ‖x‖ → |(Δ Φ) x| ≤ A₂L * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    intro x hx
    rw [laplacian_convK_E4_of_far hn hS_pos hφ hφ_supp hφ_sub hx.le]
    have hb : ∀ z : E, z ≠ 0 → |E2 z| ≤ (c2 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
      intro z _; unfold E2
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring]
    simpa [A₂L, show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far (x₀ := (0 : E)) hS_pos (inv_nonneg.2 hc2.le) (by linarith)
        hb hφ_int hφ_zero_out (by simpa using hx.le)
  have hΦ₃_dec : ∀ (i : Fin (Module.finrank ℝ E)) (x : E), 2 * S < ‖x‖ →
      |pderiv (Δ Φ) i x| ≤ A₃ * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
    intro i x hx
    rw [pderiv_laplacian_convK_E4_of_far hn hS_pos hφ hφ_supp hφ_sub hx i]
    have hb : ∀ z : E, z ≠ 0 → |dE2 i z| ≤
        ((c2 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 2)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 1)) := by
      intro z _; rw [show -((Module.finrank ℝ E : ℝ) - 1) = 1 - (Module.finrank ℝ E : ℝ) by ring]
      exact abs_dE2_le (by omega) i z
    simpa [A₃, show -((Module.finrank ℝ E : ℝ) - 1) = 1 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far (x₀ := (0 : E)) hS_pos
        (mul_nonneg (inv_nonneg.2 hc2.le) (by linarith)) (by linarith)
        hb hφ_int hφ_zero_out (by simpa using hx.le)
  let C_R : ℝ :=
    4 * (Module.finrank ℝ E : ℝ) * B * A₃ +
    2 * B * A₂L +
    4 * (Module.finrank ℝ E : ℝ) ^ 2 * B * A₂ +
    4 * (Module.finrank ℝ E : ℝ) * B * A₁ +
    B * A₀
  have hCR_nn : 0 ≤ C_R := by positivity
  let C_tot : ℝ := Ch * C_R * (2 : ℝ) ^ Module.finrank ℝ E * volume.real (closedBall (0 : E) 1)
  have hbound_M : ∀ M : ℝ, max (3 * S) R₀ ≤ M →
      |∫ x : E, h x * φ x| ≤ C_tot * M ^ (4 - (Module.finrank ℝ E : ℝ)) := by
    intro M hM_ge
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hM_ge)
    have hM_S : 3 * S ≤ M := le_trans (le_max_left _ _) hM_ge
    have hM_R₀ : R₀ ≤ M := le_trans (le_max_right _ _) hM_ge
    let ψM : E → ℝ := fun x ↦ scaledBump E M x * Φ x
    have hψM_cd : ContDiff ℝ ∞ ψM := (contDiff_scaledBump M).mul hΦ_cd
    have hψM_supp : HasCompactSupport ψM := (hasCompactSupport_scaledBump hM_pos).mul_right
    have hzero := hh_biharm ψM hψM_cd hψM_supp
    let RM : E → ℝ := fun x ↦
      4 * (∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x) +
      2 * (Δ (scaledBump E M)) x * (Δ Φ) x +
      4 * (∑ i, ∑ j, pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x) +
      4 * (∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x) +
      (Δ (Δ (scaledBump E M))) x * Φ x
    have hsplit : ∀ x : E, (Δ (Δ ψM)) x = φ x + RM x := by
      intro x
      have hbi := biharmonic_mul ((contDiff_scaledBump M).of_le (WithTop.coe_le_coe.2 le_top))
        (hΦ_cd.of_le (WithTop.coe_le_coe.2 le_top)) x
      rw [hbi, biharmonic_convK_E4 hn hφ hφ_supp]
      have hφ_eq : scaledBump E M x * φ x = φ x := by
        by_cases hx : x ∈ closedBall (0 : E) S
        · rw [mem_closedBall_zero_iff] at hx
          rw [scaledBump_eq_one hM_pos (by linarith), one_mul]
        · rw [hφ_zero_out x hx, mul_zero]
      rw [hφ_eq]; dsimp only [RM]; ring
    have hRM_zero_of_compl : ∀ x : E, ‖M⁻¹ • x‖ < 1 ∨ 2 < ‖M⁻¹ • x‖ → RM x = 0 := by
      intro x hy
      have h0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
      dsimp only [RM]
      have hs1 : ∑ i : Fin (Module.finrank ℝ E), pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [(scaledBump_derivs x i i).1, pderiv_unitBump_eq_zero_of_compl hy i]; ring
      have hs2 : (Δ (scaledBump E M)) x = 0 := by
        rw [(scaledBump_derivs x h0 h0).2.2.1, laplacian_unitBump_eq_zero_of_compl hy, mul_zero]
      have hs3 : ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [(scaledBump_derivs x i j).2.1, pderiv_pderiv_unitBump_eq_zero_of_compl hy i j]
          ring
      have hs4 : ∑ i : Fin (Module.finrank ℝ E), pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [(scaledBump_derivs x i i).2.2.2.1, pderiv_laplacian_unitBump_eq_zero_of_compl hy i]
          ring
      have hs5 : (Δ (Δ (scaledBump E M))) x = 0 := by
        rw [(scaledBump_derivs x h0 h0).2.2.2.2, biharmonic_unitBump_eq_zero_of_compl hy,
          mul_zero]
      rw [hs1, hs2, hs3, hs4, hs5]; ring
    have hRM_supp_out : ∀ x : E, x ∉ closedBall (0 : E) (2 * M) → RM x = 0 := by
      intro x hx
      rw [mem_closedBall_zero_iff, not_le] at hx
      refine hRM_zero_of_compl x (Or.inr ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_mul_eq_div, lt_div_iff₀ hM_pos]
      linarith
    have hRM_int : Integrable (fun x : E ↦ h x * RM x) volume := by
      have hsb := contDiff_scaledBump (E := E) M
      have hRM_cont : Continuous RM := by
        have hc1 : Continuous (fun x ↦ 4 * ∑ i, pderiv (scaledBump E M) i x * pderiv (Δ Φ) i x) :=
          continuous_const.mul (continuous_finsetSum _ fun i _ ↦
            (contDiff_infty_pderiv hsb i).continuous.mul
              (contDiff_infty_pderiv (contDiff_infty_laplacian hΦ_cd) i).continuous)
        have hc2' : Continuous (fun x ↦ 2 * (Δ (scaledBump E M)) x * (Δ Φ) x) :=
          (continuous_const.mul (contDiff_infty_laplacian hsb).continuous).mul
            (contDiff_infty_laplacian hΦ_cd).continuous
        have hc3 : Continuous (fun x ↦ 4 * ∑ i, ∑ j,
            pderiv (pderiv (scaledBump E M) i) j x * pderiv (pderiv Φ i) j x) :=
          continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
            (contDiff_infty_pderiv (contDiff_infty_pderiv hsb i) j).continuous.mul
              (contDiff_infty_pderiv (contDiff_infty_pderiv hΦ_cd i) j).continuous)
        have hc4' : Continuous (fun x ↦ 4 * ∑ i, pderiv (Δ (scaledBump E M)) i x * pderiv Φ i x) :=
          continuous_const.mul (continuous_finsetSum _ fun i _ ↦
            (contDiff_infty_pderiv (contDiff_infty_laplacian hsb) i).continuous.mul
              (contDiff_infty_pderiv hΦ_cd i).continuous)
        have hc5 : Continuous (fun x ↦ (Δ (Δ (scaledBump E M))) x * Φ x) :=
          (contDiff_infty_laplacian (contDiff_infty_laplacian hsb)).continuous.mul hΦ_cd.continuous
        exact (((hc1.add hc2').add hc3).add hc4').add hc5
      have hRM_csupp : HasCompactSupport RM :=
        HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * M)) hRM_supp_out
      exact integrable_mul_of_locallyIntegrable_hasCompactSupport hh_li hRM_cont hRM_csupp
    have hφ_h_int : Integrable (fun x : E ↦ h x * φ x) volume :=
      integrable_mul_of_locallyIntegrable_hasCompactSupport hh_li hφ.continuous hφ_supp
    have heq_neg : ∫ x : E, h x * φ x = - ∫ x : E, h x * RM x := by
      have hadd : (∫ x : E, h x * φ x) + (∫ x : E, h x * RM x) = 0 := by
        rw [← integral_add hφ_h_int hRM_int]
        simpa only [hsplit, mul_add] using hzero
      linarith
    rw [heq_neg, abs_neg]
    have hpt : ∀ x ∈ closedBall (0 : E) (2 * M),
        |h x * RM x| ≤ Ch * C_R * M ^ (4 - 2 * (Module.finrank ℝ E : ℝ)) := by
      intro x _
      by_cases hxM : ‖x‖ < M
      · have hlt : ‖M⁻¹ • x‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_mul_eq_div,
            div_lt_one hM_pos]; exact hxM
        rw [hRM_zero_of_compl x (Or.inl hlt), mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hCh_nn hCR_nn) (Real.rpow_nonneg hM_pos.le _)
      · push Not at hxM
        have hx2S : 2 * S < ‖x‖ := by linarith
        have hxR₀ : R₀ ≤ ‖x‖ := by linarith
        have hh_b : |h x| ≤ Ch * M ^ (4 - (Module.finrank ℝ E : ℝ)) :=
          (hh_dec x hxR₀).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hCh_nn)
        have hRM_b : |RM x| ≤ C_R * M ^ (-(Module.finrank ℝ E : ℝ)) :=
          abs_biharmonic_rem_le hn hM_pos hB_nn
            hB1 hB2 hB3 hB4 hB5
            ((hΦ₀_dec x hx2S).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₀_nn))
            (fun i ↦ (hΦ₁_dec i x hx2S).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₁_nn))
            (fun i j ↦ (hΦ₂_dec i j x hx2S).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₂_nn))
            ((hΦ₂L_dec x hx2S).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₂L_nn))
            (fun i ↦ (hΦ₃_dec i x hx2S).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)) hA₃_nn))
        rw [abs_mul]
        have hpow : M ^ (4 - (Module.finrank ℝ E : ℝ)) * M ^ (-(Module.finrank ℝ E : ℝ)) =
            M ^ (4 - 2 * (Module.finrank ℝ E : ℝ)) := by
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        calc |h x| * |RM x|
            ≤ (Ch * M ^ (4 - (Module.finrank ℝ E : ℝ))) * (C_R * M ^ (-(Module.finrank ℝ E : ℝ))) :=
              mul_le_mul hh_b hRM_b (abs_nonneg _) (mul_nonneg hCh_nn (Real.rpow_nonneg hM_pos.le _))
          _ = Ch * C_R * (M ^ (4 - (Module.finrank ℝ E : ℝ)) * M ^ (-(Module.finrank ℝ E : ℝ))) := by ring
          _ = Ch * C_R * M ^ (4 - 2 * (Module.finrank ℝ E : ℝ)) := by rw [hpow]
    have hint_le := abs_integral_le_of_support_closedBall hM_pos
      (fun x hx ↦ by rw [hRM_supp_out x hx, mul_zero]) hpt
    have hpow_tot : M ^ (4 - 2 * (Module.finrank ℝ E : ℝ)) * M ^ Module.finrank ℝ E =
        M ^ (4 - (Module.finrank ℝ E : ℝ)) := by
      rw [← Real.rpow_natCast M (Module.finrank ℝ E), ← Real.rpow_add hM_pos]
      congr 1; ring
    calc |∫ x : E, h x * RM x|
        ≤ Ch * C_R * M ^ (4 - 2 * (Module.finrank ℝ E : ℝ)) * (2 * M) ^ Module.finrank ℝ E *
            volume.real (closedBall (0 : E) 1) := hint_le
      _ = C_tot * (M ^ (4 - 2 * (Module.finrank ℝ E : ℝ)) * M ^ Module.finrank ℝ E) := by
            rw [mul_pow]; dsimp only [C_tot]; ring
      _ = C_tot * M ^ (4 - (Module.finrank ℝ E : ℝ)) := by rw [hpow_tot]
  have htend : Tendsto (fun M : ℝ ↦ C_tot * M ^ (4 - (Module.finrank ℝ E : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4 by linarith)).const_mul C_tot
        |>.congr (fun M ↦ by congr 2; ring)
  have hzero_abs : |∫ x : E, h x * φ x| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    exact ge_of_tendsto htend (eventually_atTop.2 ⟨max (3 * S) R₀, hbound_M⟩)
  have hzero_int : ∫ x : E, h x * φ x = 0 := abs_eq_zero.1 hzero_abs
  simpa only [smul_eq_mul, mul_comm (φ _)] using hzero_int

end Potential

end


/-! ### Section 4D: Weak cutoff identities and integral representations (`E₂` and `E₄`) -/

namespace Potential

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian
open IBP FundSol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multiplying an `L²(Ω)` function by a continuous function compactly supported in `Ω` yields a
function in `L²(volume)` and `L¹(volume)` vanishing outside `tsupport η`. -/
lemma memLp_and_integrable_mul_of_memLp_restrict {Ω : Set E} {f η : E → ℝ}
    (hΩ : IsOpen Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω) :
    MemLp (fun x ↦ η x * f x) 2 volume ∧ Integrable (fun x ↦ η x * f x) volume := by
  have hf_ind : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).2 hf
  have heq : (fun x ↦ η x * f x) = fun x ↦ η x * Ω.indicator f x := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hnt : x ∉ tsupport η := fun h ↦ hx (hη_sub h)
      simp [hx, image_eq_zero_of_notMem_tsupport hnt]
  obtain ⟨M, hM⟩ := hη_cont.bounded_above_of_compact_support hη_supp
  have hM_nn : 0 ≤ M := (norm_nonneg (η 0)).trans (hM 0)
  have hmem : MemLp (fun x ↦ η x * f x) 2 volume := by
    rw [heq]
    have hdom : MemLp (fun x ↦ M * ‖Ω.indicator f x‖) 2 volume := hf_ind.norm.const_mul M
    refine hdom.mono' (hη_cont.aestronglyMeasurable.mul hf_ind.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hint : Integrable (fun x ↦ η x * f x) volume := by
    have hts_meas : MeasurableSet (tsupport η) := (isClosed_tsupport η).measurableSet
    have hfin : volume (tsupport η) < ⊤ := hη_supp.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (tsupport η)) := ⟨by simpa using hfin⟩
    have hion : IntegrableOn (fun x ↦ η x * f x) (tsupport η) volume :=
      (hmem.restrict (tsupport η)).integrable one_le_two
    have hind_eq : (tsupport η).indicator (fun x ↦ η x * f x) = fun x ↦ η x * f x := by
      ext x
      by_cases hx : x ∈ tsupport η
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    rw [← hind_eq, integrable_indicator_iff hts_meas]
    exact hion
  exact ⟨hmem, hint⟩

lemma weak_laplacian_cutoff {Ω : Set E} {u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hD : ∀ i j, MemLp (D i j) 2 (volume.restrict Ω))
    (hw1 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * pderiv φ i x ∂(volume.restrict Ω) =
        -(∫ x, G i x * φ x ∂(volume.restrict Ω)))
    (hw2 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i j, ∫ x, u x * bilinearIteratedFDerivTwo ℝ φ x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) ∂(volume.restrict Ω) =
        ∫ x, D i j x * φ x ∂(volume.restrict Ω))
    {η : E → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) :
    let Lv : E → ℝ := fun x ↦
      η x * (∑ i, D i i x) + 2 * (∑ i, pderiv η i x * G i x) + (Δ η) x * u x
    MemLp (fun x ↦ η x * u x) 2 volume ∧
    Integrable (fun x ↦ η x * u x) volume ∧
    MemLp Lv 2 volume ∧
    Integrable Lv volume ∧
    (∀ x : E, x ∉ tsupport η → Lv x = 0) ∧
    (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x : E, (η x * u x) * (Δ ψ) x = ∫ x : E, Lv x * ψ x) := by
  intro Lv
  have htr_mem : MemLp (fun x ↦ ∑ i, D i i x) 2 (volume.restrict Ω) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hD i i
  have hv := memLp_and_integrable_mul_of_memLp_restrict hΩ hu hη_cd.continuous hη_supp hη_sub
  have h1 := memLp_and_integrable_mul_of_memLp_restrict hΩ htr_mem hη_cd.continuous hη_supp hη_sub
  have h2i : ∀ i, MemLp (fun x ↦ pderiv η i x * G i x) 2 volume ∧
      Integrable (fun x ↦ pderiv η i x * G i x) volume := fun i ↦
    memLp_and_integrable_mul_of_memLp_restrict hΩ (hG i)
      (contDiff_infty_pderiv hη_cd i).continuous (hasCompactSupport_pderiv hη_supp i)
      ((tsupport_pderiv_subset η i).trans hη_sub)
  have h3 := memLp_and_integrable_mul_of_memLp_restrict hΩ hu
    (contDiff_infty_laplacian hη_cd).continuous (hasCompactSupport_laplacian hη_supp)
    ((tsupport_laplacian_subset η).trans hη_sub)
  have hLv_mem : MemLp Lv 2 volume :=
    (h1.1.add ((memLp_finsetSum Finset.univ fun i _ ↦ (h2i i).1).const_mul 2)).add h3.1
  have hLv_int : Integrable Lv volume :=
    (h1.2.add ((integrable_finsetSum Finset.univ fun i _ ↦ (h2i i).2).const_mul 2)).add h3.2
  have hLv_supp : ∀ x : E, x ∉ tsupport η → Lv x = 0 := by
    intro x hx
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hp0 : ∀ i, pderiv η i x = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_pderiv_subset η i h)
    have hl0 : (Δ η) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset η h)
    simp [Lv, hη0, hp0, hl0]
  refine ⟨hv.1, hv.2, hLv_mem, hLv_int, hLv_supp, ?_⟩
  intro ψ hψ_cd hψ_supp
  have hη2 : ContDiff ℝ 2 η := hη_cd.of_le (WithTop.coe_le_coe.2 le_top)
  have hψ2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (WithTop.coe_le_coe.2 le_top)
  have hηψ_cd : ContDiff ℝ ∞ (fun x ↦ η x * ψ x) := hη_cd.mul hψ_cd
  have hηψ_supp : HasCompactSupport (fun x ↦ η x * ψ x) := hη_supp.mul_right
  have hηψ_sub : tsupport (fun x ↦ η x * ψ x) ⊆ Ω := tsupport_mul_subset_left.trans hη_sub
  -- Pointwise algebraic identity: η * Δψ = Δ(η * ψ) - 2 * ∑ ∂ᵢ(∂ᵢη * ψ) + (Δη) * ψ
  have halg : ∀ x : E, (η x * u x) * (Δ ψ) x =
      u x * (Δ (fun z ↦ η z * ψ z)) x -
      2 * (∑ i, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x) +
      u x * ((Δ η) x * ψ x) := by
    intro x
    have hlm := laplacian_mul hη2 hψ2 x
    have hsum_pm : ∑ i : Fin (Module.finrank ℝ E), pderiv (fun z ↦ pderiv η i z * ψ z) i x =
        (Δ η) x * ψ x + ∑ i, pderiv η i x * pderiv ψ i x := by
      have hterm : ∀ i : Fin (Module.finrank ℝ E),
          pderiv (fun z ↦ pderiv η i z * ψ z) i x =
            pderiv (pderiv η i) i x * ψ x + pderiv η i x * pderiv ψ i x := fun i ↦
        pderiv_mul ((contDiff_infty_pderiv hη_cd i).differentiable (by simp))
          (hψ_cd.differentiable (by simp)) i x
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← laplacian_eq_sum_pderiv hη2]
    rw [← Finset.mul_sum, hsum_pm, hlm]
    ring
  -- Integrability of each piece over volume
  have hi_A : Integrable (fun x : E ↦ u x * (Δ (fun z ↦ η z * ψ z)) x) volume := by
    have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ hu
      (contDiff_infty_laplacian hηψ_cd).continuous (hasCompactSupport_laplacian hηψ_supp)
      ((tsupport_laplacian_subset _).trans hηψ_sub)).2
    exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hi_Bi : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x : E ↦ u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x) volume := by
    intro i
    have hf_cd : ContDiff ℝ ∞ (fun z ↦ pderiv η i z * ψ z) := (contDiff_infty_pderiv hη_cd i).mul hψ_cd
    have hf_supp : HasCompactSupport (fun z ↦ pderiv η i z * ψ z) :=
      (hasCompactSupport_pderiv hη_supp i).mul_right
    have hf_sub : tsupport (fun z ↦ pderiv η i z * ψ z) ⊆ Ω :=
      tsupport_mul_subset_left.trans ((tsupport_pderiv_subset η i).trans hη_sub)
    have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ hu
      (contDiff_infty_pderiv hf_cd i).continuous (hasCompactSupport_pderiv hf_supp i)
      ((tsupport_pderiv_subset _ i).trans hf_sub)).2
    exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hi_B : Integrable (fun x : E ↦ 2 * ∑ i, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hi_Bi i).const_mul 2
  have hi_C : Integrable (fun x : E ↦ u x * ((Δ η) x * ψ x)) volume := by
    have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ hu
      ((contDiff_infty_laplacian hη_cd).continuous.mul hψ_cd.continuous)
      (hasCompactSupport_laplacian hη_supp).mul_right
      (tsupport_mul_subset_left.trans ((tsupport_laplacian_subset η).trans hη_sub))).2
    exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  -- Evaluate each of the 3 integrals using weak derivatives
  have hval_A : ∫ x : E, u x * (Δ (fun z ↦ η z * ψ z)) x =
      ∫ x : E, (η x * ∑ i, D i i x) * ψ x := by
    have hterm_int : ∀ i : Fin (Module.finrank ℝ E),
        Integrable (fun x : E ↦ u x * bilinearIteratedFDerivTwo ℝ (fun z ↦ η z * ψ z) x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i)) volume := by
      intro i
      have hbi_eq : ∀ x : E, bilinearIteratedFDerivTwo ℝ (fun z ↦ η z * ψ z) x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) =
          pderiv (pderiv (fun z ↦ η z * ψ z) i) i x :=
        fun x ↦ (pderiv_pderiv_eq_bilinear (hηψ_cd.of_le (WithTop.coe_le_coe.2 le_top)) i i x).symm
      simp_rw [hbi_eq]
      have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ hu
        (contDiff_infty_pderiv (contDiff_infty_pderiv hηψ_cd i) i).continuous
        (hasCompactSupport_pderiv (hasCompactSupport_pderiv hηψ_supp i) i)
        ((tsupport_pderiv_subset _ i).trans ((tsupport_pderiv_subset _ i).trans hηψ_sub))).2
      exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    have hD_int : ∀ i : Fin (Module.finrank ℝ E),
        Integrable (fun x : E ↦ D i i x * (η x * ψ x)) volume := fun i ↦ by
      have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ (hD i i)
        hηψ_cd.continuous hηψ_supp hηψ_sub).2
      exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    calc ∫ x : E, u x * (Δ (fun z ↦ η z * ψ z)) x
        = ∫ x : E, ∑ i, u x * bilinearIteratedFDerivTwo ℝ (fun z ↦ η z * ψ z) x
            ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [laplacian_eq_sum_pderiv (hηψ_cd.of_le (WithTop.coe_le_coe.2 le_top)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pderiv_pderiv_eq_bilinear (hηψ_cd.of_le (WithTop.coe_le_coe.2 le_top)) i i x]
      _ = ∑ i, ∫ x : E, u x * bilinearIteratedFDerivTwo ℝ (fun z ↦ η z * ψ z) x
            ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) :=
          integral_finsetSum Finset.univ fun i _ ↦ hterm_int i
      _ = ∑ i, ∫ x : E, D i i x * (η x * ψ x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hzero1 : ∀ x : E, x ∉ Ω →
              u x * bilinearIteratedFDerivTwo ℝ (fun z ↦ η z * ψ z) x
                ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) = 0 := by
            intro x hx
            rw [← pderiv_pderiv_eq_bilinear (hηψ_cd.of_le (WithTop.coe_le_coe.2 le_top)) i i x]
            have hnt : x ∉ tsupport (pderiv (pderiv (fun z ↦ η z * ψ z) i) i) :=
              fun h ↦ hx (hηψ_sub (tsupport_pderiv_subset _ i (tsupport_pderiv_subset _ i h)))
            rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
          have hzero2 : ∀ x : E, x ∉ Ω → D i i x * (η x * ψ x) = 0 := by
            intro x hx
            have hnt : x ∉ tsupport (fun z ↦ η z * ψ z) := fun h ↦ hx (hηψ_sub h)
            rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero1,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero2]
          exact hw2 (fun z ↦ η z * ψ z) hηψ_cd hηψ_supp hηψ_sub i i
      _ = ∫ x : E, ∑ i, D i i x * (η x * ψ x) :=
          (integral_finsetSum Finset.univ fun i _ ↦ hD_int i).symm
      _ = ∫ x : E, (η x * ∑ i, D i i x) * ψ x := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← Finset.sum_mul]; ring
  have hval_B : - (∫ x : E, 2 * ∑ i, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x) =
      ∫ x : E, (2 * ∑ i, pderiv η i x * G i x) * ψ x := by
    have hG_int : ∀ i : Fin (Module.finrank ℝ E),
        Integrable (fun x : E ↦ G i x * (pderiv η i x * ψ x)) volume := fun i ↦ by
      have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ (hG i)
        ((contDiff_infty_pderiv hη_cd i).continuous.mul hψ_cd.continuous)
        (hasCompactSupport_pderiv hη_supp i).mul_right
        (tsupport_mul_subset_left.trans ((tsupport_pderiv_subset η i).trans hη_sub))).2
      exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi_Bi i]
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        ∫ x : E, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x =
          -(∫ x : E, G i x * (pderiv η i x * ψ x)) := by
      intro i
      have hf_cd : ContDiff ℝ ∞ (fun z ↦ pderiv η i z * ψ z) := (contDiff_infty_pderiv hη_cd i).mul hψ_cd
      have hf_supp : HasCompactSupport (fun z ↦ pderiv η i z * ψ z) :=
        (hasCompactSupport_pderiv hη_supp i).mul_right
      have hf_sub : tsupport (fun z ↦ pderiv η i z * ψ z) ⊆ Ω :=
        tsupport_mul_subset_left.trans ((tsupport_pderiv_subset η i).trans hη_sub)
      have hz1 : ∀ x : E, x ∉ Ω → u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x = 0 := by
        intro x hx
        have hnt : x ∉ tsupport (pderiv (fun z ↦ pderiv η i z * ψ z) i) :=
          fun h ↦ hx (hf_sub (tsupport_pderiv_subset _ i h))
        rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
      have hz2 : ∀ x : E, x ∉ Ω → G i x * (pderiv η i x * ψ x) = 0 := by
        intro x hx
        have hnt : x ∉ tsupport (fun z ↦ pderiv η i z * ψ z) := fun h ↦ hx (hf_sub h)
        rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
      exact hw1 (fun z ↦ pderiv η i z * ψ z) hf_cd hf_supp hf_sub i
    simp_rw [hterm, Finset.sum_neg_distrib, mul_neg, neg_neg]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hG_int i, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hval_C : ∫ x : E, u x * ((Δ η) x * ψ x) = ∫ x : E, ((Δ η) x * u x) * ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h1_psi : Integrable (fun x : E ↦ (η x * ∑ i, D i i x) * ψ x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport h1.2.locallyIntegrable hψ_cd.continuous hψ_supp
  have h2_psi : Integrable (fun x : E ↦ (2 * ∑ i, pderiv η i x * G i x) * ψ x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport
      ((integrable_finsetSum Finset.univ fun i _ ↦ (h2i i).2).const_mul 2).locallyIntegrable
      hψ_cd.continuous hψ_supp
  have h3_psi : Integrable (fun x : E ↦ ((Δ η) x * u x) * ψ x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport h3.2.locallyIntegrable hψ_cd.continuous hψ_supp
  calc ∫ x : E, (η x * u x) * (Δ ψ) x
      = ∫ x : E, (u x * (Δ (fun z ↦ η z * ψ z)) x -
          2 * (∑ i, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x)) +
          u x * ((Δ η) x * ψ x) :=
        integral_congr_ae (Eventually.of_forall halg)
    _ = ((∫ x : E, u x * (Δ (fun z ↦ η z * ψ z)) x) -
          (∫ x : E, 2 * ∑ i, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x)) +
          ∫ x : E, u x * ((Δ η) x * ψ x) := by
        have hi_AB : Integrable (fun x : E ↦ u x * (Δ (fun z ↦ η z * ψ z)) x -
            2 * ∑ i, u x * pderiv (fun z ↦ pderiv η i z * ψ z) i x) volume := hi_A.sub hi_B
        rw [integral_add hi_AB hi_C, integral_sub hi_A hi_B]
    _ = (∫ x : E, (η x * ∑ i, D i i x) * ψ x) +
          (∫ x : E, (2 * ∑ i, pderiv η i x * G i x) * ψ x) +
          ∫ x : E, ((Δ η) x * u x) * ψ x := by
        rw [sub_eq_add_neg, hval_A, hval_B, hval_C]
    _ = ∫ x : E, Lv x * ψ x := by
        have h12_psi : Integrable (fun x : E ↦ (η x * ∑ i, D i i x) * ψ x +
            (2 * ∑ i, pderiv η i x * G i x) * ψ x) volume := h1_psi.add h2_psi
        rw [← integral_add h1_psi h2_psi, ← integral_add h12_psi h3_psi]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Lv]; ring

/-- Fundamental `E₂` integral representation for a cutoff of a weak `H²` function (`n ≥ 4`):
`η * u =ᵐ E₂ * L_v`. -/
theorem repr_E2_cutoff (hn : 4 ≤ Module.finrank ℝ E) {Ω : Set E} {u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hD : ∀ i j, MemLp (D i j) 2 (volume.restrict Ω))
    (hw1 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * pderiv φ i x ∂(volume.restrict Ω) =
        -(∫ x, G i x * φ x ∂(volume.restrict Ω)))
    (hw2 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i j, ∫ x, u x * bilinearIteratedFDerivTwo ℝ φ x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) ∂(volume.restrict Ω) =
        ∫ x, D i j x * φ x ∂(volume.restrict Ω))
    {η : E → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) :
    let Lv : E → ℝ := fun x ↦
      η x * (∑ i, D i i x) + 2 * (∑ i, pderiv η i x * G i x) + (Δ η) x * u x
    (fun x ↦ η x * u x) =ᵐ[volume] convK E2 Lv := by
  intro Lv
  have hn' : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) hn
  obtain ⟨_, hv_int, _, hLv_int, hLv_supp, hweak⟩ :=
    weak_laplacian_cutoff hΩ hu hG hD hw1 hw2 hη_cd hη_supp hη_sub
  obtain ⟨R₀, hR₀_sub⟩ := hη_supp.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hη_ball : tsupport η ⊆ closedBall (0 : E) R :=
    hR₀_sub.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  have hLv_ball : ∀ y : E, y ∉ closedBall (0 : E) R → Lv y = 0 :=
    fun y hy ↦ hLv_supp y fun ht ↦ hy (hη_ball ht)
  let h : E → ℝ := fun x ↦ η x * u x - convK E2 Lv x
  have hh_li : LocallyIntegrable h volume :=
    hv_int.locallyIntegrable.sub
      (locallyIntegrable_convK (locallyIntegrable_E2 hn) hLv_int hLv_ball)
  have hh_decay : ∃ R₁ C : ℝ, 0 < R₁ ∧ 0 ≤ C ∧ ∀ x : E, R₁ ≤ ‖x‖ →
      |h x| ≤ C * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) := by
    refine ⟨2 * R, (c2 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2) * ∫ y : E, |Lv y|,
      by linarith, mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by positivity))
        (integral_nonneg fun _ ↦ abs_nonneg _), ?_⟩
    intro x hx
    have hx_out : x ∉ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, not_le]; linarith
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hx_out (hη_ball ht)
    have hh_eq : |h x| = |convK E2 Lv x| := by simp [h, hη0]
    rw [hh_eq]
    have hE2_b : ∀ z : E, z ≠ 0 → |E2 z| ≤ (c2 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
      intro z _; unfold E2
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring]
    simpa [show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far (x₀ := (0 : E)) hR_pos (inv_nonneg.2 hc2.le) (by linarith)
        hE2_b hLv_int hLv_ball (by simpa using hx)
  have hh_harm : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x : E, h x * (Δ ψ) x = 0 := by
    intro ψ hψ hψ_supp
    have hlap_cont := (contDiff_infty_laplacian hψ).continuous
    have hlap_supp := hasCompactSupport_laplacian hψ_supp
    have hi1 : Integrable (fun x : E ↦ (η x * u x) * (Δ ψ) x) volume :=
      integrable_mul_of_locallyIntegrable_hasCompactSupport hv_int.locallyIntegrable hlap_cont hlap_supp
    have hi2 : Integrable (fun x : E ↦ convK E2 Lv x * (Δ ψ) x) volume :=
      integrable_mul_of_locallyIntegrable_hasCompactSupport
        (locallyIntegrable_convK (locallyIntegrable_E2 hn) hLv_int hLv_ball)
        hlap_cont hlap_supp
    have hconv_eq : ∫ x : E, convK E2 Lv x * (Δ ψ) x = ∫ y : E, Lv y * ψ y := by
      rw [integral_convK_mul (locallyIntegrable_E2 hn) hLv_int hLv_ball hlap_cont hlap_supp]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_E2_mul_laplacian hn (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hψ_supp y]
    have hsub : (fun x : E ↦ h x * (Δ ψ) x) =
        fun x ↦ (η x * u x) * (Δ ψ) x - convK E2 Lv x * (Δ ψ) x := by
      ext x; dsimp only [h]; ring
    rw [hsub, integral_sub hi1 hi2, hweak ψ hψ hψ_supp, hconv_eq, sub_self]
  have hae := ae_eq_zero_of_harmonic_decay hn hh_li hh_decay hh_harm
  filter_upwards [hae] with x hx
  exact sub_eq_zero.1 hx

lemma weak_biharmonic_cutoff {Ω : Set E} {a u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    {x₀ : E} {R : ℝ}
    (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hD : ∀ i j, MemLp (D i j) 2 (volume.restrict Ω))
    (hw1 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * pderiv φ i x ∂(volume.restrict Ω) =
        -(∫ x, G i x * φ x ∂(volume.restrict Ω)))
    (hw2 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i j, ∫ x, u x * bilinearIteratedFDerivTwo ℝ φ x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) ∂(volume.restrict Ω) =
        ∫ x, D i j x * φ x ∂(volume.restrict Ω))
    (hbi : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, (∑ i, D i i x) * (Δ φ) x ∂(volume.restrict Ω) =
        ∫ x, a x * u x * φ x ∂(volume.restrict Ω))
    {η : E → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) (hη_ball : tsupport η ⊆ ball x₀ R)
    (hav_int : Integrable (fun x : E ↦ (ball x₀ R).indicator a x * (η x * u x)) volume) :
    let aR : E → ℝ := (ball x₀ R).indicator a
    let g0 : E → ℝ := fun x ↦ -(Δ η) x * (∑ i, D i i x)
    let g1 : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦ 2 * pderiv η i x * (∑ j, D j j x)
    let g2 : E → ℝ := fun x ↦ 2 * (∑ i, pderiv η i x * G i x) + (Δ η) x * u x
    Integrable g0 volume ∧
    (∀ i, Integrable (g1 i) volume) ∧
    Integrable g2 volume ∧
    (∀ x, x ∉ tsupport η → g0 x = 0 ∧ (∀ i, g1 i x = 0) ∧ g2 x = 0) ∧
    (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x : E, (η x * u x) * (Δ (Δ ψ)) x =
        (∫ x : E, (aR x * (η x * u x) + g0 x) * ψ x) +
        (∑ i, ∫ x : E, g1 i x * (- pderiv ψ i x)) +
        ∫ x : E, g2 x * (Δ ψ) x) := by
  intro aR g0 g1 g2
  have htr_mem : MemLp (fun x ↦ ∑ i, D i i x) 2 (volume.restrict Ω) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hD i i
  have hg0_int : Integrable g0 volume := by
    have hsub_neg : tsupport (fun x ↦ -(Δ η) x) ⊆ Ω := fun x hx ↦
      hη_sub (tsupport_laplacian_subset η (by simpa [tsupport_neg] using hx))
    have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ htr_mem
      (contDiff_infty_laplacian hη_cd).continuous.neg (hasCompactSupport_laplacian hη_supp).neg
      hsub_neg).2
    exact h
  have hg1_int : ∀ i, Integrable (g1 i) volume := fun i ↦ by
    have h := (memLp_and_integrable_mul_of_memLp_restrict (η := fun x ↦ 2 * pderiv η i x) hΩ htr_mem
      (continuous_const.mul (contDiff_infty_pderiv hη_cd i).continuous)
      (hasCompactSupport_pderiv hη_supp i).mul_left
      (tsupport_mul_subset_right.trans ((tsupport_pderiv_subset η i).trans hη_sub))).2
    exact h
  have h2i : ∀ i, Integrable (fun x ↦ pderiv η i x * G i x) volume := fun i ↦
    (memLp_and_integrable_mul_of_memLp_restrict hΩ (hG i)
      (contDiff_infty_pderiv hη_cd i).continuous (hasCompactSupport_pderiv hη_supp i)
      ((tsupport_pderiv_subset η i).trans hη_sub)).2
  have h3_int : Integrable (fun x ↦ (Δ η) x * u x) volume :=
    (memLp_and_integrable_mul_of_memLp_restrict hΩ hu
      (contDiff_infty_laplacian hη_cd).continuous (hasCompactSupport_laplacian hη_supp)
      ((tsupport_laplacian_subset η).trans hη_sub)).2
  have hg2_int : Integrable g2 volume :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ h2i i).const_mul 2).add h3_int
  have hg_supp : ∀ x, x ∉ tsupport η → g0 x = 0 ∧ (∀ i, g1 i x = 0) ∧ g2 x = 0 := by
    intro x hx
    have hp0 : ∀ i, pderiv η i x = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_pderiv_subset η i h)
    have hl0 : (Δ η) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset η h)
    refine ⟨by simp [g0, hl0], fun i ↦ by simp [g1, hp0 i], by simp [g2, hp0, hl0]⟩
  refine ⟨hg0_int, hg1_int, hg2_int, hg_supp, ?_⟩
  intro ψ hψ_cd hψ_supp
  obtain ⟨_, _, _, _, _, hweak_lap⟩ :=
    weak_laplacian_cutoff hΩ hu hG hD hw1 hw2 hη_cd hη_supp hη_sub
  have hstep1 := hweak_lap (Δ ψ) (contDiff_infty_laplacian hψ_cd) (hasCompactSupport_laplacian hψ_supp)
  have h1_int : Integrable (fun x : E ↦ (η x * ∑ i, D i i x) * (Δ ψ) x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport
      (memLp_and_integrable_mul_of_memLp_restrict hΩ htr_mem hη_cd.continuous hη_supp hη_sub).2.locallyIntegrable
      (contDiff_infty_laplacian hψ_cd).continuous (hasCompactSupport_laplacian hψ_supp)
  have hg2_psi : Integrable (fun x : E ↦ g2 x * (Δ ψ) x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport hg2_int.locallyIntegrable
      (contDiff_infty_laplacian hψ_cd).continuous (hasCompactSupport_laplacian hψ_supp)
  have hsplit1 : ∫ x : E, (η x * u x) * (Δ (Δ ψ)) x =
      (∫ x : E, (η x * ∑ i, D i i x) * (Δ ψ) x) + ∫ x : E, g2 x * (Δ ψ) x := by
    rw [hstep1, ← integral_add h1_int hg2_psi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g2]; ring
  rw [hsplit1]
  -- Transform `∫ (η * traceD) * Δψ`
  have hηψ_cd : ContDiff ℝ ∞ (fun x ↦ η x * ψ x) := hη_cd.mul hψ_cd
  have hηψ_supp : HasCompactSupport (fun x ↦ η x * ψ x) := hη_supp.mul_right
  have hηψ_sub : tsupport (fun x ↦ η x * ψ x) ⊆ Ω := tsupport_mul_subset_left.trans hη_sub
  have halg2 : ∀ x : E, (η x * ∑ i, D i i x) * (Δ ψ) x =
      ((∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x + g0 x * ψ x) +
      ∑ i, g1 i x * (- pderiv ψ i x) := by
    intro x
    have hlm := laplacian_mul (hη_cd.of_le (WithTop.coe_le_coe.2 le_top))
      (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top)) x
    dsimp only [g0, g1]
    rw [hlm]
    have hsum_eq : ∑ i : Fin (Module.finrank ℝ E),
        2 * pderiv η i x * (∑ j, D j j x) * (-pderiv ψ i x) =
        -(2 * (∑ j, D j j x) * ∑ i, pderiv η i x * pderiv ψ i x) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]; ring
  have hi_Dlap : Integrable (fun x : E ↦ (∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x) volume := by
    have h := (memLp_and_integrable_mul_of_memLp_restrict hΩ htr_mem
      (contDiff_infty_laplacian hηψ_cd).continuous (hasCompactSupport_laplacian hηψ_supp)
      ((tsupport_laplacian_subset _).trans hηψ_sub)).2
    exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hi_g0 : Integrable (fun x : E ↦ g0 x * ψ x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport hg0_int.locallyIntegrable
      hψ_cd.continuous hψ_supp
  have hi_g1 : ∀ i, Integrable (fun x : E ↦ g1 i x * (- pderiv ψ i x)) volume := fun i ↦
    integrable_mul_of_locallyIntegrable_hasCompactSupport (hg1_int i).locallyIntegrable
      (contDiff_infty_pderiv hψ_cd i).continuous.neg (hasCompactSupport_pderiv hψ_supp i).neg
  have hi_av : Integrable (fun x : E ↦ aR x * (η x * u x) * ψ x) volume :=
    integrable_mul_of_locallyIntegrable_hasCompactSupport hav_int.locallyIntegrable
      hψ_cd.continuous hψ_supp
  have hval_Dlap : ∫ x : E, (∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x =
      ∫ x : E, aR x * (η x * u x) * ψ x := by
    have hz1 : ∀ x : E, x ∉ Ω → (∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x = 0 := by
      intro x hx
      have hnt : x ∉ tsupport (Δ (fun z ↦ η z * ψ z)) :=
        fun h ↦ hx (hηψ_sub (tsupport_laplacian_subset _ h))
      rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
    have hz2 : ∀ x : E, x ∉ Ω → a x * u x * (η x * ψ x) = 0 := by
      intro x hx
      have hnt : x ∉ tsupport (fun z ↦ η z * ψ z) := fun h ↦ hx (hηψ_sub h)
      rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      hbi (fun z ↦ η z * ψ z) hηψ_cd hηψ_supp hηψ_sub,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball x₀ R
    · simp only [aR, indicator_of_mem hx]; ring
    · have hnt : x ∉ tsupport η := fun h ↦ hx (hη_ball h)
      simp only [aR, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnt]; ring
  have hfirst : ∫ x : E, (η x * ∑ i, D i i x) * (Δ ψ) x =
      (∫ x : E, (aR x * (η x * u x) + g0 x) * ψ x) +
      ∑ i, ∫ x : E, g1 i x * (- pderiv ψ i x) := by
    calc ∫ x : E, (η x * ∑ i, D i i x) * (Δ ψ) x
        = ∫ x : E, ((∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x + g0 x * ψ x) +
            ∑ i, g1 i x * (- pderiv ψ i x) :=
          integral_congr_ae (Eventually.of_forall halg2)
      _ = ((∫ x : E, (∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x) +
            ∫ x : E, g0 x * ψ x) +
            ∑ i, ∫ x : E, g1 i x * (- pderiv ψ i x) := by
          have hi_Dg0 : Integrable (fun x : E ↦ (∑ i, D i i x) * (Δ (fun z ↦ η z * ψ z)) x +
              g0 x * ψ x) volume := hi_Dlap.add hi_g0
          have hi_g1sum : Integrable (fun x : E ↦ ∑ i, g1 i x * (- pderiv ψ i x)) volume :=
            integrable_finsetSum Finset.univ fun i _ ↦ hi_g1 i
          rw [integral_add hi_Dg0 hi_g1sum, integral_add hi_Dlap hi_g0,
            integral_finsetSum Finset.univ fun i _ ↦ hi_g1 i]
      _ = (∫ x : E, (aR x * (η x * u x) + g0 x) * ψ x) +
            ∑ i, ∫ x : E, g1 i x * (- pderiv ψ i x) := by
          rw [hval_Dlap, ← integral_add hi_av hi_g0]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hfirst]

/-- Fundamental `E₄` integral representation for a cutoff of a weak biharmonic solution (`n ≥ 5`):
`v₀ =ᵐ E₄ * (a_R * v₀) + w₀`, with `w₀` uniformly bounded on `closedBall x₀ r` whenever `η = 1` on `ball x₀ r₀` (`r < r₀`). -/
theorem repr_E4_cutoff (hn : 5 ≤ Module.finrank ℝ E) {Ω : Set E} {a u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hD : ∀ i j, MemLp (D i j) 2 (volume.restrict Ω))
    (hw1 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * pderiv φ i x ∂(volume.restrict Ω) =
        -(∫ x, G i x * φ x ∂(volume.restrict Ω)))
    (hw2 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i j, ∫ x, u x * bilinearIteratedFDerivTwo ℝ φ x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) ∂(volume.restrict Ω) =
        ∫ x, D i j x * φ x ∂(volume.restrict Ω))
    (hbi : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, (∑ i, D i i x) * (Δ φ) x ∂(volume.restrict Ω) =
        ∫ x, a x * u x * φ x ∂(volume.restrict Ω))
    {η : E → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) (hη_ball : tsupport η ⊆ ball x₀ R)
    (hav_int : Integrable (fun x : E ↦ (ball x₀ R).indicator a x * (η x * u x)) volume) :
    let aR : E → ℝ := (ball x₀ R).indicator a
    let g0 : E → ℝ := fun x ↦ -(Δ η) x * (∑ i, D i i x)
    let g1 : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦ 2 * pderiv η i x * (∑ j, D j j x)
    let g2 : E → ℝ := fun x ↦ 2 * (∑ i, pderiv η i x * G i x) + (Δ η) x * u x
    let w0 : E → ℝ := fun x ↦
      convK E4 g0 x + (∑ i, convK (dE4 i) (g1 i) x) + convK E2 g2 x
    ((fun x ↦ η x * u x) =ᵐ[volume] fun x ↦ convK E4 (fun y ↦ aR y * (η y * u y)) x + w0 x) ∧
    (∀ r r₀ : ℝ, 0 < r → r < r₀ → (∀ y ∈ ball x₀ r₀, η y = 1) →
      ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ x ∈ closedBall x₀ r, |w0 x| ≤ Mw) := by
  intro aR g0 g1 g2 w0
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc2 := c2_pos (E := E) (by omega)
  have hc4 := c4_pos (E := E) hn
  have hv_int : Integrable (fun x ↦ η x * u x) volume :=
    (memLp_and_integrable_mul_of_memLp_restrict hΩ hu hη_cd.continuous hη_supp hη_sub).2
  obtain ⟨hg0_int, hg1_int, hg2_int, hg_supp, hweak_bi⟩ :=
    weak_biharmonic_cutoff hΩ hu hG hD hw1 hw2 hbi hη_cd hη_supp hη_sub hη_ball hav_int
  have hη_cball : tsupport η ⊆ closedBall x₀ R := hη_ball.trans ball_subset_closedBall
  have hav_supp : ∀ y : E, y ∉ closedBall x₀ R → aR y * (η y * u y) = 0 := by
    intro y hy
    have hnt : y ∉ tsupport η := fun h ↦ hy (hη_cball h)
    simp [image_eq_zero_of_notMem_tsupport hnt]
  have hg0_supp : ∀ y : E, y ∉ closedBall x₀ R → g0 y = 0 :=
    fun y hy ↦ (hg_supp y fun h ↦ hy (hη_cball h)).1
  have hg1_supp : ∀ i (y : E), y ∉ closedBall x₀ R → g1 i y = 0 :=
    fun i y hy ↦ (hg_supp y fun h ↦ hy (hη_cball h)).2.1 i
  have hg2_supp : ∀ y : E, y ∉ closedBall x₀ R → g2 y = 0 :=
    fun y hy ↦ (hg_supp y fun h ↦ hy (hη_cball h)).2.2
  have hli_av : LocallyIntegrable (convK E4 fun y ↦ aR y * (η y * u y)) volume :=
    locallyIntegrable_convK (locallyIntegrable_E4 hn) hav_int hav_supp
  have hli_g0 : LocallyIntegrable (convK E4 g0) volume :=
    locallyIntegrable_convK (locallyIntegrable_E4 hn) hg0_int hg0_supp
  have hli_g1 : ∀ i, LocallyIntegrable (convK (dE4 i) (g1 i)) volume := fun i ↦
    locallyIntegrable_convK (locallyIntegrable_dE4 hn i) (hg1_int i) (hg1_supp i)
  have hli_g2 : LocallyIntegrable (convK E2 g2) volume :=
    locallyIntegrable_convK (locallyIntegrable_E2 (by omega)) hg2_int hg2_supp
  have hli_sum1 : LocallyIntegrable (fun x ↦ ∑ i, convK (dE4 i) (g1 i) x) volume :=
    locallyIntegrable_finsetSum Finset.univ fun i _ ↦ hli_g1 i
  have hli_w0 : LocallyIntegrable w0 volume := (hli_g0.add hli_sum1).add hli_g2
  constructor
  · -- Part 1: Liouville uniqueness for `h = v₀ - (T_R(v₀) + w₀)`
    let h : E → ℝ := fun x ↦ η x * u x - (convK E4 (fun y ↦ aR y * (η y * u y)) x + w0 x)
    have hh_li : LocallyIntegrable h volume := hv_int.locallyIntegrable.sub (hli_av.add hli_w0)
    have hE4_b : ∀ z : E, z ≠ 0 → |E4 z| ≤ (c4 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 4)) := by
      intro z _; unfold E4
      rw [abs_mul, abs_of_pos (inv_pos.2 hc4), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring]
    have hdE4_b : ∀ i (z : E), z ≠ 0 → |dE4 i z| ≤
        ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 3)) := by
      intro i z _; rw [show -((Module.finrank ℝ E : ℝ) - 3) = 3 - (Module.finrank ℝ E : ℝ) by ring]
      exact abs_dE4_le hn i z
    have hE2_b : ∀ z : E, z ≠ 0 → |E2 z| ≤ (c2 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
      intro z _; unfold E2
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring]
    have hh_decay : ∃ R₁ C : ℝ, 0 < R₁ ∧ 0 ≤ C ∧ ∀ x : E, R₁ ≤ ‖x‖ →
        |h x| ≤ C * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
      let R₁ : ℝ := max (2 * ‖x₀‖ + 4 * R) 2
      let C_av : ℝ := (c4 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) *
        ∫ y : E, |aR y * (η y * u y)|
      let C_g0 : ℝ := (c4 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) * ∫ y : E, |g0 y|
      let C_g1 : ℝ := ∑ i, (c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4) *
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 3) * ∫ y : E, |g1 i y|
      let C_g2 : ℝ := (c2 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2) * ∫ y : E, |g2 y|
      let C_tot : ℝ := (C_av + C_g0 + C_g1 + C_g2) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4)
      have hC_nn : 0 ≤ C_tot := by
        have h1 : 0 ≤ C_av := mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
        have h2 : 0 ≤ C_g0 := mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
        have h3 : 0 ≤ C_g1 := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)) (by positivity))
            (integral_nonneg fun _ ↦ abs_nonneg _)
        have h4 : 0 ≤ C_g2 := mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
        exact mul_nonneg (by linarith) (by positivity)
      refine ⟨R₁, C_tot, lt_of_lt_of_le zero_lt_two (le_max_right _ _), hC_nn, ?_⟩
      intro x hx
      have hx2 : 2 ≤ ‖x‖ := le_trans (le_max_right _ _) hx
      have hx_big : 2 * ‖x₀‖ + 4 * R ≤ ‖x‖ := le_trans (le_max_left _ _) hx
      have hx_half : ‖x‖ / 2 ≤ ‖x - x₀‖ := by
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        linarith
      have hx_far : 2 * R ≤ ‖x - x₀‖ := by linarith [norm_nonneg x₀]
      have hx_ge1 : 1 ≤ ‖x - x₀‖ := by linarith
      have hx_out : x ∉ closedBall x₀ R := by
        rw [mem_closedBall, dist_eq_norm, not_le]; linarith
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hx_out (hη_cball ht)
      have hpow_cmp : ∀ β : ℝ, (Module.finrank ℝ E : ℝ) - 4 ≤ β →
          ‖x - x₀‖ ^ (-β) ≤ ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := fun β hβ ↦
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      have hpow_x : ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) ≤
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < ‖x‖ / 2) hx_half
          (show 4 - (Module.finrank ℝ E : ℝ) ≤ 0 by linarith)
        have h2 : (‖x‖ / 2) ^ (4 - (Module.finrank ℝ E : ℝ)) =
            (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
            show -(4 - (Module.finrank ℝ E : ℝ)) = (Module.finrank ℝ E : ℝ) - 4 by ring, mul_comm]
        rwa [h2] at h1
      have b_av : |convK E4 (fun y ↦ aR y * (η y * u y)) x| ≤
          C_av * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        simpa [C_av, show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring] using
          abs_convK_le_of_far hR (inv_nonneg.2 hc4.le) (by linarith) hE4_b hav_int hav_supp hx_far
      have b_g0 : |convK E4 g0 x| ≤ C_g0 * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        simpa only [C_g0, show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring] using
          abs_convK_le_of_far hR (inv_nonneg.2 hc4.le) (by linarith) hE4_b hg0_int hg0_supp hx_far
      have b_g1 : |∑ i, convK (dE4 i) (g1 i) x| ≤
          C_g1 * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        dsimp only [C_g1]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := abs_convK_le_of_far hR (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith))
          (by linarith) (hdE4_b i) (hg1_int i) (hg1_supp i) hx_far
        refine hi.trans (mul_le_mul_of_nonneg_left (hpow_cmp _ (by linarith)) ?_)
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
      have b_g2 : |convK E2 g2 x| ≤ C_g2 * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        have h2 := abs_convK_le_of_far hR (inv_nonneg.2 hc2.le) (by linarith) hE2_b hg2_int hg2_supp hx_far
        refine h2.trans (mul_le_mul_of_nonneg_left (hpow_cmp _ (by linarith)) ?_)
        exact mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
      have htri : |h x| ≤ (C_av + C_g0 + C_g1 + C_g2) * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        have hh_eq : |h x| = |convK E4 (fun y ↦ aR y * (η y * u y)) x + w0 x| := by
          rw [show h x = -(convK E4 (fun y ↦ aR y * (η y * u y)) x + w0 x) by simp [h, hη0], abs_neg]
        rw [hh_eq]
        dsimp only [w0]
        have h1 := abs_add_le (convK E4 (fun y ↦ aR y * (η y * u y)) x)
          (convK E4 g0 x + (∑ i, convK (dE4 i) (g1 i) x) + convK E2 g2 x)
        have h2 := abs_add_le (convK E4 g0 x + ∑ i, convK (dE4 i) (g1 i) x) (convK E2 g2 x)
        have h3 := abs_add_le (convK E4 g0 x) (∑ i, convK (dE4 i) (g1 i) x)
        linarith
      have hsum_nn : 0 ≤ C_av + C_g0 + C_g1 + C_g2 := by
        have h1 : 0 ≤ C_av := mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
        have h2 : 0 ≤ C_g0 := mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
        have h3 : 0 ≤ C_g1 := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)) (by positivity))
            (integral_nonneg fun _ ↦ abs_nonneg _)
        have h4 : 0 ≤ C_g2 := mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (by positivity))
          (integral_nonneg fun _ ↦ abs_nonneg _)
        linarith
      calc |h x| ≤ (C_av + C_g0 + C_g1 + C_g2) * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := htri
        _ ≤ (C_av + C_g0 + C_g1 + C_g2) *
            ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_x hsum_nn
        _ = C_tot * ‖x‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by dsimp only [C_tot]; ring
    have hh_biharm : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x : E, h x * (Δ (Δ ψ)) x = 0 := by
      intro ψ hψ hψ_supp
      have hbi_cont := (contDiff_infty_laplacian (contDiff_infty_laplacian hψ)).continuous
      have hbi_supp := hasCompactSupport_laplacian (hasCompactSupport_laplacian hψ_supp)
      have hi_v : Integrable (fun x : E ↦ (η x * u x) * (Δ (Δ ψ)) x) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hv_int.locallyIntegrable hbi_cont hbi_supp
      have hi_av : Integrable (fun x : E ↦ convK E4 (fun y ↦ aR y * (η y * u y)) x * (Δ (Δ ψ)) x) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hli_av hbi_cont hbi_supp
      have hi_g0 : Integrable (fun x : E ↦ convK E4 g0 x * (Δ (Δ ψ)) x) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hli_g0 hbi_cont hbi_supp
      have hi_g1 : ∀ i, Integrable (fun x : E ↦ convK (dE4 i) (g1 i) x * (Δ (Δ ψ)) x) volume := fun i ↦
        integrable_mul_of_locallyIntegrable_hasCompactSupport (hli_g1 i) hbi_cont hbi_supp
      have hi_g2 : Integrable (fun x : E ↦ convK E2 g2 x * (Δ (Δ ψ)) x) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hli_g2 hbi_cont hbi_supp
      have hi_w0 : Integrable (fun x : E ↦ w0 x * (Δ (Δ ψ)) x) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hli_w0 hbi_cont hbi_supp
      have hv_av : ∫ x : E, convK E4 (fun y ↦ aR y * (η y * u y)) x * (Δ (Δ ψ)) x =
          ∫ y : E, (aR y * (η y * u y)) * ψ y := by
        rw [integral_convK_mul (locallyIntegrable_E4 hn) hav_int hav_supp hbi_cont hbi_supp]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_E4_mul_biharmonic hn (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hψ_supp y]
      have hv_g0 : ∫ x : E, convK E4 g0 x * (Δ (Δ ψ)) x = ∫ y : E, g0 y * ψ y := by
        rw [integral_convK_mul (locallyIntegrable_E4 hn) hg0_int hg0_supp hbi_cont hbi_supp]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_E4_mul_biharmonic hn (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hψ_supp y]
      have hv_g1 : ∀ i, ∫ x : E, convK (dE4 i) (g1 i) x * (Δ (Δ ψ)) x =
          ∫ y : E, g1 i y * (- pderiv ψ i y) := fun i ↦ by
        rw [integral_convK_mul (locallyIntegrable_dE4 hn i) (hg1_int i) (hg1_supp i) hbi_cont hbi_supp]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_dE4_mul_biharmonic hn (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hψ_supp i y]
      have hv_g2 : ∫ x : E, convK E2 g2 x * (Δ (Δ ψ)) x = ∫ y : E, g2 y * (Δ ψ) y := by
        rw [integral_convK_mul (locallyIntegrable_E2 (by omega)) hg2_int hg2_supp hbi_cont hbi_supp]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_E2_mul_laplacian (by omega)
          ((contDiff_infty_laplacian hψ).of_le (WithTop.coe_le_coe.2 le_top))
          (hasCompactSupport_laplacian hψ_supp) y]
      have hv_w0 : ∫ x : E, w0 x * (Δ (Δ ψ)) x =
          (∫ y : E, g0 y * ψ y) + (∑ i, ∫ y : E, g1 i y * (- pderiv ψ i y)) +
          ∫ y : E, g2 y * (Δ ψ) y := by
        have hfun : (fun x : E ↦ w0 x * (Δ (Δ ψ)) x) = fun x ↦
            (convK E4 g0 x * (Δ (Δ ψ)) x + ∑ i, convK (dE4 i) (g1 i) x * (Δ (Δ ψ)) x) +
            convK E2 g2 x * (Δ (Δ ψ)) x := by
          ext x; dsimp only [w0]; rw [add_mul, add_mul, Finset.sum_mul]
        have hi_g1sum : Integrable (fun x : E ↦ ∑ i, convK (dE4 i) (g1 i) x * (Δ (Δ ψ)) x) volume :=
          integrable_finsetSum Finset.univ fun i _ ↦ hi_g1 i
        have hi_g01 : Integrable (fun x : E ↦ convK E4 g0 x * (Δ (Δ ψ)) x +
            ∑ i, convK (dE4 i) (g1 i) x * (Δ (Δ ψ)) x) volume := hi_g0.add hi_g1sum
        rw [hfun, integral_add hi_g01 hi_g2, integral_add hi_g0 hi_g1sum,
          integral_finsetSum Finset.univ fun i _ ↦ hi_g1 i, hv_g0, hv_g2]
        simp_rw [hv_g1]
      have hi_av_psi : Integrable (fun y : E ↦ aR y * (η y * u y) * ψ y) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hav_int.locallyIntegrable
          hψ.continuous hψ_supp
      have hi_g0_psi : Integrable (fun y : E ↦ g0 y * ψ y) volume :=
        integrable_mul_of_locallyIntegrable_hasCompactSupport hg0_int.locallyIntegrable
          hψ.continuous hψ_supp
      have hsub : (fun x : E ↦ h x * (Δ (Δ ψ)) x) = fun x ↦
          (η x * u x) * (Δ (Δ ψ)) x -
          (convK E4 (fun y ↦ aR y * (η y * u y)) x * (Δ (Δ ψ)) x + w0 x * (Δ (Δ ψ)) x) := by
        ext x; dsimp only [h]; ring
      have hi_rhs : Integrable (fun x : E ↦
          convK E4 (fun y ↦ aR y * (η y * u y)) x * (Δ (Δ ψ)) x + w0 x * (Δ (Δ ψ)) x) volume :=
        hi_av.add hi_w0
      rw [hsub, integral_sub hi_v hi_rhs, integral_add hi_av hi_w0,
        hweak_bi ψ hψ hψ_supp, hv_av, hv_w0]
      have hadd_psi : ∫ x : E, (aR x * (η x * u x) + g0 x) * ψ x =
          (∫ x : E, aR x * (η x * u x) * ψ x) + ∫ x : E, g0 x * ψ x := by
        rw [← integral_add hi_av_psi hi_g0_psi]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hadd_psi]; ring
    have hae := ae_eq_zero_of_biharmonic_decay hn hh_li hh_decay hh_biharm
    filter_upwards [hae] with x hx
    exact sub_eq_zero.1 hx
  · -- Part 2: Uniform boundedness of `w0` on `closedBall x₀ r` for `0 < r < r₀`
    intro r r₀ _ hrr₀ hη_one
    have hδ : 0 < r₀ - r := by linarith
    have hvanish_ball : ∀ y ∈ ball x₀ r₀, g0 y = 0 ∧ (∀ i, g1 i y = 0) ∧ g2 y = 0 := by
      intro y hy
      have hev : η =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact hη_one z hz
      have hp0 : ∀ i, pderiv η i y = 0 := fun i ↦ pderiv_eq_zero_of_eventually_const hev i
      have hl0 : (Δ η) y = 0 := by
        rw [laplacian_eq_sum_pderiv (hη_cd.of_le (WithTop.coe_le_coe.2 le_top))]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hev_p : pderiv η i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          have hev_z : η =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            exact hη_one w hw
          exact pderiv_eq_zero_of_eventually_const hev_z i
        exact pderiv_eq_zero_of_eventually_const hev_p i
      exact ⟨by simp [g0, hl0], fun i ↦ by simp [g1, hp0 i], by simp [g2, hp0, hl0]⟩
    have hsep_of : ∀ x ∈ closedBall x₀ r, ∀ y : E, y ∉ ball x₀ r₀ → r₀ - r ≤ ‖x - y‖ := by
      intro x hx y hy
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm, not_lt] at hy
      have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
      rw [norm_sub_rev y x] at htri
      linarith
    have hE4_b : ∀ z : E, z ≠ 0 → |E4 z| ≤ (c4 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 4)) := by
      intro z _; unfold E4
      rw [abs_mul, abs_of_pos (inv_pos.2 hc4), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring]
    have hdE4_b : ∀ i (z : E), z ≠ 0 → |dE4 i z| ≤
        ((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 3)) := by
      intro i z _; rw [show -((Module.finrank ℝ E : ℝ) - 3) = 3 - (Module.finrank ℝ E : ℝ) by ring]
      exact abs_dE4_le hn i z
    have hE2_b : ∀ z : E, z ≠ 0 → |E2 z| ≤ (c2 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 2)) := by
      intro z _; unfold E2
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hc2),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring]
    let M0 : ℝ := ((c4 E)⁻¹ * (r₀ - r) ^ (-((Module.finrank ℝ E : ℝ) - 4))) * ∫ y : E, |g0 y|
    let M1 : ℝ := ∑ i, (((c4 E)⁻¹ * ((Module.finrank ℝ E : ℝ) - 4)) *
      (r₀ - r) ^ (-((Module.finrank ℝ E : ℝ) - 3))) * ∫ y : E, |g1 i y|
    let M2 : ℝ := ((c2 E)⁻¹ * (r₀ - r) ^ (-((Module.finrank ℝ E : ℝ) - 2))) * ∫ y : E, |g2 y|
    refine ⟨M0 + M1 + M2, ?_, ?_⟩
    · have h0 : 0 ≤ M0 := mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (Real.rpow_nonneg hδ.le _))
        (integral_nonneg fun _ ↦ abs_nonneg _)
      have h1 : 0 ≤ M1 := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith))
          (Real.rpow_nonneg hδ.le _)) (integral_nonneg fun _ ↦ abs_nonneg _)
      have h2 : 0 ≤ M2 := mul_nonneg (mul_nonneg (inv_nonneg.2 hc2.le) (Real.rpow_nonneg hδ.le _))
        (integral_nonneg fun _ ↦ abs_nonneg _)
      linarith
    · intro x hx
      have b0 : |convK E4 g0 x| ≤ M0 :=
        abs_convK_le_of_sep (inv_nonneg.2 hc4.le) (by linarith) hδ hE4_b hg0_int fun y hne ↦
          hsep_of x hx y fun hy ↦ hne (hvanish_ball y hy).1
      have b1 : |∑ i, convK (dE4 i) (g1 i) x| ≤ M1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          abs_convK_le_of_sep (mul_nonneg (inv_nonneg.2 hc4.le) (by linarith)) (by linarith) hδ
            (hdE4_b i) (hg1_int i) fun y hne ↦ hsep_of x hx y fun hy ↦ hne ((hvanish_ball y hy).2.1 i))
      have b2 : |convK E2 g2 x| ≤ M2 :=
        abs_convK_le_of_sep (inv_nonneg.2 hc2.le) (by linarith) hδ hE2_b hg2_int fun y hne ↦
          hsep_of x hx y fun hy ↦ hne (hvanish_ball y hy).2.2
      dsimp only [w0]
      have h1 := abs_add_le (convK E4 g0 x + ∑ i, convK (dE4 i) (g1 i) x) (convK E2 g2 x)
      have h2 := abs_add_le (convK E4 g0 x) (∑ i, convK (dE4 i) (g1 i) x)
      linarith

end

end Potential


noncomputable section

namespace Bootstrap

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian ENNReal NNReal
open HLS IBP FundSol Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Section 5A: Convolution a.e. integrability and local Lp helpers -/

lemma ae_integrable_convK {K g : E → ℝ} {x₀ : E} {R : ℝ}
    (hK : LocallyIntegrable K volume) (hg : Integrable g volume)
    (hg_supp : ∀ y : E, y ∉ closedBall x₀ R → g y = 0) :
    ∀ᵐ x : E ∂volume, Integrable (fun y : E ↦ K (x - y) * g y) volume := by
  have hm : ∀ m : ℕ, ∀ᵐ x : E ∂volume,
      Integrable (fun y : E ↦ K (x - y) * g y *
        (closedBall (0 : E) ((m : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x) volume := by
    intro m
    let φ : E → ℝ := (closedBall (0 : E) ((m : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ))
    have hprod : Integrable (fun p : E × E ↦ K (p.1 - p.2) * g p.2 * φ p.1) (volume.prod volume) := by
      refine integrable_prod_convK_mul (R := R) (S := (m : ℝ) + 1) zero_le_one
        hK hg hg_supp (measurable_const.indicator isClosed_closedBall.measurableSet)
        (fun x ↦ by by_cases h : x ∈ closedBall (0 : E) ((m : ℝ) + 1) <;> simp [φ, h])
        (fun x hx ↦ by simp [φ, hx])
    exact hprod.prod_right_ae
  filter_upwards [ae_all_iff.2 hm] with x hx
  let m : ℕ := ⌈‖x‖⌉₊
  have hmem : x ∈ closedBall (0 : E) ((m : ℝ) + 1) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x‖ ≤ (m : ℝ) := Nat.le_ceil ‖x‖
    linarith
  simpa only [indicator_of_mem hmem, mul_one] using hx m

lemma memLp_mono_exponent_of_support_closedBall {f : E → ℝ} {x₀ : E} {R p₁ p₂ : ℝ}
    (hp : p₁ ≤ p₂) (hf : MemLp f (ENNReal.ofReal p₂) volume)
    (hsupp : ∀ x : E, x ∉ closedBall x₀ R → f x = 0) :
    MemLp f (ENNReal.ofReal p₁) volume := by
  have hfin : volume (closedBall x₀ R) < ⊤ := measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict (closedBall x₀ R)) := ⟨by simpa using hfin⟩
  have hind : (closedBall x₀ R).indicator f = f := by
    ext x
    by_cases hx : x ∈ closedBall x₀ R
    · simp [hx]
    · simp [hx, hsupp x hx]
  rw [← hind, memLp_indicator_iff_restrict isClosed_closedBall.measurableSet]
  exact (hf.restrict (closedBall x₀ R)).mono_exponent (ENNReal.ofReal_le_ofReal hp)

lemma integrable_of_memLp_support_closedBall {f : E → ℝ} {x₀ : E} {R p : ℝ}
    (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hsupp : ∀ x : E, x ∉ closedBall x₀ R → f x = 0) :
    Integrable f volume := by
  have h1 := memLp_mono_exponent_of_support_closedBall hp hf hsupp
  rw [ENNReal.ofReal_one] at h1
  exact memLp_one_iff_integrable.1 h1

lemma memLp_of_bdd_support_closedBall {f : E → ℝ} {x₀ : E} {R M p : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hsupp : ∀ x : E, x ∉ closedBall x₀ R → f x = 0)
    (hbdd : ∀ x ∈ closedBall x₀ R, |f x| ≤ M) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hconst : MemLp ((closedBall x₀ R).indicator fun _ : E ↦ M) (ENNReal.ofReal p) volume :=
    memLp_indicator_const (ENNReal.ofReal p) isClosed_closedBall.measurableSet M
      (Or.inr measure_closedBall_lt_top.ne)
  refine hconst.mono' hf_meas (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ closedBall x₀ R
  · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hbdd x hx
  · rw [indicator_of_notMem hx, hsupp x hx, norm_zero]

lemma holderTriple_ofReal {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / p + 1 / q = 1 / r) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_add (inv_nonneg.2 hp.le) (inv_nonneg.2 hq.le)]
  congr 1
  simpa only [one_div] using h

/-! ### Section 5B: Case `n = 4` (immediate from `E₂` representation + `I₂` HLS) -/

theorem case_dim_four (hn : Module.finrank ℝ E = 4) {Ω : Set E} {u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hD : ∀ i j, MemLp (D i j) 2 (volume.restrict Ω))
    (hw1 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * pderiv φ i x ∂(volume.restrict Ω) =
        -(∫ x, G i x * φ x ∂(volume.restrict Ω)))
    (hw2 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i j, ∫ x, u x * bilinearIteratedFDerivTwo ℝ φ x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) ∂(volume.restrict Ω) =
        ∫ x, D i j x * φ x ∂(volume.restrict Ω))
    {q : ℝ} (hq : 1 ≤ q) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict U) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨R₀, hR₀_pos, hball_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  let R : ℝ := R₀ / 2
  have hR_pos : 0 < R := by positivity
  let η : ContDiffBump x₀ := ⟨R / 2, R, by linarith, by linarith⟩
  have hη_sub : tsupport (η : E → ℝ) ⊆ Ω := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_ball (by change R < R₀; dsimp only [R]; linarith)).trans hball_sub
  let Lv : E → ℝ := fun x ↦
    η x * (∑ i, D i i x) + 2 * (∑ i, pderiv η i x * G i x) + (Δ (η : E → ℝ)) x * u x
  obtain ⟨_, _, hLv_mem2, _, hLv_supp, _⟩ :=
    weak_laplacian_cutoff hΩ hu hG hD hw1 hw2 η.contDiff η.hasCompactSupport hη_sub
  have hrepr : (fun x ↦ η x * u x) =ᵐ[volume] convK E2 Lv :=
    repr_E2_cutoff (by omega) hΩ hu hG hD hw1 hw2 η.contDiff η.hasCompactSupport hη_sub
  let q' : ℝ := max q 3
  have hq'_ge3 : 3 ≤ q' := le_max_right q 3
  have hq_le_q' : q ≤ q' := le_max_left q 3
  have hq'_pos : 0 < q' := by linarith
  let p : ℝ := 1 / (1 / q' + 1 / 2)
  have hp_gt1 : 1 < p := by
    dsimp only [p]
    rw [lt_div_iff₀ (by positivity)]
    have : 1 / q' ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq'_ge3
    linarith
  have hp_lt2 : p < 2 := by
    dsimp only [p]
    rw [div_lt_iff₀ (by positivity)]
    have : 0 < 1 / q' := by positivity
    linarith
  have hp_lt_n2 : p < (Module.finrank ℝ E : ℝ) / 2 := by
    rw [hn]; norm_num; linarith
  have hq'_eq : 1 / (1 / p - 2 / (Module.finrank ℝ E : ℝ)) = q' := by
    rw [hn]; dsimp only [p]
    have hq'ne : q' ≠ 0 := hq'_pos.ne'
    have hden : 1 / q' + 1 / 2 ≠ 0 := by positivity
    field_simp [hq'ne, hden]
    ring
  have hLv_mem2' : MemLp Lv (ENNReal.ofReal 2) volume := by
    simpa [ENNReal.ofReal_ofNat] using hLv_mem2
  have hLv_memp : MemLp Lv (ENNReal.ofReal p) volume :=
    memLp_mono_exponent_of_support_closedBall (x₀ := x₀) (R := R) hp_lt2.le hLv_mem2'
      (fun x hx ↦ hLv_supp x (by simpa [η.tsupport_eq] using hx))
  obtain ⟨_, _, hHLS⟩ := hls_memLp (E := E) (α := 2) (p := p) zero_lt_two hp_gt1 hp_lt_n2
  have hI2 : MemLp (fun x : E ↦ ∫ y : E, ‖x - y‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * Lv y)
      (ENNReal.ofReal q') volume := by
    rw [← hq'_eq]
    exact (hHLS Lv hLv_memp).1
  have hconv_eq : convK E2 Lv = fun x : E ↦
      -(c2 E)⁻¹ * ∫ y : E, ‖x - y‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * Lv y := by
    ext x
    unfold convK E2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have hconv_mem : MemLp (convK E2 Lv) (ENNReal.ofReal q') volume := by
    rw [hconv_eq]; exact hI2.const_mul (-(c2 E)⁻¹)
  have hv_mem : MemLp (fun x ↦ η x * u x) (ENNReal.ofReal q') volume :=
    hconv_mem.ae_eq hrepr.symm
  let U : Set E := ball x₀ (R / 2)
  refine ⟨U, isOpen_ball, mem_ball_self (by positivity), ?_, ?_⟩
  · exact (ball_subset_ball (by dsimp only [R]; linarith)).trans hball_sub
  · have hfin : volume U < ⊤ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hfin⟩
    have hu_eq : u =ᵐ[volume.restrict U] fun x ↦ η x * u x := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have h1 : η x = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hx)
      simp [h1]
    have hu_q' : MemLp u (ENNReal.ofReal q') (volume.restrict U) :=
      (hv_mem.restrict U).ae_eq hu_eq.symm
    exact hu_q'.mono_exponent (ENNReal.ofReal_le_ofReal hq_le_q')

/-! ### Section 5C: Small-ball `L^{n/4}` decay and operator bound for `T_R` (`n ≥ 5`) -/

lemma tendsto_eLpNorm_indicator_ball_zero (hn : 5 ≤ Module.finrank ℝ E)
    {Ω : Set E} {a : E → ℝ} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (ha : MemLp a (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ closedBall x₀ R ⊆ Ω ∧
      eLpNorm ((ball x₀ R).indicator a) (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) volume ≤
        ENNReal.ofReal ε := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  let s : ℝ := (Module.finrank ℝ E : ℝ) / 4
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs_pos).ne'
  have hs_ne_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨R₀, hR₀_pos, hball_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  let R₁ : ℝ := R₀ / 2
  have hR₁_pos : 0 < R₁ := by positivity
  have hcb_sub : closedBall x₀ R₁ ⊆ Ω :=
    (closedBall_subset_ball (by dsimp only [R₁]; linarith)).trans hball_sub
  let a0 : E → ℝ := (closedBall x₀ R₁).indicator a
  have ha0 : MemLp a0 (ENNReal.ofReal s) volume := by
    rw [memLp_indicator_iff_restrict isClosed_closedBall.measurableSet]
    exact ha.mono_measure (Measure.restrict_mono hcb_sub le_rfl)
  have hbound_fin : ∫⁻ x : E, ‖a0 x‖ₑ ^ s ≠ ⊤ := by
    have hlt := ha0.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs_ne0 hs_ne_top,
      ENNReal.toReal_ofReal hs_pos.le] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hs_pos)] at hlt
    exact lt_irrefl ⊤ hlt
  let r : ℕ → ℝ := fun k ↦ R₁ / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hr_le : ∀ k : ℕ, r k ≤ R₁ := fun k ↦ by
    dsimp only [r]
    exact div_le_self hR₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha_ind_meas : ∀ k : ℕ, AEStronglyMeasurable ((ball x₀ (r k)).indicator a) volume := fun k ↦ by
    have hsub : ball x₀ (r k) ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_le k))).trans hcb_sub
    have hmem : MemLp ((ball x₀ (r k)).indicator a) (ENNReal.ofReal s) volume := by
      rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet]
      exact ha.mono_measure (Measure.restrict_mono hsub le_rfl)
    exact hmem.aestronglyMeasurable
  have hlim_lint : Tendsto (fun k : ℕ ↦ ∫⁻ x : E, ‖(ball x₀ (r k)).indicator a x‖ₑ ^ s)
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) := by simp
    rw [hzero]
    refine tendsto_lintegral_of_dominated_convergence' (fun x : E ↦ ‖a0 x‖ₑ ^ s)
      (fun k ↦ (ha_ind_meas k).enorm.pow_const s)
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) hbound_fin ?_
    · by_cases hx : x ∈ ball x₀ (r k)
      · have hx0 : x ∈ closedBall x₀ R₁ :=
          closedBall_subset_closedBall (hr_le k) (ball_subset_closedBall hx)
        simp [a0, hx, hx0]
      · simp [hx, ENNReal.zero_rpow_of_pos hs_pos]
    · have hae_ne : ∀ᵐ x : E ∂volume, x ≠ x₀ := by
        rw [ae_iff]; simp
      filter_upwards [hae_ne] with x hx
      have hdist_pos : 0 < dist x x₀ := dist_pos.2 hx
      have hr_zero : Tendsto r atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ R₁ * (1 / ((k : ℝ) + 1))) atTop (𝓝 (R₁ * 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R₁
        simpa only [mul_one_div, mul_zero] using h1
      have hev : ∀ᶠ k in atTop, ‖(ball x₀ (r k)).indicator a x‖ₑ ^ s = 0 := by
        filter_upwards [hr_zero.eventually (gt_mem_nhds hdist_pos)] with k hk
        have hnot : x ∉ ball x₀ (r k) := by rw [mem_ball, not_lt]; exact hk.le
        simp [hnot, ENNReal.zero_rpow_of_pos hs_pos]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)
  have hlim_norm : Tendsto (fun k : ℕ ↦
      eLpNorm ((ball x₀ (r k)).indicator a) (ENNReal.ofReal s) volume) atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ≥0∞ ↦ t ^ (1 / s)) := ENNReal.continuous_rpow_const
    have h0 : (0 : ℝ≥0∞) ^ (1 / s) = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.2 hs_pos)
    have ht := (hcont.tendsto 0).comp hlim_lint
    rw [h0] at ht
    refine ht.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs_ne0 hs_ne_top, ENNReal.toReal_ofReal hs_pos.le]
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  obtain ⟨k, hk⟩ := (hlim_norm.eventually (gt_mem_nhds hε_pos)).exists
  refine ⟨r k, hr_pos k, (closedBall_subset_closedBall (hr_le k)).trans hcb_sub, hk.le⟩

/-- `L^p → L^p` operator norm bound for `T(f) = E₄ * (a_R * f)` when `p > n / (n - 4)` (`n ≥ 5`). -/
lemma op_bound_T (hn : 5 ≤ Module.finrank ℝ E) {p : ℝ}
    (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ aR f : E → ℝ,
      MemLp aR (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) volume →
      MemLp f (ENNReal.ofReal p) volume →
      MemLp (fun x ↦ aR x * f x)
        (ENNReal.ofReal (1 / (4 / (Module.finrank ℝ E : ℝ) + 1 / p))) volume ∧
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm aR (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) volume *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc4 := c4_pos (E := E) hn
  let n : ℝ := Module.finrank ℝ E
  have hn_pos : 0 < n := by dsimp only [n]; linarith
  have hn4_pos : 0 < n - 4 := by dsimp only [n]; linarith
  have hp_pos : 0 < p := lt_trans (div_pos hn_pos hn4_pos) hp
  let r : ℝ := 1 / (4 / n + 1 / p)
  have hr_den_pos : 0 < 4 / n + 1 / p := by positivity
  have hr_pos : 0 < r := by positivity
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [lt_div_iff₀ hr_den_pos]
    have h1 : 1 / p < (n - 4) / n := by
      rw [div_lt_div_iff₀ hp_pos hn_pos]
      have hmul := (div_lt_iff₀ hn4_pos).1 hp
      nlinarith
    have h2 : 4 / n + (n - 4) / n = 1 := by field_simp [hn_pos.ne']; ring
    linarith
  have hr_lt_n4 : r < n / 4 := by
    dsimp only [r]
    rw [div_lt_iff₀ hr_den_pos]
    have : 0 < (n / 4) * (1 / p) := by positivity
    have h4 : (n / 4) * (4 / n) = 1 := by field_simp [hn_pos.ne']
    nlinarith
  have hp_eq : 1 / (1 / r - 4 / n) = p := by
    dsimp only [r]
    have h1 : 1 / (1 / (4 / n + 1 / p)) = 4 / n + 1 / p := one_div_one_div _
    rw [h1, add_sub_cancel_left, one_div_one_div]
  obtain ⟨Chls, hChls_pos, hHLS⟩ := hls_memLp (E := E) (α := 4) (p := r)
    (by norm_num) hr_gt1 hr_lt_n4
  refine ⟨(c4 E)⁻¹ * (Chls : ℝ), mul_pos (inv_pos.2 hc4) (NNReal.coe_pos.2 hChls_pos), ?_⟩
  intro aR f haR hf
  have : ENNReal.HolderTriple (ENNReal.ofReal (n / 4)) (ENNReal.ofReal p) (ENNReal.ofReal r) := by
    refine holderTriple_ofReal (by positivity) hp_pos hr_pos ?_
    dsimp only [r]
    rw [one_div_one_div]
    field_simp [hn_pos.ne', hp_pos.ne']
  have haf_mem : MemLp (fun x ↦ aR x * f x) (ENNReal.ofReal r) volume :=
    hf.mul' haR
  have haf_norm : eLpNorm (fun x ↦ aR x * f x) (ENNReal.ofReal r) volume ≤
      eLpNorm aR (ENNReal.ofReal (n / 4)) volume * eLpNorm f (ENNReal.ofReal p) volume := by
    have hsm : (aR • f : E → ℝ) = fun x ↦ aR x * f x := funext fun _ ↦ smul_eq_mul _ _
    rw [← hsm]
    exact eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable haR.aestronglyMeasurable
  obtain ⟨hI4_mem, hI4_norm⟩ := hHLS (fun x ↦ aR x * f x) haf_mem
  rw [hp_eq] at hI4_mem hI4_norm
  have hconv_eq : convK E4 (fun y ↦ aR y * f y) = fun x ↦
      (c4 E)⁻¹ * ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y) := by
    ext x
    unfold convK E4
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have hT_mem : MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume := by
    rw [hconv_eq]; exact hI4_mem.const_mul (c4 E)⁻¹
  have hT_norm : eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((c4 E)⁻¹ * (Chls : ℝ)) *
        eLpNorm aR (ENNReal.ofReal (n / 4)) volume * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [hconv_eq]
    have hsmul : eLpNorm (fun x : E ↦ (c4 E)⁻¹ *
          ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y))
        (ENNReal.ofReal p) volume =
        ‖(c4 E)⁻¹‖ₑ * eLpNorm (fun x : E ↦
          ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y))
        (ENNReal.ofReal p) volume := by
      have hcsm : ((c4 E)⁻¹ • fun x : E ↦
            ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y)) =
          fun x : E ↦ (c4 E)⁻¹ *
            ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y) :=
        funext fun _ ↦ smul_eq_mul _ _
      rw [← hcsm]
      exact eLpNorm_const_smul (c4 E)⁻¹ _ (ENNReal.ofReal p) volume
    have hen : ‖(c4 E)⁻¹‖ₑ = ENNReal.ofReal (c4 E)⁻¹ := by
      rw [Real.enorm_eq_ofReal (inv_nonneg.2 hc4.le)]
    have hChls_eq : (Chls : ℝ≥0∞) = ENNReal.ofReal (Chls : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    calc eLpNorm (fun x : E ↦ (c4 E)⁻¹ *
            ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y))
          (ENNReal.ofReal p) volume
        = ENNReal.ofReal (c4 E)⁻¹ * eLpNorm (fun x : E ↦
            ∫ y : E, ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) * (aR y * f y))
          (ENNReal.ofReal p) volume := by rw [hsmul, hen]
      _ ≤ ENNReal.ofReal (c4 E)⁻¹ * ((Chls : ℝ≥0∞) *
            eLpNorm (fun x ↦ aR x * f x) (ENNReal.ofReal r) volume) :=
          mul_le_mul' le_rfl hI4_norm
      _ ≤ ENNReal.ofReal (c4 E)⁻¹ * ((Chls : ℝ≥0∞) *
            (eLpNorm aR (ENNReal.ofReal (n / 4)) volume * eLpNorm f (ENNReal.ofReal p) volume)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl haf_norm)
      _ = ENNReal.ofReal ((c4 E)⁻¹ * (Chls : ℝ)) *
            eLpNorm aR (ENNReal.ofReal (n / 4)) volume * eLpNorm f (ENNReal.ofReal p) volume := by
          rw [hChls_eq, ENNReal.ofReal_mul (inv_nonneg.2 hc4.le), mul_assoc, mul_assoc]
  exact ⟨haf_mem, hT_mem, hT_norm⟩

/-! ### Section 5D: 5-line Fatou fixed-point upgrade lemma (`L^p` → `L^{p'}`) -/

lemma eLpNorm_rpow_eq_lintegral {f : E → ℝ} {p : ℝ} (hp : 0 < p) :
    (eLpNorm f (ENNReal.ofReal p) volume) ^ p = ∫⁻ x : E, ‖f x‖ₑ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Fixed-point regularity upgrade via Neumann iteration + `lintegral_tsum` + Fatou (`lintegral_liminf_le'`). -/
lemma memLp_upgrade_of_contraction (hn : 5 ≤ Module.finrank ℝ E)
    {x₀ : E} {R p p' : ℝ}
    (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < p)
    (hp' : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < p')
    {aR v₁ h : E → ℝ}
    (haR_mem : MemLp aR (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) volume)
    (haR_supp : ∀ y : E, y ∉ closedBall x₀ R → aR y = 0)
    (hT_p : ∀ f : E → ℝ, MemLp f (ENNReal.ofReal p) volume →
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ≤
        (1 / 2 : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume)
    (hT_p' : ∀ f : E → ℝ, MemLp f (ENNReal.ofReal p') volume →
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p') volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p') volume ≤
        (1 / 2 : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p') volume)
    (hv₁_p : MemLp v₁ (ENNReal.ofReal p) volume)
    (hh_p : MemLp h (ENNReal.ofReal p) volume)
    (hh_p' : MemLp h (ENNReal.ofReal p') volume)
    (heq : v₁ =ᵐ[volume] fun x ↦ convK E4 (fun y ↦ aR y * v₁ y) x + h x) :
    MemLp v₁ (ENNReal.ofReal p') volume := by
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hcrit_ge1 : (1 : ℝ) < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_gt1 : 1 < p := lt_trans hcrit_ge1 hp
  have hp'_gt1 : 1 < p' := lt_trans hcrit_ge1 hp'
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt1.le
  have hp'_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp'_gt1.le
  -- Helper: T_R(f₁) - T_R(f₂) =ᵐ T_R(f₁ - f₂) for f₁, f₂ ∈ L^p
  obtain ⟨_, _, hop_p⟩ := op_bound_T hn hp
  have hT_sub : ∀ f₁ f₂ : E → ℝ, MemLp f₁ (ENNReal.ofReal p) volume →
      MemLp f₂ (ENNReal.ofReal p) volume →
      (fun x ↦ convK E4 (fun y ↦ aR y * f₁ y) x - convK E4 (fun y ↦ aR y * f₂ y) x) =ᵐ[volume]
        convK E4 (fun y ↦ aR y * (f₁ y - f₂ y)) := by
    intro f₁ f₂ hf₁ hf₂
    have hr_gt1 : 1 ≤ 1 / (4 / (Module.finrank ℝ E : ℝ) + 1 / p) := by
      have h1 : 1 / p < ((Module.finrank ℝ E : ℝ) - 4) / (Module.finrank ℝ E : ℝ) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4)).1 hp
        nlinarith
      have h2 : 4 / (Module.finrank ℝ E : ℝ) + ((Module.finrank ℝ E : ℝ) - 4) / (Module.finrank ℝ E : ℝ) = 1 := by
        field_simp [(by linarith : (Module.finrank ℝ E : ℝ) ≠ 0)]; ring
      rw [le_div_iff₀ (by positivity)]; linarith
    have hint1 : Integrable (fun y ↦ aR y * f₁ y) volume :=
      integrable_of_memLp_support_closedBall (x₀ := x₀) (R := R) hr_gt1 (hop_p aR f₁ haR_mem hf₁).1
        (fun y hy ↦ by simp [haR_supp y hy])
    have hint2 : Integrable (fun y ↦ aR y * f₂ y) volume :=
      integrable_of_memLp_support_closedBall (x₀ := x₀) (R := R) hr_gt1 (hop_p aR f₂ haR_mem hf₂).1
        (fun y hy ↦ by simp [haR_supp y hy])
    have hae1 := ae_integrable_convK (x₀ := x₀) (R := R) (locallyIntegrable_E4 hn) hint1
      (fun y hy ↦ by simp [haR_supp y hy])
    have hae2 := ae_integrable_convK (x₀ := x₀) (R := R) (locallyIntegrable_E4 hn) hint2
      (fun y hy ↦ by simp [haR_supp y hy])
    filter_upwards [hae1, hae2] with x h1 h2
    unfold convK
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  -- Neumann iterates: f 0 = 0, f (m + 1) = T_R(f m) + h
  let f : ℕ → E → ℝ := Nat.rec (fun _ ↦ 0) fun _ prev x ↦ convK E4 (fun y ↦ aR y * prev y) x + h x
  have hf_p : ∀ m : ℕ, MemLp (f m) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x ↦ v₁ x - f m x) (ENNReal.ofReal p) volume ≤
        (1 / 2 : ℝ≥0∞) ^ m * eLpNorm v₁ (ENNReal.ofReal p) volume := by
    intro m
    induction m with
    | zero =>
      refine ⟨MemLp.zero, ?_⟩
      simp [f]
    | succ m ih =>
      have hTm := hT_p (f m) ih.1
      have hfm1 : MemLp (f (m + 1)) (ENNReal.ofReal p) volume := hTm.1.add hh_p
      have hdiff_ae : (fun x ↦ v₁ x - f (m + 1) x) =ᵐ[volume]
          convK E4 (fun y ↦ aR y * (v₁ y - f m y)) := by
        filter_upwards [heq, hT_sub v₁ (f m) hv₁_p ih.1] with x hx hsub
        change v₁ x - (convK E4 (fun y ↦ aR y * f m y) x + h x) = _
        linarith
      have hle : eLpNorm (fun x ↦ v₁ x - f (m + 1) x) (ENNReal.ofReal p) volume ≤
          (1 / 2 : ℝ≥0∞) ^ (m + 1) * eLpNorm v₁ (ENNReal.ofReal p) volume := by
        rw [eLpNorm_congr_ae hdiff_ae]
        calc eLpNorm (convK E4 fun y ↦ aR y * (v₁ y - f m y)) (ENNReal.ofReal p) volume
            ≤ (1 / 2 : ℝ≥0∞) * eLpNorm (fun x ↦ v₁ x - f m x) (ENNReal.ofReal p) volume :=
              (hT_p (fun x ↦ v₁ x - f m x) (hv₁_p.sub ih.1)).2
          _ ≤ (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ m * eLpNorm v₁ (ENNReal.ofReal p) volume) :=
              mul_le_mul' le_rfl ih.2
          _ = (1 / 2 : ℝ≥0∞) ^ (m + 1) * eLpNorm v₁ (ENNReal.ofReal p) volume := by
              rw [pow_succ', mul_assoc]
      exact ⟨hfm1, hle⟩
  have hf_p' : ∀ m : ℕ, MemLp (f m) (ENNReal.ofReal p') volume ∧
      eLpNorm (f m) (ENNReal.ofReal p') volume ≤
        2 * eLpNorm h (ENNReal.ofReal p') volume := by
    intro m
    induction m with
    | zero =>
      refine ⟨MemLp.zero, ?_⟩
      simp [f]
    | succ m ih =>
      have hTm := hT_p' (f m) ih.1
      have hfm1 : MemLp (f (m + 1)) (ENNReal.ofReal p') volume := hTm.1.add hh_p'
      have htri := eLpNorm_add_le hTm.1.aestronglyMeasurable hh_p'.aestronglyMeasurable hp'_ge1
      have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
        rw [one_div, ENNReal.inv_mul_cancel two_ne_zero (by simp)]
      have hle : eLpNorm (f (m + 1)) (ENNReal.ofReal p') volume ≤
          2 * eLpNorm h (ENNReal.ofReal p') volume := by
        calc eLpNorm (f (m + 1)) (ENNReal.ofReal p') volume
            ≤ eLpNorm (convK E4 fun y ↦ aR y * f m y) (ENNReal.ofReal p') volume +
                eLpNorm h (ENNReal.ofReal p') volume := htri
          _ ≤ (1 / 2 : ℝ≥0∞) * eLpNorm (f m) (ENNReal.ofReal p') volume +
                eLpNorm h (ENNReal.ofReal p') volume := add_le_add hTm.2 le_rfl
          _ ≤ (1 / 2 : ℝ≥0∞) * (2 * eLpNorm h (ENNReal.ofReal p') volume) +
                eLpNorm h (ENNReal.ofReal p') volume := add_le_add (mul_le_mul' le_rfl ih.2) le_rfl
          _ = 2 * eLpNorm h (ENNReal.ofReal p') volume := by
              rw [← mul_assoc, hhalf2, one_mul, two_mul]
      exact ⟨hfm1, hle⟩
  -- Step 1: `f m → v₁` a.e. via `lintegral_tsum`
  have hmeas_diff : ∀ m : ℕ, AEMeasurable (fun x : E ↦ ‖v₁ x - f m x‖ₑ ^ p) volume :=
    fun m ↦ ((hv₁_p.sub (hf_p m).1).aestronglyMeasurable.enorm).pow_const p
  have htsum_ne_top : ∫⁻ x : E, ∑' m : ℕ, ‖v₁ x - f m x‖ₑ ^ p ≠ ⊤ := by
    rw [lintegral_tsum hmeas_diff]
    let r : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ p)
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2
        (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
    have hgeom_ne_top : (∑' m : ℕ, r ^ m) ≠ ⊤ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr_lt1).ne'
    have hterm_le : ∀ m : ℕ, ∫⁻ x : E, ‖v₁ x - f m x‖ₑ ^ p ≤
        r ^ m * (eLpNorm v₁ (ENNReal.ofReal p) volume) ^ p := by
      intro m
      rw [← eLpNorm_rpow_eq_lintegral (by linarith)]
      have h1 := ENNReal.rpow_le_rpow (hf_p m).2 (by linarith : 0 ≤ p)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p)] at h1
      have hhalf_eq : ((1 / 2 : ℝ≥0∞) ^ m) ^ p = r ^ m := by
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [h12, ← ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ p),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
      rwa [hhalf_eq] at h1
    have hle_sum : (∑' m : ℕ, ∫⁻ x : E, ‖v₁ x - f m x‖ₑ ^ p) ≤
        (∑' m : ℕ, r ^ m) * (eLpNorm v₁ (ENNReal.ofReal p) volume) ^ p := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum hterm_le
    have hvp_ne_top : (eLpNorm v₁ (ENNReal.ofReal p) volume) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) hv₁_p.eLpNorm_lt_top.ne
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hgeom_ne_top hvp_ne_top) hle_sum
  have hae_fin : ∀ᵐ x : E ∂volume, ∑' m : ℕ, ‖v₁ x - f m x‖ₑ ^ p < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_diff) htsum_ne_top
  have hae_lim : ∀ᵐ x : E ∂volume, Tendsto (fun m : ℕ ↦ ‖f m x‖ₑ ^ p') atTop (𝓝 (‖v₁ x‖ₑ ^ p')) := by
    filter_upwards [hae_fin] with x hx
    have hsum_real : Summable (fun m : ℕ ↦ (‖v₁ x - f m x‖ₑ ^ p).toReal) :=
      ENNReal.summable_toReal hx.ne
    have ht_pow : Tendsto (fun m : ℕ ↦ |v₁ x - f m x| ^ p) atTop (𝓝 0) := by
      refine hsum_real.tendsto_atTop_zero.congr fun m ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith : 0 ≤ p),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    have ht_abs : Tendsto (fun m : ℕ ↦ |v₁ x - f m x|) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto 0).comp ht_pow
      rw [Real.zero_rpow (one_div_pos.2 (by linarith)).ne'] at h1
      refine h1.congr fun m ↦ ?_
      simp only [Function.comp_apply, ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
    have ht_fm : Tendsto (fun m : ℕ ↦ f m x) atTop (𝓝 (v₁ x)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht_abs) δ hδ
      refine ⟨N, fun m hm ↦ ?_⟩
      simpa [Real.dist_eq, abs_sub_comm] using hN m hm
    have hcont : Continuous (fun t : ℝ ↦ ‖t‖ₑ ^ p') :=
      ENNReal.continuous_rpow_const.comp continuous_enorm
    exact (hcont.tendsto (v₁ x)).comp ht_fm
  -- Step 2: Fatou's lemma gives `∫⁻ ‖v₁‖ₑ ^ p' < ⊤`
  have hfatou : ∫⁻ x : E, ‖v₁ x‖ₑ ^ p' ≤ (2 * eLpNorm h (ENNReal.ofReal p') volume) ^ p' := by
    calc ∫⁻ x : E, ‖v₁ x‖ₑ ^ p'
        = ∫⁻ x : E, liminf (fun m : ℕ ↦ ‖f m x‖ₑ ^ p') atTop :=
          lintegral_congr_ae (hae_lim.mono fun _ hx ↦ hx.liminf_eq.symm)
      _ ≤ liminf (fun m : ℕ ↦ ∫⁻ x : E, ‖f m x‖ₑ ^ p') atTop :=
          lintegral_liminf_le' fun m ↦ ((hf_p' m).1.aestronglyMeasurable.enorm).pow_const p'
      _ ≤ (2 * eLpNorm h (ENNReal.ofReal p') volume) ^ p' := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun m ↦ ?_).frequently
          rw [← eLpNorm_rpow_eq_lintegral (by linarith)]
          exact ENNReal.rpow_le_rpow (hf_p' m).2 (by linarith : 0 ≤ p')
  refine ⟨hv₁_p.aestronglyMeasurable, ?_⟩
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hp't : ENNReal.ofReal p' ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp'0 hp't, ENNReal.toReal_ofReal (by linarith)]
  have hfin_rhs : (2 * eLpNorm h (ENNReal.ofReal p') volume) ^ p' < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by linarith)
      (ENNReal.mul_lt_top (by simp) hh_p'.eLpNorm_lt_top).ne
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (by linarith))
    (lt_of_le_of_lt hfatou hfin_rhs).ne

/-! ### Section 5E: Exterior decay in `L^s` and single commutator bootstrap step (`p → p'`) -/

lemma memLp_compl_ball_of_rpow_decay (hn : 5 ≤ Module.finrank ℝ E)
    {x₀ : E} {R C s : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hs : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < s)
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hdec : ∀ x : E, x ∉ ball x₀ (2 * R) → |f x| ≤ C * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ))) :
    MemLp ((ball x₀ (2 * R))ᶜ.indicator f) (ENNReal.ofReal s) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hs_pos : 0 < s := lt_trans (div_pos (by linarith) (by linarith)) hs
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs_pos).ne'
  have hst : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hβ : (4 - (Module.finrank ℝ E : ℝ)) * s < -(Module.finrank ℝ E : ℝ) := by
    have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4)).1 hs
    nlinarith
  refine ⟨hf_meas.indicator isOpen_ball.isClosed_compl.measurableSet, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hst, ENNReal.toReal_ofReal hs_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hs_pos.le) ?_
  have hlint_le : ∫⁻ x : E, ‖(ball x₀ (2 * R))ᶜ.indicator f x‖ₑ ^ s ≤
      ENNReal.ofReal (C ^ s) * ∫⁻ z in (ball (0 : E) (2 * R))ᶜ,
        ENNReal.ofReal (‖z‖ ^ ((4 - (Module.finrank ℝ E : ℝ)) * s)) := by
    rw [← lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal]
    have htr : ∫⁻ z in (ball (0 : E) (2 * R))ᶜ,
          ENNReal.ofReal (C ^ s) * ENNReal.ofReal (‖z‖ ^ ((4 - (Module.finrank ℝ E : ℝ)) * s)) =
        ∫⁻ x in (ball x₀ (2 * R))ᶜ,
          ENNReal.ofReal (C ^ s) * ENNReal.ofReal (‖x - x₀‖ ^ ((4 - (Module.finrank ℝ E : ℝ)) * s)) := by
      rw [← lintegral_indicator isOpen_ball.isClosed_compl.measurableSet,
        ← lintegral_indicator isOpen_ball.isClosed_compl.measurableSet]
      have hadd := lintegral_add_right_eq_self (μ := (volume : Measure E))
        (fun x : E ↦ (ball x₀ (2 * R))ᶜ.indicator
          (fun w ↦ ENNReal.ofReal (C ^ s) * ENNReal.ofReal (‖w - x₀‖ ^ ((4 - (Module.finrank ℝ E : ℝ)) * s))) x)
        x₀
      rw [← hadd]
      refine lintegral_congr fun z ↦ ?_
      have hmem : z + x₀ ∈ (ball x₀ (2 * R))ᶜ ↔ z ∈ (ball (0 : E) (2 * R))ᶜ := by
        simp [mem_ball, dist_eq_norm]
      by_cases hz : z ∈ (ball (0 : E) (2 * R))ᶜ
      · rw [indicator_of_mem hz, indicator_of_mem (hmem.2 hz), add_sub_cancel_right]
      · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.1 hz)]
    rw [htr, ← lintegral_indicator isOpen_ball.isClosed_compl.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ (ball x₀ (2 * R))ᶜ
    · rw [indicator_of_mem hx, indicator_of_mem hx, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |f x| ^ s ≤ (C * ‖x - x₀‖ ^ (4 - (Module.finrank ℝ E : ℝ))) ^ s :=
        Real.rpow_le_rpow (abs_nonneg _) (hdec x hx) hs_pos.le
      rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)] at h1
      exact h1
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, enorm_zero,
        ENNReal.zero_rpow_of_pos hs_pos]
  rw [lintegral_compl_ball_norm_rpow (by linarith : (0 : ℝ) < 2 * R) hβ] at hlint_le
  exact (lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne

/-- Single commutator bootstrap step (`p → p'`): upgrades `MemLp v₀ p (ball x₀ r)` to
`MemLp v₀ p' (ball x₀ (r / 3))`. -/
lemma bootstrap_step (hn : 5 ≤ Module.finrank ℝ E)
    {x₀ : E} {R r Mw p p' : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hp_base : 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) ≤ p)
    (hpp' : p < p')
    (hstep : 6 ≤ Module.finrank ℝ E → 1 / p - 1 / (Module.finrank ℝ E : ℝ) ≤ 1 / p')
    {aR v₀ w₀ : E → ℝ}
    (haR_mem : MemLp aR (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) volume)
    (haR_supp : ∀ y : E, y ∉ closedBall x₀ R → aR y = 0)
    (hav₀_int : Integrable (fun y ↦ aR y * v₀ y) volume)
    (hv₀_repr : v₀ =ᵐ[volume] fun x ↦ convK E4 (fun y ↦ aR y * v₀ y) x + w₀ x)
    (hw₀_meas : AEStronglyMeasurable w₀ volume)
    (hw₀_bdd : ∀ x ∈ closedBall x₀ r, |w₀ x| ≤ Mw)
    (hT_p : ∀ f : E → ℝ, MemLp f (ENNReal.ofReal p) volume →
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p) volume ≤
        (1 / 2 : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume)
    (hT_p' : ∀ f : E → ℝ, MemLp f (ENNReal.ofReal p') volume →
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p') volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal p') volume ≤
        (1 / 2 : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p') volume)
    (hv₀_p : MemLp v₀ (ENNReal.ofReal p) (volume.restrict (ball x₀ r))) :
    MemLp v₀ (ENNReal.ofReal p') (volume.restrict (ball x₀ (r / 3))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn' : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc4 := c4_pos (E := E) hn
  have hR_pos : 0 < R := lt_trans hr hrR
  have hp_crit : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < p := by
    have hlt : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) <
        2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) := by
      rw [div_lt_div_iff_of_pos_right (by linarith)]; linarith
    exact lt_of_lt_of_le hlt hp_base
  have hp'_crit : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < p' :=
    lt_trans hp_crit hpp'
  have hp_pos : 0 < p := lt_trans (div_pos (by linarith) (by linarith)) hp_crit
  have hp'_pos : 0 < p' := lt_trans hp_pos hpp'
  -- Cutoff bump η = 1 on closedBall x₀ (r / 3), supported in closedBall x₀ (2 * r / 3) ⊂ ball x₀ r
  let η : ContDiffBump x₀ := ⟨r / 3, 2 * r / 3, by linarith, by linarith⟩
  let v₁ : E → ℝ := fun x ↦ η x * v₀ x
  have hv₁_p : MemLp v₁ (ENNReal.ofReal p) volume := by
    have hv₀_ind : MemLp ((ball x₀ r).indicator v₀) (ENNReal.ofReal p) volume :=
      (memLp_indicator_iff_restrict isOpen_ball.measurableSet).2 hv₀_p
    have hv₁_eq : v₁ = fun x ↦ η x * (ball x₀ r).indicator v₀ x := by
      ext x
      by_cases hx : x ∈ ball x₀ r
      · simp [v₁, hx]
      · have hge : η.rOut ≤ dist x x₀ := by
          rw [mem_ball, not_lt] at hx
          change 2 * r / 3 ≤ dist x x₀; linarith
        simp [v₁, hx, η.zero_of_le_dist hge]
    rw [hv₁_eq]
    refine hv₀_ind.norm.mono' (η.continuous.aestronglyMeasurable.mul hv₀_ind.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg η.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) η.le_one
  -- Split `aR * v₀ = F_in + F_out` on `ball x₀ r` and `(ball x₀ r)ᶜ`
  let Fin_fn : E → ℝ := (ball x₀ r).indicator fun y ↦ aR y * v₀ y
  let Fout_fn : E → ℝ := (ball x₀ r)ᶜ.indicator fun y ↦ aR y * v₀ y
  have hFin_int : Integrable Fin_fn volume := hav₀_int.indicator isOpen_ball.measurableSet
  have hFout_int : Integrable Fout_fn volume := hav₀_int.indicator isOpen_ball.isClosed_compl.measurableSet
  have hFin_supp : ∀ y : E, y ∉ closedBall x₀ R → Fin_fn y = 0 := fun y hy ↦ by
    by_cases h : y ∈ ball x₀ r <;> simp [Fin_fn, h, haR_supp y hy]
  have hFout_supp : ∀ y : E, y ∉ closedBall x₀ R → Fout_fn y = 0 := fun y hy ↦ by
    by_cases h : y ∈ (ball x₀ r)ᶜ <;> simp [Fout_fn, h, haR_supp y hy]
  have hηFin_int : Integrable (fun y ↦ η y * Fin_fn y) volume := by
    refine hFin_int.norm.mono' (η.continuous.aestronglyMeasurable.mul hFin_int.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg η.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) η.le_one
  have hηFin_supp : ∀ y : E, y ∉ closedBall x₀ R → η y * Fin_fn y = 0 :=
    fun y hy ↦ by rw [hFin_supp y hy, mul_zero]
  -- Define commutator pieces h₀, h_II, h_I
  let h₀ : E → ℝ := fun x ↦ η x * w₀ x
  let hII : E → ℝ := fun x ↦ η x * convK E4 Fout_fn x
  let hI : E → ℝ := fun x ↦ η x * convK E4 Fin_fn x - convK E4 (fun y ↦ η y * Fin_fn y) x
  -- Show v₁ =ᵐ T_R(v₁) + (hI + hII + h₀)
  have hv₁_eq_T : v₁ =ᵐ[volume] fun x ↦
      convK E4 (fun y ↦ aR y * v₁ y) x + (hI x + hII x + h₀ x) := by
    have hη_eq_Fin : (fun y ↦ aR y * v₁ y) = fun y ↦ η y * Fin_fn y := by
      ext y
      by_cases hy : y ∈ ball x₀ r
      · simp only [v₁, Fin_fn, indicator_of_mem hy]; ring
      · have hge : η.rOut ≤ dist y x₀ := by
          rw [mem_ball, not_lt] at hy; change 2 * r / 3 ≤ dist y x₀; linarith
        simp [v₁, Fin_fn, hy, η.zero_of_le_dist hge]
    have hae_in := ae_integrable_convK (locallyIntegrable_E4 hn) hFin_int hFin_supp
    have hae_out := ae_integrable_convK (locallyIntegrable_E4 hn) hFout_int hFout_supp
    filter_upwards [hv₀_repr, hae_in, hae_out] with x hx hin hout
    have hsplit_conv : convK E4 (fun y ↦ aR y * v₀ y) x = convK E4 Fin_fn x + convK E4 Fout_fn x := by
      unfold convK
      rw [← integral_add hin hout]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball x₀ r
      · simp [Fin_fn, Fout_fn, hy]
      · simp [Fin_fn, Fout_fn, hy]
    dsimp only [v₁, hI, hII, h₀]
    rw [hη_eq_Fin, hx, hsplit_conv]; ring
  -- 1. h₀ ∈ L^p ∩ L^{p'} (bounded on closedBall x₀ (2 * r / 3))
  have hh₀_mem : ∀ s : ℝ, MemLp h₀ (ENNReal.ofReal s) volume := fun s ↦ by
    refine memLp_of_bdd_support_closedBall (x₀ := x₀) (R := 2 * r / 3) (M := Mw)
      (η.continuous.aestronglyMeasurable.mul hw₀_meas) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_closedBall, not_le] at hx
      simp [h₀, η.zero_of_le_dist (by change 2 * r / 3 ≤ dist x x₀; linarith)]
    · have hxr : x ∈ closedBall x₀ r := closedBall_subset_closedBall (by linarith) hx
      rw [show |h₀ x| = η x * |w₀ x| by rw [abs_mul, abs_of_nonneg η.nonneg]]
      calc η x * |w₀ x| ≤ 1 * Mw := mul_le_mul η.le_one (hw₀_bdd x hxr) (abs_nonneg _) zero_le_one
        _ = Mw := one_mul Mw
  -- 2. hII ∈ L^p ∩ L^{p'} (bounded on closedBall x₀ (2 * r / 3) by separation δ = r / 3)
  have hhII_mem : ∀ s : ℝ, MemLp hII (ENNReal.ofReal s) volume := fun s ↦ by
    let MII : ℝ := (c4 E)⁻¹ * (r / 3) ^ (-((Module.finrank ℝ E : ℝ) - 4)) * ∫ y : E, |Fout_fn y|
    have hli_out := locallyIntegrable_convK (locallyIntegrable_E4 hn) hFout_int hFout_supp
    refine memLp_of_bdd_support_closedBall (x₀ := x₀) (R := 2 * r / 3) (M := MII)
      (η.continuous.aestronglyMeasurable.mul hli_out.aestronglyMeasurable)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_closedBall, not_le] at hx
      simp [hII, η.zero_of_le_dist (by change 2 * r / 3 ≤ dist x x₀; linarith)]
    · have hE4_b : ∀ z : E, z ≠ 0 → |E4 z| ≤ (c4 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 4)) := by
        intro z _; unfold E4
        rw [abs_mul, abs_of_pos (inv_pos.2 hc4), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
          show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring]
      have hsep : ∀ y : E, Fout_fn y ≠ 0 → r / 3 ≤ ‖x - y‖ := by
        intro y hy
        have hy_out : y ∉ ball x₀ r := by
          intro hmem; apply hy; simp [Fout_fn, hmem]
        rw [mem_ball, dist_eq_norm, not_lt] at hy_out
        rw [mem_closedBall, dist_eq_norm] at hx
        have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
          calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
        rw [norm_sub_rev y x] at htri
        linarith
      have hconv_le := abs_convK_le_of_sep (inv_nonneg.2 hc4.le) (by linarith)
        (by linarith : (0 : ℝ) < r / 3) hE4_b hFout_int hsep
      rw [show |hII x| = η x * |convK E4 Fout_fn x| by rw [abs_mul, abs_of_nonneg η.nonneg]]
      calc η x * |convK E4 Fout_fn x| ≤ 1 * MII :=
            mul_le_mul η.le_one hconv_le (abs_nonneg _) zero_le_one
        _ = MII := one_mul MII
  -- 3. hI ∈ L^p ∩ L^{p'} (split inside/outside ball x₀ (2 * R))
  have hhI_meas : AEStronglyMeasurable hI volume :=
    (η.continuous.aestronglyMeasurable.mul
      (locallyIntegrable_convK (locallyIntegrable_E4 hn) hFin_int hFin_supp).aestronglyMeasurable).sub
      (locallyIntegrable_convK (locallyIntegrable_E4 hn) hηFin_int hηFin_supp).aestronglyMeasurable
  -- 3a. Exterior of ball x₀ (2 * R): decay `‖x - x₀‖^{4 - n}` → L^s for any s > n / (n - 4)
  have hhI_ext : ∀ s : ℝ, (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) < s →
      MemLp ((ball x₀ (2 * R))ᶜ.indicator hI) (ENNReal.ofReal s) volume := fun s hs ↦ by
    let Cext : ℝ := (c4 E)⁻¹ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 4) * ∫ y : E, |η y * Fin_fn y|
    have hCext_nn : 0 ≤ Cext :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hc4.le) (by positivity))
        (integral_nonneg fun _ ↦ abs_nonneg _)
    refine memLp_compl_ball_of_rpow_decay hn hR_pos hCext_nn hs hhI_meas fun x hx ↦ ?_
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    have hη0 : η x = 0 := η.zero_of_le_dist (by rw [dist_eq_norm]; change 2 * r / 3 ≤ ‖x - x₀‖; linarith)
    have hhI_eq : |hI x| = |convK E4 (fun y ↦ η y * Fin_fn y) x| := by simp [hI, hη0]
    rw [hhI_eq]
    have hE4_b : ∀ z : E, z ≠ 0 → |E4 z| ≤ (c4 E)⁻¹ * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 4)) := by
      intro z _; unfold E4
      rw [abs_mul, abs_of_pos (inv_pos.2 hc4), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring]
    simpa only [Cext, show -((Module.finrank ℝ E : ℝ) - 4) = 4 - (Module.finrank ℝ E : ℝ) by ring] using
      abs_convK_le_of_far hR_pos (inv_nonneg.2 hc4.le) (by linarith) hE4_b hηFin_int hηFin_supp hx
  -- 3b. Interior of ball x₀ (2 * R): Lipschitz bound on η gives I₅ kernel (or bounded for n = 5)!
  obtain ⟨Llip, hLlip⟩ :=
    (η.contDiff (n := (1 : ℕ∞))).lipschitzWith_of_hasCompactSupport η.hasCompactSupport one_ne_zero
  have hη_lip : ∀ x y : E, |η x - η y| ≤ (Llip : ℝ) * ‖x - y‖ := fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hLlip.dist_le_mul x y
  have hhI_ae_bound : ∀ᵐ x : E ∂volume,
      |hI x| ≤ ((Llip : ℝ) * (c4 E)⁻¹) *
        ∫ y : E, ‖x - y‖ ^ (5 - (Module.finrank ℝ E : ℝ)) * |Fin_fn y| := by
    have hae1 := ae_integrable_convK (locallyIntegrable_E4 hn) hFin_int hFin_supp
    have hae2 := ae_integrable_convK (locallyIntegrable_E4 hn) hηFin_int hηFin_supp
    have hK5_li : LocallyIntegrable (fun z : E ↦ ‖z‖ ^ (5 - (Module.finrank ℝ E : ℝ))) volume := by
      have heq5 : (fun z : E ↦ ‖z‖ ^ (5 - (Module.finrank ℝ E : ℝ))) =
          fun z : E ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 5)) := by ext z; congr 1; ring
      rw [heq5]
      exact locallyIntegrable_norm_rpow_neg (by omega) (by linarith)
    have hae5 := ae_integrable_convK (x₀ := x₀) (R := R) hK5_li hFin_int.norm
      (fun y hy ↦ by simp [hFin_supp y hy])
    filter_upwards [hae1, hae2, hae5] with x h1 h2 h5
    have hhI_int : hI x = ∫ y : E, (η x - η y) * E4 (x - y) * Fin_fn y := by
      dsimp only [hI, convK]
      rw [← integral_const_mul, ← integral_sub (h1.const_mul (η x)) h2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have hdom : Integrable (fun y : E ↦ ((Llip : ℝ) * (c4 E)⁻¹) *
        (‖x - y‖ ^ (5 - (Module.finrank ℝ E : ℝ)) * |Fin_fn y|)) volume := by
      simpa only [Real.norm_eq_abs] using h5.const_mul ((Llip : ℝ) * (c4 E)⁻¹)
    rw [hhI_int, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg Llip) (inv_nonneg.2 hc4.le))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have hE4_abs : |E4 (x - y)| = (c4 E)⁻¹ * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by
        unfold E4
        rw [abs_mul, abs_of_pos (inv_pos.2 hc4), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hpow : ‖x - y‖ * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) =
          ‖x - y‖ ^ (5 - (Module.finrank ℝ E : ℝ)) := by
        calc ‖x - y‖ * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ))
            = ‖x - y‖ ^ (1 : ℝ) * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ)) := by rw [Real.rpow_one]
          _ = ‖x - y‖ ^ (5 - (Module.finrank ℝ E : ℝ)) := by rw [← Real.rpow_add hpos]; congr 1; ring
      rw [hE4_abs]
      calc |η x - η y| * ((c4 E)⁻¹ * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ))) * |Fin_fn y|
          ≤ ((Llip : ℝ) * ‖x - y‖) * ((c4 E)⁻¹ * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ))) * |Fin_fn y| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hη_lip x y) (mul_nonneg (inv_nonneg.2 hc4.le)
                (Real.rpow_nonneg (norm_nonneg _) _))) (abs_nonneg _)
        _ = ((Llip : ℝ) * (c4 E)⁻¹) *
              ((‖x - y‖ * ‖x - y‖ ^ (4 - (Module.finrank ℝ E : ℝ))) * |Fin_fn y|) := by ring
        _ = ((Llip : ℝ) * (c4 E)⁻¹) *
              (‖x - y‖ ^ (5 - (Module.finrank ℝ E : ℝ)) * |Fin_fn y|) := by rw [hpow]
  have hhI_int_p' : MemLp ((ball x₀ (2 * R)).indicator hI) (ENNReal.ofReal p') volume := by
    by_cases hn5 : Module.finrank ℝ E = 5
    · -- For n = 5: ‖x - y‖ ^ (5 - 5) = 1, so |hI x| ≤ C * ∫ |Fin_fn| a.e.
      let M5 : ℝ := (Llip : ℝ) * (c4 E)⁻¹ * ∫ y : E, |Fin_fn y|
      have hconst : MemLp ((ball x₀ (2 * R)).indicator fun _ : E ↦ M5) (ENNReal.ofReal p') volume :=
        memLp_indicator_const (ENNReal.ofReal p') isOpen_ball.measurableSet M5
          (Or.inr measure_ball_lt_top.ne)
      refine hconst.mono' (hhI_meas.indicator isOpen_ball.measurableSet) ?_
      filter_upwards [hhI_ae_bound] with x hx
      by_cases hmem : x ∈ ball x₀ (2 * R)
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.norm_eq_abs]
        simpa only [hn5, Nat.cast_ofNat, sub_self, Real.rpow_zero, one_mul, M5] using hx
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, norm_zero]
    · -- For n ≥ 6: HLS for I₅ maps L^{r'} → L^{p'} where 1/r' = 5/n + 1/p'
      have hn6 : 6 ≤ Module.finrank ℝ E := by omega
      have hn6' : (6 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn6
      let n : ℝ := Module.finrank ℝ E
      let rcur : ℝ := 1 / (4 / n + 1 / p)
      let r' : ℝ := 1 / (5 / n + 1 / p')
      have hr'_den : 0 < 5 / n + 1 / p' := by positivity
      have hr'_gt1 : 1 < r' := by
        dsimp only [r']
        rw [lt_div_iff₀ hr'_den]
        have h1 : 1 / p' < 1 / p := one_div_lt_one_div_of_lt hp_pos hpp'
        have h2 : 1 / p ≤ (n - 4) / (2 * n) := by
          rw [div_le_div_iff₀ hp_pos (by positivity)]
          have := (div_le_iff₀ (by linarith : (0 : ℝ) < n - 4)).1 hp_base
          nlinarith
        have h3 : 5 / n + (n - 4) / (2 * n) ≤ 1 := by
          have : 5 / n + (n - 4) / (2 * n) = (n + 6) / (2 * n) := by
            field_simp [(by linarith : n ≠ 0)]; ring
          rw [this, div_le_one (by positivity)]; linarith
        linarith
      have hr'_lt_n5 : r' < n / 5 := by
        dsimp only [r']
        rw [div_lt_iff₀ hr'_den]
        have h5 : (n / 5) * (5 / n) = 1 := by field_simp [(by linarith : n ≠ 0)]
        have : 0 < (n / 5) * (1 / p') := by positivity
        nlinarith
      have hr'_le_rcur : r' ≤ rcur := by
        dsimp only [r', rcur]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hst := hstep hn6
        have hdiff : (5 : ℝ) / n - 4 / n = 1 / n := by ring
        dsimp only [n] at hdiff ⊢
        linarith
      have hp'_eq : 1 / (1 / r' - 5 / n) = p' := by
        dsimp only [r']
        rw [one_div_one_div, add_sub_cancel_left, one_div_one_div]
      -- Fin_fn ∈ L^{rcur} by Hölder, hence ∈ L^{r'} since supported in closedBall x₀ R
      have hFin_rcur : MemLp Fin_fn (ENNReal.ofReal rcur) volume := by
        have hFin_eq : Fin_fn = fun y ↦ aR y * (ball x₀ r).indicator v₀ y := by
          ext y
          by_cases hy : y ∈ ball x₀ r <;> simp [Fin_fn, hy]
        rw [hFin_eq]
        obtain ⟨_, _, hop⟩ := op_bound_T hn hp_crit
        exact (hop aR ((ball x₀ r).indicator v₀) haR_mem
          ((memLp_indicator_iff_restrict isOpen_ball.measurableSet).2 hv₀_p)).1
      have hFin_r' : MemLp (fun y ↦ |Fin_fn y|) (ENNReal.ofReal r') volume := by
        have h1 := memLp_mono_exponent_of_support_closedBall hr'_le_rcur hFin_rcur hFin_supp
        simpa [Real.norm_eq_abs] using h1.norm
      obtain ⟨_, _, hHLS5⟩ := hls_memLp (E := E) (α := 5) (p := r') (by norm_num) hr'_gt1 hr'_lt_n5
      have hI5 : MemLp (fun x : E ↦ ((Llip : ℝ) * (c4 E)⁻¹) *
          ∫ y : E, ‖x - y‖ ^ (5 - (Module.finrank ℝ E : ℝ)) * |Fin_fn y|) (ENNReal.ofReal p') volume := by
        have h := (hHLS5 (fun y ↦ |Fin_fn y|) hFin_r').1
        rw [hp'_eq] at h
        exact h.const_mul ((Llip : ℝ) * (c4 E)⁻¹)
      refine hI5.mono' (hhI_meas.indicator isOpen_ball.measurableSet) ?_
      filter_upwards [hhI_ae_bound] with x hx
      by_cases hmem : x ∈ ball x₀ (2 * R)
      · rw [indicator_of_mem hmem, Real.norm_eq_abs]; exact hx
      · rw [indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg Llip) (inv_nonneg.2 hc4.le))
          (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
  have hhI_int_p : MemLp ((ball x₀ (2 * R)).indicator hI) (ENNReal.ofReal p) volume :=
    memLp_mono_exponent_of_support_closedBall (x₀ := x₀) (R := 2 * R) hpp'.le hhI_int_p'
      (fun x hx ↦ by
        have : x ∉ ball x₀ (2 * R) := fun h ↦ hx (ball_subset_closedBall h)
        simp [this])
  have hhI_split : hI = fun x ↦ (ball x₀ (2 * R)).indicator hI x + (ball x₀ (2 * R))ᶜ.indicator hI x := by
    ext x; by_cases hx : x ∈ ball x₀ (2 * R) <;> simp [hx]
  have hhI_p : MemLp hI (ENNReal.ofReal p) volume := by
    rw [hhI_split]; exact hhI_int_p.add (hhI_ext p hp_crit)
  have hhI_p' : MemLp hI (ENNReal.ofReal p') volume := by
    rw [hhI_split]; exact hhI_int_p'.add (hhI_ext p' hp'_crit)
  -- Apply fixed-point upgrade lemma!
  have hv₁_p' : MemLp v₁ (ENNReal.ofReal p') volume :=
    memLp_upgrade_of_contraction hn hp_crit hp'_crit haR_mem haR_supp hT_p hT_p' hv₁_p
      ((hhI_p.add (hhII_mem p)).add (hh₀_mem p))
      ((hhI_p'.add (hhII_mem p')).add (hh₀_mem p'))
      hv₁_eq_T
  -- Restrict to `ball x₀ (r / 3)` where `η = 1`
  have hu_eq : v₀ =ᵐ[volume.restrict (ball x₀ (r / 3))] v₁ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have h1 : η x = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [v₁, h1]
  exact (hv₁_p'.restrict (ball x₀ (r / 3))).ae_eq hu_eq.symm

/-! ### Section 5F: Finite induction `k = 0..n` finishing `n ≥ 5` -/

theorem case_dim_ge_five (hn : 5 ≤ Module.finrank ℝ E) {Ω : Set E} {a u : E → ℝ}
    {G : Fin (Module.finrank ℝ E) → E → ℝ}
    {D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    (hΩ : IsOpen Ω)
    (ha : MemLp a (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) (volume.restrict Ω))
    (hu : MemLp u 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hD : ∀ i j, MemLp (D i j) 2 (volume.restrict Ω))
    (hw1 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * pderiv φ i x ∂(volume.restrict Ω) =
        -(∫ x, G i x * φ x ∂(volume.restrict Ω)))
    (hw2 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i j, ∫ x, u x * bilinearIteratedFDerivTwo ℝ φ x
          ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j) ∂(volume.restrict Ω) =
        ∫ x, D i j x * φ x ∂(volume.restrict Ω))
    (hbi : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, (∑ i, D i i x) * (Δ φ) x ∂(volume.restrict Ω) =
        ∫ x, a x * u x * φ x ∂(volume.restrict Ω))
    {q : ℝ} (hq : 1 ≤ q) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict U) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let N : ℕ := Module.finrank ℝ E
  have hN5 : 5 ≤ N := hn
  have hN' : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  let p₀ : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 4)
  have hp₀_pos : 0 < p₀ := div_pos (by linarith) (by linarith)
  let q' : ℝ := max q (p₀ + 1)
  have hq_le_q' : q ≤ q' := le_max_left _ _
  have hp₀_lt_q' : p₀ < q' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hq'_pos : 0 < q' := lt_trans hp₀_pos hp₀_lt_q'
  -- Finite exponent ladder `p_seq 0 = p₀ ≤ p_seq 1 ≤ ... ≤ p_seq N = q'`
  let p_seq : ℕ → ℝ := fun k ↦ 1 / max (1 / q') (((N : ℝ) - 4) / (2 * (N : ℝ)) - (k : ℝ) / (N : ℝ))
  have hp_seq_den_pos : ∀ k : ℕ, 0 < max (1 / q') (((N : ℝ) - 4) / (2 * (N : ℝ)) - (k : ℝ) / (N : ℝ)) :=
    fun k ↦ lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hp_seq_0 : p_seq 0 = p₀ := by
    dsimp only [p_seq, p₀]
    have hle : 1 / q' ≤ ((N : ℝ) - 4) / (2 * (N : ℝ)) := by
      have h1 : 1 / q' < 1 / p₀ := one_div_lt_one_div_of_lt hp₀_pos hp₀_lt_q'
      have h2 : 1 / p₀ = ((N : ℝ) - 4) / (2 * (N : ℝ)) := by
        dsimp only [p₀]; rw [one_div_div]
      linarith
    simp only [Nat.cast_zero, zero_div, sub_zero, max_eq_right hle, one_div_div]
  have hp_seq_N : p_seq N = q' := by
    dsimp only [p_seq]
    have hle : ((N : ℝ) - 4) / (2 * (N : ℝ)) - (N : ℝ) / (N : ℝ) ≤ 1 / q' := by
      have hNne : (N : ℝ) ≠ 0 := by linarith
      rw [div_self hNne]
      have h1 : ((N : ℝ) - 4) / (2 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith [show (0 : ℝ) < 1 / q' by positivity]
    rw [max_eq_left hle, one_div_one_div]
  have hp_seq_ge_p₀ : ∀ k : ℕ, p₀ ≤ p_seq k := by
    intro k
    rw [← hp_seq_0]
    dsimp only [p_seq]
    refine one_div_le_one_div_of_le (hp_seq_den_pos k) (max_le_max_left _ ?_)
    have : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
    simp only [Nat.cast_zero, zero_div, sub_zero]
    linarith
  have hp_seq_crit : ∀ k : ℕ, (N : ℝ) / ((N : ℝ) - 4) < p_seq k := fun k ↦ by
    have hlt : (N : ℝ) / ((N : ℝ) - 4) < p₀ := by
      dsimp only [p₀]; rw [div_lt_div_iff_of_pos_right (by linarith)]; linarith
    exact lt_of_lt_of_le hlt (hp_seq_ge_p₀ k)
  have hp_seq_mono : ∀ k : ℕ, p_seq k ≤ p_seq (k + 1) := fun k ↦ by
    dsimp only [p_seq]
    refine one_div_le_one_div_of_le (hp_seq_den_pos (k + 1)) (max_le_max_left _ ?_)
    push_cast
    have : ((k : ℝ) + 1) / (N : ℝ) = (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := add_div _ _ _
    linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hp_seq_step : ∀ k : ℕ, 1 / p_seq k - 1 / (N : ℝ) ≤ 1 / p_seq (k + 1) := fun k ↦ by
    dsimp only [p_seq]
    rw [one_div_one_div, one_div_one_div]
    rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · exact le_trans (le_max_left _ _) (by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity])
    · have h1 : ((N : ℝ) - 4) / (2 * (N : ℝ)) - (k : ℝ) / (N : ℝ) =
          (((N : ℝ) - 4) / (2 * (N : ℝ)) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) + 1 / (N : ℝ) := by
        push_cast; rw [add_div]; ring
      rw [h1]
      gcongr
      exact le_max_right _ _
  -- Uniform small ball R so T_R contracts by ≤ 1/2 on EVERY L^{p_seq k} for k ≤ N
  have hop_all : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ aR f : E → ℝ,
      MemLp aR (ENNReal.ofReal ((N : ℝ) / 4)) volume →
      MemLp f (ENNReal.ofReal (p_seq k)) volume →
      MemLp (fun x ↦ aR x * f x) (ENNReal.ofReal (1 / (4 / (N : ℝ) + 1 / p_seq k))) volume ∧
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal (p_seq k)) volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal (p_seq k)) volume ≤
        ENNReal.ofReal C * eLpNorm aR (ENNReal.ofReal ((N : ℝ) / 4)) volume *
          eLpNorm f (ENNReal.ofReal (p_seq k)) volume :=
    fun k ↦ op_bound_T hn (hp_seq_crit k)
  choose C_op hC_op_pos hC_op using hop_all
  let C_max : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), C_op k
  have hC_max_pos : 0 < C_max := by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), C_op k :=
      Finset.sum_nonneg fun k _ ↦ (hC_op_pos k).le
    dsimp only [C_max]; linarith
  have hC_le_max : ∀ k : ℕ, k ≤ N → C_op k ≤ C_max := fun k hk ↦ by
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have h1 := Finset.single_le_sum (fun j _ ↦ (hC_op_pos j).le) hmem
    dsimp only [C_max]; linarith
  obtain ⟨R, hR_pos, hcb_sub, haR_small⟩ :=
    tendsto_eLpNorm_indicator_ball_zero hn hΩ hx₀ ha (show (0 : ℝ) < 1 / (2 * C_max) by positivity)
  let aR : E → ℝ := (ball x₀ R).indicator a
  have haR_mem : MemLp aR (ENNReal.ofReal ((N : ℝ) / 4)) volume := by
    rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet]
    exact ha.mono_measure (Measure.restrict_mono (ball_subset_closedBall.trans hcb_sub) le_rfl)
  have haR_supp : ∀ y : E, y ∉ closedBall x₀ R → aR y = 0 := fun y hy ↦ by
    have : y ∉ ball x₀ R := fun h ↦ hy (ball_subset_closedBall h)
    simp [aR, this]
  have hT_contr : ∀ k : ℕ, k ≤ N → ∀ f : E → ℝ, MemLp f (ENNReal.ofReal (p_seq k)) volume →
      MemLp (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal (p_seq k)) volume ∧
      eLpNorm (convK E4 fun y ↦ aR y * f y) (ENNReal.ofReal (p_seq k)) volume ≤
        (1 / 2 : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (p_seq k)) volume := by
    intro k hk f hf
    obtain ⟨_, hmem, hnorm⟩ := hC_op k aR f haR_mem hf
    refine ⟨hmem, hnorm.trans ?_⟩
    have hfac : ENNReal.ofReal (C_op k) * eLpNorm aR (ENNReal.ofReal ((N : ℝ) / 4)) volume ≤
        (1 / 2 : ℝ≥0∞) := by
      calc ENNReal.ofReal (C_op k) * eLpNorm aR (ENNReal.ofReal ((N : ℝ) / 4)) volume
          ≤ ENNReal.ofReal C_max * ENNReal.ofReal (1 / (2 * C_max)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (hC_le_max k hk)) haR_small
        _ = ENNReal.ofReal (C_max * (1 / (2 * C_max))) :=
            (ENNReal.ofReal_mul hC_max_pos.le).symm
        _ = ENNReal.ofReal (1 / 2) := by
            congr 1; field_simp [hC_max_pos.ne']
        _ = (1 / 2 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact mul_le_mul' hfac le_rfl
  -- Base cutoff η₀ = 1 on ball x₀ (R / 2), supported in closedBall x₀ (3 * R / 4) ⊂ ball x₀ R ⊆ Ω
  let η₀ : ContDiffBump x₀ := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  have hη₀_ball : tsupport (η₀ : E → ℝ) ⊆ ball x₀ R := by
    rw [η₀.tsupport_eq]
    exact closedBall_subset_ball (by change 3 * R / 4 < R; linarith)
  have hη₀_sub : tsupport (η₀ : E → ℝ) ⊆ Ω := hη₀_ball.trans (ball_subset_closedBall.trans hcb_sub)
  let v₀ : E → ℝ := fun x ↦ η₀ x * u x
  -- Base step: v₀ ∈ L^{p₀}(volume) via E₂ representation + HLS (α = 2, p = 2)
  let Lv₀ : E → ℝ := fun x ↦
    η₀ x * (∑ i, D i i x) + 2 * (∑ i, pderiv η₀ i x * G i x) + (Δ (η₀ : E → ℝ)) x * u x
  obtain ⟨_, _, hLv₀_mem2, _, _, _⟩ :=
    weak_laplacian_cutoff hΩ hu hG hD hw1 hw2 η₀.contDiff η₀.hasCompactSupport hη₀_sub
  have hrepr2 : v₀ =ᵐ[volume] convK E2 Lv₀ :=
    repr_E2_cutoff (by omega) hΩ hu hG hD hw1 hw2 η₀.contDiff η₀.hasCompactSupport hη₀_sub
  have hv₀_p₀ : MemLp v₀ (ENNReal.ofReal p₀) volume := by
    have h2_lt_n2 : (2 : ℝ) < (N : ℝ) / 2 := by linarith
    obtain ⟨_, _, hHLS2⟩ := hls_memLp (E := E) (α := 2) (p := 2) zero_lt_two one_lt_two h2_lt_n2
    have hLv₀_2' : MemLp Lv₀ (ENNReal.ofReal 2) volume := by
      simpa [ENNReal.ofReal_ofNat] using hLv₀_mem2
    have hI2 := (hHLS2 Lv₀ hLv₀_2').1
    have hp₀_eq : 1 / (1 / (2 : ℝ) - 2 / (N : ℝ)) = p₀ := by
      dsimp only [p₀]
      have h1 : (1 : ℝ) / 2 - 2 / (N : ℝ) = ((N : ℝ) - 4) / (2 * (N : ℝ)) := by
        field_simp [(by linarith : (N : ℝ) ≠ 0)]; ring
      rw [h1, one_div_div]
    rw [hp₀_eq] at hI2
    have hconv_eq : convK E2 Lv₀ = fun x : E ↦
        -(c2 E)⁻¹ * ∫ y : E, ‖x - y‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * Lv₀ y := by
      ext x; unfold convK E2; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have hconv_mem : MemLp (convK E2 Lv₀) (ENNReal.ofReal p₀) volume := by
      rw [hconv_eq]; exact hI2.const_mul (-(c2 E)⁻¹)
    exact hconv_mem.ae_eq hrepr2.symm
  -- Integrability of aR * v₀
  have hav₀_int : Integrable (fun x ↦ aR x * v₀ x) volume := by
    have hv₀_0 : MemLp v₀ (ENNReal.ofReal (p_seq 0)) volume := by rwa [hp_seq_0]
    have hmem := (hC_op 0 aR v₀ haR_mem hv₀_0).1
    have hr0_ge1 : 1 ≤ 1 / (4 / (N : ℝ) + 1 / p_seq 0) := by
      rw [hp_seq_0]; dsimp only [p₀]
      rw [one_div_div]
      have hsum : 4 / (N : ℝ) + ((N : ℝ) - 4) / (2 * (N : ℝ)) = ((N : ℝ) + 4) / (2 * (N : ℝ)) := by
        field_simp [(by linarith : (N : ℝ) ≠ 0)]; ring
      rw [hsum, one_div_div, one_le_div (by linarith)]
      linarith
    exact integrable_of_memLp_support_closedBall (x₀ := x₀) (R := R) hr0_ge1 hmem
      (fun y hy ↦ by simp [haR_supp y hy])
  -- E₄ integral representation: v₀ =ᵐ T_R(v₀) + w₀, with w₀ bounded on closedBall x₀ (R / 4)
  let g0 : E → ℝ := fun x ↦ -(Δ (η₀ : E → ℝ)) x * (∑ i, D i i x)
  let g1 : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦ 2 * pderiv η₀ i x * (∑ j, D j j x)
  let g2 : E → ℝ := fun x ↦ 2 * (∑ i, pderiv η₀ i x * G i x) + (Δ (η₀ : E → ℝ)) x * u x
  let w₀ : E → ℝ := fun x ↦ convK E4 g0 x + (∑ i, convK (dE4 i) (g1 i) x) + convK E2 g2 x
  obtain ⟨hv₀_repr, hw₀_bdd_fn⟩ := repr_E4_cutoff hn hR_pos hΩ hu hG hD hw1 hw2 hbi
    η₀.contDiff η₀.hasCompactSupport hη₀_sub hη₀_ball hav₀_int
  obtain ⟨Mw, _, hw₀_bdd⟩ := hw₀_bdd_fn (R / 4) (R / 2) (by positivity) (by linarith)
    (fun y hy ↦ η₀.one_of_mem_closedBall (ball_subset_closedBall hy))
  have hw₀_meas : AEStronglyMeasurable w₀ volume := by
    have hT0 := (hT_contr 0 (Nat.zero_le N) v₀ (by rwa [hp_seq_0])).1
    have hsub : w₀ =ᵐ[volume] fun x ↦ v₀ x - convK E4 (fun y ↦ aR y * v₀ y) x := by
      filter_upwards [hv₀_repr] with x hx; linarith
    exact (hv₀_p₀.aestronglyMeasurable.sub hT0.aestronglyMeasurable).congr hsub.symm
  -- Finite induction on k ≤ N
  have hind : ∀ k : ℕ, k ≤ N →
      MemLp v₀ (ENNReal.ofReal (p_seq k)) (volume.restrict (ball x₀ ((R / 4) / (3 : ℝ) ^ k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, div_one, hp_seq_0]
      exact hv₀_p₀.restrict (ball x₀ (R / 4))
    | succ k ih =>
      intro hk1
      have hk : k ≤ N := by omega
      have hcur := ih hk
      let rk : ℝ := (R / 4) / (3 : ℝ) ^ k
      have hrk_pos : 0 < rk := by dsimp only [rk]; positivity
      have hrk_le_R4 : rk ≤ R / 4 := by
        dsimp only [rk]
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
      have hrk_lt_R : rk < R := by linarith
      have hrk_next : rk / 3 = (R / 4) / (3 : ℝ) ^ (k + 1) := by
        dsimp only [rk]; rw [div_div, pow_succ]
      rcases lt_or_eq_of_le (hp_seq_mono k) with hlt | heq_p
      · rw [← hrk_next]
        exact bootstrap_step hn hrk_pos hrk_lt_R (hp_seq_ge_p₀ k) hlt
          (fun _ ↦ hp_seq_step k) haR_mem haR_supp hav₀_int hv₀_repr hw₀_meas
          (fun x hx ↦ hw₀_bdd x (closedBall_subset_closedBall hrk_le_R4 hx))
          (hT_contr k hk) (hT_contr (k + 1) hk1) hcur
      · rw [← heq_p, ← hrk_next]
        exact hcur.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
  -- Conclude at k = N on U = ball x₀ ((R / 4) / 3 ^ N)
  let r_fin : ℝ := (R / 4) / (3 : ℝ) ^ N
  have hr_fin_pos : 0 < r_fin := by dsimp only [r_fin]; positivity
  have hr_fin_le : r_fin ≤ R / 4 :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  let U : Set E := ball x₀ r_fin
  have hv₀_q' : MemLp v₀ (ENNReal.ofReal q') (volume.restrict U) := by
    simpa only [hp_seq_N] using hind N le_rfl
  refine ⟨U, isOpen_ball, mem_ball_self hr_fin_pos, ?_, ?_⟩
  · exact (ball_subset_ball (by linarith : r_fin ≤ R)).trans (ball_subset_closedBall.trans hcb_sub)
  · have hfin : volume U < ⊤ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hfin⟩
    have hu_eq : u =ᵐ[volume.restrict U] v₀ := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hmem : x ∈ closedBall x₀ (R / 2) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
      have h1 : η₀ x = 1 := η₀.one_of_mem_closedBall hmem
      simp [v₀, h1]
    exact (hv₀_q'.ae_eq hu_eq.symm).mono_exponent (ENNReal.ofReal_le_ofReal hq_le_q')

end Bootstrap

end


theorem OMA.solution : type_of% @OMA.S_mo_125135.main := by
  intro E _ _ _ _ _ hn Ω a u hΩ _ ha ⟨G, D, ⟨hu, hG, hD, hw1, hw2⟩, hbi⟩ q hq x₀ hx₀
  by_cases h4 : Module.finrank ℝ E = 4
  · exact Bootstrap.case_dim_four h4 hΩ hu hG hD
      (fun φ hcd hsupp hsub i ↦ hw1 φ ⟨hcd, hsupp, hsub⟩ i)
      (fun φ hcd hsupp hsub i j ↦ hw2 φ ⟨hcd, hsupp, hsub⟩ i j) hq hx₀
  · exact Bootstrap.case_dim_ge_five (by omega) hΩ ha hu hG hD
      (fun φ hcd hsupp hsub i ↦ hw1 φ ⟨hcd, hsupp, hsub⟩ i)
      (fun φ hcd hsupp hsub i j ↦ hw2 φ ⟨hcd, hsupp, hsub⟩ i j)
      (fun φ hcd hsupp hsub ↦ hbi φ ⟨hcd, hsupp, hsub⟩) hq hx₀
