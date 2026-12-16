-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2610_42125
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

namespace PartKernel

open MeasureTheory Set Filter Topology Convolution
open scoped ENNReal ContDiff FourierTransform RealInnerProductSpace

open OMA.S_arxiv_2610_42125

noncomputable section

lemma exp_neg_le_factorial_div_pow {u : ℝ} (hu : 0 < u) (m : ℕ) :
    Real.exp (-u) ≤ (Nat.factorial m : ℝ) / u ^ m := by
  have h1 : u ^ m / (Nat.factorial m : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu.le m
  have hpos : 0 < u ^ m := pow_pos hu m
  have hfpos : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Real.exp_neg, le_div_iff₀ hpos]
  calc (Real.exp u)⁻¹ * u ^ m
      ≤ (u ^ m / (Nat.factorial m : ℝ))⁻¹ * u ^ m := by gcongr
    _ = (Nat.factorial m : ℝ) := by field_simp [hpos.ne', hfpos.ne']

lemma rpow32_ge_abs {ξ : ℝ} (hξ : 1 ≤ |ξ|) : |ξ| ≤ |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) := by
  have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have habs : |ξ| ≤ |2 * Real.pi * ξ| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [abs_nonneg ξ]
  have hge1 : 1 ≤ |2 * Real.pi * ξ| := le_trans hξ habs
  calc |ξ| ≤ |2 * Real.pi * ξ| := habs
    _ = |2 * Real.pi * ξ| ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)

lemma integrableOn_Ioi_rpow_mul_exp_neg_rpow32 {r t : ℝ} (hr : -1 < r) (ht : 0 < t) :
    IntegrableOn (fun ξ : ℝ => ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)))
      (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext ξ; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro h; by_cases h1 : ξ ≤ 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨h, _⟩ | h); exact h; linarith
  have hcont : ContinuousOn (fun ξ : ℝ => ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))) (Ioi 0) := by
    refine (continuousOn_id.rpow_const fun ξ hξ => Or.inl (ne_of_gt hξ)).mul ?_
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    exact (continuousOn_const.mul continuousOn_id).rpow_const fun _ _ => Or.inr (by norm_num)
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ r) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' hr
    refine hdom.mono' ((hcont.mono (fun ξ hξ => hξ.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hnn : 0 ≤ ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hξ0.le _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hexp : Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h2piξ : 0 ≤ 2 * Real.pi * ξ := mul_nonneg (by positivity) hξ0.le
      have : 0 ≤ (2 * Real.pi * ξ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg h2piξ _
      nlinarith
    calc ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))
        ≤ ξ ^ r * 1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hξ0.le _)
      _ = ξ ^ r := mul_one _
  · obtain ⟨m, hm_ge⟩ : ∃ m : ℕ, r + 2 ≤ (m : ℝ) := exists_nat_ge (r + 2)
    let Cm : ℝ := (Nat.factorial m : ℝ) / t ^ m
    have hCm_nn : 0 ≤ Cm := div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le m)
    have hdom : IntegrableOn (fun ξ : ℝ => Cm * ξ ^ (-(2 : ℝ))) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num)).const_mul Cm
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ
    have hnn : 0 ≤ ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hξ0.le _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hge : ξ ≤ (2 * Real.pi * ξ) ^ (3 / 2 : ℝ) := by
      have := rpow32_ge_abs (ξ := ξ) (by rw [abs_of_pos hξ0]; exact hξ.le)
      rwa [abs_of_pos hξ0, abs_of_pos (by positivity)] at this
    have hu_pos : 0 < t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ) := by positivity
    have hfac_nn : 0 ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
    have hexp1 : Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) ≤
        (Nat.factorial m : ℝ) / (t * ξ) ^ m := by
      calc Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))
          = Real.exp (-(t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))) := by ring_nf
        _ ≤ (Nat.factorial m : ℝ) / (t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) ^ m :=
            exp_neg_le_factorial_div_pow hu_pos m
        _ ≤ (Nat.factorial m : ℝ) / (t * ξ) ^ m :=
            div_le_div_of_nonneg_left hfac_nn (pow_pos (mul_pos ht hξ0) m)
              (pow_le_pow_left₀ (mul_pos ht hξ0).le (mul_le_mul_of_nonneg_left hge ht.le) m)
    have hpow_le : ξ ^ r / ξ ^ m ≤ ξ ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast ξ m, ← Real.rpow_sub hξ0]
      exact Real.rpow_le_rpow_of_exponent_le hξ.le (by linarith)
    calc ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))
        ≤ ξ ^ r * ((Nat.factorial m : ℝ) / (t * ξ) ^ m) :=
          mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hξ0.le _)
      _ = Cm * (ξ ^ r / ξ ^ m) := by dsimp [Cm]; rw [mul_pow]; ring
      _ ≤ Cm * ξ ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hCm_nn

lemma integrable_abs_rpow_mul_exp_neg_rpow32 {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    Integrable (fun ξ : ℝ => |ξ| ^ r * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
  have hpos := integrableOn_Ioi_rpow_mul_exp_neg_rpow32 (r := r) (t := t) (by linarith) ht
  have h1 : IntegrableOn (fun ξ : ℝ => |ξ| ^ r * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
      (Ioi 0) volume := by
    refine hpos.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hξ0 : 0 < ξ := hξ
    rw [abs_of_pos hξ0, abs_of_pos (by positivity)]
  have h2 : IntegrableOn (fun ξ : ℝ => |ξ| ^ r * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
      (Iio 0) volume := by
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x; simp [mem_Iio]
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      (f := fun ξ : ℝ => |ξ| ^ r * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) |>.mpr h1
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun ξ _ => by simp [abs_neg]) measurableSet_Iio
  have hunion : IntegrableOn (fun ξ : ℝ => |ξ| ^ r * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
      (Iio 0 ∪ Ioi 0) volume := h2.union h1
  have hset : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) = ({0} : Set ℝ)ᶜ := by
    ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    rw [hset, ae_eq_univ]; simp
  rwa [← integrableOn_univ, ← integrableOn_congr_set_ae hae]

lemma tendsto_rpow_mul_exp_neg_rpow32_atTop {r t : ℝ} (ht : 0 < t) :
    Tendsto (fun ξ : ℝ => ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨m, hm_ge⟩ : ∃ m : ℕ, r + 1 ≤ (m : ℝ) := exists_nat_ge (r + 1)
  have hfac_nn : 0 ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
  refine squeeze_zero' (f := fun ξ => ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)))
    (g := fun ξ => ((Nat.factorial m : ℝ) / t ^ m) * ξ⁻¹) ?_ ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ξ hξ
    exact mul_nonneg (Real.rpow_nonneg hξ.le _) (Real.exp_pos _).le
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with ξ hξ
    have hξ0 : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ
    have hge : ξ ≤ (2 * Real.pi * ξ) ^ (3 / 2 : ℝ) := by
      have := rpow32_ge_abs (ξ := ξ) (by rw [abs_of_pos hξ0]; exact hξ)
      rwa [abs_of_pos hξ0, abs_of_pos (by positivity)] at this
    have hexp1 : Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) ≤
        (Nat.factorial m : ℝ) / (t * ξ) ^ m := by
      calc Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))
          = Real.exp (-(t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))) := by ring_nf
        _ ≤ (Nat.factorial m : ℝ) / (t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ)) ^ m :=
            exp_neg_le_factorial_div_pow (by positivity) m
        _ ≤ (Nat.factorial m : ℝ) / (t * ξ) ^ m :=
            div_le_div_of_nonneg_left hfac_nn (pow_pos (mul_pos ht hξ0) m)
              (pow_le_pow_left₀ (mul_pos ht hξ0).le (mul_le_mul_of_nonneg_left hge ht.le) m)
    have hpow_le : ξ ^ r / ξ ^ m ≤ ξ⁻¹ := by
      rw [← Real.rpow_natCast ξ m, ← Real.rpow_sub hξ0, ← Real.rpow_neg_one ξ]
      exact Real.rpow_le_rpow_of_exponent_le hξ (by linarith)
    calc ξ ^ r * Real.exp (-t * (2 * Real.pi * ξ) ^ (3 / 2 : ℝ))
        ≤ ξ ^ r * ((Nat.factorial m : ℝ) / (t * ξ) ^ m) :=
          mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hξ0.le _)
      _ = ((Nat.factorial m : ℝ) / t ^ m) * (ξ ^ r / ξ ^ m) := by rw [mul_pow]; ring
      _ ≤ ((Nat.factorial m : ℝ) / t ^ m) * ξ⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le (div_nonneg hfac_nn (pow_nonneg ht.le m))
  · simpa using tendsto_inv_atTop_zero.const_mul ((Nat.factorial m : ℝ) / t ^ m)

lemma tendsto_integral_Ioi_right {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun a : ℝ => ∫ x in Ioi a, f x) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have hev : (fun a : ℝ => ∫ x in Ioi a, f x) =ᶠ[𝓝[>] 0]
      fun a : ℝ => ∫ x in Ioi (0 : ℝ), (Ioi a).indicator f x := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi ha.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_ hf.norm ?_).congr' hev.symm
  · exact Eventually.of_forall fun a => hf.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards with a
    filter_upwards with x
    exact norm_indicator_le_norm_self f x
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x from hx)] with a ha
    exact (Set.indicator_of_mem (show x ∈ Ioi a from ha.2) f).symm

lemma abs_integral_Ioi_cos_mul_le {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ1 : ∀ ξ > 0, HasDerivAt ψ (ψ' ξ) ξ)
    (hψ2 : ∀ ξ > 0, HasDerivAt ψ' (ψ'' ξ) ξ)
    (hψ_int : IntegrableOn ψ (Ioi 0) volume)
    (hψ'_int : IntegrableOn ψ' (Ioi 0) volume)
    (hψ''_int : IntegrableOn ψ'' (Ioi 0) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0))
    (hψ'_top : Tendsto ψ' atTop (𝓝 0))
    (hψ'_zero : Tendsto ψ' (𝓝[>] 0) (𝓝 0))
    {w : ℝ} (hw : w ≠ 0) :
    |∫ ξ in Ioi (0 : ℝ), Real.cos (w * ξ) * ψ ξ| ≤ (∫ ξ in Ioi (0 : ℝ), |ψ'' ξ|) / w ^ 2 := by
  have heq_ab : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ ξ in a..b, Real.cos (w * ξ) * ψ ξ =
        (Real.sin (w * b) * ψ b - Real.sin (w * a) * ψ a) / w
        + (Real.cos (w * b) * ψ' b - Real.cos (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in a..b, Real.cos (w * ξ) * ψ'' ξ := by
    intro a b ha hab
    have hsub : uIcc a b ⊆ Ioi 0 := fun ξ hξ => by
      rw [uIcc_of_le hab] at hξ; exact lt_of_lt_of_le ha hξ.1
    have hψ_d : ∀ ξ ∈ uIcc a b, HasDerivAt ψ (ψ' ξ) ξ := fun ξ hξ => hψ1 ξ (hsub hξ)
    have hψ'_d : ∀ ξ ∈ uIcc a b, HasDerivAt ψ' (ψ'' ξ) ξ := fun ξ hξ => hψ2 ξ (hsub hξ)
    have hsin_d : ∀ ξ ∈ uIcc a b, HasDerivAt (fun x => Real.sin (w * x) / w) (Real.cos (w * ξ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x => Real.sin (w * x)) (Real.cos (w * ξ) * w) ξ :=
        (Real.hasDerivAt_sin (w * ξ)).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul w)
      simpa [mul_div_cancel_right₀ _ hw] using h1.div_const w
    have hcos_d : ∀ ξ ∈ uIcc a b, HasDerivAt (fun x => -(Real.cos (w * x) / w)) (Real.sin (w * ξ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x => Real.cos (w * x)) (-Real.sin (w * ξ) * w) ξ :=
        (Real.hasDerivAt_cos (w * ξ)).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul w)
      have h2 : HasDerivAt (fun x => -(Real.cos (w * x) / w)) (-(-Real.sin (w * ξ) * w / w)) ξ :=
        (h1.div_const w).neg
      have heq : -(-Real.sin (w * ξ) * w / w) = Real.sin (w * ξ) := by field_simp [hw]
      rwa [heq] at h2
    have hψ'_iv : IntervalIntegrable ψ' volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hψ'_int.mono_set (fun ξ hξ => lt_trans ha hξ.1)
    have hψ''_iv : IntervalIntegrable ψ'' volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hψ''_int.mono_set (fun ξ hξ => lt_trans ha hξ.1)
    have hcos_iv : IntervalIntegrable (fun ξ => Real.cos (w * ξ)) volume a b :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hsin_iv : IntervalIntegrable (fun ξ => Real.sin (w * ξ)) volume a b :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ_d hsin_d hψ'_iv hcos_iv
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ'_d hcos_d hψ''_iv hsin_iv
    have hrew1 : ∫ ξ in a..b, Real.cos (w * ξ) * ψ ξ = ∫ ξ in a..b, ψ ξ * Real.cos (w * ξ) := by
      congr 1; ext ξ; ring
    have hrew2 : ∫ ξ in a..b, ψ' ξ * (Real.sin (w * ξ) / w) =
        (1 / w) * ∫ ξ in a..b, ψ' ξ * Real.sin (w * ξ) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring
    have hrew3 : ∫ ξ in a..b, ψ'' ξ * -(Real.cos (w * ξ) / w) =
        -(1 / w) * ∫ ξ in a..b, Real.cos (w * ξ) * ψ'' ξ := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring
    rw [hrew1, hibp1, hrew2, hibp2, hrew3]
    field_simp [hw]; ring
  have hcosψ_int : IntegrableOn (fun ξ => Real.cos (w * ξ) * ψ ξ) (Ioi 0) volume := by
    refine hψ_int.norm.mono'
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hψ_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hcosψ''_int : IntegrableOn (fun ξ => Real.cos (w * ξ) * ψ'' ξ) (Ioi 0) volume := by
    refine hψ''_int.norm.mono'
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hψ''_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have heq_a : ∀ a > 0,
      ∫ ξ in Ioi a, Real.cos (w * ξ) * ψ ξ =
        -(Real.sin (w * a) * ψ a) / w
        - (Real.cos (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.cos (w * ξ) * ψ'' ξ := by
    intro a ha
    have hL := intervalIntegral_tendsto_integral_Ioi a (hcosψ_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hR_int := intervalIntegral_tendsto_integral_Ioi a (hcosψ''_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hsin_top : Tendsto (fun b => Real.sin (w * b) * ψ b) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b => |ψ b|) ?_ (by simpa using hψ_top.abs)
      filter_upwards with b
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have hcos_top : Tendsto (fun b => Real.cos (w * b) * ψ' b) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b => |ψ' b|) ?_ (by simpa using hψ'_top.abs)
      filter_upwards with b
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have hR : Tendsto (fun b =>
        (Real.sin (w * b) * ψ b - Real.sin (w * a) * ψ a) / w
        + (Real.cos (w * b) * ψ' b - Real.cos (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in a..b, Real.cos (w * ξ) * ψ'' ξ) atTop
        (𝓝 ((0 - Real.sin (w * a) * ψ a) / w + (0 - Real.cos (w * a) * ψ' a) / w ^ 2
          - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.cos (w * ξ) * ψ'' ξ)) :=
      (((hsin_top.sub_const _).div_const w).add
        ((hcos_top.sub_const _).div_const (w ^ 2))).sub (hR_int.const_mul _)
    have hev : (fun b => ∫ ξ in a..b, Real.cos (w * ξ) * ψ ξ) =ᶠ[atTop]
        fun b => (Real.sin (w * b) * ψ b - Real.sin (w * a) * ψ a) / w
          + (Real.cos (w * b) * ψ' b - Real.cos (w * a) * ψ' a) / w ^ 2
          - (1 / w ^ 2) * ∫ ξ in a..b, Real.cos (w * ξ) * ψ'' ξ :=
      Filter.Eventually.mono (Ici_mem_atTop a) fun b hb => heq_ab a b ha hb
    have huniq := tendsto_nhds_unique (hL.congr' hev) hR
    rw [huniq]; ring
  have hL0 := tendsto_integral_Ioi_right hcosψ_int
  have hR0_int := tendsto_integral_Ioi_right hcosψ''_int
  have hsin_zero : Tendsto (fun a => Real.sin (w * a) * ψ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a => Real.sin (w * a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun a => Real.sin (w * a)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
      (hψ_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa using h1.mul h2
  have hcos_zero : Tendsto (fun a => Real.cos (w * a) * ψ' a) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun a => |ψ' a|) ?_ (by simpa using hψ'_zero.abs)
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hR0 : Tendsto (fun a =>
      -(Real.sin (w * a) * ψ a) / w
      - (Real.cos (w * a) * ψ' a) / w ^ 2
      - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.cos (w * ξ) * ψ'' ξ) (𝓝[>] 0)
      (𝓝 (-(0 : ℝ) / w - 0 / w ^ 2 - (1 / w ^ 2) * ∫ ξ in Ioi (0 : ℝ), Real.cos (w * ξ) * ψ'' ξ)) :=
    (((hsin_zero.neg.div_const w).sub (hcos_zero.div_const (w ^ 2))).sub (hR0_int.const_mul _))
  have hev0 : (fun a => ∫ ξ in Ioi a, Real.cos (w * ξ) * ψ ξ) =ᶠ[𝓝[>] 0]
      fun a => -(Real.sin (w * a) * ψ a) / w
        - (Real.cos (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.cos (w * ξ) * ψ'' ξ :=
    Filter.Eventually.mono self_mem_nhdsWithin fun a ha => heq_a a ha
  have hfinal := tendsto_nhds_unique (hL0.congr' hev0) hR0
  simp only [neg_zero, zero_div, sub_zero, zero_sub] at hfinal
  rw [hfinal, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / w ^ 2), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg w)
  calc |∫ ξ in Ioi (0 : ℝ), Real.cos (w * ξ) * ψ'' ξ|
      ≤ ∫ ξ in Ioi (0 : ℝ), |Real.cos (w * ξ) * ψ'' ξ| := abs_integral_le_integral_abs
    _ ≤ ∫ ξ in Ioi (0 : ℝ), |ψ'' ξ| :=
        setIntegral_mono_on hcosψ''_int.abs hψ''_int.abs measurableSet_Ioi fun ξ _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma abs_integral_Ioi_sin_mul_le {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_zero : ψ 0 = 0)
    (hψ'_cont : ContinuousOn ψ' (Ici 0))
    (hψ1 : ∀ ξ > 0, HasDerivAt ψ (ψ' ξ) ξ)
    (hψ2 : ∀ ξ > 0, HasDerivAt ψ' (ψ'' ξ) ξ)
    (hψ_int : IntegrableOn ψ (Ioi 0) volume)
    (hψ'_int : IntegrableOn ψ' (Ioi 0) volume)
    (hψ''_int : IntegrableOn ψ'' (Ioi 0) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0))
    (hψ'_top : Tendsto ψ' atTop (𝓝 0))
    {w : ℝ} (hw : w ≠ 0) :
    |∫ ξ in Ioi (0 : ℝ), Real.sin (w * ξ) * ψ ξ| ≤ (∫ ξ in Ioi (0 : ℝ), |ψ'' ξ|) / w ^ 2 := by
  have heq_ab : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ ξ in a..b, Real.sin (w * ξ) * ψ ξ =
        (-Real.cos (w * b) * ψ b + Real.cos (w * a) * ψ a) / w
        + (Real.sin (w * b) * ψ' b - Real.sin (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in a..b, Real.sin (w * ξ) * ψ'' ξ := by
    intro a b ha hab
    have hsub : uIcc a b ⊆ Ioi 0 := fun ξ hξ => by
      rw [uIcc_of_le hab] at hξ; exact lt_of_lt_of_le ha hξ.1
    have hψ_d : ∀ ξ ∈ uIcc a b, HasDerivAt ψ (ψ' ξ) ξ := fun ξ hξ => hψ1 ξ (hsub hξ)
    have hψ'_d : ∀ ξ ∈ uIcc a b, HasDerivAt ψ' (ψ'' ξ) ξ := fun ξ hξ => hψ2 ξ (hsub hξ)
    have hcos_d : ∀ ξ ∈ uIcc a b, HasDerivAt (fun x => -(Real.cos (w * x) / w)) (Real.sin (w * ξ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x => Real.cos (w * x)) (-Real.sin (w * ξ) * w) ξ :=
        (Real.hasDerivAt_cos (w * ξ)).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul w)
      have h2 : HasDerivAt (fun x => -(Real.cos (w * x) / w)) (-(-Real.sin (w * ξ) * w / w)) ξ :=
        (h1.div_const w).neg
      have heq : -(-Real.sin (w * ξ) * w / w) = Real.sin (w * ξ) := by field_simp [hw]
      rwa [heq] at h2
    have hsin_d : ∀ ξ ∈ uIcc a b, HasDerivAt (fun x => Real.sin (w * x) / w) (Real.cos (w * ξ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x => Real.sin (w * x)) (Real.cos (w * ξ) * w) ξ :=
        (Real.hasDerivAt_sin (w * ξ)).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul w)
      simpa [mul_div_cancel_right₀ _ hw] using h1.div_const w
    have hψ'_iv : IntervalIntegrable ψ' volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hψ'_int.mono_set (fun ξ hξ => lt_trans ha hξ.1)
    have hψ''_iv : IntervalIntegrable ψ'' volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hψ''_int.mono_set (fun ξ hξ => lt_trans ha hξ.1)
    have hcos_iv : IntervalIntegrable (fun ξ => Real.cos (w * ξ)) volume a b :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hsin_iv : IntervalIntegrable (fun ξ => Real.sin (w * ξ)) volume a b :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ_d hcos_d hψ'_iv hsin_iv
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ'_d hsin_d hψ''_iv hcos_iv
    have hrew1 : ∫ ξ in a..b, Real.sin (w * ξ) * ψ ξ = ∫ ξ in a..b, ψ ξ * Real.sin (w * ξ) := by
      congr 1; ext ξ; ring
    have hrew2 : ∫ ξ in a..b, ψ' ξ * -(Real.cos (w * ξ) / w) =
        -(1 / w) * ∫ ξ in a..b, ψ' ξ * Real.cos (w * ξ) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring
    have hrew3 : ∫ ξ in a..b, ψ'' ξ * (Real.sin (w * ξ) / w) =
        (1 / w) * ∫ ξ in a..b, Real.sin (w * ξ) * ψ'' ξ := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring
    rw [hrew1, hibp1, hrew2, hibp2, hrew3]
    field_simp [hw]; ring
  have hsinψ_int : IntegrableOn (fun ξ => Real.sin (w * ξ) * ψ ξ) (Ioi 0) volume := by
    refine hψ_int.norm.mono'
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hψ_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsinψ''_int : IntegrableOn (fun ξ => Real.sin (w * ξ) * ψ'' ξ) (Ioi 0) volume := by
    refine hψ''_int.norm.mono'
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hψ''_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have heq_a : ∀ a > 0,
      ∫ ξ in Ioi a, Real.sin (w * ξ) * ψ ξ =
        (Real.cos (w * a) * ψ a) / w
        - (Real.sin (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.sin (w * ξ) * ψ'' ξ := by
    intro a ha
    have hL := intervalIntegral_tendsto_integral_Ioi a (hsinψ_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hR_int := intervalIntegral_tendsto_integral_Ioi a (hsinψ''_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hcos_top : Tendsto (fun b => -Real.cos (w * b) * ψ b) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b => |ψ b|) ?_ (by simpa using hψ_top.abs)
      filter_upwards with b
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsin_top : Tendsto (fun b => Real.sin (w * b) * ψ' b) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b => |ψ' b|) ?_ (by simpa using hψ'_top.abs)
      filter_upwards with b
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have hR : Tendsto (fun b =>
        (-Real.cos (w * b) * ψ b + Real.cos (w * a) * ψ a) / w
        + (Real.sin (w * b) * ψ' b - Real.sin (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in a..b, Real.sin (w * ξ) * ψ'' ξ) atTop
        (𝓝 ((0 + Real.cos (w * a) * ψ a) / w + (0 - Real.sin (w * a) * ψ' a) / w ^ 2
          - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.sin (w * ξ) * ψ'' ξ)) :=
      (((hcos_top.add_const _).div_const w).add
        ((hsin_top.sub_const _).div_const (w ^ 2))).sub (hR_int.const_mul _)
    have hev : (fun b => ∫ ξ in a..b, Real.sin (w * ξ) * ψ ξ) =ᶠ[atTop]
        fun b => (-Real.cos (w * b) * ψ b + Real.cos (w * a) * ψ a) / w
          + (Real.sin (w * b) * ψ' b - Real.sin (w * a) * ψ' a) / w ^ 2
          - (1 / w ^ 2) * ∫ ξ in a..b, Real.sin (w * ξ) * ψ'' ξ :=
      Filter.Eventually.mono (Ici_mem_atTop a) fun b hb => heq_ab a b ha hb
    have huniq := tendsto_nhds_unique (hL.congr' hev) hR
    rw [huniq]; ring
  have hL0 := tendsto_integral_Ioi_right hsinψ_int
  have hR0_int := tendsto_integral_Ioi_right hsinψ''_int
  have hcos_zero : Tendsto (fun a => Real.cos (w * a) * ψ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a => Real.cos (w * a)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a => Real.cos (w * a)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
      have h := (hψ_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [hψ_zero] at h
    simpa using h1.mul h2
  have hsin_zero : Tendsto (fun a => Real.sin (w * a) * ψ' a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a => Real.sin (w * a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun a => Real.sin (w * a)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 : Tendsto ψ' (𝓝[>] 0) (𝓝 (ψ' 0)) :=
      (hψ'_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa using h1.mul h2
  have hR0 : Tendsto (fun a =>
      (Real.cos (w * a) * ψ a) / w
      - (Real.sin (w * a) * ψ' a) / w ^ 2
      - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.sin (w * ξ) * ψ'' ξ) (𝓝[>] 0)
      (𝓝 ((0 : ℝ) / w - 0 / w ^ 2 - (1 / w ^ 2) * ∫ ξ in Ioi (0 : ℝ), Real.sin (w * ξ) * ψ'' ξ)) :=
    (((hcos_zero.div_const w).sub (hsin_zero.div_const (w ^ 2))).sub (hR0_int.const_mul _))
  have hev0 : (fun a => ∫ ξ in Ioi a, Real.sin (w * ξ) * ψ ξ) =ᶠ[𝓝[>] 0]
      fun a => (Real.cos (w * a) * ψ a) / w
        - (Real.sin (w * a) * ψ' a) / w ^ 2
        - (1 / w ^ 2) * ∫ ξ in Ioi a, Real.sin (w * ξ) * ψ'' ξ :=
    Filter.Eventually.mono self_mem_nhdsWithin fun a ha => heq_a a ha
  have hfinal := tendsto_nhds_unique (hL0.congr' hev0) hR0
  simp only [zero_div, sub_zero, zero_sub] at hfinal
  rw [hfinal, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / w ^ 2), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg w)
  calc |∫ ξ in Ioi (0 : ℝ), Real.sin (w * ξ) * ψ'' ξ|
      ≤ ∫ ξ in Ioi (0 : ℝ), |Real.sin (w * ξ) * ψ'' ξ| := abs_integral_le_integral_abs
    _ ≤ ∫ ξ in Ioi (0 : ℝ), |ψ'' ξ| :=
        setIntegral_mono_on hsinψ''_int.abs hψ''_int.abs measurableSet_Ioi fun ξ _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

def K (t x : ℝ) : ℝ :=
  ∫ ξ : ℝ, Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))

def G (z : ℝ) : ℝ := K 1 z

def G' (z : ℝ) : ℝ :=
  ∫ ξ : ℝ, -(2 * Real.pi * ξ) * Real.sin (2 * Real.pi * z * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))

def G'' (z : ℝ) : ℝ :=
  ∫ ξ : ℝ, -(2 * Real.pi * ξ) ^ 2 * Real.cos (2 * Real.pi * z * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))

def H (z : ℝ) : ℝ :=
  ∫ ξ : ℝ, -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * z * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))

lemma K_scale {t : ℝ} (ht : 0 < t) (x : ℝ) :
    K t x = t ^ (-(2 / 3 : ℝ)) * G (x * t ^ (-(2 / 3 : ℝ))) := by
  unfold G; unfold K
  have hchg := Measure.integral_comp_mul_left
    (fun η : ℝ => Real.cos (2 * Real.pi * (x * t ^ (-(2 / 3 : ℝ))) * η) *
      Real.exp (-1 * |2 * Real.pi * η| ^ (3 / 2 : ℝ)))
    (a := t ^ (2 / 3 : ℝ))
  have ha_pos : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have habs_inv : |(t ^ (2 / 3 : ℝ))⁻¹| = t ^ (-(2 / 3 : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr ha_pos), ← Real.rpow_neg ht.le]
  rw [habs_inv, smul_eq_mul] at hchg
  rw [← hchg]
  congr 1; ext ξ
  have h1 : 2 * Real.pi * (x * t ^ (-(2 / 3 : ℝ))) * (t ^ (2 / 3 : ℝ) * ξ) = 2 * Real.pi * x * ξ := by
    have hmul : t ^ (-(2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add ht]; norm_num
    calc 2 * Real.pi * (x * t ^ (-(2 / 3 : ℝ))) * (t ^ (2 / 3 : ℝ) * ξ)
        = 2 * Real.pi * x * (t ^ (-(2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ)) * ξ := by ring
      _ = 2 * Real.pi * x * ξ := by rw [hmul, mul_one]
  have h2 : -1 * |2 * Real.pi * (t ^ (2 / 3 : ℝ) * ξ)| ^ (3 / 2 : ℝ) =
      -t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) := by
    have hmul : 2 * Real.pi * (t ^ (2 / 3 : ℝ) * ξ) = t ^ (2 / 3 : ℝ) * (2 * Real.pi * ξ) := by ring
    rw [hmul, abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _),
      ← Real.rpow_mul ht.le]
    norm_num
  rw [h1, h2]

lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f volume)
    (heven : ∀ x, f (-x) = f x) :
    ∫ x, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hset : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) = ({0} : Set ℝ)ᶜ := by
    ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    rw [hset, ae_eq_univ]; simp
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun x h1 h2 => lt_asymm (show x < 0 from h1) (show 0 < x from h2)
  have hneg : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x; simp [mem_Iio]
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi 0)
    rw [hpre] at hmp
    rw [← hmp]
    exact setIntegral_congr_fun measurableSet_Iio fun x _ => (heven x).symm
  calc ∫ x, f x = ∫ x in univ, f x := setIntegral_univ.symm
    _ = ∫ x in Iio (0 : ℝ) ∪ Ioi 0, f x := (setIntegral_congr_set hae).symm
    _ = (∫ x in Iio (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x :=
        setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn
    _ = 2 * ∫ x in Ioi (0 : ℝ), f x := by rw [hneg]; ring

lemma integral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x = 0 := by
  have h1 : ∫ x, f (-x) = ∫ x, f x :=
    (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have h2 : ∫ x, f (-x) = -(∫ x, f x) := by
    rw [show (fun x => f (-x)) = fun x => -f x from funext hodd, integral_neg]
  linarith

lemma hasDerivAt_G (z : ℝ) : HasDerivAt G (G' z) z := by
  let F : ℝ → ℝ → ℝ := fun w ξ => Real.cos (2 * Real.pi * w * ξ) * Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let F' : ℝ → ℝ → ℝ := fun w ξ => -(2 * Real.pi * ξ) * Real.sin (2 * Real.pi * w * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let bound : ℝ → ℝ := fun ξ => (2 * Real.pi) * (|ξ| ^ (1 : ℝ) * Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
  have hbound_int : Integrable bound volume :=
    (integrable_abs_rpow_mul_exp_neg_rpow32 (by norm_num) zero_lt_one).const_mul (2 * Real.pi)
  have hF_int : Integrable (F z) volume := by
    refine (integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) (t := 1) le_rfl zero_lt_one).mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds z zero_lt_one) ?_ hF_int ?_ ?_ hbound_int ?_).2
  · exact Eventually.of_forall fun w =>
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
  · exact (((continuous_const.mul continuous_id).neg.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
          (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
  · filter_upwards with ξ
    intro w _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos (Real.exp_pos _), Real.rpow_one, neg_one_mul]
    have hsin : |Real.sin (2 * Real.pi * w * ξ)| ≤ 1 := Real.abs_sin_le_one _
    calc 2 * Real.pi * |ξ| * |Real.sin (2 * Real.pi * w * ξ)| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))
        ≤ 2 * Real.pi * |ξ| * 1 * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ)) := by gcongr
      _ = 2 * Real.pi * (|ξ| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))) := by ring
  · filter_upwards with ξ
    intro w _
    have h1 : HasDerivAt (fun r => 2 * Real.pi * r * ξ) (2 * Real.pi * ξ) w := by
      have := ((hasDerivAt_id w).const_mul (2 * Real.pi)).mul_const ξ
      simpa using this
    have h2 : HasDerivAt (fun r => Real.cos (2 * Real.pi * r * ξ))
        (-Real.sin (2 * Real.pi * w * ξ) * (2 * Real.pi * ξ)) w :=
      (Real.hasDerivAt_cos _).comp w h1
    have h3 := h2.mul_const (Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
    exact h3.congr_deriv (by dsimp only [F']; rw [neg_one_mul]; ring)

lemma hasDerivAt_G' (z : ℝ) : HasDerivAt G' (G'' z) z := by
  let F' : ℝ → ℝ → ℝ := fun w ξ => -(2 * Real.pi * ξ) * Real.sin (2 * Real.pi * w * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let F'' : ℝ → ℝ → ℝ := fun w ξ => -(2 * Real.pi * ξ) ^ 2 * Real.cos (2 * Real.pi * w * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let bound : ℝ → ℝ := fun ξ => (2 * Real.pi) ^ 2 * (|ξ| ^ (2 : ℝ) * Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
  have hbound_int : Integrable bound volume :=
    (integrable_abs_rpow_mul_exp_neg_rpow32 (by norm_num) zero_lt_one).const_mul ((2 * Real.pi) ^ 2)
  have hF'_int : Integrable (F' z) volume := by
    refine ((integrable_abs_rpow_mul_exp_neg_rpow32 (r := 1) (t := 1) (by norm_num) zero_lt_one).const_mul (2 * Real.pi)).mono' ?_ ?_
    · exact (((continuous_const.mul continuous_id).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
            (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
    · filter_upwards with ξ
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos (Real.exp_pos _), Real.rpow_one, neg_one_mul]
      have hsin : |Real.sin (2 * Real.pi * z * ξ)| ≤ 1 := Real.abs_sin_le_one _
      calc 2 * Real.pi * |ξ| * |Real.sin (2 * Real.pi * z * ξ)| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))
          ≤ 2 * Real.pi * |ξ| * 1 * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ)) := by gcongr
        _ = 2 * Real.pi * (|ξ| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))) := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F') (F' := F'') (bound := bound)
    (Metric.ball_mem_nhds z zero_lt_one) ?_ hF'_int ?_ ?_ hbound_int ?_).2
  · exact Eventually.of_forall fun w =>
      (((continuous_const.mul continuous_id).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
            (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
  · exact (((((continuous_const.mul continuous_id).pow 2).neg).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
          (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
  · filter_upwards with ξ
    intro w _
    dsimp only [F'', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos (Real.exp_pos _),
      neg_one_mul]
    have hcos : |Real.cos (2 * Real.pi * w * ξ)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : (2 * Real.pi * |ξ|) ^ 2 = (2 * Real.pi) ^ 2 * |ξ| ^ (2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast |ξ| 2]; norm_num
    rw [h2]
    calc (2 * Real.pi) ^ 2 * |ξ| ^ (2 : ℝ) * |Real.cos (2 * Real.pi * w * ξ)| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))
        ≤ (2 * Real.pi) ^ 2 * |ξ| ^ (2 : ℝ) * 1 * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ)) := by gcongr
      _ = (2 * Real.pi) ^ 2 * (|ξ| ^ (2 : ℝ) * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))) := by ring
  · filter_upwards with ξ
    intro w _
    have h1 : HasDerivAt (fun r => 2 * Real.pi * r * ξ) (2 * Real.pi * ξ) w := by
      simpa using ((hasDerivAt_id w).const_mul (2 * Real.pi)).mul_const ξ
    have h2 : HasDerivAt (fun r => Real.sin (2 * Real.pi * r * ξ))
        (Real.cos (2 * Real.pi * w * ξ) * (2 * Real.pi * ξ)) w :=
      (Real.hasDerivAt_sin _).comp w h1
    have h3 := (h2.const_mul (-(2 * Real.pi * ξ))).mul_const (Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
    exact h3.congr_deriv (by dsimp only [F'']; ring)

lemma hasDerivAt_K_x {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (K t) (t ^ (-(4 / 3 : ℝ)) * G' (x * t ^ (-(2 / 3 : ℝ)))) x := by
  have heq : K t = fun z => t ^ (-(2 / 3 : ℝ)) * G (z * t ^ (-(2 / 3 : ℝ))) := funext (K_scale ht)
  rw [heq]
  have h1 : HasDerivAt (fun z => z * t ^ (-(2 / 3 : ℝ))) (t ^ (-(2 / 3 : ℝ))) x := by
    simpa using (hasDerivAt_id x).mul_const (t ^ (-(2 / 3 : ℝ)))
  have h2 := ((hasDerivAt_G (x * t ^ (-(2 / 3 : ℝ)))).comp x h1).const_mul (t ^ (-(2 / 3 : ℝ)))
  have hpow : t ^ (-(2 / 3 : ℝ)) * (G' (x * t ^ (-(2 / 3 : ℝ))) * t ^ (-(2 / 3 : ℝ))) =
      t ^ (-(4 / 3 : ℝ)) * G' (x * t ^ (-(2 / 3 : ℝ))) := by
    have hmul : t ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ)) = t ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add ht]; norm_num
    rw [← hmul]; ring
  rwa [hpow] at h2

lemma hasDerivAt_K_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => K s x)
      (∫ ξ : ℝ, -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
        Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) t := by
  let F : ℝ → ℝ → ℝ := fun s ξ => Real.cos (2 * Real.pi * x * ξ) * Real.exp (-s * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let F' : ℝ → ℝ → ℝ := fun s ξ => -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
    Real.exp (-s * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let bound : ℝ → ℝ := fun ξ => (2 * Real.pi) ^ (3 / 2 : ℝ) * (|ξ| ^ (3 / 2 : ℝ) *
    Real.exp (-(t / 2) * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
  have hbound_int : Integrable bound volume :=
    (integrable_abs_rpow_mul_exp_neg_rpow32 (by norm_num) (by linarith)).const_mul _
  have hF_int : Integrable (F t) volume := by
    refine (integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) le_rfl ht).mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t (by linarith : 0 < t / 2)) ?_ hF_int ?_ ?_ hbound_int ?_).2
  · exact Eventually.of_forall fun s =>
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
  · exact (((((continuous_const.mul continuous_id).abs.rpow_const (fun _ => Or.inr (by norm_num))).neg).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
  · filter_upwards with ξ
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_ge : t / 2 ≤ s := by linarith [hs.1]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_pos (Real.exp_pos _)]
    have hmul : |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) = (2 * Real.pi) ^ (3 / 2 : ℝ) * |ξ| ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.mul_rpow (by positivity) (abs_nonneg _)]
    have hexp : Real.exp (-s * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) ≤
        Real.exp (-(t / 2) * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (abs_nonneg (2 * Real.pi * ξ)) (3 / 2 : ℝ)])
    have hcos : |Real.cos (2 * Real.pi * x * ξ)| ≤ 1 := Real.abs_cos_le_one _
    calc |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * |Real.cos (2 * Real.pi * x * ξ)| * Real.exp (-s * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
        ≤ |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * 1 * Real.exp (-(t / 2) * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by
          gcongr
      _ = (2 * Real.pi) ^ (3 / 2 : ℝ) * (|ξ| ^ (3 / 2 : ℝ) * Real.exp (-(t / 2) * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
          rw [hmul]; ring
  · filter_upwards with ξ
    intro s _
    have h1 : HasDerivAt (fun r => -r * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
        (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
    have h2 := (h1.exp).const_mul (Real.cos (2 * Real.pi * x * ξ))
    exact h2.congr_deriv (by dsimp only [F']; ring)

lemma deriv_K_t_scale {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ ξ : ℝ, -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
        Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) =
      t ^ (-(5 / 3 : ℝ)) * H (x * t ^ (-(2 / 3 : ℝ))) := by
  unfold H
  have ha_pos : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hchg := Measure.integral_comp_mul_left
    (fun η : ℝ => -|2 * Real.pi * η| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * (x * t ^ (-(2 / 3 : ℝ))) * η) *
      Real.exp (-|2 * Real.pi * η| ^ (3 / 2 : ℝ)))
    (a := t ^ (2 / 3 : ℝ))
  have habs_inv : |(t ^ (2 / 3 : ℝ))⁻¹| = t ^ (-(2 / 3 : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr ha_pos), ← Real.rpow_neg ht.le]
  rw [habs_inv, smul_eq_mul] at hchg
  have hpow : t ^ (-(5 / 3 : ℝ)) = t⁻¹ * t ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; norm_num
  conv_rhs => rw [hpow, mul_assoc, ← hchg, ← integral_const_mul]
  congr 1; ext ξ
  have h1 : 2 * Real.pi * (x * t ^ (-(2 / 3 : ℝ))) * (t ^ (2 / 3 : ℝ) * ξ) = 2 * Real.pi * x * ξ := by
    have hmul : t ^ (-(2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add ht]; norm_num
    calc 2 * Real.pi * (x * t ^ (-(2 / 3 : ℝ))) * (t ^ (2 / 3 : ℝ) * ξ)
        = 2 * Real.pi * x * (t ^ (-(2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ)) * ξ := by ring
      _ = 2 * Real.pi * x * ξ := by rw [hmul, mul_one]
  have h2 : |2 * Real.pi * (t ^ (2 / 3 : ℝ) * ξ)| ^ (3 / 2 : ℝ) =
      t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) := by
    have hmul : 2 * Real.pi * (t ^ (2 / 3 : ℝ) * ξ) = t ^ (2 / 3 : ℝ) * (2 * Real.pi * ξ) := by ring
    rw [hmul, abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _),
      ← Real.rpow_mul ht.le]
    norm_num
  rw [h1, h2]
  field_simp [ht.ne']

def c32 : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ)

lemma c32_pos : 0 < c32 := by
  unfold c32; positivity

def psi (p ξ : ℝ) : ℝ := ξ ^ p * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))

def psi' (p ξ : ℝ) : ℝ :=
  (p * ξ ^ (p - 1) - (3 / 2 : ℝ) * c32 * ξ ^ (p + 1 / 2)) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))

def psi'' (p ξ : ℝ) : ℝ :=
  (p * (p - 1) * ξ ^ (p - 2)
    - (3 / 2 : ℝ) * c32 * (2 * p + 1 / 2) * ξ ^ (p - 1 / 2)
    + (9 / 4 : ℝ) * c32 ^ 2 * ξ ^ (p + 1)) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))

lemma c32_mul_rpow_eq {ξ : ℝ} (hξ : 0 ≤ ξ) :
    c32 * ξ ^ (3 / 2 : ℝ) = (2 * Real.pi * ξ) ^ (3 / 2 : ℝ) := by
  unfold c32
  rw [Real.mul_rpow (by positivity) hξ]

lemma integrableOn_Ioi_psi_term {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun ξ : ℝ => ξ ^ r * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) (Ioi 0) volume := by
  refine (integrableOn_Ioi_rpow_mul_exp_neg_rpow32 hr zero_lt_one).congr_fun ?_ measurableSet_Ioi
  intro ξ hξ
  dsimp only
  have h := c32_mul_rpow_eq (le_of_lt hξ)
  rw [neg_one_mul, neg_mul, h]

lemma tendsto_psi_term_atTop (r : ℝ) :
    Tendsto (fun ξ : ℝ => ξ ^ r * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_rpow32_atTop (r := r) zero_lt_one).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ξ hξ
  have h := c32_mul_rpow_eq (le_of_lt hξ)
  rw [neg_one_mul, neg_mul, h]

lemma hasDerivAt_exp_neg_c32 {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun x : ℝ => Real.exp (-c32 * x ^ (3 / 2 : ℝ)))
      (-((3 / 2 : ℝ) * c32) * ξ ^ (1 / 2 : ℝ) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * ξ ^ ((3 / 2 : ℝ) - 1)) ξ :=
    Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h2 := (h1.const_mul (-c32)).exp
  refine h2.congr_deriv ?_
  have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hsub]; ring

lemma hasDerivAt_psi {p ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt (psi p) (psi' p ξ) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ p) (p * ξ ^ (p - 1)) ξ :=
    Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h2 := hasDerivAt_exp_neg_c32 hξ
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  dsimp only [psi']
  have hadd : ξ ^ p * ξ ^ (1 / 2 : ℝ) = ξ ^ (p + 1 / 2) := (Real.rpow_add hξ p (1 / 2)).symm
  calc p * ξ ^ (p - 1) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) +
        ξ ^ p * (-((3 / 2 : ℝ) * c32) * ξ ^ (1 / 2 : ℝ) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)))
      = (p * ξ ^ (p - 1) - (3 / 2 : ℝ) * c32 * (ξ ^ p * ξ ^ (1 / 2 : ℝ))) *
          Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) := by ring
    _ = (p * ξ ^ (p - 1) - (3 / 2 : ℝ) * c32 * ξ ^ (p + 1 / 2)) *
          Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) := by rw [hadd]

lemma hasDerivAt_psi' {p ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt (psi' p) (psi'' p ξ) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (p - 1)) ((p - 1) * ξ ^ (p - 1 - 1)) ξ :=
    Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (p + 1 / 2)) ((p + 1 / 2) * ξ ^ (p + 1 / 2 - 1)) ξ :=
    Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
  have hpoly : HasDerivAt (fun x : ℝ => p * x ^ (p - 1) - (3 / 2 : ℝ) * c32 * x ^ (p + 1 / 2))
      (p * ((p - 1) * ξ ^ (p - 1 - 1)) - (3 / 2 : ℝ) * c32 * ((p + 1 / 2) * ξ ^ (p + 1 / 2 - 1))) ξ :=
    (h1.const_mul p).sub (h2.const_mul ((3 / 2 : ℝ) * c32))
  have h3 := hpoly.mul (hasDerivAt_exp_neg_c32 hξ)
  refine h3.congr_deriv ?_
  dsimp only [psi'']
  have he1 : p - 1 - 1 = p - 2 := by ring
  have he2 : p + 1 / 2 - 1 = p - 1 / 2 := by ring
  have ha1 : ξ ^ (p - 1) * ξ ^ (1 / 2 : ℝ) = ξ ^ (p - 1 / 2) := by
    rw [← Real.rpow_add hξ]; congr 1; ring
  have ha2 : ξ ^ (p + 1 / 2) * ξ ^ (1 / 2 : ℝ) = ξ ^ (p + 1) := by
    rw [← Real.rpow_add hξ]; congr 1; ring
  rw [he1, he2]
  calc (p * ((p - 1) * ξ ^ (p - 2)) - (3 / 2 : ℝ) * c32 * ((p + 1 / 2) * ξ ^ (p - 1 / 2))) *
          Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) +
        (p * ξ ^ (p - 1) - (3 / 2 : ℝ) * c32 * ξ ^ (p + 1 / 2)) *
          (-((3 / 2 : ℝ) * c32) * ξ ^ (1 / 2 : ℝ) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)))
      = (p * (p - 1) * ξ ^ (p - 2)
          - (3 / 2 : ℝ) * c32 * (p + 1 / 2) * ξ ^ (p - 1 / 2)
          - (3 / 2 : ℝ) * c32 * p * (ξ ^ (p - 1) * ξ ^ (1 / 2 : ℝ))
          + (9 / 4 : ℝ) * c32 ^ 2 * (ξ ^ (p + 1 / 2) * ξ ^ (1 / 2 : ℝ))) *
            Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) := by ring
    _ = (p * (p - 1) * ξ ^ (p - 2)
          - (3 / 2 : ℝ) * c32 * (2 * p + 1 / 2) * ξ ^ (p - 1 / 2)
          + (9 / 4 : ℝ) * c32 ^ 2 * ξ ^ (p + 1)) *
            Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) := by rw [ha1, ha2]; ring

lemma integrableOn_Ioi_psi' {p : ℝ} (hp : p = 0 ∨ 0 < p) :
    IntegrableOn (psi' p) (Ioi 0) volume := by
  have heq : psi' p = fun ξ =>
      p * (ξ ^ (p - 1) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) -
      ((3 / 2 : ℝ) * c32) * (ξ ^ (p + 1 / 2) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) := by
    ext ξ; dsimp [psi']; ring
  rw [heq]
  have hp0 : 0 ≤ p := by rcases hp with rfl | h; exact le_rfl; exact h.le
  have h2 : IntegrableOn (fun ξ => ((3 / 2 : ℝ) * c32) * (ξ ^ (p + 1 / 2) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))))
      (Ioi 0) volume :=
    (integrableOn_Ioi_psi_term (by linarith)).const_mul _
  refine IntegrableOn.sub ?_ h2
  rcases hp with rfl | hpos
  · simp
  · exact (integrableOn_Ioi_psi_term (by linarith)).const_mul p

lemma integrableOn_Ioi_psi'' {p : ℝ} (hp : p = 0 ∨ p = 1 ∨ 1 < p) :
    IntegrableOn (psi'' p) (Ioi 0) volume := by
  have heq : psi'' p = fun ξ =>
      (p * (p - 1)) * (ξ ^ (p - 2) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)))
      - ((3 / 2 : ℝ) * c32 * (2 * p + 1 / 2)) * (ξ ^ (p - 1 / 2) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)))
      + ((9 / 4 : ℝ) * c32 ^ 2) * (ξ ^ (p + 1) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) := by
    ext ξ; dsimp [psi'']; ring
  rw [heq]
  have hp0 : 0 ≤ p := by rcases hp with rfl | rfl | h <;> linarith
  have h2 : IntegrableOn (fun ξ => ((3 / 2 : ℝ) * c32 * (2 * p + 1 / 2)) *
      (ξ ^ (p - 1 / 2) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)))) (Ioi 0) volume :=
    (integrableOn_Ioi_psi_term (by linarith)).const_mul _
  have h3 : IntegrableOn (fun ξ => ((9 / 4 : ℝ) * c32 ^ 2) *
      (ξ ^ (p + 1) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)))) (Ioi 0) volume :=
    (integrableOn_Ioi_psi_term (by linarith)).const_mul _
  refine (IntegrableOn.sub ?_ h2).add h3
  rcases hp with rfl | rfl | hgt
  · simp
  · simp
  · exact (integrableOn_Ioi_psi_term (by linarith)).const_mul _

lemma tendsto_psi'_atTop (p : ℝ) : Tendsto (psi' p) atTop (𝓝 0) := by
  have heq : psi' p = fun ξ =>
      p * (ξ ^ (p - 1) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) -
      ((3 / 2 : ℝ) * c32) * (ξ ^ (p + 1 / 2) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) := by
    ext ξ; dsimp [psi']; ring
  rw [heq]
  simpa using ((tendsto_psi_term_atTop (p - 1)).const_mul p).sub
    ((tendsto_psi_term_atTop (p + 1 / 2)).const_mul ((3 / 2 : ℝ) * c32))

lemma decay_of_bdd_and_sq {f : ℝ → ℝ} {C0 C2 : ℝ} (hC2 : 0 ≤ C2)
    (h0 : ∀ z : ℝ, |f z| ≤ C0) (h2 : ∀ z : ℝ, z ≠ 0 → |f z| ≤ C2 / z ^ 2) :
    ∀ z : ℝ, |f z| ≤ (C0 + C2) / (1 + z ^ 2) := by
  intro z
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + z ^ 2)]
  by_cases hz : z = 0
  · subst hz; simp; linarith [h0 0]
  · have hmul : z ^ 2 * |f z| ≤ C2 := by
      have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
      have := mul_le_mul_of_nonneg_left (h2 z hz) hz2.le
      rwa [mul_div_cancel₀ _ hz2.ne'] at this
    calc |f z| * (1 + z ^ 2) = |f z| + z ^ 2 * |f z| := by ring
      _ ≤ C0 + C2 := add_le_add (h0 z) hmul

lemma psi_cos_decay {p : ℝ} (hp : p = 0 ∨ 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ,
      |∫ ξ in Ioi (0 : ℝ), Real.cos (2 * Real.pi * z * ξ) * psi p ξ| ≤ C / (1 + z ^ 2) := by
  have hp0 : 0 ≤ p := by rcases hp with rfl | h <;> linarith
  have hψ_cont : ContinuousOn (psi p) (Ici 0) :=
    (continuousOn_id.rpow_const fun _ _ => Or.inr hp0).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))))
  have hψ_int : IntegrableOn (psi p) (Ioi 0) volume := integrableOn_Ioi_psi_term (by linarith)
  have hψ'_int : IntegrableOn (psi' p) (Ioi 0) volume :=
    integrableOn_Ioi_psi' (by rcases hp with rfl | h; exact Or.inl rfl; exact Or.inr (by linarith))
  have hψ''_int : IntegrableOn (psi'' p) (Ioi 0) volume :=
    integrableOn_Ioi_psi'' (by rcases hp with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h))
  have hψ'_zero : Tendsto (psi' p) (𝓝[>] 0) (𝓝 0) := by
    have hexp0 : Tendsto (fun ξ : ℝ => Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousOn (fun ξ : ℝ => Real.exp (-c32 * ξ ^ (3 / 2 : ℝ))) (Ici 0) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)))
      have h := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      simpa using h
    have ht2 : Tendsto (fun ξ : ℝ => (3 / 2 : ℝ) * c32 * ξ ^ (p + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousOn (fun ξ : ℝ => (3 / 2 : ℝ) * c32 * ξ ^ (p + 1 / 2)) (Ici 0) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))
      have h := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      dsimp only at h
      have h0 : (3 / 2 : ℝ) * c32 * (0 : ℝ) ^ (p + 1 / 2) = 0 := by
        rw [Real.zero_rpow (by linarith), mul_zero]
      rwa [h0] at h
    have ht1 : Tendsto (fun ξ : ℝ => p * ξ ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      rcases hp with rfl | hgt
      · simp
      · have hc : ContinuousOn (fun ξ : ℝ => p * ξ ^ (p - 1)) (Ici 0) :=
          continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))
        have h := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        dsimp only at h
        have h0 : p * (0 : ℝ) ^ (p - 1) = 0 := by
          rw [Real.zero_rpow (by linarith), mul_zero]
        rwa [h0] at h
    have hprod := (ht1.sub ht2).mul hexp0
    rw [sub_self, zero_mul] at hprod
    exact hprod
  let C0 : ℝ := ∫ ξ in Ioi (0 : ℝ), |psi p ξ|
  let C2 : ℝ := (∫ ξ in Ioi (0 : ℝ), |psi'' p ξ|) / (2 * Real.pi) ^ 2
  have hC0 : 0 ≤ C0 := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  have hC2 : 0 ≤ C2 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _) (sq_nonneg _)
  refine ⟨C0 + C2, add_nonneg hC0 hC2, decay_of_bdd_and_sq hC2 ?_ ?_⟩
  · intro z
    have hint : IntegrableOn (fun ξ => Real.cos (2 * Real.pi * z * ξ) * psi p ξ) (Ioi 0) volume := by
      refine hψ_int.norm.mono'
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          hψ_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    calc |∫ ξ in Ioi (0 : ℝ), Real.cos (2 * Real.pi * z * ξ) * psi p ξ|
        ≤ ∫ ξ in Ioi (0 : ℝ), |Real.cos (2 * Real.pi * z * ξ) * psi p ξ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ξ in Ioi (0 : ℝ), |psi p ξ| :=
          setIntegral_mono_on hint.abs hψ_int.abs measurableSet_Ioi fun ξ _ => by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · intro z hz
    have hw : 2 * Real.pi * z ≠ 0 := mul_ne_zero (by positivity) hz
    have hbd := abs_integral_Ioi_cos_mul_le hψ_cont
      (fun ξ hξ => hasDerivAt_psi hξ) (fun ξ hξ => hasDerivAt_psi' hξ)
      hψ_int hψ'_int hψ''_int (tendsto_psi_term_atTop p) (tendsto_psi'_atTop p) hψ'_zero hw
    have hrew : (∫ ξ in Ioi (0 : ℝ), |psi'' p ξ|) / (2 * Real.pi * z) ^ 2 = C2 / z ^ 2 := by
      dsimp [C2]; rw [mul_pow, div_div]
    rwa [hrew] at hbd

lemma psi_sin_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ,
      |∫ ξ in Ioi (0 : ℝ), Real.sin (2 * Real.pi * z * ξ) * psi 1 ξ| ≤ C / (1 + z ^ 2) := by
  have hψ_cont : ContinuousOn (psi 1) (Ici 0) :=
    (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))))
  have hψ'_cont : ContinuousOn (psi' 1) (Ici 0) := by
    have heq : psi' 1 = fun ξ => (1 - (3 / 2 : ℝ) * c32 * ξ ^ (3 / 2 : ℝ)) * Real.exp (-c32 * ξ ^ (3 / 2 : ℝ)) := by
      ext ξ; dsimp [psi']; norm_num
    rw [heq]
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)))).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))))
  have hψ_zero : psi 1 0 = 0 := by simp [psi]
  have hψ_int : IntegrableOn (psi 1) (Ioi 0) volume := integrableOn_Ioi_psi_term (by norm_num)
  have hψ'_int : IntegrableOn (psi' 1) (Ioi 0) volume := integrableOn_Ioi_psi' (Or.inr zero_lt_one)
  have hψ''_int : IntegrableOn (psi'' 1) (Ioi 0) volume := integrableOn_Ioi_psi'' (Or.inr (Or.inl rfl))
  let C0 : ℝ := ∫ ξ in Ioi (0 : ℝ), |psi 1 ξ|
  let C2 : ℝ := (∫ ξ in Ioi (0 : ℝ), |psi'' 1 ξ|) / (2 * Real.pi) ^ 2
  have hC0 : 0 ≤ C0 := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  have hC2 : 0 ≤ C2 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _) (sq_nonneg _)
  refine ⟨C0 + C2, add_nonneg hC0 hC2, decay_of_bdd_and_sq hC2 ?_ ?_⟩
  · intro z
    have hint : IntegrableOn (fun ξ => Real.sin (2 * Real.pi * z * ξ) * psi 1 ξ) (Ioi 0) volume := by
      refine hψ_int.norm.mono'
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          hψ_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    calc |∫ ξ in Ioi (0 : ℝ), Real.sin (2 * Real.pi * z * ξ) * psi 1 ξ|
        ≤ ∫ ξ in Ioi (0 : ℝ), |Real.sin (2 * Real.pi * z * ξ) * psi 1 ξ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ξ in Ioi (0 : ℝ), |psi 1 ξ| :=
          setIntegral_mono_on hint.abs hψ_int.abs measurableSet_Ioi fun ξ _ => by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · intro z hz
    have hw : 2 * Real.pi * z ≠ 0 := mul_ne_zero (by positivity) hz
    have hbd := abs_integral_Ioi_sin_mul_le hψ_cont hψ_zero hψ'_cont
      (fun ξ hξ => hasDerivAt_psi hξ) (fun ξ hξ => hasDerivAt_psi' hξ)
      hψ_int hψ'_int hψ''_int (tendsto_psi_term_atTop 1) (tendsto_psi'_atTop 1) hw
    have hrew : (∫ ξ in Ioi (0 : ℝ), |psi'' 1 ξ|) / (2 * Real.pi * z) ^ 2 = C2 / z ^ 2 := by
      dsimp [C2]; rw [mul_pow, div_div]
    rwa [hrew] at hbd

lemma G_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |G z| ≤ C / (1 + z ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := psi_cos_decay (p := 0) (Or.inl rfl)
  refine ⟨2 * C, by linarith, fun z => ?_⟩
  have hf_int : Integrable (fun ξ : ℝ => Real.cos (2 * Real.pi * z * ξ) * Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    refine (integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) (t := 1) le_rfl zero_lt_one).mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have heven : ∀ ξ : ℝ, Real.cos (2 * Real.pi * z * (-ξ)) * Real.exp (-1 * |2 * Real.pi * (-ξ)| ^ (3 / 2 : ℝ)) =
      Real.cos (2 * Real.pi * z * ξ) * Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by
    intro ξ; rw [mul_neg, Real.cos_neg, mul_neg, abs_neg]
  have hG_eq : G z = 2 * ∫ ξ in Ioi (0 : ℝ), Real.cos (2 * Real.pi * z * ξ) * psi 0 ξ := by
    dsimp only [G, K]
    rw [integral_even_eq_two_mul_Ioi hf_int heven]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hξ0 : 0 < ξ := hξ
    rw [psi, Real.rpow_zero, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * ξ),
      neg_one_mul, neg_mul, c32_mul_rpow_eq hξ0.le]
  rw [hG_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbd z) (by norm_num)

lemma G'_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |G' z| ≤ C / (1 + z ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := psi_sin_decay
  refine ⟨4 * Real.pi * C, by positivity, fun z => ?_⟩
  have hf_int : Integrable (fun ξ : ℝ => -(2 * Real.pi * ξ) * Real.sin (2 * Real.pi * z * ξ) *
      Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    refine ((integrable_abs_rpow_mul_exp_neg_rpow32 (r := 1) (t := 1) (by norm_num) zero_lt_one).const_mul (2 * Real.pi)).mono' ?_ ?_
    · exact (((continuous_const.mul continuous_id).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
            (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos (Real.exp_pos _), Real.rpow_one, neg_one_mul]
      have hsin : |Real.sin (2 * Real.pi * z * ξ)| ≤ 1 := Real.abs_sin_le_one _
      calc 2 * Real.pi * |ξ| * |Real.sin (2 * Real.pi * z * ξ)| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))
          ≤ 2 * Real.pi * |ξ| * 1 * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ)) := by gcongr
        _ = 2 * Real.pi * (|ξ| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))) := by ring
  have heven : ∀ ξ : ℝ, -(2 * Real.pi * (-ξ)) * Real.sin (2 * Real.pi * z * (-ξ)) *
      Real.exp (-|2 * Real.pi * (-ξ)| ^ (3 / 2 : ℝ)) =
      -(2 * Real.pi * ξ) * Real.sin (2 * Real.pi * z * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by
    intro ξ; rw [mul_neg, mul_neg, Real.sin_neg, mul_neg, abs_neg]; ring
  have hG'_eq : G' z = -(4 * Real.pi) * ∫ ξ in Ioi (0 : ℝ), Real.sin (2 * Real.pi * z * ξ) * psi 1 ξ := by
    dsimp only [G']
    rw [integral_even_eq_two_mul_Ioi hf_int heven, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hξ0 : 0 < ξ := hξ
    rw [psi, Real.rpow_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * ξ),
      ← c32_mul_rpow_eq hξ0.le]
    ring_nf
  rw [hG'_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbd z) (by positivity)

lemma G''_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |G'' z| ≤ C / (1 + z ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := psi_cos_decay (p := 2) (Or.inr (by norm_num))
  refine ⟨2 * (2 * Real.pi) ^ 2 * C, by positivity, fun z => ?_⟩
  have hf_int : Integrable (fun ξ : ℝ => -(2 * Real.pi * ξ) ^ 2 * Real.cos (2 * Real.pi * z * ξ) *
      Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    refine ((integrable_abs_rpow_mul_exp_neg_rpow32 (r := 2) (t := 1) (by norm_num) zero_lt_one).const_mul ((2 * Real.pi) ^ 2)).mono' ?_ ?_
    · exact (((((continuous_const.mul continuous_id).pow 2).neg).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
            (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos (Real.exp_pos _), neg_one_mul]
      have hcos : |Real.cos (2 * Real.pi * z * ξ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : (2 * Real.pi * |ξ|) ^ 2 = (2 * Real.pi) ^ 2 * |ξ| ^ (2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast |ξ| 2]; norm_num
      rw [h2]
      calc (2 * Real.pi) ^ 2 * |ξ| ^ (2 : ℝ) * |Real.cos (2 * Real.pi * z * ξ)| * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))
          ≤ (2 * Real.pi) ^ 2 * |ξ| ^ (2 : ℝ) * 1 * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ)) := by gcongr
        _ = (2 * Real.pi) ^ 2 * (|ξ| ^ (2 : ℝ) * Real.exp (-(2 * Real.pi * |ξ|) ^ (3 / 2 : ℝ))) := by ring
  have heven : ∀ ξ : ℝ, -(2 * Real.pi * (-ξ)) ^ 2 * Real.cos (2 * Real.pi * z * (-ξ)) *
      Real.exp (-|2 * Real.pi * (-ξ)| ^ (3 / 2 : ℝ)) =
      -(2 * Real.pi * ξ) ^ 2 * Real.cos (2 * Real.pi * z * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by
    intro ξ; rw [mul_neg, mul_neg, Real.cos_neg, abs_neg]; ring
  have hG''_eq : G'' z = -(2 * (2 * Real.pi) ^ 2) * ∫ ξ in Ioi (0 : ℝ), Real.cos (2 * Real.pi * z * ξ) * psi 2 ξ := by
    dsimp only [G'']
    rw [integral_even_eq_two_mul_Ioi hf_int heven, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hξ0 : 0 < ξ := hξ
    rw [psi, Real.rpow_two, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * ξ),
      ← c32_mul_rpow_eq hξ0.le]
    ring_nf
  rw [hG''_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * Real.pi) ^ 2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbd z) (by positivity)

lemma H_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |H z| ≤ C / (1 + z ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := psi_cos_decay (p := 3 / 2) (Or.inr (by norm_num))
  have hc32 : 0 < c32 := c32_pos
  refine ⟨2 * c32 * C, by positivity, fun z => ?_⟩
  have hf_int : Integrable (fun ξ : ℝ => -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * z * ξ) *
      Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    refine ((integrable_abs_rpow_mul_exp_neg_rpow32 (r := 3 / 2) (t := 1) (by norm_num) zero_lt_one).const_mul c32).mono' ?_ ?_
    · exact (((((continuous_const.mul continuous_id).abs.rpow_const (fun _ => Or.inr (by norm_num))).neg).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
            (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_pos (Real.exp_pos _), neg_one_mul]
      have hmul : |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) = c32 * |ξ| ^ (3 / 2 : ℝ) := by
        unfold c32
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.mul_rpow (by positivity) (abs_nonneg _)]
      have hcos : |Real.cos (2 * Real.pi * z * ξ)| ≤ 1 := Real.abs_cos_le_one _
      calc |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * |Real.cos (2 * Real.pi * z * ξ)| * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
          ≤ |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * 1 * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by gcongr
        _ = c32 * (|ξ| ^ (3 / 2 : ℝ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by rw [hmul]; ring
  have heven : ∀ ξ : ℝ, -|2 * Real.pi * (-ξ)| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * z * (-ξ)) *
      Real.exp (-|2 * Real.pi * (-ξ)| ^ (3 / 2 : ℝ)) =
      -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * z * ξ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by
    intro ξ; rw [mul_neg, mul_neg, Real.cos_neg, abs_neg]
  have hH_eq : H z = -(2 * c32) * ∫ ξ in Ioi (0 : ℝ), Real.cos (2 * Real.pi * z * ξ) * psi (3 / 2) ξ := by
    dsimp only [H]
    rw [integral_even_eq_two_mul_Ioi hf_int heven, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hξ0 : 0 < ξ := hξ
    rw [psi, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * ξ),
      ← c32_mul_rpow_eq hξ0.le]
    ring_nf
  rw [hH_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * c32), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbd z) (by positivity)

lemma continuous_G : Continuous G :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_G z).continuousAt

lemma continuous_G' : Continuous G' :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_G' z).continuousAt

lemma continuous_H : Continuous H := by
  let F : ℝ → ℝ → ℝ := fun z ξ => -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * z * ξ) *
    Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
  let bound : ℝ → ℝ := fun ξ => c32 * (|ξ| ^ (3 / 2 : ℝ) * Real.exp (-1 * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
  refine continuous_of_dominated (F := F) (bound := bound) ?_ ?_
    ((integrable_abs_rpow_mul_exp_neg_rpow32 (by norm_num) zero_lt_one).const_mul _) ?_
  · intro z
    exact (((((continuous_const.mul continuous_id).abs.rpow_const (fun _ => Or.inr (by norm_num))).neg).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).abs.rpow_const
          (fun _ => Or.inr (by norm_num)) |>.neg))).aestronglyMeasurable
  · intro z; filter_upwards with ξ
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_pos (Real.exp_pos _), neg_one_mul]
    have hmul : |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) = c32 * |ξ| ^ (3 / 2 : ℝ) := by
      unfold c32
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.mul_rpow (by positivity) (abs_nonneg _)]
    have hcos : |Real.cos (2 * Real.pi * z * ξ)| ≤ 1 := Real.abs_cos_le_one _
    calc |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * |Real.cos (2 * Real.pi * z * ξ)| * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))
        ≤ |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * 1 * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by gcongr
      _ = c32 * (|ξ| ^ (3 / 2 : ℝ) * Real.exp (-|2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by rw [hmul]; ring
  · filter_upwards with ξ
    exact (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const

lemma integrable_of_decay {f : ℝ → ℝ} (hf : Continuous f)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |f z| ≤ C / (1 + z ^ 2)) : Integrable f volume := by
  obtain ⟨C, _, hbd⟩ := hdec
  refine (integrable_inv_one_add_sq.const_mul C).mono' hf.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  exact hbd z

lemma integrable_G : Integrable G volume := integrable_of_decay continuous_G G_decay
lemma integrable_G' : Integrable G' volume := integrable_of_decay continuous_G' G'_decay
lemma continuous_K {t : ℝ} (ht : 0 < t) : Continuous (K t) := by
  have heq : K t = fun x => t ^ (-(2 / 3 : ℝ)) * G (x * t ^ (-(2 / 3 : ℝ))) := funext (K_scale ht)
  rw [heq]
  exact continuous_const.mul (continuous_G.comp (continuous_id.mul continuous_const))

lemma integrable_K {t : ℝ} (ht : 0 < t) : Integrable (K t) volume := by
  have heq : K t = fun x => t ^ (-(2 / 3 : ℝ)) * G (x * t ^ (-(2 / 3 : ℝ))) := funext (K_scale ht)
  rw [heq]
  exact (integrable_G.comp_mul_right' (Real.rpow_pos_of_pos ht _).ne').const_mul _

lemma K_even (t x : ℝ) : K t (-x) = K t x := by
  dsimp only [K]; congr 1; ext ξ; rw [mul_neg, neg_mul, Real.cos_neg]

def phiC (t ξ : ℝ) : ℂ := ((Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) : ℝ) : ℂ)

def KC (t x : ℝ) : ℂ := ((K t x : ℝ) : ℂ)

lemma continuous_phiC (t : ℝ) : Continuous (phiC t) := by
  refine Complex.continuous_ofReal.comp ?_
  exact Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul continuous_id).abs.rpow_const fun _ => Or.inr (by norm_num)))

lemma integrable_phiC {t : ℝ} (ht : 0 < t) : Integrable (phiC t) volume := by
  have hr : Integrable (fun ξ : ℝ => Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    have h := integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) le_rfl ht
    simpa [Real.rpow_zero] using h
  exact hr.ofReal

lemma fourierInv_phiC {t : ℝ} (ht : 0 < t) : 𝓕⁻ (phiC t) = KC t := by
  ext x
  rw [Real.fourierInv_eq']
  have hcos_int : Integrable (fun ξ : ℝ => Real.cos (2 * Real.pi * x * ξ) *
      Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    refine (integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) le_rfl ht).mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun ξ : ℝ => Real.sin (2 * Real.pi * x * ξ) *
      Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    refine (integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) le_rfl ht).mono' ?_ ?_
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hrew : (fun v : ℝ => Complex.exp (↑(2 * Real.pi * ⟪v, x⟫) * Complex.I) • phiC t v) =
      fun v : ℝ => ((Real.cos (2 * Real.pi * x * v) * Real.exp (-t * |2 * Real.pi * v| ^ (3 / 2 : ℝ)) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * x * v) * Real.exp (-t * |2 * Real.pi * v| ^ (3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    ext v
    have hinner : 2 * Real.pi * ⟪v, x⟫ = 2 * Real.pi * x * v := by
      simp; ring
    rw [smul_eq_mul, hinner, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, phiC]
    push_cast; ring
  have hcC : Integrable (fun v : ℝ =>
      ((Real.cos (2 * Real.pi * x * v) * Real.exp (-t * |2 * Real.pi * v| ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) volume :=
    hcos_int.ofReal
  have hsC : Integrable (fun v : ℝ =>
      ((Real.sin (2 * Real.pi * x * v) * Real.exp (-t * |2 * Real.pi * v| ^ (3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) volume :=
    hsin_int.ofReal.mul_const Complex.I
  rw [hrew, integral_add hcC hsC,
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  have hsin0 : ∫ ξ : ℝ, Real.sin (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) = 0 := by
    refine integral_odd_eq_zero fun ξ => ?_
    rw [mul_neg, Real.sin_neg, mul_neg, abs_neg]; ring
  rw [hsin0]
  simp [KC, K]

lemma fourier_phiC {t : ℝ} (ht : 0 < t) : 𝓕 (phiC t) = KC t := by
  ext x
  have h1 : 𝓕 (phiC t) x = 𝓕⁻ (phiC t) (-x) := by
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [h1, fourierInv_phiC ht, KC, KC, K_even]

lemma fourier_KC {t : ℝ} (ht : 0 < t) : 𝓕 (KC t) = phiC t := by
  rw [← fourierInv_phiC ht]
  exact (continuous_phiC t).fourier_fourierInv_eq (integrable_phiC ht)
    (by rw [fourier_phiC ht]; exact (integrable_K ht).ofReal)

lemma integral_K {t : ℝ} (ht : 0 < t) : ∫ x, K t x = 1 := by
  have h0 : 𝓕 (KC t) 0 = phiC t 0 := congrFun (fourier_KC ht) 0
  rw [Real.fourier_eq] at h0
  have hlhs : (∫ x : ℝ, Real.fourierChar (-⟪x, (0 : ℝ)⟫) • KC t x) = ((∫ x : ℝ, K t x : ℝ) : ℂ) := by
    simp [KC, integral_complex_ofReal]
  have hrhs : phiC t 0 = (1 : ℂ) := by
    simp [phiC]
  rw [hlhs, hrhs] at h0
  exact Complex.ofReal_injective h0

lemma integral_G : ∫ z, G z = 1 := integral_K zero_lt_one

lemma K_semigroup {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : ℝ) :
    ∫ y, K t y * K s (x - y) = K (t + s) x := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let h : ℝ → ℂ := KC t ⋆[L] KC s
  have hKCt_int : Integrable (KC t) volume := (integrable_K ht).ofReal
  have hKCs_int : Integrable (KC s) volume := (integrable_K hs).ofReal
  have hKCs_cont : Continuous (KC s) := Complex.continuous_ofReal.comp (continuous_K hs)
  have hKCs_bdd : BddAbove (range fun y => ‖KC s y‖) := by
    obtain ⟨CG, hCG, hGbd⟩ := G_decay
    refine ⟨s ^ (-(2 / 3 : ℝ)) * CG, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only [KC]
    rw [Complex.norm_real, Real.norm_eq_abs, K_scale hs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs _)]
    have h1 : |G (y * s ^ (-(2 / 3 : ℝ)))| ≤ CG := by
      calc |G (y * s ^ (-(2 / 3 : ℝ)))| ≤ CG / (1 + (y * s ^ (-(2 / 3 : ℝ))) ^ 2) := hGbd _
        _ ≤ CG / 1 := div_le_div_of_nonneg_left hCG zero_lt_one (by nlinarith)
        _ = CG := div_one CG
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hs _).le
  have hh_cont : Continuous h := hKCs_bdd.continuous_convolution_right_of_integrable L hKCt_int hKCs_cont
  have hh_int : Integrable h volume := hKCt_int.integrable_convolution L hKCs_int
  have hFh : 𝓕 h = phiC (t + s) := by
    ext ξ
    rw [Real.fourier_mul_convolution_eq hKCt_int hKCs_int ξ, fourier_KC ht, fourier_KC hs]
    dsimp only [phiC]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hinv : h = KC (t + s) := by
    have h1 := hh_cont.fourierInv_fourier_eq hh_int (by rw [hFh]; exact integrable_phiC (add_pos ht hs))
    rw [hFh, fourierInv_phiC (add_pos ht hs)] at h1
    exact h1.symm
  have hx := congrFun hinv x
  have hconv : h x = ((∫ y, K t y * K s (x - y) : ℝ) : ℂ) := by
    dsimp only [h]
    rw [convolution_def]
    have : (fun y => L (KC t y) (KC s (x - y))) = fun y => ((K t y * K s (x - y) : ℝ) : ℂ) := by
      ext y; simp [L, KC]
    rw [this, integral_complex_ofReal]
  rw [hconv, KC] at hx
  exact Complex.ofReal_injective hx

def denom32K : ℝ := ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ))

lemma one_sub_cos_nonnegK (y : ℝ) : 0 ≤ 1 - Real.cos y := by
  linarith [Real.cos_le_one y]

lemma one_sub_cos_le_half_sqK (y : ℝ) : 1 - Real.cos y ≤ y ^ 2 / 2 := by
  have h1 : 1 - Real.cos y = 2 * (Real.sin (y / 2)) ^ 2 := by
    have h := Real.cos_two_mul (y / 2)
    have h2 : 2 * (y / 2) = y := by ring
    rw [h2] at h
    have hs := Real.sin_sq_add_cos_sq (y / 2)
    linarith
  have h2 : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
  have h3 : (Real.sin (y / 2)) ^ 2 ≤ (y / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (y / 2)), ← sq_abs (y / 2)]
    exact sq_le_sq.mpr (by simpa [abs_abs] using h2)
  linarith

lemma denom32K_integrable :
    IntegrableOn (fun y : ℝ => 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ))) (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 1; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hdom.mono' ?_ ?_
    · refine ((ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioc)
      · exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).continuousOn
      · exact continuousOn_id.rpow_const (fun y hy => Or.inl (ne_of_gt hy.1))
      · intro y hy; exact (Real.rpow_pos_of_pos hy.1 _).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (one_sub_cos_nonnegK y))
        (Real.rpow_nonneg hy.1.le _))]
      have h1 : 2 * (1 - Real.cos y) ≤ y ^ 2 := by linarith [one_sub_cos_le_half_sqK y]
      calc 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ))
          ≤ y ^ 2 / y ^ (1 + (3 / 2 : ℝ)) := div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hy.1.le _)
        _ = y ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast y 2, ← Real.rpow_sub hy.1]; norm_num
  · have hdom : IntegrableOn (fun y : ℝ => 4 * y ^ (-(5 / 2 : ℝ))) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) (by norm_num)).const_mul 4
    refine hdom.mono' ?_ ?_
    · refine ((ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi)
      · exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).continuousOn
      · exact continuousOn_id.rpow_const (fun y hy => Or.inl (ne_of_gt (lt_trans zero_lt_one hy)))
      · intro y hy; exact (Real.rpow_pos_of_pos (lt_trans zero_lt_one hy) _).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (one_sub_cos_nonnegK y))
        (Real.rpow_nonneg hy0.le _))]
      have h1 : 2 * (1 - Real.cos y) ≤ 4 := by linarith [Real.neg_one_le_cos y]
      calc 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ))
          ≤ 4 / y ^ (1 + (3 / 2 : ℝ)) := div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hy0.le _)
        _ = 4 * y ^ (-(5 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hy0.le]; norm_num

lemma denom32K_pos : 0 < denom32K := by
  unfold denom32K
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : Icc (Real.pi / 2) Real.pi ⊆ Ioi (0 : ℝ) := fun y hy => by
    show 0 < y; linarith [hy.1, hpi]
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ)) := fun y hy =>
    div_nonneg (mul_nonneg (by norm_num) (one_sub_cos_nonnegK y)) (Real.rpow_nonneg hy.le _)
  have hle : ∫ y in Icc (Real.pi / 2) Real.pi, 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ)) ≤
      ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ)) :=
    setIntegral_mono_set denom32K_integrable
      (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) hsub.eventuallyLE
  have hlow : ∀ y ∈ Icc (Real.pi / 2) Real.pi,
      2 / Real.pi ^ (1 + (3 / 2 : ℝ)) ≤
      2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ)) := by
    intro y hy
    have hcos : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hy.1 (by linarith [hy.2])
    have hnum : 2 ≤ 2 * (1 - Real.cos y) := by linarith
    have hden : y ^ (1 + (3 / 2 : ℝ)) ≤ Real.pi ^ (1 + (3 / 2 : ℝ)) :=
      Real.rpow_le_rpow (by linarith [hy.1]) hy.2 (by norm_num)
    have hposy : 0 < y ^ (1 + (3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith [hy.1]) _
    exact div_le_div₀ (by linarith) hnum hposy hden
  have hpos_c : 0 < 2 / Real.pi ^ (1 + (3 / 2 : ℝ)) := by positivity
  have hIcc : 0 < ∫ y in Icc (Real.pi / 2) Real.pi, 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ)) := by
    have h1 : ∫ _ in Icc (Real.pi / 2) Real.pi, 2 / Real.pi ^ (1 + (3 / 2 : ℝ)) ≤
        ∫ y in Icc (Real.pi / 2) Real.pi, 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ)) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (denom32K_integrable.mono_set hsub) measurableSet_Icc hlow
    have h2 : ∫ _ in Icc (Real.pi / 2) Real.pi, 2 / Real.pi ^ (1 + (3 / 2 : ℝ)) =
        (Real.pi / 2) * (2 / Real.pi ^ (1 + (3 / 2 : ℝ))) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [h2] at h1
    nlinarith
  linarith

lemma second_diff_boundK {f f' f'' : ℝ → ℝ} {a b M2 x y : ℝ}
    (hf1 : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hf2 : ∀ z ∈ Icc a b, HasDerivAt f' (f'' z) z)
    (hM2 : ∀ z ∈ Icc a b, |f'' z| ≤ M2)
    (hy : 0 < y) (hlo : a ≤ x - y) (hhi : x + y ≤ b) :
    |2 * f x - f (x + y) - f (x - y)| ≤ 2 * M2 * y ^ 2 := by
  have h1 : ∃ c1 ∈ Ioo x (x + y), deriv f c1 = (f (x + y) - f x) / ((x + y) - x) := by
    refine exists_deriv_eq_slope f (by linarith) ?_ ?_
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).continuousAt.continuousWithinAt
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).differentiableAt.differentiableWithinAt
  have h2 : ∃ c2 ∈ Ioo (x - y) x, deriv f c2 = (f x - f (x - y)) / (x - (x - y)) := by
    refine exists_deriv_eq_slope f (by linarith) ?_ ?_
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).continuousAt.continuousWithinAt
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).differentiableAt.differentiableWithinAt
  rcases h1 with ⟨c1, hc1, hslope1⟩
  rcases h2 with ⟨c2, hc2, hslope2⟩
  have hc1_mem : c1 ∈ Icc a b := ⟨by linarith [hc1.1], by linarith [hc1.2]⟩
  have hc2_mem : c2 ∈ Icc a b := ⟨by linarith [hc2.1], by linarith [hc2.2]⟩
  rw [(hf1 c1 hc1_mem).deriv] at hslope1
  rw [(hf1 c2 hc2_mem).deriv] at hslope2
  have hlt : c2 < c1 := lt_trans hc2.2 hc1.1
  have h3 : ∃ c3 ∈ Ioo c2 c1, deriv f' c3 = (f' c1 - f' c2) / (c1 - c2) := by
    refine exists_deriv_eq_slope f' hlt ?_ ?_
    · exact fun z hz => (hf2 z ⟨by linarith [hz.1, hc2.1], by linarith [hz.2, hc1.2]⟩).continuousAt.continuousWithinAt
    · exact fun z hz => (hf2 z ⟨by linarith [hz.1, hc2.1], by linarith [hz.2, hc1.2]⟩).differentiableAt.differentiableWithinAt
  rcases h3 with ⟨c3, hc3, hslope3⟩
  have hc3_mem : c3 ∈ Icc a b := ⟨by linarith [hc3.1, hc2.1], by linarith [hc3.2, hc1.2]⟩
  rw [(hf2 c3 hc3_mem).deriv] at hslope3
  have hdiff_eq : 2 * f x - f (x + y) - f (x - y) = -y * (f' c1 - f' c2) := by
    have h1' : f (x + y) - f x = y * f' c1 := by rw [hslope1]; field_simp [hy.ne']; ring
    have h2' : f x - f (x - y) = y * f' c2 := by rw [hslope2]; field_simp [hy.ne']; ring
    linarith
  have hd_eq : f' c1 - f' c2 = (c1 - c2) * f'' c3 := by
    rw [hslope3]; field_simp [(sub_pos.mpr hlt).ne']
  rw [hdiff_eq, hd_eq, abs_mul, abs_neg, abs_of_pos hy, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  have hc12 : c1 - c2 ≤ 2 * y := by linarith [hc1.2, hc2.1]
  have hM := hM2 c3 hc3_mem
  have hpos12 : 0 ≤ c1 - c2 := by linarith
  calc y * ((c1 - c2) * |f'' c3|)
      ≤ y * ((2 * y) * M2) := by gcongr
    _ = 2 * M2 * y ^ 2 := by ring

lemma integral_one_sub_cos_mul_scale (a : ℝ) :
    ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos (a * y)) / y ^ (1 + (3 / 2 : ℝ)) =
      |a| ^ (3 / 2 : ℝ) * denom32K := by
  by_cases ha : a = 0
  · subst ha; simp
  have habs : 0 < |a| := abs_pos.mpr ha
  have hcos_eq : ∀ y : ℝ, Real.cos (a * y) = Real.cos (|a| * y) := by
    intro y
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have hrew : (∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos (a * y)) / y ^ (1 + (3 / 2 : ℝ))) =
      ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos (|a| * y)) / y ^ (1 + (3 / 2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [hcos_eq]
  rw [hrew]
  have hchg := integral_comp_mul_left_Ioi
    (fun u : ℝ => 2 * (1 - Real.cos u) / u ^ (1 + (3 / 2 : ℝ))) 0 habs
  rw [mul_zero, smul_eq_mul] at hchg
  have hrew2 : ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos (|a| * y)) / y ^ (1 + (3 / 2 : ℝ)) =
      |a| ^ (5 / 2 : ℝ) * ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos (|a| * y)) / (|a| * y) ^ (1 + (3 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := hy
    rw [Real.mul_rpow habs.le hy0.le]
    have h52 : (1 : ℝ) + 3 / 2 = 5 / 2 := by norm_num
    rw [h52]
    have hpos : 0 < |a| ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos habs _
    field_simp [hpos.ne']
  rw [hrew2, hchg, ← mul_assoc]
  unfold denom32K
  congr 1
  rw [← Real.rpow_neg_one |a|, ← Real.rpow_add habs]; norm_num

lemma K_heat_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => K s x) t + fractionalLaplacian (3 / 2) (K t) x = 0 := by
  have hd_eq : deriv (fun s => K s x) t =
      ∫ ξ : ℝ, -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
        Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) :=
    (hasDerivAt_K_t ht x).deriv
  have hcos_id : ∀ y ξ : ℝ,
      2 * Real.cos (2 * Real.pi * x * ξ) - Real.cos (2 * Real.pi * (x + y) * ξ) -
        Real.cos (2 * Real.pi * (x - y) * ξ) =
      2 * (1 - Real.cos (2 * Real.pi * y * ξ)) * Real.cos (2 * Real.pi * x * ξ) := by
    intro y ξ
    have h1 : 2 * Real.pi * (x + y) * ξ = 2 * Real.pi * x * ξ + 2 * Real.pi * y * ξ := by ring
    have h2 : 2 * Real.pi * (x - y) * ξ = 2 * Real.pi * x * ξ - 2 * Real.pi * y * ξ := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hK_int_fn : ∀ w : ℝ, Integrable (fun ξ : ℝ => Real.cos (2 * Real.pi * w * ξ) *
      Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume := by
    intro w
    refine (integrable_abs_rpow_mul_exp_neg_rpow32 (r := 0) le_rfl ht).mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ => Or.inr (by norm_num))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hdiff_eq : ∀ y > 0,
      (2 * K t x - K t (x + y) - K t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) =
      ∫ ξ : ℝ, (2 * (1 - Real.cos (2 * Real.pi * y * ξ)) / y ^ (1 + (3 / 2 : ℝ))) *
        (Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
    intro y _
    dsimp only [K]
    have hsub1 : Integrable (fun ξ : ℝ =>
        2 * (Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) -
        Real.cos (2 * Real.pi * (x + y) * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) volume :=
      ((hK_int_fn x).const_mul 2).sub (hK_int_fn (x + y))
    rw [← integral_const_mul, ← integral_sub ((hK_int_fn x).const_mul 2) (hK_int_fn (x + y)),
      ← integral_sub hsub1 (hK_int_fn (x - y)), ← integral_div]
    congr 1; ext ξ
    have h1 := hcos_id y ξ
    calc (2 * (Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) -
            Real.cos (2 * Real.pi * (x + y) * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) -
            Real.cos (2 * Real.pi * (x - y) * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) /
            y ^ (1 + (3 / 2 : ℝ))
        = (2 * Real.cos (2 * Real.pi * x * ξ) - Real.cos (2 * Real.pi * (x + y) * ξ) -
            Real.cos (2 * Real.pi * (x - y) * ξ)) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) /
            y ^ (1 + (3 / 2 : ℝ)) := by ring
      _ = (2 * (1 - Real.cos (2 * Real.pi * y * ξ)) * Real.cos (2 * Real.pi * x * ξ)) *
            Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) / y ^ (1 + (3 / 2 : ℝ)) := by rw [h1]
      _ = 2 * (1 - Real.cos (2 * Real.pi * y * ξ)) / y ^ (1 + (3 / 2 : ℝ)) *
            (Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by ring
  let F : ℝ × ℝ → ℝ := fun p =>
    (2 * (1 - Real.cos (2 * Real.pi * p.1 * p.2)) / p.1 ^ (1 + (3 / 2 : ℝ))) *
      (Real.cos (2 * Real.pi * x * p.2) * Real.exp (-t * |2 * Real.pi * p.2| ^ (3 / 2 : ℝ)))
  have hF_meas : Measurable F := by
    have h1 : Measurable fun p : ℝ × ℝ => 2 * (1 - Real.cos (2 * Real.pi * p.1 * p.2)) :=
      measurable_const.mul (measurable_const.sub (Real.continuous_cos.measurable.comp
        ((measurable_const.mul measurable_fst).mul measurable_snd)))
    have h2 : Measurable fun p : ℝ × ℝ => p.1 ^ (1 + (3 / 2 : ℝ)) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).measurable.comp measurable_fst
    have h3 : Measurable fun p : ℝ × ℝ => Real.cos (2 * Real.pi * x * p.2) *
        Real.exp (-t * |2 * Real.pi * p.2| ^ (3 / 2 : ℝ)) :=
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (((continuous_const.mul continuous_id).abs.rpow_const fun _ => Or.inr (by norm_num)).measurable.comp measurable_snd)))
    exact (h1.div h2).mul h3
  have hF_prod : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards with ξ
      have hslice_int : IntegrableOn (fun y : ℝ => 2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ)))
          (Ioi 0) volume := by
        by_cases hξ : ξ = 0
        · subst hξ; simp
        have ha : 0 < |2 * Real.pi * ξ| := abs_pos.mpr (mul_ne_zero (by positivity) hξ)
        have hcomp : IntegrableOn (fun y : ℝ => 2 * (1 - Real.cos (|2 * Real.pi * ξ| * y)) / (|2 * Real.pi * ξ| * y) ^ (1 + (3 / 2 : ℝ)))
            (Ioi 0) volume := by
          have hind : Integrable ((Ioi (0 : ℝ)).indicator (fun u => 2 * (1 - Real.cos u) / u ^ (1 + (3 / 2 : ℝ)))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr denom32K_integrable
          have hcomp0 := (hind.comp_mul_left' ha.ne').integrableOn (s := Ioi (0 : ℝ))
          refine hcomp0.congr_fun ?_ measurableSet_Ioi
          intro y hy
          have hay : |2 * Real.pi * ξ| * y ∈ Ioi (0 : ℝ) := mul_pos ha hy
          exact Set.indicator_of_mem hay _
        have hcm : IntegrableOn (fun y : ℝ => |2 * Real.pi * ξ| ^ (1 + (3 / 2 : ℝ)) *
            (2 * (1 - Real.cos (|2 * Real.pi * ξ| * y)) / (|2 * Real.pi * ξ| * y) ^ (1 + (3 / 2 : ℝ))))
            (Ioi 0) volume := hcomp.const_mul _
        refine hcm.congr_fun ?_ measurableSet_Ioi
        intro y hy
        dsimp only
        have hy0 : 0 < y := hy
        have hcos : Real.cos (2 * Real.pi * ξ * y) = Real.cos (|2 * Real.pi * ξ| * y) := by
          rcases le_or_gt 0 (2 * Real.pi * ξ) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, neg_mul, Real.cos_neg]
        rw [hcos, Real.mul_rpow ha.le hy0.le]
        have hpos : 0 < |2 * Real.pi * ξ| ^ (1 + (3 / 2 : ℝ)) := Real.rpow_pos_of_pos ha _
        field_simp [hpos.ne']
      refine (hslice_int.mul_const (Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))).mono'
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      dsimp only [F]
      have hfrac_nn : 0 ≤ 2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ)) :=
        div_nonneg (mul_nonneg (by norm_num) (one_sub_cos_nonnegK _)) (Real.rpow_nonneg hy0.le _)
      have hcomm : 2 * Real.pi * y * ξ = 2 * Real.pi * ξ * y := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hcomm, abs_of_nonneg hfrac_nn]
      calc 2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ)) *
            (|Real.cos (2 * Real.pi * x * ξ)| * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
          ≤ 2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ)) *
            (1 * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
              gcongr; exact Real.abs_cos_le_one _
        _ = 2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ)) *
            Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by rw [one_mul]
    · have hdom : Integrable (fun ξ : ℝ => (denom32K * c32) * (|ξ| ^ (3 / 2 : ℝ) *
          Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))) volume :=
        (integrable_abs_rpow_mul_exp_neg_rpow32 (by norm_num) ht).const_mul _
      have hF_swap_meas : Measurable (fun p : ℝ × ℝ => ‖F (p.2, p.1)‖) :=
        (hF_meas.comp (measurable_snd.prodMk measurable_fst)).norm
      have hmeas_int : AEStronglyMeasurable (fun ξ : ℝ => ∫ y in Ioi (0 : ℝ), ‖F (y, ξ)‖) volume :=
        hF_swap_meas.aestronglyMeasurable.integral_prod_right'
      refine hdom.mono' hmeas_int ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)]
      have hrew : (fun y : ℝ => ‖F (y, ξ)‖) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun y : ℝ => (2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ))) *
            (|Real.cos (2 * Real.pi * x * ξ)| * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        dsimp only [F]
        have hcomm : 2 * Real.pi * y * ξ = 2 * Real.pi * ξ * y := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (one_sub_cos_nonnegK _)) (Real.rpow_nonneg hy.le _)),
          hcomm]
      rw [integral_congr_ae hrew,
        integral_mul_const, integral_one_sub_cos_mul_scale (2 * Real.pi * ξ)]
      have hmul : |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) = c32 * |ξ| ^ (3 / 2 : ℝ) := by
        unfold c32
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.mul_rpow (by positivity) (abs_nonneg _)]
      have hcos : |Real.cos (2 * Real.pi * x * ξ)| ≤ 1 := Real.abs_cos_le_one _
      have hd_nn : 0 ≤ denom32K := denom32K_pos.le
      calc |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * denom32K *
            (|Real.cos (2 * Real.pi * x * ξ)| * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))
          ≤ |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * denom32K *
            (1 * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by gcongr
        _ = (denom32K * c32) * (|ξ| ^ (3 / 2 : ℝ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
            rw [hmul]; ring
  have hnum : ∫ y in Ioi (0 : ℝ), (2 * K t x - K t (x + y) - K t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) =
      denom32K * ∫ ξ : ℝ, |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
        Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hdiff_eq]
    change ∫ y in Ioi (0 : ℝ), ∫ ξ : ℝ, F (y, ξ) = _
    rw [integral_integral_swap hF_prod]
    rw [← integral_const_mul]
    congr 1; ext ξ
    dsimp only [F]
    have hcomm : (fun y : ℝ => 2 * (1 - Real.cos (2 * Real.pi * y * ξ)) / y ^ (1 + (3 / 2 : ℝ)) *
        (Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ)))) =
        fun y : ℝ => (2 * (1 - Real.cos (2 * Real.pi * ξ * y)) / y ^ (1 + (3 / 2 : ℝ))) *
          (Real.cos (2 * Real.pi * x * ξ) * Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
      ext y; congr 3; ring
    rw [hcomm, integral_mul_const, integral_one_sub_cos_mul_scale (2 * Real.pi * ξ)]
    ring
  unfold fractionalLaplacian
  change deriv (fun s => K s x) t +
    (∫ y in Ioi (0 : ℝ), (2 * K t x - K t (x + y) - K t (x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K = 0
  rw [hnum, mul_div_cancel_left₀ _ denom32K_pos.ne', hd_eq]
  have hneg : (∫ ξ : ℝ, -|2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
      Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) =
      -(∫ ξ : ℝ, |2 * Real.pi * ξ| ^ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x * ξ) *
        Real.exp (-t * |2 * Real.pi * ξ| ^ (3 / 2 : ℝ))) := by
    rw [← integral_neg]; congr 1; ext ξ; ring
  rw [hneg]; ring

lemma inv_one_add_sq_le_three_mul {y ξ : ℝ} (h : |ξ - y| ≤ 1) :
    (1 + ξ ^ 2)⁻¹ ≤ 3 * (1 + y ^ 2)⁻¹ := by
  have hd2 : (ξ - y) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (ξ - y)]
  have hle : 1 + y ^ 2 ≤ 3 * (1 + ξ ^ 2) := by
    have hkey : 3 * (1 + ξ ^ 2) - (1 + y ^ 2) =
        2 * (1 - (ξ - y) ^ 2) + (ξ + (ξ - y)) ^ 2 + ξ ^ 2 := by ring
    nlinarith [sq_nonneg (ξ + (ξ - y)), sq_nonneg ξ]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma fracLap_selfAdjoint_decay_C2b {φ φ' φ'' g g' g'' : ℝ → ℝ} {C M0 M2 : ℝ}
    (hC : 0 ≤ C)
    (hφ1 : ∀ y, HasDerivAt φ (φ' y) y)
    (hφ2 : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hφ_dec : ∀ y, |φ y| ≤ C / (1 + y ^ 2))
    (hφ''_dec : ∀ y, |φ'' y| ≤ C / (1 + y ^ 2))
    (hg1 : ∀ y, HasDerivAt g (g' y) y)
    (hg2 : ∀ y, HasDerivAt g' (g'' y) y)
    (hg_bd : ∀ y, |g y| ≤ M0)
    (hg''_bd : ∀ y, |g'' y| ≤ M2) :
    ∫ y, fractionalLaplacian (3 / 2) φ y * g y = ∫ y, φ y * fractionalLaplacian (3 / 2) g y := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ1 y).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg1 y).continuousAt
  have hφ_int : Integrable φ volume := integrable_of_decay hφ_cont ⟨C, hC, hφ_dec⟩
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext w; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hw; by_cases h : w ≤ 1; exact Or.inl ⟨hw, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hw, _⟩ | hw); exact hw; linarith
  have hint_half : IntegrableOn (fun w : ℝ => w ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_52 : IntegrableOn (fun w : ℝ => w ^ (-(5 / 2 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) (by norm_num)
  let F1 : ℝ × ℝ → ℝ := fun p =>
    ((2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ))) * g p.1
  have hF1_meas : Measurable F1 := by
    have hm1 : Measurable fun p : ℝ × ℝ => 2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2) :=
      ((measurable_const.mul (hφ_cont.measurable.comp measurable_fst)).sub
        (hφ_cont.measurable.comp (measurable_fst.add measurable_snd))).sub
        (hφ_cont.measurable.comp (measurable_fst.sub measurable_snd))
    have hm2 : Measurable fun p : ℝ × ℝ => p.2 ^ (1 + (3 / 2 : ℝ)) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).measurable.comp measurable_snd
    exact (hm1.div hm2).mul (hg_cont.measurable.comp measurable_fst)
  have hF1_prod : Integrable F1 (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF1_meas.aestronglyMeasurable]
    have hslice1 : ∀ w > 0, Integrable (fun y => F1 (y, w)) volume := by
      intro w hw
      have hdom : Integrable (fun y => (M0 * w ^ (-(5 / 2 : ℝ))) * (2 * |φ y| + |φ (y + w)| + |φ (y - w)|)) volume :=
        (((hφ_int.abs.const_mul 2).add (hφ_int.abs.comp_add_right w)).add
          (hφ_int.abs.comp_sub_right w)).const_mul _
      refine hdom.mono' (hF1_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards with y
      dsimp only [F1]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw _),
        div_eq_mul_inv, ← Real.rpow_neg hw.le]
      have h52 : -(1 + (3 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
      rw [h52]
      have htri : |2 * φ y - φ (y + w) - φ (y - w)| ≤ 2 * |φ y| + |φ (y + w)| + |φ (y - w)| := by
        calc |2 * φ y - φ (y + w) - φ (y - w)|
            ≤ |2 * φ y - φ (y + w)| + |φ (y - w)| := abs_sub _ _
          _ ≤ (|2 * φ y| + |φ (y + w)|) + |φ (y - w)| := by gcongr; exact abs_sub _ _
          _ = 2 * |φ y| + |φ (y + w)| + |φ (y - w)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have hgy := hg_bd y
      have hw_nn : 0 ≤ w ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hw.le _
      calc |2 * φ y - φ (y + w) - φ (y - w)| * w ^ (-(5 / 2 : ℝ)) * |g y|
          ≤ (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) * w ^ (-(5 / 2 : ℝ)) * M0 := by gcongr
        _ = M0 * w ^ (-(5 / 2 : ℝ)) * (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) := by ring
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact hslice1 w hw
    · have hF1_swap : Measurable (fun p : ℝ × ℝ => ‖F1 (p.2, p.1)‖) :=
        (hF1_meas.comp (measurable_snd.prodMk measurable_fst)).norm
      have hmeas_out : AEStronglyMeasurable (fun w => ∫ y, ‖F1 (y, w)‖) (volume.restrict (Ioi (0 : ℝ))) :=
        hF1_swap.aestronglyMeasurable.integral_prod_right'
      change IntegrableOn (fun w => ∫ y, ‖F1 (y, w)‖) (Ioi 0) volume
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · let C1 : ℝ := (6 * C * M0 * ∫ y : ℝ, (1 + y ^ 2)⁻¹)
        refine (hint_half.const_mul C1).mono' (hmeas_out.mono_set fun w hw => hw.1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hpt : ∀ y, ‖F1 (y, w)‖ ≤ (6 * C * M0 * w ^ (-(1 / 2 : ℝ))) * (1 + y ^ 2)⁻¹ := by
          intro y
          dsimp only [F1]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw.1 _)]
          have hM2_loc : ∀ z ∈ Icc (y - 1) (y + 1), |φ'' z| ≤ 3 * C * (1 + y ^ 2)⁻¹ := by
            intro z hz
            have hzy : |z - y| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
            calc |φ'' z| ≤ C / (1 + z ^ 2) := hφ''_dec z
              _ = C * (1 + z ^ 2)⁻¹ := div_eq_mul_inv _ _
              _ ≤ C * (3 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_one_add_sq_le_three_mul hzy) hC
              _ = 3 * C * (1 + y ^ 2)⁻¹ := by ring
          have hsd := second_diff_boundK (a := y - 1) (b := y + 1) (x := y)
            (fun z _ => hφ1 z) (fun z _ => hφ2 z) hM2_loc hw.1 (by linarith [hw.2]) (by linarith [hw.2])
          have hgy := hg_bd y
          have hpow : w ^ 2 / w ^ (1 + (3 / 2 : ℝ)) = w ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast w 2, ← Real.rpow_sub hw.1]; norm_num
          have hw_pow_nn : 0 ≤ w ^ (1 + (3 / 2 : ℝ)) := Real.rpow_nonneg hw.1.le _
          have hnum_nn : 0 ≤ 2 * (3 * C * (1 + y ^ 2)⁻¹) * w ^ 2 / w ^ (1 + (3 / 2 : ℝ)) := by positivity
          calc |2 * φ y - φ (y + w) - φ (y - w)| / w ^ (1 + (3 / 2 : ℝ)) * |g y|
              ≤ (2 * (3 * C * (1 + y ^ 2)⁻¹) * w ^ 2) / w ^ (1 + (3 / 2 : ℝ)) * M0 := by
                gcongr
            _ = (6 * C * M0 * (w ^ 2 / w ^ (1 + (3 / 2 : ℝ)))) * (1 + y ^ 2)⁻¹ := by ring
            _ = (6 * C * M0 * w ^ (-(1 / 2 : ℝ))) * (1 + y ^ 2)⁻¹ := by rw [hpow]
        calc ∫ y, ‖F1 (y, w)‖
            ≤ ∫ y, (6 * C * M0 * w ^ (-(1 / 2 : ℝ))) * (1 + y ^ 2)⁻¹ :=
              integral_mono (hslice1 w hw.1).norm (integrable_inv_one_add_sq.const_mul _) hpt
          _ = (6 * C * M0 * w ^ (-(1 / 2 : ℝ))) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := integral_const_mul _ _
          _ = C1 * w ^ (-(1 / 2 : ℝ)) := by dsimp [C1]; ring
      · let C2 : ℝ := 4 * M0 * ∫ y : ℝ, |φ y|
        refine (hint_52.const_mul C2).mono' (hmeas_out.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        have hw0 : 0 < w := lt_trans zero_lt_one hw
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hdom_y : Integrable (fun y => (M0 * w ^ (-(5 / 2 : ℝ))) * (2 * |φ y| + |φ (y + w)| + |φ (y - w)|)) volume :=
          (((hφ_int.abs.const_mul 2).add (hφ_int.abs.comp_add_right w)).add
            (hφ_int.abs.comp_sub_right w)).const_mul _
        have hpt : ∀ y, ‖F1 (y, w)‖ ≤ (M0 * w ^ (-(5 / 2 : ℝ))) * (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) := by
          intro y
          dsimp only [F1]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw0 _),
            div_eq_mul_inv, ← Real.rpow_neg hw0.le]
          have h52 : -(1 + (3 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
          rw [h52]
          have htri : |2 * φ y - φ (y + w) - φ (y - w)| ≤ 2 * |φ y| + |φ (y + w)| + |φ (y - w)| := by
            calc |2 * φ y - φ (y + w) - φ (y - w)|
                ≤ |2 * φ y - φ (y + w)| + |φ (y - w)| := abs_sub _ _
              _ ≤ (|2 * φ y| + |φ (y + w)|) + |φ (y - w)| := by gcongr; exact abs_sub _ _
              _ = 2 * |φ y| + |φ (y + w)| + |φ (y - w)| := by rw [abs_mul, abs_of_pos (by norm_num)]
          have hgy := hg_bd y
          have hw_nn : 0 ≤ w ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hw0.le _
          calc |2 * φ y - φ (y + w) - φ (y - w)| * w ^ (-(5 / 2 : ℝ)) * |g y|
              ≤ (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) * w ^ (-(5 / 2 : ℝ)) * M0 := by gcongr
            _ = M0 * w ^ (-(5 / 2 : ℝ)) * (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) := by ring
        have hadd1 : Integrable (fun y => 2 * |φ y| + |φ (y + w)|) volume :=
          (hφ_int.abs.const_mul 2).add (hφ_int.abs.comp_add_right w)
        calc ∫ y, ‖F1 (y, w)‖
            ≤ ∫ y, (M0 * w ^ (-(5 / 2 : ℝ))) * (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) :=
              integral_mono (hslice1 w hw0).norm hdom_y hpt
          _ = (M0 * w ^ (-(5 / 2 : ℝ))) * ∫ y, (2 * |φ y| + |φ (y + w)| + |φ (y - w)|) := integral_const_mul _ _
          _ = (M0 * w ^ (-(5 / 2 : ℝ))) * (4 * ∫ y, |φ y|) := by
              congr 1
              rw [integral_add hadd1 (hφ_int.abs.comp_sub_right w),
                integral_add (hφ_int.abs.const_mul 2) (hφ_int.abs.comp_add_right w),
                integral_const_mul,
                integral_add_right_eq_self (fun y => |φ y|) w,
                integral_sub_right_eq_self (fun y => |φ y|) w]
              ring
          _ = C2 * w ^ (-(5 / 2 : ℝ)) := by dsimp [C2]; ring
  let F2 : ℝ × ℝ → ℝ := fun p =>
    φ p.1 * ((2 * g p.1 - g (p.1 + p.2) - g (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ)))
  have hF2_meas : Measurable F2 := by
    have hm1 : Measurable fun p : ℝ × ℝ => 2 * g p.1 - g (p.1 + p.2) - g (p.1 - p.2) :=
      ((measurable_const.mul (hg_cont.measurable.comp measurable_fst)).sub
        (hg_cont.measurable.comp (measurable_fst.add measurable_snd))).sub
        (hg_cont.measurable.comp (measurable_fst.sub measurable_snd))
    have hm2 : Measurable fun p : ℝ × ℝ => p.2 ^ (1 + (3 / 2 : ℝ)) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).measurable.comp measurable_snd
    exact (hφ_cont.measurable.comp measurable_fst).mul (hm1.div hm2)
  have hF2_prod : Integrable F2 (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF2_meas.aestronglyMeasurable]
    have hslice2 : ∀ w > 0, Integrable (fun y => F2 (y, w)) volume := by
      intro w hw
      refine (hφ_int.abs.const_mul (4 * M0 * w ^ (-(5 / 2 : ℝ)))).mono'
        (hF2_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards with y
      dsimp only [F2]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw _),
        div_eq_mul_inv, ← Real.rpow_neg hw.le]
      have h52 : -(1 + (3 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
      rw [h52]
      have htri : |2 * g y - g (y + w) - g (y - w)| ≤ 4 * M0 := by
        calc |2 * g y - g (y + w) - g (y - w)|
            ≤ |2 * g y - g (y + w)| + |g (y - w)| := abs_sub _ _
          _ ≤ (|2 * g y| + |g (y + w)|) + |g (y - w)| := by gcongr; exact abs_sub _ _
          _ = 2 * |g y| + |g (y + w)| + |g (y - w)| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * M0 + M0 + M0 := by linarith [hg_bd y, hg_bd (y + w), hg_bd (y - w)]
          _ = 4 * M0 := by ring
      have hw_nn : 0 ≤ w ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hw.le _
      calc |φ y| * (|2 * g y - g (y + w) - g (y - w)| * w ^ (-(5 / 2 : ℝ)))
          ≤ |φ y| * (4 * M0 * w ^ (-(5 / 2 : ℝ))) := by gcongr
        _ = 4 * M0 * w ^ (-(5 / 2 : ℝ)) * |φ y| := by ring
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact hslice2 w hw
    · have hF2_swap : Measurable (fun p : ℝ × ℝ => ‖F2 (p.2, p.1)‖) :=
        (hF2_meas.comp (measurable_snd.prodMk measurable_fst)).norm
      have hmeas_out : AEStronglyMeasurable (fun w => ∫ y, ‖F2 (y, w)‖) (volume.restrict (Ioi (0 : ℝ))) :=
        hF2_swap.aestronglyMeasurable.integral_prod_right'
      change IntegrableOn (fun w => ∫ y, ‖F2 (y, w)‖) (Ioi 0) volume
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · let C3 : ℝ := 2 * M2 * ∫ y, |φ y|
        refine (hint_half.const_mul C3).mono' (hmeas_out.mono_set fun w hw => hw.1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hpt : ∀ y, ‖F2 (y, w)‖ ≤ (2 * M2 * w ^ (-(1 / 2 : ℝ))) * |φ y| := by
          intro y
          dsimp only [F2]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw.1 _)]
          have hsd := second_diff_boundK (a := y - 1) (b := y + 1) (x := y)
            (fun z _ => hg1 z) (fun z _ => hg2 z) (fun z _ => hg''_bd z) hw.1 (by linarith [hw.2]) (by linarith [hw.2])
          have hpow : w ^ 2 / w ^ (1 + (3 / 2 : ℝ)) = w ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast w 2, ← Real.rpow_sub hw.1]; norm_num
          have hw_pow_nn : 0 ≤ w ^ (1 + (3 / 2 : ℝ)) := Real.rpow_nonneg hw.1.le _
          calc |φ y| * (|2 * g y - g (y + w) - g (y - w)| / w ^ (1 + (3 / 2 : ℝ)))
              ≤ |φ y| * ((2 * M2 * w ^ 2) / w ^ (1 + (3 / 2 : ℝ))) := by gcongr
            _ = (2 * M2 * (w ^ 2 / w ^ (1 + (3 / 2 : ℝ)))) * |φ y| := by ring
            _ = (2 * M2 * w ^ (-(1 / 2 : ℝ))) * |φ y| := by rw [hpow]
        calc ∫ y, ‖F2 (y, w)‖
            ≤ ∫ y, (2 * M2 * w ^ (-(1 / 2 : ℝ))) * |φ y| :=
              integral_mono (hslice2 w hw.1).norm (hφ_int.abs.const_mul _) hpt
          _ = (2 * M2 * w ^ (-(1 / 2 : ℝ))) * ∫ y, |φ y| := integral_const_mul _ _
          _ = C3 * w ^ (-(1 / 2 : ℝ)) := by dsimp [C3]; ring
      · let C4 : ℝ := 4 * M0 * ∫ y, |φ y|
        refine (hint_52.const_mul C4).mono' (hmeas_out.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        have hw0 : 0 < w := lt_trans zero_lt_one hw
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hpt : ∀ y, ‖F2 (y, w)‖ ≤ (4 * M0 * w ^ (-(5 / 2 : ℝ))) * |φ y| := by
          intro y
          dsimp only [F2]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw0 _),
            div_eq_mul_inv, ← Real.rpow_neg hw0.le]
          have h52 : -(1 + (3 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
          rw [h52]
          have htri : |2 * g y - g (y + w) - g (y - w)| ≤ 4 * M0 := by
            calc |2 * g y - g (y + w) - g (y - w)|
                ≤ |2 * g y - g (y + w)| + |g (y - w)| := abs_sub _ _
              _ ≤ (|2 * g y| + |g (y + w)|) + |g (y - w)| := by gcongr; exact abs_sub _ _
              _ = 2 * |g y| + |g (y + w)| + |g (y - w)| := by rw [abs_mul, abs_of_pos (by norm_num)]
              _ ≤ 2 * M0 + M0 + M0 := by linarith [hg_bd y, hg_bd (y + w), hg_bd (y - w)]
              _ = 4 * M0 := by ring
          have hw_nn : 0 ≤ w ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hw0.le _
          calc |φ y| * (|2 * g y - g (y + w) - g (y - w)| * w ^ (-(5 / 2 : ℝ)))
              ≤ |φ y| * (4 * M0 * w ^ (-(5 / 2 : ℝ))) := by gcongr
            _ = (4 * M0 * w ^ (-(5 / 2 : ℝ))) * |φ y| := by ring
        calc ∫ y, ‖F2 (y, w)‖
            ≤ ∫ y, (4 * M0 * w ^ (-(5 / 2 : ℝ))) * |φ y| :=
              integral_mono (hslice2 w hw0).norm (hφ_int.abs.const_mul _) hpt
          _ = (4 * M0 * w ^ (-(5 / 2 : ℝ))) * ∫ y, |φ y| := integral_const_mul _ _
          _ = C4 * w ^ (-(5 / 2 : ℝ)) := by dsimp [C4]; ring
  have hslice_eq : ∀ w > 0, ∫ y, F1 (y, w) = ∫ y, F2 (y, w) := by
    intro w hw
    have hint_φg : Integrable (fun y => φ y * g y) volume := by
      refine (hφ_int.abs.const_mul M0).mono' (hφ_cont.mul hg_cont).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hg_bd y) (abs_nonneg _)
    have hint_p : Integrable (fun y => φ (y + w) * g y) volume := by
      refine ((hφ_int.abs.comp_add_right w).const_mul M0).mono'
        ((hφ_cont.comp (continuous_id.add continuous_const)).mul hg_cont).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hg_bd y) (abs_nonneg _)
    have hint_m : Integrable (fun y => φ (y - w) * g y) volume := by
      refine ((hφ_int.abs.comp_sub_right w).const_mul M0).mono'
        ((hφ_cont.comp (continuous_id.sub continuous_const)).mul hg_cont).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hg_bd y) (abs_nonneg _)
    have hint_gp : Integrable (fun y => φ y * g (y + w)) volume := by
      refine (hφ_int.abs.const_mul M0).mono'
        (hφ_cont.mul (hg_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _)
    have hint_gm : Integrable (fun y => φ y * g (y - w)) volume := by
      refine (hφ_int.abs.const_mul M0).mono'
        (hφ_cont.mul (hg_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _)
    have hshift1 : ∫ y, φ (y + w) * g y = ∫ y, φ y * g (y - w) := by
      have := integral_add_right_eq_self (μ := volume) (fun z => φ z * g (z - w)) w
      simpa [add_sub_cancel_right] using this
    have hshift2 : ∫ y, φ (y - w) * g y = ∫ y, φ y * g (y + w) := by
      have := integral_sub_right_eq_self (μ := volume) (fun z => φ z * g (z + w)) w
      simpa [sub_add_cancel] using this
    have hrew1 : (fun y => F1 (y, w)) =
        fun y => (2 * (φ y * g y) - φ (y + w) * g y - φ (y - w) * g y) / w ^ (1 + (3 / 2 : ℝ)) := by
      ext y; dsimp only [F1]; ring
    have hrew2 : (fun y => F2 (y, w)) =
        fun y => (2 * (φ y * g y) - φ y * g (y + w) - φ y * g (y - w)) / w ^ (1 + (3 / 2 : ℝ)) := by
      ext y; dsimp only [F2]; ring
    rw [hrew1, hrew2, integral_div, integral_div]
    congr 1
    have hsub1 : Integrable (fun y => 2 * (φ y * g y) - φ (y + w) * g y) volume :=
      (hint_φg.const_mul 2).sub hint_p
    have hsub2 : Integrable (fun y => 2 * (φ y * g y) - φ y * g (y + w)) volume :=
      (hint_φg.const_mul 2).sub hint_gp
    rw [integral_sub hsub1 hint_m, integral_sub (hint_φg.const_mul 2) hint_p,
      integral_sub hsub2 hint_gm, integral_sub (hint_φg.const_mul 2) hint_gp,
      hshift1, hshift2]
    ring
  unfold fractionalLaplacian
  change ∫ y, ((∫ w in Ioi (0 : ℝ), (2 * φ y - φ (y + w) - φ (y - w)) / w ^ (1 + (3 / 2 : ℝ))) / denom32K) * g y =
    ∫ y, φ y * ((∫ w in Ioi (0 : ℝ), (2 * g y - g (y + w) - g (y - w)) / w ^ (1 + (3 / 2 : ℝ))) / denom32K)
  have hlhs : ∫ y, ((∫ w in Ioi (0 : ℝ), (2 * φ y - φ (y + w) - φ (y - w)) / w ^ (1 + (3 / 2 : ℝ))) / denom32K) * g y =
      (∫ y, ∫ w in Ioi (0 : ℝ), F1 (y, w)) / denom32K := by
    rw [← integral_div]
    congr 1; ext y
    dsimp only [F1]
    rw [integral_mul_const]; ring
  have hrhs : ∫ y, φ y * ((∫ w in Ioi (0 : ℝ), (2 * g y - g (y + w) - g (y - w)) / w ^ (1 + (3 / 2 : ℝ))) / denom32K) =
      (∫ y, ∫ w in Ioi (0 : ℝ), F2 (y, w)) / denom32K := by
    rw [← integral_div]
    congr 1; ext y
    dsimp only [F2]
    rw [integral_const_mul]; ring
  rw [hlhs, hrhs]
  congr 1
  conv_lhs => rw [integral_integral_swap hF1_prod]
  conv_rhs => rw [integral_integral_swap hF2_prod]
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw => hslice_eq w hw

lemma fracLap_comp_sub_left (f : ℝ → ℝ) (x y : ℝ) :
    fractionalLaplacian (3 / 2) (fun z => f (x - z)) y = fractionalLaplacian (3 / 2) f (x - y) := by
  unfold fractionalLaplacian
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  dsimp only
  have h1 : x - (y + w) = (x - y) - w := by ring
  have h2 : x - (y - w) = (x - y) + w := by ring
  rw [h1, h2]; ring

lemma conv_K_change_var {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    ∫ z : ℝ, G z * f (x - t ^ (2 / 3 : ℝ) * z) = ∫ y : ℝ, K t y * f (x - y) := by
  have ha : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hchg := Measure.integral_comp_mul_left
    (fun y : ℝ => K t y * f (x - y)) (a := t ^ (2 / 3 : ℝ))
  have habs_inv : |(t ^ (2 / 3 : ℝ))⁻¹| = t ^ (-(2 / 3 : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr ha), ← Real.rpow_neg ht.le]
  rw [habs_inv, smul_eq_mul] at hchg
  have hrew : (fun z : ℝ => K t (t ^ (2 / 3 : ℝ) * z) * f (x - t ^ (2 / 3 : ℝ) * z)) =
      fun z : ℝ => t ^ (-(2 / 3 : ℝ)) * (G z * f (x - t ^ (2 / 3 : ℝ) * z)) := by
    ext z
    rw [K_scale ht]
    have hmul : t ^ (2 / 3 : ℝ) * z * t ^ (-(2 / 3 : ℝ)) = z := by
      have h1 : t ^ (2 / 3 : ℝ) * t ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add ht]; norm_num
      calc t ^ (2 / 3 : ℝ) * z * t ^ (-(2 / 3 : ℝ))
          = (t ^ (2 / 3 : ℝ) * t ^ (-(2 / 3 : ℝ))) * z := by ring
        _ = z := by rw [h1, one_mul]
    rw [hmul]; ring
  rw [hrew, integral_const_mul] at hchg
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos ht _).ne' hchg

lemma conv_K_hasDerivAt_t {f f' f'' : ℝ → ℝ} {M0 M2 : ℝ}
    (hf1 : ∀ z, HasDerivAt f (f' z) z)
    (hf2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hf_bd : ∀ z, |f z| ≤ M0)
    (hf''_bd : ∀ z, |f'' z| ≤ M2)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => ∫ z, G z * f (x - s ^ (2 / 3 : ℝ) * z))
      (-(∫ z, G z * fractionalLaplacian (3 / 2) f (x - t ^ (2 / 3 : ℝ) * z))) t := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf1 z).continuousAt
  let F : ℝ → ℝ → ℝ := fun s y => K s y * f (x - y)
  let F' : ℝ → ℝ → ℝ := fun s y => deriv (fun r => K r y) s * f (x - y)
  obtain ⟨CH, hCH, hHbd⟩ := H_decay
  have hrad : 0 < t / 2 := by linarith
  let c_lo : ℝ := (2 * t) ^ (-(2 / 3 : ℝ))
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos (by linarith) _
  let C_dom : ℝ := (t / 2) ^ (-(5 / 3 : ℝ)) * CH * M0
  let bound : ℝ → ℝ := fun y => C_dom * (1 + (c_lo * y) ^ 2)⁻¹
  have hbound_int : Integrable bound volume :=
    (integrable_inv_one_add_sq.comp_mul_left' hc_lo_pos.ne').const_mul C_dom
  have hF_int : Integrable (F t) volume := by
    refine ((integrable_K ht).abs.const_mul M0).mono'
      ((continuous_K ht).mul (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
    filter_upwards with y
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
    exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
  have hdK_eq : ∀ s > 0, ∀ y, deriv (fun r => K r y) s = s ^ (-(5 / 3 : ℝ)) * H (y * s ^ (-(2 / 3 : ℝ))) := by
    intro s hs y
    rw [(hasDerivAt_K_t hs y).deriv, deriv_K_t_scale hs y]
  have hderiv_K : HasDerivAt (fun s => ∫ y, K s y * f (x - y)) (∫ y, F' t y) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
      (Metric.ball_mem_nhds t hrad) ?_ hF_int ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hrad] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      exact ((continuous_K hs0).mul (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · have hcont_F' : Continuous (F' t) := by
        have heq : F' t = fun y => (t ^ (-(5 / 3 : ℝ)) * H (y * t ^ (-(2 / 3 : ℝ)))) * f (x - y) :=
          funext fun y => by dsimp only [F']; rw [hdK_eq t ht y]
        rw [heq]
        exact (continuous_const.mul (continuous_H.comp (continuous_id.mul continuous_const))).mul
          (hf_cont.comp (continuous_const.sub continuous_id))
      exact hcont_F'.aestronglyMeasurable
    · filter_upwards with y
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs_lo : t / 2 ≤ s := by linarith [hs.1]
      have hs_hi : s ≤ 2 * t := by linarith [hs.2]
      have hs0 : 0 < s := by linarith
      dsimp only [F', bound]
      rw [hdK_eq s hs0 y, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      have hpow53 : s ^ (-(5 / 3 : ℝ)) ≤ (t / 2) ^ (-(5 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hrad hs_lo (by norm_num)
      have hpow23 : c_lo ≤ s ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs0 hs_hi (by norm_num)
      have hsq : (c_lo * y) ^ 2 ≤ (y * s ^ (-(2 / 3 : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_comm (y ^ 2)]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_pos hc_lo_pos, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]; exact hpow23)) (sq_nonneg y)
      have hH_le : |H (y * s ^ (-(2 / 3 : ℝ)))| ≤ CH * (1 + (c_lo * y) ^ 2)⁻¹ := by
        calc |H (y * s ^ (-(2 / 3 : ℝ)))|
            ≤ CH / (1 + (y * s ^ (-(2 / 3 : ℝ))) ^ 2) := hHbd _
          _ ≤ CH / (1 + (c_lo * y) ^ 2) :=
              div_le_div_of_nonneg_left hCH (by positivity) (by linarith)
          _ = CH * (1 + (c_lo * y) ^ 2)⁻¹ := div_eq_mul_inv _ _
      have hfy := hf_bd (x - y)
      have hH_nn : 0 ≤ CH * (1 + (c_lo * y) ^ 2)⁻¹ := by positivity
      calc s ^ (-(5 / 3 : ℝ)) * |H (y * s ^ (-(2 / 3 : ℝ)))| * |f (x - y)|
          ≤ (t / 2) ^ (-(5 / 3 : ℝ)) * (CH * (1 + (c_lo * y) ^ 2)⁻¹) * M0 := by gcongr
        _ = C_dom * (1 + (c_lo * y) ^ 2)⁻¹ := by dsimp [C_dom]; ring
    · filter_upwards with y
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have h1 := hasDerivAt_K_t hs0 y
      exact (h1.congr_deriv h1.deriv.symm).mul_const (f (x - y))
  have hcongr_ev : (fun s => ∫ z, G z * f (x - s ^ (2 / 3 : ℝ) * z)) =ᶠ[𝓝 t]
      fun s => ∫ y, K s y * f (x - y) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact conv_K_change_var hs f x
  have hderiv1 : HasDerivAt (fun s => ∫ z, G z * f (x - s ^ (2 / 3 : ℝ) * z)) (∫ y, F' t y) t :=
    hderiv_K.congr_of_eventuallyEq hcongr_ev
  refine hderiv1.congr_deriv ?_
  have hheat : ∀ y, F' t y = -(fractionalLaplacian (3 / 2) (K t) y * f (x - y)) := by
    intro y; dsimp only [F']
    have hh : deriv (fun r => K r y) t = -fractionalLaplacian (3 / 2) (K t) y := by
      linarith [K_heat_eq ht y]
    rw [hh]; ring
  have h1 : ∫ y, F' t y = -(∫ y, fractionalLaplacian (3 / 2) (K t) y * f (x - y)) := by
    rw [show F' t = fun y => -(fractionalLaplacian (3 / 2) (K t) y * f (x - y)) from funext hheat,
      integral_neg]
  rw [h1]
  congr 1
  obtain ⟨CG, hCG, hGbd⟩ := G_decay
  obtain ⟨CG'', hCG'', hG''bd⟩ := G''_decay
  let αt : ℝ := t ^ (-(2 / 3 : ℝ))
  have hαt : 0 < αt := Real.rpow_pos_of_pos ht _
  let CK : ℝ := max (t ^ (-(2 / 3 : ℝ)) * CG * max 1 (αt⁻¹ ^ 2))
      (t ^ (-(2 : ℝ)) * CG'' * max 1 (αt⁻¹ ^ 2))
  have hCK_nn : 0 ≤ CK := le_trans (by positivity) (le_max_left _ _)
  have hden_scale : ∀ y : ℝ, (1 + (y * αt) ^ 2)⁻¹ ≤ max 1 (αt⁻¹ ^ 2) / (1 + y ^ 2) := by
    intro y
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm1 : 1 ≤ max 1 (αt⁻¹ ^ 2) := le_max_left _ _
    have hm2 : αt⁻¹ ^ 2 ≤ max 1 (αt⁻¹ ^ 2) := le_max_right _ _
    have hmul : αt⁻¹ ^ 2 * (y * αt) ^ 2 = y ^ 2 := by
      have : αt⁻¹ * αt = 1 := inv_mul_cancel₀ hαt.ne'
      calc αt⁻¹ ^ 2 * (y * αt) ^ 2 = y ^ 2 * (αt⁻¹ * αt) ^ 2 := by ring
        _ = y ^ 2 := by rw [this]; ring
    nlinarith [sq_nonneg (y * αt)]
  have hKt1 : ∀ y, HasDerivAt (K t) (t ^ (-(4 / 3 : ℝ)) * G' (y * αt)) y :=
    fun y => hasDerivAt_K_x ht y
  have hKt2 : ∀ y, HasDerivAt (fun w => t ^ (-(4 / 3 : ℝ)) * G' (w * αt))
      (t ^ (-(2 : ℝ)) * G'' (y * αt)) y := by
    intro y
    have h1 : HasDerivAt (fun w => w * αt) αt y := by simpa using (hasDerivAt_id y).mul_const αt
    have h2 := ((hasDerivAt_G' (y * αt)).comp y h1).const_mul (t ^ (-(4 / 3 : ℝ)))
    refine h2.congr_deriv ?_
    have hpow : t ^ (-(4 / 3 : ℝ)) * αt = t ^ (-(2 : ℝ)) := by
      dsimp only [αt]; rw [← Real.rpow_add ht]; norm_num
    rw [← hpow]; ring
  have hKt_dec : ∀ y, |K t y| ≤ CK / (1 + y ^ 2) := by
    intro y
    rw [K_scale ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    calc t ^ (-(2 / 3 : ℝ)) * |G (y * αt)|
        ≤ t ^ (-(2 / 3 : ℝ)) * (CG * (1 + (y * αt) ^ 2)⁻¹) := by
          gcongr; rw [← div_eq_mul_inv]; exact hGbd _
      _ ≤ t ^ (-(2 / 3 : ℝ)) * (CG * (max 1 (αt⁻¹ ^ 2) / (1 + y ^ 2))) := by
          gcongr; exact hden_scale y
      _ = (t ^ (-(2 / 3 : ℝ)) * CG * max 1 (αt⁻¹ ^ 2)) / (1 + y ^ 2) := by ring
      _ ≤ CK / (1 + y ^ 2) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hKt''_dec : ∀ y, |t ^ (-(2 : ℝ)) * G'' (y * αt)| ≤ CK / (1 + y ^ 2) := by
    intro y
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    calc t ^ (-(2 : ℝ)) * |G'' (y * αt)|
        ≤ t ^ (-(2 : ℝ)) * (CG'' * (1 + (y * αt) ^ 2)⁻¹) := by
          gcongr; rw [← div_eq_mul_inv]; exact hG''bd _
      _ ≤ t ^ (-(2 : ℝ)) * (CG'' * (max 1 (αt⁻¹ ^ 2) / (1 + y ^ 2))) := by
          gcongr; exact hden_scale y
      _ = (t ^ (-(2 : ℝ)) * CG'' * max 1 (αt⁻¹ ^ 2)) / (1 + y ^ 2) := by ring
      _ ≤ CK / (1 + y ^ 2) := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hg1 : ∀ y, HasDerivAt (fun w => f (x - w)) (-f' (x - y)) y := by
    intro y
    have h1 : HasDerivAt (fun w => x - w) (-1) y := (hasDerivAt_id y).const_sub x
    exact ((hf1 (x - y)).comp y h1).congr_deriv (by ring)
  have hg2 : ∀ y, HasDerivAt (fun w => -f' (x - w)) (f'' (x - y)) y := by
    intro y
    have h1 : HasDerivAt (fun w => x - w) (-1) y := (hasDerivAt_id y).const_sub x
    exact (((hf2 (x - y)).comp y h1).neg).congr_deriv (by ring)
  have hsa := fracLap_selfAdjoint_decay_C2b hCK_nn hKt1 hKt2 hKt_dec hKt''_dec
    hg1 hg2 (fun y => hf_bd (x - y)) (fun y => hf''_bd (x - y))
  rw [hsa]
  have hrew : (fun y => K t y * fractionalLaplacian (3 / 2) (fun z => f (x - z)) y) =
      fun y => K t y * fractionalLaplacian (3 / 2) f (x - y) :=
    funext fun y => by rw [fracLap_comp_sub_left]
  rw [hrew, ← conv_K_change_var ht (fractionalLaplacian (3 / 2) f) x]

end

end PartKernel

namespace PartLocal

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open OMA.S_arxiv_2610_42125 PartKernel

noncomputable section

def u0_loc (x : ℝ) : ℝ := 1 - 2 / (Real.exp (2 * x) + 1)

def CInfBounded (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv n f x| ≤ M

lemma CInfBounded.continuous_iteratedDeriv {f : ℝ → ℝ} (hf : CInfBounded f) (n : ℕ) :
    Continuous (iteratedDeriv n f) :=
  hf.1.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)

lemma CInfBounded.hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (hf : CInfBounded f) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.1.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) x).hasDerivAt

lemma CInfBounded_u0 : CInfBounded u0_loc := by
  let sig : ℝ → ℝ := fun x => (Real.exp (2 * x) + 1)⁻¹
  have hsig_pos : ∀ x : ℝ, 0 < sig x := fun x => inv_pos.mpr (by positivity)
  have hsig_lt1 : ∀ x : ℝ, sig x < 1 := fun x => by
    dsimp only [sig]
    rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos (2 * x)]
  have hsig_deriv : ∀ x : ℝ, HasDerivAt sig (-2 * sig x * (1 - sig x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (2 * y) + 1) (2 * Real.exp (2 * x)) x := by
      have ha : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have hb := (Real.hasDerivAt_exp (2 * x)).comp x ha
      simpa [mul_comm] using hb.add_const 1
    have hden : Real.exp (2 * x) + 1 ≠ 0 := by positivity
    have h2 := h1.inv hden
    refine h2.congr_deriv ?_
    dsimp only [sig]
    have h1' : 1 - (Real.exp (2 * x) + 1)⁻¹ = Real.exp (2 * x) * (Real.exp (2 * x) + 1)⁻¹ := by
      have hm : (Real.exp (2 * x) + 1) * (Real.exp (2 * x) + 1)⁻¹ = 1 := mul_inv_cancel₀ hden
      calc 1 - (Real.exp (2 * x) + 1)⁻¹
          = (Real.exp (2 * x) + 1) * (Real.exp (2 * x) + 1)⁻¹ - 1 * (Real.exp (2 * x) + 1)⁻¹ := by
            rw [hm, one_mul]
        _ = Real.exp (2 * x) * (Real.exp (2 * x) + 1)⁻¹ := by ring
    rw [h1', div_eq_mul_inv, sq, mul_inv]; ring
  have hu0_smooth : ContDiff ℝ (⊤ : ℕ∞) u0_loc := by
    unfold u0_loc
    refine contDiff_const.sub (contDiff_const.div ?_ fun x => by positivity)
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const
  have hpoly : ∀ n : ℕ, ∃ P : Polynomial ℝ, ∀ x : ℝ, iteratedDeriv n u0_loc x = P.eval (sig x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Polynomial.C 1 - Polynomial.C 2 * Polynomial.X, fun x => ?_⟩
      simp [u0_loc, sig, div_eq_mul_inv]
    | succ n ih =>
      rcases ih with ⟨P, hP⟩
      let Q : Polynomial ℝ := Polynomial.derivative P * (Polynomial.C (-2) * Polynomial.X * (1 - Polynomial.X))
      refine ⟨Q, fun x => ?_⟩
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n u0_loc = fun y => P.eval (sig y) := funext hP
      rw [heq]
      have hcomp : HasDerivAt (fun y => P.eval (sig y))
          (Polynomial.eval (sig x) (Polynomial.derivative P) * (-2 * sig x * (1 - sig x))) x :=
        (P.hasDerivAt (sig x)).comp x (hsig_deriv x)
      rw [hcomp.deriv]
      simp [Q]
  refine ⟨hu0_smooth, fun n => ?_⟩
  rcases hpoly n with ⟨P, hP⟩
  have hcont : Continuous (fun y : ℝ => |P.eval y|) :=
    continuous_abs.comp (continuous_iff_continuousAt.mpr fun y => (P.hasDerivAt y).continuousAt)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  rw [hP x]
  have hmem : sig x ∈ Icc (0 : ℝ) 1 := ⟨(hsig_pos x).le, (hsig_lt1 x).le⟩
  have h1 := hM (sig x) hmem
  rw [Real.norm_eq_abs, abs_abs] at h1
  exact le_trans h1 (le_max_left _ _)

abbrev BCF (τ : ℝ) := BoundedContinuousFunction (Icc (0 : ℝ) τ × ℝ) ℝ

def mkBCF {α : Type*} [TopologicalSpace α] (f : α → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ a, |f a| ≤ C) : BoundedContinuousFunction α ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) fun a b => by
    rw [Real.dist_eq]
    calc |f a - f b| ≤ |f a| + |f b| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC a) (hC b)
      _ = 2 * C := by ring

@[simp]
lemma mkBCF_apply {α : Type*} [TopologicalSpace α] (f : α → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ a, |f a| ≤ C) (a : α) : mkBCF f hf C hC a = f a := rfl

lemma norm_mkBCF_le {α : Type*} [TopologicalSpace α] {f : α → ℝ} {hf : Continuous f}
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ a, |f a| ≤ C) : ‖mkBCF f hf C hC‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC0).mpr fun a => by simpa [Real.norm_eq_abs] using hC a

def normG : ℝ := ∫ z, |G z|
def normG' : ℝ := ∫ z, |G' z|

lemma normG_pos : 0 < normG := by
  have h1 : (1 : ℝ) ≤ normG := by
    calc (1 : ℝ) = ∫ z, G z := integral_G.symm
      _ ≤ |∫ z, G z| := le_abs_self _
      _ ≤ ∫ z, |G z| := abs_integral_le_integral_abs
  linarith

lemma normG'_nonneg : 0 ≤ normG' := integral_nonneg fun _ => abs_nonneg _

def Cbilin (τ : ℝ) : ℝ := (3 / 2 : ℝ) * τ ^ (1 / 3 : ℝ) * normG'

lemma Cbilin_nonneg {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ Cbilin τ :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hτ _)) normG'_nonneg

lemma integrableOn_Ioo_rpow_neg_two_thirds :
    IntegrableOn (fun σ : ℝ => σ ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume := by
  have hIoc : IntegrableOn (fun σ : ℝ => σ ^ (-(2 / 3 : ℝ))) (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hIoc.mono_set Ioo_subset_Ioc_self

lemma integral_Ioo_rpow_neg_two_thirds :
    ∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) = 3 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num))]
  have h1 : -(2 / 3 : ℝ) + 1 = 1 / 3 := by norm_num
  rw [h1, Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

def linPropFun (f : ℝ → ℝ) (p : Icc (0 : ℝ) τ × ℝ) : ℝ :=
  ∫ z : ℝ, G z * f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)

lemma continuous_linPropFun {τ : ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) :
    Continuous (linPropFun (τ := τ) f) := by
  let F : (Icc (0 : ℝ) τ × ℝ) → ℝ → ℝ := fun p z => G z * f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)
  let bound : ℝ → ℝ := fun z => M * |G z|
  refine continuous_of_dominated (F := F) (bound := bound) ?_ ?_ (integrable_G.abs.const_mul M) ?_
  · intro p
    exact (continuous_G.mul (hf_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · intro p; filter_upwards with z
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
  · filter_upwards with z
    have hpow : Continuous (fun p : Icc (0 : ℝ) τ × ℝ => (p.1 : ℝ) ^ (2 / 3 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).rpow_const fun _ => Or.inr (by norm_num)
    exact continuous_const.mul (hf_cont.comp (continuous_snd.sub (hpow.mul continuous_const)))

lemma abs_linPropFun_le {τ : ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) (p : Icc (0 : ℝ) τ × ℝ) :
    |linPropFun (τ := τ) f p| ≤ normG * M := by
  have hint : Integrable (fun z => G z * f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) volume := by
    refine (integrable_G.abs.const_mul M).mono'
      (continuous_G.mul (hf_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
  calc |linPropFun f p|
      ≤ ∫ z, |G z * f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)| := abs_integral_le_integral_abs
    _ ≤ ∫ z, |G z| * M :=
        integral_mono hint.abs (integrable_G.abs.mul_const M) fun z => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
    _ = normG * M := integral_mul_const _ _

def linProp {τ : ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) : BCF τ :=
  mkBCF (linPropFun f) (continuous_linPropFun hf_cont hf_bd) (normG * M)
    (abs_linPropFun_le hf_cont hf_bd)

@[simp]
lemma linProp_apply {τ : ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) (p : Icc (0 : ℝ) τ × ℝ) :
    linProp hf_cont hf_bd p = ∫ z : ℝ, G z * f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) := rfl

lemma norm_linProp_le {τ : ℝ} {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) :
    ‖linProp (τ := τ) hf_cont hf_bd‖ ≤ normG * M :=
  norm_mkBCF_le (mul_nonneg normG_pos.le hM) (abs_linPropFun_le hf_cont hf_bd)

lemma linProp_zero {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) (x : ℝ) :
    linProp hf_cont hf_bd (⟨0, ⟨le_rfl, hτ⟩⟩, x) = f x := by
  simp [linProp_apply, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), integral_mul_const, integral_G]

def clampIcc {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) : Icc (0 : ℝ) τ :=
  ⟨max 0 (min τ s), ⟨le_max_left _ _, max_le hτ (min_le_left _ _)⟩⟩

lemma continuous_clampIcc {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (clampIcc hτ) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clampIcc_of_mem {τ : ℝ} (hτ : 0 ≤ τ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) :
    (clampIcc hτ s : ℝ) = s := by
  dsimp only [clampIcc]
  rw [min_eq_right hs.2, max_eq_right hs.1]

def duhamelInner {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) (σ : ℝ) : ℝ :=
  ∫ z : ℝ, G' z *
    (u (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
     v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z))

def duhamelBilinFun {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (p.1 : ℝ) ^ (1 / 3 : ℝ) *
    ∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ

lemma continuous_duhamelInner {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) :
    Continuous (fun q : (Icc (0 : ℝ) τ × ℝ) × ℝ => duhamelInner hτ u v q.1 q.2) := by
  let F : ((Icc (0 : ℝ) τ × ℝ) × ℝ) → ℝ → ℝ := fun q z =>
    G' z * (u (clampIcc hτ ((q.1.1 : ℝ) * (1 - q.2)), q.1.2 - ((q.1.1 : ℝ) * q.2) ^ (2 / 3 : ℝ) * z) *
            v (clampIcc hτ ((q.1.1 : ℝ) * (1 - q.2)), q.1.2 - ((q.1.1 : ℝ) * q.2) ^ (2 / 3 : ℝ) * z))
  let bound : ℝ → ℝ := fun z => (‖u‖ * ‖v‖) * |G' z|
  refine continuous_of_dominated (F := F) (bound := bound) ?_ ?_ (integrable_G'.abs.const_mul _) ?_
  · intro q
    have hx : Continuous (fun z : ℝ => (clampIcc hτ ((q.1.1 : ℝ) * (1 - q.2)),
        q.1.2 - ((q.1.1 : ℝ) * q.2) ^ (2 / 3 : ℝ) * z)) :=
      continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
    exact (continuous_G'.mul ((u.continuous.comp hx).mul (v.continuous.comp hx))).aestronglyMeasurable
  · intro q; filter_upwards with z
    dsimp only [F, bound]
    let pt : Icc (0 : ℝ) τ × ℝ :=
      (clampIcc hτ ((q.1.1 : ℝ) * (1 - q.2)), q.1.2 - ((q.1.1 : ℝ) * q.2) ^ (2 / 3 : ℝ) * z)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (‖u‖ * ‖v‖)]
    have hu : |u pt| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm pt
    have hv : |v pt| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm pt
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg u)) (abs_nonneg _)
  · filter_upwards with z
    have h1 : Continuous (fun q : (Icc (0 : ℝ) τ × ℝ) × ℝ =>
        clampIcc hτ ((q.1.1 : ℝ) * (1 - q.2))) :=
      (continuous_clampIcc hτ).comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_const.sub continuous_snd))
    have h2 : Continuous (fun q : (Icc (0 : ℝ) τ × ℝ) × ℝ =>
        q.1.2 - ((q.1.1 : ℝ) * q.2) ^ (2 / 3 : ℝ) * z) :=
      (continuous_snd.comp continuous_fst).sub
        ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).rpow_const
          fun _ => Or.inr (by norm_num)).mul continuous_const)
    exact continuous_const.mul ((u.continuous.comp (h1.prodMk h2)).mul (v.continuous.comp (h1.prodMk h2)))

lemma integrable_duhamelInner_integrand {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) (σ : ℝ) :
    Integrable (fun z : ℝ => G' z *
      (u (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
       v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z))) volume := by
  have hx : Continuous (fun z : ℝ => (clampIcc hτ ((p.1 : ℝ) * (1 - σ)),
      p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z)) :=
    continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
  refine (integrable_G'.abs.const_mul (‖u‖ * ‖v‖)).mono'
    (continuous_G'.mul ((u.continuous.comp hx).mul (v.continuous.comp hx))).aestronglyMeasurable ?_
  filter_upwards with z
  let pt : Icc (0 : ℝ) τ × ℝ :=
    (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (‖u‖ * ‖v‖)]
  have hu : |u pt| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm pt
  have hv : |v pt| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm pt
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg u)) (abs_nonneg _)

lemma abs_duhamelInner_le {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) (σ : ℝ) :
    |duhamelInner hτ u v p σ| ≤ normG' * (‖u‖ * ‖v‖) := by
  have hint := integrable_duhamelInner_integrand hτ u v p σ
  calc |duhamelInner hτ u v p σ|
      ≤ ∫ z, |G' z * (u (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
          v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, |G' z| * (‖u‖ * ‖v‖) :=
        integral_mono hint.abs (integrable_G'.abs.mul_const _) fun z => by
          let pt : Icc (0 : ℝ) τ × ℝ :=
            (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z)
          rw [abs_mul, abs_mul]
          have hu : |u pt| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm pt
          have hv : |v pt| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm pt
          exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg u)) (abs_nonneg _)
    _ = normG' * (‖u‖ * ‖v‖) := integral_mul_const _ _

lemma continuous_duhamelBilinFun {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) :
    Continuous (duhamelBilinFun hτ u v) := by
  have hint_cont : Continuous (fun p : Icc (0 : ℝ) τ × ℝ =>
      ∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ) := by
    let F : (Icc (0 : ℝ) τ × ℝ) → ℝ → ℝ := fun p σ => σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ
    let bound : ℝ → ℝ := fun σ => (normG' * (‖u‖ * ‖v‖)) * σ ^ (-(2 / 3 : ℝ))
    have hbound : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
      integrableOn_Ioo_rpow_neg_two_thirds.const_mul _
    refine continuous_of_dominated (F := F) (bound := bound) ?_ ?_ hbound ?_
    · intro p
      have hc1 : ContinuousOn (fun σ : ℝ => σ ^ (-(2 / 3 : ℝ))) (Ioo 0 1) :=
        continuousOn_id.rpow_const fun σ hσ => Or.inl (ne_of_gt hσ.1)
      have hc2 : Continuous (fun σ : ℝ => duhamelInner hτ u v p σ) :=
        (continuous_duhamelInner hτ u v).comp (continuous_const.prodMk continuous_id)
      exact (hc1.mul hc2.continuousOn).aestronglyMeasurable measurableSet_Ioo
    · intro p
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ.1 _), mul_comm _ (σ ^ (-(2 / 3 : ℝ)))]
      exact mul_le_mul_of_nonneg_left (abs_duhamelInner_le hτ u v p σ) (Real.rpow_pos_of_pos hσ.1 _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ _
      exact continuous_const.mul ((continuous_duhamelInner hτ u v).comp (continuous_id.prodMk continuous_const))
  have hpre : Continuous (fun p : Icc (0 : ℝ) τ × ℝ => -(1 / 2 : ℝ) * (p.1 : ℝ) ^ (1 / 3 : ℝ)) :=
    continuous_const.mul ((continuous_subtype_val.comp continuous_fst).rpow_const fun _ => Or.inr (by norm_num))
  exact hpre.mul hint_cont

lemma integrableOn_duhamelInner {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) :
    IntegrableOn (fun σ : ℝ => σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ) (Ioo 0 1) volume := by
  have hc1 : ContinuousOn (fun σ : ℝ => σ ^ (-(2 / 3 : ℝ))) (Ioo 0 1) :=
    continuousOn_id.rpow_const fun σ hσ => Or.inl (ne_of_gt hσ.1)
  have hc2 : Continuous (fun σ : ℝ => duhamelInner hτ u v p σ) :=
    (continuous_duhamelInner hτ u v).comp (continuous_const.prodMk continuous_id)
  refine (integrableOn_Ioo_rpow_neg_two_thirds.const_mul (normG' * (‖u‖ * ‖v‖))).mono'
    ((hc1.mul hc2.continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ.1 _), mul_comm _ (σ ^ (-(2 / 3 : ℝ)))]
  exact mul_le_mul_of_nonneg_left (abs_duhamelInner_le hτ u v p σ) (Real.rpow_pos_of_pos hσ.1 _).le

lemma abs_duhamelBilinFun_le {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) :
    |duhamelBilinFun hτ u v p| ≤ Cbilin τ * ‖u‖ * ‖v‖ := by
  dsimp only [duhamelBilinFun]
  have hp1_nn : 0 ≤ (p.1 : ℝ) := p.1.2.1
  have hp1_le : (p.1 : ℝ) ≤ τ := p.1.2.2
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (Real.rpow_nonneg hp1_nn _)]
  have hint_σ := integrableOn_duhamelInner hτ u v p
  have hint_bd : |∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ| ≤
      3 * (normG' * (‖u‖ * ‖v‖)) := by
    calc |∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ|
        ≤ ∫ σ in Ioo (0 : ℝ) 1, |σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) * (normG' * (‖u‖ * ‖v‖)) :=
          setIntegral_mono_on hint_σ.abs (integrableOn_Ioo_rpow_neg_two_thirds.mul_const _) measurableSet_Ioo
            fun σ hσ => by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ.1 _)]
              exact mul_le_mul_of_nonneg_left (abs_duhamelInner_le hτ u v p σ) (Real.rpow_pos_of_pos hσ.1 _).le
      _ = (∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ))) * (normG' * (‖u‖ * ‖v‖)) := integral_mul_const _ _
      _ = 3 * (normG' * (‖u‖ * ‖v‖)) := by rw [integral_Ioo_rpow_neg_two_thirds]
  have hpow : (p.1 : ℝ) ^ (1 / 3 : ℝ) ≤ τ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hp1_nn hp1_le (by norm_num)
  have h3_nn : 0 ≤ 3 * (normG' * (‖u‖ * ‖v‖)) := by
    have := normG'_nonneg; positivity
  calc 1 / 2 * (p.1 : ℝ) ^ (1 / 3 : ℝ) * |∫ σ in Ioo (0 : ℝ) 1, σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ|
      ≤ 1 / 2 * τ ^ (1 / 3 : ℝ) * (3 * (normG' * (‖u‖ * ‖v‖))) := by gcongr
    _ = Cbilin τ * ‖u‖ * ‖v‖ := by dsimp [Cbilin]; ring

def duhamelBilin {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) : BCF τ :=
  mkBCF (duhamelBilinFun hτ u v) (continuous_duhamelBilinFun hτ u v) (Cbilin τ * ‖u‖ * ‖v‖)
    (abs_duhamelBilinFun_le hτ u v)

@[simp]
lemma duhamelBilin_apply {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) :
    duhamelBilin hτ u v p = duhamelBilinFun hτ u v p := rfl

lemma norm_duhamelBilin_le {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) :
    ‖duhamelBilin hτ u v‖ ≤ Cbilin τ * ‖u‖ * ‖v‖ :=
  norm_mkBCF_le (mul_nonneg (mul_nonneg (Cbilin_nonneg hτ) (norm_nonneg u)) (norm_nonneg v))
    (abs_duhamelBilinFun_le hτ u v)

lemma duhamelBilin_comm {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) :
    duhamelBilin hτ u v = duhamelBilin hτ v u := by
  ext p; simp only [duhamelBilin_apply, duhamelBilinFun, duhamelInner, mul_comm (u _)]

lemma duhamelBilin_add_left {τ : ℝ} (hτ : 0 ≤ τ) (u1 u2 v : BCF τ) :
    duhamelBilin hτ (u1 + u2) v = duhamelBilin hτ u1 v + duhamelBilin hτ u2 v := by
  ext p
  simp only [duhamelBilin_apply, BoundedContinuousFunction.add_apply, duhamelBilinFun]
  have hinner : ∀ σ, duhamelInner hτ (u1 + u2) v p σ = duhamelInner hτ u1 v p σ + duhamelInner hτ u2 v p σ := by
    intro σ
    dsimp only [duhamelInner]
    have hrew : (fun z => G' z * ((u1 + u2) (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
        v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z))) =
        fun z => G' z * (u1 (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
          v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z)) +
          G' z * (u2 (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
          v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z)) := by
      ext z; simp only [BoundedContinuousFunction.add_apply]; ring
    rw [hrew, integral_add (integrable_duhamelInner_integrand hτ u1 v p σ)
      (integrable_duhamelInner_integrand hτ u2 v p σ)]
  have hrew2 : (fun σ => σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ (u1 + u2) v p σ) =
      fun σ => σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u1 v p σ + σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u2 v p σ := by
    ext σ; rw [hinner σ]; ring
  rw [hrew2, integral_add (integrableOn_duhamelInner hτ u1 v p) (integrableOn_duhamelInner hτ u2 v p)]
  ring

lemma duhamelBilin_add_right {τ : ℝ} (hτ : 0 ≤ τ) (u v1 v2 : BCF τ) :
    duhamelBilin hτ u (v1 + v2) = duhamelBilin hτ u v1 + duhamelBilin hτ u v2 := by
  rw [duhamelBilin_comm hτ u (v1 + v2), duhamelBilin_add_left, duhamelBilin_comm hτ v1 u, duhamelBilin_comm hτ v2 u]

lemma duhamelBilin_smul_left {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) (u v : BCF τ) :
    duhamelBilin hτ (c • u) v = c • duhamelBilin hτ u v := by
  ext p
  simp only [duhamelBilin_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul, duhamelBilinFun]
  have hinner : ∀ σ, duhamelInner hτ (c • u) v p σ = c * duhamelInner hτ u v p σ := by
    intro σ
    dsimp only [duhamelInner]
    have hrew : (fun z => G' z * ((c • u) (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
        v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z))) =
        fun z => c * (G' z * (u (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z) *
          v (clampIcc hτ ((p.1 : ℝ) * (1 - σ)), p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z))) := by
      ext z; simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]; ring
    rw [hrew, integral_const_mul]
  have hrew2 : (fun σ => σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ (c • u) v p σ) =
      fun σ => c * (σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ u v p σ) := by
    ext σ; rw [hinner σ]; ring
  rw [hrew2, integral_const_mul]; ring

lemma duhamelBilin_smul_right {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) (u v : BCF τ) :
    duhamelBilin hτ u (c • v) = c • duhamelBilin hτ u v := by
  rw [duhamelBilin_comm hτ u (c • v), duhamelBilin_smul_left, duhamelBilin_comm hτ v u]

lemma duhamelBilin_sub_left {τ : ℝ} (hτ : 0 ≤ τ) (u1 u2 v : BCF τ) :
    duhamelBilin hτ (u1 - u2) v = duhamelBilin hτ u1 v - duhamelBilin hτ u2 v := by
  have h1 : u1 - u2 = u1 + (-1 : ℝ) • u2 := by module
  rw [h1, duhamelBilin_add_left, duhamelBilin_smul_left]; module

lemma duhamelBilin_sub_right {τ : ℝ} (hτ : 0 ≤ τ) (u v1 v2 : BCF τ) :
    duhamelBilin hτ u (v1 - v2) = duhamelBilin hτ u v1 - duhamelBilin hτ u v2 := by
  rw [duhamelBilin_comm hτ u (v1 - v2), duhamelBilin_sub_left, duhamelBilin_comm hτ v1 u, duhamelBilin_comm hτ v2 u]

lemma duhamelBilin_diag_sub {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) :
    duhamelBilin hτ u u - duhamelBilin hτ v v = duhamelBilin hτ (u - v) (u + v) := by
  rw [duhamelBilin_sub_left, duhamelBilin_add_right, duhamelBilin_add_right, duhamelBilin_comm hτ v u]
  abel

lemma duhamelBilin_zero_time {τ : ℝ} (hτ : 0 ≤ τ) (u v : BCF τ) (x : ℝ) :
    duhamelBilin hτ u v (⟨0, ⟨le_rfl, hτ⟩⟩, x) = 0 := by
  simp [duhamelBilin_apply, duhamelBilinFun]

def Rball (M : ℝ) : ℝ := 2 * normG * M

def tauOf (M : ℝ) : ℝ :=
  (1 / (4 * ((3 / 2 : ℝ) * (normG' + 1)) * Rball M + 1)) ^ (3 : ℕ)

lemma Rball_pos {M : ℝ} (hM : 0 < M) : 0 < Rball M := by
  unfold Rball; have := normG_pos; positivity

lemma tauOf_pos {M : ℝ} (hM : 0 < M) : 0 < tauOf M := by
  unfold tauOf
  have h1 := Rball_pos hM
  have h2 := normG'_nonneg
  positivity

lemma Cbilin_mul_Rball_le {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ : τ ≤ tauOf M) :
    Cbilin τ * Rball M ≤ 1 / 4 := by
  have hR : 0 < Rball M := Rball_pos hM
  have hG' : 0 ≤ normG' := normG'_nonneg
  let A : ℝ := (3 / 2 : ℝ) * (normG' + 1) * Rball M
  have hA : 0 < A := by dsimp [A]; positivity
  have hpow_le : τ ^ (1 / 3 : ℝ) ≤ (tauOf M) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hτ0 hτ (by norm_num)
  have htau_nn : 0 ≤ (tauOf M) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (tauOf_pos hM).le _
  have htau_pow : (tauOf M) ^ (1 / 3 : ℝ) = 1 / (4 * A + 1) := by
    unfold tauOf
    have hden : 0 < 4 * A + 1 := by linarith
    have heq : 4 * ((3 / 2 : ℝ) * (normG' + 1)) * Rball M + 1 = 4 * A + 1 := by dsimp [A]; ring
    rw [heq, ← Real.rpow_natCast (1 / (4 * A + 1)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hC_le : Cbilin τ * Rball M ≤ A * (tauOf M) ^ (1 / 3 : ℝ) := by
    dsimp only [Cbilin, A]
    have h1 : (3 / 2 : ℝ) * τ ^ (1 / 3 : ℝ) * normG' * Rball M ≤
        (3 / 2 : ℝ) * (tauOf M) ^ (1 / 3 : ℝ) * (normG' + 1) * Rball M := by
      gcongr; linarith
    linarith
  rw [htau_pow] at hC_le
  have hfrac : A * (1 / (4 * A + 1)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact le_trans hC_le hfrac

lemma exists_unique_duhamel_fixedPoint {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ : τ ≤ tauOf M)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ M) :
    ∃! u : BCF τ, u ∈ Metric.closedBall (0 : BCF τ) (Rball M) ∧
      u = linProp hf_cont hf_bd + duhamelBilin hτ0 u u := by
  let S : Set (BCF τ) := Metric.closedBall 0 (Rball M)
  let Φ : BCF τ → BCF τ := fun u => linProp hf_cont hf_bd + duhamelBilin hτ0 u u
  have hCR : Cbilin τ * Rball M ≤ 1 / 4 := Cbilin_mul_Rball_le hM hτ0 hτ
  have hR_nn : 0 ≤ Rball M := (Rball_pos hM).le
  have hCnn : 0 ≤ Cbilin τ := Cbilin_nonneg hτ0
  have hmaps : MapsTo Φ S S := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    calc ‖linProp hf_cont hf_bd + duhamelBilin hτ0 u u‖
        ≤ ‖linProp hf_cont hf_bd‖ + ‖duhamelBilin hτ0 u u‖ := norm_add_le _ _
      _ ≤ normG * M + Cbilin τ * ‖u‖ * ‖u‖ :=
          add_le_add (norm_linProp_le hM.le hf_cont hf_bd) (norm_duhamelBilin_le hτ0 u u)
      _ ≤ normG * M + Cbilin τ * Rball M * Rball M := by
          gcongr
      _ ≤ normG * M + (1 / 4) * Rball M := by gcongr
      _ ≤ Rball M := by dsimp [Rball]; nlinarith [normG_pos, hM]
  have hlip : ∀ u ∈ S, ∀ v ∈ S, dist (Φ u) (Φ v) ≤ (1 / 2 : ℝ) * dist u v := by
    intro u hu v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Φ u - Φ v = duhamelBilin hτ0 (u - v) (u + v) := by
      dsimp only [Φ]
      rw [add_sub_add_left_eq_sub, duhamelBilin_diag_sub]
    rw [hdiff]
    have hsum : ‖u + v‖ ≤ 2 * Rball M := by
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ ≤ Rball M + Rball M := add_le_add hu hv
        _ = 2 * Rball M := by ring
    calc ‖duhamelBilin hτ0 (u - v) (u + v)‖
        ≤ Cbilin τ * ‖u - v‖ * ‖u + v‖ := norm_duhamelBilin_le hτ0 _ _
      _ ≤ Cbilin τ * ‖u - v‖ * (2 * Rball M) := by
          gcongr
      _ = (2 * (Cbilin τ * Rball M)) * ‖u - v‖ := by ring
      _ ≤ (1 / 2) * ‖u - v‖ := by gcongr; linarith
  let K2 : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K2 (hmaps.restrict Φ S S) := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
    exact lipschitzWith_iff_dist_le_mul.mpr fun ⟨u, hu⟩ ⟨v, hv⟩ => hlip u hu v hv
  have h0_mem : (0 : BCF τ) ∈ S := Metric.mem_closedBall_self hR_nn
  obtain ⟨u, huS, hfix, _, _⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps h0_mem (edist_ne_top _ _)
  refine ⟨u, ⟨huS, hfix.symm⟩, ?_⟩
  rintro v ⟨hvS, hvfix⟩
  have hvΦ : Φ v = v := hvfix.symm
  have hd : dist u v ≤ (1 / 2 : ℝ) * dist u v := by
    calc dist u v = dist (Φ u) (Φ v) := by rw [hfix, hvΦ]
      _ ≤ (1 / 2 : ℝ) * dist u v := hlip u huS v hvS
  have hd0 : dist u v = 0 := by linarith [dist_nonneg (x := u) (y := v)]
  exact (dist_eq_zero.mp hd0).symm

def shiftBCF {τ : ℝ} (h : ℝ) (w : BCF τ) : BCF τ :=
  w.compContinuous ⟨fun p => (p.1, p.2 + h), continuous_fst.prodMk (continuous_snd.add continuous_const)⟩

@[simp]
lemma shiftBCF_apply {τ : ℝ} (h : ℝ) (w : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) :
    shiftBCF h w p = w (p.1, p.2 + h) := rfl

lemma norm_shiftBCF {τ : ℝ} (h : ℝ) (w : BCF τ) : ‖shiftBCF h w‖ ≤ ‖w‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg w)).mpr fun p => w.norm_coe_le_norm (p.1, p.2 + h)

lemma shiftBCF_add {τ : ℝ} (h : ℝ) (w1 w2 : BCF τ) :
    shiftBCF h (w1 + w2) = shiftBCF h w1 + shiftBCF h w2 := by ext p; rfl

lemma shiftBCF_smul {τ : ℝ} (h c : ℝ) (w : BCF τ) :
    shiftBCF h (c • w) = c • shiftBCF h w := by ext p; rfl

lemma shiftBCF_duhamelBilin {τ : ℝ} (hτ : 0 ≤ τ) (h : ℝ) (u v : BCF τ) :
    shiftBCF h (duhamelBilin hτ u v) = duhamelBilin hτ (shiftBCF h u) (shiftBCF h v) := by
  ext p
  simp only [shiftBCF_apply, duhamelBilin_apply, duhamelBilinFun, duhamelInner]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun σ _ => ?_
  congr 1; congr 1; ext z
  have h1 : p.2 + h - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z = p.2 - ((p.1 : ℝ) * σ) ^ (2 / 3 : ℝ) * z + h := by ring
  rw [h1]

def diffQ {τ : ℝ} (h : ℝ) (w : BCF τ) : BCF τ := h⁻¹ • (shiftBCF h w - w)

lemma diffQ_add {τ : ℝ} (h : ℝ) (w1 w2 : BCF τ) :
    diffQ h (w1 + w2) = diffQ h w1 + diffQ h w2 := by
  dsimp only [diffQ]; rw [shiftBCF_add]; module

lemma diffQ_smul {τ : ℝ} (h c : ℝ) (w : BCF τ) :
    diffQ h (c • w) = c • diffQ h w := by
  dsimp only [diffQ]; rw [shiftBCF_smul]; module

lemma diffQ_sum {τ : ℝ} {ι : Type*} (s : Finset ι) (h : ℝ) (F : ι → BCF τ) :
    diffQ h (∑ i ∈ s, F i) = ∑ i ∈ s, diffQ h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diffQ, shiftBCF]
  | insert a s ha ih => rw [Finset.sum_insert ha, diffQ_add, ih, Finset.sum_insert ha]

lemma diffQ_duhamelBilin {τ : ℝ} (hτ : 0 ≤ τ) (h : ℝ) (u v : BCF τ) :
    diffQ h (duhamelBilin hτ u v) =
      duhamelBilin hτ (diffQ h u) (shiftBCF h v) + duhamelBilin hτ u (diffQ h v) := by
  dsimp only [diffQ]
  rw [shiftBCF_duhamelBilin, duhamelBilin_smul_left, duhamelBilin_smul_right, ← smul_add]
  congr 1
  rw [duhamelBilin_sub_left, duhamelBilin_sub_right]
  abel

lemma shiftBCF_sub_eq_smul_diffQ {τ : ℝ} {h : ℝ} (hh : h ≠ 0) (w : BCF τ) :
    shiftBCF h w - w = h • diffQ h w := by
  dsimp only [diffQ]
  rw [smul_smul, mul_inv_cancel₀ hh, one_smul]

lemma diffQ_1d_bound {f f' : ℝ → ℝ} {M1 : ℝ} (hf1 : ∀ x, HasDerivAt f (f' x) x)
    (hM1 : ∀ x, |f' x| ≤ M1) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    |(f (x + h) - f x) / h| ≤ M1 := by
  have hne : x ≠ x + h := by intro heq; apply hh; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt
      (fun z _ => (hf1 z).continuousAt.continuousWithinAt)
      (fun z _ => (hf1 z).differentiableAt.differentiableWithinAt)
    rw [(hf1 c).deriv, add_sub_cancel_left] at hc
    rw [← hc]; exact hM1 c
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hgt
      (fun z _ => (hf1 z).continuousAt.continuousWithinAt)
      (fun z _ => (hf1 z).differentiableAt.differentiableWithinAt)
    rw [(hf1 c).deriv] at hc
    have heq : (f (x + h) - f x) / h = (f x - f (x + h)) / (x - (x + h)) := by
      have : x - (x + h) = -h := by ring
      rw [this]; field_simp [hh]; ring
    rw [heq, ← hc]; exact hM1 c

lemma diffQ_1d_sub_deriv_bound {f f' f'' : ℝ → ℝ} {M2 : ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hM2 : ∀ x, |f'' x| ≤ M2) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    |(f (x + h) - f x) / h - f' x| ≤ M2 * |h| := by
  have hne : x ≠ x + h := by intro heq; apply hh; linarith
  have hstep : ∃ c : ℝ, |c - x| ≤ |h| ∧ (f (x + h) - f x) / h = f' c := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f hlt
        (fun z _ => (hf1 z).continuousAt.continuousWithinAt)
        (fun z _ => (hf1 z).differentiableAt.differentiableWithinAt)
      rw [(hf1 c).deriv, add_sub_cancel_left] at hsl
      refine ⟨c, ?_, hsl.symm⟩
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (by linarith)]
      linarith [hc.2]
    · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f hgt
        (fun z _ => (hf1 z).continuousAt.continuousWithinAt)
        (fun z _ => (hf1 z).differentiableAt.differentiableWithinAt)
      rw [(hf1 c).deriv] at hsl
      have heq : (f (x + h) - f x) / h = (f x - f (x + h)) / (x - (x + h)) := by
        have : x - (x + h) = -h := by ring
        rw [this]; field_simp [hh]; ring
      refine ⟨c, ?_, by rw [heq, hsl]⟩
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (by linarith)]
      linarith [hc.1]
  rcases hstep with ⟨c, hcx, hfc⟩
  rw [hfc]
  by_cases hceq : c = x
  · subst hceq; simp; exact mul_nonneg (le_trans (abs_nonneg _) (hM2 c)) (abs_nonneg _)
  · have hbound := diffQ_1d_bound hf2 hM2 (h := c - x) (sub_ne_zero.mpr hceq) x
    rw [add_sub_cancel, abs_div] at hbound
    have hpos : 0 < |c - x| := abs_pos.mpr (sub_ne_zero.mpr hceq)
    have h1 : |f' c - f' x| ≤ M2 * |c - x| := (div_le_iff₀ hpos).mp hbound
    exact le_trans h1 (mul_le_mul_of_nonneg_left hcx (le_trans (abs_nonneg _) (hM2 x)))

def linPropDeriv {τ : ℝ} {f : ℝ → ℝ} (hf : CInfBounded f) (n : ℕ) : BCF τ :=
  linProp (hf.continuous_iteratedDeriv n) (hf.2 n).choose_spec.2

lemma diffQ_linPropDeriv_tendsto {τ : ℝ} {f : ℝ → ℝ} (hf : CInfBounded f) (n : ℕ) :
    Tendsto (fun h : ℝ => diffQ (τ := τ) h (linPropDeriv hf n)) (𝓝[≠] 0)
      (𝓝 (linPropDeriv hf (n + 1))) := by
  let M0 := (hf.2 n).choose
  have hbd0 : ∀ x, |iteratedDeriv n f x| ≤ M0 := (hf.2 n).choose_spec.2
  let M1 := (hf.2 (n + 1)).choose
  have hbd1 : ∀ x, |iteratedDeriv (n + 1) f x| ≤ M1 := (hf.2 (n + 1)).choose_spec.2
  obtain ⟨M2, hM2, hbd2⟩ := hf.2 (n + 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnorm_pos : 0 < normG * (M2 + 1) := mul_pos normG_pos (by linarith)
  have hδ : 0 < ε / (normG * (M2 + 1)) := div_pos hε hnorm_pos
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hh
  have hne : h ≠ 0 := hh.1
  have hlt : |h| < ε / (normG * (M2 + 1)) := by simpa [Metric.mem_ball, Real.dist_eq] using hh.2
  rw [dist_eq_norm]
  have hpt : ∀ p : Icc (0 : ℝ) τ × ℝ,
      |(diffQ (τ := τ) h (linPropDeriv (τ := τ) hf n) - linPropDeriv (τ := τ) hf (n + 1)) p| ≤ normG * (M2 * |h|) := by
    intro p
    simp only [BoundedContinuousFunction.sub_apply, diffQ, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, shiftBCF_apply, linPropDeriv, linProp_apply]
    have hint1 : Integrable (fun z => G z * iteratedDeriv n f (p.2 + h - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) volume := by
      refine (integrable_G.abs.const_mul M0).mono'
        (continuous_G.mul ((hf.continuous_iteratedDeriv n).comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
      filter_upwards with z; rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hbd0 _) (abs_nonneg _)
    have hint0 : Integrable (fun z => G z * iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) volume := by
      refine (integrable_G.abs.const_mul M0).mono'
        (continuous_G.mul ((hf.continuous_iteratedDeriv n).comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
      filter_upwards with z; rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hbd0 _) (abs_nonneg _)
    have hintd : Integrable (fun z => G z * iteratedDeriv (n + 1) f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) volume := by
      refine (integrable_G.abs.const_mul M1).mono'
        (continuous_G.mul ((hf.continuous_iteratedDeriv (n + 1)).comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
      filter_upwards with z; rw [Real.norm_eq_abs, abs_mul, mul_comm M1]
      exact mul_le_mul_of_nonneg_left (hbd1 _) (abs_nonneg _)
    have hcomb : h⁻¹ * ((∫ z, G z * iteratedDeriv n f (p.2 + h - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) -
        ∫ z, G z * iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) -
        ∫ z, G z * iteratedDeriv (n + 1) f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) =
        ∫ z, G z * ((iteratedDeriv n f ((p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) + h) -
          iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) / h -
          iteratedDeriv (n + 1) f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) := by
      have hint_sub : Integrable (fun z => h⁻¹ * (G z * iteratedDeriv n f (p.2 + h - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) -
          G z * iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z))) volume :=
        (hint1.sub hint0).const_mul h⁻¹
      rw [← integral_sub hint1 hint0, ← integral_const_mul, ← integral_sub hint_sub hintd]
      congr 1; ext z
      have harg : p.2 + h - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z = (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) + h := by ring
      rw [harg]; field_simp [hne]
    rw [hcomb]
    have hint_diff : Integrable (fun z => G z * ((iteratedDeriv n f ((p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) + h) -
        iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) / h -
        iteratedDeriv (n + 1) f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z))) volume := by
      have heq : (fun z => G z * ((iteratedDeriv n f ((p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) + h) -
          iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) / h -
          iteratedDeriv (n + 1) f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z))) =
          fun z => h⁻¹ * (G z * iteratedDeriv n f (p.2 + h - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) -
            G z * iteratedDeriv n f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z)) -
            G z * iteratedDeriv (n + 1) f (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) := by
        ext z
        have harg : p.2 + h - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z = (p.2 - (p.1 : ℝ) ^ (2 / 3 : ℝ) * z) + h := by ring
        rw [harg]; field_simp [hne]
      rw [heq]
      exact ((hint1.sub hint0).const_mul h⁻¹).sub hintd
    calc |∫ z, G z * _|
        ≤ ∫ z, |G z * _| := abs_integral_le_integral_abs
      _ ≤ ∫ z, |G z| * (M2 * |h|) :=
          integral_mono hint_diff.abs (integrable_G.abs.mul_const _) fun z => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (diffQ_1d_sub_deriv_bound (hf.hasDerivAt_iteratedDeriv n)
                (hf.hasDerivAt_iteratedDeriv (n + 1)) hbd2 hne _)
              (abs_nonneg _)
      _ = normG * (M2 * |h|) := integral_mul_const _ _
  have hnorm_le : ‖diffQ h (linPropDeriv hf n) - linPropDeriv hf (n + 1)‖ ≤ normG * (M2 * |h|) :=
    (BoundedContinuousFunction.norm_le (by have := normG_pos; positivity)).mpr fun p => by
      simpa [Real.norm_eq_abs] using hpt p
  have hlt2 : normG * (M2 * |h|) < ε := by
    have h1 : M2 * |h| ≤ (M2 + 1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc normG * (M2 * |h|) ≤ normG * ((M2 + 1) * |h|) := mul_le_mul_of_nonneg_left h1 normG_pos.le
      _ = (normG * (M2 + 1)) * |h| := by ring
      _ < (normG * (M2 + 1)) * (ε / (normG * (M2 + 1))) := mul_lt_mul_of_pos_left hlt hnorm_pos
      _ = ε := mul_div_cancel₀ ε hnorm_pos.ne'
  exact lt_of_le_of_lt hnorm_le hlt2

lemma exists_unique_linear_duhamel {τ : ℝ} (hτ0 : 0 ≤ τ) {u : BCF τ}
    (hcontr_u : 2 * Cbilin τ * ‖u‖ ≤ 1 / 2) (F : BCF τ) :
    ∃! w : BCF τ, w = F + (2 : ℝ) • duhamelBilin hτ0 u w := by
  let T : BCF τ → BCF τ := fun w => F + (2 : ℝ) • duhamelBilin hτ0 u w
  have hlip : ∀ w1 w2 : BCF τ, dist (T w1) (T w2) ≤ (1 / 2 : ℝ) * dist w1 w2 := by
    intro w1 w2
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T w1 - T w2 = (2 : ℝ) • duhamelBilin hτ0 u (w1 - w2) := by
      dsimp only [T]
      rw [duhamelBilin_sub_right]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * ‖duhamelBilin hτ0 u (w1 - w2)‖
        ≤ 2 * (Cbilin τ * ‖u‖ * ‖w1 - w2‖) := by gcongr; exact norm_duhamelBilin_le hτ0 u (w1 - w2)
      _ = (2 * Cbilin τ * ‖u‖) * ‖w1 - w2‖ := by ring
      _ ≤ (1 / 2) * ‖w1 - w2‖ := by gcongr
  let K2 : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K2 T :=
    ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1), lipschitzWith_iff_dist_le_mul.mpr hlip⟩
  obtain ⟨w, hfix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨w, hfix.symm, fun w' hw' => ?_⟩
  have hwT : T w' = w' := hw'.symm
  have hd : dist w w' ≤ (1 / 2 : ℝ) * dist w w' := by
    calc dist w w' = dist (T w) (T w') := by rw [hfix, hwT]
      _ ≤ (1 / 2 : ℝ) * dist w w' := hlip w w'
  exact (dist_eq_zero.mp (by linarith [dist_nonneg (x := w) (y := w')])).symm

lemma sum_diffQ_duhamelBilin_split {τ : ℝ} (hτ : 0 ≤ τ) (U : ℕ → BCF τ) (n : ℕ) (h : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
      (duhamelBilin hτ (diffQ h (U k)) (shiftBCF h (U (n - k))) +
       duhamelBilin hτ (U k) (diffQ h (U (n - k))))) =
    duhamelBilin hτ (shiftBCF h (U 0) + U 0) (diffQ h (U n)) +
      (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
        duhamelBilin hτ (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
      (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
        duhamelBilin hτ (U k) (diffQ h (U (n - k)))) := by
  simp_rw [smul_add, Finset.sum_add_distrib]
  have hsplit1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
      duhamelBilin hτ (diffQ h (U k)) (shiftBCF h (U (n - k))) =
      (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
        duhamelBilin hτ (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
      duhamelBilin hτ (diffQ h (U n)) (shiftBCF h (U 0)) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self]
  have hsplit2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
      duhamelBilin hτ (U k) (diffQ h (U (n - k))) =
      duhamelBilin hτ (U 0) (diffQ h (U n)) +
      ∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
        duhamelBilin hτ (U k) (diffQ h (U (n - k))) := by
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [← Finset.add_sum_erase _ _ h0, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit1, hsplit2, duhamelBilin_add_left, duhamelBilin_comm hτ (shiftBCF h (U 0)) (diffQ h (U n))]
  abel

lemma sum_pascal_duhamelBilin {τ : ℝ} (hτ : 0 ≤ τ) (U : ℕ → BCF τ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) • duhamelBilin hτ (U (k + 1)) (U (n - k))) +
    (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ (U k) (U (n - k + 1))) =
    ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ (U j) (U (n + 1 - j)) := by
  have hshift : ∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) • duhamelBilin hτ (U (k + 1)) (U (n - k)) =
      ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose n (j - 1) : ℝ) • duhamelBilin hτ (U j) (U (n + 1 - j)) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro k1 _ k2 _ h; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; simp only [Finset.mem_range] at hk
      have h1 : k + 1 - 1 = k := by omega
      have h2 : n + 1 - (k + 1) = n - k := by omega
      rw [h1, h2]
  have hrew2 : ∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ (U k) (U (n - k + 1)) =
      ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose n j : ℝ) • duhamelBilin hτ (U j) (U (n + 1 - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have h1 : n - j + 1 = n + 1 - j := by omega
    rw [h1]
  rw [hshift, hrew2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Ico] at hj
  rw [← add_smul]
  congr 1
  have h1 : j = (j - 1) + 1 := by omega
  have hchoose : Nat.choose (n + 1) j = Nat.choose n (j - 1) + Nat.choose n j := by
    conv_lhs => rw [h1, Nat.choose_succ_succ]
    rw [show (j - 1).succ = j by omega]
  rw [hchoose, Nat.cast_add]

lemma sum_range_duhamelBilin_split {τ : ℝ} (hτ : 0 ≤ τ) (U : ℕ → BCF τ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ (U j) (U (n + 1 - j))) =
    (2 : ℝ) • duhamelBilin hτ (U 0) (U (n + 1)) +
      ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ (U j) (U (n + 1 - j)) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self]
  have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  rw [← Finset.add_sum_erase _ _ h0, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
  have herase : (Finset.range (n + 1)).erase 0 = Finset.Ico 1 (n + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [herase, duhamelBilin_comm hτ (U (n + 1)) (U 0), two_smul]
  abel

lemma tendsto_duhamelBilin {τ : ℝ} (hτ : 0 ≤ τ) {ι : Type*} {l : Filter ι}
    {a b : ι → BCF τ} {a0 b0 : BCF τ}
    (ha : Tendsto a l (𝓝 a0)) (hb : Tendsto b l (𝓝 b0)) :
    Tendsto (fun i => duhamelBilin hτ (a i) (b i)) l (𝓝 (duhamelBilin hτ a0 b0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha hb ⊢
  have hbd : ∀ i, ‖duhamelBilin hτ (a i) (b i) - duhamelBilin hτ a0 b0‖ ≤
      Cbilin τ * ‖a i - a0‖ * (‖b i - b0‖ + ‖b0‖) + Cbilin τ * ‖a0‖ * ‖b i - b0‖ := by
    intro i
    have hsplit : duhamelBilin hτ (a i) (b i) - duhamelBilin hτ a0 b0 =
        duhamelBilin hτ (a i - a0) (b i) + duhamelBilin hτ a0 (b i - b0) := by
      rw [duhamelBilin_sub_left, duhamelBilin_sub_right]; abel
    rw [hsplit]
    have hbi : ‖b i‖ ≤ ‖b i - b0‖ + ‖b0‖ := by
      calc ‖b i‖ = ‖(b i - b0) + b0‖ := by rw [sub_add_cancel]
        _ ≤ ‖b i - b0‖ + ‖b0‖ := norm_add_le _ _
    calc ‖duhamelBilin hτ (a i - a0) (b i) + duhamelBilin hτ a0 (b i - b0)‖
        ≤ ‖duhamelBilin hτ (a i - a0) (b i)‖ + ‖duhamelBilin hτ a0 (b i - b0)‖ := norm_add_le _ _
      _ ≤ Cbilin τ * ‖a i - a0‖ * ‖b i‖ + Cbilin τ * ‖a0‖ * ‖b i - b0‖ :=
          add_le_add (norm_duhamelBilin_le hτ _ _) (norm_duhamelBilin_le hτ _ _)
      _ ≤ Cbilin τ * ‖a i - a0‖ * (‖b i - b0‖ + ‖b0‖) + Cbilin τ * ‖a0‖ * ‖b i - b0‖ := by
          gcongr; exact mul_nonneg (Cbilin_nonneg hτ) (norm_nonneg _)
  refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
  have h1 : Tendsto (fun i => Cbilin τ * ‖a i - a0‖ * (‖b i - b0‖ + ‖b0‖)) l (𝓝 (Cbilin τ * 0 * (0 + ‖b0‖))) :=
    (tendsto_const_nhds.mul ha).mul (hb.add tendsto_const_nhds)
  have h2 : Tendsto (fun i => Cbilin τ * ‖a0‖ * ‖b i - b0‖) l (𝓝 (Cbilin τ * ‖a0‖ * 0)) :=
    tendsto_const_nhds.mul hb
  simpa using h1.add h2

lemma spatial_seq_exists {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ : τ ≤ tauOf M)
    {f : ℝ → ℝ} (hf : CInfBounded f) (hf_bd : ∀ x, |f x| ≤ M)
    {u : BCF τ} (hu_ball : ‖u‖ ≤ Rball M)
    (hu_eq : u = linProp (hf.continuous_iteratedDeriv 0) hf_bd + duhamelBilin hτ0 u u) :
    ∃ U : ℕ → BCF τ, U 0 = u ∧
      (∀ n, U (n + 1) = linPropDeriv hf (n + 1) + (2 : ℝ) • duhamelBilin hτ0 u (U (n + 1)) +
        ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ0 (U j) (U (n + 1 - j))) ∧
      (∀ n, U n = linPropDeriv hf n +
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k))) := by
  have hCR : Cbilin τ * Rball M ≤ 1 / 4 := Cbilin_mul_Rball_le hM hτ0 hτ
  have hCnn : 0 ≤ Cbilin τ := Cbilin_nonneg hτ0
  have hcontr_u : 2 * Cbilin τ * ‖u‖ ≤ 1 / 2 := by
    calc 2 * Cbilin τ * ‖u‖ ≤ 2 * Cbilin τ * Rball M := by gcongr
      _ = 2 * (Cbilin τ * Rball M) := by ring
      _ ≤ 1 / 2 := by linarith
  let U : ℕ → BCF τ := Nat.strongRec (motive := fun _ => BCF τ) fun m rec =>
    match m with
    | 0 => u
    | n + 1 =>
      let F : BCF τ := linPropDeriv hf (n + 1) +
        ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
          if h1 : j < n + 1 then
            if h2 : n + 1 - j < n + 1 then duhamelBilin hτ0 (rec j h1) (rec (n + 1 - j) h2) else 0
          else 0
      (exists_unique_linear_duhamel hτ0 hcontr_u F).choose
  have hU0 : U 0 = u := by change Nat.strongRec _ 0 = u; rw [Nat.strongRec]
  have hU_succ : ∀ n, U (n + 1) = linPropDeriv hf (n + 1) +
      (2 : ℝ) • duhamelBilin hτ0 u (U (n + 1)) +
      ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ0 (U j) (U (n + 1 - j)) := by
    intro n
    have hspec := (exists_unique_linear_duhamel hτ0 hcontr_u
      (linPropDeriv hf (n + 1) +
        ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
          if h1 : j < n + 1 then
            if h2 : n + 1 - j < n + 1 then duhamelBilin hτ0 (U j) (U (n + 1 - j)) else 0
          else 0)).choose_spec.1
    have hUn : U (n + 1) = (exists_unique_linear_duhamel hτ0 hcontr_u
      (linPropDeriv hf (n + 1) +
        ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
          if h1 : j < n + 1 then
            if h2 : n + 1 - j < n + 1 then duhamelBilin hτ0 (U j) (U (n + 1 - j)) else 0
          else 0)).choose := by dsimp only [U]; rw [Nat.strongRec]
    rw [← hUn] at hspec
    have hsum : (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
        if h1 : j < n + 1 then
          if h2 : n + 1 - j < n + 1 then duhamelBilin hτ0 (U j) (U (n + 1 - j)) else 0
        else 0) =
        ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ0 (U j) (U (n + 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [dif_pos hj.2, dif_pos (by omega)]
    rw [hsum] at hspec
    calc U (n + 1) = linPropDeriv hf (n + 1) +
            (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ0 (U j) (U (n + 1 - j))) +
            (2 : ℝ) • duhamelBilin hτ0 u (U (n + 1)) := hspec
      _ = _ := by abel
  have hU_eq : ∀ n, U n = linPropDeriv hf n +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k)) := by
    intro n
    cases n with
    | zero =>
      rw [hU0, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, hU0]
      have hlp0 : linPropDeriv (τ := τ) hf 0 = linProp (hf.continuous_iteratedDeriv 0) hf_bd := by
        ext p; rfl
      rw [hlp0]
      exact hu_eq
    | succ n =>
      rw [sum_range_duhamelBilin_split hτ0 U n, hU0, ← add_assoc]
      exact hU_succ n
  exact ⟨U, hU0, hU_succ, hU_eq⟩

lemma contraction_norm_le {τ : ℝ} (hτ0 : 0 ≤ τ) {u w rhs : BCF τ}
    (hcontr_u : 2 * Cbilin τ * ‖u‖ ≤ 1 / 2) (h : ℝ)
    (heq : w = duhamelBilin hτ0 (shiftBCF h u + u) w + rhs) :
    ‖w‖ ≤ 2 * ‖rhs‖ := by
  have hCnn : 0 ≤ Cbilin τ := Cbilin_nonneg hτ0
  have hsum : ‖shiftBCF h u + u‖ ≤ 2 * ‖u‖ := by
    calc ‖shiftBCF h u + u‖ ≤ ‖shiftBCF h u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (norm_shiftBCF h u) le_rfl
      _ = 2 * ‖u‖ := by ring
  have hle : ‖w‖ ≤ (1 / 2 : ℝ) * ‖w‖ + ‖rhs‖ := by
    conv_lhs => rw [heq]
    calc ‖duhamelBilin hτ0 (shiftBCF h u + u) w + rhs‖
        ≤ ‖duhamelBilin hτ0 (shiftBCF h u + u) w‖ + ‖rhs‖ := norm_add_le _ _
      _ ≤ Cbilin τ * ‖shiftBCF h u + u‖ * ‖w‖ + ‖rhs‖ := by gcongr; exact norm_duhamelBilin_le hτ0 _ _
      _ ≤ Cbilin τ * (2 * ‖u‖) * ‖w‖ + ‖rhs‖ := by gcongr
      _ = (2 * Cbilin τ * ‖u‖) * ‖w‖ + ‖rhs‖ := by ring
      _ ≤ (1 / 2) * ‖w‖ + ‖rhs‖ := by gcongr
  linarith

lemma shiftBCF_tendsto_of_diffQ_bdd {τ : ℝ} {w : BCF τ} {B : ℝ}
    (hbdd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖diffQ h w‖ ≤ B) :
    Tendsto (fun h : ℝ => shiftBCF h w) (𝓝[≠] 0) (𝓝 w) := by
  have hsub0 : Tendsto (fun h : ℝ => shiftBCF h w - w) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht0 : Tendsto (fun h : ℝ => |h| * B) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ => |h| * B) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| * B)) :=
        (continuous_abs.mul continuous_const).continuousAt.tendsto
      rw [abs_zero, zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht0
    filter_upwards [self_mem_nhdsWithin, hbdd] with h hh hbd
    rw [shiftBCF_sub_eq_smul_diffQ hh w, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg h)
  have h1 : Tendsto (fun h : ℝ => (shiftBCF h w - w) + w) (𝓝[≠] 0) (𝓝 (0 + w)) :=
    hsub0.add tendsto_const_nhds
  rw [zero_add] at h1
  exact h1.congr fun h => sub_add_cancel _ _

lemma eventually_norm_le_of_tendsto {α : Type*} [NormedAddCommGroup α]
    {g : ℝ → α} {g0 : α} (ht : Tendsto g (𝓝[≠] 0) (𝓝 g0)) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖g h‖ ≤ ‖g0‖ + 1 := by
  filter_upwards [ht (Metric.ball_mem_nhds g0 zero_lt_one)] with h hh
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hh
  calc ‖g h‖ = ‖(g h - g0) + g0‖ := by rw [sub_add_cancel]
    _ ≤ ‖g h - g0‖ + ‖g0‖ := norm_add_le _ _
    _ ≤ ‖g0‖ + 1 := by linarith

lemma spatial_diffQ_bdd_step {τ : ℝ} (hτ0 : 0 ≤ τ) {f : ℝ → ℝ} (hf : CInfBounded f)
    {U : ℕ → BCF τ} (hcontr_u : 2 * Cbilin τ * ‖U 0‖ ≤ 1 / 2)
    (hU_eq : ∀ n, U n = linPropDeriv hf n +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k)))
    (n : ℕ) (ih : ∀ j < n, Tendsto (fun h : ℝ => diffQ h (U j)) (𝓝[≠] 0) (𝓝 (U (j + 1)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖diffQ h (U n)‖ ≤ B := by
  have hCnn : 0 ≤ Cbilin τ := Cbilin_nonneg hτ0
  have hbd_lin := eventually_norm_le_of_tendsto (diffQ_linPropDeriv_tendsto (τ := τ) hf n)
  have hbd_fin : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ j ∈ Finset.range n, ‖diffQ h (U j)‖ ≤ ‖U (j + 1)‖ + 1 :=
    (Finset.eventually_all (I := Finset.range n)).mpr fun j hj =>
      eventually_norm_le_of_tendsto (ih j (Finset.mem_range.mp hj))
  let B0 : ℝ := (‖linPropDeriv (τ := τ) hf (n + 1)‖ + 1) +
    (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * (Cbilin τ * (‖U (k + 1)‖ + 1) * ‖U (n - k)‖)) +
    (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) * (Cbilin τ * ‖U k‖ * (‖U (n - k + 1)‖ + 1)))
  have hB0_nn : 0 ≤ B0 := by
    dsimp only [B0]
    refine add_nonneg (add_nonneg (by positivity) ?_) ?_
    · exact Finset.sum_nonneg fun k _ => by positivity
    · exact Finset.sum_nonneg fun k _ => by positivity
  refine ⟨2 * B0, by linarith, ?_⟩
  filter_upwards [hbd_lin, hbd_fin] with h hlin hfin
  let rhs : BCF τ := diffQ h (linPropDeriv hf n) +
    (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
      duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
    (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
      duhamelBilin hτ0 (U k) (diffQ h (U (n - k))))
  have heq : diffQ h (U n) = duhamelBilin hτ0 (shiftBCF h (U 0) + U 0) (diffQ h (U n)) + rhs := by
    conv_lhs => rw [hU_eq n]
    rw [diffQ_add, diffQ_sum]
    have hsum_d : ∑ k ∈ Finset.range (n + 1), diffQ h ((Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k))) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
          (duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k))) +
           duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) :=
      Finset.sum_congr rfl fun k _ => by rw [diffQ_smul, diffQ_duhamelBilin]
    rw [hsum_d, sum_diffQ_duhamelBilin_split hτ0 U n h]
    dsimp only [rhs]; abel
  have hrhs_le : ‖rhs‖ ≤ B0 := by
    dsimp only [rhs, B0]
    have hsum1 : ‖∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
        duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))‖ ≤
        ∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * (Cbilin τ * (‖U (k + 1)‖ + 1) * ‖U (n - k)‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : ‖diffQ h (U k)‖ ≤ ‖U (k + 1)‖ + 1 := hfin k hk
      have h2 : ‖shiftBCF h (U (n - k))‖ ≤ ‖U (n - k)‖ := norm_shiftBCF h _
      calc ‖duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))‖
          ≤ Cbilin τ * ‖diffQ h (U k)‖ * ‖shiftBCF h (U (n - k))‖ := norm_duhamelBilin_le hτ0 _ _
        _ ≤ Cbilin τ * (‖U (k + 1)‖ + 1) * ‖U (n - k)‖ := by
            have h3 : Cbilin τ * ‖diffQ h (U k)‖ ≤ Cbilin τ * (‖U (k + 1)‖ + 1) :=
              mul_le_mul_of_nonneg_left h1 hCnn
            exact mul_le_mul h3 h2 (norm_nonneg _) (mul_nonneg hCnn (by positivity))
    have hsum2 : ‖∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
        duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))‖ ≤
        ∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) * (Cbilin τ * ‖U k‖ * (‖U (n - k + 1)‖ + 1)) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
      simp only [Finset.mem_Ico] at hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : ‖diffQ h (U (n - k))‖ ≤ ‖U (n - k + 1)‖ + 1 := hfin (n - k) (Finset.mem_range.mpr (by omega))
      calc ‖duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))‖
          ≤ Cbilin τ * ‖U k‖ * ‖diffQ h (U (n - k))‖ := norm_duhamelBilin_le hτ0 _ _
        _ ≤ Cbilin τ * ‖U k‖ * (‖U (n - k + 1)‖ + 1) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hCnn (norm_nonneg _))
    calc ‖diffQ h (linPropDeriv hf n) + _ + _‖
        ≤ ‖diffQ h (linPropDeriv hf n) + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖diffQ h (linPropDeriv hf n)‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖linPropDeriv (τ := τ) hf (n + 1)‖ + 1) + _ + _ := add_le_add (add_le_add hlin hsum1) hsum2
  exact le_trans (contraction_norm_le hτ0 hcontr_u h heq) (by linarith)

lemma exists_spatial_derivs {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ : τ ≤ tauOf M)
    {f : ℝ → ℝ} (hf : CInfBounded f) (hf_bd : ∀ x, |f x| ≤ M)
    {u : BCF τ} (hu_ball : ‖u‖ ≤ Rball M)
    (hu_eq : u = linProp (hf.continuous_iteratedDeriv 0) hf_bd + duhamelBilin hτ0 u u) :
    ∃ U : ℕ → BCF τ,
      U 0 = u ∧
      (∀ n, U n = linPropDeriv hf n +
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k))) ∧
      (∀ n, Tendsto (fun h : ℝ => diffQ h (U n)) (𝓝[≠] 0) (𝓝 (U (n + 1)))) ∧
      (∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x) := by
  obtain ⟨U, hU0, hU_succ, hU_eq⟩ := spatial_seq_exists hM hτ0 hτ hf hf_bd hu_ball hu_eq
  have hCR : Cbilin τ * Rball M ≤ 1 / 4 := Cbilin_mul_Rball_le hM hτ0 hτ
  have hCnn : 0 ≤ Cbilin τ := Cbilin_nonneg hτ0
  have hcontr_u : 2 * Cbilin τ * ‖U 0‖ ≤ 1 / 2 := by
    rw [hU0]
    calc 2 * Cbilin τ * ‖u‖ ≤ 2 * Cbilin τ * Rball M := by gcongr
      _ = 2 * (Cbilin τ * Rball M) := by ring
      _ ≤ 1 / 2 := by linarith
  have hdiffQ_tendsto : ∀ n, Tendsto (fun h : ℝ => diffQ h (U n)) (𝓝[≠] 0) (𝓝 (U (n + 1))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨Bn, _, hBn⟩ := spatial_diffQ_bdd_step hτ0 hf hcontr_u hU_eq n ih
      have hshift_n : Tendsto (fun h : ℝ => shiftBCF h (U n)) (𝓝[≠] 0) (𝓝 (U n)) :=
        shiftBCF_tendsto_of_diffQ_bdd hBn
      have hshift_le : ∀ m ≤ n, Tendsto (fun h : ℝ => shiftBCF h (U m)) (𝓝[≠] 0) (𝓝 (U m)) := by
        intro m hm
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact hshift_n
        · exact shiftBCF_tendsto_of_diffQ_bdd (eventually_norm_le_of_tendsto (ih m hlt))
      let R : ℝ → BCF τ := fun h =>
        duhamelBilin hτ0 (shiftBCF h (U 0) - U 0) (U (n + 1)) +
        (diffQ h (linPropDeriv hf n) - linPropDeriv hf (n + 1)) +
        ((∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
            duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
         (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
            duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) -
         (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
            duhamelBilin hτ0 (U j) (U (n + 1 - j))))
      have hR_tendsto : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
        have ht1 : Tendsto (fun h => duhamelBilin hτ0 (shiftBCF h (U 0) - U 0) (U (n + 1))) (𝓝[≠] 0) (𝓝 0) := by
          have hsub : Tendsto (fun h => shiftBCF h (U 0) - U 0) (𝓝[≠] 0) (𝓝 0) := by
            have h := (hshift_le 0 (Nat.zero_le n)).sub (tendsto_const_nhds (x := U 0))
            rwa [sub_self] at h
          have hzero : duhamelBilin hτ0 0 (U (n + 1)) = 0 := by
            simpa using duhamelBilin_smul_left hτ0 0 (U 0) (U (n + 1))
          rw [← hzero]
          exact tendsto_duhamelBilin hτ0 hsub tendsto_const_nhds
        have ht2 : Tendsto (fun h => diffQ (τ := τ) h (linPropDeriv (τ := τ) hf n) -
            linPropDeriv (τ := τ) hf (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
          have h := (diffQ_linPropDeriv_tendsto (τ := τ) hf n).sub
            (tendsto_const_nhds (x := linPropDeriv (τ := τ) hf (n + 1)))
          rwa [sub_self] at h
        have ht3 : Tendsto (fun h =>
            ∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))) (𝓝[≠] 0)
            (𝓝 (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (U (k + 1)) (U (n - k)))) :=
          tendsto_finsetSum _ fun k hk =>
            tendsto_const_nhds.smul (tendsto_duhamelBilin hτ0
              (ih k (Finset.mem_range.mp hk)) (hshift_le (n - k) (by omega)))
        have ht4 : Tendsto (fun h =>
            ∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) (𝓝[≠] 0)
            (𝓝 (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (U k) (U (n - k + 1)))) :=
          tendsto_finsetSum _ fun k hk => by
            simp only [Finset.mem_Ico] at hk
            exact tendsto_const_nhds.smul (tendsto_duhamelBilin hτ0 tendsto_const_nhds (ih (n - k) (by omega)))
        have ht34 : Tendsto (fun h =>
            (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
            (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) -
            (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
              duhamelBilin hτ0 (U j) (U (n + 1 - j)))) (𝓝[≠] 0) (𝓝 0) := by
          have h := (ht3.add ht4).sub (tendsto_const_nhds
            (x := ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) • duhamelBilin hτ0 (U j) (U (n + 1 - j))))
          rw [sum_pascal_duhamelBilin hτ0 U n, sub_self] at h
          exact h
        simpa [R] using (ht1.add ht2).add ht34
      have hdelta_eq : ∀ h : ℝ, diffQ h (U n) - U (n + 1) =
          duhamelBilin hτ0 (shiftBCF h (U 0) + U 0) (diffQ h (U n) - U (n + 1)) + R h := by
        intro h
        have h1 : diffQ h (U n) = duhamelBilin hτ0 (shiftBCF h (U 0) + U 0) (diffQ h (U n)) +
            diffQ h (linPropDeriv hf n) +
            (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
            (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
              duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) := by
          conv_lhs => rw [hU_eq n]
          rw [diffQ_add, diffQ_sum]
          have hsum_d : ∑ k ∈ Finset.range (n + 1), diffQ h ((Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k))) =
              ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
                (duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k))) +
                 duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) :=
            Finset.sum_congr rfl fun k _ => by rw [diffQ_smul, diffQ_duhamelBilin]
          rw [hsum_d, sum_diffQ_duhamelBilin_split hτ0 U n h]; abel
        have h2 := hU_succ n
        rw [← hU0] at h2
        have hsplit_u : duhamelBilin hτ0 (shiftBCF h (U 0) + U 0) (diffQ h (U n) - U (n + 1)) +
            duhamelBilin hτ0 (shiftBCF h (U 0) - U 0) (U (n + 1)) =
            duhamelBilin hτ0 (shiftBCF h (U 0) + U 0) (diffQ h (U n)) - (2 : ℝ) • duhamelBilin hτ0 (U 0) (U (n + 1)) := by
          rw [duhamelBilin_sub_right, duhamelBilin_add_left, duhamelBilin_add_left, duhamelBilin_sub_left]
          module
        dsimp only [R]
        calc diffQ h (U n) - U (n + 1)
            = (duhamelBilin hτ0 (shiftBCF h (U 0) + U 0) (diffQ h (U n)) - (2 : ℝ) • duhamelBilin hτ0 (U 0) (U (n + 1))) +
                (diffQ h (linPropDeriv hf n) - linPropDeriv hf (n + 1)) +
                ((∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) •
                    duhamelBilin hτ0 (diffQ h (U k)) (shiftBCF h (U (n - k)))) +
                 (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) •
                    duhamelBilin hτ0 (U k) (diffQ h (U (n - k)))) -
                 (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) •
                    duhamelBilin hτ0 (U j) (U (n + 1 - j)))) := by
              conv_lhs => rw [h1, h2]
              abel
          _ = _ := by rw [← hsplit_u]; abel
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun h => contraction_norm_le hτ0 hcontr_u h (hdelta_eq h))
        (by simpa using hR_tendsto.norm.const_mul 2)
  have hderiv : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x := by
    intro n t x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht := hdiffQ_tendsto n
    have heval : Continuous (fun w : BCF τ => w (t, x)) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun w1 w2 => by
        simpa using BoundedContinuousFunction.dist_coe_le_dist (f := w1) (g := w2) (t, x)).continuous
    have hpt := (heval.tendsto (U (n + 1))).comp ht
    refine hpt.congr fun h => ?_
    simp only [Function.comp_apply, diffQ, BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.sub_apply, shiftBCF_apply, smul_eq_mul]
  exact ⟨U, hU0, hU_eq, hdiffQ_tendsto, hderiv⟩

lemma tendsto_G_mul_bdd_atTop {h : ℝ → ℝ} {M0 : ℝ} (hM0 : ∀ z, |h z| ≤ M0) :
    Tendsto (fun R : ℝ => G R * h R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => G (-R) * h (-R)) atTop (𝓝 0) := by
  obtain ⟨CG, hCG, hGbd⟩ := G_decay
  have hM0_nn : 0 ≤ M0 := le_trans (abs_nonneg _) (hM0 0)
  have hbound : ∀ R : ℝ, 1 ≤ R → ∀ s : ℝ, |s| = R → |G s * h s| ≤ (CG * M0) * R⁻¹ := by
    intro R hR s hs
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hs2 : R ≤ 1 + s ^ 2 := by
      have : s ^ 2 = R ^ 2 := by rw [← sq_abs, hs]
      rw [this]; nlinarith
    rw [abs_mul]
    calc |G s| * |h s| ≤ (CG / (1 + s ^ 2)) * M0 := mul_le_mul (hGbd s) (hM0 s) (abs_nonneg _) (by positivity)
      _ ≤ (CG / R) * M0 := by gcongr
      _ = (CG * M0) * R⁻¹ := by ring
  have ht0 : Tendsto (fun R : ℝ => (CG * M0) * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (CG * M0)
  constructor
  · refine squeeze_zero_norm' ?_ ht0
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    rw [Real.norm_eq_abs]
    exact hbound R hR R (abs_of_pos (lt_of_lt_of_le zero_lt_one hR))
  · refine squeeze_zero_norm' ?_ ht0
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    rw [Real.norm_eq_abs]
    exact hbound R hR (-R) (by rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hR)])

lemma integral_G'_mul_eq_neg_integral_G_mul_deriv {h h' : ℝ → ℝ} {M0 M1 : ℝ}
    (hh1 : ∀ z, HasDerivAt h (h' z) z) (hh'_cont : Continuous h')
    (hM0 : ∀ z, |h z| ≤ M0) (hM1 : ∀ z, |h' z| ≤ M1) :
    ∫ z, G' z * h z = -(∫ z, G z * h' z) := by
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun z => (hh1 z).continuousAt
  have hGh'_int : Integrable (fun z => G z * h' z) volume := by
    refine (integrable_G.abs.const_mul M1).mono' (continuous_G.mul hh'_cont).aestronglyMeasurable ?_
    filter_upwards with z; rw [Real.norm_eq_abs, abs_mul, mul_comm M1]
    exact mul_le_mul_of_nonneg_left (hM1 z) (abs_nonneg _)
  have hG'h_int : Integrable (fun z => G' z * h z) volume := by
    refine (integrable_G'.abs.const_mul M0).mono' (continuous_G'.mul hh_cont).aestronglyMeasurable ?_
    filter_upwards with z; rw [Real.norm_eq_abs, abs_mul, mul_comm M0]
    exact mul_le_mul_of_nonneg_left (hM0 z) (abs_nonneg _)
  have hibp : ∀ R : ℝ, ∫ z in (-R)..R, G z * h' z =
      G R * h R - G (-R) * h (-R) - ∫ z in (-R)..R, G' z * h z := fun R =>
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun z _ => hasDerivAt_G z) (fun z _ => hh1 z)
      (continuous_G'.intervalIntegrable (-R) R) (hh'_cont.intervalIntegrable (-R) R)
  have hL : Tendsto (fun R : ℝ => ∫ z in (-R)..R, G z * h' z) atTop (𝓝 (∫ z, G z * h' z)) :=
    intervalIntegral_tendsto_integral hGh'_int tendsto_neg_atTop_atBot tendsto_id
  have hR_int : Tendsto (fun R : ℝ => ∫ z in (-R)..R, G' z * h z) atTop (𝓝 (∫ z, G' z * h z)) :=
    intervalIntegral_tendsto_integral hG'h_int tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨htp, htm⟩ := tendsto_G_mul_bdd_atTop hM0
  have hR : Tendsto (fun R : ℝ => G R * h R - G (-R) * h (-R) - ∫ z in (-R)..R, G' z * h z)
      atTop (𝓝 (0 - 0 - ∫ z, G' z * h z)) :=
    (htp.sub htm).sub hR_int
  have huniq := tendsto_nhds_unique (hL.congr hibp) hR
  linarith

lemma duhamelBilin_eq_nonsingular {τ : ℝ} (hτ0 : 0 ≤ τ) {a b a' b' : BCF τ}
    (ha : ∀ t x, HasDerivAt (fun y => a (t, y)) (a' (t, x)) x)
    (hb : ∀ t x, HasDerivAt (fun y => b (t, y)) (b' (t, x)) x)
    {t : Icc (0 : ℝ) τ} (ht : 0 < (t : ℝ)) (x : ℝ) :
    duhamelBilin hτ0 a b (t, x) =
      -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ∫ z : ℝ,
        G z * ((a' * b + a * b') (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) := by
  let g : ℝ → ℝ := fun s =>
    ∫ z : ℝ, G z * ((a' * b + a * b') (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z))
  have hinner_eq : ∀ σ ∈ Ioo (0 : ℝ) 1,
      σ ^ (-(2 / 3 : ℝ)) * duhamelInner hτ0 a b (t, x) σ = (t : ℝ) ^ (2 / 3 : ℝ) * g ((t : ℝ) * (1 - σ)) := by
    intro σ hσ
    let r : ℝ := ((t : ℝ) * σ) ^ (2 / 3 : ℝ)
    let st : Icc (0 : ℝ) τ := clampIcc hτ0 ((t : ℝ) * (1 - σ))
    let h : ℝ → ℝ := fun z => a (st, x - r * z) * b (st, x - r * z)
    let h' : ℝ → ℝ := fun z => -r * ((a' * b + a * b') (st, x - r * z))
    have hh1 : ∀ z, HasDerivAt h (h' z) z := by
      intro z
      have harg : HasDerivAt (fun w => x - r * w) (-r) z := by
        simpa using ((hasDerivAt_id z).const_mul r).const_sub x
      have ha1 : HasDerivAt (fun w => a (st, x - r * w)) (a' (st, x - r * z) * (-r)) z := by
        have h1 := (ha st (x - r * z)).comp z harg
        rw [Function.comp_def] at h1; exact h1
      have hb1 : HasDerivAt (fun w => b (st, x - r * w)) (b' (st, x - r * z) * (-r)) z := by
        have h1 := (hb st (x - r * z)).comp z harg
        rw [Function.comp_def] at h1; exact h1
      refine (ha1.mul hb1).congr_deriv ?_
      dsimp only [h']; simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply]; ring
    have hh'_cont : Continuous h' := by
      have harg : Continuous (fun z : ℝ => (st, x - r * z)) :=
        continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
      exact continuous_const.mul ((a' * b + a * b').continuous.comp harg)
    have hM0 : ∀ z, |h z| ≤ ‖a‖ * ‖b‖ := fun z => by
      dsimp only [h]; rw [abs_mul]
      have h1 : |a (st, x - r * z)| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm (st, x - r * z)
      have h2 : |b (st, x - r * z)| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm (st, x - r * z)
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg a)
    have hM1 : ∀ z, |h' z| ≤ |r| * ‖a' * b + a * b'‖ := fun z => by
      dsimp only [h']; rw [abs_mul, abs_neg]
      have h1 : |(a' * b + a * b') (st, x - r * z)| ≤ ‖a' * b + a * b'‖ := by
        simpa [Real.norm_eq_abs] using (a' * b + a * b').norm_coe_le_norm (st, x - r * z)
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
    have hibp := integral_G'_mul_eq_neg_integral_G_mul_deriv hh1 hh'_cont hM0 hM1
    have hts : (t : ℝ) - (t : ℝ) * (1 - σ) = (t : ℝ) * σ := by ring
    have hinner : duhamelInner hτ0 a b (t, x) σ = r * g ((t : ℝ) * (1 - σ)) := by
      change ∫ z, G' z * h z = r * g ((t : ℝ) * (1 - σ))
      rw [hibp]
      dsimp only [h', g]
      rw [hts]
      have hrew : (fun z => G z * (-r * (a' * b + a * b') (st, x - r * z))) =
          fun z => (-r) * (G z * (a' * b + a * b') (st, x - r * z)) := by ext z; ring
      rw [hrew, integral_const_mul]; ring
    rw [hinner]
    dsimp only [r]
    rw [Real.mul_rpow ht.le hσ.1.le, ← mul_assoc]
    congr 1
    have hcancel : σ ^ (-(2 / 3 : ℝ)) * σ ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hσ.1]; norm_num
    calc σ ^ (-(2 / 3 : ℝ)) * ((t : ℝ) ^ (2 / 3 : ℝ) * σ ^ (2 / 3 : ℝ))
        = (t : ℝ) ^ (2 / 3 : ℝ) * (σ ^ (-(2 / 3 : ℝ)) * σ ^ (2 / 3 : ℝ)) := by ring
      _ = (t : ℝ) ^ (2 / 3 : ℝ) := by rw [hcancel, mul_one]
  dsimp only [duhamelBilin_apply, duhamelBilinFun]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpow : (t : ℝ) ^ (1 / 3 : ℝ) * (t : ℝ) ^ (2 / 3 : ℝ) = (t : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have hsub1 : ∫ σ in (0 : ℝ)..1, g ((t : ℝ) * (1 - σ)) = ∫ u in (0 : ℝ)..1, g ((t : ℝ) * u) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => g ((t : ℝ) * u)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    norm_num at h
    exact h
  have hsub2 : (t : ℝ) * ∫ u in (0 : ℝ)..1, g ((t : ℝ) * u) = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g (t : ℝ)
    simp only [smul_eq_mul, mul_zero, mul_one] at h
    exact h
  calc -(1 / 2 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) * ((t : ℝ) ^ (2 / 3 : ℝ) * ∫ σ in (0 : ℝ)..1, g ((t : ℝ) * (1 - σ)))
      = -(1 / 2 : ℝ) * ((t : ℝ) ^ (1 / 3 : ℝ) * (t : ℝ) ^ (2 / 3 : ℝ)) * ∫ σ in (0 : ℝ)..1, g ((t : ℝ) * (1 - σ)) := by ring
    _ = -(1 / 2 : ℝ) * ((t : ℝ) * ∫ u in (0 : ℝ)..1, g ((t : ℝ) * u)) := by rw [hpow, hsub1]; ring
    _ = -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), g s := by rw [hsub2]

def Gnl {τ : ℝ} (U : ℕ → BCF τ) (n : ℕ) : BCF τ :=
  -(∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (U k * U (n + 1 - k)))

lemma Gnl_eq_half_sum {τ : ℝ} (U : ℕ → BCF τ) (n : ℕ) :
    Gnl U n = -(1 / 2 : ℝ) • ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
      (U (k + 1) * U (n - k) + U k * U (n - k + 1)) := by
  have hrev : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (U (k + 1) * U (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (U k * U (n + 1 - k)) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; simp only [Finset.mem_range] at hk
      rw [Nat.choose_symm (by omega : k ≤ n)]
      have h1 : n + 1 - (n - k) = k + 1 := by omega
      rw [h1, mul_comm (U (n - k))]
  have hrew2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (U k * U (n - k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (U k * U (n + 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    rw [show n - k + 1 = n + 1 - k by omega]
  simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hrev, hrew2, ← two_smul ℝ, smul_smul]
  dsimp only [Gnl]
  ext p
  simp only [BoundedContinuousFunction.neg_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  ring

lemma continuous_conv_G_BCF {τ : ℝ} (hτ0 : 0 ≤ τ) (w : BCF τ) (x : ℝ) :
    Continuous (fun q : ℝ × ℝ => ∫ z : ℝ, G z * w (clampIcc hτ0 q.2, x - (max 0 (q.1 - q.2)) ^ (2 / 3 : ℝ) * z)) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q z => G z * w (clampIcc hτ0 q.2, x - (max 0 (q.1 - q.2)) ^ (2 / 3 : ℝ) * z)
  let bound : ℝ → ℝ := fun z => ‖w‖ * |G z|
  refine continuous_of_dominated (F := F) (bound := bound) ?_ ?_ (integrable_G.abs.const_mul _) ?_
  · intro q
    have harg : Continuous (fun z : ℝ => (clampIcc hτ0 q.2, x - (max 0 (q.1 - q.2)) ^ (2 / 3 : ℝ) * z)) :=
      continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
    exact (continuous_G.mul (w.continuous.comp harg)).aestronglyMeasurable
  · intro q; filter_upwards with z
    dsimp only [F, bound]
    let pt := (clampIcc hτ0 q.2, x - (max 0 (q.1 - q.2)) ^ (2 / 3 : ℝ) * z)
    rw [Real.norm_eq_abs, abs_mul, mul_comm ‖w‖]
    have hw : |w pt| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm pt
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  · filter_upwards with z
    have h1 : Continuous (fun q : ℝ × ℝ => clampIcc hτ0 q.2) := (continuous_clampIcc hτ0).comp continuous_snd
    have h2 : Continuous (fun q : ℝ × ℝ => x - (max 0 (q.1 - q.2)) ^ (2 / 3 : ℝ) * z) :=
      continuous_const.sub
        (((continuous_const.max (continuous_fst.sub continuous_snd)).rpow_const fun _ => Or.inr (by norm_num)).mul
          continuous_const)
    exact continuous_const.mul (w.continuous.comp (h1.prodMk h2))

lemma U_eq_nonsingular_duhamel {τ : ℝ} (hτ0 : 0 ≤ τ) {f : ℝ → ℝ} (hf : CInfBounded f)
    {U : ℕ → BCF τ}
    (hU_eq : ∀ n, U n = linPropDeriv hf n +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k)))
    (hU_deriv : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x)
    (n : ℕ) {t : Icc (0 : ℝ) τ} (ht : 0 < (t : ℝ)) (x : ℝ) :
    U n (t, x) = linPropDeriv hf n (t, x) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ z : ℝ, G z * Gnl U n (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z) := by
  have hsum_eval : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k))) (t, x) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * duhamelBilin hτ0 (U k) (U (n - k)) (t, x) := by
    have heval : ∀ (S : Finset ℕ) (F : ℕ → BCF τ), (∑ k ∈ S, F k) (t, x) = ∑ k ∈ S, F k (t, x) := by
      intro S F; classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [heval]
    refine Finset.sum_congr rfl fun k _ => rfl
  have hconv_cont : ∀ w : BCF τ, ContinuousOn
      (fun s : ℝ => ∫ z : ℝ, G z * w (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) (Icc 0 (t : ℝ)) := by
    intro w
    have hc : Continuous (fun s : ℝ =>
        ∫ z : ℝ, G z * w (clampIcc hτ0 s, x - (max 0 ((t : ℝ) - s)) ^ (2 / 3 : ℝ) * z)) :=
      (continuous_conv_G_BCF hτ0 w x).comp (continuous_const.prodMk continuous_id)
    refine hc.continuousOn.congr fun s hs => ?_
    simp only [max_eq_right (sub_nonneg.mpr hs.2)]
  have hconv_int : ∀ w : BCF τ, IntervalIntegrable
      (fun s : ℝ => ∫ z : ℝ, G z * w (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) volume 0 (t : ℝ) :=
    fun w => (hconv_cont w).intervalIntegrable_of_Icc ht.le
  have hconv_G_int : ∀ (w : BCF τ) (s : ℝ), Integrable
      (fun z : ℝ => G z * w (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) volume := by
    intro w s
    refine (integrable_G.abs.const_mul ‖w‖).mono'
      (continuous_G.mul (w.continuous.comp (continuous_const.prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
    filter_upwards with z
    let pt := (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)
    rw [Real.norm_eq_abs, abs_mul, mul_comm ‖w‖]
    have hw : |w pt| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm pt
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have heq_pt := congrArg (fun w : BCF τ => w (t, x)) (hU_eq n)
  rw [BoundedContinuousFunction.add_apply, hsum_eval] at heq_pt
  rw [heq_pt]
  congr 1
  have hterms : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * duhamelBilin hτ0 (U k) (U (n - k)) (t, x) =
      -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        ∫ z : ℝ, G z * ((U (k + 1) * U (n - k) + U k * U (n - k + 1))
          (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) := by
    have h1 : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * duhamelBilin hτ0 (U k) (U (n - k)) (t, x) =
        -(1 / 2 : ℝ) * ((Nat.choose n k : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ),
          ∫ z : ℝ, G z * ((U (k + 1) * U (n - k) + U k * U (n - k + 1))
            (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z))) := by
      intro k _
      rw [duhamelBilin_eq_nonsingular hτ0 (hU_deriv k) (hU_deriv (n - k)) ht x]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro k _
      exact (hconv_int (U (k + 1) * U (n - k) + U k * U (n - k + 1))).const_mul _
  rw [hterms, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Gnl_eq_half_sum U n]
  have hsum_z : -(1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
      ∫ z : ℝ, G z * ((U (k + 1) * U (n - k) + U k * U (n - k + 1))
        (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) =
      ∫ z : ℝ, G z * (-(1 / 2 : ℝ) • ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
        (U (k + 1) * U (n - k) + U k * U (n - k + 1)))
        (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z) := by
    have hmul_sum : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        ∫ z : ℝ, G z * ((U (k + 1) * U (n - k) + U k * U (n - k + 1))
          (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z)) =
        ∫ z : ℝ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
          (G z * ((U (k + 1) * U (n - k) + U k * U (n - k + 1))
            (clampIcc hτ0 s, x - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * z))) := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
      · intro k _; exact (hconv_G_int _ s).const_mul _
    rw [hmul_sum, ← integral_const_mul]
    congr 1; ext z
    have heval_sum : ∀ (S : Finset ℕ) (F : ℕ → BCF τ) (pt : Icc (0 : ℝ) τ × ℝ),
        (∑ k ∈ S, F k) pt = ∑ k ∈ S, F k pt := by
      intro S F pt; classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha _ => simp [Finset.sum_insert ha]
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
    rw [heval_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]; ring
  exact hsum_z

def flDom (A B y : ℝ) : ℝ :=
  if y ≤ 1 then 2 * B * y ^ (-(1 / 2 : ℝ)) else 4 * A * y ^ (-(5 / 2 : ℝ))

lemma integrableOn_flDom (A B : ℝ) : IntegrableOn (flDom A B) (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 1; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h0 : IntegrableOn (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntegrableOn (fun y : ℝ => (2 * B) * y ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
      h0.const_mul (2 * B)
    exact h1.congr_fun (fun y hy => by simp [flDom, hy.2]) measurableSet_Ioc
  · have h2 : IntegrableOn (fun y : ℝ => (4 * A) * y ^ (-(5 / 2 : ℝ))) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) (by norm_num)).const_mul (4 * A)
    exact h2.congr_fun (fun y hy => by simp [flDom, not_le.mpr (show (1 : ℝ) < y from hy)]) measurableSet_Ioi

lemma integral_flDom_le (A B : ℝ) :
    ∫ y in Ioi (0 : ℝ), flDom A B y ≤ 4 * B + (8 / 3 : ℝ) * A := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 1; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
  have hint := integrableOn_flDom A B
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (fun y hy => hy.1)) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h1 : ∫ y in Ioc (0 : ℝ) 1, flDom A B y = 4 * B := by
    have hcongr : ∫ y in Ioc (0 : ℝ) 1, flDom A B y = ∫ y in Ioc (0 : ℝ) 1, (2 * B) * y ^ (-(1 / 2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy => by simp [flDom, hy.2]
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2)))]
    have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [he, Real.one_rpow, Real.zero_rpow (by norm_num)]; ring
  have h2 : ∫ y in Ioi (1 : ℝ), flDom A B y = (8 / 3 : ℝ) * A := by
    have hcongr : ∫ y in Ioi (1 : ℝ), flDom A B y = ∫ y in Ioi (1 : ℝ), (4 * A) * y ^ (-(5 / 2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by simp [flDom, not_le.mpr (show (1 : ℝ) < y from hy)]
    rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one]
    have he : -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) := by norm_num
    rw [he, Real.one_rpow]; ring
  rw [h1, h2]

lemma abs_fracLap_integrand_le_flDom {f f' f'' : ℝ → ℝ} {A B : ℝ}
    (hf1 : ∀ z, HasDerivAt f (f' z) z) (hf2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hA : ∀ z, |f z| ≤ A) (hB : ∀ z, |f'' z| ≤ B) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    |(2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))| ≤ flDom A B y := by
  dsimp only [flDom]
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hy _)]
  split_ifs with hle
  · have hsd := second_diff_boundK (a := x - 1) (b := x + 1) (x := x)
      (fun z _ => hf1 z) (fun z _ => hf2 z) (fun z _ => hB z) hy (by linarith) (by linarith)
    calc |2 * f x - f (x + y) - f (x - y)| / y ^ (1 + (3 / 2 : ℝ))
        ≤ (2 * B * y ^ 2) / y ^ (1 + (3 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hsd (Real.rpow_nonneg hy.le _)
      _ = 2 * B * y ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy]; norm_num
  · have htri : |2 * f x - f (x + y) - f (x - y)| ≤ 4 * A := by
      calc |2 * f x - f (x + y) - f (x - y)|
          ≤ |2 * f x - f (x + y)| + |f (x - y)| := abs_sub _ _
        _ ≤ (|2 * f x| + |f (x + y)|) + |f (x - y)| := by gcongr; exact abs_sub _ _
        _ = 2 * |f x| + |f (x + y)| + |f (x - y)| := by rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 2 * A + A + A := by linarith [hA x, hA (x + y), hA (x - y)]
        _ = 4 * A := by ring
    calc |2 * f x - f (x + y) - f (x - y)| / y ^ (1 + (3 / 2 : ℝ))
        ≤ (4 * A) / y ^ (1 + (3 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right htri (Real.rpow_nonneg hy.le _)
      _ = 4 * A * y ^ (-(5 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hy.le]; norm_num

lemma abs_fracLap_le_of_C2b {f f' f'' : ℝ → ℝ} {A B : ℝ}
    (hf1 : ∀ z, HasDerivAt f (f' z) z) (hf2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hA : ∀ z, |f z| ≤ A) (hB : ∀ z, |f'' z| ≤ B) (x : ℝ) :
    |fractionalLaplacian (3 / 2) f x| ≤ (4 * B + (8 / 3 : ℝ) * A) / denom32K := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf1 z).continuousAt
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (volume.restrict (Ioi 0)) := by
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · exact ((continuous_const.sub (hf_cont.comp (continuous_const.add continuous_id))).sub
        (hf_cont.comp (continuous_const.sub continuous_id))).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  have hint : IntegrableOn (fun y : ℝ => (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume := by
    refine (integrableOn_flDom A B).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom hf1 hf2 hA hB x hy
  unfold fractionalLaplacian
  change |(∫ y in Ioi (0 : ℝ), (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K| ≤ _
  rw [abs_div, abs_of_pos denom32K_pos]
  refine div_le_div_of_nonneg_right ?_ denom32K_pos.le
  calc |∫ y in Ioi (0 : ℝ), (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))|
      ≤ ∫ y in Ioi (0 : ℝ), |(2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioi (0 : ℝ), flDom A B y :=
        setIntegral_mono_on hint.abs (integrableOn_flDom A B) measurableSet_Ioi
          fun y hy => abs_fracLap_integrand_le_flDom hf1 hf2 hA hB x hy
    _ ≤ 4 * B + (8 / 3 : ℝ) * A := integral_flDom_le A B

def flBCFfun {τ : ℝ} (w : BCF τ) (p : Icc (0 : ℝ) τ × ℝ) : ℝ :=
  fractionalLaplacian (3 / 2) (fun y => w (p.1, y)) p.2

lemma continuous_flBCFfun {τ : ℝ} {w w' w'' : BCF τ}
    (hw1 : ∀ t x, HasDerivAt (fun y => w (t, y)) (w' (t, x)) x)
    (hw2 : ∀ t x, HasDerivAt (fun y => w' (t, y)) (w'' (t, x)) x) :
    Continuous (flBCFfun w) := by
  unfold flBCFfun fractionalLaplacian
  change Continuous (fun p : Icc (0 : ℝ) τ × ℝ =>
    (∫ y in Ioi (0 : ℝ), (2 * w (p.1, p.2) - w (p.1, p.2 + y) - w (p.1, p.2 - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K)
  refine Continuous.div_const ?_ denom32K
  let F : (Icc (0 : ℝ) τ × ℝ) → ℝ → ℝ := fun p y =>
    (2 * w (p.1, p.2) - w (p.1, p.2 + y) - w (p.1, p.2 - y)) / y ^ (1 + (3 / 2 : ℝ))
  refine continuous_of_dominated (F := F) (bound := flDom ‖w‖ ‖w''‖) ?_ ?_
    (integrableOn_flDom ‖w‖ ‖w''‖) ?_
  · intro p
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · have hc0 : Continuous (fun y : ℝ => w (p.1, p.2 + y)) :=
        w.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      have hc1 : Continuous (fun y : ℝ => w (p.1, p.2 - y)) :=
        w.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact ((continuous_const.sub hc0).sub hc1).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom (hw1 p.1) (hw2 p.1)
      (fun z => by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (p.1, z))
      (fun z => by simpa [Real.norm_eq_abs] using w''.norm_coe_le_norm (p.1, z)) p.2 hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have h1 : Continuous (fun p : Icc (0 : ℝ) τ × ℝ => w (p.1, p.2 + y)) :=
      w.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have h2 : Continuous (fun p : Icc (0 : ℝ) τ × ℝ => w (p.1, p.2 - y)) :=
      w.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact (((continuous_const.mul w.continuous).sub h1).sub h2).div_const _

def flBCF {τ : ℝ} {w w' w'' : BCF τ}
    (hw1 : ∀ t x, HasDerivAt (fun y => w (t, y)) (w' (t, x)) x)
    (hw2 : ∀ t x, HasDerivAt (fun y => w' (t, y)) (w'' (t, x)) x) : BCF τ :=
  mkBCF (flBCFfun w) (continuous_flBCFfun hw1 hw2) ((4 * ‖w''‖ + (8 / 3 : ℝ) * ‖w‖) / denom32K)
    fun p => abs_fracLap_le_of_C2b (hw1 p.1) (hw2 p.1)
      (fun z => by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (p.1, z))
      (fun z => by simpa [Real.norm_eq_abs] using w''.norm_coe_le_norm (p.1, z)) p.2

@[simp]
lemma flBCF_apply {τ : ℝ} {w w' w'' : BCF τ}
    (hw1 : ∀ t x, HasDerivAt (fun y => w (t, y)) (w' (t, x)) x)
    (hw2 : ∀ t x, HasDerivAt (fun y => w' (t, y)) (w'' (t, x)) x) (p : Icc (0 : ℝ) τ × ℝ) :
    flBCF hw1 hw2 p = flBCFfun w p := rfl

lemma hasDerivAt_fl_x {τ : ℝ} {w w' w'' w''' : BCF τ}
    (hw1 : ∀ t x, HasDerivAt (fun y => w (t, y)) (w' (t, x)) x)
    (hw2 : ∀ t x, HasDerivAt (fun y => w' (t, y)) (w'' (t, x)) x)
    (hw3 : ∀ t x, HasDerivAt (fun y => w'' (t, y)) (w''' (t, x)) x)
    (t : Icc (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt (fun z => flBCFfun w (t, z)) (flBCFfun w' (t, x)) x := by
  unfold flBCFfun fractionalLaplacian
  change HasDerivAt (fun z => (∫ y in Ioi (0 : ℝ), (2 * w (t, z) - w (t, z + y) - w (t, z - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K)
    ((∫ y in Ioi (0 : ℝ), (2 * w' (t, x) - w' (t, x + y) - w' (t, x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K) x
  refine HasDerivAt.div_const ?_ denom32K
  let F : ℝ → ℝ → ℝ := fun z y => (2 * w (t, z) - w (t, z + y) - w (t, z - y)) / y ^ (1 + (3 / 2 : ℝ))
  let F' : ℝ → ℝ → ℝ := fun z y => (2 * w' (t, z) - w' (t, z + y) - w' (t, z - y)) / y ^ (1 + (3 / 2 : ℝ))
  have hmeas_F : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z => by
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · have hc1 : Continuous (fun y : ℝ => w (t, z + y)) :=
        w.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      have hc2 : Continuous (fun y : ℝ => w (t, z - y)) :=
        w.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact ((continuous_const.sub hc1).sub hc2).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  have hF_int : Integrable (F x) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_flDom ‖w‖ ‖w''‖).mono' (hmeas_F x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom (hw1 t) (hw2 t)
      (fun z => by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (t, z))
      (fun z => by simpa [Real.norm_eq_abs] using w''.norm_coe_le_norm (t, z)) x hy
  have hmeas_F' : AEStronglyMeasurable (F' x) (volume.restrict (Ioi 0)) := by
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · have hc1 : Continuous (fun y : ℝ => w' (t, x + y)) :=
        w'.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      have hc2 : Continuous (fun y : ℝ => w' (t, x - y)) :=
        w'.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact ((continuous_const.sub hc1).sub hc2).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := flDom ‖w'‖ ‖w'''‖)
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall hmeas_F) hF_int hmeas_F' ?_
    (integrableOn_flDom ‖w'‖ ‖w'''‖) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro z _
    rw [Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom (hw2 t) (hw3 t)
      (fun u => by simpa [Real.norm_eq_abs] using w'.norm_coe_le_norm (t, u))
      (fun u => by simpa [Real.norm_eq_abs] using w'''.norm_coe_le_norm (t, u)) z hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    intro z _
    have h1 := (hw1 t z).const_mul 2
    have h2 : HasDerivAt (fun r => w (t, r + y)) (w' (t, z + y)) z := by
      have h := (hw1 t (z + y)).comp z ((hasDerivAt_id z).add_const y)
      rw [Function.comp_def, mul_one] at h; exact h
    have h3 : HasDerivAt (fun r => w (t, r - y)) (w' (t, z - y)) z := by
      have h := (hw1 t (z - y)).comp z ((hasDerivAt_id z).sub_const y)
      rw [Function.comp_def, mul_one] at h; exact h
    exact ((h1.sub h2).sub h3).div_const _

lemma hasDerivAt_fl_t {τ : ℝ} (hτ0 : 0 ≤ τ) {w wx wxx wt wtx wtxx : BCF τ}
    (hwx : ∀ t x, HasDerivAt (fun y => w (t, y)) (wx (t, x)) x)
    (hwxx : ∀ t x, HasDerivAt (fun y => wx (t, y)) (wxx (t, x)) x)
    (hwt : ∀ s ∈ Ioo (0 : ℝ) τ, ∀ x, HasDerivAt (fun r => w (clampIcc hτ0 r, x)) (wt (clampIcc hτ0 s, x)) s)
    (hwtx : ∀ t x, HasDerivAt (fun y => wt (t, y)) (wtx (t, x)) x)
    (hwtxx : ∀ t x, HasDerivAt (fun y => wtx (t, y)) (wtxx (t, x)) x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt (fun r => flBCFfun w (clampIcc hτ0 r, x)) (flBCFfun wt (clampIcc hτ0 t, x)) t := by
  unfold flBCFfun fractionalLaplacian
  change HasDerivAt (fun r => (∫ y in Ioi (0 : ℝ), (2 * w (clampIcc hτ0 r, x) -
      w (clampIcc hτ0 r, x + y) - w (clampIcc hτ0 r, x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K)
    ((∫ y in Ioi (0 : ℝ), (2 * wt (clampIcc hτ0 t, x) -
      wt (clampIcc hτ0 t, x + y) - wt (clampIcc hτ0 t, x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K) t
  refine HasDerivAt.div_const ?_ denom32K
  let F : ℝ → ℝ → ℝ := fun r y =>
    (2 * w (clampIcc hτ0 r, x) - w (clampIcc hτ0 r, x + y) - w (clampIcc hτ0 r, x - y)) / y ^ (1 + (3 / 2 : ℝ))
  let F' : ℝ → ℝ → ℝ := fun r y =>
    (2 * wt (clampIcc hτ0 r, x) - wt (clampIcc hτ0 r, x + y) - wt (clampIcc hτ0 r, x - y)) / y ^ (1 + (3 / 2 : ℝ))
  have hmeas_F : ∀ r, AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) := fun r => by
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · have hc1 : Continuous (fun y : ℝ => w (clampIcc hτ0 r, x + y)) :=
        w.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      have hc2 : Continuous (fun y : ℝ => w (clampIcc hτ0 r, x - y)) :=
        w.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact ((continuous_const.sub hc1).sub hc2).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  have hF_int : Integrable (F t) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_flDom ‖w‖ ‖wxx‖).mono' (hmeas_F t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom (hwx (clampIcc hτ0 t)) (hwxx (clampIcc hτ0 t))
      (fun z => by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (clampIcc hτ0 t, z))
      (fun z => by simpa [Real.norm_eq_abs] using wxx.norm_coe_le_norm (clampIcc hτ0 t, z)) x hy
  have hmeas_F' : AEStronglyMeasurable (F' t) (volume.restrict (Ioi 0)) := by
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · have hc1 : Continuous (fun y : ℝ => wt (clampIcc hτ0 t, x + y)) :=
        wt.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      have hc2 : Continuous (fun y : ℝ => wt (clampIcc hτ0 t, x - y)) :=
        wt.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact ((continuous_const.sub hc1).sub hc2).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := flDom ‖wt‖ ‖wtxx‖)
    (isOpen_Ioo.mem_nhds ht) (Eventually.of_forall hmeas_F) hF_int hmeas_F' ?_
    (integrableOn_flDom ‖wt‖ ‖wtxx‖) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro r _
    rw [Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom (hwtx (clampIcc hτ0 r)) (hwtxx (clampIcc hτ0 r))
      (fun z => by simpa [Real.norm_eq_abs] using wt.norm_coe_le_norm (clampIcc hτ0 r, z))
      (fun z => by simpa [Real.norm_eq_abs] using wtxx.norm_coe_le_norm (clampIcc hτ0 r, z)) x hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    intro r hr
    exact ((((hwt r hr x).const_mul 2).sub (hwt r hr (x + y))).sub (hwt r hr (x - y))).div_const _

lemma fl_comm_conv_G {f f' f'' : ℝ → ℝ} {A B : ℝ}
    (hf1 : ∀ z, HasDerivAt f (f' z) z) (hf2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hA : ∀ z, |f z| ≤ A) (hB : ∀ z, |f'' z| ≤ B) (a x : ℝ) :
    fractionalLaplacian (3 / 2) (fun w => ∫ z : ℝ, G z * f (w - a * z)) x =
      ∫ z : ℝ, G z * fractionalLaplacian (3 / 2) f (x - a * z) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf1 z).continuousAt
  have hGf_int : ∀ w : ℝ, Integrable (fun z : ℝ => G z * f (w - a * z)) volume := fun w => by
    refine (integrable_G.abs.const_mul A).mono'
      (continuous_G.mul (hf_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards with z; rw [Real.norm_eq_abs, abs_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
  let F : ℝ × ℝ → ℝ := fun p =>
    G p.2 * ((2 * f (x - a * p.2) - f (x + p.1 - a * p.2) - f (x - p.1 - a * p.2)) / p.1 ^ (1 + (3 / 2 : ℝ)))
  have hF_meas : Measurable F := by
    have hm1 : Measurable fun p : ℝ × ℝ => 2 * f (x - a * p.2) - f (x + p.1 - a * p.2) - f (x - p.1 - a * p.2) :=
      ((measurable_const.mul (hf_cont.measurable.comp (measurable_const.sub (measurable_const.mul measurable_snd)))).sub
        (hf_cont.measurable.comp ((measurable_const.add measurable_fst).sub (measurable_const.mul measurable_snd)))).sub
        (hf_cont.measurable.comp ((measurable_const.sub measurable_fst).sub (measurable_const.mul measurable_snd)))
    have hm2 : Measurable fun p : ℝ × ℝ => p.1 ^ (1 + (3 / 2 : ℝ)) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).measurable.comp measurable_fst
    exact (continuous_G.measurable.comp measurable_snd).mul (hm1.div hm2)
  have hF_prod : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => flDom A B p.1 * |G p.2|) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (integrableOn_flDom A B).mul_prod integrable_G.abs
    refine hdom.mono' hF_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, p.1 ∈ Ioi (0 : ℝ) := by
      have h1 : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)), y ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
        (by filter_upwards [h1] with y hy; exact Eventually.of_forall fun _ => hy)
    filter_upwards [hae] with p hp
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, mul_comm (flDom A B p.1)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : x + p.1 - a * p.2 = (x - a * p.2) + p.1 := by ring
    have h2 : x - p.1 - a * p.2 = (x - a * p.2) - p.1 := by ring
    rw [h1, h2]
    exact abs_fracLap_integrand_le_flDom hf1 hf2 hA hB (x - a * p.2) hp
  unfold fractionalLaplacian
  change (∫ y in Ioi (0 : ℝ), (2 * (∫ z, G z * f (x - a * z)) - (∫ z, G z * f (x + y - a * z)) -
      (∫ z, G z * f (x - y - a * z))) / y ^ (1 + (3 / 2 : ℝ))) / denom32K =
    ∫ z, G z * ((∫ y in Ioi (0 : ℝ), (2 * f (x - a * z) - f (x - a * z + y) - f (x - a * z - y)) /
      y ^ (1 + (3 / 2 : ℝ))) / denom32K)
  have hnum : (∫ y in Ioi (0 : ℝ), (2 * (∫ z, G z * f (x - a * z)) - (∫ z, G z * f (x + y - a * z)) -
      (∫ z, G z * f (x - y - a * z))) / y ^ (1 + (3 / 2 : ℝ))) =
      ∫ y in Ioi (0 : ℝ), ∫ z, F (y, z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have hsub1 : Integrable (fun z => 2 * (G z * f (x - a * z)) - G z * f (x + y - a * z)) volume :=
      ((hGf_int x).const_mul 2).sub (hGf_int (x + y))
    rw [← integral_const_mul, ← integral_sub ((hGf_int x).const_mul 2) (hGf_int (x + y)),
      ← integral_sub hsub1 (hGf_int (x - y)), ← integral_div]
    congr 1; ext z; dsimp only [F]; ring
  rw [hnum, integral_integral_swap hF_prod, ← integral_div]
  congr 1; ext z
  dsimp only [F]
  rw [integral_const_mul]
  have heq : ∫ y in Ioi (0 : ℝ), (2 * f (x - a * z) - f (x + y - a * z) - f (x - y - a * z)) / y ^ (1 + (3 / 2 : ℝ)) =
      ∫ y in Ioi (0 : ℝ), (2 * f (x - a * z) - f (x - a * z + y) - f (x - a * z - y)) / y ^ (1 + (3 / 2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have h1 : x + y - a * z = x - a * z + y := by ring
    have h2 : x - y - a * z = x - a * z - y := by ring
    rw [h1, h2]
  rw [heq]; ring

lemma fl_comm_duhamel_integral {τ : ℝ} (hτ0 : 0 ≤ τ) {g g' g'' : BCF τ}
    (hg1 : ∀ t x, HasDerivAt (fun y => g (t, y)) (g' (t, x)) x)
    (hg2 : ∀ t x, HasDerivAt (fun y => g' (t, y)) (g'' (t, x)) x)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    fractionalLaplacian (3 / 2)
      (fun w => ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * g (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) x =
    ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * flBCFfun g (clampIcc hτ0 s, x - (t - s) ^ (2 / 3 : ℝ) * z) := by
  let h : ℝ → ℝ → ℝ := fun s w => ∫ z : ℝ, G z * g (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
  let h' : ℝ → ℝ → ℝ := fun s w => ∫ z : ℝ, G z * g' (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
  let h'' : ℝ → ℝ → ℝ := fun s w => ∫ z : ℝ, G z * g'' (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
  have hh_deriv : ∀ (a a' : BCF τ), (∀ s y, HasDerivAt (fun u => a (s, u)) (a' (s, y)) y) →
      ∀ s w, HasDerivAt (fun u => ∫ z, G z * a (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z))
        (∫ z, G z * a' (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) w := by
    intro a a' ha s w
    let F : ℝ → ℝ → ℝ := fun u z => G z * a (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
    let F' : ℝ → ℝ → ℝ := fun u z => G z * a' (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
    have hF_meas : ∀ u, AEStronglyMeasurable (F u) volume := fun u =>
      (continuous_G.mul (a.continuous.comp (continuous_const.prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
    have hF_int : Integrable (F w) volume := by
      refine (integrable_G.abs.const_mul ‖a‖).mono' (hF_meas w) ?_
      filter_upwards with z; dsimp only [F]
      let pt := (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
      rw [Real.norm_eq_abs, abs_mul, mul_comm ‖a‖]
      have ha_bd : |a pt| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm pt
      exact mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _)
    have hF'_meas : AEStronglyMeasurable (F' w) volume :=
      (continuous_G.mul (a'.continuous.comp (continuous_const.prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun z => ‖a'‖ * |G z|) (Metric.ball_mem_nhds w zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas ?_ (integrable_G.abs.const_mul ‖a'‖) ?_).2
    · filter_upwards with z; intro u _
      dsimp only [F']
      let pt := (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
      rw [Real.norm_eq_abs, abs_mul, mul_comm ‖a'‖]
      have ha'_bd : |a' pt| ≤ ‖a'‖ := by simpa [Real.norm_eq_abs] using a'.norm_coe_le_norm pt
      exact mul_le_mul_of_nonneg_left ha'_bd (abs_nonneg _)
    · filter_upwards with z; intro u _
      have hsub : HasDerivAt (fun r => r - (t - s) ^ (2 / 3 : ℝ) * z) 1 u := by
        simpa using (hasDerivAt_id u).sub_const ((t - s) ^ (2 / 3 : ℝ) * z)
      have hc := (ha (clampIcc hτ0 s) (u - (t - s) ^ (2 / 3 : ℝ) * z)).comp u hsub
      simpa [F, F'] using hc.const_mul (G z)
  have hh_bd : ∀ (a : BCF τ) s w, |∫ z, G z * a (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)| ≤ normG * ‖a‖ := by
    intro a s w
    have hint : Integrable (fun z => G z * a (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) volume := by
      refine (integrable_G.abs.const_mul ‖a‖).mono'
        (continuous_G.mul (a.continuous.comp (continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
      filter_upwards with z
      let pt := (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
      rw [Real.norm_eq_abs, abs_mul, mul_comm ‖a‖]
      have ha_bd : |a pt| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm pt
      exact mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _)
    calc |∫ z, G z * a (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)|
        ≤ ∫ z, |G z * a (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, |G z| * ‖a‖ := integral_mono hint.abs (integrable_G.abs.mul_const _) fun z => by
          let pt := (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
          rw [abs_mul]
          have ha_bd : |a pt| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm pt
          exact mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _)
      _ = normG * ‖a‖ := integral_mul_const _ _
  have hh_cont_joint : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Ioc 0 t ×ˢ univ) := by
    have hcont : Continuous (fun q : ℝ × ℝ => ∫ z : ℝ, G z * g (clampIcc hτ0 q.1, q.2 - (max 0 (t - q.1)) ^ (2 / 3 : ℝ) * z)) := by
      let F : (ℝ × ℝ) → ℝ → ℝ := fun q z => G z * g (clampIcc hτ0 q.1, q.2 - (max 0 (t - q.1)) ^ (2 / 3 : ℝ) * z)
      refine continuous_of_dominated (F := F) (bound := fun z => ‖g‖ * |G z|) ?_ ?_ (integrable_G.abs.const_mul _) ?_
      · intro q
        exact (continuous_G.mul (g.continuous.comp (continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
      · intro q; filter_upwards with z; dsimp only [F]
        let pt := (clampIcc hτ0 q.1, q.2 - (max 0 (t - q.1)) ^ (2 / 3 : ℝ) * z)
        rw [Real.norm_eq_abs, abs_mul, mul_comm ‖g‖]
        have hg_bd : |g pt| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm pt
        exact mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _)
      · filter_upwards with z
        exact continuous_const.mul (g.continuous.comp
          (((continuous_clampIcc hτ0).comp continuous_fst).prodMk
            (continuous_snd.sub (((continuous_const.max (continuous_const.sub continuous_fst)).rpow_const
              fun _ => Or.inr (by norm_num)).mul continuous_const))))
    refine hcont.continuousOn.congr fun p hp => ?_
    dsimp only [h]
    rw [max_eq_right (sub_nonneg.mpr hp.1.2)]
  have hh_int_s : ∀ w : ℝ, IntegrableOn (fun s => h s w) (Ioc 0 t) volume := fun w => by
    have hc : ContinuousOn (fun s => h s w) (Ioc 0 t) :=
      hh_cont_joint.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, trivial⟩
    refine (integrableOn_const (C := normG * ‖g‖) (hs := measure_Ioc_lt_top.ne)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards with s; rw [Real.norm_eq_abs]; exact hh_bd g s w
  let F : ℝ × ℝ → ℝ := fun p => (2 * h p.2 x - h p.2 (x + p.1) - h p.2 (x - p.1)) / p.1 ^ (1 + (3 / 2 : ℝ))
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    have hcont : ContinuousOn F (Ioi (0 : ℝ) ×ˢ Ioc (0 : ℝ) t) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · have h0 : ContinuousOn (fun p : ℝ × ℝ => h p.2 x) (Ioi 0 ×ˢ Ioc 0 t) :=
          hh_cont_joint.comp (continuous_snd.prodMk continuous_const).continuousOn fun p hp => ⟨hp.2, trivial⟩
        have h1 : ContinuousOn (fun p : ℝ × ℝ => h p.2 (x + p.1)) (Ioi 0 ×ˢ Ioc 0 t) :=
          hh_cont_joint.comp (continuous_snd.prodMk (continuous_const.add continuous_fst)).continuousOn fun p hp => ⟨hp.2, trivial⟩
        have h2 : ContinuousOn (fun p : ℝ × ℝ => h p.2 (x - p.1)) (Ioi 0 ×ˢ Ioc 0 t) :=
          hh_cont_joint.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst)).continuousOn fun p hp => ⟨hp.2, trivial⟩
        exact ((continuousOn_const.mul h0).sub h1).sub h2
      · exact (continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1))
      · intro p hp; exact (Real.rpow_pos_of_pos hp.1 _).ne'
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  have hF_prod : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => flDom (normG * ‖g‖) (normG * ‖g''‖) p.1 * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) t))) :=
      (integrableOn_flDom (normG * ‖g‖) (normG * ‖g''‖)).mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono' hF_meas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) t)), p.1 ∈ Ioi (0 : ℝ) := by
      have h1 : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)), y ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
        (by filter_upwards [h1] with y hy; exact Eventually.of_forall fun _ => hy)
    filter_upwards [hae] with p hp
    dsimp only [F]; rw [mul_one, Real.norm_eq_abs]
    exact abs_fracLap_integrand_le_flDom (hh_deriv g g' hg1 p.2) (hh_deriv g' g'' hg2 p.2)
      (hh_bd g p.2) (hh_bd g'' p.2) x hp
  unfold fractionalLaplacian
  change (∫ y in Ioi (0 : ℝ), (2 * (∫ s in (0 : ℝ)..t, h s x) - (∫ s in (0 : ℝ)..t, h s (x + y)) -
      (∫ s in (0 : ℝ)..t, h s (x - y))) / y ^ (1 + (3 / 2 : ℝ))) / denom32K =
    ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * flBCFfun g (clampIcc hτ0 s, x - (t - s) ^ (2 / 3 : ℝ) * z)
  have hnum : (∫ y in Ioi (0 : ℝ), (2 * (∫ s in (0 : ℝ)..t, h s x) - (∫ s in (0 : ℝ)..t, h s (x + y)) -
      (∫ s in (0 : ℝ)..t, h s (x - y))) / y ^ (1 + (3 / 2 : ℝ))) =
      ∫ y in Ioi (0 : ℝ), ∫ s in Ioc (0 : ℝ) t, F (y, s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp_rw [intervalIntegral.integral_of_le ht.le]
    have hsub1 : IntegrableOn (fun s => 2 * h s x - h s (x + y)) (Ioc 0 t) volume :=
      ((hh_int_s x).const_mul 2).sub (hh_int_s (x + y))
    rw [← integral_const_mul, ← integral_sub ((hh_int_s x).const_mul 2) (hh_int_s (x + y)),
      ← integral_sub hsub1 (hh_int_s (x - y)), ← integral_div]
  rw [hnum, integral_integral_swap hF_prod, ← integral_div, intervalIntegral.integral_of_le ht.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  have hfl_eq := fl_comm_conv_G (hg1 (clampIcc hτ0 s)) (hg2 (clampIcc hτ0 s))
    (fun z => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (clampIcc hτ0 s, z))
    (fun z => by simpa [Real.norm_eq_abs] using g''.norm_coe_le_norm (clampIcc hτ0 s, z))
    ((t - s) ^ (2 / 3 : ℝ)) x
  exact hfl_eq

lemma hasDerivAt_duhamel_integral {τ : ℝ} (hτ0 : 0 ≤ τ) {g g' g'' : BCF τ}
    (hg1 : ∀ t x, HasDerivAt (fun y => g (t, y)) (g' (t, x)) x)
    (hg2 : ∀ t x, HasDerivAt (fun y => g' (t, y)) (g'' (t, x)) x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt
      (fun r => ∫ s in (0 : ℝ)..r, ∫ z : ℝ, G z * g (clampIcc hτ0 s, x - (r - s) ^ (2 / 3 : ℝ) * z))
      (g (clampIcc hτ0 t, x) -
        ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * flBCFfun g (clampIcc hτ0 s, x - (t - s) ^ (2 / 3 : ℝ) * z)) t := by
  let Φ : ℝ → ℝ → ℝ := fun r s =>
    ∫ z : ℝ, G z * g (clampIcc hτ0 s, x - (max 0 (r - s)) ^ (2 / 3 : ℝ) * z)
  let Ψ : ℝ → ℝ → ℝ := fun r s =>
    -(∫ z : ℝ, G z * flBCFfun g (clampIcc hτ0 s, x - (max 0 (r - s)) ^ (2 / 3 : ℝ) * z))
  let J : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, Φ r s
  let L : ℝ := g (clampIcc hτ0 t, x) + ∫ s in (0 : ℝ)..t, Ψ t s
  have hΦ_cont : Continuous (Function.uncurry Φ) := continuous_conv_G_BCF hτ0 g x
  have hΦ_eq_on : ∀ r ≥ 0, J r = ∫ s in (0 : ℝ)..r, ∫ z : ℝ, G z * g (clampIcc hτ0 s, x - (r - s) ^ (2 / 3 : ℝ) * z) := by
    intro r hr
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr] at hs
    dsimp only [Φ]; rw [max_eq_right (sub_nonneg.mpr hs.2)]
  have hL_eq : L = g (clampIcc hτ0 t, x) -
      ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * flBCFfun g (clampIcc hτ0 s, x - (t - s) ^ (2 / 3 : ℝ) * z) := by
    dsimp only [L, Ψ]
    rw [intervalIntegral.integral_neg, sub_eq_add_neg]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1.le] at hs
    rw [max_eq_right (sub_nonneg.mpr hs.2)]
  have hΦ_tt : Φ t t = g (clampIcc hτ0 t, x) := by
    simp [Φ, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), integral_mul_const, integral_G]
  let M_fl : ℝ := normG * ((4 * ‖g''‖ + (8 / 3 : ℝ) * ‖g‖) / denom32K)
  have hM_fl_nn : 0 ≤ M_fl := mul_nonneg normG_pos.le
    (div_nonneg (by positivity) denom32K_pos.le)
  have hΨ_bd : ∀ r s, |Ψ r s| ≤ M_fl := by
    intro r s
    dsimp only [Ψ]
    rw [abs_neg]
    let flg := flBCF hg1 hg2
    have hflg_bd : ∀ pt, |flBCFfun g pt| ≤ (4 * ‖g''‖ + (8 / 3 : ℝ) * ‖g‖) / denom32K := fun pt =>
      abs_fracLap_le_of_C2b (hg1 pt.1) (hg2 pt.1)
        (fun z => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (pt.1, z))
        (fun z => by simpa [Real.norm_eq_abs] using g''.norm_coe_le_norm (pt.1, z)) pt.2
    have hint : Integrable (fun z => G z * flBCFfun g (clampIcc hτ0 s, x - (max 0 (r - s)) ^ (2 / 3 : ℝ) * z)) volume := by
      refine (integrable_G.abs.const_mul ((4 * ‖g''‖ + (8 / 3 : ℝ) * ‖g‖) / denom32K)).mono'
        (continuous_G.mul ((continuous_flBCFfun hg1 hg2).comp
          (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, mul_comm ((4 * ‖g''‖ + (8 / 3 : ℝ) * ‖g‖) / denom32K)]
      exact mul_le_mul_of_nonneg_left (hflg_bd _) (abs_nonneg _)
    calc |∫ z, G z * flBCFfun g (clampIcc hτ0 s, x - (max 0 (r - s)) ^ (2 / 3 : ℝ) * z)|
        ≤ ∫ z, |G z * flBCFfun g (clampIcc hτ0 s, x - (max 0 (r - s)) ^ (2 / 3 : ℝ) * z)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, |G z| * ((4 * ‖g''‖ + (8 / 3 : ℝ) * ‖g‖) / denom32K) :=
          integral_mono hint.abs (integrable_G.abs.mul_const _) fun z => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hflg_bd _) (abs_nonneg _)
      _ = M_fl := integral_mul_const _ _
  have hΦ_deriv_r : ∀ s r : ℝ, s < r → HasDerivAt (fun u => Φ u s) (Ψ r s) r := by
    intro s r hsr
    have h0 := conv_K_hasDerivAt_t (hg1 (clampIcc hτ0 s)) (hg2 (clampIcc hτ0 s))
      (fun z => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (clampIcc hτ0 s, z))
      (fun z => by simpa [Real.norm_eq_abs] using g''.norm_coe_le_norm (clampIcc hτ0 s, z))
      (sub_pos.mpr hsr) x
    have hsub : HasDerivAt (fun u => u - s) 1 r := by simpa using (hasDerivAt_id r).sub_const s
    have hcomp := h0.comp r hsub
    rw [mul_one] at hcomp
    have hev : (fun u => Φ u s) =ᶠ[𝓝 r] fun u => ∫ z, G z * g (clampIcc hτ0 s, x - (u - s) ^ (2 / 3 : ℝ) * z) := by
      filter_upwards [Ioi_mem_nhds hsr] with u hu
      dsimp only [Φ]; rw [max_eq_right (sub_nonneg.mpr hu.le)]
    have h1 := hcomp.congr_of_eventuallyEq hev
    refine h1.congr_deriv ?_
    dsimp only [Ψ, flBCFfun]; rw [max_eq_right (sub_nonneg.mpr hsr.le)]
  have hΦ_lip : ∀ s r1 r2 : ℝ, s < r1 → r1 ≤ r2 → |Φ r2 s - Φ r1 s| ≤ M_fl * (r2 - r1) := by
    intro s r1 r2 hsr1 hr12
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => Φ u s) (f' := fun u => Ψ u s) (s := Icc r1 r2) (C := M_fl)
      (fun u hu => (hΦ_deriv_r s u (lt_of_lt_of_le hsr1 hu.1)).hasDerivWithinAt)
      (fun u _ => by rw [Real.norm_eq_abs]; exact hΨ_bd u s)
      (convex_Icc r1 r2) (left_mem_Icc.mpr hr12) (right_mem_Icc.mpr hr12)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr12)] using hbd
  have hJ_deriv : HasDerivAt J L t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hunion : (Iio (0 : ℝ) ∪ Ioi 0) = ({0} : Set ℝ)ᶜ := by
      ext h; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact lt_or_lt_iff_ne
    have hnhds : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union, hunion]
    rw [hnhds, tendsto_sup]
    have hΨ_cont : Continuous (Function.uncurry Ψ) :=
      (continuous_conv_G_BCF hτ0 (flBCF hg1 hg2) x).neg
    have hΨ_int_t : IntegrableOn (fun s => Ψ t s) (Ioc 0 t) volume :=
      ((hΨ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    constructor
    · have htail_neg : Tendsto (fun h : ℝ => h⁻¹ * -(∫ s in (t + h)..t, Φ t s)) (𝓝[<] 0) (𝓝 (Φ t t)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hcont_at : ContinuousAt (Function.uncurry Φ) (t, t) := hΦ_cont.continuousAt
        rw [Metric.continuousAt_iff] at hcont_at
        obtain ⟨δ, hδ, hδ_ball⟩ := hcont_at (ε / 2) (by linarith)
        filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with h hh
        have hneg : h < 0 := hh.2
        have hlt : |h| < δ := by rw [abs_of_neg hneg]; linarith [hh.1]
        rw [Real.dist_eq]
        have hrew : h⁻¹ * -(∫ s in (t + h)..t, Φ t s) - Φ t t =
            (-h)⁻¹ * ∫ s in (t + h)..t, (Φ t s - Φ t t) := by
          have hconst : ∫ _ in (t + h)..t, Φ t t = (-h) * Φ t t := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hc1 : IntervalIntegrable (fun s => Φ t s) volume (t + h) t :=
            (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [intervalIntegral.integral_sub hc1 intervalIntegrable_const, hconst]
          field_simp [hneg.ne]; ring
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < -h))]
        have habs_int : |∫ s in (t + h)..t, (Φ t s - Φ t t)| ≤ (ε / 2) * (-h) := by
          have hle : t + h ≤ t := by linarith
          calc |∫ s in (t + h)..t, (Φ t s - Φ t t)|
              ≤ ∫ s in (t + h)..t, |Φ t s - Φ t t| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ _ in (t + h)..t, (ε / 2) := by
                refine intervalIntegral.integral_mono_on hle
                  (((hΦ_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs.intervalIntegrable _ _)
                  intervalIntegrable_const fun s hs => ?_
                have hdist : dist (t, s) (t, t) < δ := by
                  rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
                  rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1, hh.1]
                exact (le_of_lt (by simpa [Real.dist_eq] using hδ_ball hdist))
            _ = (ε / 2) * (-h) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hmul : (-h)⁻¹ * ((ε / 2) * (-h)) = ε / 2 := by field_simp [hneg.ne]
        calc (-h)⁻¹ * |∫ s in (t + h)..t, (Φ t s - Φ t t)|
            ≤ (-h)⁻¹ * ((ε / 2) * (-h)) := mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr (by linarith))
          _ = ε / 2 := hmul
          _ < ε := by linarith
      have hbulk_neg : Tendsto (fun h : ℝ => h⁻¹ * ∫ s in (0 : ℝ)..(t + h), (Φ (t + h) s - Φ t s))
          (𝓝[<] 0) (𝓝 (∫ s in (0 : ℝ)..t, Ψ t s)) := by
        rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        let Gfn : ℝ → ℝ → ℝ := fun h s => (Ioo (0 : ℝ) (t + h)).indicator (fun s => h⁻¹ * (Φ (t + h) s - Φ t s)) s
        have hev_eq : (fun h : ℝ => h⁻¹ * ∫ s in (0 : ℝ)..(t + h), (Φ (t + h) s - Φ t s)) =ᶠ[𝓝[<] 0]
            fun h => ∫ s in Ioo (0 : ℝ) t, Gfn h s := by
          filter_upwards [Ioo_mem_nhdsLT (show -t < 0 by linarith [ht.1])] with h hh
          have hth_pos : 0 < t + h := by linarith [hh.1]
          have hsub : Ioo (0 : ℝ) (t + h) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (by linarith [hh.2])
          rw [intervalIntegral.integral_of_le hth_pos.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
            ← integral_const_mul]
          dsimp only [Gfn]
          rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
        refine (tendsto_integral_filter_of_dominated_convergence (fun _ => M_fl) ?_ ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_).congr' hev_eq.symm
        · refine Eventually.of_forall fun h => ?_
          have hc : Continuous (fun s => h⁻¹ * (Φ (t + h) s - Φ t s)) :=
            continuous_const.mul ((hΦ_cont.comp (continuous_const.prodMk continuous_id)).sub
              (hΦ_cont.comp (continuous_const.prodMk continuous_id)))
          exact hc.aestronglyMeasurable.indicator measurableSet_Ioo
        · filter_upwards [self_mem_nhdsWithin] with h hh
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          dsimp only [Gfn]
          by_cases hs : s ∈ Ioo (0 : ℝ) (t + h)
          · rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_neg hh]
            have hth_lt : t + h < t := by linarith [show h < 0 from hh]
            have hlip := hΦ_lip s (t + h) t hs.2 hth_lt.le
            rw [abs_sub_comm (Φ (t + h) s)]
            have h1 : t - (t + h) = -h := by ring
            rw [h1] at hlip
            calc (-h)⁻¹ * |Φ t s - Φ (t + h) s| ≤ (-h)⁻¹ * (M_fl * (-h)) :=
                  mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (by linarith [show h < 0 from hh]))
              _ = M_fl := by field_simp [(show h < 0 from hh).ne]
          · rw [Set.indicator_of_notMem hs, norm_zero]; exact hM_fl_nn
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hder := (hasDerivAt_iff_tendsto_slope_zero.mp (hΦ_deriv_r s t hs.2)).mono_left
            (nhdsWithin_mono 0 (fun h hh => ne_of_lt hh))
          refine hder.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (show s - t < 0 by linarith [hs.2])] with h hh
          have hmem : s ∈ Ioo (0 : ℝ) (t + h) := ⟨hs.1, by linarith [hh.1]⟩
          simp [Gfn, Set.indicator_of_mem hmem, smul_eq_mul]
      have hsplit_neg : (fun h : ℝ => h⁻¹ • (J (t + h) - J t)) =ᶠ[𝓝[<] 0]
          fun h => h⁻¹ * -(∫ s in (t + h)..t, Φ t s) + h⁻¹ * ∫ s in (0 : ℝ)..(t + h), (Φ (t + h) s - Φ t s) := by
        filter_upwards [Ioo_mem_nhdsLT (show -t < 0 by linarith [ht.1])] with h hh
        have hth : 0 < t + h := by linarith [hh.1]
        have hc1 : IntervalIntegrable (fun s => Φ (t + h) s) volume 0 (t + h) :=
          (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hc2 : IntervalIntegrable (fun s => Φ t s) volume 0 (t + h) :=
          (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hc3 : IntervalIntegrable (fun s => Φ t s) volume (t + h) t :=
          (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hJt : J t = (∫ s in (0 : ℝ)..(t + h), Φ t s) + ∫ s in (t + h)..t, Φ t s :=
          (intervalIntegral.integral_add_adjacent_intervals hc2 hc3).symm
        rw [smul_eq_mul, hJt]
        dsimp only [J]
        rw [intervalIntegral.integral_sub hc1 hc2]
        ring
      have hcomb := (htail_neg.add hbulk_neg).congr' hsplit_neg.symm
      rwa [hΦ_tt] at hcomb
    · have htail_pos : Tendsto (fun h : ℝ => h⁻¹ * ∫ s in t..(t + h), Φ (t + h) s) (𝓝[>] 0) (𝓝 (Φ t t)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hcont_at : ContinuousAt (Function.uncurry Φ) (t, t) := hΦ_cont.continuousAt
        rw [Metric.continuousAt_iff] at hcont_at
        obtain ⟨δ, hδ, hδ_ball⟩ := hcont_at (ε / 2) (by linarith)
        filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
        have hpos : 0 < h := hh.1
        rw [Real.dist_eq]
        have hrew : (h⁻¹ * ∫ s in t..(t + h), Φ (t + h) s) - Φ t t =
            h⁻¹ * ∫ s in t..(t + h), (Φ (t + h) s - Φ t t) := by
          have hconst : ∫ _ in t..(t + h), Φ t t = h * Φ t t := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hc1 : IntervalIntegrable (fun s => Φ (t + h) s) volume t (t + h) :=
            (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [intervalIntegral.integral_sub hc1 intervalIntegrable_const, hconst]
          field_simp [hpos.ne']
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        have habs_int : |∫ s in t..(t + h), (Φ (t + h) s - Φ t t)| ≤ (ε / 2) * h := by
          have hle : t ≤ t + h := by linarith
          calc |∫ s in t..(t + h), (Φ (t + h) s - Φ t t)|
              ≤ ∫ s in t..(t + h), |Φ (t + h) s - Φ t t| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ _ in t..(t + h), (ε / 2) := by
                refine intervalIntegral.integral_mono_on hle
                  (((hΦ_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs.intervalIntegrable _ _)
                  intervalIntegrable_const fun s hs => ?_
                have hdist : dist (t + h, s) (t, t) < δ := by
                  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
                  refine max_lt ?_ ?_
                  · rw [show t + h - t = h by ring, abs_of_pos hpos]; exact hh.2
                  · rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2, hh.2]
                exact le_of_lt (by simpa [Real.dist_eq] using hδ_ball hdist)
            _ = (ε / 2) * h := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hmul : h⁻¹ * ((ε / 2) * h) = ε / 2 := by field_simp [hpos.ne']
        calc h⁻¹ * |∫ s in t..(t + h), (Φ (t + h) s - Φ t t)|
            ≤ h⁻¹ * ((ε / 2) * h) := mul_le_mul_of_nonneg_left habs_int (by positivity)
          _ = ε / 2 := hmul
          _ < ε := by linarith
      have hbulk_pos : Tendsto (fun h : ℝ => h⁻¹ * ∫ s in (0 : ℝ)..t, (Φ (t + h) s - Φ t s))
          (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, Ψ t s)) := by
        rw [intervalIntegral.integral_of_le ht.1.le]
        have heq : (fun h : ℝ => h⁻¹ * ∫ s in (0 : ℝ)..t, (Φ (t + h) s - Φ t s)) =
            fun h => ∫ s in Ioo (0 : ℝ) t, h⁻¹ * (Φ (t + h) s - Φ t s) := by
          ext h
          rw [intervalIntegral.integral_of_le ht.1.le, ← integral_const_mul,
            setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        rw [heq, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => M_fl) ?_ ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        · refine Eventually.of_forall fun h => ?_
          exact (continuous_const.mul ((hΦ_cont.comp (continuous_const.prodMk continuous_id)).sub
            (hΦ_cont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with h hh
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpos : 0 < h := hh
          rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hpos]
          have hlip := hΦ_lip s t (t + h) hs.2 (by linarith)
          rw [show t + h - t = h by ring] at hlip
          calc h⁻¹ * |Φ (t + h) s - Φ t s| ≤ h⁻¹ * (M_fl * h) := mul_le_mul_of_nonneg_left hlip (by positivity)
            _ = M_fl := by field_simp [hpos.ne']
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hder := (hasDerivAt_iff_tendsto_slope_zero.mp (hΦ_deriv_r s t hs.2)).mono_left
            (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun h hh => ne_of_gt hh))
          simpa [smul_eq_mul] using hder
      have hsplit_pos : (fun h : ℝ => h⁻¹ • (J (t + h) - J t)) =ᶠ[𝓝[>] 0]
          fun h => (h⁻¹ * ∫ s in t..(t + h), Φ (t + h) s) + h⁻¹ * ∫ s in (0 : ℝ)..t, (Φ (t + h) s - Φ t s) := by
        filter_upwards [self_mem_nhdsWithin] with h _
        have hc1 : IntervalIntegrable (fun s => Φ (t + h) s) volume 0 t :=
          (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hc2 : IntervalIntegrable (fun s => Φ (t + h) s) volume t (t + h) :=
          (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hc3 : IntervalIntegrable (fun s => Φ t s) volume 0 t :=
          (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hJth : J (t + h) = (∫ s in (0 : ℝ)..t, Φ (t + h) s) + ∫ s in t..(t + h), Φ (t + h) s :=
          (intervalIntegral.integral_add_adjacent_intervals hc1 hc2).symm
        rw [smul_eq_mul, hJth]
        dsimp only [J]
        rw [intervalIntegral.integral_sub hc1 hc3]
        ring
      have hcomb := (htail_pos.add hbulk_pos).congr' hsplit_pos.symm
      rwa [hΦ_tt] at hcomb
  have hcongr_ev : (fun r => ∫ s in (0 : ℝ)..r, ∫ z : ℝ, G z * g (clampIcc hτ0 s, x - (r - s) ^ (2 / 3 : ℝ) * z)) =ᶠ[𝓝 t] J := by
    filter_upwards [Ioi_mem_nhds ht.1] with r hr
    exact (hΦ_eq_on r hr.le).symm
  exact (hJ_deriv.congr_of_eventuallyEq hcongr_ev).congr_deriv hL_eq

lemma fracLap_add_C2b {f f' f'' g g' g'' : ℝ → ℝ} {Af Bf Ag Bg : ℝ}
    (hf1 : ∀ z, HasDerivAt f (f' z) z) (hf2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hAf : ∀ z, |f z| ≤ Af) (hBf : ∀ z, |f'' z| ≤ Bf)
    (hg1 : ∀ z, HasDerivAt g (g' z) z) (hg2 : ∀ z, HasDerivAt g' (g'' z) z)
    (hAg : ∀ z, |g z| ≤ Ag) (hBg : ∀ z, |g'' z| ≤ Bg) (x : ℝ) :
    fractionalLaplacian (3 / 2) (fun z => f z + g z) x =
      fractionalLaplacian (3 / 2) f x + fractionalLaplacian (3 / 2) g x := by
  have hint_f : IntegrableOn (fun y : ℝ => (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume := by
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf1 z).continuousAt
    refine (integrableOn_flDom Af Bf).mono' ((ContinuousOn.div
      (((continuous_const.sub (hfc.comp (continuous_const.add continuous_id))).sub
        (hfc.comp (continuous_const.sub continuous_id))).continuousOn)
      (continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy))
      (fun y hy => (Real.rpow_pos_of_pos hy _).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]; exact abs_fracLap_integrand_le_flDom hf1 hf2 hAf hBf x hy
  have hint_g : IntegrableOn (fun y : ℝ => (2 * g x - g (x + y) - g (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume := by
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg1 z).continuousAt
    refine (integrableOn_flDom Ag Bg).mono' ((ContinuousOn.div
      (((continuous_const.sub (hgc.comp (continuous_const.add continuous_id))).sub
        (hgc.comp (continuous_const.sub continuous_id))).continuousOn)
      (continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy))
      (fun y hy => (Real.rpow_pos_of_pos hy _).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]; exact abs_fracLap_integrand_le_flDom hg1 hg2 hAg hBg x hy
  unfold fractionalLaplacian
  change (∫ y in Ioi (0 : ℝ), (2 * (f x + g x) - (f (x + y) + g (x + y)) - (f (x - y) + g (x - y))) /
      y ^ (1 + (3 / 2 : ℝ))) / denom32K =
    (∫ y in Ioi (0 : ℝ), (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K +
    (∫ y in Ioi (0 : ℝ), (2 * g x - g (x + y) - g (x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K
  have hrew : (fun y : ℝ => (2 * (f x + g x) - (f (x + y) + g (x + y)) - (f (x - y) + g (x - y))) /
      y ^ (1 + (3 / 2 : ℝ))) =
      fun y : ℝ => (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ)) +
        (2 * g x - g (x + y) - g (x - y)) / y ^ (1 + (3 / 2 : ℝ)) := by
    ext y; ring
  rw [hrew, integral_add hint_f hint_g, add_div]

lemma sum_pascal_prod (A B : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (A (k + 1) * B (n + 1 - k) + A k * B (n + 2 - k))) =
    ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 1) j : ℝ) * (A j * B (n + 2 - j)) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (A (k + 1) * B (n + 1 - k)) =
      (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose n (j - 1) : ℝ) * (A j * B (n + 2 - j))) +
      (A (n + 1) * B 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, show n + 1 - n = 1 by omega]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro k1 _ k2 _ h; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; simp only [Finset.mem_range] at hk
      rw [show k + 1 - 1 = k by omega, show n + 2 - (k + 1) = n + 1 - k by omega]
  have h2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (A k * B (n + 2 - k)) =
      (A 0 * B (n + 2)) + ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose n j : ℝ) * (A j * B (n + 2 - j)) := by
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [← Finset.add_sum_erase _ _ h0, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  have hrhs : ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 1) j : ℝ) * (A j * B (n + 2 - j)) =
      (A 0 * B (n + 2)) +
      (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) * (A j * B (n + 2 - j))) +
      (A (n + 1) * B 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, show n + 2 - (n + 1) = 1 by omega]
    congr 1
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [← Finset.add_sum_erase _ _ h0, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  have hmid : (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose n (j - 1) : ℝ) * (A j * B (n + 2 - j))) +
      (∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose n j : ℝ) * (A j * B (n + 2 - j))) =
      ∑ j ∈ Finset.Ico 1 (n + 1), (Nat.choose (n + 1) j : ℝ) * (A j * B (n + 2 - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [← add_mul]
    congr 1
    have hchoose : Nat.choose (n + 1) j = Nat.choose n (j - 1) + Nat.choose n j := by
      have hj1 : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj1, Nat.choose_succ_succ]
      rw [show (j - 1).succ = j by omega]
    rw [hchoose, Nat.cast_add]
  rw [h1, h2, hrhs, ← hmid]; ring

lemma bcf_sum_apply {τ : ℝ} {ι : Type*} (S : Finset ι) (F : ι → BCF τ) (p : Icc (0 : ℝ) τ × ℝ) :
    (∑ i ∈ S, F i) p = ∑ i ∈ S, F i p := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma hasDerivAt_binom_prod_x {τ : ℝ} {A B : ℕ → BCF τ}
    (hA : ∀ n t x, HasDerivAt (fun y => A n (t, y)) (A (n + 1) (t, x)) x)
    (hB : ∀ n t x, HasDerivAt (fun y => B n (t, y)) (B (n + 1) (t, x)) x)
    (n : ℕ) (t : Icc (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt (fun y => (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (A k * B (n + 1 - k))) (t, y))
      ((∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 1) j : ℝ) • (A j * B (n + 2 - j))) (t, x)) x := by
  have heval : (fun y => (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (A k * B (n + 1 - k))) (t, y)) =
      fun y => ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (A k (t, y) * B (n + 1 - k) (t, y)) := by
    ext y; rw [bcf_sum_apply]; refine Finset.sum_congr rfl fun k _ => rfl
  rw [heval]
  have hd : HasDerivAt (fun y => ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (A k (t, y) * B (n + 1 - k) (t, y)))
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        (A (k + 1) (t, x) * B (n + 1 - k) (t, x) + A k (t, x) * B (n + 2 - k) (t, x))) x := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hm := (hA k t x).mul (hB (n + 1 - k) t x)
    rw [show n + 1 - k + 1 = n + 2 - k by omega] at hm
    exact hm.const_mul (Nat.choose n k : ℝ)
  refine hd.congr_deriv ?_
  rw [bcf_sum_apply]
  have hrhs := sum_pascal_prod (fun k => A k (t, x)) (fun k => B k (t, x)) n
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ => rfl

lemma hasDerivAt_Gnl_x {τ : ℝ} {U : ℕ → BCF τ}
    (hU : ∀ n t x, HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x)
    (n : ℕ) (t : Icc (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt (fun y => Gnl U n (t, y)) (Gnl U (n + 1) (t, x)) x := by
  dsimp only [Gnl]
  exact (hasDerivAt_binom_prod_x hU hU n t x).neg

lemma hasDerivAt_U_t {τ : ℝ} (hτ0 : 0 ≤ τ) {f : ℝ → ℝ} (hf : CInfBounded f)
    {U : ℕ → BCF τ}
    (hU_eq : ∀ n, U n = linPropDeriv hf n +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k)))
    (hU_deriv : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt (fun r => U n (clampIcc hτ0 r, x))
      (-flBCFfun (U n) (clampIcc hτ0 t, x) + Gnl U n (clampIcc hτ0 t, x)) t := by
  let tIcc : Icc (0 : ℝ) τ := clampIcc hτ0 t
  have ht_val : (tIcc : ℝ) = t := clampIcc_of_mem hτ0 ⟨ht.1.le, ht.2.le⟩
  have h1 : HasDerivAt (fun r => ∫ z : ℝ, G z * iteratedDeriv n f (x - r ^ (2 / 3 : ℝ) * z))
      (-(∫ z : ℝ, G z * fractionalLaplacian (3 / 2) (iteratedDeriv n f) (x - t ^ (2 / 3 : ℝ) * z))) t :=
    conv_K_hasDerivAt_t (hf.hasDerivAt_iteratedDeriv n) (hf.hasDerivAt_iteratedDeriv (n + 1))
      (hf.2 n).choose_spec.2 (hf.2 (n + 2)).choose_spec.2 ht.1 x
  have h2 := hasDerivAt_duhamel_integral hτ0 (hasDerivAt_Gnl_x hU_deriv n)
    (hasDerivAt_Gnl_x hU_deriv (n + 1)) ht x
  have hsum := h1.add h2
  have hev : (fun r => U n (clampIcc hτ0 r, x)) =ᶠ[𝓝 t]
      fun r => (∫ z : ℝ, G z * iteratedDeriv n f (x - r ^ (2 / 3 : ℝ) * z)) +
        ∫ s in (0 : ℝ)..r, ∫ z : ℝ, G z * Gnl U n (clampIcc hτ0 s, x - (r - s) ^ (2 / 3 : ℝ) * z) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hr_val : (clampIcc hτ0 r : ℝ) = r := clampIcc_of_mem hτ0 ⟨hr.1.le, hr.2.le⟩
    have hr_pos : 0 < (clampIcc hτ0 r : ℝ) := by rw [hr_val]; exact hr.1
    have hns := U_eq_nonsingular_duhamel hτ0 hf hU_eq hU_deriv n hr_pos x
    simpa only [linPropDeriv, linProp_apply, hr_val] using hns
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hfl_lin : ∫ z : ℝ, G z * fractionalLaplacian (3 / 2) (iteratedDeriv n f) (x - t ^ (2 / 3 : ℝ) * z) =
      fractionalLaplacian (3 / 2) (fun w => linPropDeriv (τ := τ) hf n (tIcc, w)) x := by
    have heq : (fun w => linPropDeriv (τ := τ) hf n (tIcc, w)) =
        fun w => ∫ z : ℝ, G z * iteratedDeriv n f (w - t ^ (2 / 3 : ℝ) * z) := by
      ext w; simp [linPropDeriv, linProp_apply, ht_val]
    rw [heq]
    exact (fl_comm_conv_G (hf.hasDerivAt_iteratedDeriv n) (hf.hasDerivAt_iteratedDeriv (n + 1))
      (hf.2 n).choose_spec.2 (hf.2 (n + 2)).choose_spec.2 (t ^ (2 / 3 : ℝ)) x).symm
  have hfl_duh : ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * flBCFfun (Gnl U n) (clampIcc hτ0 s, x - (t - s) ^ (2 / 3 : ℝ) * z) =
      fractionalLaplacian (3 / 2)
        (fun w => ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * Gnl U n (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) x :=
    (fl_comm_duhamel_integral hτ0 (hasDerivAt_Gnl_x hU_deriv n) (hasDerivAt_Gnl_x hU_deriv (n + 1)) ht.1 x).symm
  have hUn_split : (fun w => U n (tIcc, w)) =
      fun w => linPropDeriv (τ := τ) hf n (tIcc, w) +
        ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * Gnl U n (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z) := by
    ext w
    have hns := U_eq_nonsingular_duhamel hτ0 hf hU_eq hU_deriv n (by rw [ht_val]; exact ht.1) w
    simpa only [ht_val] using hns
  have hlin_deriv : ∀ (m : ℕ) w, HasDerivAt (fun y => linPropDeriv (τ := τ) hf m (tIcc, y))
      (linPropDeriv (τ := τ) hf (m + 1) (tIcc, w)) w := by
    intro m w
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have heval : Continuous (fun v : BCF τ => v (tIcc, w)) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun w1 w2 => by
        simpa using BoundedContinuousFunction.dist_coe_le_dist (f := w1) (g := w2) (tIcc, w)).continuous
    have hpt := (heval.tendsto (linPropDeriv (τ := τ) hf (m + 1))).comp (diffQ_linPropDeriv_tendsto (τ := τ) hf m)
    refine hpt.congr fun h => ?_
    simp only [Function.comp_apply, diffQ, BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.sub_apply, shiftBCF_apply, smul_eq_mul]
  have hduh_deriv : ∀ (a a' : BCF τ), (∀ s y, HasDerivAt (fun u => a (s, u)) (a' (s, y)) y) →
      ∀ w, HasDerivAt (fun u => ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * a (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z))
        (∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * a' (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) w := by
    intro a a' ha w
    let F : ℝ → ℝ → ℝ := fun u s => ∫ z : ℝ, G z * a (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
    let F' : ℝ → ℝ → ℝ := fun u s => ∫ z : ℝ, G z * a' (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
    have hF_meas : ∀ u, AEStronglyMeasurable (F u) (volume.restrict (Ioc 0 t)) := fun u => by
      have hc : Continuous (fun s : ℝ =>
          ∫ z : ℝ, G z * a (clampIcc hτ0 s, u - (max 0 (t - s)) ^ (2 / 3 : ℝ) * z)) :=
        (continuous_conv_G_BCF hτ0 a u).comp (continuous_const.prodMk continuous_id)
      exact (hc.continuousOn.congr fun s hs => by
        dsimp only [F]; rw [max_eq_right (sub_nonneg.mpr hs.2)]).aestronglyMeasurable measurableSet_Ioc
    have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Ioc 0 t)) := by
      have hc : Continuous (fun s : ℝ =>
          ∫ z : ℝ, G z * a' (clampIcc hτ0 s, w - (max 0 (t - s)) ^ (2 / 3 : ℝ) * z)) :=
        (continuous_conv_G_BCF hτ0 a' w).comp (continuous_const.prodMk continuous_id)
      exact (hc.continuousOn.congr fun s hs => by
        dsimp only [F']; rw [max_eq_right (sub_nonneg.mpr hs.2)]).aestronglyMeasurable measurableSet_Ioc
    have hbd_fn : ∀ (b : BCF τ) u s, |∫ z, G z * b (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)| ≤ normG * ‖b‖ := by
      intro b u s
      have hint : Integrable (fun z => G z * b (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)) volume := by
        refine (integrable_G.abs.const_mul ‖b‖).mono'
          (continuous_G.mul (b.continuous.comp (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
        filter_upwards with z
        let pt := (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
        rw [Real.norm_eq_abs, abs_mul, mul_comm ‖b‖]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm pt) (abs_nonneg _)
      calc |∫ z, G z * b (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)|
          ≤ ∫ z, |G z * b (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)| := abs_integral_le_integral_abs
        _ ≤ ∫ z, |G z| * ‖b‖ := integral_mono hint.abs (integrable_G.abs.mul_const _) fun z => by
            let pt := (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm pt) (abs_nonneg _)
        _ = normG * ‖b‖ := integral_mul_const _ _
    have hF_int : Integrable (F w) (volume.restrict (Ioc 0 t)) := by
      refine (integrableOn_const (C := normG * ‖a‖) (hs := measure_Ioc_lt_top.ne)).mono' (hF_meas w) ?_
      filter_upwards with s; rw [Real.norm_eq_abs]; exact hbd_fn a w s
    have hd_res := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ => normG * ‖a'‖) (Metric.ball_mem_nhds w zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).2
    · simpa only [intervalIntegral.integral_of_le ht.1.le] using hd_res
    · filter_upwards with s; intro u _; rw [Real.norm_eq_abs]; exact hbd_fn a' u s
    · filter_upwards with s; intro u _
      let H : ℝ → ℝ → ℝ := fun r z => G z * a (clampIcc hτ0 s, r - (t - s) ^ (2 / 3 : ℝ) * z)
      let H' : ℝ → ℝ → ℝ := fun r z => G z * a' (clampIcc hτ0 s, r - (t - s) ^ (2 / 3 : ℝ) * z)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := H')
        (bound := fun z => ‖a'‖ * |G z|) (Metric.ball_mem_nhds u zero_lt_one)
        (Eventually.of_forall fun r => (continuous_G.mul (a.continuous.comp (continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable)
        ?_
        (continuous_G.mul (a'.continuous.comp (continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
        ?_ (integrable_G.abs.const_mul ‖a'‖) ?_).2
      · refine (integrable_G.abs.const_mul ‖a‖).mono'
          (continuous_G.mul (a.continuous.comp (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
        filter_upwards with z; dsimp only [H]
        let pt := (clampIcc hτ0 s, u - (t - s) ^ (2 / 3 : ℝ) * z)
        rw [Real.norm_eq_abs, abs_mul, mul_comm ‖a‖]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm pt) (abs_nonneg _)
      · filter_upwards with z; intro r _; dsimp only [H']
        let pt := (clampIcc hτ0 s, r - (t - s) ^ (2 / 3 : ℝ) * z)
        rw [Real.norm_eq_abs, abs_mul, mul_comm ‖a'‖]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using a'.norm_coe_le_norm pt) (abs_nonneg _)
      · filter_upwards with z; intro r _
        have hsub : HasDerivAt (fun q => q - (t - s) ^ (2 / 3 : ℝ) * z) 1 r := by
          simpa using (hasDerivAt_id r).sub_const ((t - s) ^ (2 / 3 : ℝ) * z)
        have hcomp := ((ha (clampIcc hτ0 s) (r - (t - s) ^ (2 / 3 : ℝ) * z)).comp r hsub).const_mul (G z)
        rw [Function.comp_def, mul_one] at hcomp
        exact hcomp
  have hduh_bd : ∀ (b : BCF τ) w,
      |∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)| ≤ t * (normG * ‖b‖) := by
    intro b w
    have hbd_s : ∀ s, |∫ z, G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)| ≤ normG * ‖b‖ := fun s => by
      have hint : Integrable (fun z => G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) volume := by
        refine (integrable_G.abs.const_mul ‖b‖).mono'
          (continuous_G.mul (b.continuous.comp (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
        filter_upwards with z
        let pt := (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
        rw [Real.norm_eq_abs, abs_mul, mul_comm ‖b‖]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm pt) (abs_nonneg _)
      calc |∫ z, G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)|
          ≤ ∫ z, |G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)| := abs_integral_le_integral_abs
        _ ≤ ∫ z, |G z| * ‖b‖ := integral_mono hint.abs (integrable_G.abs.mul_const _) fun z => by
            let pt := (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm pt) (abs_nonneg _)
        _ = normG * ‖b‖ := integral_mul_const _ _
    have hcont : ContinuousOn (fun s => ∫ z, G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) (Icc 0 t) := by
      have hc : Continuous (fun s : ℝ =>
          ∫ z : ℝ, G z * b (clampIcc hτ0 s, w - (max 0 (t - s)) ^ (2 / 3 : ℝ) * z)) :=
        (continuous_conv_G_BCF hτ0 b w).comp (continuous_const.prodMk continuous_id)
      exact hc.continuousOn.congr fun s hs => by
        dsimp only
        rw [max_eq_right (sub_nonneg.mpr hs.2)]
    calc |∫ s in (0 : ℝ)..t, ∫ z, G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)|
        ≤ ∫ s in (0 : ℝ)..t, |∫ z, G z * b (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1.le
      _ ≤ ∫ _ in (0 : ℝ)..t, (normG * ‖b‖) :=
          intervalIntegral.integral_mono_on ht.1.le
            (hcont.abs.intervalIntegrable_of_Icc ht.1.le) intervalIntegrable_const fun s _ => hbd_s s
      _ = t * (normG * ‖b‖) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hfl_add : flBCFfun (U n) (tIcc, x) =
      fractionalLaplacian (3 / 2) (fun w => linPropDeriv (τ := τ) hf n (tIcc, w)) x +
      fractionalLaplacian (3 / 2)
        (fun w => ∫ s in (0 : ℝ)..t, ∫ z : ℝ, G z * Gnl U n (clampIcc hτ0 s, w - (t - s) ^ (2 / 3 : ℝ) * z)) x := by
    dsimp only [flBCFfun]
    rw [hUn_split]
    exact fracLap_add_C2b (hlin_deriv n) (hlin_deriv (n + 1))
      (fun w => by simpa [Real.norm_eq_abs] using (linPropDeriv (τ := τ) hf n).norm_coe_le_norm (tIcc, w))
      (fun w => by simpa [Real.norm_eq_abs] using (linPropDeriv (τ := τ) hf (n + 2)).norm_coe_le_norm (tIcc, w))
      (hduh_deriv (Gnl U n) (Gnl U (n + 1)) (hasDerivAt_Gnl_x hU_deriv n))
      (hduh_deriv (Gnl U (n + 1)) (Gnl U (n + 2)) (hasDerivAt_Gnl_x hU_deriv (n + 1)))
      (hduh_bd (Gnl U n)) (hduh_bd (Gnl U (n + 2))) x
  rw [hfl_lin, hfl_duh, hfl_add]; ring

structure SpatialSmooth (τ : ℝ) where
  fn : ℕ → BCF τ
  deriv_x : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => fn n (t, y)) (fn (n + 1) (t, x)) x

def spatialSmoothStep {τ : ℝ} (m : ℕ) (prev : Fin (m + 1) → SpatialSmooth τ) : SpatialSmooth τ where
  fn n :=
    -flBCF ((prev (Fin.last m)).deriv_x n) ((prev (Fin.last m)).deriv_x (n + 1)) -
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) •
        if h1 : j < m + 1 then
          if h2 : m - j < m + 1 then
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
              ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 1 - k))
          else 0
        else 0
  deriv_x n t x := by
    have hfl : HasDerivAt (fun y => (-flBCF ((prev (Fin.last m)).deriv_x n)
        ((prev (Fin.last m)).deriv_x (n + 1))) (t, y))
        ((-flBCF ((prev (Fin.last m)).deriv_x (n + 1))
          ((prev (Fin.last m)).deriv_x (n + 2))) (t, x)) x :=
      (hasDerivAt_fl_x ((prev (Fin.last m)).deriv_x n) ((prev (Fin.last m)).deriv_x (n + 1))
        ((prev (Fin.last m)).deriv_x (n + 2)) t x).neg
    have hsum : HasDerivAt (fun y => (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) •
        if h1 : j < m + 1 then
          if h2 : m - j < m + 1 then
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
              ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 1 - k))
          else 0
        else 0) (t, y))
        ((∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) •
          if h1 : j < m + 1 then
            if h2 : m - j < m + 1 then
              ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ) •
                ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 2 - k))
            else 0
          else 0) (t, x)) x := by
      have heval_l : (fun y => (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) •
          if h1 : j < m + 1 then
            if h2 : m - j < m + 1 then
              ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
                ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 1 - k))
            else 0
          else 0) (t, y)) =
          fun y => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
            (if h1 : j < m + 1 then
              if h2 : m - j < m + 1 then
                ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
                  ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 1 - k))
              else 0
            else 0) (t, y) := by
        ext y; rw [bcf_sum_apply]; refine Finset.sum_congr rfl fun j _ => rfl
      rw [heval_l]
      have hd : HasDerivAt (fun y => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
          (if h1 : j < m + 1 then
            if h2 : m - j < m + 1 then
              ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
                ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 1 - k))
            else 0
          else 0) (t, y))
          (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
            (if h1 : j < m + 1 then
              if h2 : m - j < m + 1 then
                ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ) •
                  ((prev ⟨j, h1⟩).fn k * (prev ⟨m - j, h2⟩).fn (n + 2 - k))
              else 0
            else 0) (t, x)) x := by
        refine HasDerivAt.fun_sum fun j hj => ?_
        simp only [Finset.mem_range] at hj
        have h1 : j < m + 1 := hj
        have h2 : m - j < m + 1 := by omega
        simp only [dif_pos h1, dif_pos h2]
        exact (hasDerivAt_binom_prod_x (prev ⟨j, h1⟩).deriv_x (prev ⟨m - j, h2⟩).deriv_x n t x).const_mul _
      refine hd.congr_deriv ?_
      rw [bcf_sum_apply]; refine Finset.sum_congr rfl fun j _ => rfl
    exact hfl.sub hsum

def buildMixedPartials {τ : ℝ} (base : SpatialSmooth τ) : ∀ m : ℕ, Fin (m + 1) → SpatialSmooth τ
  | 0 => fun _ => base
  | m + 1 => Fin.snoc (buildMixedPartials base m) (spatialSmoothStep m (buildMixedPartials base m))

lemma buildMixedPartials_prefix {τ : ℝ} (base : SpatialSmooth τ) :
    ∀ (m j : ℕ) (h : j < m + 1),
      buildMixedPartials base m ⟨j, h⟩ = buildMixedPartials base j (Fin.last j) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ m ih =>
    intro j hj
    by_cases hjm : j = m + 1
    · subst hjm; rfl
    · have hlt : j < m + 1 := by omega
      have hcast : (⟨j, hj⟩ : Fin (m + 2)) = (⟨j, hlt⟩ : Fin (m + 1)).castSucc := rfl
      rw [hcast, buildMixedPartials, Fin.snoc_castSucc]
      exact ih j hlt

def mixedD {τ : ℝ} (base : SpatialSmooth τ) (m n : ℕ) : BCF τ :=
  (buildMixedPartials base m (Fin.last m)).fn n

lemma mixedD_zero {τ : ℝ} (base : SpatialSmooth τ) (n : ℕ) :
    mixedD base 0 n = base.fn n := rfl

lemma mixedD_deriv_x {τ : ℝ} (base : SpatialSmooth τ) (m n : ℕ) (t : Icc (0 : ℝ) τ) (x : ℝ) :
    HasDerivAt (fun y => mixedD base m n (t, y)) (mixedD base m (n + 1) (t, x)) x :=
  (buildMixedPartials base m (Fin.last m)).deriv_x n t x

lemma mixedD_succ_eq {τ : ℝ} (base : SpatialSmooth τ) (m n : ℕ) :
    mixedD base (m + 1) n =
      -flBCF (mixedD_deriv_x base m n) (mixedD_deriv_x base m (n + 1)) -
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) •
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) •
          (mixedD base j k * mixedD base (m - j) (n + 1 - k)) := by
  have h1 : buildMixedPartials base (m + 1) (Fin.last (m + 1)) =
      spatialSmoothStep m (buildMixedPartials base m) := Fin.snoc_last _ _
  ext p
  dsimp only [mixedD]
  rw [h1]
  simp only [spatialSmoothStep, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.neg_apply,
    flBCF_apply, bcf_sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hlt1 : j < m + 1 := hj
  have hlt2 : m - j < m + 1 := by omega
  simp only [dif_pos hlt1, dif_pos hlt2]
  rw [buildMixedPartials_prefix base m j hlt1, buildMixedPartials_prefix base m (m - j) hlt2]
  rw [bcf_sum_apply]
  refine congrArg (fun v => (Nat.choose m j : ℝ) * v) (Finset.sum_congr rfl fun k _ => rfl)

lemma mixedD_deriv_t {τ : ℝ} (hτ0 : 0 ≤ τ) {f : ℝ → ℝ} (hf : CInfBounded f)
    {U : ℕ → BCF τ}
    (hU_eq : ∀ n, U n = linPropDeriv hf n +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k)))
    (hU_deriv : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x) :
    let base : SpatialSmooth τ := ⟨U, hU_deriv⟩
    ∀ m n : ℕ, ∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ,
      HasDerivAt (fun r => mixedD base m n (clampIcc hτ0 r, x))
        (mixedD base (m + 1) n (clampIcc hτ0 t, x)) t := by
  intro base m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n t ht x
    cases m with
    | zero =>
      have h0 := hasDerivAt_U_t hτ0 hf hU_eq hU_deriv n ht x
      refine h0.congr_deriv ?_
      rw [mixedD_succ_eq base 0 n]
      simp [Gnl, mixedD_zero, base, sub_eq_add_neg]
    | succ m =>
      have heq_fn : (fun r => mixedD base (m + 1) n (clampIcc hτ0 r, x)) =
          fun r => -flBCFfun (mixedD base m n) (clampIcc hτ0 r, x) -
            ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
              ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
                (mixedD base j k (clampIcc hτ0 r, x) * mixedD base (m - j) (n + 1 - k) (clampIcc hτ0 r, x)) := by
        ext r
        rw [mixedD_succ_eq base m n]
        simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.neg_apply,
          flBCF_apply, bcf_sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul,
          BoundedContinuousFunction.mul_apply]
      rw [heq_fn]
      have hfl_t : HasDerivAt (fun r => -flBCFfun (mixedD base m n) (clampIcc hτ0 r, x))
          (-flBCFfun (mixedD base (m + 1) n) (clampIcc hτ0 t, x)) t :=
        (hasDerivAt_fl_t hτ0 (mixedD_deriv_x base m n) (mixedD_deriv_x base m (n + 1))
          (fun s hs y => ih m (Nat.lt_succ_self m) n s hs y)
          (mixedD_deriv_x base (m + 1) n) (mixedD_deriv_x base (m + 1) (n + 1)) ht x).neg
      have hsum_t : HasDerivAt (fun r => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
            (mixedD base j k (clampIcc hτ0 r, x) * mixedD base (m - j) (n + 1 - k) (clampIcc hτ0 r, x)))
          (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
              (mixedD base (j + 1) k (clampIcc hτ0 t, x) * mixedD base (m - j) (n + 1 - k) (clampIcc hτ0 t, x) +
               mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m - j + 1) (n + 1 - k) (clampIcc hτ0 t, x))) t := by
        refine HasDerivAt.fun_sum fun j hj => ?_
        simp only [Finset.mem_range] at hj
        refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ => ?_)
        refine HasDerivAt.const_mul _ ?_
        exact (ih j (by omega) k t ht x).mul (ih (m - j) (by omega) (n + 1 - k) t ht x)
      refine (hfl_t.sub hsum_t).congr_deriv ?_
      rw [mixedD_succ_eq base (m + 1) n]
      simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.neg_apply,
        flBCF_apply, bcf_sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul,
        BoundedContinuousFunction.mul_apply]
      congr 1
      have hswap_l : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
            (mixedD base (j + 1) k (clampIcc hτ0 t, x) * mixedD base (m - j) (n + 1 - k) (clampIcc hτ0 t, x) +
             mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m - j + 1) (n + 1 - k) (clampIcc hτ0 t, x)) =
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
            ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
              (mixedD base (j + 1) k (clampIcc hτ0 t, x) * mixedD base (m - j) (n + 1 - k) (clampIcc hτ0 t, x) +
               mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m - j + 1) (n + 1 - k) (clampIcc hτ0 t, x)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      have hswap_r : ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
            (mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m + 1 - j) (n + 1 - k) (clampIcc hτ0 t, x)) =
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
            ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) *
              (mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m + 1 - j) (n + 1 - k) (clampIcc hτ0 t, x)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hswap_l, hswap_r]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      let A : ℕ → ℝ := fun j => mixedD base j k (clampIcc hτ0 t, x)
      let B : ℕ → ℝ := fun j => mixedD base (j - 1) (n + 1 - k) (clampIcc hτ0 t, x)
      have hpas := sum_pascal_prod A B m
      have h1 : ∀ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) *
            (mixedD base (j + 1) k (clampIcc hτ0 t, x) * mixedD base (m - j) (n + 1 - k) (clampIcc hτ0 t, x) +
             mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m - j + 1) (n + 1 - k) (clampIcc hτ0 t, x)) =
          (Nat.choose m j : ℝ) * (A (j + 1) * B (m + 1 - j) + A j * B (m + 2 - j)) := by
        intro j hj; simp only [Finset.mem_range] at hj
        dsimp only [A, B]
        rw [show m + 1 - j - 1 = m - j by omega, show m + 2 - j - 1 = m - j + 1 by omega]
      have h2 : ∀ j ∈ Finset.range (m + 2),
          (Nat.choose (m + 1) j : ℝ) * (A j * B (m + 2 - j)) =
          (Nat.choose (m + 1) j : ℝ) *
            (mixedD base j k (clampIcc hτ0 t, x) * mixedD base (m + 1 - j) (n + 1 - k) (clampIcc hτ0 t, x)) := by
        intro j hj; simp only [Finset.mem_range] at hj
        dsimp only [A, B]
        rw [show m + 2 - j - 1 = m + 1 - j by omega]
      rw [Finset.sum_congr rfl h1, hpas, Finset.sum_congr rfl h2]

lemma hasFDerivAt_prod_of_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F Ft Fx : ℝ × ℝ → ℝ}
    (hFx_cont : ContinuousOn Fx U)
    (hdt : ∀ p ∈ U, HasDerivAt (fun s => F (s, p.2)) (Ft p) p.1)
    (hdx : ∀ p ∈ U, HasDerivAt (fun y => F (p.1, y)) (Fx p) p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasFDerivAt F
      (Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.mp hU p hp
  have hFx_at : ContinuousAt Fx p := hFx_cont.continuousAt (hU.mem_nhds hp)
  rw [Metric.continuousAt_iff] at hFx_at
  obtain ⟨r1, hr1, hball1⟩ := hFx_at (ε / 2) (by linarith)
  have ht_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp (hdt p hp)) (by linarith : 0 < ε / 2)
  rw [Metric.eventually_nhds_iff] at ht_o
  obtain ⟨r2, hr2, hball2⟩ := ht_o
  let r : ℝ := min r0 (min r1 r2)
  have hr : 0 < r := lt_min hr0 (lt_min hr1 hr2)
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : |h.1| < r := lt_of_le_of_lt (by simp [Prod.norm_def]) hh
  have hh2 : |h.2| < r := lt_of_le_of_lt (by simp [Prod.norm_def]) hh
  have h1_lt_r0 : |h.1| < r0 := lt_of_lt_of_le hh1 (min_le_left _ _)
  have h1_lt_r1 : |h.1| < r1 := lt_of_lt_of_le hh1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have h1_lt_r2 : |h.1| < r2 := lt_of_lt_of_le hh1 (le_trans (min_le_right _ _) (min_le_right _ _))
  have h2_lt_r0 : |h.2| < r0 := lt_of_lt_of_le hh2 (min_le_left _ _)
  have h2_lt_r1 : |h.2| < r1 := lt_of_lt_of_le hh2 (le_trans (min_le_right _ _) (min_le_left _ _))
  let g : ℝ → ℝ := fun y => F (p.1 + h.1, y) - y * Fx p
  have hg_deriv : ∀ y ∈ uIcc p.2 (p.2 + h.2), HasDerivWithinAt g (Fx (p.1 + h.1, y) - Fx p) (uIcc p.2 (p.2 + h.2)) y := by
    intro y hy
    have hy_dist : |y - p.2| ≤ |h.2| := by
      rcases le_total 0 h.2 with hnn | hnp
      · rw [uIcc_of_le (by linarith)] at hy
        rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg hnn]; linarith [hy.2]
      · rw [uIcc_of_ge (by linarith)] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos hnp]; linarith [hy.1]
    have hmem : (p.1 + h.1, y) ∈ U := by
      apply hball0
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left]
      exact max_lt h1_lt_r0 (lt_of_le_of_lt hy_dist h2_lt_r0)
    have h1 := hdx (p.1 + h.1, y) hmem
    have h2 : HasDerivAt (fun w => w * Fx p) (Fx p) y := by simpa using (hasDerivAt_id y).mul_const (Fx p)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_bd : ∀ y ∈ uIcc p.2 (p.2 + h.2), ‖Fx (p.1 + h.1, y) - Fx p‖ ≤ ε / 2 := by
    intro y hy
    have hy_dist : |y - p.2| ≤ |h.2| := by
      rcases le_total 0 h.2 with hnn | hnp
      · rw [uIcc_of_le (by linarith)] at hy
        rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg hnn]; linarith [hy.2]
      · rw [uIcc_of_ge (by linarith)] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos hnp]; linarith [hy.1]
    have hdist : dist (p.1 + h.1, y) p < r1 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left]
      exact max_lt h1_lt_r1 (lt_of_le_of_lt hy_dist h2_lt_r1)
    exact le_of_lt (by simpa [Real.dist_eq] using hball1 hdist)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  have hpart1 : |F (p.1 + h.1, p.2 + h.2) - F (p.1 + h.1, p.2) - h.2 * Fx p| ≤ (ε / 2) * |h.2| := by
    have heq : g (p.2 + h.2) - g p.2 = F (p.1 + h.1, p.2 + h.2) - F (p.1 + h.1, p.2) - h.2 * Fx p := by
      dsimp only [g]; ring
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    exact hmvt
  have hpart2 : |F (p.1 + h.1, p.2) - F p - h.1 * Ft p| ≤ (ε / 2) * |h.1| := by
    have h := hball2 (by rw [dist_zero_right, Real.norm_eq_abs]; exact h1_lt_r2)
    simpa [Real.norm_eq_abs, smul_eq_mul] using h
  have hnorm1 : |h.1| ≤ ‖h‖ := by simp [Prod.norm_def]
  have hnorm2 : |h.2| ≤ ‖h‖ := by simp [Prod.norm_def]
  have hrew : F (p + h) - F p - (Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
      (F (p.1 + h.1, p.2 + h.2) - F (p.1 + h.1, p.2) - h.2 * Fx p) +
      (F (p.1 + h.1, p.2) - F p - h.1 * Ft p) := by
    have hp_add : p + h = (p.1 + h.1, p.2 + h.2) := rfl
    have hlin : (Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
        Ft p * h.1 + Fx p * h.2 := by simp [smul_eq_mul]
    rw [hp_add, hlin]; ring
  rw [Real.norm_eq_abs, hrew]
  calc |(F (p.1 + h.1, p.2 + h.2) - F (p.1 + h.1, p.2) - h.2 * Fx p) +
          (F (p.1 + h.1, p.2) - F p - h.1 * Ft p)|
      ≤ |F (p.1 + h.1, p.2 + h.2) - F (p.1 + h.1, p.2) - h.2 * Fx p| +
          |F (p.1 + h.1, p.2) - F p - h.1 * Ft p| := abs_add_le _ _
    _ ≤ (ε / 2) * |h.2| + (ε / 2) * |h.1| := add_le_add hpart1 hpart2
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := by gcongr
    _ = ε * ‖h‖ := by ring

lemma mixedD_contDiffOn_and_bdd {τ : ℝ} (hτ0 : 0 ≤ τ) {f : ℝ → ℝ} (hf : CInfBounded f)
    {U : ℕ → BCF τ}
    (hU_eq : ∀ n, U n = linPropDeriv hf n +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • duhamelBilin hτ0 (U k) (U (n - k)))
    (hU_deriv : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x) :
    let base : SpatialSmooth τ := ⟨U, hU_deriv⟩
    ∀ k : ℕ, ∀ m n : ℕ,
      ContDiffOn ℝ k (fun z : ℝ × ℝ => mixedD base m n (clampIcc hτ0 z.1, z.2)) (Ioo 0 τ ×ˢ univ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ioo (0 : ℝ) τ ×ˢ (univ : Set ℝ),
        ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ => mixedD base m n (clampIcc hτ0 w.1, w.2)) z‖ ≤ M := by
  intro base k
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) τ ×ˢ (univ : Set ℝ)
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hdt := mixedD_deriv_t hτ0 hf hU_eq hU_deriv
  let e1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  induction k with
  | zero =>
    intro m n
    refine ⟨?_, ‖mixedD base m n‖, norm_nonneg _, fun z _ => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact ((mixedD base m n).continuous.comp
        (((continuous_clampIcc hτ0).comp continuous_fst).prodMk continuous_snd)).continuousOn
    · rw [norm_iteratedFDeriv_zero]
      exact (mixedD base m n).norm_coe_le_norm _
  | succ k ih =>
    intro m n
    let F : ℝ × ℝ → ℝ := fun z => mixedD base m n (clampIcc hτ0 z.1, z.2)
    let Ft : ℝ × ℝ → ℝ := fun z => mixedD base (m + 1) n (clampIcc hτ0 z.1, z.2)
    let Fx : ℝ × ℝ → ℝ := fun z => mixedD base m (n + 1) (clampIcc hτ0 z.1, z.2)
    obtain ⟨hFt_cd, Mt, hMt_nn, hFt_bd⟩ := ih (m + 1) n
    obtain ⟨hFx_cd, Mx, hMx_nn, hFx_bd⟩ := ih m (n + 1)
    have hF_fderiv : ∀ z ∈ S, HasFDerivAt F (Ft z • e1 + Fx z • e2) z := fun z hz =>
      hasFDerivAt_prod_of_partials hS_open hFx_cd.continuousOn
        (fun p hp => hdt m n p.1 hp.1 p.2)
        (fun p _ => mixedD_deriv_x base m n (clampIcc hτ0 p.1) p.2) hz
    have hF_fderiv_eq : ∀ z ∈ S, fderiv ℝ F z = Ft z • e1 + Fx z • e2 :=
      fun z hz => (hF_fderiv z hz).fderiv
    have hF_fderivWithin_eq : ∀ z ∈ S, fderivWithin ℝ F S z = Ft z • e1 + Fx z • e2 := fun z hz => by
      rw [fderivWithin_of_isOpen hS_open hz, hF_fderiv_eq z hz]
    have hsum_cd : ContDiffOn ℝ k (fun z => Ft z • e1 + Fx z • e2) S :=
      (hFt_cd.smul contDiffOn_const).add (hFx_cd.smul contDiffOn_const)
    have hF_cd_succ : ContDiffOn ℝ (k + 1 : ℕ) F S := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hS_open.uniqueDiffOn]
      refine ⟨fun z hz => (hF_fderiv z hz).differentiableAt.differentiableWithinAt,
        by simp, hsum_cd.congr hF_fderivWithin_eq⟩
    let L1 : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight e1
    let L2 : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight e2
    refine ⟨hF_cd_succ, ‖L1‖ * Mt + ‖L2‖ * Mx, by positivity, fun z hz => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hev : fderiv ℝ F =ᶠ[𝓝 z] fun w => Ft w • e1 + Fx w • e2 := by
      filter_upwards [hS_open.mem_nhds hz] with w hw
      exact hF_fderiv_eq w hw
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hFt_at : ContDiffAt ℝ k Ft z := hFt_cd.contDiffAt (hS_open.mem_nhds hz)
    have hFx_at : ContDiffAt ℝ k Fx z := hFx_cd.contDiffAt (hS_open.mem_nhds hz)
    have h1_at : ContDiffAt ℝ k (fun w => Ft w • e1) z := hFt_at.smul contDiffAt_const
    have h2_at : ContDiffAt ℝ k (fun w => Fx w • e2) z := hFx_at.smul contDiffAt_const
    rw [fun_iteratedFDeriv_add_apply h1_at h2_at,
      iteratedFDeriv_smul_const_apply hFt_at, iteratedFDeriv_smul_const_apply hFx_at]
    calc ‖L1.compContinuousMultilinearMap (iteratedFDeriv ℝ k Ft z) +
            L2.compContinuousMultilinearMap (iteratedFDeriv ℝ k Fx z)‖
        ≤ ‖L1.compContinuousMultilinearMap (iteratedFDeriv ℝ k Ft z)‖ +
            ‖L2.compContinuousMultilinearMap (iteratedFDeriv ℝ k Fx z)‖ :=
          ContinuousMultilinearMap.opNorm_add_le _ _
      _ ≤ ‖L1‖ * ‖iteratedFDeriv ℝ k Ft z‖ + ‖L2‖ * ‖iteratedFDeriv ℝ k Fx z‖ :=
          add_le_add (L1.norm_compContinuousMultilinearMap_le _) (L2.norm_compContinuousMultilinearMap_le _)
      _ ≤ ‖L1‖ * Mt + ‖L2‖ * Mx :=
          add_le_add (mul_le_mul_of_nonneg_left (hFt_bd z hz) (ContinuousLinearMap.opNorm_nonneg L1))
            (mul_le_mul_of_nonneg_left (hFx_bd z hz) (ContinuousLinearMap.opNorm_nonneg L2))

lemma CInfBounded_slice_of_spatial_derivs {τ : ℝ} {U : ℕ → BCF τ}
    (hU_deriv : ∀ n (t : Icc (0 : ℝ) τ) (x : ℝ), HasDerivAt (fun y => U n (t, y)) (U (n + 1) (t, x)) x)
    (t : Icc (0 : ℝ) τ) :
    CInfBounded (fun x => U 0 (t, x)) := by
  have hiter : ∀ n : ℕ, iteratedDeriv n (fun x => U 0 (t, x)) = fun x => U n (t, x) := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      exact (hU_deriv n t x).deriv
  refine ⟨?_, fun n => ⟨‖U n‖, norm_nonneg _, fun x => ?_⟩⟩
  · refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
    rw [hiter m]
    exact fun x => (hU_deriv m t x).differentiableAt
  · rw [hiter n]
    simpa [Real.norm_eq_abs] using (U n).norm_coe_le_norm (t, x)

theorem local_smooth_solution {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 < τ) (hτ : τ ≤ tauOf M)
    {f : ℝ → ℝ} (hf : CInfBounded f) (hf_bd : ∀ x, |f x| ≤ M) :
    ∃ u ux : BCF τ,
      ‖u‖ ≤ Rball M ∧
      (u = linProp (hf.1.continuous) hf_bd + duhamelBilin hτ0.le u u) ∧
      (∀ t x, HasDerivAt (fun y => u (t, y)) (ux (t, x)) x) ∧
      (∀ t : Icc (0 : ℝ) τ, CInfBounded (fun x => u (t, x))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => u (clampIcc hτ0.le z.1, z.2)) (Ioo 0 τ ×ˢ univ) ∧
      (∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ z ∈ Ioo (0 : ℝ) τ ×ˢ (univ : Set ℝ),
        ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ => u (clampIcc hτ0.le w.1, w.2)) z‖ ≤ Mk) ∧
      (∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ,
        DifferentiableAt ℝ (fun r => u (clampIcc hτ0.le r, x)) t ∧
        deriv (fun r => u (clampIcc hτ0.le r, x)) t +
          fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ0.le t, y)) x +
          u (clampIcc hτ0.le t, x) * deriv (fun y => u (clampIcc hτ0.le t, y)) x = 0) := by
  obtain ⟨u, ⟨hu_ball, hu_eq⟩, _⟩ :=
    exists_unique_duhamel_fixedPoint hM hτ0.le hτ (hf.continuous_iteratedDeriv 0) hf_bd
  rw [Metric.mem_closedBall, dist_zero_right] at hu_ball
  obtain ⟨U, hU0, hU_eq, _, hU_deriv⟩ := exists_spatial_derivs hM hτ0.le hτ hf hf_bd hu_ball hu_eq
  have hmixed := mixedD_contDiffOn_and_bdd hτ0.le hf hU_eq hU_deriv
  refine ⟨u, U 1, hu_ball, hu_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    simpa only [hU0] using hU_deriv 0 t x
  · intro t
    simpa only [hU0] using CInfBounded_slice_of_spatial_derivs hU_deriv t
  · rw [contDiffOn_infty]
    intro k
    simpa only [mixedD_zero, hU0] using (hmixed k 0 0).1
  · intro k
    simpa only [mixedD_zero, hU0] using (hmixed k 0 0).2
  · intro t ht x
    have hdt := hasDerivAt_U_t hτ0.le hf hU_eq hU_deriv 0 ht x
    have hdx := hU_deriv 0 (clampIcc hτ0.le t) x
    rw [hU0] at hdt hdx
    refine ⟨hdt.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.deriv]
    dsimp only [flBCFfun]
    rw [Gnl, BoundedContinuousFunction.neg_apply, bcf_sum_apply, Finset.sum_range_one]
    simp [hU0]

end

end PartLocal

namespace PartGlobal

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open OMA.S_arxiv_2610_42125 PartKernel PartLocal

noncomputable section

def barrier (x : ℝ) : ℝ := (1 + x ^ 2) ^ (1 / 4 : ℝ)

lemma barrier_ge_one (x : ℝ) : 1 ≤ barrier x := by
  unfold barrier
  have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  calc (1 : ℝ) = 1 ^ (1 / 4 : ℝ) := (Real.one_rpow _).symm
    _ ≤ (1 + x ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow zero_le_one h1 (by norm_num)

lemma barrier_pos (x : ℝ) : 0 < barrier x := lt_of_lt_of_le zero_lt_one (barrier_ge_one x)

lemma hasDerivAt_barrier (x : ℝ) :
    HasDerivAt barrier ((1 / 2 : ℝ) * x * (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) x := by
  have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * x) x := by
    have hsq := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    simpa using hsq
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have h2 := h1.rpow_const (p := (1 / 4 : ℝ)) (Or.inl hpos.ne')
  refine h2.congr_deriv ?_
  have he : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
  rw [he]; ring

lemma abs_barrier'_le (x : ℝ) : |(1 / 2 : ℝ) * x * (1 + x ^ 2) ^ (-(3 / 4 : ℝ))| ≤ 1 / 2 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hge1 : 1 ≤ 1 + x ^ 2 := by nlinarith
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hx_le : |x| ≤ (1 + x ^ 2) ^ (3 / 4 : ℝ) := by
    have h1 : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : |x| ^ 2 ≤ 1 + x ^ 2 := by rw [sq_abs]; linarith
      calc |x| = (|x| ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]; norm_num
        _ ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num))
  have hmul : (1 + x ^ 2) ^ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  calc 1 / 2 * |x| * (1 + x ^ 2) ^ (-(3 / 4 : ℝ))
      ≤ 1 / 2 * (1 + x ^ 2) ^ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by gcongr
    _ = 1 / 2 * ((1 + x ^ 2) ^ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) := by ring
    _ = 1 / 2 := by rw [hmul, mul_one]

lemma hasDerivAt_barrier' (x : ℝ) :
    HasDerivAt (fun z => (1 / 2 : ℝ) * z * (1 + z ^ 2) ^ (-(3 / 4 : ℝ)))
      (((1 / 2 : ℝ) - (1 / 4 : ℝ) * x ^ 2) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ))) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have h3 := h2.rpow_const (p := -(3 / 4 : ℝ)) (Or.inl hpos.ne')
  refine (h1.mul h3).congr_deriv ?_
  have he1 : -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) := by norm_num
  have hpow : (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) = (1 + x ^ 2) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ)) := by
    calc (1 + x ^ 2) ^ (-(3 / 4 : ℝ))
        = (1 + x ^ 2) ^ ((1 : ℝ) + -(7 / 4 : ℝ)) := by congr 1; norm_num
      _ = (1 + x ^ 2) ^ (1 : ℝ) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ)) := Real.rpow_add hpos _ _
      _ = (1 + x ^ 2) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ)) := by rw [Real.rpow_one]
  rw [he1, hpow]; ring

lemma abs_barrier''_le (x : ℝ) :
    |((1 / 2 : ℝ) - (1 / 4 : ℝ) * x ^ 2) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ))| ≤ 1 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hge1 : 1 ≤ 1 + x ^ 2 := by nlinarith
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hnum : |(1 / 2 : ℝ) - (1 / 4 : ℝ) * x ^ 2| ≤ 1 + x ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hden : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ (7 / 4 : ℝ) := by
    calc 1 + x ^ 2 = (1 + x ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + x ^ 2) ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
  have hmul : (1 + x ^ 2) ^ (7 / 4 : ℝ) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  calc |(1 / 2 : ℝ) - (1 / 4 : ℝ) * x ^ 2| * (1 + x ^ 2) ^ (-(7 / 4 : ℝ))
      ≤ (1 + x ^ 2) ^ (7 / 4 : ℝ) * (1 + x ^ 2) ^ (-(7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_trans hnum hden) (Real.rpow_nonneg hpos.le _)
    _ = 1 := hmul

lemma barrier_lip (x y : ℝ) : |barrier y - barrier x| ≤ (1 / 2 : ℝ) * |y - x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := barrier) (f' := fun z => (1 / 2 : ℝ) * z * (1 + z ^ 2) ^ (-(3 / 4 : ℝ)))
    (s := univ) (C := 1 / 2)
    (fun z _ => (hasDerivAt_barrier z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact abs_barrier'_le z)
    convex_univ (mem_univ x) (mem_univ y)
  simpa [Real.norm_eq_abs] using hmvt

lemma barrier_fracLap_integrable_and_le (x : ℝ) :
    IntegrableOn (fun y : ℝ => (2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume ∧
    |fractionalLaplacian (3 / 2) barrier x| ≤ 6 / denom32K := by
  have hcont : Continuous barrier := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_barrier z).continuousAt
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 1; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  have hdom_int : IntegrableOn (fun y : ℝ => if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ)))
      (Ioi 0) volume := by
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have h0 : IntegrableOn (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact IntegrableOn.congr_fun (h0.const_mul 2) (fun y hy => by simp [hy.2]) measurableSet_Ioc
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num)).congr_fun
        (fun y hy => by simp [not_le.mpr (show (1 : ℝ) < y from hy)]) measurableSet_Ioi
  have hpt : ∀ y ∈ Ioi (0 : ℝ),
      |(2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ))| ≤
      if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    split_ifs with hle
    · have hsd := second_diff_boundK (a := x - 1) (b := x + 1) (x := x)
        (fun z _ => hasDerivAt_barrier z) (fun z _ => hasDerivAt_barrier' z)
        (fun z _ => abs_barrier''_le z) hy0 (by linarith) (by linarith)
      calc |2 * barrier x - barrier (x + y) - barrier (x - y)| / y ^ (1 + (3 / 2 : ℝ))
          ≤ (2 * 1 * y ^ 2) / y ^ (1 + (3 / 2 : ℝ)) :=
            div_le_div_of_nonneg_right hsd (Real.rpow_nonneg hy0.le _)
        _ = 2 * y ^ (-(1 / 2 : ℝ)) := by
            rw [mul_one, mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]; norm_num
    · have h1 := barrier_lip x (x + y)
      have h2 := barrier_lip x (x - y)
      rw [add_sub_cancel_left, abs_of_pos hy0] at h1
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hy0] at h2
      have htri : |2 * barrier x - barrier (x + y) - barrier (x - y)| ≤ y := by
        have heq : 2 * barrier x - barrier (x + y) - barrier (x - y) =
            -(barrier (x + y) - barrier x) - (barrier (x - y) - barrier x) := by ring
        rw [heq]
        calc |-(barrier (x + y) - barrier x) - (barrier (x - y) - barrier x)|
            ≤ |-(barrier (x + y) - barrier x)| + |barrier (x - y) - barrier x| := abs_sub _ _
          _ = |barrier (x + y) - barrier x| + |barrier (x - y) - barrier x| := by rw [abs_neg]
          _ ≤ (1 / 2) * y + (1 / 2) * y := add_le_add h1 h2
          _ = y := by ring
      calc |2 * barrier x - barrier (x + y) - barrier (x - y)| / y ^ (1 + (3 / 2 : ℝ))
          ≤ y / y ^ (1 + (3 / 2 : ℝ)) := div_le_div_of_nonneg_right htri (Real.rpow_nonneg hy0.le _)
        _ = y ^ (-(3 / 2 : ℝ)) := by
            calc y / y ^ (1 + (3 / 2 : ℝ))
                = y ^ (1 : ℝ) / y ^ (1 + (3 / 2 : ℝ)) := by rw [Real.rpow_one]
              _ = y ^ ((1 : ℝ) - (1 + (3 / 2 : ℝ))) := (Real.rpow_sub hy0 _ _).symm
              _ = y ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => (2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (volume.restrict (Ioi 0)) := by
    refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · exact ((continuous_const.sub (hcont.comp (continuous_const.add continuous_id))).sub
        (hcont.comp (continuous_const.sub continuous_id))).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  have hint : IntegrableOn
      (fun y : ℝ => (2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume := by
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]; exact hpt y hy
  refine ⟨hint, ?_⟩
  have hdom_val : ∫ y in Ioi (0 : ℝ), (if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ))) = 6 := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hdom_int.mono_set fun y hy => hy.1) (hdom_int.mono_set (Ioi_subset_Ioi zero_le_one))]
    have h1 : ∫ y in Ioc (0 : ℝ) 1, (if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ))) = 4 := by
      have hc : ∫ y in Ioc (0 : ℝ) 1, (if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ))) =
          ∫ y in Ioc (0 : ℝ) 1, 2 * y ^ (-(1 / 2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy => by simp [hy.2]
      rw [hc, integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2)))]
      have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [he, Real.one_rpow, Real.zero_rpow (by norm_num)]; ring
    have h2 : ∫ y in Ioi (1 : ℝ), (if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ))) = 2 := by
      have hc : ∫ y in Ioi (1 : ℝ), (if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ))) =
          ∫ y in Ioi (1 : ℝ), y ^ (-(3 / 2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy => by simp [not_le.mpr (show (1 : ℝ) < y from hy)]
      rw [hc, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
      have he : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [he, Real.one_rpow]; ring
    rw [h1, h2]; norm_num
  unfold fractionalLaplacian
  change |(∫ y in Ioi (0 : ℝ), (2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K| ≤ _
  rw [abs_div, abs_of_pos denom32K_pos]
  refine div_le_div_of_nonneg_right ?_ denom32K_pos.le
  calc |∫ y in Ioi (0 : ℝ), (2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ))|
      ≤ ∫ y in Ioi (0 : ℝ), |(2 * barrier x - barrier (x + y) - barrier (x - y)) / y ^ (1 + (3 / 2 : ℝ))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioi (0 : ℝ), (if y ≤ 1 then 2 * y ^ (-(1 / 2 : ℝ)) else y ^ (-(3 / 2 : ℝ))) :=
        setIntegral_mono_on hint.abs hdom_int measurableSet_Ioi hpt
    _ = 6 := hdom_val

lemma deriv_nonneg_of_max_left {g : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hdiff : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Icc a t, g s ≤ g t) :
    0 ≤ deriv g t := by
  have htend : Tendsto (fun s => (g s - g t) / (s - t)) (𝓝[<] t) (𝓝 (deriv g t)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun s hs => ne_of_lt hs))
    refine h.congr fun s => ?_
    simp [slope_def_field]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le⟩)) (sub_neg.mpr hs.2).le

lemma barrier_upper_bound {τ M sgn : ℝ} (hτ0 : 0 < τ) (hM : 0 ≤ M) (hsgn : |sgn| = 1)
    {u : BCF τ}
    (hu0 : ∀ x, u (⟨0, ⟨le_rfl, hτ0.le⟩⟩, x) ≤ M)
    (hslice : ∀ t ∈ Ioo (0 : ℝ) τ, CInfBounded (fun y => u (clampIcc hτ0.le t, y)))
    (hdt_diff : ∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ, DifferentiableAt ℝ (fun r => u (clampIcc hτ0.le r, x)) t)
    (hpde : ∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ,
      deriv (fun r => u (clampIcc hτ0.le r, x)) t +
        fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ0.le t, y)) x +
        sgn * u (clampIcc hτ0.le t, x) * deriv (fun y => u (clampIcc hτ0.le t, y)) x = 0) :
    ∀ t : Icc (0 : ℝ) τ, ∀ x : ℝ, u (t, x) ≤ M := by
  have hlt_tau : ∀ τ' ∈ Ioo (0 : ℝ) τ, ∀ t : Icc (0 : ℝ) τ, (t : ℝ) ≤ τ' → ∀ x : ℝ, u (t, x) ≤ M := by
    intro τ' hτ' t0 ht0_le x0
    by_contra hgt
    push Not at hgt
    let η : ℝ := u (t0, x0) - M
    have hη : 0 < η := sub_pos.mpr hgt
    let ε : ℝ := η / (4 * (τ' + 1))
    have hε : 0 < ε := div_pos hη (by linarith [hτ'.1])
    let Bφ : ℝ := 6 / denom32K
    have hBφ_nn : 0 ≤ Bφ := div_nonneg (by norm_num) denom32K_pos.le
    let δ : ℝ := min (ε / (2 * (Bφ + ‖u‖ + 1))) (η / (4 * barrier x0))
    have hδ : 0 < δ := lt_min (div_pos hε (by have := norm_nonneg u; linarith))
      (div_pos hη (mul_pos (by norm_num) (barrier_pos x0)))
    let h : ℝ × ℝ → ℝ := fun p => u (clampIcc hτ0.le p.1, p.2) - M - ε * p.1 - δ * barrier p.2
    have hcont_b : Continuous barrier := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_barrier z).continuousAt
    have hh_cont : Continuous h :=
      (((u.continuous.comp ((continuous_clampIcc hτ0.le).comp continuous_fst |>.prodMk continuous_snd)).sub
        continuous_const).sub (continuous_const.mul continuous_fst)).sub
        (continuous_const.mul (hcont_b.comp continuous_snd))
    have hh0_pos : η / 2 ≤ h (t0, x0) := by
      dsimp only [h]
      have hcl : clampIcc hτ0.le (t0 : ℝ) = t0 := Subtype.ext (clampIcc_of_mem hτ0.le t0.2)
      rw [hcl]
      have h1 : ε * (t0 : ℝ) ≤ η / 4 := by
        dsimp only [ε]
        have hle1 : (t0 : ℝ) / (τ' + 1) ≤ 1 := (div_le_one (by linarith [hτ'.1])).mpr (by linarith)
        calc η / (4 * (τ' + 1)) * (t0 : ℝ) = (η / 4) * ((t0 : ℝ) / (τ' + 1)) := by field_simp
          _ ≤ (η / 4) * 1 := mul_le_mul_of_nonneg_left hle1 (by linarith)
          _ = η / 4 := mul_one _
      have h2 : δ * barrier x0 ≤ η / 4 := by
        have hle : δ ≤ η / (4 * barrier x0) := min_le_right _ _
        calc δ * barrier x0 ≤ (η / (4 * barrier x0)) * barrier x0 :=
              mul_le_mul_of_nonneg_right hle (barrier_pos x0).le
          _ = η / 4 := by field_simp [(barrier_pos x0).ne']
      dsimp only [η] at *; linarith
    let R : ℝ := max (|x0| + 1) (((‖u‖ + M + 1) / δ + 1) ^ (2 : ℕ))
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let Kbox : Set (ℝ × ℝ) := Icc (0 : ℝ) τ' ×ˢ Icc (-R) R
    have hK_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hK_ne : Kbox.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, hτ'.1.le⟩, ⟨by linarith, by linarith⟩⟩⟩
    obtain ⟨⟨ts, xs⟩, hts_xs_mem, hmax_box⟩ := hK_comp.exists_isMaxOn hK_ne hh_cont.continuousOn
    have hmax_glob : ∀ t ∈ Icc (0 : ℝ) τ', ∀ x : ℝ, h (t, x) ≤ h (ts, xs) := by
      intro t ht x
      by_cases hx : x ∈ Icc (-R) R
      · exact hmax_box ⟨ht, hx⟩
      · have hx_gt : R < |x| := by
          rw [mem_Icc] at hx; push Not at hx
          rcases lt_or_ge x (-R) with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith [hx h2])]; exact hx h2
        have hbar_gt : (‖u‖ + M + 1) / δ < barrier x := by
          have hbase : 0 ≤ (‖u‖ + M + 1) / δ + 1 := by
            have := norm_nonneg u; positivity
          have hR_ge : ((‖u‖ + M + 1) / δ + 1) ^ (2 : ℕ) ≤ R := le_max_right _ _
          have hx_ge : ((‖u‖ + M + 1) / δ + 1) ^ (2 : ℕ) < |x| := lt_of_le_of_lt hR_ge hx_gt
          have hsq : ((‖u‖ + M + 1) / δ + 1) ^ (4 : ℕ) < 1 + x ^ 2 := by
            have h1 : (((‖u‖ + M + 1) / δ + 1) ^ (2 : ℕ)) ^ (2 : ℕ) < |x| ^ (2 : ℕ) :=
              pow_lt_pow_left₀ hx_ge (sq_nonneg _) (by norm_num)
            rw [sq_abs] at h1
            have h4 : (((‖u‖ + M + 1) / δ + 1) ^ (2 : ℕ)) ^ (2 : ℕ) = ((‖u‖ + M + 1) / δ + 1) ^ (4 : ℕ) := by ring
            linarith
          have hpow : (‖u‖ + M + 1) / δ + 1 ≤ barrier x := by
            unfold barrier
            calc (‖u‖ + M + 1) / δ + 1
                = (((‖u‖ + M + 1) / δ + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hbase]; norm_num
              _ ≤ (1 + x ^ 2) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (pow_nonneg hbase 4) hsq.le (by norm_num)
          linarith
        have htx_neg : h (t, x) < 0 := by
          dsimp only [h]
          have hu_le : u (clampIcc hτ0.le t, x) ≤ ‖u‖ :=
            le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm _)
          have hδb : ‖u‖ + M + 1 < δ * barrier x := by
            have := mul_lt_mul_of_pos_left hbar_gt hδ
            rwa [mul_div_cancel₀ _ hδ.ne'] at this
          have hεt : 0 ≤ ε * t := mul_nonneg hε.le ht.1
          linarith
        have ht0_box : ((t0 : ℝ), x0) ∈ Kbox := by
          refine ⟨⟨t0.2.1, ht0_le⟩, ?_⟩
          have hxR : |x0| ≤ R := le_trans (by linarith) (le_max_left _ _)
          exact abs_le.mp hxR
        have hts_pos : 0 < h (ts, xs) := lt_of_lt_of_le (by linarith) (le_trans hh0_pos (hmax_box ht0_box))
        linarith
    have ht0_box : ((t0 : ℝ), x0) ∈ Kbox :=
      ⟨⟨t0.2.1, ht0_le⟩, abs_le.mp (le_trans (by linarith) (le_max_left _ _))⟩
    have hmax_pos : 0 < h (ts, xs) := lt_of_lt_of_le (by linarith) (le_trans hh0_pos (hmax_box ht0_box))
    have hts_pos : 0 < ts := by
      rcases lt_or_eq_of_le hts_xs_mem.1.1 with hlt | heq
      · exact hlt
      · exfalso
        have h0_le : h (0, xs) ≤ 0 := by
          dsimp only [h]
          have hcl0 : clampIcc hτ0.le 0 = ⟨0, ⟨le_rfl, hτ0.le⟩⟩ := Subtype.ext (clampIcc_of_mem hτ0.le ⟨le_rfl, hτ0.le⟩)
          rw [hcl0]
          have h1 := hu0 xs
          have h2 := barrier_ge_one xs
          nlinarith
        dsimp only at heq
        rw [heq] at h0_le; linarith
    have hts_Ioo : ts ∈ Ioo (0 : ℝ) τ := ⟨hts_pos, lt_of_le_of_lt hts_xs_mem.1.2 hτ'.2⟩
    have hdt_ge : ε ≤ deriv (fun r => u (clampIcc hτ0.le r, xs)) ts := by
      have hdiff_h : DifferentiableAt ℝ (fun r => h (r, xs)) ts :=
        (((hdt_diff ts hts_Ioo xs).sub (differentiableAt_const M)).sub
          ((differentiableAt_id).const_mul ε)).sub (differentiableAt_const (δ * barrier xs))
      have hd0 : 0 ≤ deriv (fun r => h (r, xs)) ts :=
        deriv_nonneg_of_max_left hts_pos hdiff_h fun s hs =>
          hmax_glob s ⟨hs.1, le_trans hs.2 hts_xs_mem.1.2⟩ xs
      have hdeq : HasDerivAt (fun r => h (r, xs))
          (deriv (fun r => u (clampIcc hτ0.le r, xs)) ts - ε) ts := by
        have h1 := (hdt_diff ts hts_Ioo xs).hasDerivAt
        have h2 : HasDerivAt (fun r => ε * r) ε ts := by simpa using (hasDerivAt_id ts).const_mul ε
        have h3 := ((h1.sub_const M).sub h2).sub_const (δ * barrier xs)
        simpa [h] using h3
      rw [hdeq.deriv] at hd0; linarith
    have hslice_ts := hslice ts hts_Ioo
    have hdx_eq : deriv (fun y => u (clampIcc hτ0.le ts, y)) xs =
        δ * ((1 / 2 : ℝ) * xs * (1 + xs ^ 2) ^ (-(3 / 4 : ℝ))) := by
      have hloc : IsLocalMax (fun y => h (ts, y)) xs :=
        Filter.Eventually.of_forall fun y => hmax_glob ts hts_xs_mem.1 y
      have hd0 : deriv (fun y => h (ts, y)) xs = 0 := hloc.deriv_eq_zero
      have hdu : HasDerivAt (fun y => u (clampIcc hτ0.le ts, y))
          (deriv (fun y => u (clampIcc hτ0.le ts, y)) xs) xs :=
        (hslice_ts.1.differentiable (by simp) xs).hasDerivAt
      have hdh : HasDerivAt (fun y => h (ts, y))
          (deriv (fun y => u (clampIcc hτ0.le ts, y)) xs -
            δ * ((1 / 2 : ℝ) * xs * (1 + xs ^ 2) ^ (-(3 / 4 : ℝ)))) xs := by
        have h1 := ((hdu.sub_const M).sub_const (ε * ts)).sub ((hasDerivAt_barrier xs).const_mul δ)
        rw [Pi.sub_def] at h1
        exact h1
      rw [hdh.deriv] at hd0; linarith
    have hfl_ge : -δ * Bφ ≤ fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ0.le ts, y)) xs := by
      have hbar_int := (barrier_fracLap_integrable_and_le xs).1
      have hbar_bd := (barrier_fracLap_integrable_and_le xs).2
      have hu_int : IntegrableOn
          (fun y : ℝ => (2 * u (clampIcc hτ0.le ts, xs) - u (clampIcc hτ0.le ts, xs + y) -
            u (clampIcc hτ0.le ts, xs - y)) / y ^ (1 + (3 / 2 : ℝ))) (Ioi 0) volume := by
        obtain ⟨M0, _, hM0⟩ := hslice_ts.2 0
        obtain ⟨M2, _, hM2⟩ := hslice_ts.2 2
        have hu1 : ∀ z, HasDerivAt (fun y => u (clampIcc hτ0.le ts, y))
            (iteratedDeriv 1 (fun y => u (clampIcc hτ0.le ts, y)) z) z := fun z => by
          rw [iteratedDeriv_one]
          exact (hslice_ts.1.differentiable (by simp) z).hasDerivAt
        have hu2 : ∀ z, HasDerivAt (iteratedDeriv 1 (fun y => u (clampIcc hτ0.le ts, y)))
            (iteratedDeriv 2 (fun y => u (clampIcc hτ0.le ts, y)) z) z := fun z => by
          have h := (hslice_ts.1.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1)) z).hasDerivAt
          rwa [← iteratedDeriv_succ] at h
        have hmeas : AEStronglyMeasurable
            (fun y : ℝ => (2 * u (clampIcc hτ0.le ts, xs) - u (clampIcc hτ0.le ts, xs + y) -
              u (clampIcc hτ0.le ts, xs - y)) / y ^ (1 + (3 / 2 : ℝ))) (volume.restrict (Ioi 0)) := by
          refine (ContinuousOn.div ?_ ?_ ?_).aestronglyMeasurable measurableSet_Ioi
          · have hc := hslice_ts.1.continuous
            exact ((continuous_const.sub (hc.comp (continuous_const.add continuous_id))).sub
              (hc.comp (continuous_const.sub continuous_id))).continuousOn
          · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
          · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
        refine (integrableOn_flDom M0 M2).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_eq_abs]
        exact abs_fracLap_integrand_le_flDom hu1 hu2 (fun z => by simpa using hM0 z) hM2 xs hy
      have hmono : δ * fractionalLaplacian (3 / 2) barrier xs ≤
          fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ0.le ts, y)) xs := by
        unfold fractionalLaplacian
        change δ * ((∫ y in Ioi (0 : ℝ), (2 * barrier xs - barrier (xs + y) - barrier (xs - y)) /
            y ^ (1 + (3 / 2 : ℝ))) / denom32K) ≤
          (∫ y in Ioi (0 : ℝ), (2 * u (clampIcc hτ0.le ts, xs) - u (clampIcc hτ0.le ts, xs + y) -
            u (clampIcc hτ0.le ts, xs - y)) / y ^ (1 + (3 / 2 : ℝ))) / denom32K
        rw [← mul_div_assoc, ← integral_const_mul]
        refine div_le_div_of_nonneg_right ?_ denom32K_pos.le
        refine setIntegral_mono_on (hbar_int.const_mul δ) hu_int measurableSet_Ioi fun y hy => ?_
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (show 0 < y from hy).le _)
        have hp := hmax_glob ts hts_xs_mem.1 (xs + y)
        have hm := hmax_glob ts hts_xs_mem.1 (xs - y)
        dsimp only [h] at hp hm
        linarith
      have hneg : -Bφ ≤ fractionalLaplacian (3 / 2) barrier xs := (abs_le.mp hbar_bd).1
      calc -δ * Bφ = δ * (-Bφ) := by ring
        _ ≤ δ * fractionalLaplacian (3 / 2) barrier xs := mul_le_mul_of_nonneg_left hneg hδ.le
        _ ≤ fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ0.le ts, y)) xs := hmono
    have hnl_bd : |sgn * u (clampIcc hτ0.le ts, xs) * deriv (fun y => u (clampIcc hτ0.le ts, y)) xs| ≤ δ * ‖u‖ := by
      rw [hdx_eq, abs_mul, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hδ]
      have hu_bd : |u (clampIcc hτ0.le ts, xs)| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using u.norm_coe_le_norm (clampIcc hτ0.le ts, xs)
      have hb' := abs_barrier'_le xs
      calc |u (clampIcc hτ0.le ts, xs)| * (δ * |(1 / 2 : ℝ) * xs * (1 + xs ^ 2) ^ (-(3 / 4 : ℝ))|)
          ≤ ‖u‖ * (δ * (1 / 2 : ℝ)) := by gcongr
        _ ≤ δ * ‖u‖ := by nlinarith [norm_nonneg u]
    have hnl_ge : -(δ * ‖u‖) ≤ sgn * u (clampIcc hτ0.le ts, xs) * deriv (fun y => u (clampIcc hτ0.le ts, y)) xs :=
      (abs_le.mp hnl_bd).1
    have hδ_small : δ * (Bφ + ‖u‖) ≤ ε / 2 := by
      have hle : δ ≤ ε / (2 * (Bφ + ‖u‖ + 1)) := min_le_left _ _
      have hpos : 0 < Bφ + ‖u‖ + 1 := by have := norm_nonneg u; linarith
      calc δ * (Bφ + ‖u‖) ≤ δ * (Bφ + ‖u‖ + 1) := by nlinarith
        _ ≤ (ε / (2 * (Bφ + ‖u‖ + 1))) * (Bφ + ‖u‖ + 1) := by gcongr
        _ = ε / 2 := by field_simp [hpos.ne']
    have heq0 := hpde ts hts_Ioo xs
    linarith
  intro t x
  by_cases ht_lt : (t : ℝ) < τ
  · rcases eq_or_lt_of_le t.2.1 with h0 | hpos
    · have hteq : t = ⟨0, ⟨le_rfl, hτ0.le⟩⟩ := Subtype.ext h0.symm
      rw [hteq]; exact hu0 x
    · exact hlt_tau (t : ℝ) ⟨hpos, ht_lt⟩ t le_rfl x
  · have hteq : (t : ℝ) = τ := le_antisymm t.2.2 (not_lt.mp ht_lt)
    have hcont : Continuous (fun s : ℝ => u (clampIcc hτ0.le s, x)) :=
      u.continuous.comp ((continuous_clampIcc hτ0.le).prodMk continuous_const)
    have htend : Tendsto (fun s : ℝ => u (clampIcc hτ0.le s, x)) (𝓝[<] τ) (𝓝 (u (t, x))) := by
      have h := (hcont.continuousAt (x := τ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))
      have hcl : clampIcc hτ0.le τ = t := Subtype.ext (by rw [clampIcc_of_mem hτ0.le ⟨hτ0.le, le_rfl⟩, hteq])
      rwa [hcl] at h
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
    exact hlt_tau s hs (clampIcc hτ0.le s) (by rw [clampIcc_of_mem hτ0.le ⟨hs.1.le, hs.2.le⟩]) x

lemma fracLap_neg (f : ℝ → ℝ) (x : ℝ) :
    fractionalLaplacian (3 / 2) (fun y => -f y) x = -fractionalLaplacian (3 / 2) f x := by
  unfold fractionalLaplacian
  have hrew : (fun y : ℝ => (2 * -f x - -f (x + y) - -f (x - y)) / y ^ (1 + (3 / 2 : ℝ))) =
      fun y : ℝ => -((2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))) := by
    ext y; ring
  rw [hrew, integral_neg, neg_div]

lemma maximum_principle_BCF {τ M : ℝ} (hτ0 : 0 < τ) (hM : 0 ≤ M)
    {u : BCF τ}
    (hu0 : ∀ x, |u (⟨0, ⟨le_rfl, hτ0.le⟩⟩, x)| ≤ M)
    (hslice : ∀ t ∈ Ioo (0 : ℝ) τ, CInfBounded (fun y => u (clampIcc hτ0.le t, y)))
    (hdt_diff : ∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ, DifferentiableAt ℝ (fun r => u (clampIcc hτ0.le r, x)) t)
    (hpde : ∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ,
      deriv (fun r => u (clampIcc hτ0.le r, x)) t +
        fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ0.le t, y)) x +
        u (clampIcc hτ0.le t, x) * deriv (fun y => u (clampIcc hτ0.le t, y)) x = 0) :
    ∀ t : Icc (0 : ℝ) τ, ∀ x : ℝ, |u (t, x)| ≤ M := by
  have hup := barrier_upper_bound hτ0 hM (sgn := 1) (by norm_num) (u := u)
    (fun x => (abs_le.mp (hu0 x)).2) hslice hdt_diff
    (fun t ht x => by simpa using hpde t ht x)
  have hneg_slice : ∀ t ∈ Ioo (0 : ℝ) τ, CInfBounded (fun y => (-u) (clampIcc hτ0.le t, y)) := by
    intro t ht
    obtain ⟨hcd, hbd⟩ := hslice t ht
    refine ⟨hcd.neg, fun n => ?_⟩
    obtain ⟨Mn, hMn, hMbd⟩ := hbd n
    refine ⟨Mn, hMn, fun x => ?_⟩
    have hiter : iteratedDeriv n (fun y => -u (clampIcc hτ0.le t, y)) x =
        -iteratedDeriv n (fun y => u (clampIcc hτ0.le t, y)) x := by
      have h : (fun y => -u (clampIcc hτ0.le t, y)) = -fun y => u (clampIcc hτ0.le t, y) := rfl
      rw [h, iteratedDeriv_neg]
    simpa [BoundedContinuousFunction.neg_apply, hiter, abs_neg] using hMbd x
  have hlo := barrier_upper_bound hτ0 hM (sgn := -1) (by norm_num) (u := -u)
    (fun x => by simp only [BoundedContinuousFunction.neg_apply]; linarith [(abs_le.mp (hu0 x)).1])
    hneg_slice
    (fun t ht x => (hdt_diff t ht x).neg)
    (fun t ht x => by
      simp only [BoundedContinuousFunction.neg_apply]
      have hd1 : deriv (fun r => -u (clampIcc hτ0.le r, x)) t = -deriv (fun r => u (clampIcc hτ0.le r, x)) t :=
        ((hdt_diff t ht x).hasDerivAt.neg).deriv
      have hd2 : deriv (fun y => -u (clampIcc hτ0.le t, y)) x = -deriv (fun y => u (clampIcc hτ0.le t, y)) x :=
        (((hslice t ht).1.differentiable (by simp) x).hasDerivAt.neg).deriv
      rw [hd1, hd2, fracLap_neg]
      linarith [hpde t ht x])
  intro t x
  rw [abs_le]
  exact ⟨by have := hlo t x; simp only [BoundedContinuousFunction.neg_apply] at this; linarith, hup t x⟩

lemma conv_K_conv_K {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ} {M : ℝ}
    (hh_cont : Continuous h) (hh_bd : ∀ z, |h z| ≤ M) (x : ℝ) :
    ∫ y : ℝ, K r y * (∫ w : ℝ, K s w * h (x - y - w)) = ∫ z : ℝ, K (r + s) z * h (x - z) := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hh_bd 0)
  have hF_meas : Measurable (fun p : ℝ × ℝ => K r p.1 * (K s (p.2 - p.1) * h (x - p.2))) :=
    ((continuous_K hr).measurable.comp measurable_fst).mul
      (((continuous_K hs).measurable.comp (measurable_snd.sub measurable_fst)).mul
        (hh_cont.measurable.comp (measurable_const.sub measurable_snd)))
  have hF_prod : Integrable (fun p : ℝ × ℝ => K r p.1 * (K s (p.2 - p.1) * h (x - p.2))) (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards with y
      refine (((integrable_K hs).abs.comp_sub_right y).const_mul (|K r y| * M)).mono'
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hhz := hh_bd (x - z)
      calc |K r y| * (|K s (z - y)| * |h (x - z)|)
          ≤ |K r y| * (|K s (z - y)| * M) := by gcongr
        _ = |K r y| * M * |K s (z - y)| := by ring
    · have hmeas : AEStronglyMeasurable (fun y : ℝ => ∫ z : ℝ, ‖K r y * (K s (z - y) * h (x - z))‖) volume :=
        hF_meas.norm.aestronglyMeasurable.integral_prod_right'
      refine ((integrable_K hr).abs.const_mul (M * ∫ u : ℝ, |K s u|)).mono' hmeas ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hslice_int : Integrable (fun z : ℝ => ‖K r y * (K s (z - y) * h (x - z))‖) volume := by
        refine (((integrable_K hs).abs.comp_sub_right y).const_mul (|K r y| * M)).mono'
          (hF_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_mul]
        have hhz := hh_bd (x - z)
        calc |K r y| * (|K s (z - y)| * |h (x - z)|)
            ≤ |K r y| * (|K s (z - y)| * M) := by gcongr
          _ = |K r y| * M * |K s (z - y)| := by ring
      calc ∫ z : ℝ, ‖K r y * (K s (z - y) * h (x - z))‖
          ≤ ∫ z : ℝ, (|K r y| * M) * |K s (z - y)| :=
            integral_mono hslice_int (((integrable_K hs).abs.comp_sub_right y).const_mul _) fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hhz := hh_bd (x - z)
              calc |K r y| * (|K s (z - y)| * |h (x - z)|)
                  ≤ |K r y| * (|K s (z - y)| * M) := by gcongr
                _ = |K r y| * M * |K s (z - y)| := by ring
        _ = (|K r y| * M) * ∫ z : ℝ, |K s (z - y)| := integral_const_mul _ _
        _ = (|K r y| * M) * ∫ u : ℝ, |K s u| := by rw [integral_sub_right_eq_self (μ := volume) (fun u => |K s u|) y]
        _ = (M * ∫ u : ℝ, |K s u|) * |K r y| := by ring
  have hshift : ∀ y : ℝ, K r y * (∫ w : ℝ, K s w * h (x - y - w)) =
      ∫ z : ℝ, K r y * (K s (z - y) * h (x - z)) := by
    intro y
    rw [← integral_const_mul]
    have h1 := integral_sub_right_eq_self (μ := volume) (fun w => K r y * (K s w * h (x - y - w))) y
    rw [← h1]
    congr 1; ext z
    have hz : x - y - (z - y) = x - z := by ring
    rw [hz]
  simp_rw [hshift]
  rw [integral_integral_swap hF_prod]
  congr 1; ext z
  have hrew : (fun y : ℝ => K r y * (K s (z - y) * h (x - z))) =
      fun y : ℝ => (K r y * K s (z - y)) * h (x - z) := by ext y; ring
  rw [hrew, integral_mul_const, K_semigroup hr hs z]

lemma overlap_agreement {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ tauOf 1)
    {f1 : ℝ → ℝ} (hf1 : CInfBounded f1) (hf1_bd : ∀ x, |f1 x| ≤ 1)
    {u1 u1x : BCF τ}
    (hu1_eq : u1 = linProp hf1.1.continuous hf1_bd + duhamelBilin hτ.le u1 u1)
    (hu1_dx : ∀ t x, HasDerivAt (fun y => u1 (t, y)) (u1x (t, x)) x)
    (hu1_bd : ∀ t x, |u1 (t, x)| ≤ 1)
    {u2 u2x : BCF τ}
    (hu2_ball : ‖u2‖ ≤ Rball 1)
    (hu2_eq : u2 = linProp (u1.continuous.comp (continuous_const.prodMk continuous_id))
      (fun x => hu1_bd ⟨τ / 2, ⟨by linarith, by linarith⟩⟩ x) + duhamelBilin hτ.le u2 u2)
    (hu2_dx : ∀ t x, HasDerivAt (fun y => u2 (t, y)) (u2x (t, x)) x) :
    ∀ r : ℝ, ∀ hr : r ∈ Icc (0 : ℝ) (τ / 2), ∀ x : ℝ,
      u2 (⟨r, ⟨hr.1, le_trans hr.2 (by linarith)⟩⟩, x) =
      u1 (⟨τ / 2 + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩, x) := by
  let τ2 : ℝ := τ / 2
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; linarith
  have hτ2_le_τ : τ2 ≤ τ := by dsimp [τ2]; linarith
  have hτ2_add : τ2 + τ2 = τ := by dsimp [τ2]; ring
  let tτ2 : Icc (0 : ℝ) τ := ⟨τ2, ⟨hτ2_pos.le, hτ2_le_τ⟩⟩
  let f2 : ℝ → ℝ := fun x => u1 (tτ2, x)
  have hf2_cont : Continuous f2 := u1.continuous.comp (continuous_const.prodMk continuous_id)
  have hf2_bd : ∀ x, |f2 x| ≤ 1 := fun x => hu1_bd tτ2 x
  let v1 : BCF τ2 := u1.compContinuous
    ⟨fun p => (⟨τ2 + p.1.1, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2, hτ2_add]⟩⟩, p.2),
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd⟩
  let v1x : BCF τ2 := u1x.compContinuous
    ⟨fun p => (⟨τ2 + p.1.1, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2, hτ2_add]⟩⟩, p.2),
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd⟩
  let v2 : BCF τ2 := u2.compContinuous
    ⟨fun p => (⟨p.1.1, ⟨p.1.2.1, le_trans p.1.2.2 hτ2_le_τ⟩⟩, p.2),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
  let v2x : BCF τ2 := u2x.compContinuous
    ⟨fun p => (⟨p.1.1, ⟨p.1.2.1, le_trans p.1.2.2 hτ2_le_τ⟩⟩, p.2),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
  have hv1_ball : v1 ∈ Metric.closedBall (0 : BCF τ2) (Rball 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (BoundedContinuousFunction.norm_le (by have := normG_pos; dsimp [Rball]; linarith)).mpr fun p => ?_
    rw [Real.norm_eq_abs]
    have h1 : |v1 p| ≤ 1 := hu1_bd _ p.2
    have h2 : (1 : ℝ) ≤ Rball 1 := by
      dsimp only [Rball]
      have hG1 : (1 : ℝ) ≤ normG := by
        calc (1 : ℝ) = ∫ z, G z := integral_G.symm
          _ ≤ |∫ z, G z| := le_abs_self _
          _ ≤ ∫ z, |G z| := abs_integral_le_integral_abs
      linarith
    linarith
  have hv2_ball : v2 ∈ Metric.closedBall (0 : BCF τ2) (Rball 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (BoundedContinuousFunction.norm_le (le_trans (norm_nonneg u2) hu2_ball)).mpr fun p => ?_
    exact le_trans (u2.norm_coe_le_norm _) hu2_ball
  have hv2_eq : v2 = linProp hf2_cont hf2_bd + duhamelBilin hτ2_pos.le v2 v2 := by
    ext ⟨r, x⟩
    simp only [BoundedContinuousFunction.add_apply]
    rcases eq_or_lt_of_le r.2.1 with h0 | hr_pos
    · have hr0 : r = ⟨0, ⟨le_rfl, hτ2_pos.le⟩⟩ := Subtype.ext h0.symm
      subst hr0
      rw [linProp_zero hτ2_pos.le, duhamelBilin_zero_time hτ2_pos.le, add_zero]
      have h20 := congrArg (fun w : BCF τ => w (⟨0, ⟨le_rfl, hτ.le⟩⟩, x)) hu2_eq
      rw [BoundedContinuousFunction.add_apply, linProp_zero hτ.le, duhamelBilin_zero_time hτ.le, add_zero] at h20
      exact h20
    · let rτ : Icc (0 : ℝ) τ := ⟨r.1, ⟨r.2.1, le_trans r.2.2 hτ2_le_τ⟩⟩
      have hv2_dx : ∀ t y, HasDerivAt (fun z => v2 (t, z)) (v2x (t, y)) y :=
        fun t y => hu2_dx ⟨t.1, ⟨t.2.1, le_trans t.2.2 hτ2_le_τ⟩⟩ y
      rw [duhamelBilin_eq_nonsingular hτ2_pos.le hv2_dx hv2_dx hr_pos x]
      have h2r := congrArg (fun w : BCF τ => w (rτ, x)) hu2_eq
      rw [BoundedContinuousFunction.add_apply, duhamelBilin_eq_nonsingular hτ.le hu2_dx hu2_dx hr_pos x] at h2r
      change u2 (rτ, x) = _
      rw [h2r, linProp_apply, linProp_apply]
      congr 1; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hr_pos.le] at hs
      have hs_τ2 : s ∈ Icc (0 : ℝ) τ2 := ⟨hs.1, le_trans hs.2 r.2.2⟩
      have hs_τ : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, le_trans hs_τ2.2 hτ2_le_τ⟩
      have hcl1 : clampIcc hτ.le s = ⟨s, hs_τ⟩ := Subtype.ext (clampIcc_of_mem hτ.le hs_τ)
      have hcl2 : clampIcc hτ2_pos.le s = ⟨s, hs_τ2⟩ := Subtype.ext (clampIcc_of_mem hτ2_pos.le hs_τ2)
      congr 1; ext z
      simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply, hcl1, hcl2]
      rfl
  have hv1_eq : v1 = linProp hf2_cont hf2_bd + duhamelBilin hτ2_pos.le v1 v1 := by
    ext ⟨r, x⟩
    simp only [BoundedContinuousFunction.add_apply]
    rcases eq_or_lt_of_le r.2.1 with h0 | hr_pos
    · have hr0 : r = ⟨0, ⟨le_rfl, hτ2_pos.le⟩⟩ := Subtype.ext h0.symm
      subst hr0
      rw [linProp_zero hτ2_pos.le, duhamelBilin_zero_time hτ2_pos.le, add_zero]
      change u1 (⟨τ2 + 0, _⟩, x) = u1 (tτ2, x)
      congr 1; apply Prod.ext; exact Subtype.ext (add_zero τ2); rfl
    · let tr : Icc (0 : ℝ) τ := ⟨τ2 + r.1, ⟨by linarith [r.2.1], by linarith [r.2.2, hτ2_add]⟩⟩
      have htr_pos : 0 < (tr : ℝ) := by dsimp [tr]; linarith [r.2.1]
      have hv1_dx : ∀ t y, HasDerivAt (fun z => v1 (t, z)) (v1x (t, y)) y :=
        fun t y => hu1_dx ⟨τ2 + t.1, ⟨by linarith [t.2.1], by linarith [t.2.2, hτ2_add]⟩⟩ y
      let g1 : BCF τ := -(u1 * u1x)
      have hg1_eq : ∀ (a : Icc (0 : ℝ) τ) y, -(1 / 2 : ℝ) * ((u1x * u1 + u1 * u1x) (a, y)) = g1 (a, y) := by
        intro a y; dsimp only [g1]
        simp only [BoundedContinuousFunction.neg_apply, BoundedContinuousFunction.add_apply,
          BoundedContinuousFunction.mul_apply]; ring
      have hu1_ns : ∀ (t : Icc (0 : ℝ) τ) (ht : 0 < (t : ℝ)) (y : ℝ),
          u1 (t, y) = (∫ z, K (t : ℝ) z * f1 (y - z)) +
            ∫ s in (0 : ℝ)..(t : ℝ), ∫ w, G w * g1 (clampIcc hτ.le s, y - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * w) := by
        intro t ht y
        have h := congrArg (fun w : BCF τ => w (t, y)) hu1_eq
        rw [BoundedContinuousFunction.add_apply, linProp_apply, conv_K_change_var ht f1 y,
          duhamelBilin_eq_nonsingular hτ.le hu1_dx hu1_dx ht y] at h
        rw [h]; congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [← integral_const_mul]
        congr 1; ext w
        have := hg1_eq (clampIcc hτ.le s) (y - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * w)
        calc -(1 / 2 : ℝ) * (G w * (u1x * u1 + u1 * u1x) (clampIcc hτ.le s, y - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * w))
            = G w * (-(1 / 2 : ℝ) * (u1x * u1 + u1 * u1x) (clampIcc hτ.le s, y - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * w)) := by ring
          _ = G w * g1 (clampIcc hτ.le s, y - ((t : ℝ) - s) ^ (2 / 3 : ℝ) * w) := by rw [this]
      rw [linProp_apply, conv_K_change_var hr_pos f2 x, duhamelBilin_eq_nonsingular hτ2_pos.le hv1_dx hv1_dx hr_pos x]
      have hf2_exp : ∀ y : ℝ, f2 (x - y) =
          (∫ w, K τ2 w * f1 (x - y - w)) +
          ∫ s in (0 : ℝ)..τ2, ∫ w, G w * g1 (clampIcc hτ.le s, x - y - (τ2 - s) ^ (2 / 3 : ℝ) * w) :=
        fun y => hu1_ns tτ2 hτ2_pos (x - y)
      have hterm1_int : Integrable (fun y : ℝ => K r.1 y * ∫ w, K τ2 w * f1 (x - y - w)) volume := by
        have hcont_in : Continuous (fun y : ℝ => ∫ w, K τ2 w * f1 (x - y - w)) := by
          refine continuous_of_dominated (F := fun y w => K τ2 w * f1 (x - y - w))
            (bound := fun w => |K τ2 w|) ?_ ?_ (integrable_K hτ2_pos).abs ?_
          · intro y
            exact ((continuous_K hτ2_pos).mul (hf1.1.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          · intro y; filter_upwards with w; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hf1_bd _)
          · filter_upwards with w
            exact continuous_const.mul (hf1.1.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const))
        refine ((integrable_K hr_pos).abs.const_mul (∫ w, |K τ2 w|)).mono'
          ((continuous_K hr_pos).mul hcont_in).aestronglyMeasurable ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, mul_comm (∫ w, |K τ2 w|)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hin : Integrable (fun w => K τ2 w * f1 (x - y - w)) volume := by
          refine (integrable_K hτ2_pos).abs.mono'
            ((continuous_K hτ2_pos).mul (hf1.1.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
          filter_upwards with w; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hf1_bd _)
        exact le_trans abs_integral_le_integral_abs (integral_mono hin.abs (integrable_K hτ2_pos).abs
          fun w => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf1_bd _))
      let H_ys : ℝ × ℝ → ℝ := fun p =>
        K r.1 p.1 * ∫ w : ℝ, G w * g1 (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)
      have hH_cont : Continuous H_ys := by
        have hinner : Continuous (fun p : ℝ × ℝ =>
            ∫ w : ℝ, G w * g1 (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)) := by
          refine continuous_of_dominated (F := fun (p : ℝ × ℝ) (w : ℝ) =>
              G w * g1 (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w))
            (bound := fun w => ‖g1‖ * |G w|) ?_ ?_ (integrable_G.abs.const_mul _) ?_
          · intro p
            exact (continuous_G.mul (g1.continuous.comp (continuous_const.prodMk
              (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
          · intro p; filter_upwards with w
            let pt := (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)
            rw [Real.norm_eq_abs, abs_mul, mul_comm ‖g1‖]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using g1.norm_coe_le_norm pt) (abs_nonneg _)
          · filter_upwards with w
            exact continuous_const.mul (g1.continuous.comp
              (((continuous_clampIcc hτ.le).comp continuous_snd).prodMk
                ((continuous_const.sub continuous_fst).sub
                  (((continuous_const.max (continuous_const.sub continuous_snd)).rpow_const
                    fun _ => Or.inr (by norm_num)).mul continuous_const))))
        exact ((continuous_K hr_pos).comp continuous_fst).mul hinner
      have hH_prod : Integrable H_ys (volume.prod (volume.restrict (Ioo (0 : ℝ) τ2))) := by
        have hdom : Integrable (fun p : ℝ × ℝ => ((normG * ‖g1‖) * |K r.1 p.1|) * (1 : ℝ))
            (volume.prod (volume.restrict (Ioo (0 : ℝ) τ2))) :=
          ((integrable_K hr_pos).abs.const_mul (normG * ‖g1‖)).mul_prod
            (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        refine hdom.mono' hH_cont.aestronglyMeasurable ?_
        filter_upwards with p
        dsimp only [H_ys]; rw [mul_one, Real.norm_eq_abs, abs_mul]
        have hin_bd : |∫ w : ℝ, G w * g1 (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)| ≤
            normG * ‖g1‖ := by
          have hin : Integrable (fun w : ℝ => G w * g1 (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)) volume := by
            refine (integrable_G.abs.const_mul ‖g1‖).mono'
              (continuous_G.mul (g1.continuous.comp (continuous_const.prodMk
                (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable ?_
            filter_upwards with w
            let pt := (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)
            rw [Real.norm_eq_abs, abs_mul, mul_comm ‖g1‖]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using g1.norm_coe_le_norm pt) (abs_nonneg _)
          calc |∫ w, _| ≤ ∫ w, |G w * _| := abs_integral_le_integral_abs
            _ ≤ ∫ w, |G w| * ‖g1‖ := integral_mono hin.abs (integrable_G.abs.mul_const _) fun w => by
                let pt := (clampIcc hτ.le p.2, x - p.1 - (max 0 (τ2 - p.2)) ^ (2 / 3 : ℝ) * w)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using g1.norm_coe_le_norm pt) (abs_nonneg _)
            _ = normG * ‖g1‖ := integral_mul_const _ _
        calc |K r.1 p.1| * |∫ w, _| ≤ |K r.1 p.1| * (normG * ‖g1‖) :=
              mul_le_mul_of_nonneg_left hin_bd (abs_nonneg _)
          _ = normG * ‖g1‖ * |K r.1 p.1| := by ring
      have hterm2_int : Integrable (fun y : ℝ => ∫ s in Ioo (0 : ℝ) τ2, H_ys (y, s)) volume :=
        hH_prod.integral_prod_left
      have hlin_split : ∫ y : ℝ, K r.1 y * f2 (x - y) =
          (∫ z : ℝ, K (r.1 + τ2) z * f1 (x - z)) +
          ∫ s in (0 : ℝ)..τ2, ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - ((τ2 + r.1) - s) ^ (2 / 3 : ℝ) * w) := by
        have hrew : (fun y : ℝ => K r.1 y * f2 (x - y)) =
            fun y => K r.1 y * (∫ w, K τ2 w * f1 (x - y - w)) + ∫ s in Ioo (0 : ℝ) τ2, H_ys (y, s) := by
          ext y
          rw [hf2_exp y, mul_add]
          congr 1
          rw [intervalIntegral.integral_of_le hτ2_pos.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          dsimp only [H_ys]; rw [max_eq_right (sub_nonneg.mpr hs.2.le)]
        rw [hrew, integral_add hterm1_int hterm2_int, conv_K_conv_K hr_pos hτ2_pos hf1.1.continuous hf1_bd x,
          integral_integral_swap hH_prod, intervalIntegral.integral_of_le hτ2_pos.le,
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hts_pos : 0 < τ2 - s := sub_pos.mpr hs.2
        have hrew_y : (fun y : ℝ => H_ys (y, s)) =
            fun y => K r.1 y * ∫ w : ℝ, K (τ2 - s) w * g1 (clampIcc hτ.le s, x - y - w) := by
          ext y; dsimp only [H_ys]; rw [max_eq_right hts_pos.le]
          rw [conv_K_change_var hts_pos (fun z => g1 (clampIcc hτ.le s, z)) (x - y)]
        rw [hrew_y, conv_K_conv_K hr_pos hts_pos (h := fun z => g1 (clampIcc hτ.le s, z))
          (g1.continuous.comp (continuous_const.prodMk continuous_id))
          (fun z => by simpa [Real.norm_eq_abs] using g1.norm_coe_le_norm (clampIcc hτ.le s, z)) x]
        have hadd_eq : r.1 + (τ2 - s) = (τ2 + r.1) - s := by ring
        rw [hadd_eq, ← conv_K_change_var (by linarith : 0 < (τ2 + r.1) - s) (fun z => g1 (clampIcc hτ.le s, z)) x]
      have hduh_shift : -(1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..r.1, ∫ w : ℝ,
            G w * ((v1x * v1 + v1 * v1x) (clampIcc hτ2_pos.le ρ, x - (r.1 - ρ) ^ (2 / 3 : ℝ) * w)) =
          ∫ s in τ2..(τ2 + r.1), ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - ((τ2 + r.1) - s) ^ (2 / 3 : ℝ) * w) := by
        rw [← intervalIntegral.integral_const_mul]
        have h1 : ∫ ρ in (0 : ℝ)..r.1, -(1 / 2 : ℝ) * ∫ w : ℝ,
              G w * ((v1x * v1 + v1 * v1x) (clampIcc hτ2_pos.le ρ, x - (r.1 - ρ) ^ (2 / 3 : ℝ) * w)) =
            ∫ ρ in (0 : ℝ)..r.1, ∫ w : ℝ, G w * g1 (clampIcc hτ.le (τ2 + ρ), x - ((τ2 + r.1) - (τ2 + ρ)) ^ (2 / 3 : ℝ) * w) := by
          refine intervalIntegral.integral_congr fun ρ hρ => ?_
          rw [uIcc_of_le hr_pos.le] at hρ
          have hρ_τ2 : ρ ∈ Icc (0 : ℝ) τ2 := ⟨hρ.1, le_trans hρ.2 r.2.2⟩
          have hcl_ρ : clampIcc hτ2_pos.le ρ = ⟨ρ, hρ_τ2⟩ := Subtype.ext (clampIcc_of_mem hτ2_pos.le hρ_τ2)
          have hcl_s : clampIcc hτ.le (τ2 + ρ) = ⟨τ2 + ρ, ⟨by linarith [hρ.1], by linarith [hρ_τ2.2, hτ2_add]⟩⟩ :=
            Subtype.ext (clampIcc_of_mem hτ.le ⟨by linarith [hρ.1], by linarith [hρ_τ2.2, hτ2_add]⟩)
          rw [← integral_const_mul]
          congr 1; ext w
          rw [show (τ2 + r.1) - (τ2 + ρ) = r.1 - ρ by ring]
          have := hg1_eq (clampIcc hτ.le (τ2 + ρ)) (x - (r.1 - ρ) ^ (2 / 3 : ℝ) * w)
          rw [hcl_ρ, hcl_s] at *
          dsimp only [v1, v1x]
          simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply,
            BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at *
          rw [← this]; ring
        rw [h1]
        have h2 := intervalIntegral.integral_comp_add_left
          (fun s => ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - ((τ2 + r.1) - s) ^ (2 / 3 : ℝ) * w)) τ2
          (a := (0 : ℝ)) (b := r.1)
        simpa [add_zero] using h2
      rw [hlin_split, hduh_shift]
      have hcont_g1 : ContinuousOn
          (fun s => ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - ((τ2 + r.1) - s) ^ (2 / 3 : ℝ) * w)) (Icc 0 (τ2 + r.1)) := by
        have hc : Continuous (fun s : ℝ =>
            ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - (max 0 ((τ2 + r.1) - s)) ^ (2 / 3 : ℝ) * w)) := by
          refine continuous_of_dominated (F := fun s w =>
              G w * g1 (clampIcc hτ.le s, x - (max 0 ((τ2 + r.1) - s)) ^ (2 / 3 : ℝ) * w))
            (bound := fun w => ‖g1‖ * |G w|) ?_ ?_ (integrable_G.abs.const_mul _) ?_
          · intro s
            exact (continuous_G.mul (g1.continuous.comp (continuous_const.prodMk
              (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
          · intro s; filter_upwards with w
            let pt := (clampIcc hτ.le s, x - (max 0 ((τ2 + r.1) - s)) ^ (2 / 3 : ℝ) * w)
            rw [Real.norm_eq_abs, abs_mul, mul_comm ‖g1‖]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using g1.norm_coe_le_norm pt) (abs_nonneg _)
          · filter_upwards with w
            exact continuous_const.mul (g1.continuous.comp
              ((continuous_clampIcc hτ.le).prodMk
                (continuous_const.sub (((continuous_const.max (continuous_const.sub continuous_id)).rpow_const
                  fun _ => Or.inr (by norm_num)).mul continuous_const))))
        exact hc.continuousOn.congr fun s hs => by dsimp only; rw [max_eq_right (sub_nonneg.mpr hs.2)]
      have hi1 : IntervalIntegrable (fun s => ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - ((τ2 + r.1) - s) ^ (2 / 3 : ℝ) * w)) volume 0 τ2 :=
        (hcont_g1.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hτ2_pos.le
      have hi2 : IntervalIntegrable (fun s => ∫ w : ℝ, G w * g1 (clampIcc hτ.le s, x - ((τ2 + r.1) - s) ^ (2 / 3 : ℝ) * w)) volume τ2 (τ2 + r.1) :=
        (hcont_g1.mono (Icc_subset_Icc_left hτ2_pos.le)).intervalIntegrable_of_Icc (by linarith)
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_comm r.1 τ2]
      exact hu1_ns tr htr_pos x
  obtain ⟨w, _, hw_uniq⟩ := exists_unique_duhamel_fixedPoint (M := 1) (τ := τ2) zero_lt_one hτ2_pos.le
    (le_trans hτ2_le_τ hτ_le) hf2_cont hf2_bd
  have h1 : v1 = w := hw_uniq v1 ⟨hv1_ball, hv1_eq⟩
  have h2 : v2 = w := hw_uniq v2 ⟨hv2_ball, hv2_eq⟩
  have h12 : v2 = v1 := h2.trans h1.symm
  intro r hr x
  exact congrArg (fun fn : BCF τ2 => fn (⟨r, hr⟩, x)) h12

lemma abs_u0_loc_le_one (x : ℝ) : |u0_loc x| ≤ 1 := by
  unfold u0_loc
  have hexp : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hden : 1 < Real.exp (2 * x) + 1 := by linarith
  have hdiv_pos : 0 < 2 / (Real.exp (2 * x) + 1) := by positivity
  have hdiv_lt : 2 / (Real.exp (2 * x) + 1) < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  rw [abs_le]; constructor <;> linarith

structure StepData (τ : ℝ) (hτ : 0 < τ) (f : ℝ → ℝ) (hf : CInfBounded f) (hf_bd : ∀ x, |f x| ≤ 1) where
  u : BCF τ
  ux : BCF τ
  norm_le : ‖u‖ ≤ Rball 1
  duhamel : u = linProp hf.1.continuous hf_bd + duhamelBilin hτ.le u u
  deriv_x : ∀ t x, HasDerivAt (fun y => u (t, y)) (ux (t, x)) x
  slice_smooth : ∀ t : Icc (0 : ℝ) τ, CInfBounded (fun x => u (t, x))
  contDiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => u (clampIcc hτ.le z.1, z.2)) (Ioo 0 τ ×ˢ univ)
  iterBdd : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ z ∈ Ioo (0 : ℝ) τ ×ˢ (univ : Set ℝ),
    ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ => u (clampIcc hτ.le w.1, w.2)) z‖ ≤ Mk
  pde : ∀ t ∈ Ioo (0 : ℝ) τ, ∀ x : ℝ,
    DifferentiableAt ℝ (fun r => u (clampIcc hτ.le r, x)) t ∧
    deriv (fun r => u (clampIcc hτ.le r, x)) t +
      fractionalLaplacian (3 / 2) (fun y => u (clampIcc hτ.le t, y)) x +
      u (clampIcc hτ.le t, x) * deriv (fun y => u (clampIcc hτ.le t, y)) x = 0
  abs_le_one : ∀ t : Icc (0 : ℝ) τ, ∀ x : ℝ, |u (t, x)| ≤ 1

def mkStepData {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ tauOf 1)
    {f : ℝ → ℝ} (hf : CInfBounded f) (hf_bd : ∀ x, |f x| ≤ 1) : StepData τ hτ f hf hf_bd := by
  have hex := local_smooth_solution zero_lt_one hτ hτ_le hf hf_bd
  let u := hex.choose
  have h1 := hex.choose_spec
  let ux := h1.choose
  have h2 := h1.choose_spec
  have habs : ∀ t : Icc (0 : ℝ) τ, ∀ x : ℝ, |u (t, x)| ≤ 1 := by
    refine maximum_principle_BCF hτ zero_le_one ?_
      (fun t _ => h2.2.2.2.1 (clampIcc hτ.le t))
      (fun t ht x => (h2.2.2.2.2.2.2 t ht x).1)
      (fun t ht x => (h2.2.2.2.2.2.2 t ht x).2)
    intro x
    have h0 := congrArg (fun w : BCF τ => w (⟨0, ⟨le_rfl, hτ.le⟩⟩, x)) h2.2.1
    rw [BoundedContinuousFunction.add_apply, linProp_zero hτ.le, duhamelBilin_zero_time hτ.le, add_zero] at h0
    rw [h0]; exact hf_bd x
  exact ⟨u, ux, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2, habs⟩

structure ChainNode (τ : ℝ) (hτ : 0 < τ) where
  init : ℝ → ℝ
  init_smooth : CInfBounded init
  init_bd : ∀ x, |init x| ≤ 1
  sol : StepData τ hτ init init_smooth init_bd

def globalChain : ℕ → ChainNode (tauOf 1) (tauOf_pos zero_lt_one)
  | 0 => ⟨u0_loc, CInfBounded_u0, abs_u0_loc_le_one,
      mkStepData (tauOf_pos zero_lt_one) le_rfl CInfBounded_u0 abs_u0_loc_le_one⟩
  | k + 1 =>
      let prev := globalChain k
      let τ := tauOf 1
      let hτ := tauOf_pos zero_lt_one
      let t_half : Icc (0 : ℝ) τ := ⟨τ / 2, ⟨by linarith, by linarith⟩⟩
      let f_next : ℝ → ℝ := fun x => prev.sol.u (t_half, x)
      let hf_next : CInfBounded f_next := prev.sol.slice_smooth t_half
      let hbd_next : ∀ x, |f_next x| ≤ 1 := fun x => prev.sol.abs_le_one t_half x
      ⟨f_next, hf_next, hbd_next, mkStepData hτ le_rfl hf_next hbd_next⟩

lemma globalChain_overlap (k : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (tauOf 1 / 2)) (x : ℝ) :
    (globalChain (k + 1)).sol.u (⟨r, ⟨hr.1, le_trans hr.2 (by linarith [tauOf_pos zero_lt_one])⟩⟩, x) =
    (globalChain k).sol.u (⟨tauOf 1 / 2 + r, ⟨by linarith [hr.1, tauOf_pos zero_lt_one], by linarith [hr.2]⟩⟩, x) := by
  let prev := globalChain k
  let next := globalChain (k + 1)
  exact overlap_agreement (tauOf_pos zero_lt_one) le_rfl prev.init_smooth prev.init_bd
    prev.sol.duhamel prev.sol.deriv_x prev.sol.abs_le_one
    next.sol.norm_le next.sol.duhamel next.sol.deriv_x r hr x

def uGlobal (t x : ℝ) : ℝ :=
  if t ≤ 0 then u0_loc x
  else
    let τ2 := tauOf 1 / 2
    let k := Nat.ceil (t / τ2) - 1
    (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (t - k * τ2), x)

lemma uGlobal_eq_chain_on_strip (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo ((k : ℝ) * (tauOf 1 / 2)) ((k : ℝ) * (tauOf 1 / 2) + tauOf 1)) (x : ℝ) :
    uGlobal s x = (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (s - (k : ℝ) * (tauOf 1 / 2)), x) := by
  let τ := tauOf 1
  have hτ : 0 < τ := tauOf_pos zero_lt_one
  let τ2 := τ / 2
  have hτ2 : 0 < τ2 := by dsimp [τ2]; linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hτ2.le) hs.1
  have hτ2_le : τ2 ≤ τ := by dsimp [τ2]; linarith
  have hτ2_add : τ2 + τ2 = τ := by dsimp [τ2]; ring
  let m : ℕ := Nat.ceil (s / τ2)
  have hm_ge : (k : ℝ) < s / τ2 := (lt_div_iff₀ hτ2).mpr hs.1
  have hm_lt : s / τ2 < (k : ℝ) + 2 := (div_lt_iff₀ hτ2).mpr (by dsimp [τ2] at hs ⊢; linarith [hs.2])
  have hm_ge_k1 : k + 1 ≤ m := by
    by_contra hlt; push Not at hlt
    have hle : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m ≤ k by omega)
    have : s / τ2 ≤ (m : ℝ) := Nat.le_ceil _
    linarith
  have hm_le_k2 : m ≤ k + 2 := Nat.ceil_le.mpr (by push_cast; linarith)
  have hcases : m = k + 1 ∨ m = k + 2 := by omega
  have huG_eval : ∀ (j : ℕ), m - 1 = j →
      uGlobal s x = (globalChain j).sol.u (clampIcc hτ.le (s - (j : ℝ) * τ2), x) := by
    intro j hj
    unfold uGlobal
    rw [if_neg (not_le.mpr hs_pos)]
    dsimp only
    change (globalChain (m - 1)).sol.u (clampIcc hτ.le (s - ((m - 1 : ℕ) : ℝ) * τ2), x) = _
    subst hj; rfl
  rcases hcases with hm1 | hm2
  · exact huG_eval k (by omega)
  · rw [huG_eval (k + 1) (by omega)]
    have hs_gt : ((k : ℝ) + 1) * τ2 < s := by
      have h1 : ((k + 1 : ℕ) : ℝ) < s / τ2 := by
        have hceil : (m : ℝ) < s / τ2 + 1 := Nat.ceil_lt_add_one (div_nonneg hs_pos.le hτ2.le)
        rw [hm2] at hceil; push_cast at hceil ⊢; linarith
      push_cast at h1; exact (lt_div_iff₀ hτ2).mp h1
    let r : ℝ := s - ((k + 1 : ℕ) : ℝ) * τ2
    have hr_mem : r ∈ Icc (0 : ℝ) τ2 := by
      dsimp only [r]; push_cast
      constructor <;> dsimp [τ2] at hs hs_gt ⊢ <;> linarith [hs.2]
    have hcl1 : clampIcc hτ.le (s - ((k + 1 : ℕ) : ℝ) * τ2) =
        ⟨r, ⟨hr_mem.1, le_trans hr_mem.2 hτ2_le⟩⟩ :=
      Subtype.ext (clampIcc_of_mem hτ.le ⟨hr_mem.1, le_trans hr_mem.2 hτ2_le⟩)
    have hcl2 : clampIcc hτ.le (s - (k : ℝ) * τ2) =
        ⟨τ2 + r, ⟨by linarith [hr_mem.1], by linarith [hr_mem.2, hτ2_add]⟩⟩ := by
      apply Subtype.ext
      have heq : s - (k : ℝ) * τ2 = τ2 + r := by dsimp [r]; push_cast; ring
      rw [heq, clampIcc_of_mem hτ.le ⟨by linarith [hr_mem.1], by linarith [hr_mem.2, hτ2_add]⟩]
    rw [hcl1, hcl2]
    exact globalChain_overlap k hr_mem x

lemma mem_strip_of_pos {t : ℝ} (ht : 0 < t) :
    let k := Nat.ceil (t / (tauOf 1 / 2)) - 1
    t ∈ Ioo ((k : ℝ) * (tauOf 1 / 2)) ((k : ℝ) * (tauOf 1 / 2) + tauOf 1) := by
  let τ := tauOf 1
  have hτ : 0 < τ := tauOf_pos zero_lt_one
  let τ2 := τ / 2
  have hτ2 : 0 < τ2 := by dsimp [τ2]; linarith
  let m := Nat.ceil (t / τ2)
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : t / τ2 ≤ 0 := by
      have hle : t / τ2 ≤ (m : ℝ) := Nat.le_ceil (t / τ2)
      rw [h0] at hle; simpa using hle
    exact not_lt.mpr this (div_pos ht hτ2))
  have hm_lt : (m : ℝ) < t / τ2 + 1 := Nat.ceil_lt_add_one (div_nonneg ht.le hτ2.le)
  have hm_ge : t / τ2 ≤ (m : ℝ) := Nat.le_ceil _
  have hkm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm_pos
  constructor
  · rw [hkm]; have h1 : (m : ℝ) - 1 < t / τ2 := by linarith
    exact (lt_div_iff₀ hτ2).mp h1
  · rw [hkm]
    have h1 : t ≤ (m : ℝ) * τ2 := (div_le_iff₀ hτ2).mp hm_ge
    dsimp [τ2] at h1 ⊢; linarith

lemma eLpNorm_u0_loc_top_ge_one : (1 : ℝ≥0∞) ≤ eLpNorm u0_loc ⊤ volume := by
  rw [eLpNorm_exponent_top, eLpNormEssSup]
  by_contra hlt
  push Not at hlt
  let c : ℝ := (essSup (fun x => ‖u0_loc x‖ₑ) volume).toReal
  have hc_lt1 : c < 1 := by
    have hne : essSup (fun x => ‖u0_loc x‖ₑ) volume ≠ ⊤ := ne_top_of_lt (lt_trans hlt ENNReal.one_lt_top)
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    simpa [c] using this
  let ε : ℝ := (1 - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let X : ℝ := Real.log (2 / ε) / 2 + 1
  have hgt_on : ∀ x ∈ Ioi X, essSup (fun z => ‖u0_loc z‖ₑ) volume < ‖u0_loc x‖ₑ := by
    intro x hx
    have hexp_gt : 2 / ε < Real.exp (2 * x) := by
      have h1 : Real.log (2 / ε) < 2 * x := by
        have hx' : X < x := hx
        dsimp [X] at hx'; linarith
      calc 2 / ε = Real.exp (Real.log (2 / ε)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (2 * x) := Real.exp_lt_exp.mpr h1
    have hdiv_lt : 2 / (Real.exp (2 * x) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < Real.exp (2 * x) * ε := (div_lt_iff₀ hε).mp hexp_gt
      linarith
    have hu_gt : 1 - ε < u0_loc x := by unfold u0_loc; linarith
    have hc_lt_u : c < |u0_loc x| := by
      have : c < 1 - ε := by dsimp [ε]; linarith
      exact lt_of_lt_of_le (lt_trans this hu_gt) (le_abs_self _)
    have hne : essSup (fun z => ‖u0_loc z‖ₑ) volume ≠ ⊤ := ne_top_of_lt (lt_trans hlt ENNReal.one_lt_top)
    rw [← ENNReal.ofReal_toReal hne, Real.enorm_eq_ofReal_abs]
    have hu_pos : 0 < u0_loc x := by
      have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
      dsimp [ε] at hu_gt; linarith
    exact ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr hu_pos.ne') |>.mpr hc_lt_u
  have hae : ∀ᵐ x ∂volume, ‖u0_loc x‖ₑ ≤ essSup (fun z => ‖u0_loc z‖ₑ) volume :=
    ae_le_essSup
  have hsub : Ioi X ⊆ {x | ¬ (‖u0_loc x‖ₑ ≤ essSup (fun z => ‖u0_loc z‖ₑ) volume)} := fun x hx hle =>
    not_lt.mpr hle (hgt_on x hx)
  have hvol0 : volume (Ioi X) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Real.volume_Ioi] at hvol0
  exact ENNReal.top_ne_zero hvol0

theorem exists_global_burgers_solution : ∃ u : ℝ → ℝ → ℝ, IsBurgersSolution (3 / 2) u0_loc u := by
  refine ⟨uGlobal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x => by simp [uGlobal]
  · intro ⟨t, x⟩ ⟨ht, _⟩
    let τ := tauOf 1
    let τ2 := τ / 2
    let k := Nat.ceil (t / τ2) - 1
    let U : Set (ℝ × ℝ) := Ioo ((k : ℝ) * τ2) ((k : ℝ) * τ2 + τ) ×ˢ (univ : Set ℝ)
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have htx_U : (t, x) ∈ U := ⟨mem_strip_of_pos ht, trivial⟩
    have hcd_k : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (z.1 - (k : ℝ) * τ2), z.2)) U := by
      have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (z.1 - (k : ℝ) * τ2, z.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      refine (globalChain k).sol.contDiff.comp hshift.contDiffOn fun z hz => ?_
      exact ⟨⟨sub_pos.mpr hz.1.1, by linarith [hz.1.2]⟩, trivial⟩
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (z.1 - (k : ℝ) * τ2), z.2)) (t, x) :=
      hcd_k.contDiffAt (hU_open.mem_nhds htx_U)
    have hev : Function.uncurry uGlobal =ᶠ[𝓝 (t, x)]
        fun z : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (z.1 - (k : ℝ) * τ2), z.2) := by
      filter_upwards [hU_open.mem_nhds htx_U] with z hz
      exact uGlobal_eq_chain_on_strip k hz.1 z.2
    exact (hcd_at.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro t ht
    have hle1 : eLpNorm (uGlobal t) ⊤ volume ≤ 1 := by
      rw [eLpNorm_exponent_top]
      refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs]
      let k := Nat.ceil (t / (tauOf 1 / 2)) - 1
      have hmem := mem_strip_of_pos ht
      rw [uGlobal_eq_chain_on_strip k hmem x]
      calc ENNReal.ofReal |(globalChain k).sol.u _| ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal ((globalChain k).sol.abs_le_one _ x)
        _ = 1 := ENNReal.ofReal_one
    exact le_trans hle1 eLpNorm_u0_loc_top_ge_one
  · intro τ1 T1 hτ1 hτ1T n
    let τ := tauOf 1
    have hτ : 0 < τ := tauOf_pos zero_lt_one
    let τ2 := τ / 2
    have hτ2 : 0 < τ2 := by dsimp [τ2]; linarith
    let Kmax : ℕ := Nat.ceil (T1 / τ2)
    let M_of : ℕ → ℝ := fun k => ((globalChain k).sol.iterBdd n).choose
    have hM_spec : ∀ k, ∀ z ∈ Ioo (0 : ℝ) τ ×ˢ (univ : Set ℝ),
        ‖iteratedFDeriv ℝ n (fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le w.1, w.2)) z‖ ≤ M_of k :=
      fun k => ((globalChain k).sol.iterBdd n).choose_spec.2
    let M : ℝ := ∑ k ∈ Finset.range (Kmax + 1), M_of k
    refine ⟨M, fun z hz => ?_⟩
    have hz_pos : 0 < z.1 := lt_of_lt_of_le hτ1 hz.1
    let k := Nat.ceil (z.1 / τ2) - 1
    have hk_le : k ≤ Kmax := by
      have h1 : Nat.ceil (z.1 / τ2) ≤ Nat.ceil (T1 / τ2) :=
        Nat.ceil_mono (div_le_div_of_nonneg_right hz.2 hτ2.le)
      omega
    have hstrip := mem_strip_of_pos hz_pos
    let U : Set (ℝ × ℝ) := Ioo ((k : ℝ) * τ2) ((k : ℝ) * τ2 + τ) ×ˢ (univ : Set ℝ)
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have hev : Function.uncurry uGlobal =ᶠ[𝓝 z]
        fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (w.1 - (k : ℝ) * τ2), w.2) := by
      filter_upwards [hU_open.mem_nhds ⟨hstrip, trivial⟩] with w hw
      exact uGlobal_eq_chain_on_strip k hw.1 w.2
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    have htrans : iteratedFDeriv ℝ n
        (fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (w.1 - (k : ℝ) * τ2), w.2)) z =
        iteratedFDeriv ℝ n
        (fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le w.1, w.2))
        (z.1 - (k : ℝ) * τ2, z.2) := by
      have h := congrFun (iteratedFDeriv_comp_add_left' (𝕜 := ℝ)
        (f := fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le w.1, w.2))
        n (-(k : ℝ) * τ2, (0 : ℝ))) z
      have hrew : (fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (w.1 - (k : ℝ) * τ2), w.2)) =
          fun w : ℝ × ℝ => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le ((-(k : ℝ) * τ2, (0 : ℝ)) + w).1,
            ((-(k : ℝ) * τ2, (0 : ℝ)) + w).2) := by
        ext w; simp [sub_eq_neg_add]
      rw [hrew, h]
      congr 1; apply Prod.ext <;> simp [sub_eq_neg_add]
    rw [htrans]
    have hstrip' : z.1 ∈ Ioo ((k : ℝ) * τ2) ((k : ℝ) * τ2 + τ) := hstrip
    have hbd_k := hM_spec k (z.1 - (k : ℝ) * τ2, z.2) ⟨⟨sub_pos.mpr hstrip'.1, by linarith [hstrip'.2]⟩, trivial⟩
    have hle_sum : M_of k ≤ M :=
      Finset.single_le_sum (fun j _ => ((globalChain j).sol.iterBdd n).choose_spec.1)
        (Finset.mem_range.mpr (by omega))
    exact le_trans hbd_k hle_sum
  · intro R hR r hr1 hr_top
    let τ := tauOf 1
    have hτ : 0 < τ := tauOf_pos zero_lt_one
    let τ2 := τ / 2
    have hτ2 : 0 < τ2 := by dsimp [τ2]; linarith
    have hτ2_le : τ2 ≤ τ := by dsimp [τ2]; linarith
    let u0_sol := (globalChain 0).sol.u
    have hu0_zero : ∀ x : ℝ, u0_sol (⟨0, ⟨le_rfl, hτ.le⟩⟩, x) = u0_loc x := by
      intro x
      have h0 := congrArg (fun w : BCF τ => w (⟨0, ⟨le_rfl, hτ.le⟩⟩, x)) (globalChain 0).sol.duhamel
      rw [BoundedContinuousFunction.add_apply, linProp_zero hτ.le, duhamelBilin_zero_time hτ.le, add_zero] at h0
      exact h0
    let μ : Measure ℝ := volume.restrict (Icc (-R) R)
    have hμ_fin : μ univ ≠ ⊤ := by
      dsimp only [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hr_pos : 0 < r.toReal := by
      have : (1 : ℝ) ≤ r.toReal := by
        have h := ENNReal.toReal_mono hr_top.ne hr1
        simpa using h
      linarith
    have hvol_ne_top : (μ univ) ^ (1 / r.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ_fin
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact Filter.Eventually.of_forall fun _ => le_top
    let ε_r : ℝ := ε.toReal / ((μ univ) ^ (1 / r.toReal) + 1).toReal
    have hε_r_pos : 0 < ε_r := by
      have h1 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      have h2 : 0 < ((μ univ) ^ (1 / r.toReal) + 1).toReal :=
        ENNReal.toReal_pos (by simp) (ENNReal.add_ne_top.mpr ⟨hvol_ne_top, ENNReal.one_ne_top⟩)
      exact div_pos h1 h2
    let Krect : Set (Icc (0 : ℝ) τ × ℝ) :=
      {p | (p.1 : ℝ) ∈ Icc 0 τ2 ∧ p.2 ∈ Icc (-R) R}
    have hKrect_comp : IsCompact Krect := by
      have himg : Krect = (fun q : ℝ × ℝ => (clampIcc hτ.le q.1, q.2)) '' (Icc 0 τ2 ×ˢ Icc (-R) R) := by
        ext ⟨t, x⟩; simp only [Krect, mem_ofPred_eq, mem_image, mem_prod]
        constructor
        · rintro ⟨ht, hx⟩
          refine ⟨(t.1, x), ⟨ht, hx⟩, ?_⟩
          exact Prod.ext (Subtype.ext (clampIcc_of_mem hτ.le t.2)) rfl
        · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, heq⟩
          have h1 : (clampIcc hτ.le s : ℝ) = s := clampIcc_of_mem hτ.le ⟨hs.1, le_trans hs.2 hτ2_le⟩
          have ht : (t : ℝ) = s := by have := congrArg (fun p : Icc (0 : ℝ) τ × ℝ => (p.1 : ℝ)) heq; linarith
          have hx : x = y := (congrArg Prod.snd heq).symm
          exact ⟨ht ▸ hs, hx ▸ hy⟩
      rw [himg]
      exact (isCompact_Icc.prod isCompact_Icc).image ((continuous_clampIcc hτ.le).comp continuous_fst |>.prodMk continuous_snd)
    have huc := hKrect_comp.uniformContinuousOn_of_continuous u0_sol.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_uc⟩ := huc ε_r hε_r_pos
    filter_upwards [Ioo_mem_nhdsGT (lt_min hτ2 hδ)] with t ht
    have ht_lt_τ2 : t < τ2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_lt_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hbound_pt : ∀ᵐ x ∂μ, ‖uGlobal t x - u0_loc x‖ ≤ ε_r := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hstrip : t ∈ Ioo ((0 : ℕ) * τ2) ((0 : ℕ) * τ2 + τ) := by
        simp; exact ⟨ht.1, lt_trans ht_lt_τ2 (by dsimp [τ2]; linarith)⟩
      rw [uGlobal_eq_chain_on_strip 0 hstrip x, Nat.cast_zero, zero_mul, sub_zero, ← hu0_zero x]
      let p1 : Icc (0 : ℝ) τ × ℝ := (clampIcc hτ.le t, x)
      let p0 : Icc (0 : ℝ) τ × ℝ := (⟨0, ⟨le_rfl, hτ.le⟩⟩, x)
      have hp1_mem : p1 ∈ Krect := ⟨by rw [clampIcc_of_mem hτ.le ⟨ht.1.le, le_trans ht_lt_τ2.le hτ2_le⟩]; exact ⟨ht.1.le, ht_lt_τ2.le⟩, hx⟩
      have hp0_mem : p0 ∈ Krect := ⟨⟨le_rfl, hτ2.le⟩, hx⟩
      have hdist : dist p1 p0 < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        change dist (clampIcc hτ.le t : ℝ) 0 < δ
        rw [clampIcc_of_mem hτ.le ⟨ht.1.le, le_trans ht_lt_τ2.le hτ2_le⟩, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht_lt_δ
      exact le_of_lt (by simpa [Real.dist_eq, Real.norm_eq_abs] using hδ_uc p1 hp1_mem p0 hp0_mem hdist)
    have heLp := eLpNorm_le_of_ae_bound (p := r) hbound_pt
    have hmul_le : μ univ ^ (1 / r.toReal) * ENNReal.ofReal ε_r ≤ ε := by
      have hden_pos : 0 < ((μ univ) ^ (1 / r.toReal) + 1).toReal :=
        ENNReal.toReal_pos (by simp) (ENNReal.add_ne_top.mpr ⟨hvol_ne_top, ENNReal.one_ne_top⟩)
      rw [← ENNReal.ofReal_toReal hvol_ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_toReal hε_top]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ε_r]
      have hle1 : ((μ univ) ^ (1 / r.toReal)).toReal ≤ ((μ univ) ^ (1 / r.toReal) + 1).toReal := by
        rw [ENNReal.toReal_add hvol_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]; linarith
      calc ((μ univ) ^ (1 / r.toReal)).toReal * (ε.toReal / ((μ univ) ^ (1 / r.toReal) + 1).toReal)
          ≤ ((μ univ) ^ (1 / r.toReal) + 1).toReal * (ε.toReal / ((μ univ) ^ (1 / r.toReal) + 1).toReal) :=
            mul_le_mul_of_nonneg_right hle1 (div_nonneg ENNReal.toReal_nonneg hden_pos.le)
        _ = ε.toReal := mul_div_cancel₀ _ hden_pos.ne'
    rw [one_div] at hmul_le
    have hr_ne0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)
    simpa [eLpNorm_const, hr_ne0, hr_top.ne, mul_comm] using le_trans heLp hmul_le
  · intro t ht x
    let τ := tauOf 1
    let τ2 := τ / 2
    let k := Nat.ceil (t / τ2) - 1
    have hstrip : t ∈ Ioo ((k : ℝ) * τ2) ((k : ℝ) * τ2 + τ) := mem_strip_of_pos ht
    have ht_s : t - (k : ℝ) * τ2 ∈ Ioo (0 : ℝ) τ := ⟨sub_pos.mpr hstrip.1, by linarith [hstrip.2]⟩
    have hev_t : (fun s => uGlobal s x) =ᶠ[𝓝 t]
        fun s => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (s - (k : ℝ) * τ2), x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hstrip] with s hs
      exact uGlobal_eq_chain_on_strip k hs x
    have hdt_eq : deriv (fun s => uGlobal s x) t =
        deriv (fun r => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le r, x)) (t - (k : ℝ) * τ2) := by
      rw [hev_t.deriv_eq]
      have h1 : HasDerivAt (fun s => s - (k : ℝ) * τ2) 1 t := by
        simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * τ2)
      have h2 := ((globalChain k).sol.pde (t - (k : ℝ) * τ2) ht_s x).1.hasDerivAt.comp t h1
      rw [Function.comp_def, mul_one] at h2
      exact h2.deriv
    have hu_eq_fn : uGlobal t = fun y => (globalChain k).sol.u (clampIcc (tauOf_pos zero_lt_one).le (t - (k : ℝ) * τ2), y) :=
      funext fun y => uGlobal_eq_chain_on_strip k hstrip y
    rw [hdt_eq, hu_eq_fn]
    exact ((globalChain k).sol.pde (t - (k : ℝ) * τ2) ht_s x).2

end

end PartGlobal

namespace PartContra

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

open OMA.S_arxiv_2610_42125 PartKernel

noncomputable section

abbrev denom32 : ℝ := denom32K
abbrev denom32_pos : 0 < denom32 := denom32K_pos

def u0 (x : ℝ) : ℝ := 1 - 2 / (Real.exp (2 * x) + 1)

def v0 (x : ℝ) : ℝ := u0 x - rarefaction (-1) 1 0 x

lemma u0_abs_lt_one (x : ℝ) : |u0 x| < 1 := by
  unfold u0
  have he : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hden : 0 < Real.exp (2 * x) + 1 := by linarith
  have hdiv : 2 / (Real.exp (2 * x) + 1) < 2 := by
    rw [div_lt_iff₀ hden]; linarith
  rw [abs_lt]
  constructor
  · linarith
  · rw [sub_lt_self_iff]; positivity

lemma u0_abs_le_one (x : ℝ) : |u0 x| ≤ 1 := (u0_abs_lt_one x).le

lemma u0_sub_one_le (x : ℝ) : |u0 x - 1| ≤ 2 * Real.exp (-2 * x) := by
  have he : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hden : 0 < Real.exp (2 * x) + 1 := by linarith
  have h1 : u0 x - 1 = -(2 / (Real.exp (2 * x) + 1)) := by unfold u0; ring
  rw [h1, abs_neg, abs_of_pos (by positivity)]
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg, ← div_eq_mul_inv]
  gcongr; linarith

lemma u0_add_one_le (x : ℝ) : |u0 x + 1| ≤ 2 * Real.exp (2 * x) := by
  have he : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hden : 0 < Real.exp (2 * x) + 1 := by linarith
  have h1 : u0 x + 1 = 2 * Real.exp (2 * x) / (Real.exp (2 * x) + 1) := by
    unfold u0; field_simp; ring
  rw [h1, abs_of_pos (by positivity)]
  rw [div_le_iff₀ hden]
  nlinarith

lemma v0_abs_le (x : ℝ) : |v0 x| ≤ 2 * Real.exp (-2 * |x|) := by
  unfold v0 rarefaction
  simp only [↓reduceIte]
  split_ifs with hx
  · have habs : |x| = -x := abs_of_neg hx
    rw [habs, show -2 * -x = 2 * x by ring, sub_neg_eq_add]
    exact u0_add_one_le x
  · have hx0 : 0 ≤ x := not_lt.mp hx
    rw [abs_of_nonneg hx0]
    exact u0_sub_one_le x

lemma v0_abs_le_two (x : ℝ) : |v0 x| ≤ 2 := by
  calc |v0 x| ≤ 2 * Real.exp (-2 * |x|) := v0_abs_le x
    _ ≤ 2 * Real.exp 0 := by gcongr; nlinarith [abs_nonneg x]
    _ = 2 := by simp

lemma continuous_u0 : Continuous u0 := by
  unfold u0
  refine continuous_const.sub (continuous_const.div ?_ ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  · intro x; linarith [Real.exp_pos (2 * x)]

lemma memLp_u0 : MemLp u0 ⊤ volume := by
  refine memLp_top_of_bound continuous_u0.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using u0_abs_le_one x

lemma measurable_raref0 : Measurable (fun x : ℝ => rarefaction (-1) 1 0 x) := by
  unfold rarefaction
  simp only [↓reduceIte]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma memLp_v0 : MemLp v0 ⊤ volume := by
  have hm : AEStronglyMeasurable v0 volume :=
    (continuous_u0.measurable.sub measurable_raref0).aestronglyMeasurable
  refine memLp_top_of_bound hm 2 (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using v0_abs_le_two x

lemma weakLorentzNorm_v0_lt_top : weakLorentzNorm (1 / ((3 / 2 : ℝ) - 1)) v0 < ⊤ := by
  have hq : 1 / (1 / ((3 / 2 : ℝ) - 1)) = (1 / 2 : ℝ) := by norm_num
  unfold weakLorentzNorm
  rw [hq]
  refine lt_of_le_of_lt (iSup_le fun level => ?_) (ENNReal.ofReal_lt_top (r := 2))
  rcases le_or_gt (2 : ℝ) level.1 with hge | hlt
  · have hempty : {x : ℝ | (level : ℝ) < |v0 x|} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (v0_abs_le_two x) hge
    rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
    exact bot_le
  · have hpos : 0 < (level : ℝ) := level.2
    let R : ℝ := Real.log (2 / (level : ℝ)) / 2
    have hsub : {x : ℝ | (level : ℝ) < |v0 x|} ⊆ Icc (-R) R := by
      intro x hx
      have h1 : (level : ℝ) < 2 * Real.exp (-2 * |x|) := lt_of_lt_of_le hx (v0_abs_le x)
      have h2 : Real.exp (2 * |x|) < 2 / (level : ℝ) := by
        rw [lt_div_iff₀ hpos]
        have h3 : (level : ℝ) * Real.exp (2 * |x|) < (2 * Real.exp (-2 * |x|)) * Real.exp (2 * |x|) :=
          mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        rw [mul_assoc, ← Real.exp_add] at h3
        have h4 : -2 * |x| + 2 * |x| = 0 := by ring
        rw [h4, Real.exp_zero, mul_one] at h3
        linarith
      have h3 : 2 * |x| < Real.log (2 / (level : ℝ)) := by
        rw [← Real.log_exp (2 * |x|)]
        exact Real.log_lt_log (Real.exp_pos _) h2
      exact abs_le.mp (by dsimp [R]; linarith)
    have hvol : volume {x : ℝ | (level : ℝ) < |v0 x|} ≤ ENNReal.ofReal (Real.log (2 / (level : ℝ))) := by
      calc volume {x : ℝ | (level : ℝ) < |v0 x|}
          ≤ volume (Icc (-R) R) := measure_mono hsub
        _ = ENNReal.ofReal (R - (-R)) := Real.volume_Icc
        _ = ENNReal.ofReal (Real.log (2 / (level : ℝ))) := by congr 1; dsimp [R]; ring
    have hlog_le : Real.log (2 / (level : ℝ)) ≤ 2 / (level : ℝ) := by
      have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hpos)
      linarith
    have hvol2 : volume {x : ℝ | (level : ℝ) < |v0 x|} ≤ ENNReal.ofReal (2 / (level : ℝ)) :=
      hvol.trans (ENNReal.ofReal_le_ofReal hlog_le)
    calc ENNReal.ofReal (level : ℝ) * (volume {x | (level : ℝ) < |v0 x|}) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (level : ℝ) * (ENNReal.ofReal (2 / (level : ℝ))) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ENNReal.ofReal ((level : ℝ) * (2 / (level : ℝ)) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_pos (div_pos (by norm_num) hpos),
            ← ENNReal.ofReal_mul hpos.le]
      _ ≤ ENNReal.ofReal 2 := by
          apply ENNReal.ofReal_le_ofReal
          have hsq : ((level : ℝ) * (2 / (level : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 / (level : ℝ)) ^ (1 / 2 : ℝ)),
              ← Real.rpow_mul (div_nonneg (by norm_num) hpos.le)]
            norm_num
            have hsimp : (level : ℝ) ^ 2 * (2 / (level : ℝ)) = 2 * (level : ℝ) := by
              field_simp [hpos.ne']
            rw [hsimp]; linarith
          nlinarith [mul_nonneg hpos.le (Real.rpow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le) (1 / 2 : ℝ))]

lemma second_diff_bound {f : ℝ → ℝ} {a b M2 x y : ℝ}
    (hf1 : ∀ z ∈ Icc a b, HasDerivAt f (deriv f z) z)
    (hf2 : ∀ z ∈ Icc a b, HasDerivAt (deriv f) (deriv (deriv f) z) z)
    (hM2 : ∀ z ∈ Icc a b, |deriv (deriv f) z| ≤ M2)
    (hy : 0 < y) (hlo : a ≤ x - y) (hhi : x + y ≤ b) :
    |2 * f x - f (x + y) - f (x - y)| ≤ 2 * M2 * y ^ 2 := by
  have h1 : ∃ c1 ∈ Ioo x (x + y), deriv f c1 = (f (x + y) - f x) / ((x + y) - x) := by
    refine exists_deriv_eq_slope f (by linarith) ?_ ?_
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).continuousAt.continuousWithinAt
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).differentiableAt.differentiableWithinAt
  have h2 : ∃ c2 ∈ Ioo (x - y) x, deriv f c2 = (f x - f (x - y)) / (x - (x - y)) := by
    refine exists_deriv_eq_slope f (by linarith) ?_ ?_
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).continuousAt.continuousWithinAt
    · exact fun z hz => (hf1 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).differentiableAt.differentiableWithinAt
  rcases h1 with ⟨c1, hc1, hslope1⟩
  rcases h2 with ⟨c2, hc2, hslope2⟩
  have hlt : c2 < c1 := lt_trans hc2.2 hc1.1
  have h3 : ∃ c3 ∈ Ioo c2 c1, deriv (deriv f) c3 = (deriv f c1 - deriv f c2) / (c1 - c2) := by
    refine exists_deriv_eq_slope (deriv f) hlt ?_ ?_
    · exact fun z hz => (hf2 z ⟨by linarith [hz.1, hc2.1], by linarith [hz.2, hc1.2]⟩).continuousAt.continuousWithinAt
    · exact fun z hz => (hf2 z ⟨by linarith [hz.1, hc2.1], by linarith [hz.2, hc1.2]⟩).differentiableAt.differentiableWithinAt
  rcases h3 with ⟨c3, hc3, hslope3⟩
  have hdiff_eq : 2 * f x - f (x + y) - f (x - y) = -y * (deriv f c1 - deriv f c2) := by
    have h1' : f (x + y) - f x = y * deriv f c1 := by
      rw [hslope1]; field_simp [hy.ne']; ring
    have h2' : f x - f (x - y) = y * deriv f c2 := by
      rw [hslope2]; field_simp [hy.ne']; ring
    linarith
  have hd_eq : deriv f c1 - deriv f c2 = (c1 - c2) * deriv (deriv f) c3 := by
    rw [hslope3]; field_simp [(sub_pos.mpr hlt).ne']
  rw [hdiff_eq, hd_eq, abs_mul, abs_neg, abs_of_pos hy, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  have hc3_mem : c3 ∈ Icc a b := ⟨by linarith [hc3.1, hc2.1], by linarith [hc3.2, hc1.2]⟩
  have hc12 : c1 - c2 ≤ 2 * y := by linarith [hc1.2, hc2.1]
  have hM := hM2 c3 hc3_mem
  have hpos12 : 0 ≤ c1 - c2 := by linarith
  calc y * ((c1 - c2) * |deriv (deriv f) c3|)
      ≤ y * ((2 * y) * M2) := by gcongr
    _ = 2 * M2 * y ^ 2 := by ring

lemma integrableOn_Ioc_rpow_neg_half {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) (Ioc 0 δ) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

lemma integrableOn_Ioi_rpow_neg_five_halves {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : ℝ => y ^ (-(5 / 2 : ℝ))) (Ioi δ) volume :=
  integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hδ

lemma fracLap_integrand_integrable_of_local_C2 {f : ℝ → ℝ} {x δ M0 M2 : ℝ}
    (hf_cont : Continuous f)
    (hM0 : ∀ z, |f z| ≤ M0)
    (hδ : 0 < δ)
    (hf1 : ∀ z ∈ Icc (x - δ) (x + δ), HasDerivAt f (deriv f z) z)
    (hf2 : ∀ z ∈ Icc (x - δ) (x + δ), HasDerivAt (deriv f) (deriv (deriv f) z) z)
    (hM2 : ∀ z ∈ Icc (x - δ) (x + δ), |deriv (deriv f) z| ≤ M2) :
    IntegrableOn (fun y : ℝ => (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ δ; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  have hcont_on : ContinuousOn
      (fun y : ℝ => (2 * f x - f (x + y) - f (x - y)) / y ^ (1 + (3 / 2 : ℝ))) (Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_const.sub (hf_cont.comp (continuous_const.add continuous_id))).sub
        (hf_cont.comp (continuous_const.sub continuous_id))).continuousOn
    · exact continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy)
    · intro y hy; exact (Real.rpow_pos_of_pos hy _).ne'
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_Ioc_rpow_neg_half hδ).const_mul (2 * M2)).mono'
      ((hcont_on.mono (fun y hy => hy.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
    have hbd := second_diff_bound (x := x) hf1 hf2 hM2 hy.1 (by linarith [hy.2]) (by linarith [hy.2])
    calc |2 * f x - f (x + y) - f (x - y)| / y ^ (1 + (3 / 2 : ℝ))
        ≤ (2 * M2 * y ^ 2) / y ^ (1 + (3 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hy.1.le _)
      _ = 2 * M2 * y ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy.1]; norm_num
  · refine ((integrableOn_Ioi_rpow_neg_five_halves hδ).const_mul (4 * M0)).mono'
      ((hcont_on.mono (fun y hy => lt_trans hδ hy)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := lt_trans hδ hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    have hbd : |2 * f x - f (x + y) - f (x - y)| ≤ 4 * M0 := by
      have h1 := hM0 x; have h2 := hM0 (x + y); have h3 := hM0 (x - y)
      calc |2 * f x - f (x + y) - f (x - y)|
          ≤ |2 * f x - f (x + y)| + |f (x - y)| := abs_sub _ _
        _ ≤ (|2 * f x| + |f (x + y)|) + |f (x - y)| := by gcongr; exact abs_sub _ _
        _ = 2 * |f x| + |f (x + y)| + |f (x - y)| := by rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 4 * M0 := by linarith
    calc |2 * f x - f (x + y) - f (x - y)| / y ^ (1 + (3 / 2 : ℝ))
        ≤ (4 * M0) / y ^ (1 + (3 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hy0.le _)
      _ = 4 * M0 * y ^ (-(5 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hy0.le]; norm_num

lemma fracLap_comp_affine {ψ : ℝ → ℝ} {a L x : ℝ} (hL : 0 < L) :
    fractionalLaplacian (3 / 2) (fun z => (1 / L) * ψ ((z - a) / L)) x =
      L ^ (-(5 / 2 : ℝ)) * fractionalLaplacian (3 / 2) ψ ((x - a) / L) := by
  unfold fractionalLaplacian
  rw [← mul_div_assoc]
  congr 1
  have hsub : ∫ y in Ioi (0 : ℝ),
      (2 * ((1 / L) * ψ ((x - a) / L)) - (1 / L) * ψ ((x + y - a) / L) -
        (1 / L) * ψ ((x - y - a) / L)) / y ^ (1 + (3 / 2 : ℝ)) =
      ∫ y in Ioi (0 : ℝ),
        L ^ (-(5 / 2 : ℝ)) * ((2 * ψ ((x - a) / L) - ψ ((x - a) / L + y / L) -
          ψ ((x - a) / L - y / L)) / (y / L) ^ (1 + (3 / 2 : ℝ))) * L⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := hy
    have h1 : (x + y - a) / L = (x - a) / L + y / L := by ring
    have h2 : (x - y - a) / L = (x - a) / L - y / L := by ring
    rw [h1, h2, Real.div_rpow hy0.le hL.le]
    have hpow2 : (L ^ (1 + (3 / 2 : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    have hLne : L ≠ 0 := hL.ne'
    have h52 : L ^ (-(5 / 2 : ℝ)) = (L ^ (1 + (3 / 2 : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hL.le]; norm_num
    rw [h52]
    field_simp [hLne, hpow2]
  rw [hsub]
  have hpull : ∫ y in Ioi (0 : ℝ),
      L ^ (-(5 / 2 : ℝ)) * ((2 * ψ ((x - a) / L) - ψ ((x - a) / L + y / L) -
        ψ ((x - a) / L - y / L)) / (y / L) ^ (1 + (3 / 2 : ℝ))) * L⁻¹ =
      L ^ (-(5 / 2 : ℝ)) * (L⁻¹ * ∫ y in Ioi (0 : ℝ),
        (2 * ψ ((x - a) / L) - ψ ((x - a) / L + y / L) -
          ψ ((x - a) / L - y / L)) / (y / L) ^ (1 + (3 / 2 : ℝ))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext y; ring
  rw [hpull]
  congr 1
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u => (2 * ψ ((x - a) / L) - ψ ((x - a) / L + u) - ψ ((x - a) / L - u)) / u ^ (1 + (3 / 2 : ℝ)))
    (0 : ℝ) (inv_pos.mpr hL)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hchg
  have hchg' : ∫ y in Ioi (0 : ℝ),
      (2 * ψ ((x - a) / L) - ψ ((x - a) / L + y / L) - ψ ((x - a) / L - y / L)) /
        (y / L) ^ (1 + (3 / 2 : ℝ)) =
      L * ∫ u in Ioi (0 : ℝ),
        (2 * ψ ((x - a) / L) - ψ ((x - a) / L + u) - ψ ((x - a) / L - u)) /
          u ^ (1 + (3 / 2 : ℝ)) := by
    have heq : (fun y => (2 * ψ ((x - a) / L) - ψ ((x - a) / L + y / L) - ψ ((x - a) / L - y / L)) /
        (y / L) ^ (1 + (3 / 2 : ℝ))) =
        (fun y => (2 * ψ ((x - a) / L) - ψ ((x - a) / L + L⁻¹ * y) - ψ ((x - a) / L - L⁻¹ * y)) /
        (L⁻¹ * y) ^ (1 + (3 / 2 : ℝ))) := by
      ext y; simp [div_eq_inv_mul]
    rw [heq, hchg]
  rw [hchg', ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

lemma fracLap_joint_integrable_compact_C2 {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun p : ℝ × ℝ =>
        (2 * ψ p.1 - ψ (p.1 + p.2) - ψ (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ)))
      (volume.prod (volume.restrict (Ioi 0))) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, ∀ x, R < |x| → ψ x = 0 := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 1, by positivity, fun x hx => ?_⟩
    by_contra hne
    have hmem : x ∈ tsupport ψ := subset_tsupport ψ hne
    have hle : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
    linarith [le_max_left R 1]
  have hcont0 : Continuous ψ := hψ.continuous
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := ((contDiff_succ_iff_deriv (n := 1)).mp hψ).2.2
  have hcont2 : Continuous (deriv (deriv ψ)) := hψ1.continuous_deriv le_rfl
  have hsupp2 : HasCompactSupport (deriv (deriv ψ)) := hsupp.deriv.deriv
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, ∀ x, |deriv (deriv ψ) x| ≤ M2 :=
    hcont2.bounded_above_of_compact_support hsupp2
  have hf1 : ∀ z : ℝ, HasDerivAt ψ (deriv ψ z) z := fun z =>
    (hψ.differentiable (by norm_num) z).hasDerivAt
  have hf2 : ∀ z : ℝ, HasDerivAt (deriv ψ) (deriv (deriv ψ) z) z := fun z =>
    (hψ1.differentiable (by simp) z).hasDerivAt
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (2 * ψ p.1 - ψ (p.1 + p.2) - ψ (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ))) := by
    refine Measurable.div ?_ (continuous_snd.rpow_const fun _ => Or.inr (by norm_num)).measurable
    exact ((measurable_const.mul (hcont0.measurable.comp measurable_fst)).sub
      (hcont0.measurable.comp (measurable_fst.add measurable_snd))).sub
      (hcont0.measurable.comp (measurable_fst.sub measurable_snd))
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hψ_int : Integrable ψ volume := hcont0.integrable_of_hasCompactSupport hsupp
  have hslice : ∀ y : ℝ, 0 < y →
      Integrable (fun x => (2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))) volume := by
    intro y _
    refine (((hψ_int.const_mul 2).sub (hψ_int.comp_add_right y)).sub
      (hψ_int.comp_sub_right y)).div_const _
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hslice y hy
  · have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro hy; by_cases h : y ≤ 1; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hy, _⟩ | hy); exact hy; linarith
    have hmeas_out : AEStronglyMeasurable
        (fun y => ∫ x, ‖(2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))‖)
        (volume.restrict (Ioi 0)) := by
      have hsw_m : Measurable
          (fun p : ℝ × ℝ => ‖(2 * ψ p.2 - ψ (p.2 + p.1) - ψ (p.2 - p.1)) / p.1 ^ (1 + (3 / 2 : ℝ))‖) :=
        (Measurable.div
          (((measurable_const.mul (hcont0.measurable.comp measurable_snd)).sub
            (hcont0.measurable.comp (measurable_snd.add measurable_fst))).sub
            (hcont0.measurable.comp (measurable_snd.sub measurable_fst)))
          (continuous_fst.rpow_const fun _ => Or.inr (by norm_num)).measurable).norm
      exact hsw_m.aestronglyMeasurable.integral_prod_right'
    change IntegrableOn _ (Ioi 0) volume
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · refine ((integrableOn_Ioc_rpow_neg_half zero_lt_one).const_mul
          (2 * (R + 1) * (2 * M2))).mono' (hmeas_out.mono_set (fun y hy => hy.1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hzero : ∀ x, x ∉ Icc (-(R + 1)) (R + 1) →
          ‖(2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))‖ = 0 := by
        intro x hx
        have hgt : R + 1 < |x| := by
          rw [mem_Icc] at hx; push Not at hx
          by_cases h1 : -(R + 1) ≤ x
          · have := hx h1; rw [abs_of_pos (by linarith)]; linarith
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        have h1 : ψ x = 0 := hR x (by linarith)
        have h2 : ψ (x + y) = 0 := hR (x + y) (by
          have := abs_sub_abs_le_abs_add x y
          rw [abs_of_pos hy.1] at this; linarith [hy.2])
        have h3 : ψ (x - y) = 0 := hR (x - y) (by
          have := abs_sub_abs_le_abs_sub x (x - y)
          have h4 : x - (x - y) = y := by ring
          rw [h4, abs_of_pos hy.1] at this; linarith [hy.2])
        simp [h1, h2, h3]
      calc ∫ x, ‖(2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))‖
          = ∫ x in Icc (-(R + 1)) (R + 1),
              ‖(2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))‖ :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
        _ ≤ ∫ _ in Icc (-(R + 1)) (R + 1), 2 * M2 * y ^ (-(1 / 2 : ℝ)) := by
            refine setIntegral_mono_on (hslice y hy.1).norm.integrableOn
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ => ?_
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
            have hbd := second_diff_bound (x := x) (a := x - y) (b := x + y)
              (fun z _ => hf1 z) (fun z _ => hf2 z) (fun z _ => hM2 z) hy.1 le_rfl le_rfl
            calc |2 * ψ x - ψ (x + y) - ψ (x - y)| / y ^ (1 + (3 / 2 : ℝ))
                ≤ (2 * M2 * y ^ 2) / y ^ (1 + (3 / 2 : ℝ)) :=
                  div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hy.1.le _)
              _ = 2 * M2 * y ^ (-(1 / 2 : ℝ)) := by
                  rw [mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy.1]; norm_num
        _ = 2 * (R + 1) * (2 * M2) * y ^ (-(1 / 2 : ℝ)) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
    · let Cψ : ℝ := 4 * ∫ x, |ψ x|
      have hmeas_out2 : AEStronglyMeasurable
          (fun y => ∫ x, ‖(2 * ψ (x, y).1 - ψ ((x, y).1 + (x, y).2) - ψ ((x, y).1 - (x, y).2)) /
            (x, y).2 ^ (1 + (3 / 2 : ℝ))‖) (volume.restrict (Ioi 1)) :=
        hmeas_out.mono_set (Ioi_subset_Ioi zero_le_one)
      refine ((integrableOn_Ioi_rpow_neg_five_halves zero_lt_one).const_mul Cψ).mono' hmeas_out2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hbd : ∀ x, ‖(2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))‖ ≤
          (2 * |ψ x| + |ψ (x + y)| + |ψ (x - y)|) * y ^ (-(5 / 2 : ℝ)) := by
        intro x
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy0 _),
          div_eq_mul_inv, ← Real.rpow_neg hy0.le]
        have h52 : -(1 + (3 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
        rw [h52]
        gcongr
        calc |2 * ψ x - ψ (x + y) - ψ (x - y)|
            ≤ |2 * ψ x - ψ (x + y)| + |ψ (x - y)| := abs_sub _ _
          _ ≤ (|2 * ψ x| + |ψ (x + y)|) + |ψ (x - y)| := by gcongr; exact abs_sub _ _
          _ = 2 * |ψ x| + |ψ (x + y)| + |ψ (x - y)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have hint_rhs : Integrable (fun x => (2 * |ψ x| + |ψ (x + y)| + |ψ (x - y)|) * y ^ (-(5 / 2 : ℝ))) volume :=
        (((hψ_int.abs.const_mul 2).add (hψ_int.abs.comp_add_right y)).add
          (hψ_int.abs.comp_sub_right y)).mul_const _
      calc ∫ x, ‖(2 * ψ x - ψ (x + y) - ψ (x - y)) / y ^ (1 + (3 / 2 : ℝ))‖
          ≤ ∫ x, (2 * |ψ x| + |ψ (x + y)| + |ψ (x - y)|) * y ^ (-(5 / 2 : ℝ)) :=
            integral_mono (hslice y hy0).norm hint_rhs hbd
        _ = (∫ x, (2 * |ψ x| + |ψ (x + y)| + |ψ (x - y)|)) * y ^ (-(5 / 2 : ℝ)) :=
            integral_mul_const _ _
        _ = (4 * ∫ x, |ψ x|) * y ^ (-(5 / 2 : ℝ)) := by
            congr 1
            have hadd1 : Integrable (fun x => 2 * |ψ x| + |ψ (x + y)|) volume :=
              (hψ_int.abs.const_mul 2).add (hψ_int.abs.comp_add_right y)
            rw [integral_add hadd1 (hψ_int.abs.comp_sub_right y),
              integral_add (hψ_int.abs.const_mul 2) (hψ_int.abs.comp_add_right y),
              integral_const_mul,
              integral_add_right_eq_self (fun x => |ψ x|) y,
              integral_sub_right_eq_self (fun x => |ψ x|) y]
            ring

lemma fracLap_integrable_of_compact_C2 {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fractionalLaplacian (3 / 2) ψ) volume := by
  unfold fractionalLaplacian
  exact (fracLap_joint_integrable_compact_C2 hψ hsupp).integral_prod_left.div_const _

lemma fracLap_selfAdjoint {v φ : ℝ → ℝ} {a b δ Mv M2 : ℝ}
    (hv_cont : Continuous v)
    (hMv : ∀ x, |v x| ≤ Mv)
    (hδ : 0 < δ)
    (hv1 : ∀ x ∈ Icc (a - δ) (b + δ), HasDerivAt v (deriv v x) x)
    (hv2 : ∀ x ∈ Icc (a - δ) (b + δ), HasDerivAt (deriv v) (deriv (deriv v) x) x)
    (hM2 : ∀ x ∈ Icc (a - δ) (b + δ), |deriv (deriv v) x| ≤ M2)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_zero : ∀ x, x ∉ Icc a b → φ x = 0) :
    ∫ x, fractionalLaplacian (3 / 2) v x * φ x =
      ∫ x, v x * fractionalLaplacian (3 / 2) φ x := by
  unfold fractionalLaplacian
  simp_rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rw [integral_div, integral_div]
  congr 1
  have hφ_cont : Continuous φ := hφ.continuous
  obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  let F : ℝ × ℝ → ℝ := fun p =>
    ((2 * v p.1 - v (p.1 + p.2) - v (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ))) * φ p.1
  let G : ℝ × ℝ → ℝ := fun p =>
    v p.1 * ((2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ)))
  have hG_int : Integrable G (volume.prod (volume.restrict (Ioi 0))) := by
    have hJ := fracLap_joint_integrable_compact_C2 hφ hφ_supp
    refine (hJ.norm.const_mul Mv).mono' ?_ ?_
    · exact (hv_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul hJ.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMv p.1) (abs_nonneg _)
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioi 0))) := by
    have hF_m : Measurable F := by
      refine (Measurable.div ?_ (continuous_snd.rpow_const fun _ => Or.inr (by norm_num)).measurable).mul
        (hφ_cont.measurable.comp measurable_fst)
      exact ((measurable_const.mul (hv_cont.measurable.comp measurable_fst)).sub
        (hv_cont.measurable.comp (measurable_fst.add measurable_snd))).sub
        (hv_cont.measurable.comp (measurable_fst.sub measurable_snd))
    exact hF_m.aestronglyMeasurable
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hF_meas]
    constructor
    · filter_upwards with x
      by_cases hx : x ∈ Icc a b
      · exact (fracLap_integrand_integrable_of_local_C2 hv_cont hMv hδ
            (fun z hz => hv1 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
            (fun z hz => hv2 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
            (fun z hz => hM2 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)).mul_const (φ x)
      · have h0 : ∀ y, F (x, y) = 0 := fun y => by simp [F, hφ_zero x hx]
        simp [h0]
    · have hmeas_out : AEStronglyMeasurable (fun x => ∫ y in Ioi (0 : ℝ), ‖F (x, y)‖) volume :=
        hF_meas.norm.integral_prod_right'
      let C1 : ℝ := (2 * M2 * ∫ y in Ioc 0 δ, y ^ (-(1 / 2 : ℝ))) +
          (4 * Mv * ∫ y in Ioi δ, y ^ (-(5 / 2 : ℝ)))
      have hdom_int : Integrable (Set.indicator (Icc a b) (fun _ : ℝ => C1 * Mφ)) volume :=
        (integrableOn_const (C := C1 * Mφ) (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc
      refine hdom_int.mono' hmeas_out ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hx : x ∈ Icc a b
      · rw [Set.indicator_of_mem hx]
        have hsplit : Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ := by
          ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
          · intro hy; by_cases h : y ≤ δ; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
          · rintro (⟨hy, _⟩ | hy); exact hy; linarith
        have hdisj : Disjoint (Ioc (0 : ℝ) δ) (Ioi δ) :=
          Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2
        have hFx_int : IntegrableOn (fun y => ‖F (x, y)‖) (Ioi 0) volume :=
          ((fracLap_integrand_integrable_of_local_C2 hv_cont hMv hδ
            (fun z hz => hv1 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
            (fun z hz => hv2 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
            (fun z hz => hM2 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)).mul_const (φ x)).norm
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
          (hFx_int.mono_set (fun y hy => hy.1)) (hFx_int.mono_set (fun y hy => lt_trans hδ hy))]
        have hI1 : ∫ y in Ioc 0 δ, ‖F (x, y)‖ ≤
            (2 * M2 * ∫ y in Ioc 0 δ, y ^ (-(1 / 2 : ℝ))) * Mφ := by
          have h1 : ∫ y in Ioc 0 δ, ‖F (x, y)‖ ≤
              ∫ y in Ioc 0 δ, (2 * M2 * Mφ) * y ^ (-(1 / 2 : ℝ)) := by
            refine setIntegral_mono_on (hFx_int.mono_set (fun y hy => hy.1))
              ((integrableOn_Ioc_rpow_neg_half hδ).const_mul _) measurableSet_Ioc fun y hy => ?_
            simp only [F, Real.norm_eq_abs, abs_mul, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
            have hbd := second_diff_bound (x := x) (a := a - δ) (b := b + δ)
              hv1 hv2 hM2 hy.1 (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.2])
            calc |2 * v x - v (x + y) - v (x - y)| / y ^ (1 + (3 / 2 : ℝ)) * |φ x|
                ≤ (2 * M2 * y ^ 2) / y ^ (1 + (3 / 2 : ℝ)) * Mφ := by
                  have hM2_nn : 0 ≤ M2 := le_trans (abs_nonneg _) (hM2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
                  exact mul_le_mul (div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hy.1.le _))
                    (hMφ x) (abs_nonneg _) (div_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _))
              _ = 2 * M2 * Mφ * y ^ (-(1 / 2 : ℝ)) := by
                  rw [mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy.1]
                  ring_nf
          rw [integral_const_mul] at h1
          linarith
        have hI2 : ∫ y in Ioi δ, ‖F (x, y)‖ ≤
            (4 * Mv * ∫ y in Ioi δ, y ^ (-(5 / 2 : ℝ))) * Mφ := by
          have h2 : ∫ y in Ioi δ, ‖F (x, y)‖ ≤
              ∫ y in Ioi δ, (4 * Mv * Mφ) * y ^ (-(5 / 2 : ℝ)) := by
            refine setIntegral_mono_on (hFx_int.mono_set (fun y hy => lt_trans hδ hy))
              ((integrableOn_Ioi_rpow_neg_five_halves hδ).const_mul _) measurableSet_Ioi fun y hy => ?_
            have hy0 : 0 < y := lt_trans hδ hy
            simp only [F, Real.norm_eq_abs, abs_mul, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
            have hMv_nn : 0 ≤ Mv := le_trans (abs_nonneg _) (hMv 0)
            have hbd : |2 * v x - v (x + y) - v (x - y)| ≤ 4 * Mv := by
              have h1 := hMv x; have h2 := hMv (x + y); have h3 := hMv (x - y)
              calc |2 * v x - v (x + y) - v (x - y)|
                  ≤ |2 * v x - v (x + y)| + |v (x - y)| := abs_sub _ _
                _ ≤ (|2 * v x| + |v (x + y)|) + |v (x - y)| := by gcongr; exact abs_sub _ _
                _ = 2 * |v x| + |v (x + y)| + |v (x - y)| := by rw [abs_mul, abs_of_pos (by norm_num)]
                _ ≤ 4 * Mv := by linarith
            calc |2 * v x - v (x + y) - v (x - y)| / y ^ (1 + (3 / 2 : ℝ)) * |φ x|
                ≤ (4 * Mv) / y ^ (1 + (3 / 2 : ℝ)) * Mφ :=
                  mul_le_mul (div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hy0.le _))
                    (hMφ x) (abs_nonneg _) (div_nonneg (by positivity) (Real.rpow_nonneg hy0.le _))
              _ = 4 * Mv * Mφ * y ^ (-(5 / 2 : ℝ)) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg hy0.le]; ring_nf
          rw [integral_const_mul] at h2
          linarith
        simp only [Real.norm_eq_abs] at hI1 hI2
        dsimp [C1]; linarith
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y, ‖F (x, y)‖ = 0 := fun y => by simp [F, hφ_zero x hx]
        simp [h0]
  have hLHS : (∫ x, (∫ y in Ioi (0 : ℝ), (2 * v x - v (x + y) - v (x - y)) / y ^ (1 + (3 / 2 : ℝ))) * φ x) =
      ∫ x, ∫ y in Ioi (0 : ℝ), F (x, y) := by
    congr 1; ext x; exact (integral_mul_const _ _).symm
  have hRHS : (∫ x, v x * ∫ y in Ioi (0 : ℝ), (2 * φ x - φ (x + y) - φ (x - y)) / y ^ (1 + (3 / 2 : ℝ))) =
      ∫ x, ∫ y in Ioi (0 : ℝ), G (x, y) := by
    congr 1; ext x; exact (integral_const_mul _ _).symm
  rw [hLHS, hRHS]
  conv_lhs => rw [integral_integral_swap hF_int]
  conv_rhs => rw [integral_integral_swap hG_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hterm : ∀ c : ℝ, Integrable (fun x => v x * φ (x + c)) volume := by
    intro c
    refine ((hφ_int.comp_add_right c).norm.const_mul Mv).mono'
      (hv_cont.aestronglyMeasurable.mul (hφ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMv x) (abs_nonneg _)
  have hterm' : ∀ c : ℝ, Integrable (fun x => v (x + c) * φ x) volume := by
    intro c
    have hcomp := (hterm (-c)).comp_add_right c
    simpa [add_sub_cancel_right] using hcomp
  have hF_rw : ∫ x, F (x, y) =
      (∫ x, (2 * v x - v (x + y) - v (x - y)) * φ x) / y ^ (1 + (3 / 2 : ℝ)) := by
    simp only [F, div_mul_eq_mul_div, integral_div]
  have hG_rw : ∫ x, G (x, y) =
      (∫ x, v x * (2 * φ x - φ (x + y) - φ (x - y))) / y ^ (1 + (3 / 2 : ℝ)) := by
    have heq : (fun x => G (x, y)) = fun x => (v x * (2 * φ x - φ (x + y) - φ (x - y))) / y ^ (1 + (3 / 2 : ℝ)) := by
      ext x; simp only [G, mul_div_assoc]
    rw [heq, integral_div]
  rw [hF_rw, hG_rw]
  congr 1
  have h1 : (fun x => (2 * v x - v (x + y) - v (x - y)) * φ x) =
      fun x => (2 * (v x * φ x) - v (x + y) * φ x) - v (x + (-y)) * φ x := by
    ext x; ring_nf
  have h2 : (fun x => v x * (2 * φ x - φ (x + y) - φ (x - y))) =
      fun x => (2 * (v x * φ x) - v x * φ (x + y)) - v x * φ (x + (-y)) := by
    ext x; ring_nf
  have h0 : Integrable (fun x => v x * φ x) volume := by simpa using hterm 0
  have h02 : Integrable (fun x => 2 * (v x * φ x)) volume := h0.const_mul 2
  have hL1 : Integrable (fun x => 2 * (v x * φ x) - v (x + y) * φ x) volume := h02.sub (hterm' y)
  have hR1 : Integrable (fun x => 2 * (v x * φ x) - v x * φ (x + y)) volume := h02.sub (hterm y)
  rw [h1, h2, integral_sub hL1 (hterm' (-y)), integral_sub h02 (hterm' y),
    integral_sub hR1 (hterm (-y)), integral_sub h02 (hterm y)]
  have htr1 : ∫ x, v (x + y) * φ x = ∫ x, v x * φ (x + (-y)) := by
    have := integral_add_right_eq_self (μ := volume) (fun x => v x * φ (x + (-y))) y
    simpa [add_assoc] using this
  have htr2 : ∫ x, v (x + (-y)) * φ x = ∫ x, v x * φ (x + y) := by
    have := integral_add_right_eq_self (μ := volume) (fun x => v x * φ (x + y)) (-y)
    simpa [add_assoc] using this
  rw [htr1, htr2]; ring

lemma rarefaction_eq_one {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    rarefaction (-1) 1 t x = 1 := by
  unfold rarefaction
  rw [if_neg ht.ne']
  have h1 : ¬ (x ≤ (-1 : ℝ) * t) := by linarith
  have h2 : (1 : ℝ) * t ≤ x := by linarith
  rw [if_neg h1, if_pos h2]

lemma rarefaction_le_one {t x : ℝ} (ht : 0 < t) :
    rarefaction (-1) 1 t x ≤ 1 := by
  unfold rarefaction
  rw [if_neg ht.ne']
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h2; rw [div_le_one ht]; linarith

lemma rarefaction_ge_neg_one {t x : ℝ} (ht : 0 < t) :
    -1 ≤ rarefaction (-1) 1 t x := by
  unfold rarefaction
  rw [if_neg ht.ne']
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1; rw [le_div_iff₀ ht]; linarith

lemma rarefaction_mid {t x : ℝ} (ht : 0 < t) (h1 : -t < x) (h2 : x < t) :
    rarefaction (-1) 1 t x = x / t := by
  unfold rarefaction
  rw [if_neg ht.ne']
  have ha : ¬ (x ≤ (-1 : ℝ) * t) := by linarith
  have hb : ¬ ((1 : ℝ) * t ≤ x) := by linarith
  rw [if_neg ha, if_neg hb]

lemma continuous_rarefaction {t : ℝ} (ht : 0 < t) : Continuous (rarefaction (-1) 1 t) := by
  have heq : rarefaction (-1) 1 t = fun z => max (-1) (min 1 (z / t)) := by
    ext z; unfold rarefaction; rw [if_neg ht.ne']
    by_cases h1 : z ≤ (-1 : ℝ) * t
    · rw [if_pos h1]
      have hz : z / t ≤ -1 := (div_le_iff₀ ht).mpr (by linarith)
      rw [min_eq_right (by linarith), max_eq_left hz]
    · rw [if_neg h1]
      by_cases h2 : (1 : ℝ) * t ≤ z
      · rw [if_pos h2]
        have hz : 1 ≤ z / t := (le_div_iff₀ ht).mpr (by linarith)
        rw [min_eq_left hz, max_eq_right (by norm_num)]
      · rw [if_neg h2]; push Not at h1 h2
        have hz1 : -1 < z / t := (lt_div_iff₀ ht).mpr (by linarith)
        have hz2 : z / t < 1 := (div_lt_iff₀ ht).mpr (by linarith)
        rw [min_eq_right hz2.le, max_eq_right hz1.le]
  rw [heq]; fun_prop

lemma fracLap_rarefaction_integrable {t x L : ℝ} (ht : 0 < t) (hL : 0 < L) (hx : t + L ≤ x) :
    IntegrableOn (fun y : ℝ =>
        (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
          rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ)))
      (Ioi 0) volume := by
  refine fracLap_integrand_integrable_of_local_C2 (continuous_rarefaction ht)
    (M0 := 1) (fun z => abs_le.mpr ⟨rarefaction_ge_neg_one ht, rarefaction_le_one ht⟩)
    (δ := L / 2) (by positivity) (M2 := 0) ?_ ?_ ?_
  · intro z hz
    have hconst : ∀ᶠ w in 𝓝 z, rarefaction (-1) 1 t w = 1 :=
      Filter.Eventually.mono (Ioi_mem_nhds (show t < z by linarith [hz.1]))
        fun w hw => rarefaction_eq_one ht (le_of_lt hw)
    have hd : HasDerivAt (fun w => rarefaction (-1) 1 t w) 0 z :=
      (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq hconst
    rw [hd.deriv]; exact hd
  · intro z hz
    have hconst : ∀ᶠ w in 𝓝 z, deriv (rarefaction (-1) 1 t) w = 0 := by
      filter_upwards [Ioi_mem_nhds (show t < z by linarith [hz.1])] with w hw
      have hc : ∀ᶠ u in 𝓝 w, rarefaction (-1) 1 t u = 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds hw) fun u hu => rarefaction_eq_one ht (le_of_lt hu)
      exact ((hasDerivAt_const w (1 : ℝ)).congr_of_eventuallyEq hc).deriv
    have hd : HasDerivAt (deriv (rarefaction (-1) 1 t)) 0 z :=
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hconst
    rw [hd.deriv]; exact hd
  · intro z hz
    have hconst : ∀ᶠ w in 𝓝 z, deriv (rarefaction (-1) 1 t) w = 0 := by
      filter_upwards [Ioi_mem_nhds (show t < z by linarith [hz.1])] with w hw
      have hc : ∀ᶠ u in 𝓝 w, rarefaction (-1) 1 t u = 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds hw) fun u hu => rarefaction_eq_one ht (le_of_lt hu)
      exact ((hasDerivAt_const w (1 : ℝ)).congr_of_eventuallyEq hc).deriv
    have hd : HasDerivAt (deriv (rarefaction (-1) 1 t)) 0 z :=
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hconst
    rw [hd.deriv, abs_zero]

lemma fracLap_rarefaction_nonneg {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    0 ≤ fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x := by
  unfold fractionalLaplacian
  refine div_nonneg ?_ denom32_pos.le
  refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
  have h1 : rarefaction (-1) 1 t x = 1 := rarefaction_eq_one ht hx
  have h2 : rarefaction (-1) 1 t (x + y) = 1 := rarefaction_eq_one ht (by linarith [hy.out])
  have h3 : rarefaction (-1) 1 t (x - y) ≤ 1 := rarefaction_le_one ht
  rw [h1, h2]
  exact div_nonneg (by linarith) (Real.rpow_nonneg hy.out.le _)

lemma fracLap_rarefaction_upper {t x L : ℝ} (ht : 0 < t) (hL : 0 < L) (hx : t + L ≤ x) :
    |fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x| ≤
      (4 * ∫ y in Ioi (L / 2), y ^ (-(5 / 2 : ℝ))) / denom32 := by
  rw [abs_of_nonneg (fracLap_rarefaction_nonneg ht (by linarith))]
  unfold fractionalLaplacian
  change (∫ y in Ioi (0 : ℝ), _) / denom32 ≤ _
  apply div_le_div_of_nonneg_right _ denom32_pos.le
  have hzero_y : ∀ y ∈ Ioc (0 : ℝ) (L / 2),
      (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
        rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) = 0 := by
    intro y hy
    rw [rarefaction_eq_one ht (by linarith),
      rarefaction_eq_one ht (by linarith [hy.1]),
      rarefaction_eq_one ht (by linarith [hy.2])]
    ring
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (L / 2) ∪ Ioi (L / 2) := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ L / 2; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy); exact hy; linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) (L / 2)) (Ioi (L / 2)) :=
    Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2
  have hR_int := fracLap_rarefaction_integrable ht hL hx
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hR_int.mono_set (fun y hy => hy.1)) (hR_int.mono_set (fun y hy => lt_trans (by positivity : (0 : ℝ) < L / 2) hy)),
    setIntegral_eq_zero_of_forall_eq_zero hzero_y, zero_add]
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hR_int.mono_set (fun y hy => lt_trans (by positivity : (0 : ℝ) < L / 2) hy))
    ((integrableOn_Ioi_rpow_neg_five_halves (δ := L / 2) (by positivity)).const_mul 4) measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := lt_trans (by positivity) hy
  rw [rarefaction_eq_one ht (by linarith), rarefaction_eq_one ht (by linarith)]
  have hge := rarefaction_ge_neg_one (x := x - y) ht
  calc (2 * 1 - 1 - rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ))
      ≤ 4 / y ^ (1 + (3 / 2 : ℝ)) := div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hy0.le _)
    _ = 4 * y ^ (-(5 / 2 : ℝ)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hy0.le]; norm_num

lemma fracLap_rarefaction_mul_integrable {t L : ℝ} {φ : ℝ → ℝ} (ht : 0 < t) (hL : 0 < L)
    (hφ_cont : Continuous φ) (hφ_zero : ∀ x, x ∉ Icc (t + L) (t + 2 * L) → φ x = 0)
    {Mφ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ) :
    Integrable (fun x => fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φ x) volume := by
  have hcont_Rt := continuous_rarefaction ht
  have hmeas_R : AEStronglyMeasurable
      (fun x => fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φ x) volume := by
    unfold fractionalLaplacian
    have hmeas_joint : Measurable (fun p : ℝ × ℝ =>
        (2 * rarefaction (-1) 1 t p.1 - rarefaction (-1) 1 t (p.1 + p.2) -
          rarefaction (-1) 1 t (p.1 - p.2)) / p.2 ^ (1 + (3 / 2 : ℝ))) := by
      refine Measurable.div ?_ (continuous_snd.rpow_const fun _ => Or.inr (by norm_num)).measurable
      exact ((measurable_const.mul (hcont_Rt.measurable.comp measurable_fst)).sub
        (hcont_Rt.measurable.comp (measurable_fst.add measurable_snd))).sub
        (hcont_Rt.measurable.comp (measurable_fst.sub measurable_snd))
    have hdiv : AEStronglyMeasurable
        (fun x => (∫ y in Ioi (0 : ℝ), (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
          rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ))) /
          ∫ y in Ioi (0 : ℝ), 2 * (1 - Real.cos y) / y ^ (1 + (3 / 2 : ℝ))) volume := by
      simp_rw [div_eq_mul_inv]
      exact hmeas_joint.aestronglyMeasurable.integral_prod_right'.mul aestronglyMeasurable_const
    exact hdiv.mul hφ_cont.aestronglyMeasurable
  let C_bd : ℝ := ((4 * ∫ y in Ioi (L / 2), y ^ (-(5 / 2 : ℝ))) / denom32) * Mφ
  refine ((integrableOn_const (C := C_bd) (hs := (measure_Icc_lt_top (a := t + L) (b := t + 2 * L)).ne)).integrable_indicator
      measurableSet_Icc).mono' hmeas_R ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ Icc (t + L) (t + 2 * L)
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul (fracLap_rarefaction_upper ht hL hx.1) (hMφ x) (abs_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi
        fun y hy => Real.rpow_nonneg (lt_trans (by positivity) hy).le _)) denom32_pos.le)
  · rw [Set.indicator_of_notMem hx, hφ_zero x hx, abs_zero, mul_zero]

lemma fracLap_rarefaction_lower {t x L : ℝ} (hL : 0 < L) (ht : 2 * L ≤ t)
    (hx1 : t + L ≤ x) (hx2 : x ≤ t + 2 * L) :
    1 / (denom32 * (3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * t) ≤
      fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x := by
  have ht0 : 0 < t := by linarith
  let d : ℝ := x - t
  have hd1 : L ≤ d := by dsimp [d]; linarith
  have hd2 : d ≤ 2 * L := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  unfold fractionalLaplacian
  change _ ≤ (∫ y in Ioi (0 : ℝ), _) / denom32
  have hnum_int := fracLap_rarefaction_integrable ht0 hL hx1
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ),
      0 ≤ (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
        rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) := by
    intro y hy
    rw [rarefaction_eq_one ht0 (by linarith), rarefaction_eq_one ht0 (by linarith [hy.out])]
    exact div_nonneg (by linarith [rarefaction_le_one (x := x - y) ht0])
      (Real.rpow_nonneg hy.out.le _)
  have hsub : Icc (2 * d) (3 * d) ⊆ Ioi (0 : ℝ) := fun y hy => by
    show 0 < y; linarith [hy.1, hd0]
  have hmono := setIntegral_mono_set hnum_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) hsub.eventuallyLE
  have hbox : ∀ y ∈ Icc (2 * d) (3 * d),
      (d / t) / (3 * d) ^ (1 + (3 / 2 : ℝ)) ≤
      (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
        rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [rarefaction_eq_one ht0 (by linarith), rarefaction_eq_one ht0 (by linarith)]
    have hmid : rarefaction (-1) 1 t (x - y) = (x - y) / t := by
      have hge : -t ≤ x - y := by
        have h1 : y ≤ 3 * d := hy.2
        have h2 : d = x - t := rfl
        linarith
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq]; unfold rarefaction; rw [if_neg ht0.ne', if_pos (by linarith)]
        field_simp [ht0.ne']
      · exact rarefaction_mid ht0 hlt (by
          have h1 : 2 * d ≤ y := hy.1
          have h2 : d = x - t := rfl
          linarith)
    rw [hmid]
    have hnum_eq : 2 * 1 - 1 - (x - y) / t = (y - d) / t := by
      dsimp [d]; field_simp [ht0.ne']; ring
    rw [hnum_eq]
    have hnum_ge : d / t ≤ (y - d) / t := by
      apply div_le_div_of_nonneg_right _ ht0.le; linarith [hy.1]
    have hden_le : y ^ (1 + (3 / 2 : ℝ)) ≤ (3 * d) ^ (1 + (3 / 2 : ℝ)) :=
      Real.rpow_le_rpow hy0.le hy.2 (by norm_num)
    exact div_le_div₀ (div_nonneg (by linarith [hy.1]) ht0.le) hnum_ge
      (Real.rpow_pos_of_pos hy0 _) hden_le
  have hIcc : d * ((d / t) / (3 * d) ^ (1 + (3 / 2 : ℝ))) ≤
      ∫ y in Icc (2 * d) (3 * d),
        (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
          rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hnum_int.mono_set hsub) measurableSet_Icc hbox
    have h2 : ∫ _ in Icc (2 * d) (3 * d), (d / t) / (3 * d) ^ (1 + (3 / 2 : ℝ)) =
        d * ((d / t) / (3 * d) ^ (1 + (3 / 2 : ℝ))) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    linarith
  have hsimp : d * ((d / t) / (3 * d) ^ (1 + (3 / 2 : ℝ))) =
      1 / ((3 : ℝ) ^ (5 / 2 : ℝ) * d ^ (1 / 2 : ℝ) * t) := by
    have h52 : (1 + (3 / 2 : ℝ)) = (5 / 2 : ℝ) := by norm_num
    rw [h52, Real.mul_rpow (by norm_num) hd0.le]
    have hpow : d ^ (5 / 2 : ℝ) = d ^ 2 * d ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd0]; norm_num
    rw [hpow]
    have hdne : d ≠ 0 := hd0.ne'
    have h3ne : (3 : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hdhne : d ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
    field_simp [hdne, ht0.ne', h3ne, hdhne]
  have hd_pow : d ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hL.le]
    exact Real.rpow_le_rpow hd0.le hd2 (by norm_num)
  have hfinal_num : 1 / ((3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * t) ≤
      1 / ((3 : ℝ) ^ (5 / 2 : ℝ) * d ^ (1 / 2 : ℝ) * t) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h3pos : 0 < (3 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith [mul_le_mul_of_nonneg_left hd_pow h3pos.le]
  have hle_num : 1 / ((3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * t) ≤
      ∫ y in Ioi (0 : ℝ), (2 * rarefaction (-1) 1 t x - rarefaction (-1) 1 t (x + y) -
        rarefaction (-1) 1 t (x - y)) / y ^ (1 + (3 / 2 : ℝ)) := by
    linarith [hfinal_num, hsimp, hIcc, hmono]
  have hdiv := div_le_div_of_nonneg_right hle_num denom32_pos.le
  calc 1 / (denom32 * (3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * t)
      = (1 / ((3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * t)) / denom32 := by
        field_simp [denom32_pos.ne']
    _ ≤ _ := hdiv

def testBump : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def ψBump : ℝ → ℝ := testBump.normed volume

lemma ψBump_nonneg (z : ℝ) : 0 ≤ ψBump z := testBump.nonneg_normed z
lemma ψBump_smooth : ContDiff ℝ (⊤ : ℕ∞) ψBump := testBump.contDiff_normed
lemma ψBump_int1 : ∫ z, ψBump z = 1 := testBump.integral_normed
lemma ψBump_supp : HasCompactSupport ψBump := testBump.hasCompactSupport_normed

lemma ψBump_zero {z : ℝ} (hz : z ∉ Icc (1 : ℝ) 2) : ψBump z = 0 := by
  by_contra hne
  have hmem : z ∈ tsupport ψBump := subset_tsupport ψBump hne
  rw [ψBump, testBump.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
  exact hz ⟨by dsimp [testBump] at hmem; linarith, by dsimp [testBump] at hmem; linarith⟩

lemma ψBump_deriv_zero {z : ℝ} (hz : z ∉ Icc (1 : ℝ) 2) : deriv ψBump z = 0 := by
  have hev : ∀ᶠ w in 𝓝 z, ψBump w = 0 :=
    Filter.Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds hz) fun w hw => ψBump_zero hw
  exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev).deriv

lemma ψBump_deriv_cont : Continuous (deriv ψBump) :=
  (ψBump_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv le_rfl

lemma ψBump_FL_int : Integrable (fractionalLaplacian (3 / 2) ψBump) volume :=
  fracLap_integrable_of_compact_C2 (ψBump_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) ψBump_supp

lemma pointwise_bound_of_main {u : ℝ → ℝ → ℝ} (hu : IsBurgersSolution (3 / 2) u0 u)
    {C : ℝ} (hC_pos : 0 < C)
    (hbound : ∀ t ≥ 0,
      eLpNorm (fun x => u t x - rarefaction (-1) 1 t x) ⊤ volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(((3 / 2 : ℝ) - 1 - ((⊤ : ℝ≥0∞)⁻¹).toReal) / (3 / 2 : ℝ)))) *
          (1 + eLpNorm v0 ⊤ volume + weakLorentzNorm (1 / ((3 / 2 : ℝ) - 1)) v0)) :
    ∃ M ≥ 0, ∀ t > 0, ∀ x : ℝ,
      |u t x - rarefaction (-1) 1 t x| ≤ M * (1 + t) ^ (-(1 / 3 : ℝ)) := by
  let P_val : ℝ≥0∞ := eLpNorm v0 ⊤ volume
  let W_val : ℝ≥0∞ := weakLorentzNorm (1 / ((3 / 2 : ℝ) - 1)) v0
  have hPW_lt_top : 1 + P_val + W_val < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, memLp_v0.2⟩,
      weakLorentzNorm_v0_lt_top⟩
  let M : ℝ := C * (1 + P_val + W_val).toReal
  have hM_nn : 0 ≤ M := mul_nonneg hC_pos.le ENNReal.toReal_nonneg
  refine ⟨M, hM_nn, fun t ht x => ?_⟩
  have hδ : ((3 / 2 : ℝ) - 1 - ((⊤ : ℝ≥0∞)⁻¹).toReal) / (3 / 2 : ℝ) = 1 / 3 := by
    simp; norm_num
  have hD := hbound t ht.le
  rw [hδ] at hD
  have hcont_u : Continuous (u t) :=
    hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun z => ⟨ht, trivial⟩
  have hcont_diff : Continuous (fun z => |u t z - rarefaction (-1) 1 t z|) :=
    (hcont_u.sub (continuous_rarefaction ht)).abs
  have hRHS_eq : ENNReal.ofReal (C * (1 + t) ^ (-(1 / 3 : ℝ))) * (1 + P_val + W_val) =
      ENNReal.ofReal (M * (1 + t) ^ (-(1 / 3 : ℝ))) := by
    have hpos1 : 0 ≤ C * (1 + t) ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _)
    rw [← ENNReal.ofReal_toReal hPW_lt_top.ne, ← ENNReal.ofReal_mul hpos1]
    congr 1; dsimp [M]; ring
  have hD' : eLpNormEssSup (fun z => u t z - rarefaction (-1) 1 t z) volume ≤
      ENNReal.ofReal (M * (1 + t) ^ (-(1 / 3 : ℝ))) := by
    rw [← eLpNorm_exponent_top]
    exact hD.trans_eq hRHS_eq
  have hae2 : ∀ᵐ z ∂volume, |u t z - rarefaction (-1) 1 t z| ≤ M * (1 + t) ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z => u t z - rarefaction (-1) 1 t z) (μ := volume)] with z hz
    have h1 : ENNReal.ofReal |u t z - rarefaction (-1) 1 t z| ≤
        ENNReal.ofReal (M * (1 + t) ^ (-(1 / 3 : ℝ))) := by
      calc ENNReal.ofReal |u t z - rarefaction (-1) 1 t z|
          = ‖u t z - rarefaction (-1) 1 t z‖ₑ := by rw [Real.enorm_eq_ofReal_abs]
        _ ≤ eLpNormEssSup (fun z => u t z - rarefaction (-1) 1 t z) volume := hz
        _ ≤ ENNReal.ofReal (M * (1 + t) ^ (-(1 / 3 : ℝ))) := hD'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_nn (Real.rpow_nonneg (by linarith) _))).mp h1
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {z : ℝ | M * (1 + t) ^ (-(1 / 3 : ℝ)) < |u t z - rarefaction (-1) 1 t z|} :=
    isOpen_lt continuous_const hcont_diff
  have hpos_meas : 0 < volume {z : ℝ | M * (1 + t) ^ (-(1 / 3 : ℝ)) < |u t z - rarefaction (-1) 1 t z|} :=
    hopen.measure_pos volume ⟨x, hlt⟩
  have hzero_meas : volume {z : ℝ | M * (1 + t) ^ (-(1 / 3 : ℝ)) < |u t z - rarefaction (-1) 1 t z|} = 0 := by
    have hz0 := ae_iff.mp hae2
    simpa [not_le] using hz0
  exact hpos_meas.ne' hzero_meas

lemma exists_small_eps_trace {u : ℝ → ℝ → ℝ} (hu : IsBurgersSolution (3 / 2) u0 u)
    {L δ_err : ℝ} (hL : 0 < L) (hδ : 0 < δ_err) :
    ∃ ε ∈ Ioo (0 : ℝ) 1,
      |∫ x, (u ε x - 1) * ((1 / L) * ψBump ((x - ε) / L))| ≤ 2 * Real.exp (-2 * L) + δ_err := by
  obtain ⟨Mψ, hMψ⟩ := ψBump_smooth.continuous.bounded_above_of_compact_support ψBump_supp
  have hMψ_nn : 0 ≤ Mψ := le_trans (abs_nonneg _) (hMψ 0)
  let R0 : ℝ := 2 * L + 2
  have htrace := hu.2.2.2.2.1 R0 (by positivity) 1 le_rfl ENNReal.one_lt_top
  let η : ℝ := δ_err / (Mψ / L + 1)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => u t x - u0 x) 1 (volume.restrict (Icc (-R0) R0)) < ENNReal.ofReal η :=
    htrace.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))
  obtain ⟨ε, hε_mem, hε_lp⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hev).exists
  refine ⟨ε, hε_mem, ?_⟩
  let φε : ℝ → ℝ := fun x => (1 / L) * ψBump ((x - ε) / L)
  have hφ_zero : ∀ x, x ∉ Icc L (2 * L + 1) → φε x = 0 := by
    intro x hx
    have hnot : (x - ε) / L ∉ Icc (1 : ℝ) 2 := by
      intro hmem; apply hx
      have h1 : L ≤ x - ε := by simpa [one_mul] using (le_div_iff₀ hL).mp hmem.1
      have h2 : x - ε ≤ 2 * L := (div_le_iff₀ hL).mp hmem.2
      exact ⟨by linarith [hε_mem.1], by linarith [hε_mem.2]⟩
    simp [φε, ψBump_zero hnot]
  have hsub_R0 : Icc L (2 * L + 1) ⊆ Icc (-R0) R0 := fun x hx =>
    ⟨by dsimp [R0]; linarith [hx.1], by dsimp [R0]; linarith [hx.2]⟩
  have hcont_uε : Continuous (u ε) :=
    hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun z => ⟨hε_mem.1, trivial⟩
  have hcont_φε : Continuous φε :=
    continuous_const.mul (ψBump_smooth.continuous.comp ((continuous_id.sub continuous_const).div_const L))
  have hsupp_φε : HasCompactSupport φε :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := L) (b := 2 * L + 1))
      fun x hx => by by_contra hnot; exact hx (hφ_zero x hnot)
  have hsplit : ∫ x, (u ε x - 1) * φε x = (∫ x, (u ε x - u0 x) * φε x) + ∫ x, (u0 x - 1) * φε x := by
    have h1 : Integrable (fun x => (u ε x - u0 x) * φε x) volume :=
      ((hcont_uε.sub continuous_u0).mul hcont_φε).integrable_of_hasCompactSupport hsupp_φε.mul_left
    have h2 : Integrable (fun x => (u0 x - 1) * φε x) volume :=
      ((continuous_u0.sub continuous_const).mul hcont_φε).integrable_of_hasCompactSupport hsupp_φε.mul_left
    rw [← integral_add h1 h2]; congr 1; ext x; ring
  rw [hsplit]
  have hpart1 : |∫ x, (u ε x - u0 x) * φε x| ≤ δ_err := by
    have hzero : ∀ x, x ∉ Icc (-R0) R0 → (u ε x - u0 x) * φε x = 0 := fun x hx => by
      rw [hφ_zero x (fun h => hx (hsub_R0 h)), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hint_diff : IntegrableOn (fun x => |u ε x - u0 x|) (Icc (-R0) R0) volume :=
      (hcont_uε.sub continuous_u0).abs.continuousOn.integrableOn_Icc
    have hbd1 : |∫ x in Icc (-R0) R0, (u ε x - u0 x) * φε x| ≤
        (Mψ / L) * ∫ x in Icc (-R0) R0, |u ε x - u0 x| := by
      calc |∫ x in Icc (-R0) R0, (u ε x - u0 x) * φε x|
          ≤ ∫ x in Icc (-R0) R0, |(u ε x - u0 x) * φε x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in Icc (-R0) R0, (Mψ / L) * |u ε x - u0 x| := by
            refine setIntegral_mono_on
              (((hcont_uε.sub continuous_u0).mul hcont_φε).abs.continuousOn.integrableOn_Icc)
              (hint_diff.const_mul _) measurableSet_Icc fun x _ => ?_
            rw [abs_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            dsimp only [φε]
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hL), one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (hMψ _) hL.le
        _ = (Mψ / L) * ∫ x in Icc (-R0) R0, |u ε x - u0 x| := integral_const_mul _ _
    have hlp_int : ∫ x in Icc (-R0) R0, |u ε x - u0 x| ≤ η := by
      rw [eLpNorm_one_eq_lintegral_enorm] at hε_lp
      have heq : ∫⁻ x in Icc (-R0) R0, ‖u ε x - u0 x‖ₑ =
          ENNReal.ofReal (∫ x in Icc (-R0) R0, |u ε x - u0 x|) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_diff
          (ae_restrict_of_forall_mem measurableSet_Icc fun x _ => abs_nonneg _)]
        congr 1; ext x; exact Real.enorm_eq_ofReal_abs _
      rw [heq] at hε_lp
      exact ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mp hε_lp).le
    calc |∫ x in Icc (-R0) R0, (u ε x - u0 x) * φε x|
        ≤ (Mψ / L) * η := hbd1.trans (mul_le_mul_of_nonneg_left hlp_int (by positivity))
      _ ≤ (Mψ / L + 1) * η := by gcongr; linarith
      _ = δ_err := by dsimp [η]; field_simp [(by positivity : Mψ / L + 1 ≠ 0)]
  have hpart2 : |∫ x, (u0 x - 1) * φε x| ≤ 2 * Real.exp (-2 * L) := by
    have hφ_nn : ∀ x, 0 ≤ φε x := fun x => mul_nonneg (by positivity) (ψBump_nonneg _)
    have hφ_int1 : ∫ x, φε x = 1 := by
      have h1 : ∫ x, φε x = (1 / L) * ∫ x, ψBump ((x - ε) / L) := integral_const_mul _ _
      rw [h1]
      have h2 : ∫ x, ψBump ((x - ε) / L) = L * ∫ z, ψBump z := by
        have hsub : ∫ x, ψBump ((x - ε) / L) = ∫ x, ψBump (x / L) := by
          simpa using integral_sub_right_eq_self (fun x => ψBump (x / L)) ε
        rw [hsub, Measure.integral_comp_div, abs_of_pos hL, smul_eq_mul]
      rw [h2, ψBump_int1]; field_simp [hL.ne']
    calc |∫ x, (u0 x - 1) * φε x|
        ≤ ∫ x, |(u0 x - 1) * φε x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * Real.exp (-2 * L)) * φε x := by
          refine integral_mono
            (((continuous_u0.sub continuous_const).mul hcont_φε).abs.integrable_of_hasCompactSupport
              hsupp_φε.mul_left.abs)
            ((hcont_φε.integrable_of_hasCompactSupport hsupp_φε).const_mul _) fun x => ?_
          by_cases hx : x ∈ Icc L (2 * L + 1)
          · rw [abs_mul, abs_of_nonneg (hφ_nn x)]
            refine mul_le_mul_of_nonneg_right ?_ (hφ_nn x)
            calc |u0 x - 1| ≤ 2 * Real.exp (-2 * x) := u0_sub_one_le x
              _ ≤ 2 * Real.exp (-2 * L) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hx.1])) (by norm_num)
          · simp [hφ_zero x hx]
      _ = 2 * Real.exp (-2 * L) := by rw [integral_const_mul, hφ_int1, mul_one]
  calc |(∫ x, (u ε x - u0 x) * φε x) + ∫ x, (u0 x - 1) * φε x|
      ≤ |∫ x, (u ε x - u0 x) * φε x| + |∫ x, (u0 x - 1) * φε x| := abs_add_le _ _
    _ ≤ 2 * Real.exp (-2 * L) + δ_err := by linarith

lemma hasDerivAt_test_pairing {u : ℝ → ℝ → ℝ} (hu : IsBurgersSolution (3 / 2) u0 u)
    {L ε T : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    let φ : ℝ → ℝ → ℝ := fun t x => (1 / L) * ψBump ((x - t) / L)
    let I : ℝ → ℝ := fun t => ∫ x, (u t x - 1) * φ t x
    let I' : ℝ → ℝ := fun t =>
      ∫ x, (deriv (fun r => u r x) t * φ t x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L)))
    (∀ t ∈ Icc ε T, HasDerivAt I (I' t) t) ∧ ContinuousOn I' (Icc ε T) := by
  intro φ I I'
  have hu_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hu_fderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry u)) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (hu.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen hu_open le_rfl
  have hu_hasDeriv_t : ∀ s > 0, ∀ x : ℝ,
      HasDerivAt (fun r => u r x) (fderiv ℝ (Function.uncurry u) (s, x) (1, 0)) s := by
    intro s hs x
    have hf : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (s, x)) (s, x) :=
      ((hu.2.1.differentiableOn (by simp)).differentiableAt
        (hu_open.mem_nhds (show (s, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨hs, trivial⟩))).hasFDerivAt
    exact hf.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hu_deriv_t_eq : ∀ s > 0, ∀ x : ℝ,
      deriv (fun r => u r x) s = fderiv ℝ (Function.uncurry u) (s, x) (1, 0) := fun s hs x =>
    (hu_hasDeriv_t s hs x).deriv
  have hu_deriv_t_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => u r p.2) p.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (hu_fderiv_cont.clm_apply continuousOn_const).congr fun p hp => hu_deriv_t_eq p.1 hp.1 p.2
  let Kx : Set ℝ := Icc L (T + 2 * L + 1)
  let Kbox : Set (ℝ × ℝ) := Icc (ε / 2) (T + 1) ×ˢ Kx
  have hKbox_sub : Kbox ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨show 0 < p.1 by linarith [hp.1.1, hε], trivial⟩
  let F'_int : ℝ → ℝ → ℝ := fun s x =>
    deriv (fun r => u r x) s * φ s x + (u s x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - s) / L))
  have hF'_cont_box : ContinuousOn (fun p : ℝ × ℝ => F'_int p.1 p.2) Kbox := by
    have h1 := hu_deriv_t_cont.mono hKbox_sub
    have h2 := hu.2.1.continuousOn.mono hKbox_sub
    have h3 : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) Kbox :=
      (continuous_const.mul (ψBump_smooth.continuous.comp
        ((continuous_snd.sub continuous_fst).div_const L))).continuousOn
    have h4 : ContinuousOn (fun p : ℝ × ℝ => -(1 / L ^ 2) * deriv ψBump ((p.2 - p.1) / L)) Kbox :=
      (continuous_const.mul (ψBump_deriv_cont.comp
        ((continuous_snd.sub continuous_fst).div_const L))).continuousOn
    exact (h1.mul h3).add ((h2.sub continuousOn_const).mul h4)
  obtain ⟨Bbox, hBbox⟩ : ∃ Bbox : ℝ, ∀ p ∈ Kbox, |F'_int p.1 p.2| ≤ Bbox := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont_box
    exact ⟨B, fun p hp => by simpa [Real.norm_eq_abs] using hB p hp⟩
  have hzero_out : ∀ s ∈ Icc (ε / 2) (T + 1), ∀ x, x ∉ Kx →
      φ s x = 0 ∧ deriv ψBump ((x - s) / L) = 0 := by
    intro s hs x hx
    have hnot : (x - s) / L ∉ Icc (1 : ℝ) 2 := by
      intro hmem; apply hx
      have h1 : L ≤ x - s := by simpa [one_mul] using (le_div_iff₀ hL).mp hmem.1
      have h2 : x - s ≤ 2 * L := (div_le_iff₀ hL).mp hmem.2
      exact ⟨by linarith [hs.1, hε], by linarith [hs.2]⟩
    exact ⟨by simp [φ, ψBump_zero hnot], ψBump_deriv_zero hnot⟩
  let bound : ℝ → ℝ := Set.indicator Kx (fun _ => Bbox)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (C := Bbox) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hφ_t_deriv : ∀ s x, HasDerivAt (fun r => φ r x) (-(1 / L ^ 2) * deriv ψBump ((x - s) / L)) s := by
    intro s x
    have h1 : HasDerivAt (fun r => (x - r) / L) (-(1 / L)) s := by
      simpa [neg_div, one_div] using ((hasDerivAt_const s x).sub (hasDerivAt_id s)).div_const L
    have h2 : HasDerivAt (fun r => ψBump ((x - r) / L)) (deriv ψBump ((x - s) / L) * (-(1 / L))) s :=
      ((ψBump_smooth.differentiable (by simp) _).hasDerivAt).comp s h1
    have h3 : HasDerivAt (fun r => (1 / L) * ψBump ((x - r) / L))
        ((1 / L) * (deriv ψBump ((x - s) / L) * (-(1 / L)))) s := h2.const_mul (1 / L)
    have heq : (1 / L) * (deriv ψBump ((x - s) / L) * -(1 / L)) = -(1 / L ^ 2) * deriv ψBump ((x - s) / L) := by
      ring
    rwa [heq] at h3
  constructor
  · intro t ht
    let δt : ℝ := min (ε / 2) 1
    have hδt : 0 < δt := lt_min (by linarith) zero_lt_one
    have hsub_ball : ∀ s ∈ Metric.ball t δt, s ∈ Icc (ε / 2) (T + 1) := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have h1 : δt ≤ ε / 2 := min_le_left _ _
      have h2 : δt ≤ 1 := min_le_right _ _
      exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    dsimp only [I, I']
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => (u s x - 1) * φ s x) (F' := F'_int) (bound := bound)
      (Metric.ball_mem_nhds t hδt) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hδt] with s hs
      have hsI := hsub_ball s hs
      have hcont_us : Continuous (u s) :=
        hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨show 0 < s by linarith [hsI.1, hε], trivial⟩
      have hcont_φs : Continuous (φ s) :=
        continuous_const.mul (ψBump_smooth.continuous.comp ((continuous_id.sub continuous_const).div_const L))
      exact ((hcont_us.sub continuous_const).mul hcont_φs).aestronglyMeasurable
    · have htI : t ∈ Icc (ε / 2) (T + 1) := ⟨by linarith [ht.1, hε], by linarith [ht.2]⟩
      have hcont_ut : Continuous (u t) :=
        hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨show 0 < t by linarith [ht.1, hε], trivial⟩
      have hcont_φt : Continuous (φ t) :=
        continuous_const.mul (ψBump_smooth.continuous.comp ((continuous_id.sub continuous_const).div_const L))
      have hsupp_φt : HasCompactSupport (φ t) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
          by_contra hnot; exact hx (hzero_out t htI x hnot).1
      exact ((hcont_ut.sub continuous_const).mul hcont_φt).integrable_of_hasCompactSupport
        hsupp_φt.mul_left
    · have hcont_dt : Continuous (fun x => deriv (fun r => u r x) t) :=
        hu_deriv_t_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨show 0 < t by linarith [ht.1, hε], trivial⟩
      have hcont_ut : Continuous (u t) :=
        hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨show 0 < t by linarith [ht.1, hε], trivial⟩
      have hcont_φt : Continuous (φ t) :=
        continuous_const.mul (ψBump_smooth.continuous.comp ((continuous_id.sub continuous_const).div_const L))
      have hcont_φ't : Continuous (fun x => -(1 / L ^ 2) * deriv ψBump ((x - t) / L)) :=
        continuous_const.mul (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))
      exact ((hcont_dt.mul hcont_φt).add ((hcont_ut.sub continuous_const).mul hcont_φ't)).aestronglyMeasurable
    · filter_upwards with x
      intro s hs
      have hsI := hsub_ball s hs
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Kx
      · dsimp only [bound]; rw [Set.indicator_of_mem hx]; exact hBbox (s, x) ⟨hsI, hx⟩
      · dsimp only [bound]; rw [Set.indicator_of_notMem hx]
        have hz := hzero_out s hsI x hx
        simp [F'_int, hz.1, hz.2]
    · filter_upwards with x
      intro s hs
      have hsI := hsub_ball s hs
      have hs0 : 0 < s := by linarith [hsI.1, hε]
      have h1 : HasDerivAt (fun r => u r x - 1) (deriv (fun r => u r x) s) s := by
        rw [hu_deriv_t_eq s hs0 x]; exact (hu_hasDeriv_t s hs0 x).sub_const 1
      exact h1.mul (hφ_t_deriv s x)
  · dsimp only [I']
    refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro t ht
      have hcont_dt : Continuous (fun x => deriv (fun r => u r x) t) :=
        hu_deriv_t_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨show 0 < t by linarith [ht.1, hε], trivial⟩
      have hcont_ut : Continuous (u t) :=
        hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨show 0 < t by linarith [ht.1, hε], trivial⟩
      have hcont_φt : Continuous (φ t) :=
        continuous_const.mul (ψBump_smooth.continuous.comp ((continuous_id.sub continuous_const).div_const L))
      have hcont_φ't : Continuous (fun x => -(1 / L ^ 2) * deriv ψBump ((x - t) / L)) :=
        continuous_const.mul (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))
      exact ((hcont_dt.mul hcont_φt).add ((hcont_ut.sub continuous_const).mul hcont_φ't)).aestronglyMeasurable
    · intro t ht
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have htI : t ∈ Icc (ε / 2) (T + 1) := ⟨by linarith [ht.1, hε], by linarith [ht.2]⟩
      by_cases hx : x ∈ Kx
      · dsimp only [bound]; rw [Set.indicator_of_mem hx]; exact hBbox (t, x) ⟨htI, hx⟩
      · dsimp only [bound]; rw [Set.indicator_of_notMem hx]
        have hz := hzero_out t htI x hx
        simp [hz.1, hz.2]
    · filter_upwards with x
      have h1 : ContinuousOn (fun s => deriv (fun r => u r x) s) (Icc ε T) :=
        hu_deriv_t_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨show 0 < s by linarith [hs.1, hε], trivial⟩
      have h2 : ContinuousOn (fun s => u s x) (Icc ε T) :=
        hu.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨show 0 < s by linarith [hs.1, hε], trivial⟩
      have h3 : ContinuousOn (fun s => φ s x) (Icc ε T) :=
        (continuous_const.mul (ψBump_smooth.continuous.comp
          ((continuous_const.sub continuous_id).div_const L))).continuousOn
      have h4 : ContinuousOn (fun s => -(1 / L ^ 2) * deriv ψBump ((x - s) / L)) (Icc ε T) :=
        (continuous_const.mul (ψBump_deriv_cont.comp
          ((continuous_const.sub continuous_id).div_const L))).continuousOn
      exact (h1.mul h3).add ((h2.sub continuousOn_const).mul h4)

lemma test_pairing_deriv_eq {u : ℝ → ℝ → ℝ} (hu : IsBurgersSolution (3 / 2) u0 u)
    {M : ℝ} (hpt : ∀ t > 0, ∀ x : ℝ, |u t x - rarefaction (-1) 1 t x| ≤ M * (1 + t) ^ (-(1 / 3 : ℝ)))
    {L t : ℝ} (hL : 0 < L) (ht0 : 0 < t) :
    let φt : ℝ → ℝ := fun x => (1 / L) * ψBump ((x - t) / L)
    ∫ x, (deriv (fun r => u r x) t * φt x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L))) =
      -(∫ x, fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φt x)
      - (∫ x, (u t x - rarefaction (-1) 1 t x) * fractionalLaplacian (3 / 2) φt x)
      + (1 / 2) * (∫ x, (u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) := by
  intro φt
  have hut_smooth : ContDiff ℝ (⊤ : ℕ∞) (u t) :=
    contDiffOn_univ.mp (hu.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨ht0, trivial⟩)
  have hφt_smooth : ContDiff ℝ (⊤ : ℕ∞) φt :=
    contDiff_const.mul (ψBump_smooth.comp ((contDiff_id.sub contDiff_const).div_const L))
  have hφt_zero : ∀ x, x ∉ Icc (t + L) (t + 2 * L) → φt x = 0 := by
    intro x hx
    have hnot : (x - t) / L ∉ Icc (1 : ℝ) 2 := by
      intro hmem; apply hx
      have h1 : L ≤ x - t := by simpa [one_mul] using (le_div_iff₀ hL).mp hmem.1
      have h2 : x - t ≤ 2 * L := (div_le_iff₀ hL).mp hmem.2
      exact ⟨by linarith, by linarith⟩
    simp [φt, ψBump_zero hnot]
  have hφ't_zero : ∀ x, x ∉ Icc (t + L) (t + 2 * L) → deriv ψBump ((x - t) / L) = 0 := by
    intro x hx
    have hnot : (x - t) / L ∉ Icc (1 : ℝ) 2 := by
      intro hmem; apply hx
      have h1 : L ≤ x - t := by simpa [one_mul] using (le_div_iff₀ hL).mp hmem.1
      have h2 : x - t ≤ 2 * L := (div_le_iff₀ hL).mp hmem.2
      exact ⟨by linarith, by linarith⟩
    exact ψBump_deriv_zero hnot
  have hφt_supp : HasCompactSupport φt :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
      fun x hx => by by_contra hnot; exact hx (hφt_zero x hnot)
  have hφt_deriv : ∀ x, HasDerivAt φt ((1 / L ^ 2) * deriv ψBump ((x - t) / L)) x := by
    intro x
    have h1 : HasDerivAt (fun z => (z - t) / L) (1 / L) x := by
      simpa using ((hasDerivAt_id x).sub_const t).div_const L
    have h2 : HasDerivAt (fun z => ψBump ((z - t) / L)) (deriv ψBump ((x - t) / L) * (1 / L)) x :=
      ((ψBump_smooth.differentiable (by simp) _).hasDerivAt).comp x h1
    have h3 : HasDerivAt φt ((1 / L) * (deriv ψBump ((x - t) / L) * (1 / L))) x := h2.const_mul (1 / L)
    have heq : (1 / L) * (deriv ψBump ((x - t) / L) * (1 / L)) = (1 / L ^ 2) * deriv ψBump ((x - t) / L) := by ring
    rwa [heq] at h3
  have hibp : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
      ∫ x, (deriv g x * φt x + g x * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) = 0 := by
    intro g hg
    let a : ℝ := t + L - 1
    let b : ℝ := t + 2 * L + 1
    have hzero : ∀ x, x ∉ Icc a b →
        deriv g x * φt x + g x * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)) = 0 := fun x hx => by
      have hnot : x ∉ Icc (t + L) (t + 2 * L) := fun h => hx ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
      simp [hφt_zero x hnot, hφ't_zero x hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by dsimp [a, b]; linarith)]
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun z => g z * φt z)
          (deriv g x * φt x + g x * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) x := fun x _ =>
      ((hg.differentiable (by simp) x).hasDerivAt).mul (hφt_deriv x)
    have hint : IntervalIntegrable
        (fun x => deriv g x * φt x + g x * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) volume a b :=
      (((hg.continuous_deriv le_rfl).mul hφt_smooth.continuous).add
        (hg.continuous.mul (continuous_const.mul
          (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have ha0 : φt a = 0 := hφt_zero a (by dsimp [a]; intro h; linarith [h.1])
    have hb0 : φt b = 0 := hφt_zero b (by dsimp [b]; intro h; linarith [h.2])
    simp [ha0, hb0]
  have hpde_rw : ∀ x,
      deriv (fun r => u r x) t * φt x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L)) =
        -(fractionalLaplacian (3 / 2) (u t) x * φt x)
        - (deriv (fun z => u t z - 1) x * φt x + (u t x - 1) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))
        - (deriv (fun z => (1 / 2) * (u t z - 1) ^ 2) x * φt x +
            ((1 / 2) * (u t x - 1) ^ 2) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))
        + (1 / 2) * ((u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) := by
    intro x
    have hpde := hu.2.2.2.2.2 t ht0 x
    have hd1 : deriv (fun z => u t z - 1) x = deriv (u t) x :=
      ((hut_smooth.differentiable (by simp) x).hasDerivAt.sub_const 1).deriv
    have hd2 : deriv (fun z => (1 / 2) * (u t z - 1) ^ 2) x = (u t x - 1) * deriv (u t) x := by
      have h2 : HasDerivAt (fun z => (1 / 2) * (u t z - 1) ^ 2)
          ((1 / 2) * ((2 : ℕ) * (u t x - 1) ^ (2 - 1) * deriv (u t) x)) x :=
        (((hut_smooth.differentiable (by simp) x).hasDerivAt.sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
      rw [h2.deriv]; norm_num; ring
    rw [hd1, hd2]
    have hdt : deriv (fun s => u s x) t = -fractionalLaplacian (3 / 2) (u t) x - u t x * deriv (u t) x := by
      linarith
    rw [hdt]; ring
  have h1_int : Integrable (fun x => deriv (fun z => u t z - 1) x * φt x +
      (u t x - 1) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) volume := by
    have hg : ContDiff ℝ 1 (fun z => u t z - 1) := (hut_smooth.sub contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)
    refine (((hg.continuous_deriv le_rfl).mul hφt_smooth.continuous).add
      (hg.continuous.mul (continuous_const.mul
        (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
        fun x hx => by by_contra hnot; exact hx (by simp [hφt_zero x hnot, hφ't_zero x hnot]))
  have h2_int : Integrable (fun x => deriv (fun z => (1 / 2) * (u t z - 1) ^ 2) x * φt x +
      ((1 / 2) * (u t x - 1) ^ 2) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) volume := by
    have hg : ContDiff ℝ 1 (fun z => (1 / 2) * (u t z - 1) ^ 2) :=
      (contDiff_const.mul ((hut_smooth.sub contDiff_const).pow 2)).of_le (WithTop.coe_le_coe.mpr le_top)
    refine (((hg.continuous_deriv le_rfl).mul hφt_smooth.continuous).add
      (hg.continuous.mul (continuous_const.mul
        (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
        fun x hx => by by_contra hnot; exact hx (by simp [hφt_zero x hnot, hφ't_zero x hnot]))
  have h3_int : Integrable (fun x => (1 / 2) * ((u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))) volume := by
    refine (continuous_const.mul (((hut_smooth.continuous.sub continuous_const).pow 2).mul
      (continuous_const.mul (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
        fun x hx => by by_contra hnot; exact hx (by simp [hφ't_zero x hnot]))
  have hF'_int_t : Integrable (fun x => deriv (fun r => u r x) t * φt x +
      (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L))) volume := by
    have hu_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    have hu_fderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry u)) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      (hu.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen hu_open le_rfl
    have hcont_dt : Continuous (fun x => deriv (fun r => u r x) t) := by
      have heq : (fun x => deriv (fun r => u r x) t) = fun x => fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
        ext x
        have hf := ((hu.2.1.differentiableOn (by simp)).differentiableAt
          (hu_open.mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨ht0, trivial⟩))).hasFDerivAt
        exact (hf.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
      rw [heq]
      exact (hu_fderiv_cont.clm_apply continuousOn_const).comp_continuous
        (continuous_const.prodMk continuous_id) fun x => ⟨ht0, trivial⟩
    refine ((hcont_dt.mul hφt_smooth.continuous).add
      ((hut_smooth.continuous.sub continuous_const).mul
        (continuous_const.mul (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
        fun x hx => by by_contra hnot; exact hx (by simp [hφt_zero x hnot, hφ't_zero x hnot]))
  have hFLu_int : Integrable (fun x => fractionalLaplacian (3 / 2) (u t) x * φt x) volume := by
    have heq : (fun x => fractionalLaplacian (3 / 2) (u t) x * φt x) =
        fun x => -(deriv (fun r => u r x) t * φt x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L)))
          - (deriv (fun z => u t z - 1) x * φt x + (u t x - 1) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))
          - (deriv (fun z => (1 / 2) * (u t z - 1) ^ 2) x * φt x +
              ((1 / 2) * (u t x - 1) ^ 2) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))
          + (1 / 2) * ((u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) := by
      ext x; linarith [hpde_rw x]
    rw [heq]
    exact ((hF'_int_t.neg.sub h1_int).sub h2_int).add h3_int
  let vt : ℝ → ℝ := fun x => u t x - rarefaction (-1) 1 t x
  have hvt_cont : Continuous vt := hut_smooth.continuous.sub (continuous_rarefaction ht0)
  have hvt_eq_sub1 : ∀ z, t < z → vt z = u t z - 1 := fun z hz => by
    dsimp [vt]; rw [rarefaction_eq_one ht0 hz.le]
  have hvt_d1 : ∀ z ∈ Icc (t + L - L / 2) (t + 2 * L + L / 2), HasDerivAt vt (deriv vt z) z := by
    intro z hz
    have hev : ∀ᶠ w in 𝓝 z, vt w = u t w - 1 :=
      Filter.Eventually.mono (Ioi_mem_nhds (show t < z by linarith [hz.1])) fun w hw => hvt_eq_sub1 w hw
    have hd : HasDerivAt vt (deriv (u t) z) z :=
      ((hut_smooth.differentiable (by simp) z).hasDerivAt.sub_const 1).congr_of_eventuallyEq hev
    rw [hd.deriv]; exact hd
  have hut1 : ContDiff ℝ 1 (deriv (u t)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hut_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).2.2
  have hvt_d2 : ∀ z ∈ Icc (t + L - L / 2) (t + 2 * L + L / 2),
      HasDerivAt (deriv vt) (deriv (deriv vt) z) z := by
    intro z hz
    have hev : ∀ᶠ w in 𝓝 z, deriv vt w = deriv (u t) w := by
      filter_upwards [Ioi_mem_nhds (show t < z by linarith [hz.1])] with w hw
      have hev2 : ∀ᶠ r in 𝓝 w, vt r = u t r - 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds hw) fun r hr => hvt_eq_sub1 r hr
      exact (((hut_smooth.differentiable (by simp) w).hasDerivAt.sub_const 1).congr_of_eventuallyEq hev2).deriv
    have hd : HasDerivAt (deriv vt) (deriv (deriv (u t)) z) z :=
      ((hut1.differentiable (by simp) z).hasDerivAt).congr_of_eventuallyEq hev
    rw [hd.deriv]; exact hd
  have hvt_d2_cont : ContinuousOn (deriv (deriv vt)) (Icc (t + L - L / 2) (t + 2 * L + L / 2)) := by
    refine (hut1.continuous_deriv le_rfl).continuousOn.congr fun z hz => ?_
    have hev : ∀ᶠ w in 𝓝 z, deriv vt w = deriv (u t) w := by
      filter_upwards [Ioi_mem_nhds (show t < z by linarith [hz.1])] with w hw
      have hev2 : ∀ᶠ r in 𝓝 w, vt r = u t r - 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds hw) fun r hr => hvt_eq_sub1 r hr
      exact (((hut_smooth.differentiable (by simp) w).hasDerivAt.sub_const 1).congr_of_eventuallyEq hev2).deriv
    exact (((hut1.differentiable (by simp) z).hasDerivAt).congr_of_eventuallyEq hev).deriv
  obtain ⟨M2_vt, hM2_vt⟩ : ∃ M2_vt : ℝ, ∀ z ∈ Icc (t + L - L / 2) (t + 2 * L + L / 2),
      |deriv (deriv vt) z| ≤ M2_vt := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hvt_d2_cont
    exact ⟨B, fun z hz => by simpa [Real.norm_eq_abs] using hB z hz⟩
  have hFL_split_pt : ∀ x,
      fractionalLaplacian (3 / 2) (u t) x * φt x =
        fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φt x +
        fractionalLaplacian (3 / 2) vt x * φt x := by
    intro x
    by_cases hx : x ∈ Icc (t + L) (t + 2 * L)
    · rw [← add_mul]; congr 1; unfold fractionalLaplacian; rw [← add_div]; congr 1
      have hR_int := fracLap_rarefaction_integrable ht0 hL hx.1
      have hvt_int := fracLap_integrand_integrable_of_local_C2 (x := x) hvt_cont
        (hpt t ht0) (δ := L / 2) (by positivity)
        (fun z hz => hvt_d1 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
        (fun z hz => hvt_d2 z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
        (fun z hz => hM2_vt z ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩)
      rw [← integral_add hR_int hvt_int]; congr 1; ext y; dsimp [vt]; ring
    · simp [hφt_zero x hx]
  obtain ⟨Mφt, hMφt⟩ := hφt_smooth.continuous.bounded_above_of_compact_support hφt_supp
  have hFL_R_int := fracLap_rarefaction_mul_integrable ht0 hL hφt_smooth.continuous hφt_zero hMφt
  have hFL_vt_int : Integrable (fun x => fractionalLaplacian (3 / 2) vt x * φt x) volume := by
    have heq : (fun x => fractionalLaplacian (3 / 2) vt x * φt x) =
        fun x => fractionalLaplacian (3 / 2) (u t) x * φt x -
          fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φt x := by
      ext x; linarith [hFL_split_pt x]
    rw [heq]; exact hFLu_int.sub hFL_R_int
  have hsa := fracLap_selfAdjoint (a := t + L) (b := t + 2 * L) (δ := L / 2)
    hvt_cont (hpt t ht0) (by positivity) hvt_d1 hvt_d2 hM2_vt
    (hφt_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) hφt_supp hφt_zero
  have hI'_int :
      ∫ x, (deriv (fun r => u r x) t * φt x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L))) =
        -(∫ x, fractionalLaplacian (3 / 2) (u t) x * φt x)
        + (1 / 2) * ∫ x, (u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)) := by
    have hFLu_neg : Integrable (fun x => -(fractionalLaplacian (3 / 2) (u t) x * φt x)) volume :=
      hFLu_int.neg
    have hsub1_int : Integrable (fun x => -(fractionalLaplacian (3 / 2) (u t) x * φt x) -
        (deriv (fun z => u t z - 1) x * φt x + (u t x - 1) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))) volume :=
      hFLu_neg.sub h1_int
    have hsub2_int : Integrable (fun x => -(fractionalLaplacian (3 / 2) (u t) x * φt x) -
        (deriv (fun z => u t z - 1) x * φt x + (u t x - 1) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) -
        (deriv (fun z => (1 / 2) * (u t z - 1) ^ 2) x * φt x +
          ((1 / 2) * (u t x - 1) ^ 2) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L)))) volume :=
      hsub1_int.sub h2_int
    rw [show (fun x => deriv (fun r => u r x) t * φt x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L))) =
        fun x => ((-(fractionalLaplacian (3 / 2) (u t) x * φt x)
          - (deriv (fun z => u t z - 1) x * φt x + (u t x - 1) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))))
          - (deriv (fun z => (1 / 2) * (u t z - 1) ^ 2) x * φt x +
              ((1 / 2) * (u t x - 1) ^ 2) * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))))
          + (1 / 2) * ((u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))) from funext hpde_rw,
      integral_add hsub2_int h3_int,
      integral_sub hsub1_int h2_int,
      integral_sub hFLu_neg h1_int,
      integral_neg,
      hibp (fun z => u t z - 1) ((hut_smooth.sub contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)),
      hibp (fun z => (1 / 2) * (u t z - 1) ^ 2) ((contDiff_const.mul ((hut_smooth.sub contDiff_const).pow 2)).of_le (WithTop.coe_le_coe.mpr le_top)),
      integral_const_mul]
    ring
  rw [hI'_int]
  have hsplit_int : ∫ x, fractionalLaplacian (3 / 2) (u t) x * φt x =
      (∫ x, fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φt x) +
      (∫ x, fractionalLaplacian (3 / 2) vt x * φt x) := by
    rw [← integral_add hFL_R_int hFL_vt_int]
    exact integral_congr_ae (Eventually.of_forall hFL_split_pt)
  rw [hsplit_int, hsa]; ring

theorem contradiction_of_solution (u : ℝ → ℝ → ℝ) (hu : IsBurgersSolution (3 / 2) u0 u)
    (hmain :
      ∀ (α uMinus uPlus : ℝ), α ∈ Ioo (1 : ℝ) 2 → uMinus < uPlus →
      ∀ p : ℝ≥0∞, ENNReal.ofReal (1 / (α - 1)) < p →
      ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
        MemLp u₀ ⊤ volume →
        let v₀ := fun x => u₀ x - rarefaction uMinus uPlus 0 x
        let W := weakLorentzNorm (1 / (α - 1)) v₀
        let P := eLpNorm v₀ p volume
        MemLp v₀ p volume → W < ⊤ → IsBurgersSolution α u₀ u →
        let δ := (α - 1 - (p⁻¹).toReal) / α
        let D := fun t => eLpNorm (fun x => u t x - rarefaction uMinus uPlus t x) p volume
        (∀ t ≥ 0, D t ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ)) * (1 + P + W)) ∧
        (∀ t ≥ 1, D t ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ)) * (1 + W))) :
    False := by
  obtain ⟨C, hC_pos, hC⟩ := hmain (3 / 2) (-1) 1 ⟨by norm_num, by norm_num⟩ (by norm_num) ⊤
    (ENNReal.ofReal_lt_top)
  obtain ⟨M, hM_nn, hpt⟩ := pointwise_bound_of_main hu hC_pos
    (hC u0 u memLp_u0 memLp_v0 weakLorentzNorm_v0_lt_top hu).1
  let C_FL : ℝ := ∫ z, |fractionalLaplacian (3 / 2) ψBump z|
  let C_d : ℝ := ∫ z, |deriv ψBump z|
  let c0 : ℝ := 1 / (denom32 * (3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ))
  have hc0_pos : 0 < c0 := by dsimp [c0]; have := denom32_pos; positivity
  let B_const : ℝ := M + 3 + (3 / 2 : ℝ) * M * C_FL + (3 / 2 : ℝ) * M ^ 2 * C_d
  let T : ℝ := max 64 (8 * Real.exp (3 * (|B_const| + 1) / c0))
  have hT64 : 64 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  let L : ℝ := T ^ (2 / 3 : ℝ)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hT_pos _
  have hT_pow13 : (4 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
    have h4 : (4 : ℝ) = (64 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]; exact Real.rpow_le_rpow (by norm_num) hT64 (by norm_num)
  have hL_ge16 : 16 ≤ L := by
    have h16 : (16 : ℝ) = (64 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h16]; exact Real.rpow_le_rpow (by norm_num) hT64 (by norm_num)
  have h2L_lt_T : 2 * L < T := by
    have hTL : T = L * T ^ (1 / 3 : ℝ) := by dsimp [L]; rw [← Real.rpow_add hT_pos]; norm_num
    nlinarith
  let φ : ℝ → ℝ → ℝ := fun t x => (1 / L) * ψBump ((x - t) / L)
  let I : ℝ → ℝ := fun t => ∫ x, (u t x - 1) * φ t x
  let I' : ℝ → ℝ := fun t =>
    ∫ x, (deriv (fun r => u r x) t * φ t x + (u t x - 1) * (-(1 / L ^ 2) * deriv ψBump ((x - t) / L)))
  obtain ⟨ε, hε_mem, hIε⟩ := exists_small_eps_trace hu hL_pos (Real.rpow_pos_of_pos hT_pos (-(1 / 3 : ℝ)))
  have hε_lt_T : ε < T := lt_trans hε_mem.2 (by linarith)
  have hε_lt_2L : ε < 2 * L := lt_trans hε_mem.2 (by linarith)
  have ⟨hI_deriv, hI'_cont⟩ := hasDerivAt_test_pairing hu hL_pos hε_mem.1 (T := T)
  have hFTC : ∫ t in ε..T, I' t = I T - I ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hI_deriv t (by rwa [uIcc_of_le hε_lt_T.le] at ht))
      (hI'_cont.intervalIntegrable_of_Icc hε_lt_T.le)
  have hφ_int1 : ∀ t, ∫ x, φ t x = 1 := by
    intro t
    have h1 : ∫ x, φ t x = (1 / L) * ∫ x, ψBump ((x - t) / L) := integral_const_mul _ _
    rw [h1]
    have h2 : ∫ x, ψBump ((x - t) / L) = L * ∫ z, ψBump z := by
      have hsub : ∫ x, ψBump ((x - t) / L) = ∫ x, ψBump (x / L) := by
        simpa using integral_sub_right_eq_self (fun x => ψBump (x / L)) t
      rw [hsub, Measure.integral_comp_div, abs_of_pos hL_pos, smul_eq_mul]
    rw [h2, ψBump_int1]; field_simp [hL_pos.ne']
  let lower_R : ℝ → ℝ := fun t => if 2 * L < t then c0 / (L ^ (1 / 2 : ℝ) * t) else 0
  let g_diff : ℝ → ℝ := fun t => M * C_FL * L ^ (-(3 / 2 : ℝ)) * (1 + t) ^ (-(1 / 3 : ℝ))
  let g_nl : ℝ → ℝ := fun t => (1 / 2) * M ^ 2 * C_d * L⁻¹ * (1 + t) ^ (-(2 / 3 : ℝ))
  have hpointwise_ineq : ∀ t ∈ Icc ε T, lower_R t ≤ -I' t + g_diff t + g_nl t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1, hε_mem.1]
    have hφ_nn : ∀ x, 0 ≤ φ t x := fun x => mul_nonneg (by positivity) (ψBump_nonneg _)
    have hφt_smooth : ContDiff ℝ (⊤ : ℕ∞) (φ t) :=
      contDiff_const.mul (ψBump_smooth.comp ((contDiff_id.sub contDiff_const).div_const L))
    have hφt_zero : ∀ x, x ∉ Icc (t + L) (t + 2 * L) → φ t x = 0 := by
      intro x hx
      have hnot : (x - t) / L ∉ Icc (1 : ℝ) 2 := by
        intro hmem; apply hx
        have h1 : L ≤ x - t := by simpa [one_mul] using (le_div_iff₀ hL_pos).mp hmem.1
        have h2 : x - t ≤ 2 * L := (div_le_iff₀ hL_pos).mp hmem.2
        exact ⟨by linarith, by linarith⟩
      simp [φ, ψBump_zero hnot]
    have hφ't_zero : ∀ x, x ∉ Icc (t + L) (t + 2 * L) → deriv ψBump ((x - t) / L) = 0 := by
      intro x hx
      have hnot : (x - t) / L ∉ Icc (1 : ℝ) 2 := by
        intro hmem; apply hx
        have h1 : L ≤ x - t := by simpa [one_mul] using (le_div_iff₀ hL_pos).mp hmem.1
        have h2 : x - t ≤ 2 * L := (div_le_iff₀ hL_pos).mp hmem.2
        exact ⟨by linarith, by linarith⟩
      exact ψBump_deriv_zero hnot
    have hφt_supp : HasCompactSupport (φ t) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
        fun x hx => by by_contra hnot; exact hx (hφt_zero x hnot)
    have hφt_int : Integrable (φ t) volume := hφt_smooth.continuous.integrable_of_hasCompactSupport hφt_supp
    obtain ⟨Mφt, hMφt⟩ := hφt_smooth.continuous.bounded_above_of_compact_support hφt_supp
    have hFL_R_int := fracLap_rarefaction_mul_integrable ht0 hL_pos hφt_smooth.continuous hφt_zero hMφt
    have hR_low : lower_R t ≤ ∫ x, fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φ t x := by
      dsimp only [lower_R]
      split_ifs with h2L
      · calc c0 / (L ^ (1 / 2 : ℝ) * t)
            = ∫ x, (c0 / (L ^ (1 / 2 : ℝ) * t)) * φ t x := by rw [integral_const_mul, hφ_int1 t, mul_one]
          _ ≤ ∫ x, fractionalLaplacian (3 / 2) (rarefaction (-1) 1 t) x * φ t x := by
              refine integral_mono (hφt_int.const_mul _) hFL_R_int fun x => ?_
              by_cases hx : x ∈ Icc (t + L) (t + 2 * L)
              · refine mul_le_mul_of_nonneg_right ?_ (hφ_nn x)
                have hlow := fracLap_rarefaction_lower hL_pos h2L.le hx.1 hx.2
                have heq_c : c0 / (L ^ (1 / 2 : ℝ) * t) =
                    1 / (denom32 * (3 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * t) := by
                  dsimp [c0]; ring
                rwa [heq_c]
              · simp [hφt_zero x hx]
      · refine integral_nonneg fun x => ?_
        by_cases hx : x ∈ Icc (t + L) (t + 2 * L)
        · exact mul_nonneg (fracLap_rarefaction_nonneg ht0 (by linarith [hx.1])) (hφ_nn x)
        · simp [hφt_zero x hx]
    have hdiff_up : |∫ x, (u t x - rarefaction (-1) 1 t x) * fractionalLaplacian (3 / 2) (φ t) x| ≤ g_diff t := by
      have hFLφ_int : Integrable (fractionalLaplacian (3 / 2) (φ t)) volume :=
        fracLap_integrable_of_compact_C2 (hφt_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) hφt_supp
      have hFLφ_L1 : ∫ x, |fractionalLaplacian (3 / 2) (φ t) x| = L ^ (-(3 / 2 : ℝ)) * C_FL := by
        have h1 : (fun x => |fractionalLaplacian (3 / 2) (φ t) x|) =
            fun x => L ^ (-(5 / 2 : ℝ)) * |fractionalLaplacian (3 / 2) ψBump ((x - t) / L)| := by
          ext x; rw [fracLap_comp_affine hL_pos, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL_pos _)]
        rw [h1, integral_const_mul]
        have h2 : ∫ x, |fractionalLaplacian (3 / 2) ψBump ((x - t) / L)| = L * C_FL := by
          have hsub : ∫ x, |fractionalLaplacian (3 / 2) ψBump ((x - t) / L)| =
              ∫ x, |fractionalLaplacian (3 / 2) ψBump (x / L)| :=
            integral_sub_right_eq_self (fun y => |fractionalLaplacian (3 / 2) ψBump (y / L)|) t
          rw [hsub, Measure.integral_comp_div (fun z => |fractionalLaplacian (3 / 2) ψBump z|) L,
            abs_of_pos hL_pos, smul_eq_mul]
        rw [h2, ← mul_assoc]; congr 1
        have hpow : L ^ (-(5 / 2 : ℝ)) * L = L ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add_one hL_pos.ne']; norm_num
        exact hpow
      have hcont_ut : Continuous (u t) :=
        hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨ht0, trivial⟩
      have hint_lhs : Integrable (fun x => |(u t x - rarefaction (-1) 1 t x) * fractionalLaplacian (3 / 2) (φ t) x|) volume := by
        refine (hFLφ_int.abs.const_mul (M * (1 + t) ^ (-(1 / 3 : ℝ)))).mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((hcont_ut.sub (continuous_rarefaction ht0)).aestronglyMeasurable.mul hFLφ_int.aestronglyMeasurable)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hpt t ht0 x) (abs_nonneg _)
      calc |∫ x, (u t x - rarefaction (-1) 1 t x) * fractionalLaplacian (3 / 2) (φ t) x|
          ≤ ∫ x, |(u t x - rarefaction (-1) 1 t x) * fractionalLaplacian (3 / 2) (φ t) x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, (M * (1 + t) ^ (-(1 / 3 : ℝ))) * |fractionalLaplacian (3 / 2) (φ t) x| :=
            integral_mono hint_lhs (hFLφ_int.abs.const_mul _) fun x => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hpt t ht0 x) (abs_nonneg _)
        _ = (M * (1 + t) ^ (-(1 / 3 : ℝ))) * (L ^ (-(3 / 2 : ℝ)) * C_FL) := by
            rw [integral_const_mul, hFLφ_L1]
        _ = g_diff t := by dsimp [g_diff]; ring
    have hnl_up : |(1 / 2) * ∫ x, (u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))| ≤ g_nl t := by
      have hψ't_int : Integrable (fun x => |(1 / L ^ 2) * deriv ψBump ((x - t) / L)|) volume :=
        (continuous_const.mul (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t + L) (b := t + 2 * L))
            fun x hx => by by_contra hnot; exact hx (by simp [hφ't_zero x hnot]))
      have hψ't_L1 : ∫ x, |(1 / L ^ 2) * deriv ψBump ((x - t) / L)| = L⁻¹ * C_d := by
        have h1 : (fun x => |(1 / L ^ 2) * deriv ψBump ((x - t) / L)|) =
            fun x => (1 / L ^ 2) * |deriv ψBump ((x - t) / L)| := by
          ext x; rw [abs_mul, abs_of_pos (by positivity)]
        rw [h1, integral_const_mul]
        have h2 : ∫ x, |deriv ψBump ((x - t) / L)| = L * C_d := by
          have hsub : ∫ x, |deriv ψBump ((x - t) / L)| = ∫ x, |deriv ψBump (x / L)| :=
            integral_sub_right_eq_self (fun y => |deriv ψBump (y / L)|) t
          rw [hsub, Measure.integral_comp_div (fun z => |deriv ψBump z|) L,
            abs_of_pos hL_pos, smul_eq_mul]
        rw [h2]; field_simp [hL_pos.ne']
      have hcont_ut : Continuous (u t) :=
        hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun z => ⟨ht0, trivial⟩
      have hsq_bd : ∀ x ∈ Icc (t + L) (t + 2 * L),
          (u t x - 1) ^ 2 ≤ M ^ 2 * (1 + t) ^ (-(2 / 3 : ℝ)) := by
        intro x hx
        have h1 : |u t x - 1| ≤ M * (1 + t) ^ (-(1 / 3 : ℝ)) := by
          have hR1 : rarefaction (-1) 1 t x = 1 := rarefaction_eq_one ht0 (by linarith [hx.1])
          have hptx := hpt t ht0 x
          rwa [hR1] at hptx
        rw [← sq_abs]
        calc |u t x - 1| ^ 2
            ≤ (M * (1 + t) ^ (-(1 / 3 : ℝ))) ^ 2 := by gcongr
          _ = M ^ 2 * (1 + t) ^ (-(2 / 3 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast ((1 + t) ^ (-(1 / 3 : ℝ))) 2,
                ← Real.rpow_mul (by linarith)]; norm_num
      have hint_lhs : Integrable (fun x => |(u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))|) volume := by
        refine (hψ't_int.const_mul (M ^ 2 * (1 + t) ^ (-(2 / 3 : ℝ)))).mono'
          (continuous_abs.comp_aestronglyMeasurable
            (((hcont_ut.sub continuous_const).pow 2).aestronglyMeasurable.mul
              (continuous_const.mul (ψBump_deriv_cont.comp ((continuous_id.sub continuous_const).div_const L))).aestronglyMeasurable)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ Icc (t + L) (t + 2 * L)
        · exact mul_le_mul_of_nonneg_right (hsq_bd x hx) (abs_nonneg _)
        · simp [hφ't_zero x hx]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2) * |∫ x, (u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))|
          ≤ (1 / 2) * ∫ x, |(u t x - 1) ^ 2 * ((1 / L ^ 2) * deriv ψBump ((x - t) / L))| := by
            gcongr; exact abs_integral_le_integral_abs
        _ ≤ (1 / 2) * ∫ x, (M ^ 2 * (1 + t) ^ (-(2 / 3 : ℝ))) * |(1 / L ^ 2) * deriv ψBump ((x - t) / L)| :=
            mul_le_mul_of_nonneg_left (integral_mono hint_lhs (hψ't_int.const_mul _) fun x => by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              by_cases hx : x ∈ Icc (t + L) (t + 2 * L)
              · exact mul_le_mul_of_nonneg_right (hsq_bd x hx) (abs_nonneg _)
              · simp [hφ't_zero x hx]) (by norm_num)
        _ = (1 / 2) * ((M ^ 2 * (1 + t) ^ (-(2 / 3 : ℝ))) * (L⁻¹ * C_d)) := by
            rw [integral_const_mul, hψ't_L1]
        _ = g_nl t := by dsimp [g_nl]; ring
    have heq := test_pairing_deriv_eq hu hpt hL_pos ht0
    have hdiff_l := (abs_le.mp hdiff_up).1
    have hnl_u := (abs_le.mp hnl_up).2
    dsimp only [I', φ] at *
    linarith
  have hlower_R_int1 : IntervalIntegrable lower_R volume ε (2 * L) := by
    refine (intervalIntegrable_const (c := 0)).congr fun t ht => ?_
    rw [uIoc_of_le hε_lt_2L.le] at ht
    simp [lower_R, not_lt.mpr ht.2]
  have hlower_R_int2 : IntervalIntegrable lower_R volume (2 * L) T := by
    have hcont : ContinuousOn (fun t : ℝ => c0 / (L ^ (1 / 2 : ℝ) * t)) (Icc (2 * L) T) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht => by
        have : 0 < t := by linarith [ht.1]
        positivity
    refine (hcont.intervalIntegrable_of_Icc h2L_lt_T.le).congr fun t ht => ?_
    rw [uIoc_of_le h2L_lt_T.le] at ht
    simp [lower_R, ht.1]
  have hlower_R_int : IntervalIntegrable lower_R volume ε T := hlower_R_int1.trans hlower_R_int2
  have hg_diff_int : IntervalIntegrable g_diff volume ε T :=
    (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1, hε_mem.1]))).intervalIntegrable_of_Icc hε_lt_T.le
  have hg_nl_int : IntervalIntegrable g_nl volume ε T :=
    (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1, hε_mem.1]))).intervalIntegrable_of_Icc hε_lt_T.le
  have hI'_int_iv : IntervalIntegrable I' volume ε T :=
    hI'_cont.intervalIntegrable_of_Icc hε_lt_T.le
  have hmono_int := intervalIntegral.integral_mono_on hε_lt_T.le hlower_R_int
    ((hI'_int_iv.neg.add hg_diff_int).add hg_nl_int) hpointwise_ineq
  rw [intervalIntegral.integral_add (hI'_int_iv.neg.add hg_diff_int) hg_nl_int,
    intervalIntegral.integral_add hI'_int_iv.neg hg_diff_int] at hmono_int
  have hneg_I' : ∫ x in ε..T, (-I') x = -(I T - I ε) := by
    change ∫ x in ε..T, -I' x = -(I T - I ε)
    rw [intervalIntegral.integral_neg, hFTC]
  rw [hneg_I'] at hmono_int
  have hL_half : L ^ (1 / 2 : ℝ) = T ^ (1 / 3 : ℝ) := by
    dsimp [L]; rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hL_three_halves : L ^ (-(3 / 2 : ℝ)) = T⁻¹ := by
    dsimp [L]; rw [← Real.rpow_mul hT_pos.le]; norm_num; exact Real.rpow_neg_one T
  have hLHS_val : ∫ t in ε..T, lower_R t = c0 * T ^ (-(1 / 3 : ℝ)) * Real.log (T ^ (1 / 3 : ℝ) / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hlower_R_int1 hlower_R_int2]
    have hzero1 : ∫ t in ε..(2 * L), lower_R t = 0 := by
      have hcongr : ∫ t in ε..(2 * L), lower_R t = ∫ _ in ε..(2 * L), (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
          rw [uIoc_of_le hε_lt_2L.le] at ht; simp [lower_R, not_lt.mpr ht.2])
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero1, zero_add]
    have hcongr2 : ∫ t in (2 * L)..T, lower_R t =
        ∫ t in (2 * L)..T, (c0 / L ^ (1 / 2 : ℝ)) * t⁻¹ :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
        rw [uIoc_of_le h2L_lt_T.le] at ht
        simp only [lower_R, if_pos ht.1]; ring)
    rw [hcongr2, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by positivity : 0 < 2 * L) hT_pos]
    have hratio : T / (2 * L) = T ^ (1 / 3 : ℝ) / 2 := by
      have hTL : T = L * T ^ (1 / 3 : ℝ) := by dsimp [L]; rw [← Real.rpow_add hT_pos]; norm_num
      conv_lhs => rw [hTL]
      field_simp [hL_pos.ne']
    rw [hratio, hL_half, div_eq_mul_inv, Real.rpow_neg hT_pos.le]
  have hIT_bd : |I T| ≤ M * T ^ (-(1 / 3 : ℝ)) := by
    have hφT_nn : ∀ x, 0 ≤ φ T x := fun x => mul_nonneg (by positivity) (ψBump_nonneg _)
    have hφT_zero : ∀ x, x ∉ Icc (T + L) (T + 2 * L) → φ T x = 0 := by
      intro x hx
      have hnot : (x - T) / L ∉ Icc (1 : ℝ) 2 := by
        intro hmem; apply hx
        have h1 : L ≤ x - T := by simpa [one_mul] using (le_div_iff₀ hL_pos).mp hmem.1
        have h2 : x - T ≤ 2 * L := (div_le_iff₀ hL_pos).mp hmem.2
        exact ⟨by linarith, by linarith⟩
      simp [φ, ψBump_zero hnot]
    have hφT_supp : HasCompactSupport (φ T) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := T + L) (b := T + 2 * L))
        fun x hx => by by_contra hnot; exact hx (hφT_zero x hnot)
    have hφT_cont : Continuous (φ T) :=
      continuous_const.mul (ψBump_smooth.continuous.comp ((continuous_id.sub continuous_const).div_const L))
    have hcont_uT : Continuous (u T) :=
      hu.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun z => ⟨hT_pos, trivial⟩
    calc |I T| ≤ ∫ x, |(u T x - 1) * φ T x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, (M * (1 + T) ^ (-(1 / 3 : ℝ))) * φ T x := by
          refine integral_mono
            (((hcont_uT.sub continuous_const).mul hφT_cont).abs.integrable_of_hasCompactSupport
              hφT_supp.mul_left.abs)
            ((hφT_cont.integrable_of_hasCompactSupport hφT_supp).const_mul _) fun x => ?_
          by_cases hx : x ∈ Icc (T + L) (T + 2 * L)
          · rw [abs_mul, abs_of_nonneg (hφT_nn x)]
            refine mul_le_mul_of_nonneg_right ?_ (hφT_nn x)
            have hR1 : rarefaction (-1) 1 T x = 1 := rarefaction_eq_one hT_pos (by linarith [hx.1])
            have hptx := hpt T hT_pos x
            rwa [hR1] at hptx
          · simp [hφT_zero x hx]
      _ = M * (1 + T) ^ (-(1 / 3 : ℝ)) := by rw [integral_const_mul, hφ_int1 T, mul_one]
      _ ≤ M * T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by norm_num)) hM_nn
  have hIε_bd : |I ε| ≤ 3 * T ^ (-(1 / 3 : ℝ)) := by
    have hexp_le : Real.exp (-2 * L) ≤ T ^ (-(1 / 3 : ℝ)) := by
      have h1 : T ^ (1 / 3 : ℝ) ≤ 2 * L := by
        have hTL : L = T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by
          dsimp [L]; rw [← Real.rpow_add hT_pos]; norm_num
        nlinarith [hT_pow13]
      have h3 : T ^ (1 / 3 : ℝ) ≤ Real.exp (2 * L) := le_trans h1 (by linarith [Real.add_one_le_exp (2 * L)])
      rw [Real.rpow_neg hT_pos.le, show (-2 * L : ℝ) = -(2 * L) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos _) h3
    dsimp only [I, φ] at *; linarith
  have hdiff_int_bd : ∫ t in ε..T, g_diff t ≤ (3 / 2 : ℝ) * M * C_FL * T ^ (-(1 / 3 : ℝ)) := by
    have hC_FL_nn : 0 ≤ C_FL := integral_nonneg fun _ => abs_nonneg _
    have h1 : ∫ t in ε..T, g_diff t = M * C_FL * T⁻¹ * ∫ t in ε..T, (1 + t) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [g_diff]; rw [hL_three_halves, intervalIntegral.integral_const_mul]
    rw [h1]
    have hpow_bd : ∫ t in ε..T, (1 + t) ^ (-(1 / 3 : ℝ)) ≤ (3 / 2 : ℝ) * T ^ (2 / 3 : ℝ) := by
      have hle1 : ∫ t in ε..T, (1 + t) ^ (-(1 / 3 : ℝ)) ≤ ∫ t in ε..T, t ^ (-(1 / 3 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hε_lt_T.le ?_ ?_ fun t ht => ?_
        · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
            fun t ht => Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1, hε_mem.1])).intervalIntegrable_of_Icc hε_lt_T.le
        · exact (ContinuousOn.rpow_const continuousOn_id
            fun t ht => Or.inl (show t ≠ 0 by linarith [ht.1, hε_mem.1])).intervalIntegrable_of_Icc hε_lt_T.le
        · exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1, hε_mem.1]) (by linarith) (by norm_num)
      have hcomp : ∫ t in ε..T, t ^ (-(1 / 3 : ℝ)) = (T ^ (2 / 3 : ℝ) - ε ^ (2 / 3 : ℝ)) / (2 / 3 : ℝ) := by
        rw [integral_rpow (Or.inl (by norm_num))]; norm_num
      have hε_nn : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε_mem.1.le _
      rw [hcomp] at hle1; linarith
    calc M * C_FL * T⁻¹ * ∫ t in ε..T, (1 + t) ^ (-(1 / 3 : ℝ))
        ≤ M * C_FL * T⁻¹ * ((3 / 2 : ℝ) * T ^ (2 / 3 : ℝ)) := by gcongr
      _ = (3 / 2 : ℝ) * M * C_FL * (T⁻¹ * T ^ (2 / 3 : ℝ)) := by ring
      _ = (3 / 2 : ℝ) * M * C_FL * T ^ (-(1 / 3 : ℝ)) := by
          congr 1; rw [← Real.rpow_neg_one T, ← Real.rpow_add hT_pos]; norm_num
  have hnl_int_bd : ∫ t in ε..T, g_nl t ≤ (3 / 2 : ℝ) * M ^ 2 * C_d * T ^ (-(1 / 3 : ℝ)) := by
    have hC_d_nn : 0 ≤ C_d := integral_nonneg fun _ => abs_nonneg _
    have h1 : ∫ t in ε..T, g_nl t = (1 / 2) * M ^ 2 * C_d * L⁻¹ * ∫ t in ε..T, (1 + t) ^ (-(2 / 3 : ℝ)) := by
      dsimp only [g_nl]; rw [intervalIntegral.integral_const_mul]
    rw [h1]
    have hpow_bd : ∫ t in ε..T, (1 + t) ^ (-(2 / 3 : ℝ)) ≤ 3 * T ^ (1 / 3 : ℝ) := by
      have hle1 : ∫ t in ε..T, (1 + t) ^ (-(2 / 3 : ℝ)) ≤ ∫ t in ε..T, t ^ (-(2 / 3 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hε_lt_T.le ?_ ?_ fun t ht => ?_
        · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
            fun t ht => Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1, hε_mem.1])).intervalIntegrable_of_Icc hε_lt_T.le
        · exact (ContinuousOn.rpow_const continuousOn_id
            fun t ht => Or.inl (show t ≠ 0 by linarith [ht.1, hε_mem.1])).intervalIntegrable_of_Icc hε_lt_T.le
        · exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1, hε_mem.1]) (by linarith) (by norm_num)
      have hcomp : ∫ t in ε..T, t ^ (-(2 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ) - ε ^ (1 / 3 : ℝ)) / (1 / 3 : ℝ) := by
        rw [integral_rpow (Or.inl (by norm_num))]; norm_num
      have hε_nn : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε_mem.1.le _
      rw [hcomp] at hle1; linarith
    calc (1 / 2) * M ^ 2 * C_d * L⁻¹ * ∫ t in ε..T, (1 + t) ^ (-(2 / 3 : ℝ))
        ≤ (1 / 2) * M ^ 2 * C_d * L⁻¹ * (3 * T ^ (1 / 3 : ℝ)) := by gcongr
      _ = (3 / 2 : ℝ) * M ^ 2 * C_d * (L⁻¹ * T ^ (1 / 3 : ℝ)) := by ring
      _ = (3 / 2 : ℝ) * M ^ 2 * C_d * T ^ (-(1 / 3 : ℝ)) := by
          congr 1; dsimp [L]; rw [← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos]; norm_num
  have hcomb : c0 * T ^ (-(1 / 3 : ℝ)) * Real.log (T ^ (1 / 3 : ℝ) / 2) ≤ B_const * T ^ (-(1 / 3 : ℝ)) := by
    rw [hLHS_val] at hmono_int
    have hIT_l := (abs_le.mp hIT_bd).1
    have hIε_u := (abs_le.mp hIε_bd).2
    dsimp [B_const]; linarith
  have hlog_le : c0 * Real.log (T ^ (1 / 3 : ℝ) / 2) ≤ B_const :=
    le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hT_pos _)
  have hT_big : 8 * Real.exp (3 * (|B_const| + 1) / c0) ≤ T := le_max_right _ _
  have hT13_big : 2 * Real.exp ((|B_const| + 1) / c0) ≤ T ^ (1 / 3 : ℝ) := by
    have hrew : 2 * Real.exp ((|B_const| + 1) / c0) = (8 * Real.exp (3 * (|B_const| + 1) / c0)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h8]; congr 2; ring
    rw [hrew]; exact Real.rpow_le_rpow (by positivity) hT_big (by norm_num)
  have hlog_big : (|B_const| + 1) / c0 ≤ Real.log (T ^ (1 / 3 : ℝ) / 2) := by
    rw [← Real.log_exp ((|B_const| + 1) / c0)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hmul_big : |B_const| + 1 ≤ c0 * Real.log (T ^ (1 / 3 : ℝ) / 2) := by
    have := mul_le_mul_of_nonneg_left hlog_big hc0_pos.le
    rwa [mul_div_cancel₀ _ hc0_pos.ne'] at this
  linarith [le_abs_self B_const]

end

end PartContra

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_42125.main) := by
  intro hmain
  obtain ⟨u, hu⟩ := PartGlobal.exists_global_burgers_solution
  exact PartContra.contradiction_of_solution u hu hmain
