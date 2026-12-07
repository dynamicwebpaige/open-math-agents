-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2308_16794_R1

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace OMA.Proof_arxiv_2308_16794_R1_H1

open OMA.S_arxiv_2308_16794

/-! ### Section 1: Stereographic Coordinates and Basic Helpers -/

private noncomputable def U (s x : ℝ) : ℝ :=
  bubble s 1 0 1 x

private lemma U_eq (s x : ℝ) :
    U s x = (1 + x ^ 2) ^ (-(1 - 2 * s) / 2) := by
  simp [U, bubble]

private lemma U_pos (s x : ℝ) : 0 < U s x := by
  rw [U_eq]
  exact rpow_pos_of_pos (by positivity) _

private lemma U_le_one {s : ℝ} (hs1 : s < 1 / 2) (x : ℝ) : U s x ≤ 1 := by
  rw [U_eq]
  have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  have hexp : -(1 - 2 * s) / 2 ≤ 0 := by linarith
  exact rpow_le_one_of_one_le_of_nonpos h1 hexp

private lemma U_neg (s x : ℝ) : U s (-x) = U s x := by
  simp [U_eq]

private lemma U_continuous (s : ℝ) : Continuous (U s) := by
  have h : U s = fun x => (1 + x ^ 2) ^ (-(1 - 2 * s) / 2) := funext (U_eq s)
  rw [h]
  exact (continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun x => Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')

private lemma self_div_rpow_eq {x a : ℝ} (hx : 0 < x) :
    x / x ^ a = x ^ (1 - a) := by
  rw [div_eq_mul_inv, ← rpow_neg hx.le]
  conv_lhs => arg 1; rw [← rpow_one x]
  rw [← rpow_add hx]
  ring_nf

private noncomputable def push (s : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (2 * Real.arctan x) * U s x

private noncomputable def g2 (θ : ℝ) : ℝ :=
  Real.sin (2 * θ)

private noncomputable def phi2 (s : ℝ) : ℝ → ℝ :=
  push s g2

private lemma cos_half_pos {t : ℝ} (ht : t ∈ Ioo (-π) π) : 0 < Real.cos (t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma one_add_tan_half_sq {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    1 + Real.tan (t / 2) ^ 2 = (Real.cos (t / 2) ^ 2)⁻¹ := by
  have hc : Real.cos (t / 2) ≠ 0 := (cos_half_pos ht).ne'
  rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc),
    Real.cos_sq_add_sin_sq, one_div]

private lemma U_tan_half (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    U s (Real.tan (t / 2)) = (Real.cos (t / 2)) ^ (1 - 2 * s) := by
  have hc : 0 < Real.cos (t / 2) := cos_half_pos ht
  rw [U_eq, one_add_tan_half_sq ht, inv_eq_one_div, one_div, ← Real.rpow_natCast,
    ← Real.rpow_neg hc.le, ← Real.rpow_mul hc.le]
  congr 1
  ring

private lemma two_arctan_tan_half {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    2 * Real.arctan (Real.tan (t / 2)) = t := by
  rw [Real.arctan_tan (by linarith [ht.1]) (by linarith [ht.2])]
  ring

private lemma push_tan_half (s : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    push s g (Real.tan (t / 2)) = g t * (Real.cos (t / 2)) ^ (1 - 2 * s) := by
  rw [push, two_arctan_tan_half ht, U_tan_half s ht]

private lemma tan_half_sub_tan_half {θ ψ : ℝ}
    (hθ : θ ∈ Ioo (-π) π) (hψ : ψ ∈ Ioo (-π) π) :
    Real.tan (θ / 2) - Real.tan (ψ / 2) =
      Real.sin ((θ - ψ) / 2) / (Real.cos (θ / 2) * Real.cos (ψ / 2)) := by
  have hc1 : Real.cos (θ / 2) ≠ 0 := (cos_half_pos hθ).ne'
  have hc2 : Real.cos (ψ / 2) ≠ 0 := (cos_half_pos hψ).ne'
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ hc1 hc2]
  have hsub : (θ - ψ) / 2 = θ / 2 - ψ / 2 := by ring
  rw [hsub, Real.sin_sub]

private lemma abs_tan_half_sub {θ ψ : ℝ}
    (hθ : θ ∈ Ioo (-π) π) (hψ : ψ ∈ Ioo (-π) π) :
    |Real.tan (θ / 2) - Real.tan (ψ / 2)| =
      |Real.sin ((θ - ψ) / 2)| / (Real.cos (θ / 2) * Real.cos (ψ / 2)) := by
  rw [tan_half_sub_tan_half hθ hψ, abs_div,
    abs_of_pos (mul_pos (cos_half_pos hθ) (cos_half_pos hψ))]

private lemma stereographic_image :
    (fun t => Real.tan (t / 2)) '' Ioo (-π) π = univ := by
  ext x
  simp only [mem_image, mem_Ioo, mem_univ, iff_true]
  refine ⟨2 * Real.arctan x, ⟨?_, ?_⟩, ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan x]
  · linarith [Real.arctan_lt_pi_div_two x]
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan]

private lemma stereographic_injOn :
    InjOn (fun t => Real.tan (t / 2)) (Ioo (-π) π) := by
  intro a ha b hb hab
  have h := congrArg (fun x => 2 * Real.arctan x) hab
  rwa [two_arctan_tan_half ha, two_arctan_tan_half hb] at h

private lemma stereographic_hasDerivWithinAt {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivWithinAt (fun u => Real.tan (u / 2)) (1 / (2 * Real.cos (t / 2) ^ 2)) (Ioo (-π) π) t := by
  have hc : Real.cos (t / 2) ≠ 0 := (cos_half_pos ht).ne'
  have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt Real.tan (1 / Real.cos (t / 2) ^ 2) (t / 2) := Real.hasDerivAt_tan hc
  have h3 := h2.comp t h1
  have heq : 1 / Real.cos (t / 2) ^ 2 * (1 / 2) = 1 / (2 * Real.cos (t / 2) ^ 2) := by ring
  rw [heq] at h3
  exact h3.hasDerivWithinAt

private lemma integral_stereographic (F : ℝ → ℝ) :
    ∫ x : ℝ, F x = ∫ t in (-π)..π, (1 / (2 * Real.cos (t / 2) ^ 2)) * F (Real.tan (t / 2)) := by
  have h1 : ∫ x : ℝ, F x = ∫ x in (fun t => Real.tan (t / 2)) '' Ioo (-π) π, F x := by
    rw [stereographic_image, Measure.restrict_univ]
  rw [h1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => stereographic_hasDerivWithinAt ht) stereographic_injOn F]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
  simp [smul_eq_mul]

private lemma integrable_stereographic_iff (F : ℝ → ℝ) :
    Integrable F volume ↔
      IntegrableOn (fun t => (1 / (2 * Real.cos (t / 2) ^ 2)) * F (Real.tan (t / 2)))
        (Ioo (-π) π) volume := by
  have h1 : Integrable F volume ↔ IntegrableOn F ((fun t => Real.tan (t / 2)) '' Ioo (-π) π) := by
    rw [stereographic_image, integrableOn_univ]
  rw [h1, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => stereographic_hasDerivWithinAt ht) stereographic_injOn F]
  refine integrableOn_congr_fun (fun t _ => ?_) measurableSet_Ioo
  simp [smul_eq_mul]

/-! ### Section 2: The Inversion Zero Integral and Exact Fractional Yamabe Equation -/

private noncomputable def hInv (s t : ℝ) : ℝ :=
  (|t| ^ (2 * s - 1) - 1) / |1 - t| ^ (1 + 2 * s)

private lemma rpow_sub_one_bound {α : ℝ} (hα0 : α < 0)
    {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    |t ^ α - 1| ≤ (-α) * (1 / 2 : ℝ) ^ (α - 1) * |t - 1| := by
  have hdiff : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun u : ℝ => u ^ α) (α * x ^ (α - 1)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hx0)
  have hbound : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ‖α * x ^ (α - 1)‖ ≤ (-α) * (1 / 2 : ℝ) ^ (α - 1) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg hα0, abs_of_pos (rpow_pos_of_pos hxpos _)]
    have hle : x ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
      rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hdiff x hx).hasDerivWithinAt) hbound (convex_Icc _ _)
    (show (1 : ℝ) ∈ Icc (1 / 2) (3 / 2) by constructor <;> norm_num) ⟨ht1, ht2⟩
  simpa [Real.norm_eq_abs, Real.one_rpow] using hmvt

private lemma integrableOn_neg_Ioi {f : ℝ → ℝ} {a : ℝ} (hf : IntegrableOn f (Ioi a) volume) :
    IntegrableOn (fun t : ℝ => f (-t)) (Iio (-a)) volume := by
  have hcomp := hf.comp_neg
  have hset : -Ioi a = Iio (-a) := by
    ext t; simp only [Set.mem_neg, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  rwa [hset] at hcomp

private lemma integrableOn_neg_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f (Ioo a b) volume) :
    IntegrableOn (fun t : ℝ => f (-t)) (Ioo (-b) (-a)) volume := by
  have hcomp := hf.comp_neg
  have hset : -Ioo a b = Ioo (-b) (-a) := by
    ext t; simp only [Set.mem_neg, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [hset] at hcomp

private lemma integrableOn_shift_sub_right {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ)
    (hf : IntegrableOn f ((fun t => t - c) '' s) volume) :
    IntegrableOn (fun t : ℝ => f (t - c)) s volume := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs
    (f := fun t : ℝ => t - c) (f' := fun _ => 1)
    (fun t _ => ((hasDerivAt_id t).sub_const c).hasDerivWithinAt)
    (fun _ _ _ _ hEq => by linarith) f).mp hf
  simpa [smul_eq_mul] using h

private lemma integrable_hInv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    Integrable (hInv s) volume := by
  have hmeas : AEStronglyMeasurable (hInv s) volume := by
    unfold hInv
    exact (by measurability : Measurable (fun t : ℝ => (|t| ^ (2 * s - 1) - 1) /
      |1 - t| ^ (1 + 2 * s))).aestronglyMeasurable
  have h1 : IntegrableOn (hInv s) (Iic (-1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (-t) ^ (-(1 + 2 * s))) (Iic (-1 : ℝ)) volume := by
      have hi : IntegrableOn (fun u : ℝ => u ^ (-(1 + 2 * s))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
      exact (integrableOn_neg_Ioi hi).congr_set_ae Iio_ae_eq_Iic.symm
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have htneg : t ≤ -1 := ht
    have habst : 1 ≤ |t| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hnum : |(|t| ^ (2 * s - 1) - 1)| ≤ 1 := by
      have hpos : 0 < |t| ^ (2 * s - 1) := rpow_pos_of_pos (by linarith) _
      have hle : |t| ^ (2 * s - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos habst (by linarith)
      rw [abs_le]
      constructor <;> linarith
    have hden : (-t) ^ (1 + 2 * s) ≤ |1 - t| ^ (1 + 2 * s) := by
      apply rpow_le_rpow (by linarith) _ (by linarith)
      rw [abs_of_pos (by linarith)]
      linarith
    have hdpos : 0 < (-t) ^ (1 + 2 * s) := rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, hInv, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
      rpow_neg (by linarith), ← one_div]
    calc |(|t| ^ (2 * s - 1) - 1)| / |1 - t| ^ (1 + 2 * s)
        ≤ 1 / |1 - t| ^ (1 + 2 * s) := div_le_div_of_nonneg_right hnum (rpow_nonneg (abs_nonneg _) _)
      _ ≤ 1 / (-t) ^ (1 + 2 * s) := one_div_le_one_div_of_le hdpos hden
  have h2 : IntegrableOn (hInv s) (Icc (-1 : ℝ) (1 / 2)) volume := by
    have hpow : IntegrableOn (fun t : ℝ => |t| ^ (2 * s - 1)) (Icc (-1 : ℝ) (1 / 2)) volume := by
      have hneg : IntegrableOn (fun t : ℝ => (-t) ^ (2 * s - 1)) (Ioc (-1 : ℝ) 0) volume := by
        have hpos_int : IntervalIntegrable (fun u : ℝ => u ^ (2 * s - 1)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hpos_int
        have hioo : IntegrableOn (fun u : ℝ => u ^ (2 * s - 1)) (Ioo 0 1) volume :=
          hpos_int.mono_set Ioo_subset_Ioc_self
        have hcomp := integrableOn_neg_Ioo hioo
        rw [neg_zero] at hcomp
        exact hcomp.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hpos : IntegrableOn (fun t : ℝ => t ^ (2 * s - 1)) (Ioc 0 (1 / 2 : ℝ)) volume := by
        have hpos_int : IntervalIntegrable (fun u : ℝ => u ^ (2 * s - 1)) volume 0 (1 / 2) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hpos_int
      have hleft : IntegrableOn (fun t : ℝ => |t| ^ (2 * s - 1)) (Ioc (-1 : ℝ) 0) volume := by
        refine hneg.congr_fun (fun t ht => ?_) measurableSet_Ioc
        rw [abs_of_nonpos ht.2]
      have hright : IntegrableOn (fun t : ℝ => |t| ^ (2 * s - 1)) (Ioc 0 (1 / 2 : ℝ)) volume := by
        refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioc
        rw [abs_of_pos ht.1]
      have hunion : IntegrableOn (fun t : ℝ => |t| ^ (2 * s - 1)) (Ioc (-1 : ℝ) (1 / 2)) volume := by
        rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact hleft.union hright
      exact hunion.congr_set_ae Ioc_ae_eq_Icc.symm
    have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ (1 + 2 * s) * (|t| ^ (2 * s - 1) + 1))
        (Icc (-1 : ℝ) (1 / 2)) volume :=
      (hpow.add (integrableOn_const (C := (1 : ℝ)) (hs := by simp))).const_mul _
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h1t : (1 / 2 : ℝ) ≤ |1 - t| := by
      rw [abs_of_pos (by linarith [ht.2])]
      linarith [ht.2]
    have hden : (1 / 2 : ℝ) ^ (1 + 2 * s) ≤ |1 - t| ^ (1 + 2 * s) :=
      rpow_le_rpow (by norm_num) h1t (by linarith)
    have hnum : |(|t| ^ (2 * s - 1) - 1)| ≤ |t| ^ (2 * s - 1) + 1 := by
      have := abs_sub (|t| ^ (2 * s - 1)) (1 : ℝ)
      rwa [abs_of_nonneg (rpow_nonneg (abs_nonneg t) _), abs_one] at this
    rw [Real.norm_eq_abs, hInv, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    have hposd : 0 < (1 / 2 : ℝ) ^ (1 + 2 * s) := by positivity
    calc |(|t| ^ (2 * s - 1) - 1)| / |1 - t| ^ (1 + 2 * s)
        ≤ (|t| ^ (2 * s - 1) + 1) / |1 - t| ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right hnum (rpow_nonneg (abs_nonneg _) _)
      _ ≤ (|t| ^ (2 * s - 1) + 1) / (1 / 2 : ℝ) ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_left (by positivity) hposd hden
      _ = (2 : ℝ) ^ (1 + 2 * s) * (|t| ^ (2 * s - 1) + 1) := by
          rw [one_div, inv_rpow (by norm_num), div_inv_eq_mul, mul_comm]
  have h3 : IntegrableOn (hInv s) (Icc (1 / 2 : ℝ) (3 / 2)) volume := by
    let C : ℝ := -(2 * s - 1) * (1 / 2 : ℝ) ^ (2 * s - 2)
    have hpow : IntegrableOn (fun t : ℝ => |t - 1| ^ (-2 * s)) (Icc (1 / 2 : ℝ) (3 / 2)) volume := by
      have hi : IntervalIntegrable (fun u : ℝ => u ^ (-2 * s)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hleft : IntegrableOn (fun t : ℝ => (1 - t) ^ (-2 * s)) (Ioc (1 / 2 : ℝ) 1) volume := by
        have hc : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-2 * s)) volume (1 / 2) 1 := by
          have h1 := hi.comp_sub_left (1 : ℝ)
          norm_num at h1
          simpa [neg_mul] using h1.symm
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hc
      have hright : IntegrableOn (fun t : ℝ => (t - 1) ^ (-2 * s)) (Ioc (1 : ℝ) (3 / 2)) volume := by
        have hc : IntervalIntegrable (fun t : ℝ => (t - 1) ^ (-2 * s)) volume 1 (3 / 2) := by
          have h1 := hi.comp_sub_right (1 : ℝ)
          norm_num at h1
          simpa [neg_mul] using h1
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hc
      have hl : IntegrableOn (fun t : ℝ => |t - 1| ^ (-2 * s)) (Ioc (1 / 2 : ℝ) 1) volume := by
        refine hleft.congr_fun (fun t ht => ?_) measurableSet_Ioc
        rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]
      have hr : IntegrableOn (fun t : ℝ => |t - 1| ^ (-2 * s)) (Ioc (1 : ℝ) (3 / 2)) volume := by
        refine hright.congr_fun (fun t ht => ?_) measurableSet_Ioc
        rw [abs_of_pos (by linarith [ht.1])]
      have hunion : IntegrableOn (fun t : ℝ => |t - 1| ^ (-2 * s)) (Ioc (1 / 2 : ℝ) (3 / 2)) volume := by
        rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3 / 2)]
        exact hl.union hr
      exact hunion.congr_set_ae Ioc_ae_eq_Icc.symm
    refine (hpow.const_mul C).mono' hmeas.restrict ?_
    have hne : ∀ᵐ t ∂(volume.restrict (Icc (1 / 2 : ℝ) (3 / 2))), t ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht _
      exact ht
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with t ht ht1
    have hbm := rpow_sub_one_bound (α := 2 * s - 1) (by linarith) ht.1 ht.2
    have hCeq : -(2 * s - 1) * (1 / 2 : ℝ) ^ (2 * s - 1 - 1) = C := by
      simp only [C]; ring_nf
    rw [hCeq] at hbm
    have htpos : 0 < t := by linarith [ht.1]
    have h1t : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht1)
    rw [Real.norm_eq_abs, hInv, abs_div, abs_of_pos htpos, abs_sub_comm 1 t,
      abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    calc |t ^ (2 * s - 1) - 1| / |t - 1| ^ (1 + 2 * s)
        ≤ (C * |t - 1|) / |t - 1| ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right hbm (rpow_nonneg (abs_nonneg _) _)
      _ = C * |t - 1| ^ (-2 * s) := by
          rw [mul_div_assoc, self_div_rpow_eq h1t]
          congr 2; ring
  have h4 : IntegrableOn (hInv s) (Ici (3 / 2 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (t - 1) ^ (-(1 + 2 * s))) (Ici (3 / 2 : ℝ)) volume := by
      have hi : IntegrableOn (fun u : ℝ => u ^ (-(1 + 2 * s))) (Ioi (1 / 2 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
      have himg : (fun t : ℝ => t - 1) '' Ioi (3 / 2 : ℝ) = Ioi (1 / 2 : ℝ) := by
        ext u; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨t, ht, h⟩ => by linarith, fun hu => ⟨u + 1, by linarith, by ring⟩⟩
      have hioi := integrableOn_shift_sub_right measurableSet_Ioi (1 : ℝ) (himg.symm ▸ hi)
      exact hioi.congr_set_ae Ioi_ae_eq_Ici.symm
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have htge : 3 / 2 ≤ t := ht
    have habst : 1 ≤ |t| := by rw [abs_of_pos (by linarith)]; linarith
    have hnum : |(|t| ^ (2 * s - 1) - 1)| ≤ 1 := by
      have hpos : 0 < |t| ^ (2 * s - 1) := rpow_pos_of_pos (by linarith) _
      have hle : |t| ^ (2 * s - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos habst (by linarith)
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, hInv, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
      abs_of_neg (by linarith : 1 - t < 0), neg_sub, rpow_neg (by linarith), ← one_div]
    exact div_le_div_of_nonneg_right hnum (rpow_nonneg (by linarith) _)
  have huniv : (Iic (-1 : ℝ)) ∪ (Icc (-1 : ℝ) (1 / 2)) ∪ (Icc (1 / 2 : ℝ) (3 / 2)) ∪ (Ici (3 / 2 : ℝ)) = univ := by
    ext t
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases hA : t ≤ -1
    · left; left; left; exact hA
    · by_cases hB : t ≤ 1 / 2
      · left; left; right; exact ⟨by linarith, hB⟩
      · by_cases hC : t ≤ 3 / 2
        · left; right; exact ⟨by linarith, hC⟩
        · right; linarith
  rw [← integrableOn_univ, ← huniv]
  exact ((h1.union h2).union h3).union h4

private lemma hInv_inv_identity {s w : ℝ} (hw : w ≠ 0) :
    w ^ (-2 : ℤ) * hInv s w⁻¹ = -hInv s w := by
  have habsw : 0 < |w| := abs_pos.mpr hw
  rw [zpow_neg, zpow_two, hInv, hInv]
  have h1 : |w⁻¹| ^ (2 * s - 1) = |w| ^ (1 - 2 * s) := by
    rw [abs_inv, inv_rpow habsw.le, ← rpow_neg habsw.le]
    congr 1; ring
  have h2 : |1 - w⁻¹| = |w - 1| / |w| := by
    have : 1 - w⁻¹ = (w - 1) / w := by field_simp
    rw [this, abs_div]
  have h3 : |1 - w⁻¹| ^ (1 + 2 * s) = |1 - w| ^ (1 + 2 * s) / |w| ^ (1 + 2 * s) := by
    rw [h2, div_rpow (abs_nonneg _) habsw.le, abs_sub_comm w 1]
  rw [h1, h3]
  have hwsq : (w * w)⁻¹ = |w| ^ (-2 : ℝ) := by
    rw [← sq, ← sq_abs, ← rpow_natCast, ← rpow_neg habsw.le]
    norm_num
  rw [hwsq, div_div_eq_mul_div, ← mul_div_assoc, mul_comm (|w| ^ (-2 : ℝ)),
    mul_assoc, ← rpow_add habsw, show (1 + 2 * s) + (-2 : ℝ) = 2 * s - 1 by ring]
  have hmul : (|w| ^ (1 - 2 * s) - 1) * |w| ^ (2 * s - 1) = -(|w| ^ (2 * s - 1) - 1) := by
    rw [sub_mul, ← rpow_add habsw, show (1 - 2 * s) + (2 * s - 1) = 0 by ring, rpow_zero, one_mul]
    ring
  rw [hmul, neg_div]

private lemma integral_hInv_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∫ t : ℝ, hInv s t = 0 := by
  have hint := integrable_hInv hs0 hs1
  have hpos : ∫ t in Ioi (0 : ℝ), hInv s t = 0 := by
    have himg : (fun w : ℝ => w⁻¹) '' Ioi 0 = Ioi 0 := by
      ext t; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ inv_pos.mpr hw, fun ht => ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩
    have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(w ^ 2)⁻¹) (Ioi 0) w :=
      fun w hw => (hasDerivAt_inv (ne_of_gt hw)).hasDerivWithinAt
    have hinj : InjOn (fun w : ℝ => w⁻¹) (Ioi 0) := fun a _ b _ h => inv_injective h
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj (hInv s)
    rw [himg] at hch
    have hneg : ∫ w in Ioi (0 : ℝ), |-(w ^ 2)⁻¹| • hInv s w⁻¹ = -∫ w in Ioi (0 : ℝ), hInv s w := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
      have hw0 : w ≠ 0 := ne_of_gt hw
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hw0)), smul_eq_mul]
      simpa [zpow_neg, zpow_two, sq] using hInv_inv_identity (s := s) hw0
    linarith
  have hneg : ∫ t in Iio (0 : ℝ), hInv s t = 0 := by
    have himg : (fun w : ℝ => w⁻¹) '' Iio 0 = Iio 0 := by
      ext t; simp only [mem_image, mem_Iio]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ inv_lt_zero.mpr hw, fun ht => ⟨t⁻¹, inv_lt_zero.mpr ht, inv_inv t⟩⟩
    have hderiv : ∀ w ∈ Iio (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(w ^ 2)⁻¹) (Iio 0) w :=
      fun w hw => (hasDerivAt_inv (ne_of_lt hw)).hasDerivWithinAt
    have hinj : InjOn (fun w : ℝ => w⁻¹) (Iio 0) := fun a _ b _ h => inv_injective h
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hderiv hinj (hInv s)
    rw [himg] at hch
    have hneg' : ∫ w in Iio (0 : ℝ), |-(w ^ 2)⁻¹| • hInv s w⁻¹ = -∫ w in Iio (0 : ℝ), hInv s w := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Iio (fun w hw => ?_)
      have hw0 : w ≠ 0 := ne_of_lt hw
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hw0)), smul_eq_mul]
      simpa [zpow_neg, zpow_two, sq] using hInv_inv_identity (s := s) hw0
    linarith
  have hsplit : ∫ t : ℝ, hInv s t = (∫ t in Iio (0 : ℝ), hInv s t) + ∫ t in Ioi (0 : ℝ), hInv s t := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
      ext t
      simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact ⟨fun _ => h.ne, fun _ => Or.inl h⟩
      · simp
      · exact ⟨fun _ => h.ne', fun _ => Or.inr h⟩
    have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
      rw [hcompl]
      exact ae_eq_univ.mpr (by simp [measure_singleton])
    have h1 : ∫ t : ℝ, hInv s t = ∫ t in (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ), hInv s t := by
      rw [setIntegral_congr_set hae, Measure.restrict_univ]
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2))
    rw [h1, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  rw [hsplit, hneg, hpos, add_zero]

private noncomputable def M0 (s : ℝ) : ℝ :=
  2 * ∫ t : ℝ, (1 - U s t) / |t| ^ (1 + 2 * s)

private lemma integrable_one_sub_U_div {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    Integrable (fun t : ℝ => (1 - U s t) / |t| ^ (1 + 2 * s)) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 - U s t) / |t| ^ (1 + 2 * s)) volume := by
    have hU : Measurable (U s) := (U_continuous s).measurable
    exact (by measurability : Measurable (fun t : ℝ => (1 - U s t) /
      |t| ^ (1 + 2 * s))).aestronglyMeasurable
  have hnear : IntegrableOn (fun t : ℝ => (1 - U s t) / |t| ^ (1 + 2 * s)) (Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ (1 - U s t) / |t| ^ (1 + 2 * s) :=
      div_nonneg (sub_nonneg.mpr (U_le_one hs1 t)) (rpow_nonneg (abs_nonneg t) _)
    rw [abs_of_nonneg hnonneg]
    by_cases ht0 : t = 0
    · simp [ht0, U_eq]
    · have habst : 0 < |t| := abs_pos.mpr ht0
      have hle1 : |t| ≤ 1 := abs_le.mpr ht
      have hbernoulli : 1 - U s t ≤ t ^ 2 := by
        rw [U_eq]
        have h1 : (1 + t ^ 2) ^ (-(1 - 2 * s) / 2) ≥ (1 + t ^ 2) ^ (-1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
        rw [rpow_neg_one] at h1
        have h2 : 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) := by field_simp; ring
        have h3 : t ^ 2 / (1 + t ^ 2) ≤ t ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      calc (1 - U s t) / |t| ^ (1 + 2 * s)
          ≤ |t| ^ 2 / |t| ^ (1 + 2 * s) := by
            rw [sq_abs]
            exact div_le_div_of_nonneg_right hbernoulli (rpow_nonneg habst.le _)
        _ = |t| ^ (1 - 2 * s) := by
            rw [← rpow_natCast, ← rpow_sub habst]
            congr 1; norm_num; ring
        _ ≤ 1 := rpow_le_one habst.le hle1 (by linarith)
  have hpos : IntegrableOn (fun t : ℝ => (1 - U s t) / |t| ^ (1 + 2 * s)) (Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-(1 + 2 * s))) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (U_le_one hs1 t))
      (rpow_nonneg (abs_nonneg t) _)), abs_of_pos htpos, rpow_neg htpos.le, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [U_pos s t]) (rpow_nonneg htpos.le _)
  have hneg : IntegrableOn (fun t : ℝ => (1 - U s t) / |t| ^ (1 + 2 * s)) (Iio (-1 : ℝ)) volume := by
    have hcomp := integrableOn_neg_Ioi hpos
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Iio
    simp [U_neg]
  have huniv : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) = univ := by
    ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases hA : t < -1
    · left; left; exact hA
    · by_cases hB : t ≤ 1
      · left; right; exact ⟨by linarith, hB⟩
      · right; linarith
  rw [← integrableOn_univ, ← huniv]
  exact (hneg.union hnear).union hpos

private noncomputable def yamabeKer (s x y : ℝ) : ℝ :=
  (U s x - U s y) / |x - y| ^ (1 + 2 * s)

private lemma mobius_identities {s x t : ℝ} (hs0 : 0 < s) (hxt : 1 - x * t ≠ 0) :
    let y := (x + t) / (1 - x * t)
    x - y = -(t * (1 + x ^ 2)) / (1 - x * t) ∧
    1 + y ^ 2 = (1 + x ^ 2) * (1 + t ^ 2) / (1 - x * t) ^ 2 ∧
    ((1 + x ^ 2) / (1 - x * t) ^ 2) * yamabeKer s x y =
      (1 + x ^ 2) ^ (-(1 / 2 + s)) * ((|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)) := by
  intro y
  have h1 : x - y = -(t * (1 + x ^ 2)) / (1 - x * t) := by
    dsimp [y]; field_simp; ring
  have h2 : 1 + y ^ 2 = (1 + x ^ 2) * (1 + t ^ 2) / (1 - x * t) ^ 2 := by
    dsimp [y]; field_simp; ring
  refine ⟨h1, h2, ?_⟩
  by_cases ht0 : t = 0
  · have hpos : (1 + 2 * s) ≠ 0 := by linarith
    simp [ht0, yamabeKer, h1, Real.zero_rpow hpos]
  · have hpos1 : 0 < 1 + x ^ 2 := by positivity
    have hpos2 : 0 < 1 + t ^ 2 := by positivity
    have habs : 0 < |1 - x * t| := abs_pos.mpr hxt
    have hUy : U s y = U s x * U s t * |1 - x * t| ^ (1 - 2 * s) := by
      rw [U_eq, U_eq, U_eq, h2, div_rpow (by positivity) (sq_nonneg _),
        mul_rpow hpos1.le hpos2.le, ← sq_abs (1 - x * t), ← rpow_natCast |1 - x * t| 2,
        ← rpow_mul habs.le, div_eq_mul_inv, ← rpow_neg habs.le]
      congr 1; congr 1
      norm_num; ring
    have hxy : |x - y| ^ (1 + 2 * s) =
        |t| ^ (1 + 2 * s) * (1 + x ^ 2) ^ (1 + 2 * s) / |1 - x * t| ^ (1 + 2 * s) := by
      rw [h1, abs_div, abs_neg, abs_mul, abs_of_pos hpos1,
        div_rpow (by positivity) (abs_nonneg _), mul_rpow (abs_nonneg _) hpos1.le]
    have hsq : (1 - x * t) ^ 2 = |1 - x * t| ^ (2 : ℝ) := by
      rw [← sq_abs, ← rpow_natCast]; norm_num
    rw [yamabeKer, hUy, hxy, hsq]
    have hnum : U s x - U s x * U s t * |1 - x * t| ^ (1 - 2 * s) =
        U s x * (1 - U s t * |1 - x * t| ^ (1 - 2 * s)) := by ring
    rw [hnum]
    have hpow_x : (1 + x ^ 2) * U s x / (1 + x ^ 2) ^ (1 + 2 * s) =
        (1 + x ^ 2) ^ (-(1 / 2 + s)) := by
      rw [U_eq, mul_div_assoc, ← rpow_sub hpos1, mul_comm, ← rpow_add_one hpos1.ne']
      congr 1; ring
    have hpow_m : |1 - x * t| ^ (1 + 2 * s) / |1 - x * t| ^ (2 : ℝ) =
        |1 - x * t| ^ (2 * s - 1) := by
      rw [← rpow_sub habs]
      congr 1; ring
    have hmul_m : |1 - x * t| ^ (2 * s - 1) * (1 - U s t * |1 - x * t| ^ (1 - 2 * s)) =
        |1 - x * t| ^ (2 * s - 1) - U s t := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (|1 - x * t| ^ (2 * s - 1)), mul_assoc,
        ← rpow_add habs, show (2 * s - 1) + (1 - 2 * s) = 0 by ring, rpow_zero, mul_one]
    calc (1 + x ^ 2) / |1 - x * t| ^ (2 : ℝ) *
          (U s x * (1 - U s t * |1 - x * t| ^ (1 - 2 * s)) /
            (|t| ^ (1 + 2 * s) * (1 + x ^ 2) ^ (1 + 2 * s) / |1 - x * t| ^ (1 + 2 * s)))
        = ((1 + x ^ 2) * U s x / (1 + x ^ 2) ^ (1 + 2 * s)) *
          (((|1 - x * t| ^ (1 + 2 * s) / |1 - x * t| ^ (2 : ℝ)) *
            (1 - U s t * |1 - x * t| ^ (1 - 2 * s))) / |t| ^ (1 + 2 * s)) := by
          have h1' : |1 - x * t| ^ (2 : ℝ) ≠ 0 := (rpow_pos_of_pos habs _).ne'
          have h2' : |1 - x * t| ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos habs _).ne'
          have h3' : (1 + x ^ 2) ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hpos1 _).ne'
          have h4' : |t| ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos (abs_pos.mpr ht0) _).ne'
          field_simp
      _ = (1 + x ^ 2) ^ (-(1 / 2 + s)) *
          ((|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)) := by
          rw [hpow_x, hpow_m, hmul_m]

private lemma scaled_hInv_eq {s x t : ℝ} (hx : x ≠ 0) :
    (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s) =
      |x| ^ (1 + 2 * s) * hInv s (1 - x * t) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hxpow : |x| ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hxpos _).ne'
  rw [hInv, show 1 - (1 - x * t) = x * t by ring, abs_mul, mul_rpow hxpos.le (abs_nonneg t)]
  field_simp

private lemma integrable_scaled_hInv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (x : ℝ) :
    Integrable (fun t : ℝ => (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)) volume := by
  by_cases hx : x = 0
  · simp [hx]
  · have heq : (fun t : ℝ => (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)) =
        fun t => |x| ^ (1 + 2 * s) * hInv s (1 - x * t) :=
      funext (fun t => scaled_hInv_eq hx)
    rw [heq]
    have h1 : Integrable (fun u : ℝ => hInv s (1 - u)) volume :=
      (integrable_hInv hs0 hs1).comp_sub_left 1
    exact (h1.comp_mul_left' hx).const_mul _

private lemma integral_scaled_hInv_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (x : ℝ) :
    ∫ t : ℝ, (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · have heq : (fun t : ℝ => (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)) =
        fun t => |x| ^ (1 + 2 * s) * hInv s (1 - x * t) :=
      funext (fun t => scaled_hInv_eq hx)
    rw [heq, integral_const_mul]
    have h1 : ∫ t : ℝ, hInv s (1 - x * t) = |x⁻¹| * ∫ u : ℝ, hInv s (1 - u) := by
      simpa [smul_eq_mul] using Measure.integral_comp_mul_left (fun u => hInv s (1 - u)) x
    rw [h1, MeasureTheory.integral_sub_left_eq_self (hInv s) volume 1, integral_hInv_eq_zero hs0 hs1]
    ring

private lemma integral_abs_scaled_hInv {s : ℝ} (hs0 : 0 < s) (x : ℝ) :
    ∫ t : ℝ, |(|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)| =
      |x| ^ (2 * s) * ∫ u : ℝ, |hInv s u| := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow (by linarith : (2 * s) ≠ 0)]
  · have hxpos : 0 < |x| := abs_pos.mpr hx
    have heq : (fun t : ℝ => |(|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)|) =
        fun t => |x| ^ (1 + 2 * s) * |hInv s (1 - x * t)| := by
      ext t
      rw [scaled_hInv_eq hx, abs_mul, abs_of_pos (rpow_pos_of_pos hxpos _)]
    rw [heq, integral_const_mul]
    have h1 : ∫ t : ℝ, |hInv s (1 - x * t)| = |x⁻¹| * ∫ u : ℝ, |hInv s (1 - u)| := by
      simpa [smul_eq_mul] using Measure.integral_comp_mul_left (fun u => |hInv s (1 - u)|) x
    rw [h1, MeasureTheory.integral_sub_left_eq_self (fun u => |hInv s u|) volume 1,
      ← mul_assoc, abs_inv, ← rpow_neg_one, ← rpow_add hxpos,
      show (1 + 2 * s) + (-1 : ℝ) = 2 * s by ring]

private lemma mobius_map_props {x : ℝ} (hx : x ≠ 0) :
    let S : Set ℝ := ({1 / x} : Set ℝ)ᶜ
    let T : ℝ → ℝ := fun t => (x + t) / (1 - x * t)
    MeasurableSet S ∧
    (∀ t ∈ S, 1 - x * t ≠ 0) ∧
    (∀ t ∈ S, HasDerivWithinAt T ((1 + x ^ 2) / (1 - x * t) ^ 2) S t) ∧
    InjOn T S ∧
    T '' S = ({-1 / x} : Set ℝ)ᶜ := by
  intro S T
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have hne : ∀ t ∈ S, 1 - x * t ≠ 0 := by
    intro t ht h0
    apply ht
    simp only [mem_singleton_iff]
    have : x * t = 1 := by linarith
    field_simp
    linarith
  have hderiv : ∀ t ∈ S, HasDerivWithinAt T ((1 + x ^ 2) / (1 - x * t) ^ 2) S t := by
    intro t ht
    have h0 := hne t ht
    have hnum : HasDerivAt (fun u : ℝ => x + u) 1 t := (hasDerivAt_id t).const_add x
    have hden : HasDerivAt (fun u : ℝ => 1 - x * u) (-x) t := by
      simpa using ((hasDerivAt_id t).const_mul x).const_sub 1
    have hq := hnum.div hden h0
    have heq : (1 * (1 - x * t) - (x + t) * (-x)) / (1 - x * t) ^ 2 =
        (1 + x ^ 2) / (1 - x * t) ^ 2 := by ring
    rw [heq] at hq
    exact hq.hasDerivWithinAt
  have hinj : InjOn T S := by
    intro t1 ht1 t2 ht2 hEq
    have h1 := hne t1 ht1
    have h2 := hne t2 ht2
    dsimp [T] at hEq
    rw [div_eq_div_iff h1 h2] at hEq
    have hprod : (1 + x ^ 2) * (t1 - t2) = 0 := by linarith
    have hpos : (1 + x ^ 2) ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp hprod).resolve_left hpos]
  have himg : T '' S = ({-1 / x} : Set ℝ)ᶜ := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩ hy
      have h1 := hne t ht
      dsimp [T] at hy
      rw [div_eq_div_iff h1 hx] at hy
      have h0 : x ^ 2 + 1 = 0 := by linarith
      nlinarith
    · intro hy
      have hden : 1 + x * y ≠ 0 := by
        intro h0
        apply hy
        field_simp
        linarith
      refine ⟨(y - x) / (1 + x * y), ?_, ?_⟩
      · intro hEq
        rw [mem_singleton_iff, div_eq_div_iff hden hx] at hEq
        have h0 : x ^ 2 + 1 = 0 := by linarith
        nlinarith
      · dsimp [T]
        have h1 : 1 - x * ((y - x) / (1 + x * y)) = (1 + x ^ 2) / (1 + x * y) := by
          field_simp; ring
        rw [h1]
        have hpos : (1 + x ^ 2) ≠ 0 := by positivity
        field_simp
        ring
  exact ⟨hS, hne, hderiv, hinj, himg⟩

private lemma yamabe_all {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (x : ℝ) :
    Integrable (yamabeKer s x) volume ∧
    ∫ y : ℝ, yamabeKer s x y = (1 + x ^ 2) ^ (-(1 / 2 + s)) * (M0 s / 2) ∧
    ∫ y : ℝ, |yamabeKer s x y| ≤
      (1 + x ^ 2) ^ (-(1 / 2 + s)) * (M0 s / 2 + |x| ^ (2 * s) * ∫ u : ℝ, |hInv s u|) := by
  have hintU := integrable_one_sub_U_div hs0 hs1
  by_cases hx : x = 0
  · subst hx
    have heq : yamabeKer s 0 = fun y => (1 - U s y) / |y| ^ (1 + 2 * s) := by
      ext y; simp [yamabeKer, U_eq]
    rw [heq]
    refine ⟨hintU, ?_, ?_⟩
    · simp [M0]
    · have habs : (fun y : ℝ => |(1 - U s y) / |y| ^ (1 + 2 * s)|) =
          fun y => (1 - U s y) / |y| ^ (1 + 2 * s) := by
        ext y
        exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr (U_le_one hs1 y))
          (rpow_nonneg (abs_nonneg y) _))
      rw [habs]
      simp [M0, Real.zero_rpow (by linarith : (2 * s) ≠ 0)]
  · obtain ⟨hS, hne, hderiv, hinj, himg⟩ := mobius_map_props hx
    let S : Set ℝ := ({1 / x} : Set ℝ)ᶜ
    let Timg : Set ℝ := ({-1 / x} : Set ℝ)ᶜ
    let T : ℝ → ℝ := fun t => (x + t) / (1 - x * t)
    have hSae : S =ᵐ[volume] (univ : Set ℝ) :=
      ae_eq_univ.mpr (by simp [S, measure_singleton])
    have hTae : Timg =ᵐ[volume] (univ : Set ℝ) :=
      ae_eq_univ.mpr (by simp [Timg, measure_singleton])
    have hdecomp_pt : ∀ t : ℝ,
        (|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s) =
          (1 - U s t) / |t| ^ (1 + 2 * s) +
            (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s) := fun t => by ring
    have hsum_int : Integrable (fun t : ℝ =>
        (1 + x ^ 2) ^ (-(1 / 2 + s)) * ((|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)))
        volume := by
      simp_rw [hdecomp_pt]
      exact (hintU.add (integrable_scaled_hInv hs0 hs1 x)).const_mul _
    have hpull_eq : ∀ t ∈ S,
        |(1 + x ^ 2) / (1 - x * t) ^ 2| • yamabeKer s x (T t) =
          (1 + x ^ 2) ^ (-(1 / 2 + s)) *
            ((|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)) := by
      intro t ht
      have h0 := hne t ht
      have hpos : 0 < (1 + x ^ 2) / (1 - x * t) ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero h0)
      rw [smul_eq_mul, abs_of_pos hpos]
      exact (mobius_identities hs0 h0).2.2
    have hintY : Integrable (yamabeKer s x) volume := by
      have h1 : IntegrableOn (yamabeKer s x) (T '' S) volume := by
        rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hS hderiv hinj]
        exact (hsum_int.integrableOn).congr_fun (fun t ht => (hpull_eq t ht).symm) hS
      have h2 : IntegrableOn (yamabeKer s x) Timg volume := by
        simpa [Timg, T, S, himg] using h1
      exact integrableOn_univ.mp (h2.congr_set_ae hTae.symm)
    have hint_val : ∫ y : ℝ, yamabeKer s x y = (1 + x ^ 2) ^ (-(1 / 2 + s)) * (M0 s / 2) := by
      have h1 : ∫ y : ℝ, yamabeKer s x y = ∫ y in T '' S, yamabeKer s x y := by
        have h2 : ∫ y in Timg, yamabeKer s x y = ∫ y : ℝ, yamabeKer s x y := by
          rw [setIntegral_congr_set hTae, Measure.restrict_univ]
        rw [himg]; exact h2.symm
      rw [h1, integral_image_eq_integral_abs_deriv_smul hS hderiv hinj,
        setIntegral_congr_fun hS hpull_eq, setIntegral_congr_set hSae, Measure.restrict_univ,
        integral_const_mul]
      simp_rw [hdecomp_pt]
      rw [integral_add hintU (integrable_scaled_hInv hs0 hs1 x),
        integral_scaled_hInv_eq_zero hs0 hs1 x, add_zero]
      simp [M0]
    have habs_bound : ∫ y : ℝ, |yamabeKer s x y| ≤
        (1 + x ^ 2) ^ (-(1 / 2 + s)) * (M0 s / 2 + |x| ^ (2 * s) * ∫ u : ℝ, |hInv s u|) := by
      have h1 : ∫ y : ℝ, |yamabeKer s x y| = ∫ y in T '' S, |yamabeKer s x y| := by
        have h2 : ∫ y in Timg, |yamabeKer s x y| = ∫ y : ℝ, |yamabeKer s x y| := by
          rw [setIntegral_congr_set hTae, Measure.restrict_univ]
        rw [himg]; exact h2.symm
      rw [h1, integral_image_eq_integral_abs_deriv_smul hS hderiv hinj]
      have hpull_abs : ∀ t ∈ S,
          |(1 + x ^ 2) / (1 - x * t) ^ 2| • |yamabeKer s x (T t)| =
            (1 + x ^ 2) ^ (-(1 / 2 + s)) *
              |(|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)| := by
        intro t ht
        rw [smul_eq_mul, ← abs_mul, (mobius_identities hs0 (hne t ht)).2.2,
          abs_mul, abs_of_pos (rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2) _)]
      rw [setIntegral_congr_fun hS hpull_abs, setIntegral_congr_set hSae, Measure.restrict_univ,
        integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (by positivity) _)
      have hdom : Integrable (fun t : ℝ => (1 - U s t) / |t| ^ (1 + 2 * s) +
          |(|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)|) volume :=
        hintU.add (integrable_scaled_hInv hs0 hs1 x).abs
      have hlhs : Integrable (fun t : ℝ =>
          |(|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)|) volume := by
        simp_rw [hdecomp_pt]
        exact (hintU.add (integrable_scaled_hInv hs0 hs1 x)).abs
      calc ∫ t : ℝ, |(|1 - x * t| ^ (2 * s - 1) - U s t) / |t| ^ (1 + 2 * s)|
          ≤ ∫ t : ℝ, ((1 - U s t) / |t| ^ (1 + 2 * s) +
              |(|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)|) := by
            refine integral_mono hlhs hdom (fun t => ?_)
            rw [hdecomp_pt t]
            have hnn : 0 ≤ (1 - U s t) / |t| ^ (1 + 2 * s) :=
              div_nonneg (sub_nonneg.mpr (U_le_one hs1 t)) (rpow_nonneg (abs_nonneg t) _)
            calc |(1 - U s t) / |t| ^ (1 + 2 * s) +
                    (|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)|
                ≤ |(1 - U s t) / |t| ^ (1 + 2 * s)| +
                    |(|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)| := abs_add_le _ _
              _ = (1 - U s t) / |t| ^ (1 + 2 * s) +
                    |(|1 - x * t| ^ (2 * s - 1) - 1) / |t| ^ (1 + 2 * s)| := by
                  rw [abs_of_nonneg hnn]
        _ = M0 s / 2 + |x| ^ (2 * s) * ∫ u : ℝ, |hInv s u| := by
            rw [integral_add hintU (integrable_scaled_hInv hs0 hs1 x).abs,
              integral_abs_scaled_hInv hs0]
            simp [M0]
    exact ⟨hintY, hint_val, habs_bound⟩

private lemma integrable_abs_rpow_div_one_add_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    Integrable (fun x : ℝ => |x| ^ (2 * s) * (1 + x ^ 2)⁻¹) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ (2 * s) * (1 + x ^ 2)⁻¹) volume :=
    (by measurability : Measurable (fun x : ℝ => |x| ^ (2 * s) * (1 + x ^ 2)⁻¹)).aestronglyMeasurable
  have hnear : IntegrableOn (fun x : ℝ => |x| ^ (2 * s) * (1 + x ^ 2)⁻¹) (Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |x| ^ (2 * s) ≤ 1 := rpow_le_one (abs_nonneg x) (abs_le.mpr hx) (by linarith)
    have h2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [rpow_nonneg (abs_nonneg x) (2 * s)]
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ (2 * s) * (1 + x ^ 2)⁻¹) (Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (2 * s - 2)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := by linarith [mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hxpos]
    have h1 : (1 + x ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hxpos) (by nlinarith)
    calc x ^ (2 * s) * (1 + x ^ 2)⁻¹
        ≤ x ^ (2 * s) * (x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hxpos.le _)
      _ = x ^ (2 * s - 2) := by
          rw [← rpow_natCast x 2, ← div_eq_mul_inv, ← rpow_sub hxpos]
          norm_num
  have hneg : IntegrableOn (fun x : ℝ => |x| ^ (2 * s) * (1 + x ^ 2)⁻¹) (Iio (-1 : ℝ)) volume := by
    have hcomp := integrableOn_neg_Ioi hpos
    refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp
  have huniv : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) = univ := by
    ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases hA : x < -1
    · left; left; exact hA
    · by_cases hB : x ≤ 1
      · left; right; exact ⟨by linarith, hB⟩
      · right; linarith
  rw [← integrableOn_univ, ← huniv]
  exact (hneg.union hnear).union hpos

private lemma integrable_U_mul_yamabeKer {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    Integrable (fun z : ℝ × ℝ => U s z.1 * yamabeKer s z.1 z.2) volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => U s z.1 * yamabeKer s z.1 z.2) volume := by
    have hU : Measurable (U s) := (U_continuous s).measurable
    unfold yamabeKer
    exact (by measurability : Measurable (fun z : ℝ × ℝ =>
      U s z.1 * ((U s z.1 - U s z.2) / |z.1 - z.2| ^ (1 + 2 * s)))).aestronglyMeasurable
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall (fun x => (yamabe_all hs0 hs1 x).1.const_mul (U s x)), ?_⟩
  have hdom : Integrable (fun x : ℝ =>
      (M0 s / 2) * (1 + x ^ 2)⁻¹ + (∫ u : ℝ, |hInv s u|) * (|x| ^ (2 * s) * (1 + x ^ 2)⁻¹))
      volume :=
    (integrable_inv_one_add_sq.const_mul _).add
      ((integrable_abs_rpow_div_one_add_sq hs0 hs1).const_mul _)
  refine hdom.mono' ?_ ?_
  · exact (hmeas.norm.integral_prod_right')
  · refine Eventually.of_forall (fun x => ?_)
    have hnn : 0 ≤ ∫ y : ℝ, ‖U s x * yamabeKer s x y‖ := integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have heq : (fun y : ℝ => ‖U s x * yamabeKer s x y‖) = fun y => U s x * |yamabeKer s x y| := by
      ext y; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (U_pos s x)]
    rw [heq, integral_const_mul]
    have hprod : U s x * (1 + x ^ 2) ^ (-(1 / 2 + s)) = (1 + x ^ 2)⁻¹ := by
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [U_eq, ← rpow_add hpos, show -(1 - 2 * s) / 2 + -(1 / 2 + s) = -1 by ring, rpow_neg_one]
    calc U s x * ∫ y : ℝ, |yamabeKer s x y|
        ≤ U s x * ((1 + x ^ 2) ^ (-(1 / 2 + s)) *
            (M0 s / 2 + |x| ^ (2 * s) * ∫ u : ℝ, |hInv s u|)) :=
          mul_le_mul_of_nonneg_left (yamabe_all hs0 hs1 x).2.2 (U_pos s x).le
      _ = (M0 s / 2) * (1 + x ^ 2)⁻¹ +
            (∫ u : ℝ, |hInv s u|) * (|x| ^ (2 * s) * (1 + x ^ 2)⁻¹) := by
          rw [← mul_assoc, hprod]; ring

/-! ### Section 3: Exact Circle Representation of the Bilinear Energy -/

private def NiceOnCircle (g : ℝ → ℝ) : Prop :=
  Continuous g ∧
  Function.Periodic g (2 * π) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ θ, |g θ| ≤ M) ∧
  (∃ L : ℝ, 0 ≤ L ∧ ∀ θ ψ, |g θ - g ψ| ≤ L * |Real.sin ((θ - ψ) / 2)|)

private lemma niceOnCircle_const (c : ℝ) : NiceOnCircle (fun _ => c) := by
  refine ⟨continuous_const, fun _ => rfl, ⟨|c|, abs_nonneg c, fun _ => le_rfl⟩,
    ⟨0, le_rfl, fun _ _ => by simp⟩⟩

private lemma niceOnCircle_add {g1 g2 : ℝ → ℝ}
    (h1 : NiceOnCircle g1) (h2 : NiceOnCircle g2) : NiceOnCircle (fun θ => g1 θ + g2 θ) := by
  rcases h1 with ⟨hc1, hp1, ⟨M1, hM1, hb1⟩, ⟨L1, hL1, hl1⟩⟩
  rcases h2 with ⟨hc2, hp2, ⟨M2, hM2, hb2⟩, ⟨L2, hL2, hl2⟩⟩
  refine ⟨hc1.add hc2, fun θ => by dsimp; rw [hp1, hp2],
    ⟨M1 + M2, add_nonneg hM1 hM2, fun θ => (abs_add_le _ _).trans (add_le_add (hb1 θ) (hb2 θ))⟩,
    ⟨L1 + L2, add_nonneg hL1 hL2, fun θ ψ => ?_⟩⟩
  have hsub : g1 θ + g2 θ - (g1 ψ + g2 ψ) = (g1 θ - g1 ψ) + (g2 θ - g2 ψ) := by ring
  rw [hsub]
  calc |(g1 θ - g1 ψ) + (g2 θ - g2 ψ)|
      ≤ |g1 θ - g1 ψ| + |g2 θ - g2 ψ| := abs_add_le _ _
    _ ≤ L1 * |Real.sin ((θ - ψ) / 2)| + L2 * |Real.sin ((θ - ψ) / 2)| :=
        add_le_add (hl1 θ ψ) (hl2 θ ψ)
    _ = (L1 + L2) * |Real.sin ((θ - ψ) / 2)| := by ring

private lemma niceOnCircle_smul (a : ℝ) {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    NiceOnCircle (fun θ => a * g θ) := by
  rcases hg with ⟨hc, hp, ⟨M, hM, hb⟩, ⟨L, hL, hl⟩⟩
  refine ⟨continuous_const.mul hc, fun θ => by dsimp; rw [hp],
    ⟨|a| * M, mul_nonneg (abs_nonneg a) hM, fun θ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb θ) (abs_nonneg a)⟩,
    ⟨|a| * L, mul_nonneg (abs_nonneg a) hL, fun θ ψ => by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl θ ψ) (abs_nonneg a)⟩⟩

private lemma niceOnCircle_sub {g1 g2 : ℝ → ℝ}
    (h1 : NiceOnCircle g1) (h2 : NiceOnCircle g2) : NiceOnCircle (fun θ => g1 θ - g2 θ) := by
  have heq : (fun θ => g1 θ - g2 θ) = fun θ => g1 θ + (-1) * g2 θ := by ext θ; ring
  rw [heq]
  exact niceOnCircle_add h1 (niceOnCircle_smul (-1) h2)

private lemma abs_le_pi_mul_abs_sin_half {t : ℝ} (ht : |t| ≤ π) :
    |t| ≤ π * |Real.sin (t / 2)| := by
  have h0 : 0 ≤ |t| / 2 := by positivity
  have h1 : |t| / 2 ≤ π / 2 := by linarith
  have hj := Real.mul_le_sin h0 h1
  have habs_sin : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg ht0 ▸ ht]))]
    · rw [abs_of_nonpos ht0, neg_div, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
          (by linarith [abs_of_nonpos ht0 ▸ ht]))]
  rw [habs_sin]
  have hpi : 0 < π := Real.pi_pos
  have hmul : π * (2 / π * (|t| / 2)) ≤ π * Real.sin (|t| / 2) :=
    mul_le_mul_of_nonneg_left hj hpi.le
  have hsimp : π * (2 / π * (|t| / 2)) = |t| := by field_simp
  linarith

private lemma niceOnCircle_of_periodic_lipschitz {g : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hp : Function.Periodic g (2 * π))
    (hlip : ∀ x y, |g x - g y| ≤ K * |x - y|)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, |g θ| ≤ M) : NiceOnCircle g := by
  have hcont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (K + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |g y - g x| ≤ K * |y - x| := hlip y x
      _ < (K + 1) * (ε / (K + 1)) := by
          have h1 : K * |y - x| ≤ (K + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
          have h2 : (K + 1) * |y - x| < (K + 1) * (ε / (K + 1)) :=
            mul_lt_mul_of_pos_left hy (by linarith)
          linarith
      _ = ε := by field_simp
  refine ⟨hcont, hp, hb, ⟨K * π, mul_nonneg hK Real.pi_pos.le, fun θ ψ => ?_⟩⟩
  let k : ℤ := round ((θ - ψ) / (2 * π))
  let t : ℝ := (θ - ψ) - (k : ℝ) * (2 * π)
  have ht_abs : |t| ≤ π := by
    have hround := abs_sub_round ((θ - ψ) / (2 * π))
    have hpi : 0 < 2 * π := by positivity
    have ht_eq : t = 2 * π * ((θ - ψ) / (2 * π) - (k : ℝ)) := by
      dsimp [t, k]; field_simp
    rw [ht_eq, abs_mul, abs_of_pos hpi]
    nlinarith
  have hg_eq : g θ - g ψ = g (ψ + t) - g ψ := by
    have hper : g (ψ + t) = g θ := by
      have heq : ψ + t = θ + (-k : ℤ) * (2 * π) := by dsimp [t]; push_cast; ring
      rw [heq]
      simpa [zsmul_eq_mul] using hp.int_mul (-k) θ
    rw [hper]
  have hsin_eq : |Real.sin (t / 2)| = |Real.sin ((θ - ψ) / 2)| := by
    have heq : t / 2 = (θ - ψ) / 2 + (-k : ℤ) * π := by dsimp [t]; push_cast; ring
    rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hg_eq, ← hsin_eq]
  calc |g (ψ + t) - g ψ| ≤ K * |(ψ + t) - ψ| := hlip (ψ + t) ψ
    _ = K * |t| := by ring_nf
    _ ≤ K * (π * |Real.sin (t / 2)|) := mul_le_mul_of_nonneg_left (abs_le_pi_mul_abs_sin_half ht_abs) hK
    _ = K * π * |Real.sin (t / 2)| := by ring

private lemma niceOnCircle_g2 : NiceOnCircle g2 := by
  refine niceOnCircle_of_periodic_lipschitz (K := 2) (by norm_num) ?_ ?_
    ⟨1, by norm_num, fun θ => Real.abs_sin_le_one _⟩
  · intro θ
    dsimp [g2]
    rw [show 2 * (θ + 2 * π) = 2 * θ + 2 * (2 * π) by ring]
    simpa [nsmul_eq_mul] using Real.sin_periodic.nat_mul 2 (2 * θ)
  · intro x y
    dsimp [g2]
    calc |Real.sin (2 * x) - Real.sin (2 * y)|
        ≤ |2 * x - 2 * y| := Real.abs_sin_sub_sin_le _ _
      _ = 2 * |x - y| := by rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private noncomputable def bKer (s : ℝ) (f1 f2 : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f1 z.1 - f1 z.2) * (f2 z.1 - f2 z.2) / |z.1 - z.2| ^ (1 + 2 * s)

private noncomputable def B (s : ℝ) (f1 f2 : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, bKer s f1 f2 z

private noncomputable def A (s : ℝ) (g1 g2 : ℝ → ℝ) : ℝ :=
  (1 / 4) * ∫ θ in (-π)..π, ∫ ψ in (-π)..π,
    (g1 θ - g1 ψ) * (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s)

private lemma bKer_push_decomp (s : ℝ) (g1 g2 : ℝ → ℝ) (x y : ℝ) :
    bKer s (push s g1) (push s g2) (x, y) =
      ((g1 (2 * Real.arctan x) - g1 (2 * Real.arctan y)) *
        (g2 (2 * Real.arctan x) - g2 (2 * Real.arctan y)) * U s x * U s y /
          |x - y| ^ (1 + 2 * s)) +
      (g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x) * (U s x * yamabeKer s x y)) +
      (g1 (2 * Real.arctan y) * g2 (2 * Real.arctan y) * (U s y * yamabeKer s y x)) := by
  simp only [bKer, push, yamabeKer, abs_sub_comm y x]
  ring

private lemma abs_sin_arctan_sub (x y : ℝ) :
    |Real.sin ((2 * Real.arctan x - 2 * Real.arctan y) / 2)| =
      |x - y| / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by
  have hx : 2 * Real.arctan x ∈ Ioo (-π) π :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩
  have hy : 2 * Real.arctan y ∈ Ioo (-π) π :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan y], by linarith [Real.arctan_lt_pi_div_two y]⟩
  have h := abs_tan_half_sub hx hy
  have htx : Real.tan (2 * Real.arctan x / 2) = x := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan]
  have hty : Real.tan (2 * Real.arctan y / 2) = y := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan]
  have hcx : Real.cos (2 * Real.arctan x / 2) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arctan, one_div]
  have hcy : Real.cos (2 * Real.arctan y / 2) = (Real.sqrt (1 + y ^ 2))⁻¹ := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arctan, one_div]
  rw [htx, hty, hcx, hcy, ← mul_inv, div_inv_eq_mul] at h
  have hpos : 0 < Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by positivity
  rw [eq_div_iff hpos.ne']
  exact h.symm

private lemma integrable_bKer_push {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g1 g2 : ℝ → ℝ} (h1 : NiceOnCircle g1) (h2 : NiceOnCircle g2) :
    Integrable (bKer s (push s g1) (push s g2)) volume := by
  rcases h1 with ⟨hc1, _, ⟨M1, hM1, hb1⟩, ⟨L1, hL1, hl1⟩⟩
  rcases h2 with ⟨hc2, _, ⟨M2, hM2, hb2⟩, ⟨L2, hL2, hl2⟩⟩
  have hdecomp : bKer s (push s g1) (push s g2) = fun z : ℝ × ℝ =>
      ((g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)) *
        (g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)) * U s z.1 * U s z.2 /
          |z.1 - z.2| ^ (1 + 2 * s)) +
      (g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) * (U s z.1 * yamabeKer s z.1 z.2)) +
      (g1 (2 * Real.arctan z.2) * g2 (2 * Real.arctan z.2) * (U s z.2 * yamabeKer s z.2 z.1)) :=
    funext (fun z => bKer_push_decomp s g1 g2 z.1 z.2)
  rw [hdecomp]
  have hT1 : Integrable (fun z : ℝ × ℝ =>
      (g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)) *
        (g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)) * U s z.1 * U s z.2 /
          |z.1 - z.2| ^ (1 + 2 * s)) volume := by
    have hdom : Integrable (fun z : ℝ × ℝ =>
        (L1 * L2) * ((1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹)) volume := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
      exact (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (L1 * L2)
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        (g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)) *
          (g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)) * U s z.1 * U s z.2 /
            |z.1 - z.2| ^ (1 + 2 * s)) volume := by
      have hm1 : Measurable g1 := hc1.measurable
      have hm2 : Measurable g2 := hc2.measurable
      have hU : Measurable (U s) := (U_continuous s).measurable
      exact (by measurability : Measurable (fun z : ℝ × ℝ =>
        (g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)) *
          (g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)) * U s z.1 * U s z.2 /
            |z.1 - z.2| ^ (1 + 2 * s))).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos (U_pos s z.1), abs_of_pos (U_pos s z.2),
      abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    by_cases hxy : z.1 = z.2
    · simp only [hxy, sub_self, abs_zero, zero_mul, zero_div]
      positivity
    · have habs : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      set Sval := |Real.sin ((2 * Real.arctan z.1 - 2 * Real.arctan z.2) / 2)|
      have hsin : Sval = |z.1 - z.2| / (Real.sqrt (1 + z.1 ^ 2) * Real.sqrt (1 + z.2 ^ 2)) :=
        abs_sin_arctan_sub z.1 z.2
      have hsin_le : Sval ≤ 1 := Real.abs_sin_le_one _
      have hpos_s : 0 < Sval := by rw [hsin]; positivity
      have hden : |z.1 - z.2| ^ (1 + 2 * s) =
          Sval ^ (1 + 2 * s) *
            ((1 + z.1 ^ 2) ^ ((1 + 2 * s) / 2) * (1 + z.2 ^ 2) ^ ((1 + 2 * s) / 2)) := by
        have hxy_eq : |z.1 - z.2| = Sval * (Real.sqrt (1 + z.1 ^ 2) * Real.sqrt (1 + z.2 ^ 2)) := by
          rw [hsin, div_mul_cancel₀ _ (by positivity)]
        rw [hxy_eq, mul_rpow hpos_s.le (by positivity),
          mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + z.1 ^ 2),
          ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + z.2 ^ 2)]
        ring_nf
      have hU_div : U s z.1 * U s z.2 /
          ((1 + z.1 ^ 2) ^ ((1 + 2 * s) / 2) * (1 + z.2 ^ 2) ^ ((1 + 2 * s) / 2)) =
          (1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹ := by
        have h1p : 0 < 1 + z.1 ^ 2 := by positivity
        have h2p : 0 < 1 + z.2 ^ 2 := by positivity
        rw [U_eq, U_eq, div_eq_mul_inv, mul_inv, mul_mul_mul_comm,
          ← div_eq_mul_inv, ← div_eq_mul_inv, ← rpow_sub h1p, ← rpow_sub h2p,
          show -(1 - 2 * s) / 2 - (1 + 2 * s) / 2 = -1 by ring,
          rpow_neg_one, rpow_neg_one]
      have ha : |g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)| ≤ L1 * Sval :=
        hl1 (2 * Real.arctan z.1) (2 * Real.arctan z.2)
      have hb : |g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)| ≤ L2 * Sval :=
        hl2 (2 * Real.arctan z.1) (2 * Real.arctan z.2)
      have hstep1 : |g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)| *
          |g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)| ≤ (L1 * L2) * Sval ^ 2 := by
        have := mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hL1 hpos_s.le)
        linarith
      have hpow_le : Sval ^ 2 ≤ Sval ^ (1 + 2 * s) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_ge hpos_s hsin_le (by norm_num; linarith)
      have hstep2 : |g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)| *
          |g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)| ≤
          (L1 * L2) * Sval ^ (1 + 2 * s) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hL1 hL2))
      have hmulU : |g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)| *
          |g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)| * U s z.1 * U s z.2 ≤
          (L1 * L2) * Sval ^ (1 + 2 * s) * (U s z.1 * U s z.2) := by
        rw [mul_assoc (_ * _)]
        exact mul_le_mul_of_nonneg_right hstep2 (mul_pos (U_pos s z.1) (U_pos s z.2)).le
      calc |g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)| *
            |g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)| * U s z.1 * U s z.2 /
              |z.1 - z.2| ^ (1 + 2 * s)
          ≤ (L1 * L2) * Sval ^ (1 + 2 * s) * (U s z.1 * U s z.2) / |z.1 - z.2| ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right hmulU (rpow_nonneg habs.le _)
        _ = (L1 * L2) * (U s z.1 * U s z.2 /
              ((1 + z.1 ^ 2) ^ ((1 + 2 * s) / 2) * (1 + z.2 ^ 2) ^ ((1 + 2 * s) / 2))) := by
            rw [hden]
            have hsne : Sval ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hpos_s _).ne'
            field_simp
        _ = (L1 * L2) * ((1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹) := by rw [hU_div]
  have hT2 : Integrable (fun z : ℝ × ℝ =>
      g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) *
        (U s z.1 * yamabeKer s z.1 z.2)) volume := by
    have hdom := (integrable_U_mul_yamabeKer hs0 hs1).norm.const_mul (M1 * M2)
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) *
          (U s z.1 * yamabeKer s z.1 z.2)) volume := by
      have hm1 : Measurable g1 := hc1.measurable
      have hm2 : Measurable g2 := hc2.measurable
      have hU : Measurable (U s) := (U_continuous s).measurable
      unfold yamabeKer
      exact (by measurability : Measurable (fun z : ℝ × ℝ =>
        g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) *
          (U s z.1 * ((U s z.1 - U s z.2) / |z.1 - z.2| ^ (1 + 2 * s))))).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hM := mul_le_mul (hb1 (2 * Real.arctan z.1)) (hb2 (2 * Real.arctan z.1))
      (abs_nonneg _) hM1
    exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  have hT3 : Integrable (fun z : ℝ × ℝ =>
      g1 (2 * Real.arctan z.2) * g2 (2 * Real.arctan z.2) *
        (U s z.2 * yamabeKer s z.2 z.1)) volume := by
    change Integrable ((fun z : ℝ × ℝ =>
      g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) *
        (U s z.1 * yamabeKer s z.1 z.2)) ∘ Prod.swap) (volume.prod volume)
    exact hT2.swap
  exact (hT1.add hT2).add hT3

private lemma energy_push_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    energy s (push s g) = ENNReal.ofReal (B s (push s g) (push s g)) ∧
    energy s (push s g) < ⊤ ∧
    (energy s (push s g)).toReal = B s (push s g) (push s g) ∧
    0 ≤ B s (push s g) (push s g) := by
  have hint := integrable_bKer_push hs0 hs1 hg hg
  have hnn : ∀ z : ℝ × ℝ, 0 ≤ bKer s (push s g) (push s g) z := by
    intro z
    dsimp [bKer]
    rw [← sq]
    exact div_nonneg (sq_nonneg _) (rpow_nonneg (abs_nonneg _) _)
  have hBnn : 0 ≤ B s (push s g) (push s g) := integral_nonneg hnn
  have heq : energy s (push s g) = ENNReal.ofReal (B s (push s g) (push s g)) := by
    unfold energy B
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    refine lintegral_congr (fun z => ?_)
    simp [bKer, sq]
  refine ⟨heq, heq ▸ ENNReal.ofReal_lt_top, ?_, hBnn⟩
  rw [heq, ENNReal.toReal_ofReal hBnn]

private lemma B_push_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g1 g2 : ℝ → ℝ} (h1 : NiceOnCircle g1) (h2 : NiceOnCircle g2) :
    B s (push s g1) (push s g2) =
      A s g1 g2 + (M0 s / 2) * ∫ θ in (-π)..π, g1 θ * g2 θ := by
  rcases h1 with ⟨hc1, hp1, ⟨M1, hM1, hb1⟩, ⟨L1, hL1, hl1⟩⟩
  rcases h2 with ⟨hc2, hp2, ⟨M2, hM2, hb2⟩, ⟨L2, hL2, hl2⟩⟩
  have h1' : NiceOnCircle g1 := ⟨hc1, hp1, ⟨M1, hM1, hb1⟩, ⟨L1, hL1, hl1⟩⟩
  have h2' : NiceOnCircle g2 := ⟨hc2, hp2, ⟨M2, hM2, hb2⟩, ⟨L2, hL2, hl2⟩⟩
  let F1 : ℝ × ℝ → ℝ := fun z =>
    (g1 (2 * Real.arctan z.1) - g1 (2 * Real.arctan z.2)) *
      (g2 (2 * Real.arctan z.1) - g2 (2 * Real.arctan z.2)) * U s z.1 * U s z.2 /
        |z.1 - z.2| ^ (1 + 2 * s)
  let F2 : ℝ × ℝ → ℝ := fun z =>
    g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) * (U s z.1 * yamabeKer s z.1 z.2)
  let F3 : ℝ × ℝ → ℝ := fun z => F2 z.swap
  have hF2_int : Integrable F2 volume := by
    have hdom := (integrable_U_mul_yamabeKer hs0 hs1).norm.const_mul (M1 * M2)
    have hmeas : AEStronglyMeasurable F2 volume := by
      have hm1 : Measurable g1 := hc1.measurable
      have hm2 : Measurable g2 := hc2.measurable
      have hU : Measurable (U s) := (U_continuous s).measurable
      unfold F2 yamabeKer
      exact (by measurability : Measurable (fun z : ℝ × ℝ =>
        g1 (2 * Real.arctan z.1) * g2 (2 * Real.arctan z.1) *
          (U s z.1 * ((U s z.1 - U s z.2) / |z.1 - z.2| ^ (1 + 2 * s))))).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun z => ?_)
    dsimp [F2]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb1 (2 * Real.arctan z.1)) (hb2 (2 * Real.arctan z.1)) (abs_nonneg _) hM1)
      (abs_nonneg _)
  have hF3_int : Integrable F3 volume := by
    change Integrable (F2 ∘ Prod.swap) (volume.prod volume)
    exact hF2_int.swap
  have hF1_int : Integrable F1 volume := by
    have hfull := integrable_bKer_push hs0 hs1 h1' h2'
    have hsub : F1 = fun z => bKer s (push s g1) (push s g2) z - F2 z - F3 z := by
      ext ⟨x, y⟩
      have := bKer_push_decomp s g1 g2 x y
      dsimp [F1, F2, F3] at this ⊢
      linarith
    rw [hsub]
    exact (hfull.sub hF2_int).sub hF3_int
  have hsplit : B s (push s g1) (push s g2) =
      (∫ z : ℝ × ℝ, F1 z) + (∫ z : ℝ × ℝ, F2 z) + (∫ z : ℝ × ℝ, F3 z) := by
    unfold B
    have heq : bKer s (push s g1) (push s g2) = fun z => F1 z + F2 z + F3 z := by
      ext ⟨x, y⟩; exact bKer_push_decomp s g1 g2 x y
    rw [heq]
    have hadd1 := integral_add (hF1_int.add hF2_int) hF3_int
    have hadd2 := integral_add hF1_int hF2_int
    simpa [Pi.add_apply] using hadd1.trans (congrArg (· + ∫ z, F3 z) hadd2)
  have hF3_eq : ∫ z : ℝ × ℝ, F3 z = ∫ z : ℝ × ℝ, F2 z := by
    change ∫ z : ℝ × ℝ, F2 z.swap ∂(volume.prod volume) = ∫ z : ℝ × ℝ, F2 z ∂(volume.prod volume)
    exact integral_prod_swap F2
  have hF2_val : ∫ z : ℝ × ℝ, F2 z = (M0 s / 4) * ∫ θ in (-π)..π, g1 θ * g2 θ := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod F2 hF2_int]
    have hinner : ∀ x : ℝ, (∫ y : ℝ, F2 (x, y)) =
        (M0 s / 2) * ((1 + x ^ 2)⁻¹ * (g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x))) := by
      intro x
      dsimp [F2]
      rw [show (fun y : ℝ => g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x) *
          (U s x * yamabeKer s x y)) =
          fun y => (g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x) * U s x) * yamabeKer s x y by
            ext y; ring]
      rw [integral_const_mul, (yamabe_all hs0 hs1 x).2.1]
      have hprod : U s x * (1 + x ^ 2) ^ (-(1 / 2 + s)) = (1 + x ^ 2)⁻¹ := by
        have hpos : 0 < 1 + x ^ 2 := by positivity
        rw [U_eq, ← rpow_add hpos, show -(1 - 2 * s) / 2 + -(1 / 2 + s) = -1 by ring, rpow_neg_one]
      calc g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x) * U s x *
            ((1 + x ^ 2) ^ (-(1 / 2 + s)) * (M0 s / 2))
          = (M0 s / 2) * ((U s x * (1 + x ^ 2) ^ (-(1 / 2 + s))) *
              (g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x))) := by ring
        _ = (M0 s / 2) * ((1 + x ^ 2)⁻¹ * (g1 (2 * Real.arctan x) * g2 (2 * Real.arctan x))) := by
            rw [hprod]
    simp_rw [hinner]
    rw [integral_const_mul, integral_stereographic]
    have hcongr : ∫ θ in (-π)..π, (1 / (2 * Real.cos (θ / 2) ^ 2)) *
        ((1 + Real.tan (θ / 2) ^ 2)⁻¹ *
          (g1 (2 * Real.arctan (Real.tan (θ / 2))) * g2 (2 * Real.arctan (Real.tan (θ / 2))))) =
        ∫ θ in (-π)..π, (1 / 2) * (g1 θ * g2 θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
      have hc : Real.cos (θ / 2) ≠ 0 := (cos_half_pos hθ).ne'
      rw [one_add_tan_half_sq hθ, inv_inv, two_arctan_tan_half hθ]
      field_simp
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  have hF1_val : ∫ z : ℝ × ℝ, F1 z = A s g1 g2 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod F1 hF1_int]
    rw [integral_stereographic]
    have houter : ∫ θ in (-π)..π, (1 / (2 * Real.cos (θ / 2) ^ 2)) * (∫ y : ℝ, F1 (Real.tan (θ / 2), y)) =
        ∫ θ in (-π)..π, (1 / 4) * ∫ ψ in (-π)..π,
          (g1 θ - g1 ψ) * (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
      rw [integral_stereographic, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
      have hc1 : 0 < Real.cos (θ / 2) := cos_half_pos hθ
      have hc2 : 0 < Real.cos (ψ / 2) := cos_half_pos hψ
      dsimp [F1]
      rw [two_arctan_tan_half hθ, two_arctan_tan_half hψ, U_tan_half s hθ, U_tan_half s hψ,
        abs_tan_half_sub hθ hψ, div_rpow (abs_nonneg _) (mul_pos hc1 hc2).le,
        mul_rpow hc1.le hc2.le]
      have hc1pow : Real.cos (θ / 2) ^ (1 - 2 * s) * Real.cos (θ / 2) ^ (1 + 2 * s) =
          Real.cos (θ / 2) ^ 2 := by
        rw [← rpow_add hc1, show (1 - 2 * s) + (1 + 2 * s) = 2 by ring, rpow_two]
      have hc2pow : Real.cos (ψ / 2) ^ (1 - 2 * s) * Real.cos (ψ / 2) ^ (1 + 2 * s) =
          Real.cos (ψ / 2) ^ 2 := by
        rw [← rpow_add hc2, show (1 - 2 * s) + (1 + 2 * s) = 2 by ring, rpow_two]
      have hc1ne : Real.cos (θ / 2) ^ 2 ≠ 0 := (sq_pos_of_pos hc1).ne'
      have hc2ne : Real.cos (ψ / 2) ^ 2 ≠ 0 := (sq_pos_of_pos hc2).ne'
      have hp1 : Real.cos (θ / 2) ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hc1 _).ne'
      have hp2 : Real.cos (ψ / 2) ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hc2 _).ne'
      calc 1 / (2 * Real.cos (θ / 2) ^ 2) *
            (1 / (2 * Real.cos (ψ / 2) ^ 2) *
              ((g1 θ - g1 ψ) * (g2 θ - g2 ψ) * Real.cos (θ / 2) ^ (1 - 2 * s) *
                Real.cos (ψ / 2) ^ (1 - 2 * s) /
                (|Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s) /
                  (Real.cos (θ / 2) ^ (1 + 2 * s) * Real.cos (ψ / 2) ^ (1 + 2 * s)))))
          = (1 / 4) * ((g1 θ - g1 ψ) * (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s)) *
              ((Real.cos (θ / 2) ^ (1 - 2 * s) * Real.cos (θ / 2) ^ (1 + 2 * s)) /
                Real.cos (θ / 2) ^ 2) *
              ((Real.cos (ψ / 2) ^ (1 - 2 * s) * Real.cos (ψ / 2) ^ (1 + 2 * s)) /
                Real.cos (ψ / 2) ^ 2) := by
            field_simp; ring
        _ = 1 / 4 * ((g1 θ - g1 ψ) * (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s)) := by
            rw [hc1pow, hc2pow, div_self hc1ne, div_self hc2ne, mul_one, mul_one]
    rw [houter, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit, hF1_val, hF3_eq, hF2_val]
  ring

private lemma B_push_add_left {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g1 g2 g3 : ℝ → ℝ} (h1 : NiceOnCircle g1) (h2 : NiceOnCircle g2) (h3 : NiceOnCircle g3) :
    B s (fun x => push s g1 x + push s g2 x) (push s g3) =
      B s (push s g1) (push s g3) + B s (push s g2) (push s g3) := by
  have heq : (fun x => push s g1 x + push s g2 x) = push s (fun θ => g1 θ + g2 θ) := by
    ext x; simp [push, add_mul]
  rw [heq]
  unfold B
  have hk : bKer s (push s (fun θ => g1 θ + g2 θ)) (push s g3) =
      fun z => bKer s (push s g1) (push s g3) z + bKer s (push s g2) (push s g3) z := by
    ext ⟨x, y⟩; simp only [bKer, push]; ring
  rw [hk, integral_add (integrable_bKer_push hs0 hs1 h1 h3) (integrable_bKer_push hs0 hs1 h2 h3)]

private lemma B_smul_left (a : ℝ) (s : ℝ) (f1 f2 : ℝ → ℝ) :
    B s (fun x => a * f1 x) f2 = a * B s f1 f2 := by
  unfold B
  have hk : bKer s (fun x => a * f1 x) f2 =
      fun z => a * bKer s f1 f2 z := by
    ext ⟨x, y⟩; simp only [bKer]; ring
  rw [hk, integral_const_mul]

private lemma B_symm (s : ℝ) (f1 f2 : ℝ → ℝ) : B s f1 f2 = B s f2 f1 := by
  unfold B
  congr 1; ext ⟨x, y⟩; simp only [bKer]; ring

private lemma B_push_nonneg {s : ℝ} (g : ℝ → ℝ) : 0 ≤ B s (push s g) (push s g) := by
  unfold B
  refine integral_nonneg (fun z => ?_)
  dsimp [bKer]
  rw [← sq]
  exact div_nonneg (sq_nonneg _) (rpow_nonneg (abs_nonneg _) _)

private lemma B_push_cauchy_schwarz {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g1 g2 : ℝ → ℝ} (h1 : NiceOnCircle g1) (h2 : NiceOnCircle g2) :
    B s (push s g1) (push s g2) ^ 2 ≤
      B s (push s g1) (push s g1) * B s (push s g2) (push s g2) := by
  set a := B s (push s g1) (push s g1)
  set b := B s (push s g1) (push s g2)
  set c := B s (push s g2) (push s g2)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have hnn := B_push_nonneg (s := s) (fun θ => g1 θ + t * g2 θ)
    have hsm : push s (fun θ => t * g2 θ) = fun x => t * push s g2 x := by
      ext x; simp [push]; ring
    have hpush : push s (fun θ => g1 θ + t * g2 θ) =
        fun x => push s g1 x + push s (fun θ => t * g2 θ) x := by
      ext x; simp [push]; ring
    have hexp : B s (push s (fun θ => g1 θ + t * g2 θ)) (push s (fun θ => g1 θ + t * g2 θ)) =
        a + 2 * t * b + t ^ 2 * c := by
      have htg2 : NiceOnCircle (fun θ => t * g2 θ) := niceOnCircle_smul t h2
      have hadd := niceOnCircle_add h1 htg2
      have hL1 := B_push_add_left hs0 hs1 h1 htg2 hadd
      have hL2 := B_push_add_left hs0 hs1 h1 htg2 h1
      have hL3 := B_push_add_left hs0 hs1 h1 htg2 htg2
      rw [← hpush] at hL1 hL2 hL3
      rw [hL1, B_symm s (push s g1), B_symm s (push s (fun θ => t * g2 θ)), hL2, hL3,
        hsm, B_smul_left, B_smul_left, B_symm s (push s g1) (fun x => t * push s g2 x),
        B_smul_left, B_symm s (push s g2) (fun x => t * push s g2 x), B_smul_left,
        B_symm s (push s g2) (push s g1)]
      dsimp [a, b, c]
      ring
    linarith
  have hc : 0 ≤ c := B_push_nonneg g2
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have h1' := hquad (-(a + 1) / (2 * b))
      rw [hc0] at h1'
      have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
    simp [hb0, hc0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hval := hquad (-b / c)
    have hmul : 0 ≤ c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) :=
      mul_nonneg hcpos.le hval
    have hcalc : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp; ring
    linarith

private lemma A_nonneg {s : ℝ} (g : ℝ → ℝ) : 0 ≤ A s g g := by
  unfold A
  refine mul_nonneg (by norm_num) ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine setIntegral_nonneg measurableSet_Ioc (fun θ _ => ?_)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine setIntegral_nonneg measurableSet_Ioc (fun ψ _ => ?_)
  rw [← sq]
  exact div_nonneg (sq_nonneg _) (rpow_nonneg (abs_nonneg _) _)

private lemma B_push_ge_mass {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    (M0 s / 2) * ∫ θ in (-π)..π, (g θ) ^ 2 ≤ B s (push s g) (push s g) := by
  rw [B_push_eq hs0 hs1 hg hg]
  have heq : (∫ θ in (-π)..π, g θ * g θ) = ∫ θ in (-π)..π, (g θ) ^ 2 := by
    congr 1; ext θ; ring
  rw [heq]
  linarith [A_nonneg (s := s) g]

/-! ### Section 4: Exact Eigenvalues M0, D1, D2 via Elementary FTC -/

private noncomputable def D1 (s : ℝ) : ℝ :=
  8 * ∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (1 - 2 * s)

private noncomputable def D2 (s : ℝ) : ℝ :=
  32 * ∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (1 - 2 * s) * (Real.cos u) ^ 2

private lemma M0_integrand_eq {s t : ℝ} (ht : t ∈ Ioo (-π) π) :
    2 * (1 / (2 * Real.cos (t / 2) ^ 2) *
      ((1 - U s (Real.tan (t / 2))) / |Real.tan (t / 2)| ^ (1 + 2 * s))) =
      ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
  have hc : 0 < Real.cos (t / 2) := cos_half_pos ht
  rw [U_tan_half s ht, Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hc,
    div_rpow (abs_nonneg _) hc.le]
  have hpow : Real.cos (t / 2) ^ (1 + 2 * s) / Real.cos (t / 2) ^ 2 =
      Real.cos (t / 2) ^ (2 * s - 1) := by
    rw [← rpow_natCast (Real.cos (t / 2)) 2, ← rpow_sub hc]
    congr 1; norm_num; ring
  have hmul : Real.cos (t / 2) ^ (2 * s - 1) * (1 - Real.cos (t / 2) ^ (1 - 2 * s)) =
      Real.cos (t / 2) ^ (2 * s - 1) - 1 := by
    rw [mul_sub, mul_one, ← rpow_add hc, show (2 * s - 1) + (1 - 2 * s) = 0 by ring, rpow_zero]
  have hc2 : Real.cos (t / 2) ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  have hcp : Real.cos (t / 2) ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hc _).ne'
  calc 2 * (1 / (2 * Real.cos (t / 2) ^ 2) *
        ((1 - Real.cos (t / 2) ^ (1 - 2 * s)) /
          (|Real.sin (t / 2)| ^ (1 + 2 * s) / Real.cos (t / 2) ^ (1 + 2 * s))))
      = (Real.cos (t / 2) ^ (1 + 2 * s) / Real.cos (t / 2) ^ 2) *
        (1 - Real.cos (t / 2) ^ (1 - 2 * s)) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
        field_simp
    _ = (Real.cos (t / 2) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
        rw [hpow, hmul]

private lemma M0_integrableOn {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    IntegrableOn (fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) /
      |Real.sin (t / 2)| ^ (1 + 2 * s)) (Ioo (-π) π) volume := by
  have hi : IntegrableOn (fun t => (1 / (2 * Real.cos (t / 2) ^ 2)) *
      ((1 - U s (Real.tan (t / 2))) / |Real.tan (t / 2)| ^ (1 + 2 * s))) (Ioo (-π) π) volume :=
    (integrable_stereographic_iff (fun t => (1 - U s t) / |t| ^ (1 + 2 * s))).mp
      (integrable_one_sub_U_div hs0 hs1)
  have h2i : IntegrableOn (fun t => 2 * ((1 / (2 * Real.cos (t / 2) ^ 2)) *
      ((1 - U s (Real.tan (t / 2))) / |Real.tan (t / 2)| ^ (1 + 2 * s)))) (Ioo (-π) π) volume :=
    hi.const_mul 2
  exact h2i.congr_fun (fun t ht => M0_integrand_eq ht) measurableSet_Ioo

private lemma M0_eq_trig {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    M0 s = 4 * ∫ u in (0 : ℝ)..(π / 2),
      ((Real.cos u) ^ (2 * s - 1) - 1) / (Real.sin u) ^ (1 + 2 * s) := by
  unfold M0
  rw [integral_stereographic]
  have h1 : 2 * ∫ t in (-π)..π, (1 / (2 * Real.cos (t / 2) ^ 2)) *
      ((1 - U s (Real.tan (t / 2))) / |Real.tan (t / 2)| ^ (1 + 2 * s)) =
      ∫ t in (-π)..π, ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => M0_integrand_eq ht)
  rw [h1]
  have hint_all := M0_integrableOn hs0 hs1
  have hint_neg : IntervalIntegrable (fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) /
      |Real.sin (t / 2)| ^ (1 + 2 * s)) volume (-π) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    exact hint_all.mono_set (fun t ht => ⟨ht.1, ht.2.trans Real.pi_pos⟩)
  have hint_pos : IntervalIntegrable (fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) /
      |Real.sin (t / 2)| ^ (1 + 2 * s)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    exact hint_all.mono_set (fun t ht => ⟨(neg_lt_zero.mpr Real.pi_pos).trans ht.1, ht.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have heven : ∫ t in (-π)..0, ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
      ∫ t in (0 : ℝ)..π, ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s))
      (a := (0 : ℝ)) (b := π)
    simp only [neg_zero, neg_div, Real.cos_neg, Real.sin_neg, abs_neg] at hcomp
    exact hcomp.symm
  rw [heven, ← two_mul]
  have hsub : ∫ t in (0 : ℝ)..π, ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
      2 * ∫ u in (0 : ℝ)..(π / 2), ((Real.cos u) ^ (2 * s - 1) - 1) / (Real.sin u) ^ (1 + 2 * s) := by
    have hcomp := intervalIntegral.mul_integral_comp_mul_left
      (f := fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s))
      (a := (0 : ℝ)) (b := π / 2) (c := (2 : ℝ))
    simp only [mul_zero, show (2 : ℝ) * (π / 2) = π by ring] at hcomp
    rw [← hcomp]
    congr 1
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))]
  rw [hsub]
  ring

private lemma M0_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) : 0 < M0 s := by
  unfold M0
  have hint := integrable_one_sub_U_div hs0 hs1
  have h1 : 0 < ∫ t in Icc (1 : ℝ) 2, (1 - U s t) / |t| ^ (1 + 2 * s) := by
    have hlow : ∀ t ∈ Icc (1 : ℝ) 2,
        (1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / (2 : ℝ) ^ (1 + 2 * s) ≤
          (1 - U s t) / |t| ^ (1 + 2 * s) := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have ht2 : t ≤ 2 := ht.2
      have hUle : U s t ≤ (2 : ℝ) ^ (-(1 - 2 * s) / 2) := by
        rw [U_eq]
        exact rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (by linarith)
      have hnum : 1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2) ≤ 1 - U s t := by linarith
      have hden : |t| ^ (1 + 2 * s) ≤ (2 : ℝ) ^ (1 + 2 * s) := by
        rw [abs_of_pos (by linarith)]
        exact rpow_le_rpow (by linarith) ht2 (by linarith)
      have hpos1 : 0 ≤ 1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2) := by
        have : (2 : ℝ) ^ (-(1 - 2 * s) / 2) ≤ 1 :=
          rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        linarith
      calc (1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / (2 : ℝ) ^ (1 + 2 * s)
          ≤ (1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / |t| ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_left hpos1 (rpow_pos_of_pos (by positivity) _) hden
        _ ≤ (1 - U s t) / |t| ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right hnum (rpow_nonneg (abs_nonneg _) _)
    have hcpos : 0 < (1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / (2 : ℝ) ^ (1 + 2 * s) := by
      have hlt : (2 : ℝ) ^ (-(1 - 2 * s) / 2) < 1 :=
        rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact div_pos (by linarith) (by positivity)
    have hconst_int : ∫ _ in Icc (1 : ℝ) 2,
        ((1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / (2 : ℝ) ^ (1 + 2 * s)) ≤
        ∫ t in Icc (1 : ℝ) 2, (1 - U s t) / |t| ^ (1 + 2 * s) :=
      setIntegral_mono_on (integrableOn_const (hs := by simp)) hint.integrableOn
        measurableSet_Icc hlow
    have hval : ∫ _ in Icc (1 : ℝ) 2,
        ((1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / (2 : ℝ) ^ (1 + 2 * s)) =
        (1 - (2 : ℝ) ^ (-(1 - 2 * s) / 2)) / (2 : ℝ) ^ (1 + 2 * s) := by
      simp
      ring
    linarith
  have hle : ∫ t in Icc (1 : ℝ) 2, (1 - U s t) / |t| ^ (1 + 2 * s) ≤
      ∫ t : ℝ, (1 - U s t) / |t| ^ (1 + 2 * s) := by
    refine setIntegral_le_integral hint (Eventually.of_forall fun t => ?_)
    exact div_nonneg (sub_nonneg.mpr (U_le_one hs1 t)) (rpow_nonneg (abs_nonneg _) _)
  linarith

private lemma four_s_mul_M0 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    4 * s * M0 s = (1 - 2 * s) * D1 s := by
  let G1 : ℝ → ℝ := fun u => (Real.sin u) ^ (-2 * s) * ((Real.cos u) ^ (2 * s) - Real.cos u)
  let G1' : ℝ → ℝ := fun u =>
    -2 * s * (((Real.cos u) ^ (2 * s - 1) - 1) / (Real.sin u) ^ (1 + 2 * s)) +
      (1 - 2 * s) * (Real.sin u) ^ (1 - 2 * s)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt G1 (G1' u) u := by
    intro u hu
    have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcp : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hd1 : HasDerivAt (fun x => (Real.sin x) ^ (-2 * s))
        ((-2 * s) * (Real.sin u) ^ (-2 * s - 1) * Real.cos u) u :=
      ((Real.hasDerivAt_sin u).rpow_const (p := -2 * s) (Or.inl hsp.ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => (Real.cos x) ^ (2 * s) - Real.cos x)
        ((2 * s) * (Real.cos u) ^ (2 * s - 1) * (-Real.sin u) - (-Real.sin u)) u := by
      have ha : HasDerivAt (fun x => (Real.cos x) ^ (2 * s))
          ((2 * s) * (Real.cos u) ^ (2 * s - 1) * (-Real.sin u)) u :=
        ((Real.hasDerivAt_cos u).rpow_const (p := 2 * s) (Or.inl hcp.ne')).congr_deriv (by ring)
      exact ha.sub (Real.hasDerivAt_cos u)
    refine (hd1.mul hd2).congr_deriv ?_
    have hsin1 : (Real.sin u) ^ (-2 * s - 1) = ((Real.sin u) ^ (1 + 2 * s))⁻¹ := by
      rw [← rpow_neg hsp.le]; congr 1; ring
    have hsin2 : (Real.sin u) ^ (-2 * s) * Real.sin u = (Real.sin u) ^ (1 - 2 * s) := by
      rw [← rpow_add_one hsp.ne']; congr 1; ring
    have hsin3 : (Real.sin u) ^ (1 - 2 * s) = (Real.sin u) ^ 2 / (Real.sin u) ^ (1 + 2 * s) := by
      rw [← rpow_natCast (Real.sin u) 2, ← rpow_sub hsp]; congr 1; norm_num; ring
    have hcos1 : (Real.cos u) ^ (2 * s) * Real.cos u = (Real.cos u) ^ (2 * s - 1) * (Real.cos u) ^ 2 := by
      rw [← rpow_add_one hcp.ne', ← rpow_natCast (Real.cos u) 2, ← rpow_add hcp]
      congr 1; norm_num; ring
    have hcos_sq : (Real.cos u) ^ 2 = 1 - (Real.sin u) ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    have hsne : (Real.sin u) ^ (1 + 2 * s) ≠ 0 := (rpow_pos_of_pos hsp _).ne'
    dsimp [G1']
    rw [hsin1]
    have hpart : (Real.sin u) ^ (-2 * s) * (2 * s * Real.cos u ^ (2 * s - 1) * -Real.sin u - -Real.sin u) =
        (-2 * s * Real.cos u ^ (2 * s - 1) + 1) * (Real.sin u) ^ (1 - 2 * s) := by
      rw [← hsin2]; ring
    rw [hpart, hsin3]
    have hpart2 : -2 * s * ((Real.sin u) ^ (1 + 2 * s))⁻¹ * Real.cos u *
        (Real.cos u ^ (2 * s) - Real.cos u) =
        (-2 * s * (Real.cos u ^ (2 * s - 1) * Real.cos u ^ 2 - Real.cos u ^ 2)) /
          (Real.sin u) ^ (1 + 2 * s) := by
      rw [← hcos1]
      field_simp
    rw [hpart2, hcos_sq]
    field_simp
    ring
  have hha : Tendsto G1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : Tendsto (fun u : ℝ => (Real.sin u) ^ (2 - 2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ => (Real.sin u) ^ (2 - 2 * s)) 0 := by
        have h1 : ContinuousAt (fun x : ℝ => x ^ (2 - 2 * s)) (Real.sin 0) :=
          Real.continuousAt_rpow_const (Real.sin 0) (2 - 2 * s) (Or.inr (by linarith))
        exact h1.comp Real.continuous_sin.continuousAt
      have h0 : (Real.sin 0) ^ (2 - 2 * s) = 0 := by
        rw [Real.sin_zero, Real.zero_rpow (by linarith)]
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with u hu
      have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      have hcle : Real.cos u ≤ 1 := Real.cos_le_one u
      have hsub : Real.cos u ≤ (Real.cos u) ^ (2 * s) := by
        conv_lhs => rw [← rpow_one (Real.cos u)]
        exact rpow_le_rpow_of_exponent_ge hcp hcle (by linarith)
      exact mul_nonneg (rpow_nonneg hsp.le _) (sub_nonneg.mpr hsub)
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with u hu
      have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      have hcle : Real.cos u ≤ 1 := Real.cos_le_one u
      have hsub : (Real.cos u) ^ (2 * s) - Real.cos u ≤ (Real.sin u) ^ 2 := by
        have h1 : (Real.cos u) ^ (2 * s) ≤ 1 := rpow_le_one hcp.le hcle (by linarith)
        have h2 : Real.cos u ^ 2 ≤ Real.cos u := by nlinarith
        linarith [Real.sin_sq_add_cos_sq u]
      calc G1 u ≤ (Real.sin u) ^ (-2 * s) * (Real.sin u) ^ 2 :=
            mul_le_mul_of_nonneg_left hsub (rpow_nonneg hsp.le _)
        _ = (Real.sin u) ^ (2 - 2 * s) := by
            rw [← rpow_natCast (Real.sin u) 2, ← rpow_add hsp]; congr 1; norm_num; ring
  have hhb : Tendsto G1 (𝓝[<] (π / 2)) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (Real.sin u) ^ (-2 * s)) (𝓝[<] (π / 2)) (𝓝 1) := by
      have hc : ContinuousAt (fun u : ℝ => (Real.sin u) ^ (-2 * s)) (π / 2) := by
        have ha : ContinuousAt (fun x : ℝ => x ^ (-2 * s)) (Real.sin (π / 2)) :=
          Real.continuousAt_rpow_const _ _ (Or.inl (by simp))
        exact ha.comp Real.continuous_sin.continuousAt
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (π / 2)))
      simpa using ht
    have h2 : Tendsto (fun u : ℝ => (Real.cos u) ^ (2 * s) - Real.cos u) (𝓝[<] (π / 2)) (𝓝 0) := by
      have hc1 : ContinuousAt (fun u : ℝ => (Real.cos u) ^ (2 * s)) (π / 2) := by
        have ha : ContinuousAt (fun x : ℝ => x ^ (2 * s)) (Real.cos (π / 2)) :=
          Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
        exact ha.comp Real.continuous_cos.continuousAt
      have hsub := (hc1.tendsto.sub Real.continuous_cos.continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Iio (π / 2)))
      simpa [Real.cos_pi_div_two, Real.zero_rpow (by linarith : (2 * s) ≠ 0)] using hsub
    have hmul := h1.mul h2
    rw [mul_zero] at hmul
    exact hmul
  have hint1 : IntervalIntegrable (fun u : ℝ => ((Real.cos u) ^ (2 * s - 1) - 1) /
      (Real.sin u) ^ (1 + 2 * s)) volume 0 (π / 2) := by
    have hpos_int : IntegrableOn (fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) /
        |Real.sin (t / 2)| ^ (1 + 2 * s)) (Ioo (0 : ℝ) π) volume :=
      (M0_integrableOn hs0 hs1).mono_set (fun t ht => ⟨(neg_lt_zero.mpr Real.pi_pos).trans ht.1, ht.2⟩)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    have himg : (fun u : ℝ => 2 * u) '' Ioo (0 : ℝ) (π / 2) = Ioo 0 π := by
      ext t; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨by linarith, by linarith⟩,
        fun ht => ⟨t / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hcomp : IntegrableOn (fun u => |(2 : ℝ)| •
        (((Real.cos (2 * u / 2)) ^ (2 * s - 1) - 1) / |Real.sin (2 * u / 2)| ^ (1 + 2 * s)))
        (Ioo (0 : ℝ) (π / 2)) volume :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (f := fun u : ℝ => 2 * u) (f' := fun _ => 2)
        (fun u _ => by simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).hasDerivWithinAt)
        (fun _ _ _ _ h => by linarith)
        (fun t => ((Real.cos (t / 2)) ^ (2 * s - 1) - 1) / |Real.sin (t / 2)| ^ (1 + 2 * s))).mp
        (himg.symm ▸ hpos_int)
    have hhalf : IntegrableOn (fun u => (1 / 2 : ℝ) * (|(2 : ℝ)| •
        (((Real.cos (2 * u / 2)) ^ (2 * s - 1) - 1) / |Real.sin (2 * u / 2)| ^ (1 + 2 * s))))
        (Ioo (0 : ℝ) (π / 2)) volume :=
      hcomp.const_mul (1 / 2 : ℝ)
    refine hhalf.congr_fun (fun u hu => ?_) measurableSet_Ioo
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))]
    ring
  have hint2 : IntervalIntegrable (fun u : ℝ => (Real.sin u) ^ (1 - 2 * s)) volume 0 (π / 2) := by
    have hcont : ContinuousOn (fun u : ℝ => (Real.sin u) ^ (1 - 2 * s)) (Icc 0 (π / 2)) :=
      Real.continuous_sin.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))
    exact hcont.intervalIntegrable_of_Icc (by positivity)
  have hintG' : IntervalIntegrable G1' volume 0 (π / 2) :=
    (hint1.const_mul (-2 * s)).add (hint2.const_mul (1 - 2 * s))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by positivity)
    hderiv hintG' hha hhb
  rw [sub_self] at hftc
  have hsplit : ∫ u in (0 : ℝ)..(π / 2), G1' u =
      -2 * s * (∫ u in (0 : ℝ)..(π / 2), ((Real.cos u) ^ (2 * s - 1) - 1) / (Real.sin u) ^ (1 + 2 * s)) +
      (1 - 2 * s) * (∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (1 - 2 * s)) := by
    dsimp [G1']
    rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  rw [M0_eq_trig hs0 hs1, D1]
  linarith

private lemma three_sub_two_s_mul_D2 {s : ℝ} (hs1 : s < 1 / 2) :
    (3 - 2 * s) * D2 s = 4 * D1 s := by
  let G2 : ℝ → ℝ := fun u => (Real.sin u) ^ (2 - 2 * s) * Real.cos u
  let G2' : ℝ → ℝ := fun u =>
    (3 - 2 * s) * ((Real.sin u) ^ (1 - 2 * s) * (Real.cos u) ^ 2) - (Real.sin u) ^ (1 - 2 * s)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt G2 (G2' u) u := by
    intro u hu
    have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hd1 : HasDerivAt (fun x => (Real.sin x) ^ (2 - 2 * s))
        ((2 - 2 * s) * (Real.sin u) ^ (2 - 2 * s - 1) * Real.cos u) u :=
      ((Real.hasDerivAt_sin u).rpow_const (p := 2 - 2 * s) (Or.inl hsp.ne')).congr_deriv (by ring)
    refine (hd1.mul (Real.hasDerivAt_cos u)).congr_deriv ?_
    have h1 : 2 - 2 * s - 1 = 1 - 2 * s := by ring
    have h2 : (Real.sin u) ^ (2 - 2 * s) * Real.sin u = (Real.sin u) ^ (1 - 2 * s) * (Real.sin u) ^ 2 := by
      rw [← rpow_add_one hsp.ne', ← rpow_natCast (Real.sin u) 2, ← rpow_add hsp]
      congr 1; norm_num; ring
    have h3 : (Real.sin u) ^ 2 = 1 - (Real.cos u) ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    dsimp [G2']
    rw [h1]
    have hneg : (Real.sin u) ^ (2 - 2 * s) * -Real.sin u =
        -(Real.sin u) ^ (1 - 2 * s) * (1 - (Real.cos u) ^ 2) := by
      rw [mul_neg, h2, h3]; ring
    rw [hneg]
    ring
  have hcont : ContinuousOn G2 (Icc 0 (π / 2)) :=
    (Real.continuous_sin.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))).mul
      Real.continuous_cos.continuousOn
  have hintA : IntervalIntegrable (fun u : ℝ => (Real.sin u) ^ (1 - 2 * s) * (Real.cos u) ^ 2)
      volume 0 (π / 2) := by
    have hc : ContinuousOn (fun u : ℝ => (Real.sin u) ^ (1 - 2 * s) * (Real.cos u) ^ 2) (Icc 0 (π / 2)) :=
      (Real.continuous_sin.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))).mul
        (Real.continuous_cos.continuousOn.pow 2)
    exact hc.intervalIntegrable_of_Icc (by positivity)
  have hintB : IntervalIntegrable (fun u : ℝ => (Real.sin u) ^ (1 - 2 * s)) volume 0 (π / 2) := by
    have hc : ContinuousOn (fun u : ℝ => (Real.sin u) ^ (1 - 2 * s)) (Icc 0 (π / 2)) :=
      Real.continuous_sin.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))
    exact hc.intervalIntegrable_of_Icc (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
    hcont hderiv ((hintA.const_mul _).sub hintB)
  have h0 : G2 0 = 0 := by simp [G2, Real.zero_rpow (by linarith : (2 - 2 * s) ≠ 0)]
  have hpi : G2 (π / 2) = 0 := by simp [G2]
  rw [hpi, h0, sub_self] at hftc
  have hsplit : ∫ u in (0 : ℝ)..(π / 2), G2' u =
      (3 - 2 * s) * (∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (1 - 2 * s) * (Real.cos u) ^ 2) -
      (∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (1 - 2 * s)) := by
    dsimp [G2']
    rw [intervalIntegral.integral_sub (hintA.const_mul _) hintB, intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  rw [D1, D2]
  linarith

private lemma D2_eq_circle {s : ℝ} (hs1 : s < 1 / 2) :
    D2 s = ∫ t in (-π)..π, (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
  have hpt : ∀ t ∈ Ioo (0 : ℝ) π,
      (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
        8 * (Real.sin (t / 2)) ^ (1 - 2 * s) * (Real.cos (t / 2)) ^ 2 := by
    intro t ht
    have hsp : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have htrig : 1 - Real.cos (2 * t) = 8 * (Real.sin (t / 2)) ^ 2 * (Real.cos (t / 2)) ^ 2 := by
      have h1 : Real.cos (2 * t) = 1 - 2 * (Real.sin t) ^ 2 := by
        rw [Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq t]
      have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2)
        rwa [show 2 * (t / 2) = t by ring] at this
      rw [h1, h2]
      ring
    rw [htrig, abs_of_pos hsp]
    have hpow : (Real.sin (t / 2)) ^ 2 / (Real.sin (t / 2)) ^ (1 + 2 * s) =
        (Real.sin (t / 2)) ^ (1 - 2 * s) := by
      rw [← rpow_natCast (Real.sin (t / 2)) 2, ← rpow_sub hsp]
      congr 1; norm_num; ring
    calc 8 * Real.sin (t / 2) ^ 2 * Real.cos (t / 2) ^ 2 / Real.sin (t / 2) ^ (1 + 2 * s)
        = 8 * (Real.sin (t / 2) ^ 2 / Real.sin (t / 2) ^ (1 + 2 * s)) * Real.cos (t / 2) ^ 2 := by ring
      _ = 8 * Real.sin (t / 2) ^ (1 - 2 * s) * Real.cos (t / 2) ^ 2 := by rw [hpow]
  have hint_pos_on : IntegrableOn (fun t : ℝ =>
      (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s)) (Ioo 0 π) volume := by
    have hcont : ContinuousOn (fun t : ℝ =>
        8 * (Real.sin (t / 2)) ^ (1 - 2 * s) * (Real.cos (t / 2)) ^ 2) (Icc 0 π) :=
      (continuousOn_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn.rpow_const
        (fun _ _ => Or.inr (by linarith)))).mul
        ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.pow 2)
    have hint' := (hcont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    exact hint'.congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioo
  have hint_pos : IntervalIntegrable (fun t : ℝ =>
      (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s)) volume 0 π := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  have hint_neg : IntervalIntegrable (fun t : ℝ =>
      (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s)) volume (-π) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    have hcomp := integrableOn_neg_Ioo hint_pos_on
    rw [neg_zero] at hcomp
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Ioo
    simp [mul_neg, neg_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have heven : ∫ t in (-π)..0, (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
      ∫ t in (0 : ℝ)..π, (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t => (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s))
      (a := (0 : ℝ)) (b := π)
    simp only [neg_zero, mul_neg, neg_div, Real.cos_neg, Real.sin_neg, abs_neg] at hcomp
    exact hcomp.symm
  rw [heven, ← two_mul]
  have hsub : ∫ t in (0 : ℝ)..π, (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
      16 * ∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (1 - 2 * s) * (Real.cos u) ^ 2 := by
    have heq : ∫ t in (0 : ℝ)..π, (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
        ∫ t in (0 : ℝ)..π, 8 * ((Real.sin (t / 2)) ^ (1 - 2 * s) * (Real.cos (t / 2)) ^ 2) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [hpt t ht]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.mul_integral_comp_mul_left
      (f := fun t => (Real.sin (t / 2)) ^ (1 - 2 * s) * (Real.cos (t / 2)) ^ 2)
      (a := (0 : ℝ)) (b := π / 2) (c := (2 : ℝ))
    simp only [mul_zero, show (2 : ℝ) * (π / 2) = π by ring,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hcomp
    rw [← hcomp]
    ring
  rw [hsub, D2]
  ring

private lemma integrable_sin_half_rpow_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    IntegrableOn (fun t : ℝ => |Real.sin (t / 2)| ^ (-2 * s)) (Ioc (-π) π) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |Real.sin (t / 2)| ^ (-2 * s))
      (volume.restrict (Ioc (-π) π)) :=
    (by measurability : Measurable (fun t : ℝ => |Real.sin (t / 2)| ^ (-2 * s))).aestronglyMeasurable
  have hpow : IntegrableOn (fun t : ℝ => |t| ^ (-2 * s)) (Ioc (-π) π) volume := by
    have hpos : IntegrableOn (fun t : ℝ => t ^ (-2 * s)) (Ioc (0 : ℝ) π) volume := by
      have hi : IntervalIntegrable (fun u : ℝ => u ^ (-2 * s)) volume 0 π :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hi
    have hneg : IntegrableOn (fun t : ℝ => (-t) ^ (-2 * s)) (Ioc (-π) 0) volume := by
      have hioo := hpos.mono_set Ioo_subset_Ioc_self
      have hcomp := integrableOn_neg_Ioo hioo
      rw [neg_zero] at hcomp
      exact hcomp.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hl : IntegrableOn (fun t : ℝ => |t| ^ (-2 * s)) (Ioc (-π) 0) volume :=
      hneg.congr_fun (fun t ht => by rw [abs_of_nonpos ht.2]) measurableSet_Ioc
    have hr : IntegrableOn (fun t : ℝ => |t| ^ (-2 * s)) (Ioc (0 : ℝ) π) volume :=
      hpos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le]
    exact hl.union hr
  refine (hpow.const_mul (π ^ (2 * s))).mono' hmeas ?_
  have hne : ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), t ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht _
    exact ht
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht ht0
  have hpi : 0 < π := Real.pi_pos
  have habs_le : |t| ≤ π := abs_le.mpr ⟨ht.1.le, ht.2⟩
  have habs_pos : 0 < |t| := abs_pos.mpr ht0
  have hj : |t| / π ≤ |Real.sin (t / 2)| := by
    rw [div_le_iff₀ hpi]
    simpa [mul_comm] using abs_le_pi_mul_abs_sin_half habs_le
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  calc |Real.sin (t / 2)| ^ (-2 * s)
      ≤ (|t| / π) ^ (-2 * s) := rpow_le_rpow_of_nonpos (div_pos habs_pos hpi) hj (by linarith)
    _ = π ^ (2 * s) * |t| ^ (-2 * s) := by
        rw [div_rpow habs_pos.le hpi.le, div_eq_mul_inv, ← rpow_neg hpi.le, mul_comm]
        congr 1; congr 1; ring

private lemma A_g_g2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    A s g g2 = (D2 s / 2) * ∫ θ in (-π)..π, g θ * g2 θ := by
  rcases hg with ⟨hc, _, ⟨M, hM, hb⟩, _⟩
  rcases niceOnCircle_g2 with ⟨hc2, hp2, _, ⟨L2, hL2, hl2⟩⟩
  let K : ℝ × ℝ → ℝ := fun z =>
    g z.1 * (g2 z.1 - g2 z.2) / |Real.sin ((z.1 - z.2) / 2)| ^ (1 + 2 * s)
  have hper_sin : Function.Periodic (fun t : ℝ => |Real.sin (t / 2)| ^ (-2 * s)) (2 * π) := by
    intro t
    dsimp only
    have : (t + 2 * π) / 2 = t / 2 + π := by ring
    rw [this, Real.sin_add_pi, abs_neg]
  have hint_sin_shift : ∀ θ : ℝ,
      IntegrableOn (fun ψ : ℝ => |Real.sin ((θ - ψ) / 2)| ^ (-2 * s)) (Ioc (-π) π) volume := by
    intro θ
    have h1 : IntervalIntegrable (fun t : ℝ => |Real.sin (t / 2)| ^ (-2 * s)) volume (-π) (-π + 2 * π) := by
      have heq : (-π : ℝ) + 2 * π = π := by ring
      rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      exact integrable_sin_half_rpow_neg hs0 hs1
    have h2 : IntervalIntegrable (fun t : ℝ => |Real.sin (t / 2)| ^ (-2 * s))
        volume (θ - π) (θ + π) := by
      have hadd : θ + π = (θ - π) + 2 * π := by ring
      rw [hadd]
      exact (hper_sin.intervalIntegrable_iff (t₁ := -π) (t₂ := θ - π)).mp h1
    have h3 := h2.comp_sub_left θ
    simp only [show θ - (θ - π) = π by ring, show θ - (θ + π) = -π by ring] at h3
    have h4 := h3.symm
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])] at h4
  have hint_sin_val : ∀ θ : ℝ,
      ∫ ψ in Ioc (-π) π, |Real.sin ((θ - ψ) / 2)| ^ (-2 * s) =
        ∫ t in Ioc (-π) π, |Real.sin (t / 2)| ^ (-2 * s) := by
    intro θ
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h1 := intervalIntegral.integral_comp_sub_left
      (f := fun t => |Real.sin (t / 2)| ^ (-2 * s)) (a := -π) (b := π) θ
    have hper_eq := hper_sin.intervalIntegral_add_eq (θ - π) (-π)
    have heq1 : θ - -π = (θ - π) + 2 * π := by ring
    have heq2 : (-π : ℝ) + 2 * π = π := by ring
    rw [heq1] at h1
    rw [heq2] at hper_eq
    exact h1.trans hper_eq
  have hK_int : Integrable K ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := by
    have hmeas : AEStronglyMeasurable K
        ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := by
      have hm1 : Measurable g := hc.measurable
      have hm2 : Measurable g2 := hc2.measurable
      unfold K
      exact (by measurability : Measurable (fun z : ℝ × ℝ =>
        g z.1 * (g2 z.1 - g2 z.2) / |Real.sin ((z.1 - z.2) / 2)| ^ (1 + 2 * s))).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    have hK_bound : ∀ θ ψ : ℝ, ‖K (θ, ψ)‖ ≤ M * L2 * |Real.sin ((θ - ψ) / 2)| ^ (-2 * s) := by
      intro θ ψ
      rw [Real.norm_eq_abs]
      dsimp [K]
      rw [abs_div, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      by_cases hs : Real.sin ((θ - ψ) / 2) = 0
      · rw [hs, abs_zero, Real.zero_rpow (by linarith : (1 + 2 * s) ≠ 0), div_zero]
        positivity
      · have hpos : 0 < |Real.sin ((θ - ψ) / 2)| := abs_pos.mpr hs
        have hmul := mul_le_mul (hb θ) (hl2 θ ψ) (abs_nonneg _) hM
        calc |g θ| * |g2 θ - g2 ψ| / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s)
            ≤ M * (L2 * |Real.sin ((θ - ψ) / 2)|) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right hmul (rpow_nonneg hpos.le _)
          _ = M * L2 * |Real.sin ((θ - ψ) / 2)| ^ (-2 * s) := by
              rw [← mul_assoc, mul_div_assoc, self_div_rpow_eq hpos]
              congr 2; ring
    have hK_slice_int : ∀ θ : ℝ, Integrable (fun ψ => K (θ, ψ)) (volume.restrict (Ioc (-π) π)) := by
      intro θ
      refine ((hint_sin_shift θ).const_mul (M * L2)).mono' ?_ (Eventually.of_forall fun ψ => hK_bound θ ψ)
      have hm2 : Measurable g2 := hc2.measurable
      exact (by measurability : Measurable (fun ψ => K (θ, ψ))).aestronglyMeasurable
    refine ⟨Eventually.of_forall hK_slice_int, ?_⟩
    refine (integrableOn_const (C := M * L2 * ∫ t in Ioc (-π) π, |Real.sin (t / 2)| ^ (-2 * s))
      (hs := by simp)).mono' hmeas.norm.integral_prod_right' (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc ∫ ψ in Ioc (-π) π, ‖K (θ, ψ)‖
        ≤ ∫ ψ in Ioc (-π) π, M * L2 * |Real.sin ((θ - ψ) / 2)| ^ (-2 * s) :=
          integral_mono (hK_slice_int θ).norm ((hint_sin_shift θ).const_mul (M * L2)) (fun ψ => hK_bound θ ψ)
      _ = M * L2 * ∫ t in Ioc (-π) π, |Real.sin (t / 2)| ^ (-2 * s) := by
          rw [integral_const_mul, hint_sin_val θ]
  have hA_eq : A s g g2 = (1 / 2) * ∫ θ in (-π)..π, ∫ ψ in (-π)..π, K (θ, ψ) := by
    have hKswap : Integrable (fun z : ℝ × ℝ => K z.swap)
        ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := hK_int.swap
    have hdecomp : ∀ θ ψ : ℝ, (g θ - g ψ) * (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s) =
        K (θ, ψ) + K (ψ, θ) := by
      intro θ ψ
      dsimp [K]
      have hsin : |Real.sin ((ψ - θ) / 2)| = |Real.sin ((θ - ψ) / 2)| := by
        rw [show (ψ - θ) / 2 = -((θ - ψ) / 2) by ring, Real.sin_neg, abs_neg]
      rw [hsin]
      ring
    unfold A
    have hprod_eq : ∫ θ in (-π)..π, ∫ ψ in (-π)..π,
        (g θ - g ψ) * (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s) =
        ∫ z : ℝ × ℝ, (K z + K z.swap)
          ∂((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := by
      rw [integral_prod (fun z => K z + K z.swap) (hK_int.add hKswap)]
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      refine setIntegral_congr_fun measurableSet_Ioc (fun ψ _ => hdecomp θ ψ)
    rw [hprod_eq, integral_add hK_int hKswap, integral_prod_swap K, ← two_mul,
      integral_prod K hK_int]
    have hback : ∫ θ in Ioc (-π) π, ∫ ψ in Ioc (-π) π, K (θ, ψ) =
        ∫ θ in (-π)..π, ∫ ψ in (-π)..π, K (θ, ψ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [hback]
    ring
  rw [hA_eq]
  have hinner : ∀ θ : ℝ, ∫ ψ in (-π)..π, K (θ, ψ) = D2 s * (g θ * g2 θ) := by
    intro θ
    have hK_fac : (fun ψ => K (θ, ψ)) =
        fun ψ => g θ * ((g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s)) := by
      ext ψ; dsimp [K]; ring
    rw [hK_fac, intervalIntegral.integral_const_mul]
    have hper_psi : Function.Periodic
        (fun ψ => (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s)) (2 * π) := by
      intro ψ
      dsimp only
      have h1 : g2 (ψ + 2 * π) = g2 ψ := hp2 ψ
      have h2 : |Real.sin ((θ - (ψ + 2 * π)) / 2)| = |Real.sin ((θ - ψ) / 2)| := by
        rw [show (θ - (ψ + 2 * π)) / 2 = (θ - ψ) / 2 - π by ring, Real.sin_sub_pi, abs_neg]
      rw [h1, h2]
    have hshift : ∫ ψ in (-π)..π, (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s) =
        ∫ t in (-π)..π, (g2 θ - g2 (θ - t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (f := fun ψ => (g2 θ - g2 ψ) / |Real.sin ((θ - ψ) / 2)| ^ (1 + 2 * s))
        (a := -π) (b := π) θ
      have hcongr : ∫ t in (-π)..π, (g2 θ - g2 (θ - t)) / |Real.sin ((θ - (θ - t)) / 2)| ^ (1 + 2 * s) =
          ∫ t in (-π)..π, (g2 θ - g2 (θ - t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) := by
        congr 1; ext t; ring_nf
      have hper_eq := hper_psi.intervalIntegral_add_eq (θ - π) (-π)
      have heq1 : θ - -π = (θ - π) + 2 * π := by ring
      have heq2 : (-π : ℝ) + 2 * π = π := by ring
      rw [heq1] at h1
      rw [heq2] at hper_eq
      exact (h1.trans hper_eq).symm.trans hcongr
    rw [hshift]
    have htrig : ∀ t : ℝ, (g2 θ - g2 (θ - t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
        g2 θ * ((1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s)) +
        Real.cos (2 * θ) * (Real.sin (2 * t) / |Real.sin (t / 2)| ^ (1 + 2 * s)) := by
      intro t
      dsimp [g2]
      have hsin : Real.sin (2 * (θ - t)) =
          Real.sin (2 * θ) * Real.cos (2 * t) - Real.cos (2 * θ) * Real.sin (2 * t) := by
        rw [show 2 * (θ - t) = 2 * θ - 2 * t by ring, Real.sin_sub]
      rw [hsin]
      ring
    have hint_even : IntervalIntegrable
        (fun t : ℝ => (1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s)) volume (-π) π := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      refine (integrableOn_const (C := (8 : ℝ)) (hs := by simp)).mono'
        (by measurability : Measurable (fun t : ℝ => (1 - Real.cos (2 * t)) /
          |Real.sin (t / 2)| ^ (1 + 2 * s))).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      have h1 : 1 - Real.cos (2 * t) = 8 * (Real.sin (t / 2)) ^ 2 * (Real.cos (t / 2)) ^ 2 := by
        have ha : Real.cos (2 * t) = 1 - 2 * (Real.sin t) ^ 2 := by
          rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq t]
        have hb : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
          have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
        rw [ha, hb]; ring
      rw [h1, abs_of_nonneg (by positivity)]
      by_cases hs : Real.sin (t / 2) = 0
      · rw [hs, abs_zero, Real.zero_rpow (by linarith : (1 + 2 * s) ≠ 0), div_zero]; norm_num
      · have hpos : 0 < |Real.sin (t / 2)| := abs_pos.mpr hs
        have hle1 : |Real.sin (t / 2)| ≤ 1 := Real.abs_sin_le_one _
        have hc1 : Real.cos (t / 2) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
        have hpow : |Real.sin (t / 2)| ^ 2 / |Real.sin (t / 2)| ^ (1 + 2 * s) =
            |Real.sin (t / 2)| ^ (1 - 2 * s) := by
          rw [← rpow_natCast |Real.sin (t / 2)| 2, ← rpow_sub hpos]; congr 1; norm_num; ring
        have hle2 : |Real.sin (t / 2)| ^ (1 - 2 * s) ≤ 1 := rpow_le_one hpos.le hle1 (by linarith)
        rw [← sq_abs (Real.sin (t / 2))]
        calc 8 * |Real.sin (t / 2)| ^ 2 * Real.cos (t / 2) ^ 2 / |Real.sin (t / 2)| ^ (1 + 2 * s)
            = 8 * (|Real.sin (t / 2)| ^ 2 / |Real.sin (t / 2)| ^ (1 + 2 * s)) * Real.cos (t / 2) ^ 2 := by ring
          _ = 8 * |Real.sin (t / 2)| ^ (1 - 2 * s) * Real.cos (t / 2) ^ 2 := by rw [hpow]
          _ ≤ 8 * 1 * 1 := by nlinarith [rpow_nonneg hpos.le (1 - 2 * s), sq_nonneg (Real.cos (t / 2))]
          _ = 8 := by ring
    have hint_odd : IntervalIntegrable
        (fun t : ℝ => Real.sin (2 * t) / |Real.sin (t / 2)| ^ (1 + 2 * s)) volume (-π) π := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      refine ((integrable_sin_half_rpow_neg hs0 hs1).const_mul 4).mono'
        (by measurability : Measurable (fun t : ℝ => Real.sin (2 * t) /
          |Real.sin (t / 2)| ^ (1 + 2 * s))).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      by_cases hs : Real.sin (t / 2) = 0
      · rw [hs, abs_zero, Real.zero_rpow (by linarith : (1 + 2 * s) ≠ 0), div_zero]; positivity
      · have hpos : 0 < |Real.sin (t / 2)| := abs_pos.mpr hs
        have hsin2 : |Real.sin (2 * t)| ≤ 4 * |Real.sin (t / 2)| := by
          have ha : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
          have hb : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
            have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
          rw [ha, hb, show 2 * (2 * Real.sin (t / 2) * Real.cos (t / 2)) * Real.cos t =
            4 * Real.sin (t / 2) * (Real.cos (t / 2) * Real.cos t) by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
          have h1 : |Real.cos (t / 2)| * |Real.cos t| ≤ 1 := by
            have := mul_le_mul (Real.abs_cos_le_one (t / 2)) (Real.abs_cos_le_one t) (abs_nonneg _) zero_le_one
            linarith
          nlinarith
        calc |Real.sin (2 * t)| / |Real.sin (t / 2)| ^ (1 + 2 * s)
            ≤ (4 * |Real.sin (t / 2)|) / |Real.sin (t / 2)| ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right hsin2 (rpow_nonneg hpos.le _)
          _ = 4 * |Real.sin (t / 2)| ^ (-2 * s) := by
              rw [mul_div_assoc, self_div_rpow_eq hpos]
              congr 2; ring
    have hodd_zero : ∫ t in (-π)..π, Real.sin (2 * t) / |Real.sin (t / 2)| ^ (1 + 2 * s) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun t => Real.sin (2 * t) / |Real.sin (t / 2)| ^ (1 + 2 * s)) (a := -π) (b := π)
      simp only [neg_neg, mul_neg, neg_div, Real.sin_neg, abs_neg] at hneg
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    have hcongr : ∫ t in (-π)..π, (g2 θ - g2 (θ - t)) / |Real.sin (t / 2)| ^ (1 + 2 * s) =
        ∫ t in (-π)..π, (g2 θ * ((1 - Real.cos (2 * t)) / |Real.sin (t / 2)| ^ (1 + 2 * s)) +
          Real.cos (2 * θ) * (Real.sin (2 * t) / |Real.sin (t / 2)| ^ (1 + 2 * s))) := by
      congr 1; ext t; exact htrig t
    rw [hcongr, intervalIntegral.integral_add (hint_even.const_mul _) (hint_odd.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hodd_zero, mul_zero, add_zero, ← D2_eq_circle hs1]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  ring

private lemma B_push_phi2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    B s (push s g) (phi2 s) = ((M0 s + D2 s) / 2) * ∫ θ in (-π)..π, g θ * g2 θ := by
  rw [phi2, B_push_eq hs0 hs1 hg niceOnCircle_g2, A_g_g2 hs0 hs1 hg]
  ring

private lemma spectral_gap_algebra {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    (M0 s + D2 s) - (2 / (1 - 2 * s) - 1) * M0 s =
      (4 * s / (3 + 2 * s)) * (M0 s + D2 s) := by
  have h1 := four_s_mul_M0 hs0 hs1
  have h2 := three_sub_two_s_mul_D2 hs1
  have hM : M0 s = (1 - 2 * s) / (4 * s) * D1 s := by
    have : 4 * s ≠ 0 := by linarith
    field_simp; linarith
  have hD : D2 s = 4 / (3 - 2 * s) * D1 s := by
    have : 3 - 2 * s ≠ 0 := by linarith
    field_simp; linarith
  rw [hM, hD]
  have ha : 1 - 2 * s ≠ 0 := by linarith
  have hb : 4 * s ≠ 0 := by linarith
  have hc : 3 - 2 * s ≠ 0 := by linarith
  have hd : 3 + 2 * s ≠ 0 := by linarith
  field_simp
  ring

/-! ### Section 5: Critical Lp Pullback, Sobolev Constant, and Numerator Expansion -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f' x) (ha : 0 ≤ f a) :
    ∀ x ∈ Icc a b, 0 ≤ f x := by
  have hmono : MonotoneOn f (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx))
  intro x hx
  exact ha.trans (hmono (left_mem_Icc.mpr hab) hx hx.1)

private lemma integral_one_circle : ∫ _ in (-π)..π, (1 : ℝ) = 2 * π := by
  simp; ring

private lemma integral_sin_circle : ∫ θ in (-π)..π, Real.sin θ = 0 := by
  rw [integral_sin]; simp

private lemma integral_cos_circle : ∫ θ in (-π)..π, Real.cos θ = 0 := by
  rw [integral_cos]; simp

private lemma integral_sin_sq_circle : ∫ θ in (-π)..π, Real.sin θ ^ 2 = π := by
  rw [integral_sin_sq]; simp

private lemma integral_cos_sq_circle : ∫ θ in (-π)..π, Real.cos θ ^ 2 = π := by
  rw [integral_cos_sq]; simp

private lemma integral_sin_mul_cos_circle : ∫ θ in (-π)..π, Real.sin θ * Real.cos θ = 0 := by
  rw [integral_sin_mul_cos₁]; simp

private lemma integral_g2_circle : ∫ θ in (-π)..π, g2 θ = 0 := by
  unfold g2
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.sin) (a := -π) (b := π) (c := (2 : ℝ))
  rw [integral_sin, show (2 : ℝ) * -π = -(2 * π) by ring, Real.cos_neg, sub_self] at h
  linarith

private lemma integral_g2_sq_circle : ∫ θ in (-π)..π, g2 θ ^ 2 = π := by
  unfold g2
  have h := intervalIntegral.mul_integral_comp_mul_left (f := fun x => Real.sin x ^ 2)
    (a := -π) (b := π) (c := (2 : ℝ))
  rw [integral_sin_sq] at h
  have hs1 : Real.sin (2 * -π) = 0 := by
    rw [show (2 : ℝ) * -π = -(2 * π) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have hs2 : Real.sin (2 * π) = 0 := Real.sin_two_pi
  rw [hs1, hs2] at h
  linarith

private lemma integral_cos_mul_g2_circle : ∫ θ in (-π)..π, Real.cos θ * g2 θ = 0 := by
  have heq : (fun θ : ℝ => Real.cos θ * g2 θ) = fun θ => 2 * (Real.sin θ * Real.cos θ ^ 2) := by
    ext θ; unfold g2; rw [Real.sin_two_mul]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_sin_mul_cos_sq]
  simp

private lemma integral_sin_mul_g2_circle : ∫ θ in (-π)..π, Real.sin θ * g2 θ = 0 := by
  have heq : (fun θ : ℝ => Real.sin θ * g2 θ) = fun θ => 2 * (Real.sin θ ^ 2 * Real.cos θ) := by
    ext θ; unfold g2; rw [Real.sin_two_mul]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_sin_sq_mul_cos]
  simp

private lemma push_continuous {s : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (push s g) :=
  (hg.comp (continuous_const.mul Real.continuous_arctan)).mul (U_continuous s)

private lemma U_rpow_crit {s : ℝ} (hs1 : s < 1 / 2) (x : ℝ) :
    U s x ^ (2 / (1 - 2 * s)) = (1 + x ^ 2)⁻¹ := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hne : 1 - 2 * s ≠ 0 := by linarith
  rw [U_eq, ← rpow_mul hpos.le,
    show -(1 - 2 * s) / 2 * (2 / (1 - 2 * s)) = -1 by field_simp, rpow_neg_one]

private lemma integrable_abs_push_rpow {s : ℝ} (hs1 : s < 1 / 2)
    {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    Integrable (fun x : ℝ => |push s g x| ^ (2 / (1 - 2 * s))) volume := by
  rcases hg with ⟨hc, _, ⟨M, hM, hb⟩, _⟩
  have hp : 0 < 2 / (1 - 2 * s) := div_pos (by norm_num) (by linarith)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |push s g x| ^ (2 / (1 - 2 * s))) volume :=
    ((push_continuous hc).abs.rpow_const (fun _ => Or.inr hp.le)).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul (M ^ (2 / (1 - 2 * s)))).mono' hmeas
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
    push, abs_mul, abs_of_pos (U_pos s x), mul_rpow (abs_nonneg _) (U_pos s x).le,
    U_rpow_crit hs1 x]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hb _) hp.le) (by positivity)

private lemma integral_abs_push_rpow {s : ℝ} (hs1 : s < 1 / 2) (g : ℝ → ℝ) :
    ∫ x : ℝ, |push s g x| ^ (2 / (1 - 2 * s)) =
      (1 / 2) * ∫ θ in (-π)..π, |g θ| ^ (2 / (1 - 2 * s)) := by
  rw [integral_stereographic]
  have hcongr : ∫ t in (-π)..π, (1 / (2 * Real.cos (t / 2) ^ 2)) *
      |push s g (Real.tan (t / 2))| ^ (2 / (1 - 2 * s)) =
      ∫ t in (-π)..π, (1 / 2) * |g t| ^ (2 / (1 - 2 * s)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have hc : 0 < Real.cos (t / 2) := cos_half_pos ht
    have hne : 1 - 2 * s ≠ 0 := by linarith
    rw [push_tan_half s g ht, abs_mul, abs_of_pos (rpow_pos_of_pos hc _),
      mul_rpow (abs_nonneg _) (rpow_nonneg hc.le _), ← rpow_mul hc.le,
      show (1 - 2 * s) * (2 / (1 - 2 * s)) = 2 by field_simp, rpow_two]
    have hc2 : Real.cos (t / 2) ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul]

private lemma memLp_and_eLpNorm_push {s : ℝ} (hs1 : s < 1 / 2)
    {g : ℝ → ℝ} (hg : NiceOnCircle g) :
    MemLp (push s g) (criticalExponent s) volume ∧
    (eLpNorm (push s g) (criticalExponent s) volume).toReal ^ 2 =
      ((1 / 2) * ∫ θ in (-π)..π, |g θ| ^ (2 / (1 - 2 * s))) ^ (1 - 2 * s) := by
  set p : ℝ := 2 / (1 - 2 * s)
  have hp : 0 < p := div_pos (by norm_num) (by linarith)
  have hcrit0 : criticalExponent s ≠ 0 := by
    unfold criticalExponent
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  have hcritTop : criticalExponent s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcritReal : (criticalExponent s).toReal = p := ENNReal.toReal_ofReal hp.le
  have hint := integrable_abs_push_rpow hs1 hg
  have hnn : ∀ x : ℝ, 0 ≤ |push s g x| ^ p := fun x => rpow_nonneg (abs_nonneg _) _
  have hI_nn : 0 ≤ ∫ x : ℝ, |push s g x| ^ p := integral_nonneg hnn
  have hlint : ∫⁻ x : ℝ, ‖push s g x‖ₑ ^ p = ENNReal.ofReal (∫ x : ℝ, |push s g x| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    refine lintegral_congr (fun x => ?_)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have heLp : eLpNorm (push s g) (criticalExponent s) volume =
      ENNReal.ofReal ((∫ x : ℝ, |push s g x| ^ p) ^ (1 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hcrit0 hcritTop, hcritReal, hlint,
      ENNReal.ofReal_rpow_of_nonneg hI_nn (by positivity)]
  refine ⟨⟨(push_continuous hg.1).aestronglyMeasurable, heLp ▸ ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [heLp, ENNReal.toReal_ofReal (rpow_nonneg hI_nn _), ← rpow_natCast,
    ← rpow_mul hI_nn, integral_abs_push_rpow hs1 g]
  congr 1
  have hne : 1 - 2 * s ≠ 0 := by linarith
  dsimp [p]
  field_simp

private lemma B_U_U {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    B s (U s) (U s) = π * M0 s := by
  have hU : U s = push s (fun _ => 1) := by ext x; simp [push]
  rw [hU, B_push_eq hs0 hs1 (niceOnCircle_const 1) (niceOnCircle_const 1)]
  have hA0 : A s (fun _ => 1) (fun _ => 1) = 0 := by simp [A]
  rw [hA0, zero_add]
  simp only [mul_one, integral_one_circle]
  ring

private lemma B_U_phi2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    B s (U s) (phi2 s) = 0 := by
  have hU : U s = push s (fun _ => 1) := by ext x; simp [push]
  rw [hU, B_push_phi2 hs0 hs1 (niceOnCircle_const 1)]
  simp only [one_mul, integral_g2_circle, mul_zero]

private lemma B_phi2_phi2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    B s (phi2 s) (phi2 s) = (π / 2) * (M0 s + D2 s) := by
  have h := B_push_phi2 hs0 hs1 niceOnCircle_g2
  change B s (phi2 s) (phi2 s) = ((M0 s + D2 s) / 2) * ∫ θ in (-π)..π, g2 θ * g2 θ at h
  rw [h]
  have hsq : (fun θ : ℝ => g2 θ * g2 θ) = fun θ => g2 θ ^ 2 := by ext θ; ring
  rw [hsq, integral_g2_sq_circle]
  ring

private lemma B_phi2_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    0 < B s (phi2 s) (phi2 s) := by
  rw [B_phi2_phi2 hs0 hs1]
  have hM : 0 < M0 s := M0_pos hs0 hs1
  have hD1 : 0 < D1 s := by
    have h4 := four_s_mul_M0 hs0 hs1
    have : 0 < (1 - 2 * s) * D1 s := by nlinarith
    have h12 : 0 < 1 - 2 * s := by linarith
    nlinarith
  have hD2 : 0 < D2 s := by
    have h3 := three_sub_two_s_mul_D2 hs1
    have : 0 < 3 - 2 * s := by linarith
    nlinarith
  have hpi : 0 < π := Real.pi_pos
  positivity

private lemma sobolevConstant_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    sobolevConstant s = (π * M0 s) / π ^ (1 - 2 * s) := by
  unfold sobolevConstant
  have hU : bubble s 1 0 1 = push s (fun _ => 1) := by ext x; simp [push, U]
  have hU' : bubble s 1 0 1 = U s := rfl
  rw [hU, (energy_push_eq hs0 hs1 (niceOnCircle_const 1)).2.2.1, ← hU, hU', B_U_U hs0 hs1,
    ← hU', hU, (memLp_and_eLpNorm_push hs1 (niceOnCircle_const 1)).2]
  simp only [abs_one, Real.one_rpow, integral_one_circle]
  congr 2
  ring

private lemma rpow_taylor_lower {p : ℝ} (hp : 2 < p) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ t : ℝ, |t| ≤ 1 / 2 →
      1 + p * t + (p * (p - 1) / 2) * t ^ 2 - C1 * |t| ^ 3 ≤ (1 + t) ^ p := by
  let M : ℝ := |p - 2| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3))
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (le_max_of_le_left (by positivity))
  let C1 : ℝ := p * (p - 1) * M
  have hC1 : 0 ≤ C1 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM
  refine ⟨C1, hC1, fun t ht => ?_⟩
  have hmvt_pow : ∀ u : ℝ, |u| ≤ 1 / 2 → |(1 + u) ^ (p - 2) - 1| ≤ M * |u| := by
    intro u hu
    have hdiff : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
        HasDerivAt (fun y : ℝ => y ^ (p - 2)) ((p - 2) * x ^ (p - 3)) x := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hd := Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx0)
      simpa [show p - 2 - 1 = p - 3 by ring] using hd
    have hbound : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), ‖(p - 2) * x ^ (p - 3)‖ ≤ M := by
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hxpos _)]
      have hxmax : x ^ (p - 3) ≤ max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3)) := by
        rcases le_total 0 (p - 3) with h3 | h3
        · exact le_max_of_le_right (rpow_le_rpow hxpos.le hx.2 h3)
        · exact le_max_of_le_left (rpow_le_rpow_of_nonpos (by norm_num) hx.1 h3)
      exact mul_le_mul_of_nonneg_left hxmax (abs_nonneg _)
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hdiff x hx).hasDerivWithinAt) hbound (convex_Icc _ _)
      (show (1 : ℝ) ∈ Icc (1 / 2) (3 / 2) by constructor <;> norm_num)
      (show (1 + u : ℝ) ∈ Icc (1 / 2) (3 / 2) by
        constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2])
    simpa [Real.norm_eq_abs, Real.one_rpow] using hm
  rcases le_total 0 t with ht0 | ht0
  · let F : ℝ → ℝ := fun x =>
      (1 + x) ^ p - (1 + p * x + (p * (p - 1) / 2) * x ^ 2 - C1 * x ^ 3)
    let F' : ℝ → ℝ := fun x =>
      p * ((1 + x) ^ (p - 1) - 1 - (p - 1) * x) + 3 * C1 * x ^ 2
    let F'' : ℝ → ℝ := fun x =>
      p * (p - 1) * ((1 + x) ^ (p - 2) - 1) + 6 * C1 * x
    have hF' : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt F (F' x) x := by
      intro x hx
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun y : ℝ => (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
        have := ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl hpos.ne')
        exact this.congr_deriv (by simp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun y : ℝ => 1 + p * y + (p * (p - 1) / 2) * y ^ 2 - C1 * y ^ 3)
          (p + p * (p - 1) * x - 3 * C1 * x ^ 2) x := by
        have ha : HasDerivAt (fun y : ℝ => 1 + p * y) p x := by
          simpa using ((hasDerivAt_id x).const_mul p).const_add 1
        have hb : HasDerivAt (fun y : ℝ => (p * (p - 1) / 2) * y ^ 2) (p * (p - 1) * x) x := by
          have := ((hasDerivAt_pow 2 x).const_mul (p * (p - 1) / 2))
          exact this.congr_deriv (by ring)
        have hc : HasDerivAt (fun y : ℝ => C1 * y ^ 3) (3 * C1 * x ^ 2) x := by
          have := ((hasDerivAt_pow 3 x).const_mul C1)
          exact this.congr_deriv (by ring)
        exact (ha.add hb).sub hc
      exact (hd1.sub hd2).congr_deriv (by dsimp [F']; ring)
    have hF'' : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt F' (F'' x) x := by
      intro x hx
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun y : ℝ => (1 + y) ^ (p - 1)) ((p - 1) * (1 + x) ^ (p - 2)) x := by
        have := ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := p - 1) (Or.inl hpos.ne')
        exact this.congr_deriv (by simp only [id_eq]; rw [show p - 1 - 1 = p - 2 by ring]; ring)
      have hd2 : HasDerivAt (fun y : ℝ => (1 + y) ^ (p - 1) - 1 - (p - 1) * y)
          ((p - 1) * (1 + x) ^ (p - 2) - (p - 1)) x := by
        have hlin : HasDerivAt (fun y : ℝ => (p - 1) * y) (p - 1) x := by
          simpa using (hasDerivAt_id x).const_mul (p - 1)
        exact (hd1.sub_const 1).sub hlin
      have hd3 : HasDerivAt (fun y : ℝ => 3 * C1 * y ^ 2) (6 * C1 * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (3 * C1)
        exact this.congr_deriv (by ring)
      exact ((hd2.const_mul p).add hd3).congr_deriv (by dsimp [F'']; ring)
    have hF''_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F'' x := by
      intro x hx
      have habsx : |x| ≤ 1 / 2 := by rw [abs_of_nonneg hx.1]; exact hx.2
      have hm := hmvt_pow x habsx
      rw [abs_of_nonneg hx.1, abs_le] at hm
      dsimp [F'', C1]
      have hpp : 0 ≤ p * (p - 1) := by nlinarith
      nlinarith [hm.1, hx.1]
    have hF'_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F' x :=
      nonneg_of_hasDerivAt_nonneg (by norm_num) hF'' hF''_nn (by simp [F'])
    have hF_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F x :=
      nonneg_of_hasDerivAt_nonneg (by norm_num) hF' hF'_nn (by simp [F])
    have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht0, by linarith [(abs_le.mp ht).2]⟩
    have hres := hF_nn t ht_mem
    dsimp [F] at hres
    rw [abs_of_nonneg ht0]
    linarith
  · let F : ℝ → ℝ := fun x =>
      (1 - x) ^ p - (1 - p * x + (p * (p - 1) / 2) * x ^ 2 - C1 * x ^ 3)
    let F' : ℝ → ℝ := fun x =>
      -p * ((1 - x) ^ (p - 1) - 1 + (p - 1) * x) + 3 * C1 * x ^ 2
    let F'' : ℝ → ℝ := fun x =>
      p * (p - 1) * ((1 - x) ^ (p - 2) - 1) + 6 * C1 * x
    have hF' : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt F (F' x) x := by
      intro x hx
      have hpos : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y : ℝ => (1 - y) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
        have := ((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (p := p) (Or.inl hpos.ne')
        exact this.congr_deriv (by simp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun y : ℝ => 1 - p * y + (p * (p - 1) / 2) * y ^ 2 - C1 * y ^ 3)
          (-p + p * (p - 1) * x - 3 * C1 * x ^ 2) x := by
        have ha : HasDerivAt (fun y : ℝ => 1 - p * y) (-p) x := by
          simpa using ((hasDerivAt_id x).const_mul p).const_sub 1
        have hb : HasDerivAt (fun y : ℝ => (p * (p - 1) / 2) * y ^ 2) (p * (p - 1) * x) x := by
          have := (hasDerivAt_pow 2 x).const_mul (p * (p - 1) / 2)
          exact this.congr_deriv (by ring)
        have hc : HasDerivAt (fun y : ℝ => C1 * y ^ 3) (3 * C1 * x ^ 2) x := by
          have := (hasDerivAt_pow 3 x).const_mul C1
          exact this.congr_deriv (by ring)
        exact (ha.add hb).sub hc
      exact (hd1.sub hd2).congr_deriv (by dsimp [F']; ring)
    have hF'' : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt F' (F'' x) x := by
      intro x hx
      have hpos : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y : ℝ => (1 - y) ^ (p - 1)) (-(p - 1) * (1 - x) ^ (p - 2)) x := by
        have := ((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (p := p - 1) (Or.inl hpos.ne')
        exact this.congr_deriv (by simp only [id_eq]; rw [show p - 1 - 1 = p - 2 by ring]; ring)
      have hd2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (p - 1) - 1 + (p - 1) * y)
          (-(p - 1) * (1 - x) ^ (p - 2) + (p - 1)) x := by
        have hlin : HasDerivAt (fun y : ℝ => (p - 1) * y) (p - 1) x := by
          simpa using (hasDerivAt_id x).const_mul (p - 1)
        exact (hd1.sub_const 1).add hlin
      have hd3 : HasDerivAt (fun y : ℝ => 3 * C1 * y ^ 2) (6 * C1 * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (3 * C1)
        exact this.congr_deriv (by ring)
      exact ((hd2.const_mul (-p)).add hd3).congr_deriv (by dsimp [F'']; ring)
    have hF''_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F'' x := by
      intro x hx
      have habsx : |-x| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2
      have hm := hmvt_pow (-x) habsx
      rw [abs_neg, abs_of_nonneg hx.1, show 1 + -x = 1 - x by ring, abs_le] at hm
      dsimp [F'', C1]
      have hpp : 0 ≤ p * (p - 1) := by nlinarith
      nlinarith [hm.1, hx.1]
    have hF'_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F' x :=
      nonneg_of_hasDerivAt_nonneg (by norm_num) hF'' hF''_nn (by simp [F'])
    have hF_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F x :=
      nonneg_of_hasDerivAt_nonneg (by norm_num) hF' hF'_nn (by simp [F])
    have ht_mem : -t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [(abs_le.mp ht).1]⟩
    have hres := hF_nn (-t) ht_mem
    dsimp [F] at hres
    rw [show 1 - -t = 1 + t by ring] at hres
    rw [abs_of_nonpos ht0]
    linarith

private lemma one_add_rpow_lower {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 ≤ u) :
    1 + q * u - (q / 2) * u ^ 2 ≤ (1 + u) ^ q := by
  let H : ℝ → ℝ := fun x => (1 + x) ^ q - (1 + q * x - (q / 2) * x ^ 2)
  let H' : ℝ → ℝ := fun x => q * ((1 + x) ^ (q - 1) - (1 - x))
  have hH' : ∀ x ∈ Icc (0 : ℝ) u, HasDerivAt H (H' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun y : ℝ => (1 + y) ^ q) (q * (1 + x) ^ (q - 1)) x := by
      have := ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := q) (Or.inl hpos.ne')
      exact this.congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun y : ℝ => 1 + q * y - (q / 2) * y ^ 2) (q - q * x) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + q * y) q x := by
        simpa using ((hasDerivAt_id x).const_mul q).const_add 1
      have hb : HasDerivAt (fun y : ℝ => (q / 2) * y ^ 2) (q * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (q / 2)
        exact this.congr_deriv (by ring)
      exact ha.sub hb
    exact (hd1.sub hd2).congr_deriv (by dsimp [H']; ring)
  have hH'_nn : ∀ x ∈ Icc (0 : ℝ) u, 0 ≤ H' x := by
    intro x hx
    have h1x : 1 ≤ 1 + x := by linarith [hx.1]
    have hpow : (1 + x) ^ (-1 : ℝ) ≤ (1 + x) ^ (q - 1) :=
      rpow_le_rpow_of_exponent_le h1x (by linarith)
    rw [rpow_neg_one] at hpow
    have hinv' : 1 - x ≤ (1 + x)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + x)]
      nlinarith
    dsimp [H']
    nlinarith
  have hres := nonneg_of_hasDerivAt_nonneg hu hH' hH'_nn (by simp [H]) u (right_mem_Icc.mpr hu)
  dsimp [H] at hres
  linarith

private noncomputable def gEps (ε θ : ℝ) : ℝ :=
  1 + ε * g2 θ

private noncomputable def fEps (s ε : ℝ) : ℝ → ℝ :=
  push s (gEps ε)

private lemma niceOnCircle_gEps (ε : ℝ) : NiceOnCircle (gEps ε) :=
  niceOnCircle_add (niceOnCircle_const 1) (niceOnCircle_smul ε niceOnCircle_g2)

private lemma fEps_eq (s ε : ℝ) : fEps s ε = fun x => U s x + ε * phi2 s x := by
  ext x; simp [fEps, gEps, push, phi2, U, add_mul, mul_assoc]

private lemma energy_fEps {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (ε : ℝ) :
    energy s (fEps s ε) < ⊤ ∧
    (energy s (fEps s ε)).toReal = π * M0 s + ε ^ 2 * B s (phi2 s) (phi2 s) := by
  have hE := energy_push_eq hs0 hs1 (niceOnCircle_gEps ε)
  refine ⟨hE.2.1, ?_⟩
  rw [fEps, hE.2.2.1, ← fEps]
  have hU : U s = push s (fun _ => 1) := by ext x; simp [push]
  have h1 : NiceOnCircle (fun _ => (1 : ℝ)) := niceOnCircle_const 1
  have h2 : NiceOnCircle (fun θ => ε * g2 θ) := niceOnCircle_smul ε niceOnCircle_g2
  have hsm : push s (fun θ => ε * g2 θ) = fun x => ε * phi2 s x := by
    ext x; simp [push, phi2]; ring
  have hpush : fEps s ε = fun x => push s (fun _ => 1) x + push s (fun θ => ε * g2 θ) x := by
    ext x; simp [fEps, gEps, push, add_mul]
  have hL1 := B_push_add_left hs0 hs1 h1 h2 (niceOnCircle_gEps ε)
  have hL2 := B_push_add_left hs0 hs1 h1 h2 h1
  have hL3 := B_push_add_left hs0 hs1 h1 h2 h2
  change B s (fun x => push s (fun _ => 1) x + push s (fun θ => ε * g2 θ) x) (fEps s ε) =
    B s (push s (fun _ => 1)) (fEps s ε) + B s (push s (fun θ => ε * g2 θ)) (fEps s ε) at hL1
  rw [← hpush] at hL1 hL2 hL3
  rw [hL1, B_symm s (push s (fun _ => 1)), B_symm s (push s (fun θ => ε * g2 θ)),
    hL2, hL3, hsm, ← hU, B_smul_left, B_smul_left, B_symm s (U s) (fun x => ε * phi2 s x),
    B_smul_left, B_symm s (phi2 s) (fun x => ε * phi2 s x), B_smul_left,
    B_symm s (phi2 s) (U s), B_U_U hs0 hs1, B_U_phi2 hs0 hs1]
  ring

private lemma numerator_upper_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ C_num : ℝ, 0 ≤ C_num ∧ ∃ ε_num : ℝ, 0 < ε_num ∧ ∀ ε ∈ Ioo (0 : ℝ) ε_num,
      (energy s (fEps s ε)).toReal -
        sobolevConstant s * (eLpNorm (fEps s ε) (criticalExponent s) volume).toReal ^ 2 ≤
        ε ^ 2 * (4 * s / (3 + 2 * s)) * B s (phi2 s) (phi2 s) + C_num * ε ^ 3 := by
  set p : ℝ := 2 / (1 - 2 * s)
  have hp2 : 2 < p := by
    dsimp [p]
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * s)]
    linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨C1, hC1, hT⟩ := rpow_taylor_lower hp2
  let α2 : ℝ := p * (p - 1) / 4
  have hα2 : 0 < α2 := by dsimp [α2]; nlinarith
  let ε_num : ℝ := min (1 / 2) (α2 / (2 * (C1 + 1)))
  have hε_num : 0 < ε_num := lt_min (by norm_num) (by positivity)
  let q : ℝ := 1 - 2 * s
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  let C_lp : ℝ := q * C1 + (q / 2) * α2 ^ 2 * ε_num
  have hC_lp : 0 ≤ C_lp := by positivity
  let C_num : ℝ := π * M0 s * C_lp
  have hC_num : 0 ≤ C_num := by
    have := M0_pos hs0 hs1
    have := Real.pi_pos
    positivity
  refine ⟨C_num, hC_num, ε_num, hε_num, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε_half : ε ≤ 1 / 2 := hε.2.le.trans (min_le_left _ _)
  have hε_small : ε ≤ α2 / (2 * (C1 + 1)) := hε.2.le.trans (min_le_right _ _)
  have hInt_lower : π * (1 + α2 * ε ^ 2 - C1 * ε ^ 3) ≤
      (1 / 2) * ∫ θ in (-π)..π, |gEps ε θ| ^ p := by
    have hpt : ∀ θ ∈ Icc (-π) π,
        1 + p * (ε * g2 θ) + (p * (p - 1) / 2) * (ε * g2 θ) ^ 2 - C1 * ε ^ 3 ≤
          |gEps ε θ| ^ p := by
      intro θ _
      have hsin1 : |g2 θ| ≤ 1 := Real.abs_sin_le_one _
      have harg : |ε * g2 θ| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hε0]
        nlinarith
      have hgpos : 0 < gEps ε θ := by
        dsimp [gEps]
        linarith [(abs_le.mp harg).1]
      rw [abs_of_pos hgpos]
      have h1 := hT (ε * g2 θ) harg
      have hcube : |ε * g2 θ| ^ 3 ≤ ε ^ 3 := by
        rw [abs_mul, abs_of_pos hε0, mul_pow]
        have h3 : |g2 θ| ^ 3 ≤ 1 := by
          have h0 := abs_nonneg (g2 θ)
          have h2 : |g2 θ| ^ 2 ≤ 1 := by nlinarith
          nlinarith
        nlinarith [pow_nonneg hε0.le 3]
      dsimp [gEps]
      nlinarith
    have hint_lhs : IntervalIntegrable (fun θ : ℝ =>
        1 + p * (ε * g2 θ) + (p * (p - 1) / 2) * (ε * g2 θ) ^ 2 - C1 * ε ^ 3) volume (-π) π := by
      have hc : Continuous (fun θ : ℝ =>
          1 + p * (ε * g2 θ) + (p * (p - 1) / 2) * (ε * g2 θ) ^ 2 - C1 * ε ^ 3) := by
        unfold g2; fun_prop
      exact hc.intervalIntegrable _ _
    have hint_rhs : IntervalIntegrable (fun θ : ℝ => |gEps ε θ| ^ p) volume (-π) π := by
      have hc : Continuous (fun θ : ℝ => |gEps ε θ| ^ p) :=
        ((niceOnCircle_gEps ε).1.abs).rpow_const (fun _ => Or.inr hp0.le)
      exact hc.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs hint_rhs hpt
    have hval : ∫ θ in (-π)..π,
        (1 + p * (ε * g2 θ) + (p * (p - 1) / 2) * (ε * g2 θ) ^ 2 - C1 * ε ^ 3) =
        2 * π * (1 + α2 * ε ^ 2 - C1 * ε ^ 3) := by
      have hc1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-π) π := continuous_const.intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun θ : ℝ => p * ε * g2 θ) volume (-π) π :=
        (continuous_const.mul (niceOnCircle_g2.1)).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun θ : ℝ => (p * (p - 1) / 2 * ε ^ 2) * g2 θ ^ 2) volume (-π) π :=
        (continuous_const.mul (niceOnCircle_g2.1.pow 2)).intervalIntegrable _ _
      have hc4 : IntervalIntegrable (fun _ : ℝ => C1 * ε ^ 3) volume (-π) π :=
        continuous_const.intervalIntegrable _ _
      have hrew : (fun θ : ℝ => 1 + p * (ε * g2 θ) + (p * (p - 1) / 2) * (ε * g2 θ) ^ 2 - C1 * ε ^ 3) =
          fun θ => (1 + p * ε * g2 θ + (p * (p - 1) / 2 * ε ^ 2) * g2 θ ^ 2) - C1 * ε ^ 3 := by
        ext θ; ring
      rw [hrew, intervalIntegral.integral_sub ((hc1.add hc2).add hc3) hc4,
        intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_circle, integral_g2_circle, integral_g2_sq_circle, intervalIntegral.integral_const]
      simp only [smul_eq_mul, sub_neg_eq_add]
      dsimp [α2]
      ring
    linarith
  let u : ℝ := α2 * ε ^ 2 - C1 * ε ^ 3
  have hu_nn : 0 ≤ u := by
    have hCε : C1 * ε ≤ α2 / 2 := by
      have h1 : (C1 + 1) * ε ≤ α2 / 2 := by
        have := mul_le_mul_of_nonneg_left hε_small (by linarith : (0 : ℝ) ≤ 2 * (C1 + 1))
        have hsimp : 2 * (C1 + 1) * (α2 / (2 * (C1 + 1))) = α2 := by field_simp
        linarith
      nlinarith
    dsimp [u]
    nlinarith [sq_nonneg ε]
  have hu_le : u ≤ α2 * ε ^ 2 := by
    dsimp [u]
    nlinarith [pow_nonneg hε0.le 3]
  have hnorm_lower : π ^ q * (1 + ((p - 1) / 2) * ε ^ 2 - C_lp * ε ^ 3) ≤
      (eLpNorm (fEps s ε) (criticalExponent s) volume).toReal ^ 2 := by
    rw [fEps, (memLp_and_eLpNorm_push hs1 (niceOnCircle_gEps ε)).2]
    have hpi : 0 < π := Real.pi_pos
    have hInt_u : π * (1 + u) ≤ (1 / 2) * ∫ θ in (-π)..π, |gEps ε θ| ^ p := by
      have hu_eq : 1 + u = 1 + α2 * ε ^ 2 - C1 * ε ^ 3 := by dsimp [u]; ring
      rwa [hu_eq]
    have h1 : (π * (1 + u)) ^ q ≤ ((1 / 2) * ∫ θ in (-π)..π, |gEps ε θ| ^ p) ^ q :=
      rpow_le_rpow (by positivity) hInt_u hq0.le
    rw [mul_rpow hpi.le (by linarith)] at h1
    have h2 := one_add_rpow_lower hq0 hq1 hu_nn
    have h3 : 1 + ((p - 1) / 2) * ε ^ 2 - C_lp * ε ^ 3 ≤ 1 + q * u - (q / 2) * u ^ 2 := by
      have hqα : q * α2 = (p - 1) / 2 := by
        dsimp [q, α2, p]
        have hne : 1 - 2 * s ≠ 0 := by linarith
        field_simp
        ring
      have hqu : q * u = (p - 1) / 2 * ε ^ 2 - q * C1 * ε ^ 3 := by
        dsimp [u]; linear_combination ε ^ 2 * hqα
      have hu2 : u ^ 2 ≤ α2 ^ 2 * ε ^ 4 := by
        have hsq : u ^ 2 ≤ (α2 * ε ^ 2) ^ 2 := sq_le_sq' (by linarith) hu_le
        linarith
      have hε4 : ε ^ 4 ≤ ε_num * ε ^ 3 := by
        have : ε ^ 4 = ε * ε ^ 3 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hε.2.le (pow_nonneg hε0.le 3)
      have hquad : (q / 2) * u ^ 2 ≤ (q / 2) * α2 ^ 2 * ε_num * ε ^ 3 := by
        have ha : u ^ 2 ≤ α2 ^ 2 * (ε_num * ε ^ 3) :=
          hu2.trans (mul_le_mul_of_nonneg_left hε4 (sq_nonneg α2))
        have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ q / 2)
        linarith
      dsimp [C_lp]
      linarith
    exact (mul_le_mul_of_nonneg_left (h3.trans h2) (rpow_nonneg hpi.le q)).trans h1
  rw [(energy_fEps hs0 hs1 ε).2, sobolevConstant_eq hs0 hs1]
  have hpiq_pos : 0 < π ^ q := rpow_pos_of_pos Real.pi_pos q
  have hSpos : 0 ≤ (π * M0 s) / π ^ q := div_nonneg (mul_nonneg Real.pi_pos.le (M0_pos hs0 hs1).le) hpiq_pos.le
  have hmul : (π * M0 s) / π ^ q * (π ^ q * (1 + ((p - 1) / 2) * ε ^ 2 - C_lp * ε ^ 3)) ≤
      (π * M0 s) / π ^ q * (eLpNorm (fEps s ε) (criticalExponent s) volume).toReal ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_lower hSpos
  have hcancel : (π * M0 s) / π ^ q * (π ^ q * (1 + ((p - 1) / 2) * ε ^ 2 - C_lp * ε ^ 3)) =
      π * M0 s * (1 + ((p - 1) / 2) * ε ^ 2 - C_lp * ε ^ 3) := by
    field_simp [hpiq_pos.ne']
  rw [hcancel] at hmul
  have hgap := spectral_gap_algebra hs0 hs1
  have hB2 := B_phi2_phi2 hs0 hs1
  have hcoeff : B s (phi2 s) (phi2 s) - (π * M0 s) * ((p - 1) / 2) =
      (4 * s / (3 + 2 * s)) * B s (phi2 s) (phi2 s) := by
    rw [hB2]
    dsimp [p]
    linarith [mul_eq_mul_left_iff.mpr (Or.inl hgap : _ ∨ π / 2 = 0)]
  dsimp [C_num]
  nlinarith

/-! ### Section 6: Bubble Pullback, L² Stability, Sharp Distance Bound, and Main Solution -/

private noncomputable def bubblePoly (a b θ : ℝ) : ℝ :=
  (a + b ^ 2 + 1) / 2 + (a + b ^ 2 - 1) / 2 * Real.cos θ - b * Real.sin θ

private noncomputable def gBubble (s a b c θ : ℝ) : ℝ :=
  c * (bubblePoly a b θ) ^ (-(1 - 2 * s) / 2)

private lemma bubblePoly_eq_trig_half (a b θ : ℝ) :
    bubblePoly a b θ = a * Real.cos (θ / 2) ^ 2 + (b * Real.cos (θ / 2) - Real.sin (θ / 2)) ^ 2 := by
  unfold bubblePoly
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hc, hs]
  linear_combination ((a + b ^ 2 + 1) / 2) * h1.symm

private lemma bubblePoly_lower_bound {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ θ : ℝ, m ≤ bubblePoly a b θ := by
  let A0 : ℝ := (a + b ^ 2 + 1) / 2
  let B0 : ℝ := (a + b ^ 2 - 1) / 2
  let C0 : ℝ := -b
  have hA0 : 0 < A0 := by dsimp [A0]; positivity
  have hdet : A0 ^ 2 - (B0 ^ 2 + C0 ^ 2) = a := by dsimp [A0, B0, C0]; ring
  have hR_lt : Real.sqrt (B0 ^ 2 + C0 ^ 2) < A0 := by
    rw [Real.sqrt_lt' hA0]
    linarith
  refine ⟨A0 - Real.sqrt (B0 ^ 2 + C0 ^ 2), by linarith, fun θ => ?_⟩
  have hcs : |B0 * Real.cos θ + C0 * Real.sin θ| ≤ Real.sqrt (B0 ^ 2 + C0 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hsq : (B0 * Real.sin θ - C0 * Real.cos θ) ^ 2 ≥ 0 := sq_nonneg _
    have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hP : bubblePoly a b θ = A0 + (B0 * Real.cos θ + C0 * Real.sin θ) := by
    dsimp [bubblePoly, A0, B0, C0]; ring
  rw [hP]
  linarith [(abs_le.mp hcs).1]

private lemma push_gBubble {s a : ℝ} (ha : 0 < a) (b c : ℝ) :
    push s (gBubble s a b c) = bubble s a b c := by
  ext x
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hcx : Real.cos (2 * Real.arctan x / 2) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arctan, one_div]
  have hsx : Real.sin (2 * Real.arctan x / 2) = x / Real.sqrt (1 + x ^ 2) := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arctan]
  have hP : bubblePoly a b (2 * Real.arctan x) = (a + (x - b) ^ 2) / (1 + x ^ 2) := by
    rw [bubblePoly_eq_trig_half, hcx, hsx]
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1x.le
    have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    field_simp
    rw [hsq]
    ring
  rw [push, gBubble, hP, U_eq, bubble,
    div_rpow (by positivity : (0 : ℝ) ≤ a + (x - b) ^ 2) h1x.le, mul_assoc,
    div_mul_cancel₀ _ (rpow_pos_of_pos h1x _).ne']
  rfl

private lemma niceOnCircle_gBubble {s a : ℝ} (hs1 : s < 1 / 2) (ha : 0 < a) (b c : ℝ) :
    NiceOnCircle (gBubble s a b c) := by
  obtain ⟨m, hm, hPm⟩ := bubblePoly_lower_bound ha b
  have hper : Function.Periodic (gBubble s a b c) (2 * π) := by
    intro θ
    dsimp [gBubble, bubblePoly]
    rw [Real.cos_periodic θ, Real.sin_periodic θ]
  have hα : -(1 - 2 * s) / 2 < 0 := by linarith
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, |gBubble s a b c θ| ≤ M := by
    refine ⟨|c| * m ^ (-(1 - 2 * s) / 2), by positivity, fun θ => ?_⟩
    dsimp [gBubble]
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos (lt_of_lt_of_le hm (hPm θ)) _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hm (hPm θ) hα.le) (abs_nonneg c)
  let K : ℝ := |c| * ((1 - 2 * s) / 2) * m ^ (-(1 - 2 * s) / 2 - 1) * (|(a + b ^ 2 - 1) / 2| + |b|)
  have hK : 0 ≤ K := by
    have : 0 ≤ (1 - 2 * s) / 2 := by linarith
    positivity
  refine niceOnCircle_of_periodic_lipschitz hK hper (fun x y => ?_) hbound
  have hderiv : ∀ θ : ℝ, HasDerivAt (gBubble s a b c)
      (c * ((-(1 - 2 * s) / 2) * (bubblePoly a b θ) ^ (-(1 - 2 * s) / 2 - 1) *
        (-((a + b ^ 2 - 1) / 2) * Real.sin θ - b * Real.cos θ))) θ := by
    intro θ
    have hPpos : 0 < bubblePoly a b θ := lt_of_lt_of_le hm (hPm θ)
    have hdP : HasDerivAt (bubblePoly a b) (-((a + b ^ 2 - 1) / 2) * Real.sin θ - b * Real.cos θ) θ := by
      have ha' : HasDerivAt (fun t : ℝ => (a + b ^ 2 + 1) / 2 + (a + b ^ 2 - 1) / 2 * Real.cos t)
          ((a + b ^ 2 - 1) / 2 * (-Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).const_mul _).const_add _
      have hb' : HasDerivAt (fun t : ℝ => b * Real.sin t) (b * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul b
      exact (ha'.sub hb').congr_deriv (by ring)
    have hdr := hdP.rpow_const (p := -(1 - 2 * s) / 2) (Or.inl hPpos.ne')
    exact (hdr.const_mul c).congr_deriv (by ring)
  have hdb : ∀ θ : ℝ, ‖c * ((-(1 - 2 * s) / 2) * (bubblePoly a b θ) ^ (-(1 - 2 * s) / 2 - 1) *
      (-((a + b ^ 2 - 1) / 2) * Real.sin θ - b * Real.cos θ))‖ ≤ K := by
    intro θ
    have hPpos : 0 < bubblePoly a b θ := lt_of_lt_of_le hm (hPm θ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_neg hα,
      abs_of_pos (rpow_pos_of_pos hPpos _)]
    have hpow : (bubblePoly a b θ) ^ (-(1 - 2 * s) / 2 - 1) ≤ m ^ (-(1 - 2 * s) / 2 - 1) :=
      rpow_le_rpow_of_nonpos hm (hPm θ) (by linarith)
    have htrig : |-((a + b ^ 2 - 1) / 2) * Real.sin θ - b * Real.cos θ| ≤
        |(a + b ^ 2 - 1) / 2| + |b| := by
      calc |-((a + b ^ 2 - 1) / 2) * Real.sin θ - b * Real.cos θ|
          ≤ |-((a + b ^ 2 - 1) / 2) * Real.sin θ| + |b * Real.cos θ| := abs_sub _ _
        _ = |(a + b ^ 2 - 1) / 2| * |Real.sin θ| + |b| * |Real.cos θ| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |(a + b ^ 2 - 1) / 2| * 1 + |b| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
        _ = |(a + b ^ 2 - 1) / 2| + |b| := by ring
    have hneg_α : -(-(1 - 2 * s) / 2) = (1 - 2 * s) / 2 := by ring
    rw [hneg_α]
    have h1 : |c| * ((1 - 2 * s) / 2) * (bubblePoly a b θ) ^ (-(1 - 2 * s) / 2 - 1) ≤
        |c| * ((1 - 2 * s) / 2) * m ^ (-(1 - 2 * s) / 2 - 1) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg c) (by linarith))
    dsimp [K]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul h1 htrig (abs_nonneg _) (by
      have : 0 ≤ (1 - 2 * s) / 2 := by linarith
      positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ => (hderiv θ).hasDerivWithinAt) (fun θ _ => hdb θ) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

private lemma exists_polar (u1 u2 : ℝ) :
    ∃ θ0 : ℝ, u1 = Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.cos θ0 ∧
      u2 = Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sin θ0 := by
  set ρ := Real.sqrt (u1 ^ 2 + u2 ^ 2)
  by_cases hρ : ρ = 0
  · have hsq : u1 ^ 2 + u2 ^ 2 = 0 := by
      have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ u1 ^ 2 + u2 ^ 2)
      change ρ ^ 2 = u1 ^ 2 + u2 ^ 2 at h
      rw [hρ] at h; linarith
    have hu1 : u1 = 0 := by nlinarith
    have hu2 : u2 = 0 := by nlinarith
    exact ⟨0, by simp [hu1, hρ], by simp [hu2, hρ]⟩
  · have hρpos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ)
    have hρsq : ρ ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt (by positivity)
    have hle1 : |u1 / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρpos, div_le_one hρpos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1m : 1 - (u1 / ρ) ^ 2 = (u2 / ρ) ^ 2 := by
      field_simp [hρpos.ne']
      linarith
    rcases le_total 0 u2 with hu2 | hu2
    · refine ⟨Real.arccos (u1 / ρ), ?_, ?_⟩
      · rw [Real.cos_arccos (abs_le.mp hle1).1 (abs_le.mp hle1).2, mul_div_cancel₀ _ hρpos.ne']
      · rw [Real.sin_arccos, h1m, Real.sqrt_sq (div_nonneg hu2 hρpos.le), mul_div_cancel₀ _ hρpos.ne']
    · refine ⟨-Real.arccos (u1 / ρ), ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos (abs_le.mp hle1).1 (abs_le.mp hle1).2,
          mul_div_cancel₀ _ hρpos.ne']
      · rw [Real.sin_neg, Real.sin_arccos, h1m,
          show (u2 / ρ) ^ 2 = (-u2 / ρ) ^ 2 by ring,
          Real.sqrt_sq (div_nonneg (by linarith) hρpos.le)]
        field_simp [hρpos.ne']

private lemma rpow_neg_mvt_lower {α : ℝ} (hα : 0 < α) {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3) :
    α * (3 : ℝ) ^ (-α - 1) * |t - 1| ≤ |1 - t ^ (-α)| := by
  let c : ℝ := α * (3 : ℝ) ^ (-α - 1)
  have hmono : MonotoneOn (fun x : ℝ => -(x ^ (-α)) - c * x) (Icc (1 / 4) 3) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      exact ((continuousOn_id.rpow_const (fun x hx => Or.inl (by dsimp; linarith [hx.1]))).neg)
    · intro x hx
      have hx' := interior_subset hx
      have hpos : 0 < x := by linarith [hx'.1]
      have hd : HasDerivAt (fun y : ℝ => -(y ^ (-α)) - c * y) (α * x ^ (-α - 1) - c) x := by
        have h1 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hpos.ne')).neg
        have h2 : HasDerivAt (fun y : ℝ => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
        exact (h1.sub h2).congr_deriv (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hpos : 0 < x := by linarith [hx'.1]
      have hd : HasDerivAt (fun y : ℝ => -(y ^ (-α)) - c * y) (α * x ^ (-α - 1) - c) x := by
        have h1 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hpos.ne')).neg
        have h2 : HasDerivAt (fun y : ℝ => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      have hpow : (3 : ℝ) ^ (-α - 1) ≤ x ^ (-α - 1) :=
        rpow_le_rpow_of_nonpos hpos hx'.2 (by linarith)
      dsimp [c]
      nlinarith
  have h1mem : (1 : ℝ) ∈ Icc (1 / 4) 3 := by constructor <;> norm_num
  rcases le_total 1 t with h1t | ht1'
  · have h := hmono h1mem ⟨ht1, ht2⟩ h1t
    simp only [Real.one_rpow, mul_one] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ c) (by linarith : 0 ≤ t - 1)])]
    linarith
  · have h := hmono ⟨ht1, ht2⟩ h1mem ht1'
    simp only [Real.one_rpow, mul_one] at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ c) (by linarith : 0 ≤ 1 - t)])]
    linarith

private lemma trig_L2_parseval (a b c : ℝ) :
    ∫ θ in (-π)..π, (a + b * Real.cos θ + c * Real.sin θ) ^ 2 =
      2 * π * a ^ 2 + π * b ^ 2 + π * c ^ 2 := by
  have hexp : (fun θ : ℝ => (a + b * Real.cos θ + c * Real.sin θ) ^ 2) =
      fun θ => (a ^ 2 * (1 : ℝ) + b ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) +
        (2 * a * b * Real.cos θ + 2 * a * c * Real.sin θ + 2 * b * c * (Real.sin θ * Real.cos θ)) := by
    ext θ; ring
  rw [hexp]
  have i1 : IntervalIntegrable (fun _ : ℝ => a ^ 2 * (1 : ℝ)) volume (-π) π :=
    continuous_const.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => b ^ 2 * Real.cos θ ^ 2) volume (-π) π :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ : ℝ => c ^ 2 * Real.sin θ ^ 2) volume (-π) π :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ : ℝ => 2 * a * b * Real.cos θ) volume (-π) π :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun θ : ℝ => 2 * a * c * Real.sin θ) volume (-π) π :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have i6 : IntervalIntegrable (fun θ : ℝ => 2 * b * c * (Real.sin θ * Real.cos θ)) volume (-π) π :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) ((i4.add i5).add i6),
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_add (i4.add i5) i6, intervalIntegral.integral_add i4 i5,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_circle, integral_cos_sq_circle, integral_sin_sq_circle,
    integral_cos_circle, integral_sin_circle, integral_sin_mul_cos_circle]
  ring

private lemma circle_L2_stability {α : ℝ} (hα : 0 < α) :
    ∃ η0 : ℝ, 0 < η0 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ u0 u1 u2 : ℝ, 0 < u0 → u1 ^ 2 + u2 ^ 2 < u0 ^ 2 →
        (∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2) ≤ η0 ^ 2 →
        (u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2 ≤
          K * ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 := by
  let d1 : ℝ := (π / 2) * (1 - (2 : ℝ) ^ (-α)) ^ 2
  let d2 : ℝ := (π / 2) * ((1 / 2 : ℝ) ^ (-α) - 1) ^ 2
  let d3 : ℝ := (π / 3) * (1 - (9 / 8 : ℝ) ^ (-α)) ^ 2
  let d4 : ℝ := (π / 3) * ((7 / 8 : ℝ) ^ (-α) - 1) ^ 2
  have hd1 : 0 < d1 := by
    have : (2 : ℝ) ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [d1]; positivity
  have hd2 : 0 < d2 := by
    have : 1 < (1 / 2 : ℝ) ^ (-α) := by
      rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg]
      exact Real.one_lt_rpow (by norm_num) hα
    dsimp [d2]; positivity
  have hd3 : 0 < d3 := by
    have : (9 / 8 : ℝ) ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [d3]; positivity
  have hd4 : 0 < d4 := by
    have : 1 < (7 / 8 : ℝ) ^ (-α) := by
      rw [← inv_inv (7 / 8 : ℝ), inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg]
      exact Real.one_lt_rpow (by norm_num) hα
    dsimp [d4]; positivity
  let dmin : ℝ := min (min d1 d2) (min d3 d4)
  have hdmin : 0 < dmin := lt_min (lt_min hd1 hd2) (lt_min hd3 hd4)
  let η0 : ℝ := Real.sqrt (dmin / 2)
  have hη0 : 0 < η0 := Real.sqrt_pos.mpr (by linarith)
  have hη0_sq : η0 ^ 2 = dmin / 2 := Real.sq_sqrt (by linarith)
  let cα : ℝ := α * (3 : ℝ) ^ (-α - 1)
  have hcα : 0 < cα := by positivity
  let K : ℝ := 1 / (π * cα ^ 2)
  have hK : 0 < K := by positivity
  refine ⟨η0, hη0, K, hK, fun u0 u1 u2 hu0 hdet hE => ?_⟩
  set ρ := Real.sqrt (u1 ^ 2 + u2 ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt : ρ < u0 := (Real.sqrt_lt' hu0).mpr hdet
  obtain ⟨θ0, hu1_eq, hu2_eq⟩ := exists_polar u1 u2
  have hu1' : u1 = ρ * Real.cos θ0 := hu1_eq
  have hu2' : u2 = ρ * Real.sin θ0 := hu2_eq
  have hshift_eq : ∀ θ : ℝ, u0 + u1 * Real.cos (θ + θ0) + u2 * Real.sin (θ + θ0) = u0 + ρ * Real.cos θ := by
    intro θ
    rw [hu1', hu2', Real.cos_add, Real.sin_add]
    have h1 : Real.cos θ0 ^ 2 + Real.sin θ0 ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ0]
    linear_combination ρ * Real.cos θ * h1
  have hper : Function.Periodic
      (fun θ : ℝ => (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2) (2 * π) := by
    intro θ; dsimp only; rw [Real.cos_periodic, Real.sin_periodic]
  have hE_rot : ∫ θ in (-π)..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 =
      ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 := by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun t => (1 - (u0 + u1 * Real.cos t + u2 * Real.sin t) ^ (-α)) ^ 2) (a := -π) (b := π) θ0
    have hper_eq := hper.intervalIntegral_add_eq (-π + θ0) (-π)
    have heq1 : π + θ0 = (-π + θ0) + 2 * π := by ring
    have heq2 : (-π : ℝ) + 2 * π = π := by ring
    rw [heq1] at h1
    rw [heq2] at hper_eq
    have hcongr : ∫ θ in (-π)..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 =
        ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos (θ + θ0) + u2 * Real.sin (θ + θ0)) ^ (-α)) ^ 2 := by
      congr 1; ext θ; rw [hshift_eq]
    exact hcongr.trans (h1.trans hper_eq)
  have hE_lt : ∫ θ in (-π)..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 < dmin := by
    rw [hE_rot]; linarith [hE, hη0_sq]
  have hcont_rot : Continuous (fun θ : ℝ => (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2) := by
    have hPpos : ∀ θ : ℝ, 0 < u0 + ρ * Real.cos θ := fun θ => by
      have := (abs_le.mp (Real.abs_cos_le_one θ)).1
      nlinarith
    exact ((continuous_const.sub ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      (fun θ => Or.inl (hPpos θ).ne'))).pow 2)
  have hsub_int : ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
      ∫ θ in a..b, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 ≤
      ∫ θ in (-π)..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 := by
    intro a b ha hab hb
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_rot.intervalIntegrable (μ := volume) (-π) a)
      (hcont_rot.intervalIntegrable (μ := volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_rot.intervalIntegrable (μ := volume) (-π) b)
      (hcont_rot.intervalIntegrable (μ := volume) b π)
    have hnn1 : 0 ≤ ∫ θ in (-π)..a, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 :=
      intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∫ θ in b..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 :=
      intervalIntegral.integral_nonneg hb (fun _ _ => sq_nonneg _)
    linarith
  have hu0_lt : u0 < 2 := by
    by_contra hge
    push Not at hge
    have hlow : d1 ≤ ∫ θ in (0 : ℝ)..(π / 2), (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 := by
      have hconst : ∫ _ in (0 : ℝ)..(π / 2), (1 - (2 : ℝ) ^ (-α)) ^ 2 = d1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [d1]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by positivity)
        (continuous_const.intervalIntegrable _ _) (hcont_rot.intervalIntegrable _ _) (fun θ hθ => ?_)
      have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hP2 : 2 ≤ u0 + ρ * Real.cos θ := by linarith [mul_nonneg hρ_nn hcos]
      have hpow : (u0 + ρ * Real.cos θ) ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
        rpow_le_rpow_of_nonpos (by norm_num) hP2 (by linarith)
      have hpos1 : 0 ≤ 1 - (2 : ℝ) ^ (-α) := by
        have := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -α ≤ 0)
        linarith
      exact sq_le_sq' (by linarith) (by linarith)
    have hle := hsub_int 0 (π / 2) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos])
    have : dmin ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hu0_gt : 1 / 2 < u0 := by
    by_contra hle
    push Not at hle
    have hlow : d2 ≤ ∫ θ in (π / 2)..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 := by
      have hconst : ∫ _ in (π / 2)..π, ((1 / 2 : ℝ) ^ (-α) - 1) ^ 2 = d2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [d2]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (continuous_const.intervalIntegrable _ _) (hcont_rot.intervalIntegrable _ _) (fun θ hθ => ?_)
      have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hPpos : 0 < u0 + ρ * Real.cos θ := by
        have hm : -ρ ≤ ρ * Real.cos θ := by
          simpa using mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one θ)).1 hρ_nn
        linarith
      have hP2 : u0 + ρ * Real.cos θ ≤ 1 / 2 := by linarith [mul_nonpos_of_nonneg_of_nonpos hρ_nn hcos]
      have hpow : (1 / 2 : ℝ) ^ (-α) ≤ (u0 + ρ * Real.cos θ) ^ (-α) :=
        rpow_le_rpow_of_nonpos hPpos hP2 (by linarith)
      have hpos1 : 0 ≤ (1 / 2 : ℝ) ^ (-α) - 1 := by
        have : 1 ≤ (1 / 2 : ℝ) ^ (-α) := by
          rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg]
          exact Real.one_le_rpow (by norm_num) hα.le
        linarith
      have hsqeq : (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 = ((u0 + ρ * Real.cos θ) ^ (-α) - 1) ^ 2 := by ring
      rw [hsqeq]
      exact sq_le_sq' (by linarith) (by linarith)
    have hle' := hsub_int (π / 2) π (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
    have : dmin ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hρ_lt_quarter : ρ < 1 / 4 := by
    by_contra hge
    push Not at hge
    rcases le_or_gt 1 u0 with hu1 | hu1
    · have hlow : d3 ≤ ∫ θ in (0 : ℝ)..(π / 3), (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 := by
        have hconst : ∫ _ in (0 : ℝ)..(π / 3), (1 - (9 / 8 : ℝ) ^ (-α)) ^ 2 = d3 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [d3]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by positivity)
          (continuous_const.intervalIntegrable _ _) (hcont_rot.intervalIntegrable _ _) (fun θ hθ => ?_)
        have hcos : 1 / 2 ≤ Real.cos θ := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
        have hmul : (1 / 4 : ℝ) * (1 / 2) ≤ ρ * Real.cos θ :=
          mul_le_mul hge hcos (by norm_num) hρ_nn
        have hP : 9 / 8 ≤ u0 + ρ * Real.cos θ := by linarith
        have hpow : (u0 + ρ * Real.cos θ) ^ (-α) ≤ (9 / 8 : ℝ) ^ (-α) :=
          rpow_le_rpow_of_nonpos (by norm_num) hP (by linarith)
        have hpos1 : 0 ≤ 1 - (9 / 8 : ℝ) ^ (-α) := by
          have := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 9 / 8) (by linarith : -α ≤ 0)
          linarith
        exact sq_le_sq' (by linarith) (by linarith)
      have hle' := hsub_int 0 (π / 3) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos])
      have : dmin ≤ d3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have hlow : d4 ≤ ∫ θ in (2 * π / 3)..π, (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 := by
        have hconst : ∫ _ in (2 * π / 3)..π, ((7 / 8 : ℝ) ^ (-α) - 1) ^ 2 = d4 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [d4]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (continuous_const.intervalIntegrable _ _) (hcont_rot.intervalIntegrable _ _) (fun θ hθ => ?_)
        have hcos : Real.cos θ ≤ -(1 / 2) := by
          have h23 : Real.cos (2 * π / 3) = -(1 / 2) := by
            rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
          rw [← h23]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ.1
        have hPpos : 0 < u0 + ρ * Real.cos θ := by
          have hm : -ρ ≤ ρ * Real.cos θ := by
            simpa using mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one θ)).1 hρ_nn
          linarith
        have hmul : (1 / 4 : ℝ) * (1 / 2) ≤ ρ * (-Real.cos θ) :=
          mul_le_mul hge (by linarith) (by norm_num) hρ_nn
        have hP : u0 + ρ * Real.cos θ ≤ 7 / 8 := by linarith
        have hpow : (7 / 8 : ℝ) ^ (-α) ≤ (u0 + ρ * Real.cos θ) ^ (-α) :=
          rpow_le_rpow_of_nonpos hPpos hP (by linarith)
        have hpos1 : 0 ≤ (7 / 8 : ℝ) ^ (-α) - 1 := by
          have : 1 ≤ (7 / 8 : ℝ) ^ (-α) := by
            rw [← inv_inv (7 / 8 : ℝ), inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg]
            exact Real.one_le_rpow (by norm_num) hα.le
          linarith
        have hsqeq : (1 - (u0 + ρ * Real.cos θ) ^ (-α)) ^ 2 = ((u0 + ρ * Real.cos θ) ^ (-α) - 1) ^ 2 := by ring
        rw [hsqeq]
        exact sq_le_sq' (by linarith) (by linarith)
      have hle' := hsub_int (2 * π / 3) π (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
      have : dmin ≤ d4 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
  have hP_range : ∀ θ : ℝ, 1 / 4 ≤ u0 + u1 * Real.cos θ + u2 * Real.sin θ ∧
      u0 + u1 * Real.cos θ + u2 * Real.sin θ ≤ 3 := by
    intro θ
    have hcs : |u1 * Real.cos θ + u2 * Real.sin θ| ≤ ρ := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (u1 * Real.sin θ - u2 * Real.cos θ)]
    have hab := abs_le.mp hcs
    constructor <;> linarith
  have hpt_lb : ∀ θ ∈ Icc (-π) π,
      cα ^ 2 * ((u0 - 1) + u1 * Real.cos θ + u2 * Real.sin θ) ^ 2 ≤
        (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 := by
    intro θ _
    have hm := rpow_neg_mvt_lower hα (hP_range θ).1 (hP_range θ).2
    have hnn : 0 ≤ cα * |u0 + u1 * Real.cos θ + u2 * Real.sin θ - 1| :=
      mul_nonneg hcα.le (abs_nonneg _)
    have hsq : (cα * |u0 + u1 * Real.cos θ + u2 * Real.sin θ - 1|) ^ 2 ≤
        |1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)| ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α))]) hm
    rw [mul_pow, sq_abs, sq_abs] at hsq
    simpa [show u0 + u1 * Real.cos θ + u2 * Real.sin θ - 1 =
      (u0 - 1) + u1 * Real.cos θ + u2 * Real.sin θ by ring] using hsq
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ => cα ^ 2 * ((u0 - 1) + u1 * Real.cos θ + u2 * Real.sin θ) ^ 2) volume (-π) π :=
    (continuous_const.mul ((continuous_const.add (continuous_const.mul Real.continuous_cos)
      |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ => (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2) volume (-π) π := by
    have hP_cont : Continuous (fun θ : ℝ => u0 + u1 * Real.cos θ + u2 * Real.sin θ) := by fun_prop
    have hc : Continuous (fun θ : ℝ => (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2) :=
      (continuous_const.sub (hP_cont.rpow_const (fun θ => Or.inl (by linarith [(hP_range θ).1])))).pow 2
    exact hc.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs hint_rhs hpt_lb
  rw [intervalIntegral.integral_const_mul, trig_L2_parseval] at hmono
  have hpi : 0 < π := Real.pi_pos
  have hstep : π * cα ^ 2 * ((u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2) ≤
      ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 := by
    have h1 : π * cα ^ 2 * ((u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2) ≤
        cα ^ 2 * (2 * π * (u0 - 1) ^ 2 + π * u1 ^ 2 + π * u2 ^ 2) := by
      have hnn : 0 ≤ π * cα ^ 2 * (u0 - 1) ^ 2 := by positivity
      linarith
    exact h1.trans hmono
  dsimp [K]
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < π * cα ^ 2)]
  linarith

private lemma rpow_neg_taylor {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t) ^ (-α) - (1 - α * t)| ≤ (α * (α + 1) * (1 / 2 : ℝ) ^ (-α - 2)) * t ^ 2 := by
  let M : ℝ := α * (α + 1) * (1 / 2 : ℝ) ^ (-α - 2)
  have hM : 0 ≤ M := by positivity
  have hmvt : ∀ u : ℝ, |u| ≤ 1 / 2 →
      0 ≤ (1 + u) ^ (-α) - (1 - α * u) ∧ (1 + u) ^ (-α) - (1 - α * u) ≤ M * u ^ 2 := by
    intro u hu
    rcases le_total 0 u with hu0 | hu0
    · let f1 : ℝ → ℝ := fun x => (1 + x) ^ (-α) - (1 - α * x)
      let f1' : ℝ → ℝ := fun x => α * (1 - (1 + x) ^ (-α - 1))
      have hf1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f1 (f1' x) x := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := -α) (Or.inl hpos.ne')
        have hd2 : HasDerivAt (fun y : ℝ => 1 - α * y) (-α) x := by
          simpa using ((hasDerivAt_id x).const_mul α).const_sub 1
        exact (hd1.sub hd2).congr_deriv (by dsimp [f1']; ring)
      have hf1'_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f1' x := by
        intro x hx
        have h1 : (1 + x) ^ (-α - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith)
        dsimp [f1']; nlinarith
      have hlb : 0 ≤ f1 u :=
        nonneg_of_hasDerivAt_nonneg (by norm_num) hf1 hf1'_nn (by simp [f1]) u ⟨hu0, (abs_le.mp hu).2⟩
      let f2 : ℝ → ℝ := fun x => M * x ^ 2 - f1 x
      let f2' : ℝ → ℝ := fun x => 2 * M * x - f1' x
      let f2'' : ℝ → ℝ := fun x => 2 * M - α * (α + 1) * (1 + x) ^ (-α - 2)
      have hf2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f2 (f2' x) x := by
        intro x hx
        have h1 := (hasDerivAt_pow 2 x).const_mul M
        exact (h1.sub (hf1 x hx)).congr_deriv (by dsimp [f2']; ring)
      have hf2' : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f2' (f2'' x) x := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have h1 : HasDerivAt (fun y : ℝ => 2 * M * y) (2 * M) x := by
          simpa using (hasDerivAt_id x).const_mul (2 * M)
        have h2 := ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := -α - 1) (Or.inl hpos.ne')
        have h3 := (h2.const_sub 1).const_mul α
        exact (h1.sub h3).congr_deriv (by
          dsimp [f2'']
          rw [show -α - 1 - 1 = -α - 2 by ring]
          ring)
      have hf2''_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f2'' x := by
        intro x hx
        have hpow : (1 + x) ^ (-α - 2) ≤ (1 / 2 : ℝ) ^ (-α - 2) :=
          rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.1]) (by linarith)
        dsimp [f2'', M]
        nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (-α - 2)]
      have hf2'_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f2' x :=
        nonneg_of_hasDerivAt_nonneg (by norm_num) hf2' hf2''_nn (by simp [f2', f1'])
      have hub : 0 ≤ f2 u :=
        nonneg_of_hasDerivAt_nonneg (by norm_num) hf2 hf2'_nn (by simp [f2, f1]) u ⟨hu0, (abs_le.mp hu).2⟩
      exact ⟨hlb, by dsimp [f2] at hub; linarith⟩
    · let f1 : ℝ → ℝ := fun x => (1 - x) ^ (-α) - (1 + α * x)
      let f1' : ℝ → ℝ := fun x => α * ((1 - x) ^ (-α - 1) - 1)
      have hf1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f1 (f1' x) x := by
        intro x hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        have hd1 := ((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (p := -α) (Or.inl hpos.ne')
        have hd2 : HasDerivAt (fun y : ℝ => 1 + α * y) α x := by
          simpa using ((hasDerivAt_id x).const_mul α).const_add 1
        exact (hd1.sub hd2).congr_deriv (by dsimp [f1']; ring)
      have hf1'_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f1' x := by
        intro x hx
        have h1 : 1 ≤ (1 - x) ^ (-α - 1) := by
          have := rpow_le_rpow_of_nonpos (by linarith [hx.2] : 0 < 1 - x) (by linarith [hx.1] : 1 - x ≤ 1) (by linarith : -α - 1 ≤ 0)
          simpa using this
        dsimp [f1']; nlinarith
      have hlb : 0 ≤ f1 (-u) :=
        nonneg_of_hasDerivAt_nonneg (by norm_num) hf1 hf1'_nn (by simp [f1]) (-u) ⟨by linarith, by linarith [(abs_le.mp hu).1]⟩
      let f2 : ℝ → ℝ := fun x => M * x ^ 2 - f1 x
      let f2' : ℝ → ℝ := fun x => 2 * M * x - f1' x
      let f2'' : ℝ → ℝ := fun x => 2 * M - α * (α + 1) * (1 - x) ^ (-α - 2)
      have hf2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f2 (f2' x) x := by
        intro x hx
        have h1 := (hasDerivAt_pow 2 x).const_mul M
        exact (h1.sub (hf1 x hx)).congr_deriv (by dsimp [f2']; ring)
      have hf2' : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f2' (f2'' x) x := by
        intro x hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        have h1 : HasDerivAt (fun y : ℝ => 2 * M * y) (2 * M) x := by
          simpa using (hasDerivAt_id x).const_mul (2 * M)
        have h2 := ((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (p := -α - 1) (Or.inl hpos.ne')
        have h3 := (h2.sub_const 1).const_mul α
        exact (h1.sub h3).congr_deriv (by
          dsimp [f2'']
          rw [show -α - 1 - 1 = -α - 2 by ring]
          ring)
      have hf2''_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f2'' x := by
        intro x hx
        have hpow : (1 - x) ^ (-α - 2) ≤ (1 / 2 : ℝ) ^ (-α - 2) :=
          rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) (by linarith)
        dsimp [f2'', M]
        nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (-α - 2)]
      have hf2'_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f2' x :=
        nonneg_of_hasDerivAt_nonneg (by norm_num) hf2' hf2''_nn (by simp [f2', f1'])
      have hub : 0 ≤ f2 (-u) :=
        nonneg_of_hasDerivAt_nonneg (by norm_num) hf2 hf2'_nn (by simp [f2, f1]) (-u) ⟨by linarith, by linarith [(abs_le.mp hu).1]⟩
      dsimp [f1, f2] at hlb hub
      rw [show 1 - -u = 1 + u by ring] at hlb hub
      rw [show (-u) ^ 2 = u ^ 2 by ring] at hub
      exact ⟨by linarith, by linarith⟩
  have h := hmvt t ht
  rw [abs_of_nonneg h.1]
  exact h.2

private lemma bubble_fourier_coeff_bound {α r2 : ℝ} (hα : 0 < α)
    (hsmall : 3 * r2 ≤ (1 / 2 : ℝ) ^ 2) {u0 u1 u2 : ℝ}
    (hparam : (u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ r2) :
    |∫ θ in (-π)..π, (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) * g2 θ| ≤
      2 * π * (α * (α + 1) * (1 / 2 : ℝ) ^ (-α - 2)) * (3 * r2) := by
  let M_tay : ℝ := α * (α + 1) * (1 / 2 : ℝ) ^ (-α - 2)
  have hM_tay : 0 ≤ M_tay := by positivity
  let δ : ℝ → ℝ := fun θ => (u0 - 1) + u1 * Real.cos θ + u2 * Real.sin θ
  have hδ_sq : ∀ θ : ℝ, δ θ ^ 2 ≤ 3 * r2 := by
    intro θ
    have h1 : |δ θ| ≤ |u0 - 1| + |u1| + |u2| := by
      dsimp [δ]
      calc |(u0 - 1) + u1 * Real.cos θ + u2 * Real.sin θ|
          ≤ |(u0 - 1) + u1 * Real.cos θ| + |u2 * Real.sin θ| := abs_add_le _ _
        _ ≤ |u0 - 1| + |u1 * Real.cos θ| + |u2 * Real.sin θ| := by
            linarith [abs_add_le (u0 - 1) (u1 * Real.cos θ)]
        _ = |u0 - 1| + |u1| * |Real.cos θ| + |u2| * |Real.sin θ| := by rw [abs_mul u1, abs_mul u2]
        _ ≤ |u0 - 1| + |u1| * 1 + |u2| * 1 := by
            have ha := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg u1)
            have hb := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg u2)
            linarith
        _ = |u0 - 1| + |u1| + |u2| := by ring
    have h2 : δ θ ^ 2 ≤ (|u0 - 1| + |u1| + |u2|) ^ 2 := by
      rw [← sq_abs (δ θ)]
      exact sq_le_sq' (by linarith [abs_nonneg (δ θ)]) h1
    have h3 : (|u0 - 1| + |u1| + |u2|) ^ 2 ≤ 3 * ((u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2) := by
      have ha' := sq_nonneg (|u0 - 1| - |u1|)
      have hb' := sq_nonneg (|u1| - |u2|)
      have hc' := sq_nonneg (|u2| - |u0 - 1|)
      rw [← sq_abs (u0 - 1), ← sq_abs u1, ← sq_abs u2]
      linarith
    linarith
  have hδ_half : ∀ θ : ℝ, |δ θ| ≤ 1 / 2 := by
    intro θ
    have hsq : |δ θ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [sq_abs]
      exact (hδ_sq θ).trans hsmall
    nlinarith [abs_nonneg (δ θ)]
  have hP_pos : ∀ θ : ℝ, 0 < u0 + u1 * Real.cos θ + u2 * Real.sin θ := by
    intro θ
    have heq : u0 + u1 * Real.cos θ + u2 * Real.sin θ = 1 + δ θ := by dsimp [δ]; ring
    rw [heq]
    linarith [(abs_le.mp (hδ_half θ)).1]
  have horth : ∫ θ in (-π)..π, (1 - α * δ θ) * g2 θ = 0 := by
    have heq : (fun θ : ℝ => (1 - α * δ θ) * g2 θ) =
        fun θ => ((1 - α * (u0 - 1)) * g2 θ + (-α * u1) * (Real.cos θ * g2 θ)) +
          (-α * u2) * (Real.sin θ * g2 θ) := by
      ext θ; dsimp [δ]; ring
    rw [heq]
    have i1 : IntervalIntegrable (fun θ : ℝ => (1 - α * (u0 - 1)) * g2 θ) volume (-π) π :=
      (continuous_const.mul niceOnCircle_g2.1).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (-α * u1) * (Real.cos θ * g2 θ)) volume (-π) π :=
      (continuous_const.mul (Real.continuous_cos.mul niceOnCircle_g2.1)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun θ : ℝ => (-α * u2) * (Real.sin θ * g2 θ)) volume (-π) π :=
      (continuous_const.mul (Real.continuous_sin.mul niceOnCircle_g2.1)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_g2_circle, integral_cos_mul_g2_circle,
      integral_sin_mul_g2_circle]
    ring
  have hP_cont : Continuous (fun θ : ℝ => u0 + u1 * Real.cos θ + u2 * Real.sin θ) := by fun_prop
  have hc_pow : Continuous (fun θ : ℝ => (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) :=
    hP_cont.rpow_const (fun θ => Or.inl (hP_pos θ).ne')
  have hc_lin : Continuous (fun θ : ℝ => 1 - α * δ θ) := by dsimp [δ]; fun_prop
  have hint_diff : ∫ θ in (-π)..π, (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) * g2 θ =
      ∫ θ in (-π)..π, ((u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) - (1 - α * δ θ)) * g2 θ := by
    have heq : (fun θ : ℝ => ((u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) - (1 - α * δ θ)) * g2 θ) =
        fun θ => (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) * g2 θ - (1 - α * δ θ) * g2 θ := by
      ext θ; ring
    have i1 : IntervalIntegrable
        (fun θ : ℝ => (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) * g2 θ) volume (-π) π :=
      (hc_pow.mul niceOnCircle_g2.1).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (1 - α * δ θ) * g2 θ) volume (-π) π :=
      (hc_lin.mul niceOnCircle_g2.1).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_sub i1 i2, horth, sub_zero]
  rw [hint_diff]
  have hle1 : |∫ θ in (-π)..π,
      ((u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) - (1 - α * δ θ)) * g2 θ| ≤
      ∫ θ in (-π)..π,
      |((u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) - (1 - α * δ θ)) * g2 θ| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
  have hconst : ∫ _ in (-π)..π, (M_tay * (3 * r2)) = 2 * π * M_tay * (3 * r2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hconst]
  refine hle1.trans (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (((hc_pow.sub hc_lin).mul niceOnCircle_g2.1).abs.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun θ _ => ?_))
  rw [abs_mul, show u0 + u1 * Real.cos θ + u2 * Real.sin θ = 1 + δ θ by dsimp [δ]; ring]
  have ht := rpow_neg_taylor hα (hδ_half θ)
  have h1 : |(1 + δ θ) ^ (-α) - (1 - α * δ θ)| ≤ M_tay * (3 * r2) :=
    ht.trans (mul_le_mul_of_nonneg_left (hδ_sq θ) hM_tay)
  have h2 : |g2 θ| ≤ 1 := Real.abs_sin_le_one _
  calc |(1 + δ θ) ^ (-α) - (1 - α * δ θ)| * |g2 θ|
      ≤ |(1 + δ θ) ^ (-α) - (1 - α * δ θ)| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ M_tay * (3 * r2) := by linarith

private lemma bubble_inner_phi2_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∃ ε_W : ℝ, 0 < ε_W ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε_W, ∀ a b c : ℝ, 0 < a → c ≠ 0 →
        B s (fun x => U s x - bubble s a b c x) (fun x => U s x - bubble s a b c x) <
          9 * ε ^ 2 * B s (phi2 s) (phi2 s) →
        |B s (bubble s a b c) (phi2 s)| ≤ C_W * ε ^ 2 := by
  let α : ℝ := (1 - 2 * s) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨η0, hη0, K, hK, hstab⟩ := circle_L2_stability hα
  have hM0 : 0 < M0 s := M0_pos hs0 hs1
  have hB2 : 0 < B s (phi2 s) (phi2 s) := B_phi2_pos hs0 hs1
  let C0 : ℝ := 18 * B s (phi2 s) (phi2 s) / M0 s
  have hC0 : 0 < C0 := by positivity
  let ε_W : ℝ := min (Real.sqrt (π / C0)) (min (η0 / Real.sqrt C0) (1 / (2 * Real.sqrt (3 * K * C0))))
  have hε_W : 0 < ε_W := by
    refine lt_min (Real.sqrt_pos.mpr (by positivity))
      (lt_min (div_pos hη0 (Real.sqrt_pos.mpr hC0)) (by positivity))
  let M_tay : ℝ := α * (α + 1) * (1 / 2 : ℝ) ^ (-α - 2)
  have hM_tay : 0 ≤ M_tay := by positivity
  have hLam : 0 < (M0 s + D2 s) / 2 := by
    have := B_phi2_phi2 hs0 hs1
    have hpi : 0 < π := Real.pi_pos
    nlinarith
  let C_W : ℝ := ((M0 s + D2 s) / 2) * (2 * π * M_tay * (3 * K * C0))
  have hC_W : 0 ≤ C_W := by positivity
  refine ⟨C_W, hC_W, ε_W, hε_W, fun ε hε a b c ha hc hclose => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hE_bound : ∫ θ in (-π)..π, (1 - gBubble s a b c θ) ^ 2 ≤ C0 * ε ^ 2 := by
    have hdiff_eq : (fun x => U s x - bubble s a b c x) =
        push s (fun θ => 1 - gBubble s a b c θ) := by
      ext x
      have hgb := congrFun (push_gBubble (s := s) ha b c) x
      rw [← hgb]
      simp [push, U, sub_mul]
    have hnice : NiceOnCircle (fun θ => 1 - gBubble s a b c θ) :=
      niceOnCircle_sub (niceOnCircle_const 1) (niceOnCircle_gBubble hs1 ha b c)
    have hmass := B_push_ge_mass hs0 hs1 hnice
    rw [← hdiff_eq] at hmass
    dsimp [C0]
    have hlt : (M0 s / 2) * ∫ θ in (-π)..π, (1 - gBubble s a b c θ) ^ 2 ≤
        9 * ε ^ 2 * B s (phi2 s) (phi2 s) := hmass.trans hclose.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hM0]
    linarith
  have hc_pos : 0 < c := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · exfalso
      obtain ⟨m, hm, hPm⟩ := bubblePoly_lower_bound ha b
      have hgb_neg : ∀ θ : ℝ, gBubble s a b c θ < 0 := fun θ =>
        mul_neg_of_neg_of_pos hc_neg (rpow_pos_of_pos (lt_of_lt_of_le hm (hPm θ)) _)
      have hge : 2 * π ≤ ∫ θ in (-π)..π, (1 - gBubble s a b c θ) ^ 2 := by
        rw [← integral_one_circle]
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (continuous_const.intervalIntegrable _ _)
          (((continuous_const.sub (niceOnCircle_gBubble hs1 ha b c).1).pow 2).intervalIntegrable _ _)
          (fun θ _ => by nlinarith [hgb_neg θ])
      have hε1 : ε < Real.sqrt (π / C0) := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hεsq : ε ^ 2 < π / C0 := by
        have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (π / C0)]) hε1
        rwa [Real.sq_sqrt (by positivity)] at h
      have hC0ε : C0 * ε ^ 2 < π := by
        have := mul_lt_mul_of_pos_left hεsq hC0
        rwa [mul_div_cancel₀ _ hC0.ne'] at this
      linarith [Real.pi_pos]
    · exact hc_pos
  let lam : ℝ := c ^ (-(1 / α))
  have hlam : 0 < lam := rpow_pos_of_pos hc_pos _
  let u0 : ℝ := lam * ((a + b ^ 2 + 1) / 2)
  let u1 : ℝ := lam * ((a + b ^ 2 - 1) / 2)
  let u2 : ℝ := lam * (-b)
  have hu0 : 0 < u0 := by dsimp [u0]; positivity
  have hdet : u1 ^ 2 + u2 ^ 2 < u0 ^ 2 := by
    have h1 : u0 ^ 2 - (u1 ^ 2 + u2 ^ 2) = lam ^ 2 * a := by dsimp [u0, u1, u2]; ring
    have h2 : 0 < lam ^ 2 * a := by positivity
    linarith
  have hgB_eq : ∀ θ : ℝ, gBubble s a b c θ = (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) := by
    intro θ
    obtain ⟨m, hm, hPm⟩ := bubblePoly_lower_bound ha b
    have hPpos : 0 < bubblePoly a b θ := lt_of_lt_of_le hm (hPm θ)
    have hfac : u0 + u1 * Real.cos θ + u2 * Real.sin θ = lam * bubblePoly a b θ := by
      dsimp [u0, u1, u2, bubblePoly]; ring
    rw [hfac, mul_rpow hlam.le hPpos.le]
    have hclam : lam ^ (-α) = c := by
      dsimp [lam]
      rw [← rpow_mul hc_pos.le, show -(1 / α) * -α = 1 by field_simp [hα.ne'], rpow_one]
    rw [hclam]
    dsimp [gBubble, α]
    congr 1; congr 1; ring
  have hE_u : ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 ≤ C0 * ε ^ 2 := by
    simpa [hgB_eq] using hE_bound
  have hE_le_η : ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 ≤ η0 ^ 2 := by
    have hε2 : ε ≤ η0 / Real.sqrt C0 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : ε * Real.sqrt C0 ≤ η0 := by
      rwa [le_div_iff₀ (Real.sqrt_pos.mpr hC0)] at hε2
    have hsq : (ε * Real.sqrt C0) ^ 2 ≤ η0 ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hε0.le (Real.sqrt_nonneg C0)]) h1
    rw [mul_pow, Real.sq_sqrt hC0.le] at hsq
    linarith
  have hparam : (u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ K * C0 * ε ^ 2 := by
    have h1 := hstab u0 u1 u2 hu0 hdet hE_le_η
    have h2 : K * ∫ θ in (-π)..π, (1 - (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α)) ^ 2 ≤
        K * (C0 * ε ^ 2) := mul_le_mul_of_nonneg_left hE_u hK.le
    linarith
  have hsmall : 3 * (K * C0 * ε ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
    have hε3 : ε ≤ 1 / (2 * Real.sqrt (3 * K * C0)) :=
      hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 2 * Real.sqrt (3 * K * C0) := by positivity
    have h1 : 2 * Real.sqrt (3 * K * C0) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hε3 hpos.le
      rwa [mul_one_div_cancel hpos.ne'] at this
    have hsq' : (2 * Real.sqrt (3 * K * C0) * ε) ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hpos.le hε0.le]) h1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq'
    linarith
  have hf_bound := bubble_fourier_coeff_bound hα hsmall hparam
  have hB_eq : B s (bubble s a b c) (phi2 s) =
      ((M0 s + D2 s) / 2) * ∫ θ in (-π)..π, (u0 + u1 * Real.cos θ + u2 * Real.sin θ) ^ (-α) * g2 θ := by
    rw [← push_gBubble ha b c, B_push_phi2 hs0 hs1 (niceOnCircle_gBubble hs1 ha b c)]
    congr 1; congr 1; ext θ; rw [hgB_eq θ]
  rw [hB_eq, abs_mul, abs_of_pos hLam]
  have hmul := mul_le_mul_of_nonneg_left hf_bound hLam.le
  have hrhs : ((M0 s + D2 s) / 2) * (2 * π * M_tay * (3 * (K * C0 * ε ^ 2))) = C_W * ε ^ 2 := by
    dsimp [C_W, M_tay]; ring
  exact hmul.trans_eq hrhs

private lemma distanceSquared_lower_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ε_d : ℝ, 0 < ε_d ∧ ∀ ε ∈ Ioo (0 : ℝ) ε_d,
      (1 - δ) * ε ^ 2 * B s (phi2 s) (phi2 s) ≤ distanceSquared s (fEps s ε) := by
  obtain ⟨C_W, hC_W, ε_W, hε_W, hW_bound⟩ := bubble_inner_phi2_bound hs0 hs1
  have hB2 : 0 < B s (phi2 s) (phi2 s) := B_phi2_pos hs0 hs1
  let ε_d : ℝ := min ε_W (δ * B s (phi2 s) (phi2 s) / (2 * (C_W + 1)))
  have hε_d : 0 < ε_d := lt_min hε_W (by positivity)
  refine ⟨ε_d, hε_d, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hεW : ε ∈ Ioo (0 : ℝ) ε_W := ⟨hε0, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hnonempty : {D : ℝ | ∃ a b c : ℝ, 0 < a ∧ c ≠ 0 ∧
      D = (energy s (fun x => fEps s ε x - bubble s a b c x)).toReal}.Nonempty :=
    ⟨(energy s (fun x => fEps s ε x - bubble s 1 0 1 x)).toReal, 1, 0, 1, one_pos, one_ne_zero, rfl⟩
  refine le_csInf hnonempty ?_
  rintro D ⟨a, b, c, ha, hc, rfl⟩
  have hfn_eq : (fun x => fEps s ε x - bubble s a b c x) =
      push s (fun θ => gEps ε θ - gBubble s a b c θ) := by
    ext x
    have hgb := congrFun (push_gBubble (s := s) ha b c) x
    rw [← hgb]
    simp [fEps, push, sub_mul]
  have hnice_diff : NiceOnCircle (fun θ => gEps ε θ - gBubble s a b c θ) :=
    niceOnCircle_sub (niceOnCircle_gEps ε) (niceOnCircle_gBubble hs1 ha b c)
  rw [hfn_eq, (energy_push_eq hs0 hs1 hnice_diff).2.2.1, ← hfn_eq]
  have hU_sub : (fun x => U s x - bubble s a b c x) =
      push s (fun θ => 1 - gBubble s a b c θ) := by
    ext x
    have hgb := congrFun (push_gBubble (s := s) ha b c) x
    rw [← hgb]
    simp [U, push, sub_mul]
  have hnice_UW : NiceOnCircle (fun θ => 1 - gBubble s a b c θ) :=
    niceOnCircle_sub (niceOnCircle_const 1) (niceOnCircle_gBubble hs1 ha b c)
  by_cases hfar : 9 * ε ^ 2 * B s (phi2 s) (phi2 s) ≤
      B s (fun x => U s x - bubble s a b c x) (fun x => U s x - bubble s a b c x)
  · have hsplit_fn : (fun x => fEps s ε x - bubble s a b c x) =
        fun x => push s (fun θ => 1 - gBubble s a b c θ) x + push s (fun θ => ε * g2 θ) x := by
      ext x
      have hgb := congrFun (push_gBubble (s := s) ha b c) x
      rw [← hgb, fEps_eq]
      simp [push, phi2, U]
      ring
    have hnice_e2 : NiceOnCircle (fun θ => ε * g2 θ) := niceOnCircle_smul ε niceOnCircle_g2
    have hsm : push s (fun θ => ε * g2 θ) = fun x => ε * phi2 s x := by
      ext x; simp [push, phi2]; ring
    have hL1 := B_push_add_left hs0 hs1 hnice_UW hnice_e2 (niceOnCircle_add hnice_UW hnice_e2)
    have hL2 := B_push_add_left hs0 hs1 hnice_UW hnice_e2 hnice_UW
    have hL3 := B_push_add_left hs0 hs1 hnice_UW hnice_e2 hnice_e2
    have hadd_eq : push s (fun θ => (1 - gBubble s a b c θ) + ε * g2 θ) =
        fun x => fEps s ε x - bubble s a b c x := by
      rw [hsplit_fn]; ext x; simp [push, add_mul]
    rw [hadd_eq] at hL1
    have hB_exp : B s (fun x => fEps s ε x - bubble s a b c x) (fun x => fEps s ε x - bubble s a b c x) =
        B s (push s (fun θ => 1 - gBubble s a b c θ)) (push s (fun θ => 1 - gBubble s a b c θ)) +
        2 * ε * B s (push s (fun θ => 1 - gBubble s a b c θ)) (phi2 s) +
        ε ^ 2 * B s (phi2 s) (phi2 s) := by
      conv_lhs => arg 2; rw [hsplit_fn]
      rw [hL1, B_symm s (push s (fun θ => 1 - gBubble s a b c θ)),
        B_symm s (push s (fun θ => ε * g2 θ)), hsplit_fn, hL2, hL3, hsm,
        B_smul_left, B_smul_left, B_symm s (push s (fun θ => 1 - gBubble s a b c θ)) (fun x => ε * phi2 s x),
        B_smul_left, B_symm s (phi2 s) (fun x => ε * phi2 s x), B_smul_left,
        B_symm s (phi2 s) (push s (fun θ => 1 - gBubble s a b c θ))]
      ring
    have hcs := B_push_cauchy_schwarz hs0 hs1 hnice_UW niceOnCircle_g2
    set X := B s (push s (fun θ => 1 - gBubble s a b c θ)) (push s (fun θ => 1 - gBubble s a b c θ))
    set Y := B s (push s (fun θ => 1 - gBubble s a b c θ)) (phi2 s)
    set Z := B s (phi2 s) (phi2 s)
    have hX_ge : 9 * ε ^ 2 * Z ≤ X := by dsimp [X]; rwa [← hU_sub]
    have hX_nn : 0 ≤ X := B_push_nonneg _
    have hsqrt_le : |Y| ≤ Real.sqrt X * Real.sqrt Z := by
      rw [← Real.sqrt_mul hX_nn, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have hsqrtX : 3 * ε * Real.sqrt Z ≤ Real.sqrt X := by
      have h1 : (3 * ε * Real.sqrt Z) ^ 2 = 9 * ε ^ 2 * Z := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hB2.le]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * ε * Real.sqrt Z), h1]
      exact Real.sqrt_le_sqrt hX_ge
    have hsq_exp : (Real.sqrt X - ε * Real.sqrt Z) ^ 2 ≤ X + 2 * ε * Y + ε ^ 2 * Z := by
      have hYlb : -(Real.sqrt X * Real.sqrt Z) ≤ Y := (abs_le.mp hsqrt_le).1
      have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_nn
      have hsqZ : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hB2.le
      nlinarith
    have h4 : 4 * ε ^ 2 * Z ≤ (Real.sqrt X - ε * Real.sqrt Z) ^ 2 := by
      have hdiff : 2 * ε * Real.sqrt Z ≤ Real.sqrt X - ε * Real.sqrt Z := by linarith
      have hsqZ : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hB2.le
      nlinarith [mul_nonneg hε0.le (Real.sqrt_nonneg Z)]
    rw [hB_exp]
    nlinarith [sq_nonneg ε]
  · push Not at hfar
    have hW_b := hW_bound ε hεW a b c ha hc hfar
    have hcs := B_push_cauchy_schwarz hs0 hs1 hnice_diff niceOnCircle_g2
    rw [← hfn_eq] at hcs
    change B s (fun x => fEps s ε x - bubble s a b c x) (phi2 s) ^ 2 ≤
      B s (fun x => fEps s ε x - bubble s a b c x) (fun x => fEps s ε x - bubble s a b c x) *
        B s (phi2 s) (phi2 s) at hcs
    have hinner : B s (fun x => fEps s ε x - bubble s a b c x) (phi2 s) =
        ε * B s (phi2 s) (phi2 s) - B s (bubble s a b c) (phi2 s) := by
      have hpush_f : (fun x => fEps s ε x - bubble s a b c x) =
          fun x => push s (gEps ε) x + push s (fun θ => (-1) * gBubble s a b c θ) x := by
        ext x
        have hgb := congrFun (push_gBubble (s := s) ha b c) x
        rw [← hgb]
        simp [fEps, push]
        ring
      have hL1 := B_push_add_left hs0 hs1 (niceOnCircle_gEps ε)
        (niceOnCircle_smul (-1) (niceOnCircle_gBubble hs1 ha b c)) niceOnCircle_g2
      change B s (fun x => push s (gEps ε) x + push s (fun θ => (-1) * gBubble s a b c θ) x) (phi2 s) =
        B s (push s (gEps ε)) (phi2 s) + B s (push s (fun θ => (-1) * gBubble s a b c θ)) (phi2 s) at hL1
      have hsm1 : push s (fun θ => (-1) * gBubble s a b c θ) = fun x => (-1) * bubble s a b c x := by
        rw [← push_gBubble ha b c]; ext x; simp [push]
      rw [hpush_f, hL1, hsm1, B_smul_left]
      have hf_sp : push s (gEps ε) =
          fun x => push s (fun _ => 1) x + push s (fun θ => ε * g2 θ) x := by
        ext x; simp [gEps, push, add_mul]
      have hL2 := B_push_add_left hs0 hs1 (niceOnCircle_const 1)
        (niceOnCircle_smul ε niceOnCircle_g2) niceOnCircle_g2
      change B s (fun x => push s (fun _ => 1) x + push s (fun θ => ε * g2 θ) x) (phi2 s) =
        B s (push s (fun _ => 1)) (phi2 s) + B s (push s (fun θ => ε * g2 θ)) (phi2 s) at hL2
      have hsm2 : push s (fun θ => ε * g2 θ) = fun x => ε * phi2 s x := by
        ext x; simp [push, phi2]; ring
      have hU : push s (fun _ => 1) = U s := by ext x; simp [push, U]
      rw [hf_sp, hL2, hU, hsm2, B_smul_left, B_U_phi2 hs0 hs1]
      ring
    have hCε : C_W * ε ≤ (δ / 2) * B s (phi2 s) (phi2 s) := by
      have hε2 : ε ≤ δ * B s (phi2 s) (phi2 s) / (2 * (C_W + 1)) :=
        hε.2.le.trans (min_le_right _ _)
      have h1 : (C_W + 1) * ε ≤ (δ / 2) * B s (phi2 s) (phi2 s) := by
        have hpos : 0 < 2 * (C_W + 1) := by positivity
        have := mul_le_mul_of_nonneg_left hε2 hpos.le
        have hsimp : 2 * (C_W + 1) * (δ * B s (phi2 s) (phi2 s) / (2 * (C_W + 1))) =
            δ * B s (phi2 s) (phi2 s) := by field_simp [hpos.ne']
        linarith
      nlinarith
    have hlb_in : (1 - δ / 2) * ε * B s (phi2 s) (phi2 s) ≤
        B s (fun x => fEps s ε x - bubble s a b c x) (phi2 s) := by
      rw [hinner]
      have := (abs_le.mp hW_b).2
      nlinarith
    have hlb_pos : 0 ≤ (1 - δ / 2) * ε * B s (phi2 s) (phi2 s) := by
      have : 0 < 1 - δ / 2 := by linarith
      positivity
    have hsq_le : ((1 - δ / 2) * ε * B s (phi2 s) (phi2 s)) ^ 2 ≤
        B s (fun x => fEps s ε x - bubble s a b c x) (phi2 s) ^ 2 :=
      sq_le_sq' (by linarith) hlb_in
    have hdiv : (1 - δ / 2) ^ 2 * ε ^ 2 * B s (phi2 s) (phi2 s) ≤
        B s (fun x => fEps s ε x - bubble s a b c x) (fun x => fEps s ε x - bubble s a b c x) := by
      have h1 : (1 - δ / 2) ^ 2 * ε ^ 2 * B s (phi2 s) (phi2 s) ^ 2 ≤
          B s (fun x => fEps s ε x - bubble s a b c x) (fun x => fEps s ε x - bubble s a b c x) *
            B s (phi2 s) (phi2 s) := by
        have : ((1 - δ / 2) * ε * B s (phi2 s) (phi2 s)) ^ 2 =
            (1 - δ / 2) ^ 2 * ε ^ 2 * B s (phi2 s) (phi2 s) ^ 2 := by ring
        linarith [hsq_le, hcs]
      exact le_of_mul_le_mul_right (by linarith :
        ((1 - δ / 2) ^ 2 * ε ^ 2 * B s (phi2 s) (phi2 s)) * B s (phi2 s) (phi2 s) ≤
        B s (fun x => fEps s ε x - bubble s a b c x) (fun x => fEps s ε x - bubble s a b c x) *
          B s (phi2 s) (phi2 s)) hB2
    have h1d : 1 - δ ≤ (1 - δ / 2) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1d (sq_nonneg ε)) hB2.le).trans hdiv

private lemma upper_bound_H1 : OMA.R_arxiv_2308_16794_R1.H1 := by
  intro s hs0 hs1
  set S : Set ℝ := {q : ℝ | ∃ f : ℝ → ℝ, Admissible s f ∧ q = quotient s f}
  by_cases hb : BddBelow S
  · refine le_of_forall_pos_le_add (fun η hη => ?_)
    let gap : ℝ := 4 * s / (3 + 2 * s)
    have hgap : 0 < gap := by dsimp [gap]; positivity
    obtain ⟨C_num, hC_num, ε_num, hε_num, hnum⟩ := numerator_upper_bound hs0 hs1
    have hB2 : 0 < B s (phi2 s) (phi2 s) := B_phi2_pos hs0 hs1
    let δ : ℝ := min (1 / 2) (η / (2 * (gap + 1) + η))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨ε_d, hε_d, hdist⟩ := distanceSquared_lower_bound hs0 hs1 hδ0 hδ1
    let ε_q : ℝ := (1 - δ) * B s (phi2 s) (phi2 s) * (η / 2) / (C_num + 1)
    have hε_q : 0 < ε_q := by
      have : 0 < 1 - δ := by linarith
      positivity
    let ε : ℝ := min (min ε_num ε_d) ε_q / 2
    have hε0 : 0 < ε := by positivity
    have hε_lt_min : ε < min (min ε_num ε_d) ε_q := by
      dsimp [ε]
      linarith [lt_min (lt_min hε_num hε_d) hε_q]
    have hε_lt_num : ε < ε_num :=
      hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt_d : ε < ε_d :=
      hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_le_q : ε ≤ ε_q :=
      hε_lt_min.le.trans (min_le_right _ _)
    have hD_lb := hdist ε ⟨hε0, hε_lt_d⟩
    have h1d_pos : 0 < 1 - δ := by linarith
    have hD_pos : 0 < distanceSquared s (fEps s ε) :=
      lt_of_lt_of_le (by positivity) hD_lb
    have hadm : Admissible s (fEps s ε) :=
      ⟨(memLp_and_eLpNorm_push hs1 (niceOnCircle_gEps ε)).1, (energy_fEps hs0 hs1 ε).1, hD_pos⟩
    have hq_mem : quotient s (fEps s ε) ∈ S := ⟨fEps s ε, hadm, rfl⟩
    refine (csInf_le hb hq_mem).trans ?_
    unfold quotient
    rw [div_le_iff₀ hD_pos]
    have hnum_b := hnum ε ⟨hε0, hε_lt_num⟩
    have hgap_δ : gap / (1 - δ) ≤ gap + η / 2 := by
      have h1d : 0 < 1 - δ := by linarith
      rw [div_le_iff₀ h1d]
      have hδ_le : δ ≤ η / (2 * (gap + 1) + η) := min_le_right _ _
      have hmul : δ * (2 * (gap + 1) + η) ≤ η := by
        rwa [le_div_iff₀ (by positivity)] at hδ_le
      nlinarith
    have hterm2 : C_num * ε ^ 3 ≤ (η / 2) * ((1 - δ) * ε ^ 2 * B s (phi2 s) (phi2 s)) := by
      have h1 : (C_num + 1) * ε ≤ (1 - δ) * B s (phi2 s) (phi2 s) * (η / 2) := by
        have := mul_le_mul_of_nonneg_left hε_le_q (by linarith : (0 : ℝ) ≤ C_num + 1)
        dsimp [ε_q] at this
        rwa [mul_div_cancel₀ _ (by linarith : (C_num + 1) ≠ 0)] at this
      nlinarith [sq_nonneg ε]
    have hcomb : ε ^ 2 * gap * B s (phi2 s) (phi2 s) + C_num * ε ^ 3 ≤
        (gap + η) * ((1 - δ) * ε ^ 2 * B s (phi2 s) (phi2 s)) := by
      have h1d : 0 < 1 - δ := by linarith
      have hgap_mul : gap ≤ (gap + η / 2) * (1 - δ) := (div_le_iff₀ h1d).mp hgap_δ
      have hfirst : ε ^ 2 * gap * B s (phi2 s) (phi2 s) ≤
          (gap + η / 2) * ((1 - δ) * ε ^ 2 * B s (phi2 s) (phi2 s)) := by
        have := mul_le_mul_of_nonneg_right hgap_mul (mul_nonneg (sq_nonneg ε) hB2.le)
        linarith
      linarith
    have hfin : (gap + η) * ((1 - δ) * ε ^ 2 * B s (phi2 s) (phi2 s)) ≤
        (gap + η) * distanceSquared s (fEps s ε) :=
      mul_le_mul_of_nonneg_left hD_lb (by positivity)
    exact hnum_b.trans (hcomb.trans hfin)
  · rw [Real.sInf_of_not_bddBelow hb]
    positivity

end OMA.Proof_arxiv_2308_16794_R1_H1

theorem OMA.solution : OMA.R_arxiv_2308_16794_R1.H1 :=
  OMA.Proof_arxiv_2308_16794_R1_H1.upper_bound_H1
