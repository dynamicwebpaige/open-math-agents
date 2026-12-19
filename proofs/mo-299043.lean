-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_299043
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IrreducibleDef

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators ContDiff Convolution

namespace MO299043

noncomputable section

/-! ### Section 1: Potential, shift, and speed measure basics -/

def V (a x : ℝ) : ℝ := a ^ 2 / 4 * x ^ 6 - 3 * a / 2 * x ^ 2

def c0 (a : ℝ) : ℝ := (3 * a + 11) / 2

def Wshift (a α x : ℝ) : ℝ := V a x + α

lemma c0_pos {a : ℝ} (ha : 0 < a) : 0 < c0 a := by
  unfold c0; linarith

lemma Wshift_even (a α x : ℝ) : Wshift a α (-x) = Wshift a α x := by
  unfold Wshift V; ring

lemma continuous_Wshift (a α : ℝ) : Continuous (Wshift a α) := by
  unfold Wshift V; fun_prop

lemma Wshift_ge {a α : ℝ} (ha : 0 < a) (hα : c0 a ≤ α) (x : ℝ) :
    1 + a ^ 2 / 8 * x ^ 6 ≤ Wshift a α x := by
  unfold Wshift V c0 at *
  by_cases h : 12 ≤ a * x ^ 4
  · have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have h1 : 0 ≤ a * x ^ 2 * (a * x ^ 4 - 12) / 8 := by positivity
    linarith [show a ^ 2 / 4 * x ^ 6 - 3 * a / 2 * x ^ 2 - a ^ 2 / 8 * x ^ 6 =
        a * x ^ 2 * (a * x ^ 4 - 12) / 8 by ring]
  · push Not at h
    have hsq : (a * x ^ 2) ^ 2 ≤ (a + 3) ^ 2 := by
      have h1 : (a * x ^ 2) ^ 2 = a * (a * x ^ 4) := by ring
      have h2 : a * (a * x ^ 4) ≤ 12 * a := by nlinarith
      have h3 : 12 * a ≤ (a + 3) ^ 2 := by nlinarith [sq_nonneg (a - 3)]
      linarith
    have hax2 : a * x ^ 2 ≤ a + 3 := by
      nlinarith [sq_nonneg (a * x ^ 2), show 0 ≤ a * x ^ 2 by positivity]
    have hx6 : 0 ≤ a ^ 2 / 8 * x ^ 6 := by positivity
    linarith

def weight (a x : ℝ) : ℝ := Real.exp (-a * x ^ 4 / 4)

def sqrtWeight (a x : ℝ) : ℝ := Real.exp (-a * x ^ 4 / 8)

lemma weight_pos (a x : ℝ) : 0 < weight a x := Real.exp_pos _

lemma sqrtWeight_pos (a x : ℝ) : 0 < sqrtWeight a x := Real.exp_pos _

lemma sqrtWeight_sq (a x : ℝ) : sqrtWeight a x * sqrtWeight a x = weight a x := by
  unfold sqrtWeight weight
  rw [← Real.exp_add]
  congr 1; ring

lemma continuous_weight (a : ℝ) : Continuous (weight a) := by
  unfold weight; fun_prop

lemma continuous_sqrtWeight (a : ℝ) : Continuous (sqrtWeight a) := by
  unfold sqrtWeight; fun_prop

lemma exp_neg_abs_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hc 0
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨h2.congr_fun (fun x hx => ?_) measurableSet_Iic,
    h1.congr_fun (fun x hx => ?_) measurableSet_Ioi⟩
  · simp only [mem_Iic] at hx
    rw [abs_of_nonpos hx]
    ring_nf
  · simp only [mem_Ioi] at hx
    rw [abs_of_pos hx]

lemma weight_le_exp_linear {a : ℝ} (ha : 0 < a) (x : ℝ) :
    weight a x ≤ Real.exp (a / 4) * Real.exp (-a / 4 * |x|) := by
  unfold weight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : |x| - 1 ≤ x ^ 4 := by
    by_cases hx : |x| ≤ 1
    · have : 0 ≤ x ^ 4 := by positivity
      linarith
    · push Not at hx
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      have h3 : |x| ≤ |x| ^ 2 := by nlinarith
      have h4 : |x| ^ 2 ≤ x ^ 4 := by nlinarith
      linarith
  nlinarith

lemma integrable_weight {a : ℝ} (ha : 0 < a) : Integrable (weight a) volume := by
  refine ((exp_neg_abs_integrable (show 0 < a / 4 by positivity)).const_mul
    (Real.exp (a / 4))).mono' (continuous_weight a).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (weight_pos a x).le]
  convert weight_le_exp_linear ha x using 2
  ring

lemma integral_weight_pos {a : ℝ} (ha : 0 < a) : 0 < ∫ x : ℝ, weight a x := by
  exact integral_pos_of_integrable_nonneg_nonzero (continuous_weight a) (integrable_weight ha)
    (fun x => (weight_pos a x).le) (ne_of_gt (weight_pos a 0))

lemma isFiniteMeasure_speedMeasure {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := by
  unfold OMA.S_mo_299043.speedMeasure
  refine isFiniteMeasure_withDensity ?_
  have h := (integrable_weight ha).hasFiniteIntegral
  rw [HasFiniteIntegral] at h
  refine ne_of_lt (lt_of_eq_of_lt ?_ h)
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (weight_pos a x).le]
  rfl

lemma speedMeasure_univ_eq (a : ℝ) :
    (OMA.S_mo_299043.speedMeasure a).real Set.univ = ∫ x : ℝ, weight a x := by
  rw [Measure.real, OMA.S_mo_299043.speedMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (weight_pos a x).le)
    (continuous_weight a).aestronglyMeasurable]
  rfl

lemma speedMeasure_univ_pos {a : ℝ} (ha : 0 < a) :
    0 < (OMA.S_mo_299043.speedMeasure a).real Set.univ := by
  rw [speedMeasure_univ_eq a]
  exact integral_weight_pos ha

lemma speedMeasure_ne_zero {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_299043.speedMeasure a ≠ 0 := by
  intro h
  have hp := speedMeasure_univ_pos ha
  simp [h, Measure.real] at hp

lemma integral_speedMeasure {a : ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂(OMA.S_mo_299043.speedMeasure a) = ∫ x, weight a x * f x := by
  unfold OMA.S_mo_299043.speedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [weight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  · exact ENNReal.measurable_ofReal.comp (continuous_weight a).measurable
  · exact Eventually.of_forall fun x => ENNReal.ofReal_lt_top

lemma integrable_speedMeasure_iff {a : ℝ} {f : ℝ → ℝ} :
    Integrable f (OMA.S_mo_299043.speedMeasure a) ↔
      Integrable (fun x => weight a x * f x) volume := by
  unfold OMA.S_mo_299043.speedMeasure
  have hfn : (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4))) =
      fun x => ((Real.toNNReal (weight a x) : ℝ≥0) : ℝ≥0∞) := rfl
  have hmeas : Measurable (fun x : ℝ => Real.toNNReal (weight a x)) :=
    (continuous_weight a).measurable.real_toNNReal
  rw [hfn, integrable_withDensity_iff_integrable_smul₀ hmeas.aemeasurable]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (weight_pos a x).le]

lemma ae_speedMeasure_iff {a : ℝ} {p : ℝ → Prop} :
    (∀ᵐ x ∂(OMA.S_mo_299043.speedMeasure a), p x) ↔ ∀ᵐ x ∂volume, p x := by
  unfold OMA.S_mo_299043.speedMeasure
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4))) :=
    ENNReal.measurable_ofReal.comp (continuous_weight a).measurable
  rw [ae_withDensity_iff hmeas]
  refine ⟨fun h => h.mono fun x hx => hx (by simp [Real.exp_pos]),
    fun h => h.mono fun x hx _ => hx⟩

/-! ### Section 2: Global ODE solution u1'' = W * u1, u1(0) = 1, u1'(0) = 0 -/

private lemma integral_sub_mul_exp {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (x - t) * Real.exp (-α * (x - t)) =
      (1 - (1 + α * x) * Real.exp (-α * x)) / α ^ 2 := by
  let F : ℝ → ℝ := fun t => ((x - t) / α + 1 / α ^ 2) * Real.exp (-α * (x - t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt F ((x - t) * Real.exp (-α * (x - t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t => (x - t) / α + 1 / α ^ 2) (-1 / α) t := by
      have hsub : HasDerivAt (fun t => x - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      simpa using (hsub.div_const α).add_const (1 / α ^ 2)
    have h2 : HasDerivAt (fun t => Real.exp (-α * (x - t))) (α * Real.exp (-α * (x - t))) t := by
      have hsub : HasDerivAt (fun t => -α * (x - t)) α t := by
        have h0 : HasDerivAt (fun t => x - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        exact (h0.const_mul (-α)).congr_deriv (by ring)
      exact hsub.exp.congr_deriv (by ring)
    have hαne : α ≠ 0 := hα.ne'
    exact (h1.mul h2).congr_deriv (by field_simp [hαne]; ring)
  have hint : IntervalIntegrable (fun t => (x - t) * Real.exp (-α * (x - t))) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, Real.exp_zero, zero_div, zero_add, mul_one, sub_zero]
  have hαne : α ≠ 0 := hα.ne'
  field_simp [hαne]
  ring

private lemma integral_sub_mul_exp_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (x - t) * Real.exp (-α * (x - t)) ≤ 1 / α ^ 2 := by
  rw [integral_sub_mul_exp hα x]
  have h1 : 0 ≤ (1 + α * x) * Real.exp (-α * x) := by positivity
  have h2 : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [div_le_div_iff_of_pos_right h2]
  linarith

private def volterraMap (W : ℝ → ℝ) (hW : Continuous W) (R α : ℝ) (hR : 0 ≤ R)
    (h : C(Icc (0 : ℝ) R, ℝ)) : C(Icc (0 : ℝ) R, ℝ) :=
  let hext : ℝ → ℝ := fun t => h (Set.projIcc (0 : ℝ) R hR t)
  ⟨fun x => Real.exp (-α * x.1) +
      x.1 * Real.exp (-α * x.1) * (∫ t in (0 : ℝ)..x.1, Real.exp (α * t) * W t * hext t) -
      Real.exp (-α * x.1) * (∫ t in (0 : ℝ)..x.1, t * Real.exp (α * t) * W t * hext t), by
    have hhext : Continuous hext := h.continuous.comp continuous_projIcc
    have hf1 : Continuous (fun t => Real.exp (α * t) * W t * hext t) := by fun_prop
    have hf2 : Continuous (fun t => t * Real.exp (α * t) * W t * hext t) := by fun_prop
    have hi1 : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (α * t) * W t * hext t) :=
      intervalIntegral.continuous_primitive (fun a b => hf1.intervalIntegrable a b) 0
    have hi2 : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, t * Real.exp (α * t) * W t * hext t) :=
      intervalIntegral.continuous_primitive (fun a b => hf2.intervalIntegrable a b) 0
    fun_prop⟩

private lemma volterraMap_apply (W : ℝ → ℝ) (hW : Continuous W) (R α : ℝ) (hR : 0 ≤ R)
    (h : C(Icc (0 : ℝ) R, ℝ)) (x : Icc (0 : ℝ) R) :
    volterraMap W hW R α hR h x =
      Real.exp (-α * x.1) +
        ∫ t in (0 : ℝ)..x.1, (x.1 - t) * Real.exp (-α * (x.1 - t)) * W t *
          h (Set.projIcc (0 : ℝ) R hR t) := by
  let hext : ℝ → ℝ := fun t => h (Set.projIcc (0 : ℝ) R hR t)
  have hhext : Continuous hext := h.continuous.comp continuous_projIcc
  have hi1 : IntervalIntegrable (fun t => Real.exp (α * t) * W t * hext t) volume 0 x.1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 x.1
  have hi2 : IntervalIntegrable (fun t => t * Real.exp (α * t) * W t * hext t) volume 0 x.1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 x.1
  change Real.exp (-α * x.1) +
      x.1 * Real.exp (-α * x.1) * (∫ t in (0 : ℝ)..x.1, Real.exp (α * t) * W t * hext t) -
      Real.exp (-α * x.1) * (∫ t in (0 : ℝ)..x.1, t * Real.exp (α * t) * W t * hext t) = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    add_sub_assoc, ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hexp : Real.exp (-α * (x.1 - t)) = Real.exp (-α * x.1) * Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma volterraMap_contracting (W : ℝ → ℝ) (hW : Continuous W) (R : ℝ) (hR : 0 ≤ R)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ x ∈ Icc (0 : ℝ) R, |W x| ≤ M)
    {α : ℝ} (hα : 0 < α) (hαM : 2 * M ≤ α ^ 2) :
    ContractingWith (1 / 2 : ℝ≥0) (volterraMap W hW R α hR) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h₁ h₂ => ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs,
    volterraMap_apply, volterraMap_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub]
  · have hbound : ∀ t ∈ Icc (0 : ℝ) x.1,
        ‖(x.1 - t) * Real.exp (-α * (x.1 - t)) * W t *
            h₁ (Set.projIcc (0 : ℝ) R hR t) -
          (x.1 - t) * Real.exp (-α * (x.1 - t)) * W t *
            h₂ (Set.projIcc (0 : ℝ) R hR t)‖ ≤
          (M * dist h₁ h₂) * ((x.1 - t) * Real.exp (-α * (x.1 - t))) := by
      intro t ht
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (Real.exp_pos _).le]
      have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans x.2.2⟩
      have hWt : |W t| ≤ M := hM t htR
      have hdiff : |h₁ (Set.projIcc (0 : ℝ) R hR t) - h₂ (Set.projIcc (0 : ℝ) R hR t)| ≤
          dist h₁ h₂ := by
        simpa [Real.dist_eq] using
          ContinuousMap.dist_apply_le_dist (Set.projIcc (0 : ℝ) R hR t) (f := h₁) (g := h₂)
      have he : 0 ≤ (x.1 - t) * Real.exp (-α * (x.1 - t)) := by
        exact mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos _).le
      calc (x.1 - t) * Real.exp (-α * (x.1 - t)) * |W t| *
              |h₁ (Set.projIcc (0 : ℝ) R hR t) - h₂ (Set.projIcc (0 : ℝ) R hR t)|
          ≤ (x.1 - t) * Real.exp (-α * (x.1 - t)) * M * dist h₁ h₂ := by
            gcongr
        _ = (M * dist h₁ h₂) * ((x.1 - t) * Real.exp (-α * (x.1 - t))) := by ring
    have hint_rhs : IntervalIntegrable
        (fun t => (M * dist h₁ h₂) * ((x.1 - t) * Real.exp (-α * (x.1 - t)))) volume 0 x.1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 x.1
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le x.2.1
      (ae_of_all _ fun t ht => hbound t ⟨ht.1.le, ht.2⟩) hint_rhs
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hle := integral_sub_mul_exp_le hα x.2.1
    have h1 : M * dist h₁ h₂ * (∫ t in (0 : ℝ)..x.1, (x.1 - t) * Real.exp (-α * (x.1 - t))) ≤
        M * dist h₁ h₂ * (1 / α ^ 2) := by
      gcongr
    refine h1.trans ?_
    have hMdiv : M / α ^ 2 ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hα)]
      linarith
    calc M * dist h₁ h₂ * (1 / α ^ 2) = (M / α ^ 2) * dist h₁ h₂ := by ring
      _ ≤ (1 / 2 : ℝ) * dist h₁ h₂ := by gcongr
      _ = ↑(1 / 2 : ℝ≥0) * dist h₁ h₂ := by norm_num
  · exact Continuous.intervalIntegrable
      (by have : Continuous (fun t => h₁ (Set.projIcc 0 R hR t)) :=
            h₁.continuous.comp continuous_projIcc
          fun_prop) 0 x.1
  · exact Continuous.intervalIntegrable
      (by have : Continuous (fun t => h₂ (Set.projIcc 0 R hR t)) :=
            h₂.continuous.comp continuous_projIcc
          fun_prop) 0 x.1

private lemma exists_bound_on_Icc (W : ℝ → ℝ) (hW : Continuous W) (R : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) R, |W x| ≤ M := by
  have hcomp : IsCompact ((fun x => |W x|) '' Icc (0 : ℝ) R) :=
    isCompact_Icc.image (hW.abs)
  obtain ⟨B, hB⟩ := hcomp.bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun x hx => (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

private lemma exists_unique_volterra_Icc (W : ℝ → ℝ) (hW : Continuous W) (R : ℝ) (hR : 0 ≤ R) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 R) ∧
      (∀ x ∈ Icc (0 : ℝ) R, u x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * u t) ∧
      ((∀ x ∈ Icc (0 : ℝ) R, 0 ≤ W x) → ∀ x ∈ Icc (0 : ℝ) R, 1 ≤ u x) ∧
      (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 R) →
        (∀ x ∈ Icc (0 : ℝ) R, v x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * v t) →
        ∀ x ∈ Icc (0 : ℝ) R, v x = u x) := by
  obtain ⟨M, hM1, hM⟩ := exists_bound_on_Icc W hW R
  let α : ℝ := Real.sqrt (2 * M) + 1
  have hM_pos : 0 < M := by linarith
  have hα_pos : 0 < α := by positivity
  have hαM : 2 * M ≤ α ^ 2 := by
    have hsq : Real.sqrt (2 * M) ^ 2 = 2 * M := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt (2 * M) := Real.sqrt_nonneg _
    nlinarith
  have hcontr := volterraMap_contracting W hW R hR hM_pos hM hα_pos hαM
  let hstar : C(Icc (0 : ℝ) R, ℝ) := hcontr.fixedPoint (volterraMap W hW R α hR)
  have hfix : volterraMap W hW R α hR hstar = hstar := hcontr.fixedPoint_isFixedPt
  let u : ℝ → ℝ := fun x => Real.exp (α * x) * hstar (Set.projIcc (0 : ℝ) R hR x)
  have hu_cont : Continuous u := by
    have : Continuous (fun x => hstar (Set.projIcc 0 R hR x)) :=
      hstar.continuous.comp continuous_projIcc
    fun_prop
  have hu_eq : ∀ x ∈ Icc (0 : ℝ) R, u x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * u t := by
    intro x hx
    have hpt : hstar ⟨x, hx⟩ = volterraMap W hW R α hR hstar ⟨x, hx⟩ := by
      rw [hfix]
    rw [volterraMap_apply] at hpt
    have hux : u x = Real.exp (α * x) * hstar ⟨x, hx⟩ := by
      simp [u, Set.projIcc_of_mem hR hx]
    rw [hux, hpt, mul_add, ← Real.exp_add, show α * x + -α * x = 0 by ring, Real.exp_zero,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hexp : Real.exp (α * x) * Real.exp (-α * (x - t)) = Real.exp (α * t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [u]
    calc Real.exp (α * x) * ((x - t) * Real.exp (-α * (x - t)) * W t *
            hstar (Set.projIcc 0 R hR t))
        = (x - t) * W t * ((Real.exp (α * x) * Real.exp (-α * (x - t))) *
            hstar (Set.projIcc 0 R hR t)) := by ring
      _ = (x - t) * W t * (Real.exp (α * t) * hstar (Set.projIcc 0 R hR t)) := by rw [hexp]
  have hu_ge : (∀ x ∈ Icc (0 : ℝ) R, 0 ≤ W x) → ∀ x ∈ Icc (0 : ℝ) R, 1 ≤ u x := by
    intro hWnn
    have hmaps : ∀ h : C(Icc (0 : ℝ) R, ℝ), (∀ x, 0 ≤ h x) →
        ∀ x, 0 ≤ volterraMap W hW R α hR h x := by
      intro h hh x
      rw [volterraMap_apply]
      have h1 : 0 ≤ Real.exp (-α * x.1) := (Real.exp_pos _).le
      have h2 : 0 ≤ ∫ t in (0 : ℝ)..x.1, (x.1 - t) * Real.exp (-α * (x.1 - t)) * W t *
          h (Set.projIcc 0 R hR t) := by
        apply intervalIntegral.integral_nonneg x.2.1
        intro t ht
        have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans x.2.2⟩
        have hWt := hWnn t htR
        have hht := hh (Set.projIcc 0 R hR t)
        have hsub : 0 ≤ x.1 - t := sub_nonneg.mpr ht.2
        have hexp : 0 ≤ Real.exp (-α * (x.1 - t)) := (Real.exp_pos _).le
        positivity
      linarith
    have hiter : ∀ n : ℕ, ∀ x, 0 ≤ ((volterraMap W hW R α hR)^[n] 0) x := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hmaps _ ih
    have htend := hcontr.tendsto_iterate_fixedPoint (0 : C(Icc (0 : ℝ) R, ℝ))
    have hstar_nn : ∀ x, 0 ≤ hstar x := by
      intro x
      have hpt : Tendsto (fun n => ((volterraMap W hW R α hR)^[n] 0) x) atTop (𝓝 (hstar x)) := by
        rw [Metric.tendsto_atTop] at htend ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := htend ε hε
        exact ⟨N, fun n hn => (ContinuousMap.dist_apply_le_dist x).trans_lt (hN n hn)⟩
      exact ge_of_tendsto hpt (Eventually.of_forall fun n => hiter n x)
    intro x hx
    rw [hu_eq x hx]
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..x, (x - t) * W t * u t := by
      apply intervalIntegral.integral_nonneg hx.1
      intro t ht
      have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans hx.2⟩
      have hWt := hWnn t htR
      have hut : 0 ≤ u t := mul_nonneg (Real.exp_pos _).le (hstar_nn _)
      have hsub : 0 ≤ x - t := sub_nonneg.mpr ht.2
      positivity
    linarith
  have hu_uniq : ∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 R) →
      (∀ x ∈ Icc (0 : ℝ) R, v x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * v t) →
      ∀ x ∈ Icc (0 : ℝ) R, v x = u x := by
    intro v hv_cont hv_eq
    let hv : C(Icc (0 : ℝ) R, ℝ) :=
      ⟨fun x => Real.exp (-α * x.1) * v x.1, by
        have hvc : Continuous (fun x : Icc (0 : ℝ) R => v x.1) :=
          continuousOn_iff_continuous_domRestrict.mp hv_cont
        have hexpc : Continuous (fun x : Icc (0 : ℝ) R => Real.exp (-α * x.1)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp continuous_subtype_val
        exact hexpc.mul hvc⟩
    have hv_fix : Function.IsFixedPt (volterraMap W hW R α hR) hv := by
      ext x
      rw [volterraMap_apply]
      have hx := hv_eq x.1 x.2
      have h1 : Real.exp (-α * x.1) * v x.1 = Real.exp (-α * x.1) +
          Real.exp (-α * x.1) * ∫ t in (0 : ℝ)..x.1, (x.1 - t) * W t * v t := by
        rw [hx, mul_add, mul_one]
      change _ = Real.exp (-α * x.1) * v x.1
      rw [h1, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le x.2.1] at ht
      have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans x.2.2⟩
      simp only [hv, ContinuousMap.coe_mk, Set.projIcc_of_mem hR htR]
      have hexp : Real.exp (-α * (x.1 - t)) * Real.exp (-α * t) = Real.exp (-α * x.1) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (x.1 - t) * Real.exp (-α * (x.1 - t)) * W t * (Real.exp (-α * t) * v t)
          = (Real.exp (-α * (x.1 - t)) * Real.exp (-α * t)) * ((x.1 - t) * W t * v t) := by ring
        _ = Real.exp (-α * x.1) * ((x.1 - t) * W t * v t) := by rw [hexp]
    have heq : hv = hstar := hcontr.fixedPoint_unique hv_fix
    intro x hx
    have hpt : hv ⟨x, hx⟩ = hstar ⟨x, hx⟩ := congrArg (fun f => f ⟨x, hx⟩) heq
    simp only [hv, ContinuousMap.coe_mk] at hpt
    have hux : u x = Real.exp (α * x) * hstar ⟨x, hx⟩ := by
      simp [u, Set.projIcc_of_mem hR hx]
    rw [hux, ← hpt, ← mul_assoc, ← Real.exp_add, show α * x + -α * x = 0 by ring,
      Real.exp_zero, one_mul]
  exact ⟨u, hu_cont.continuousOn, hu_eq, hu_ge, hu_uniq⟩

private def u1On (W : ℝ → ℝ) (hW : Continuous W) (R : ℝ) (hR : 0 ≤ R) : ℝ → ℝ :=
  (exists_unique_volterra_Icc W hW R hR).choose

private lemma u1On_spec (W : ℝ → ℝ) (hW : Continuous W) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (u1On W hW R hR) (Icc 0 R) ∧
      (∀ x ∈ Icc (0 : ℝ) R, u1On W hW R hR x =
        1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * u1On W hW R hR t) ∧
      ((∀ x ∈ Icc (0 : ℝ) R, 0 ≤ W x) → ∀ x ∈ Icc (0 : ℝ) R, 1 ≤ u1On W hW R hR x) ∧
      (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 R) →
        (∀ x ∈ Icc (0 : ℝ) R, v x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * v t) →
        ∀ x ∈ Icc (0 : ℝ) R, v x = u1On W hW R hR x) :=
  (exists_unique_volterra_Icc W hW R hR).choose_spec

private lemma u1On_agree (W : ℝ → ℝ) (hW : Continuous W) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (h12 : R₁ ≤ R₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) R₁) :
    u1On W hW R₂ hR₂ x = u1On W hW R₁ hR₁ x := by
  have s1 := u1On_spec W hW R₁ hR₁
  have s2 := u1On_spec W hW R₂ hR₂
  exact s1.2.2.2 (u1On W hW R₂ hR₂)
    (s2.1.mono (Set.Icc_subset_Icc_right h12))
    (fun y hy => s2.2.1 y ⟨hy.1, hy.2.trans h12⟩) x hx

def u1 (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : ℝ :=
  u1On W hW ((Nat.ceil |x| : ℝ) + 1) (by positivity) |x|

lemma u1_eq_u1On (W : ℝ → ℝ) (hW : Continuous W) {R : ℝ} (hR : 0 ≤ R)
    {x : ℝ} (hx : |x| ≤ R) : u1 W hW x = u1On W hW R hR |x| := by
  unfold u1
  let R₁ : ℝ := (Nat.ceil |x| : ℝ) + 1
  have hR₁ : 0 ≤ R₁ := by positivity
  have hx1 : |x| ≤ R₁ := by linarith [Nat.le_ceil |x|]
  rcases le_total R₁ R with h | h
  · exact (u1On_agree W hW hR₁ hR h ⟨abs_nonneg x, hx1⟩).symm
  · exact u1On_agree W hW hR hR₁ h ⟨abs_nonneg x, hx⟩

lemma u1_even (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : u1 W hW (-x) = u1 W hW x := by
  simp [u1]

lemma continuous_u1 (W : ℝ → ℝ) (hW : Continuous W) : Continuous (u1 W hW) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R : ℝ := |x| + 2
  have hR : 0 ≤ R := by positivity
  have hopen : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  have hcont_on : ContinuousOn (fun y => u1On W hW R hR |y|) (Ioo (-R) R) := by
    refine (u1On_spec W hW R hR).1.comp continuous_abs.continuousOn ?_
    intro y hy
    exact ⟨abs_nonneg y, (abs_lt.mpr hy).le⟩
  have heq : (u1 W hW) =ᶠ[𝓝 x] (fun y => u1On W hW R hR |y|) := by
    filter_upwards [hopen] with y hy
    exact u1_eq_u1On W hW hR (abs_lt.mpr hy).le
  exact (hcont_on.continuousAt hopen).congr heq.symm

lemma u1_volterra_nonneg (W : ℝ → ℝ) (hW : Continuous W) {x : ℝ} (hx : 0 ≤ x) :
    u1 W hW x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * u1 W hW t := by
  rw [u1_eq_u1On W hW hx (by rw [abs_of_nonneg hx]), abs_of_nonneg hx,
    (u1On_spec W hW x hx).2.1 x ⟨hx, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hx] at ht
  rw [u1_eq_u1On W hW hx (by rw [abs_of_nonneg ht.1]; exact ht.2), abs_of_nonneg ht.1]

lemma u1_volterra (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x) (x : ℝ) :
    u1 W hW x = 1 + ∫ t in (0 : ℝ)..x, (x - t) * W t * u1 W hW t := by
  rcases le_total 0 x with hx | hx
  · exact u1_volterra_nonneg W hW hx
  · have hnx : 0 ≤ -x := by linarith
    rw [← u1_even W hW x, u1_volterra_nonneg W hW hnx]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x)
      (f := fun t => (x - t) * W t * u1 W hW t)
    simp only [neg_zero, neg_neg] at hcomp
    rw [intervalIntegral.integral_symm x 0, ← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hWeven, u1_even]
    ring

def u1Deriv (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, W t * u1 W hW t

lemma u1_zero (W : ℝ → ℝ) (hW : Continuous W) : u1 W hW 0 = 1 := by
  simpa using u1_volterra_nonneg W hW le_rfl

lemma u1Deriv_zero (W : ℝ → ℝ) (hW : Continuous W) : u1Deriv W hW 0 = 0 := by
  simp [u1Deriv]

lemma hasDerivAt_u1 (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x) (x : ℝ) :
    HasDerivAt (u1 W hW) (u1Deriv W hW x) x := by
  have hu : Continuous (u1 W hW) := continuous_u1 W hW
  have h1 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, W t * u1 W hW t) (W x * u1 W hW x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
      ((hW.mul hu).stronglyMeasurableAtFilter volume (𝓝 x))
      (hW.mul hu).continuousAt
  have h2 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, t * W t * u1 W hW t)
      (x * W x * u1 W hW x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
      ((continuous_id.mul hW |>.mul hu).stronglyMeasurableAtFilter volume (𝓝 x))
      (continuous_id.mul hW |>.mul hu).continuousAt
  have heq : u1 W hW = fun y => 1 + y * (∫ t in (0 : ℝ)..y, W t * u1 W hW t) -
      ∫ t in (0 : ℝ)..y, t * W t * u1 W hW t := by
    ext y
    rw [u1_volterra W hW hWeven y, ← intervalIntegral.integral_const_mul, add_sub_assoc,
      ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 y)
        (Continuous.intervalIntegrable (by fun_prop) 0 y)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [heq]
  have hprod := (hasDerivAt_id x).mul h1
  have htot := ((hprod.const_add (1 : ℝ)).sub h2)
  exact htot.congr_deriv (by simp only [id_eq]; unfold u1Deriv; ring)

lemma hasDerivAt_u1Deriv (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) :
    HasDerivAt (u1Deriv W hW) (W x * u1 W hW x) x := by
  have hu : Continuous (u1 W hW) := continuous_u1 W hW
  exact intervalIntegral.integral_hasDerivAt_right
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
    ((hW.mul hu).stronglyMeasurableAtFilter volume (𝓝 x))
    (hW.mul hu).continuousAt

lemma u1_ge_one (W : ℝ → ℝ) (hW : Continuous W) (hWnn : ∀ x, 0 ≤ W x) (x : ℝ) :
    1 ≤ u1 W hW x := by
  rw [u1_eq_u1On W hW (abs_nonneg x) le_rfl]
  exact (u1On_spec W hW |x| (abs_nonneg x)).2.2.1 (fun y _ => hWnn y) |x| ⟨abs_nonneg x, le_rfl⟩

lemma u1Deriv_nonneg (W : ℝ → ℝ) (hW : Continuous W) (hWnn : ∀ x, 0 ≤ W x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ u1Deriv W hW x := by
  apply intervalIntegral.integral_nonneg hx
  intro t _
  exact mul_nonneg (hWnn t) (by linarith [u1_ge_one W hW hWnn t])

/-! ### Section 3: Growth of u1, decaying solutions vPlus/vMinus, and Green's function G -/

lemma convex_tendsto_zero_deriv_tendsto_zero {f f' : ℝ → ℝ} {R₀ : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hnn : ∀ x, R₀ ≤ x → 0 ≤ f x)
    (hmono : MonotoneOn f' (Ici R₀))
    (htend : Tendsto f atTop (𝓝 0)) :
    (∀ x, R₀ ≤ x → f' x ≤ 0) ∧ Tendsto f' atTop (𝓝 0) := by
  have hle0 : ∀ x, R₀ ≤ x → f' x ≤ 0 := by
    intro x hx
    by_contra hpos
    push Not at hpos
    have hgrow : ∀ y, x ≤ y → f x + f' x * (y - x) ≤ f y := by
      intro y hy
      let g : ℝ → ℝ := fun t => f t - f' x * (t - x)
      have hg : ∀ t ∈ Ici x, 0 ≤ deriv g t := by
        intro t ht
        have hd : HasDerivAt g (f' t - f' x) t := by
          have h1 : HasDerivAt (fun t => f' x * (t - x)) (f' x) t := by
            simpa using ((hasDerivAt_id t).sub_const x).const_mul (f' x)
          exact (hderiv t).sub h1
        rw [hd.deriv]
        exact sub_nonneg.mpr (hmono hx (hx.trans ht) ht)
      have hdiff : DifferentiableOn ℝ g (Ici x) := fun t _ => by
        have h1 : HasDerivAt (fun t => f' x * (t - x)) (f' x) t := by
          simpa using ((hasDerivAt_id t).sub_const x).const_mul (f' x)
        exact ((hderiv t).sub h1).differentiableAt.differentiableWithinAt
      have hm : MonotoneOn g (Ici x) :=
        monotoneOn_of_deriv_nonneg (convex_Ici x) hdiff.continuousOn
          (hdiff.mono interior_subset) (fun t ht => hg t (interior_subset ht))
      have := hm (le_refl x) hy hy
      dsimp only [g] at this
      linarith
    have hinf : Tendsto (fun y : ℝ => f x + f' x * (y - x)) atTop atTop := by
      have h1 : Tendsto (fun y : ℝ => y - x) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-x) tendsto_id
      have h2 : Tendsto (fun y : ℝ => f' x * (y - x)) atTop atTop :=
        Tendsto.const_mul_atTop hpos h1
      exact tendsto_atTop_add_const_left atTop (f x) h2
    have hcontra : Tendsto f atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop x |>.mono hgrow) hinf
    exact not_tendsto_nhds_of_tendsto_atTop hcontra 0 htend
  refine ⟨hle0, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by positivity)
  refine ⟨max R₀ X + 1, fun x hx => ?_⟩
  have hxR₀ : R₀ ≤ x := by linarith [le_max_left R₀ X]
  have hx1R₀ : R₀ ≤ x - 1 := by linarith [le_max_left R₀ X]
  have hx1X : X ≤ x - 1 := by linarith [le_max_right R₀ X]
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (hle0 x hxR₀)]
  have h2 : 0 ≤ f x := hnn x hxR₀
  have hfx1 : f (x - 1) < ε / 2 := by
    have := hX (x - 1) hx1X
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn (x - 1) hx1R₀)] at this
    exact this
  have h3 : f x - f (x - 1) ≤ f' x := by
    let g : ℝ → ℝ := fun t => f' x * t - f t
    have hgd : ∀ t, HasDerivAt g (f' x - f' t) t := fun t => by
      have hd : HasDerivAt (fun t => f' x * t) (f' x) t := by
        simpa using (hasDerivAt_id t).const_mul (f' x)
      exact hd.sub (hderiv t)
    have hm : MonotoneOn g (Icc (x - 1) x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (x - 1) x)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt)
        (fun t _ => (hgd t).differentiableAt.differentiableWithinAt) fun t ht => by
          have ht' := interior_subset ht
          rw [(hgd t).deriv]
          exact sub_nonneg.mpr (hmono (hx1R₀.trans ht'.1) hxR₀ ht'.2)
    have := hm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp only [g] at this
    linarith
  linarith

lemma u1_ge_mul_cosh (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hWnn : ∀ x, 0 ≤ W x) {M x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hWM : ∀ s, x₀ ≤ s → M ^ 2 ≤ W s) {s : ℝ} (hs : x₀ ≤ s) :
    u1 W hW x₀ * Real.cosh (M * (s - x₀)) ≤ u1 W hW s := by
  let h : ℝ → ℝ := fun t =>
    u1Deriv W hW t * Real.cosh (M * (t - x₀)) - M * u1 W hW t * Real.sinh (M * (t - x₀))
  have hh_deriv : ∀ t, HasDerivAt h
      ((W t - M ^ 2) * u1 W hW t * Real.cosh (M * (t - x₀))) t := by
    intro t
    have ha : HasDerivAt (fun t => M * (t - x₀)) M t := by
      simpa using ((hasDerivAt_id t).sub_const x₀).const_mul M
    have hcosh : HasDerivAt (fun t => Real.cosh (M * (t - x₀)))
        (M * Real.sinh (M * (t - x₀))) t :=
      ((Real.hasDerivAt_cosh _).comp t ha).congr_deriv (by ring)
    have hsinh : HasDerivAt (fun t => Real.sinh (M * (t - x₀)))
        (M * Real.cosh (M * (t - x₀))) t :=
      ((Real.hasDerivAt_sinh _).comp t ha).congr_deriv (by ring)
    have h1 := (hasDerivAt_u1Deriv W hW t).mul hcosh
    have h2 := ((hasDerivAt_u1 W hW hWeven t).const_mul M).mul hsinh
    exact (h1.sub h2).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hh_deriv t).deriv]
    have ht' : x₀ ≤ t := interior_subset ht
    have h1 : 0 ≤ W t - M ^ 2 := sub_nonneg.mpr (hWM t ht')
    have h2 : 0 ≤ u1 W hW t := by linarith [u1_ge_one W hW hWnn t]
    have h3 : 0 ≤ Real.cosh (M * (t - x₀)) := (Real.cosh_pos _).le
    positivity
  have hh_nn : ∀ t, x₀ ≤ t → 0 ≤ h t := by
    intro t ht
    have h0 : 0 ≤ h x₀ := by
      dsimp only [h]
      simp only [sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero]
      exact u1Deriv_nonneg W hW hWnn hx₀
    exact h0.trans (hh_mono (le_refl x₀) ht ht)
  let q : ℝ → ℝ := fun t => u1 W hW t / Real.cosh (M * (t - x₀))
  have hq_deriv : ∀ t, HasDerivAt q (h t / Real.cosh (M * (t - x₀)) ^ 2) t := by
    intro t
    have ha : HasDerivAt (fun t => M * (t - x₀)) M t := by
      simpa using ((hasDerivAt_id t).sub_const x₀).const_mul M
    have hcosh : HasDerivAt (fun t => Real.cosh (M * (t - x₀)))
        (M * Real.sinh (M * (t - x₀))) t :=
      ((Real.hasDerivAt_cosh _).comp t ha).congr_deriv (by ring)
    exact ((hasDerivAt_u1 W hW hWeven t).div hcosh (Real.cosh_pos _).ne').congr_deriv (by
      dsimp only [h]; ring)
  have hq_mono : MonotoneOn q (Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hq_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hq_deriv t).deriv]
    exact div_nonneg (hh_nn t (interior_subset ht)) (sq_nonneg _)
  have hqs := hq_mono (le_refl x₀) hs hs
  dsimp only [q] at hqs
  simp only [sub_self, mul_zero, Real.cosh_zero, div_one] at hqs
  exact (le_div_iff₀ (Real.cosh_pos _)).mp hqs

lemma exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]
    linarith [Real.exp_pos x]

lemma u1_ge_cosh (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) : Real.cosh x ≤ u1 W hW x := by
  have hWnn : ∀ t, 0 ≤ W t := fun t => by linarith [hW1 t]
  have hpos : ∀ t, 0 ≤ t → Real.cosh t ≤ u1 W hW t := by
    intro t ht
    have := u1_ge_mul_cosh W hW hWeven hWnn (M := 1) le_rfl (fun s _ => by simpa using hW1 s) ht
    simpa [u1_zero] using this
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · rw [← Real.cosh_neg, ← u1_even W hW x]
    exact hpos (-x) (by linarith)

lemma u1_inv_sq_integrable (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) : Integrable (fun s => (u1 W hW s)⁻¹ ^ 2) volume := by
  have hu_pos : ∀ s, 0 < u1 W hW s := fun s => lt_of_lt_of_le (Real.cosh_pos s) (u1_ge_cosh W hW hWeven hW1 s)
  have hcont : Continuous (fun s => (u1 W hW s)⁻¹ ^ 2) :=
    ((continuous_u1 W hW).inv₀ (fun s => (hu_pos s).ne')).pow 2
  refine ((exp_neg_abs_integrable (show (0 : ℝ) < 2 by norm_num)).const_mul 4).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcosh := (exp_abs_div_two_le_cosh s).trans (u1_ge_cosh W hW hWeven hW1 s)
  have hinv : (u1 W hW s)⁻¹ ≤ 2 * Real.exp (-|s|) := by
    rw [inv_le_iff_one_le_mul₀ (hu_pos s)]
    have hexp : Real.exp (-|s|) * Real.exp |s| = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have : 2 * Real.exp (-|s|) * (Real.exp |s| / 2) = 1 := by linarith [hexp]
    have hnn : 0 ≤ 2 * Real.exp (-|s|) := by positivity
    nlinarith
  have hsq : (u1 W hW s)⁻¹ ^ 2 ≤ (2 * Real.exp (-|s|)) ^ 2 := by
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hu_pos s).le) hinv 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num

def CW (W : ℝ → ℝ) (hW : Continuous W) : ℝ :=
  ∫ s : ℝ, (u1 W hW s)⁻¹ ^ 2

lemma CW_pos (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) : 0 < CW W hW := by
  have hu_pos : ∀ s, 0 < u1 W hW s := fun s => lt_of_lt_of_le (Real.cosh_pos s) (u1_ge_cosh W hW hWeven hW1 s)
  have hcont : Continuous (fun s => (u1 W hW s)⁻¹ ^ 2) :=
    ((continuous_u1 W hW).inv₀ (fun s => (hu_pos s).ne')).pow 2
  have h0 : (u1 W hW 0)⁻¹ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (inv_pos.mpr (hu_pos 0)))
  exact integral_pos_of_integrable_nonneg_nonzero hcont (u1_inv_sq_integrable W hW hWeven hW1)
    (fun s => sq_nonneg _) h0

private lemma setIntegral_Ioi_eq_sub {g : ℝ → ℝ} (hg : Integrable g volume) (x : ℝ) :
    ∫ s in Ioi x, g s = (∫ s in Ioi (0 : ℝ), g s) - ∫ s in (0 : ℝ)..x, g s := by
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioi x) := Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn]
    ring
  · rw [intervalIntegral.integral_of_ge hx]
    have hunion : Ioi x = Ioc x 0 ∪ Ioi (0 : ℝ) := (Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Ioc x 0) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn]
    ring

private lemma hasDerivAt_setIntegral_Ioi {g : ℝ → ℝ} (hgc : Continuous g)
    (hg : Integrable g volume) (x : ℝ) :
    HasDerivAt (fun t => ∫ s in Ioi t, g s) (-g x) x := by
  have heq : (fun t => ∫ s in Ioi t, g s) =
      fun t => (∫ s in Ioi (0 : ℝ), g s) - ∫ s in (0 : ℝ)..t, g s :=
    funext (setIntegral_Ioi_eq_sub hg)
  rw [heq]
  have hd : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 x)
      (hgc.stronglyMeasurableAtFilter volume (𝓝 x)) hgc.continuousAt
  exact (hd.const_sub _).congr_deriv (by ring)

def vPlus (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : ℝ :=
  u1 W hW x * ∫ s in Ioi x, (u1 W hW s)⁻¹ ^ 2

def vPlusDeriv (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : ℝ :=
  u1Deriv W hW x * (∫ s in Ioi x, (u1 W hW s)⁻¹ ^ 2) - (u1 W hW x)⁻¹

def vMinus (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : ℝ :=
  vPlus W hW (-x)

def vMinusDeriv (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) : ℝ :=
  -vPlusDeriv W hW (-x)

lemma hasDerivAt_vPlus (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) :
    HasDerivAt (vPlus W hW) (vPlusDeriv W hW x) x := by
  have hu_pos : ∀ s, 0 < u1 W hW s := fun s => lt_of_lt_of_le (Real.cosh_pos s) (u1_ge_cosh W hW hWeven hW1 s)
  have hcont : Continuous (fun s => (u1 W hW s)⁻¹ ^ 2) :=
    ((continuous_u1 W hW).inv₀ (fun s => (hu_pos s).ne')).pow 2
  have hI := hasDerivAt_setIntegral_Ioi hcont (u1_inv_sq_integrable W hW hWeven hW1) x
  have h1 := (hasDerivAt_u1 W hW hWeven x).mul hI
  refine h1.congr_deriv ?_
  unfold vPlusDeriv
  have hne : u1 W hW x ≠ 0 := (hu_pos x).ne'
  field_simp [hne]
  ring

lemma hasDerivAt_vPlusDeriv (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) :
    HasDerivAt (vPlusDeriv W hW) (W x * vPlus W hW x) x := by
  have hu_pos : ∀ s, 0 < u1 W hW s := fun s => lt_of_lt_of_le (Real.cosh_pos s) (u1_ge_cosh W hW hWeven hW1 s)
  have hcont : Continuous (fun s => (u1 W hW s)⁻¹ ^ 2) :=
    ((continuous_u1 W hW).inv₀ (fun s => (hu_pos s).ne')).pow 2
  have hI := hasDerivAt_setIntegral_Ioi hcont (u1_inv_sq_integrable W hW hWeven hW1) x
  have h1 := (hasDerivAt_u1Deriv W hW x).mul hI
  have h2 := (hasDerivAt_u1 W hW hWeven x).inv (hu_pos x).ne'
  refine (h1.sub h2).congr_deriv ?_
  unfold vPlus
  have hne : u1 W hW x ≠ 0 := (hu_pos x).ne'
  field_simp [hne]
  ring

lemma hasDerivAt_vMinus (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) :
    HasDerivAt (vMinus W hW) (vMinusDeriv W hW x) x := by
  have h1 := (hasDerivAt_vPlus W hW hWeven hW1 (-x)).comp x (hasDerivAt_neg x)
  exact h1.congr_deriv (by unfold vMinusDeriv; ring)

lemma hasDerivAt_vMinusDeriv (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) :
    HasDerivAt (vMinusDeriv W hW) (W x * vMinus W hW x) x := by
  have h1 := ((hasDerivAt_vPlusDeriv W hW hWeven hW1 (-x)).comp x (hasDerivAt_neg x)).neg
  exact h1.congr_deriv (by unfold vMinus; rw [hWeven]; ring)

lemma vPlus_pos (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) : 0 < vPlus W hW x := by
  have hu_pos : ∀ s, 0 < u1 W hW s := fun s => lt_of_lt_of_le (Real.cosh_pos s) (u1_ge_cosh W hW hWeven hW1 s)
  have hcont : Continuous (fun s => (u1 W hW s)⁻¹ ^ 2) :=
    ((continuous_u1 W hW).inv₀ (fun s => (hu_pos s).ne')).pow 2
  have hint : 0 < ∫ s in Ioi x, (u1 W hW s)⁻¹ ^ 2 := by
    have hsub : ∫ s in Ioc x (x + 1), (u1 W hW s)⁻¹ ^ 2 ≤ ∫ s in Ioi x, (u1 W hW s)⁻¹ ^ 2 :=
      setIntegral_mono_set (u1_inv_sq_integrable W hW hWeven hW1).integrableOn
        (Eventually.of_forall fun s => sq_nonneg _) (Eventually.of_forall fun s hs => hs.1)
    have hpos_int : 0 < ∫ s in Ioc x (x + 1), (u1 W hW s)⁻¹ ^ 2 := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
        (fun s _ => sq_nonneg _) ⟨x, ⟨le_rfl, by linarith⟩, sq_pos_of_pos (inv_pos.mpr (hu_pos x))⟩
    linarith
  exact mul_pos (hu_pos x) hint

lemma vMinus_pos (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) : 0 < vMinus W hW x :=
  vPlus_pos W hW hWeven hW1 (-x)

lemma vPlus_add_vMinus (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) :
    vPlus W hW x + vMinus W hW x = CW W hW * u1 W hW x := by
  let g : ℝ → ℝ := fun s => (u1 W hW s)⁻¹ ^ 2
  have hg : Integrable g volume := u1_inv_sq_integrable W hW hWeven hW1
  have hgeven : ∀ s, g (-s) = g s := fun s => by simp [g, u1_even]
  have hneg : ∫ s in Ioi (-x), g s = ∫ s in Iic x, g s := by
    have h1 := integral_comp_neg_Ioi (f := g) (-x)
    simp only [neg_neg] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => (hgeven s).symm
  unfold vMinus vPlus CW
  rw [u1_even, ← mul_add]
  change u1 W hW x * ((∫ s in Ioi x, g s) + (∫ s in Ioi (-x), g s)) = (∫ s, g s) * u1 W hW x
  rw [hneg, mul_comm (∫ s, g s)]
  congr 1
  rw [add_comm, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg.integrableOn
    hg.integrableOn, Iic_union_Ioi, setIntegral_univ]

lemma wronskian_vMinus_vPlus (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x : ℝ) :
    vMinusDeriv W hW x * vPlus W hW x - vMinus W hW x * vPlusDeriv W hW x = CW W hW := by
  let wr : ℝ → ℝ := fun t =>
    vMinusDeriv W hW t * vPlus W hW t - vMinus W hW t * vPlusDeriv W hW t
  have hwr_deriv : ∀ t, HasDerivAt wr 0 t := by
    intro t
    have h1 := (hasDerivAt_vMinusDeriv W hW hWeven hW1 t).mul
      (hasDerivAt_vPlus W hW hWeven hW1 t)
    have h2 := (hasDerivAt_vMinus W hW hWeven hW1 t).mul
      (hasDerivAt_vPlusDeriv W hW hWeven hW1 t)
    exact (h1.sub h2).congr_deriv (by ring)
  have hconst : wr x = wr 0 :=
    is_const_of_deriv_eq_zero (fun t => (hwr_deriv t).differentiableAt)
      (fun t => (hwr_deriv t).deriv) x 0
  rw [show vMinusDeriv W hW x * vPlus W hW x - vMinus W hW x * vPlusDeriv W hW x = wr x from rfl,
    hconst]
  dsimp only [wr]
  have hv0 : vPlus W hW 0 + vMinus W hW 0 = CW W hW := by
    simpa [u1_zero] using vPlus_add_vMinus W hW hWeven hW1 0
  have heq0 : vMinus W hW 0 = vPlus W hW 0 := by simp [vMinus]
  have hd0 : vPlusDeriv W hW 0 = -1 := by
    simp [vPlusDeriv, u1Deriv_zero, u1_zero]
  have hmd0 : vMinusDeriv W hW 0 = 1 := by
    simp [vMinusDeriv, hd0]
  rw [hmd0, hd0, heq0]
  linarith

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∫ s in Ioi x, Real.exp (-c * (s - x)) = 1 / c := by
  let F : ℝ → ℝ := fun s => -Real.exp (-c * (s - x)) / c
  have hderiv : ∀ s ∈ Ici x, HasDerivAt F (Real.exp (-c * (s - x))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -c * (s - x)) (-c) s := by
      simpa using ((hasDerivAt_id s).sub_const x).const_mul (-c)
    have h2 := (h1.exp.neg).div_const c
    exact h2.congr_deriv (by field_simp [hc.ne'])
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * (s - x)) atTop atBot := by
      have ha : Tendsto (fun s : ℝ => s - x) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-x) tendsto_id
      exact Tendsto.const_mul_atTop_of_neg (by linarith) ha
    have h2 : Tendsto (fun s : ℝ => Real.exp (-c * (s - x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [F] using (h2.neg).div_const c
  have hint : IntegrableOn (fun s => Real.exp (-c * (s - x))) (Ioi x) volume := by
    have hbase : IntegrableOn (fun s => Real.exp (c * x) * Real.exp (-c * s)) (Ioi x) volume :=
      (integrableOn_exp_mul_Ioi (show -c < 0 by linarith) x).const_mul (Real.exp (c * x))
    refine hbase.congr_fun (fun s _ => ?_) measurableSet_Ioi
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hval]
  simp only [F, sub_self, mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg, one_div]

lemma vPlus_le_of_lower_bound (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x)
    (hWM : ∀ s, x ≤ s → M ^ 2 ≤ W s) :
    vPlus W hW x ≤ 2 / (M * u1 W hW x) := by
  have hWnn : ∀ s, 0 ≤ W s := fun s => by linarith [hW1 s]
  have hux : 0 < u1 W hW x := lt_of_lt_of_le (Real.cosh_pos x) (u1_ge_cosh W hW hWeven hW1 x)
  have hbound : ∀ s ∈ Ioi x, (u1 W hW s)⁻¹ ^ 2 ≤
      4 / u1 W hW x ^ 2 * Real.exp (-(2 * M) * (s - x)) := by
    intro s hs
    have hge := u1_ge_mul_cosh W hW hWeven hWnn hx hWM (le_of_lt hs)
    have hcosh : Real.exp (M * (s - x)) / 2 ≤ Real.cosh (M * (s - x)) := by
      have := exp_abs_div_two_le_cosh (M * (s - x))
      rwa [abs_of_nonneg (mul_nonneg hM.le (sub_nonneg.mpr (le_of_lt hs)))] at this
    have hus : u1 W hW x * (Real.exp (M * (s - x)) / 2) ≤ u1 W hW s :=
      (mul_le_mul_of_nonneg_left hcosh hux.le).trans hge
    have hus_pos : 0 < u1 W hW s := lt_of_lt_of_le (Real.cosh_pos s) (u1_ge_cosh W hW hWeven hW1 s)
    have hinv : (u1 W hW s)⁻¹ ≤ (2 / u1 W hW x) * Real.exp (-M * (s - x)) := by
      rw [inv_le_iff_one_le_mul₀ hus_pos]
      have hexp : Real.exp (-M * (s - x)) * Real.exp (M * (s - x)) = 1 := by
        rw [← Real.exp_add, show -M * (s - x) + M * (s - x) = 0 by ring, Real.exp_zero]
      have h1 : (2 / u1 W hW x) * Real.exp (-M * (s - x)) *
          (u1 W hW x * (Real.exp (M * (s - x)) / 2)) = 1 := by
        calc (2 / u1 W hW x) * Real.exp (-M * (s - x)) *
                (u1 W hW x * (Real.exp (M * (s - x)) / 2))
            = (u1 W hW x / u1 W hW x) * (Real.exp (-M * (s - x)) * Real.exp (M * (s - x))) := by ring
          _ = 1 := by rw [div_self hux.ne', hexp, mul_one]
      have hnn : 0 ≤ (2 / u1 W hW x) * Real.exp (-M * (s - x)) := by positivity
      calc 1 = (2 / u1 W hW x) * Real.exp (-M * (s - x)) *
              (u1 W hW x * (Real.exp (M * (s - x)) / 2)) := h1.symm
        _ ≤ (2 / u1 W hW x) * Real.exp (-M * (s - x)) * u1 W hW s :=
            mul_le_mul_of_nonneg_left hus hnn
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hus_pos.le) hinv 2
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, ← Real.exp_nat_mul]
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2sq]
    congr 2
    push_cast; ring
  have hint_rhs : IntegrableOn (fun s => 4 / u1 W hW x ^ 2 * Real.exp (-(2 * M) * (s - x)))
      (Ioi x) volume := by
    have hbase : IntegrableOn (fun s => Real.exp (2 * M * x) * Real.exp (-(2 * M) * s))
        (Ioi x) volume :=
      (integrableOn_exp_mul_Ioi (show -(2 * M) < 0 by linarith) x).const_mul (Real.exp (2 * M * x))
    have hexp : IntegrableOn (fun s => Real.exp (-(2 * M) * (s - x))) (Ioi x) volume := by
      refine hbase.congr_fun (fun s _ => ?_) measurableSet_Ioi
      dsimp only
      rw [← Real.exp_add]; congr 1; ring
    exact hexp.const_mul _
  have hmono := setIntegral_mono_on (u1_inv_sq_integrable W hW hWeven hW1).integrableOn
    hint_rhs measurableSet_Ioi hbound
  rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity) x] at hmono
  unfold vPlus
  have hmul := mul_le_mul_of_nonneg_left hmono hux.le
  refine hmul.trans_eq ?_
  field_simp [hux.ne', hM.ne']
  ring

lemma vPlus_tendsto_zero (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) :
    Tendsto (vPlus W hW) atTop (𝓝 0) ∧ Tendsto (vPlusDeriv W hW) atTop (𝓝 0) := by
  have hv_tend : Tendsto (vPlus W hW) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun x _ =>
      (vPlus_pos W hW hWeven hW1 x).le)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx => ?_)
      (by
        have h1 : Tendsto (fun x : ℝ => -x) atTop atBot :=
          tendsto_neg_atTop_atBot
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 : ℝ))
    have h1 := vPlus_le_of_lower_bound W hW hWeven hW1 one_pos hx (fun s _ => by simpa using hW1 s)
    have h2 : Real.exp x / 2 ≤ u1 W hW x := by
      have := (exp_abs_div_two_le_cosh x).trans (u1_ge_cosh W hW hWeven hW1 x)
      rwa [abs_of_nonneg hx] at this
    have hux : 0 < u1 W hW x := lt_of_lt_of_le (Real.cosh_pos x) (u1_ge_cosh W hW hWeven hW1 x)
    refine h1.trans ?_
    rw [one_mul, div_le_iff₀ hux]
    have hexp : 4 * Real.exp (-x) * (Real.exp x / 2) = 2 := by
      have h : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hnn : 0 ≤ 4 * Real.exp (-x) := by positivity
    nlinarith
  have hmono : MonotoneOn (vPlusDeriv W hW) (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hasDerivAt_vPlusDeriv W hW hWeven hW1 x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_vPlusDeriv W hW hWeven hW1 x).differentiableAt.differentiableWithinAt)
      fun x _ => ?_
    rw [(hasDerivAt_vPlusDeriv W hW hWeven hW1 x).deriv]
    exact mul_nonneg (by linarith [hW1 x]) (vPlus_pos W hW hWeven hW1 x).le
  exact ⟨hv_tend, (convex_tendsto_zero_deriv_tendsto_zero
    (hasDerivAt_vPlus W hW hWeven hW1)
    (fun x _ => (vPlus_pos W hW hWeven hW1 x).le) hmono hv_tend).2⟩

lemma vMinus_tendsto_zero (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) :
    Tendsto (vMinus W hW) atBot (𝓝 0) ∧ Tendsto (vMinusDeriv W hW) atBot (𝓝 0) := by
  have h := vPlus_tendsto_zero W hW hWeven hW1
  refine ⟨h.1.comp tendsto_neg_atBot_atTop, ?_⟩
  unfold vMinusDeriv
  simpa using (h.2.comp tendsto_neg_atBot_atTop).neg

def G (W : ℝ → ℝ) (hW : Continuous W) (x y : ℝ) : ℝ :=
  (CW W hW)⁻¹ * vMinus W hW (min x y) * vPlus W hW (max x y)

lemma G_symm (W : ℝ → ℝ) (hW : Continuous W) (x y : ℝ) : G W hW x y = G W hW y x := by
  simp [G, min_comm, max_comm]

lemma G_neg_neg (W : ℝ → ℝ) (hW : Continuous W) (x y : ℝ) :
    G W hW (-y) (-x) = G W hW x y := by
  unfold G vMinus
  rw [min_neg_neg, max_neg_neg, neg_neg, min_comm, max_comm]
  ring

lemma G_pos (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) (x y : ℝ) : 0 < G W hW x y := by
  unfold G
  have h1 := CW_pos W hW hWeven hW1
  have h2 := vMinus_pos W hW hWeven hW1 (min x y)
  have h3 := vPlus_pos W hW hWeven hW1 (max x y)
  positivity

lemma continuous_G (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) : Continuous (fun p : ℝ × ℝ => G W hW p.1 p.2) := by
  have hvp : Continuous (vPlus W hW) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_vPlus W hW hWeven hW1 x).continuousAt
  have hvm : Continuous (vMinus W hW) := hvp.comp continuous_neg
  unfold G
  exact (continuous_const.mul (hvm.comp (continuous_fst.min continuous_snd))).mul
    (hvp.comp (continuous_fst.max continuous_snd))

def CG (W : ℝ → ℝ) (hW : Continuous W) : ℝ := max 4 (16 / CW W hW)

lemma CG_pos (W : ℝ → ℝ) (hW : Continuous W) : 0 < CG W hW := by
  unfold CG; positivity

lemma G_bound (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) (x y : ℝ) :
    G W hW x y ≤ CG W hW * Real.exp (-|x - y|) / Real.sqrt (1 + β * (max |x| |y|) ^ 6) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by
    have : 0 ≤ β * s ^ 6 := by positivity
    linarith [hWge s]
  have hWnn : ∀ s, 0 ≤ W s := fun s => by linarith [hW1 s]
  have hCW : 0 < CW W hW := CW_pos W hW hWeven hW1
  have hv_le : ∀ z, 0 ≤ z → vPlus W hW z ≤ 2 / (Real.sqrt (1 + β * z ^ 6) * u1 W hW z) := by
    intro z hz
    have hM : 0 < Real.sqrt (1 + β * z ^ 6) := Real.sqrt_pos.mpr (by positivity)
    refine vPlus_le_of_lower_bound W hW hWeven hW1 hM hz fun s hs => ?_
    rw [Real.sq_sqrt (by positivity)]
    have hz6 : z ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ hz hs 6
    nlinarith [hWge s]
  have hcase_nonneg : ∀ a b, 0 ≤ a → a ≤ b →
      G W hW a b ≤ CG W hW * Real.exp (-|a - b|) / Real.sqrt (1 + β * (max |a| |b|) ^ 6) := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    have hmin : min a b = a := min_eq_left hab
    have hmax : max a b = b := max_eq_right hab
    have hmax_abs : max |a| |b| = b := by rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_right hab]
    have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    unfold G
    rw [hmin, hmax, hmax_abs, habs]
    have hvm : vMinus W hW a ≤ CW W hW * u1 W hW a := by
      linarith [vPlus_add_vMinus W hW hWeven hW1 a, vPlus_pos W hW hWeven hW1 a]
    have hvp := hv_le b hb
    have hu_ratio : u1 W hW a * (Real.exp (b - a) / 2) ≤ u1 W hW b := by
      have h1 : u1 W hW a * Real.cosh (b - a) ≤ u1 W hW b := by
        simpa using u1_ge_mul_cosh W hW hWeven hWnn (M := 1) ha (fun s _ => by simpa using hW1 s) hab
      have h2 := exp_abs_div_two_le_cosh (b - a)
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h2
      have hua : 0 < u1 W hW a := lt_of_lt_of_le (Real.cosh_pos a) (u1_ge_cosh W hW hWeven hW1 a)
      exact (mul_le_mul_of_nonneg_left h2 hua.le).trans h1
    have hub : 0 < u1 W hW b := lt_of_lt_of_le (Real.cosh_pos b) (u1_ge_cosh W hW hWeven hW1 b)
    have hsq : 0 < Real.sqrt (1 + β * b ^ 6) := Real.sqrt_pos.mpr (by positivity)
    have hstep1 : (CW W hW)⁻¹ * vMinus W hW a * vPlus W hW b ≤
        u1 W hW a * (2 / (Real.sqrt (1 + β * b ^ 6) * u1 W hW b)) := by
      have h1 : (CW W hW)⁻¹ * vMinus W hW a ≤ u1 W hW a := by
        rw [inv_mul_le_iff₀ hCW]
        exact hvm
      calc (CW W hW)⁻¹ * vMinus W hW a * vPlus W hW b
          ≤ u1 W hW a * vPlus W hW b :=
            mul_le_mul_of_nonneg_right h1 (vPlus_pos W hW hWeven hW1 b).le
        _ ≤ u1 W hW a * (2 / (Real.sqrt (1 + β * b ^ 6) * u1 W hW b)) :=
            mul_le_mul_of_nonneg_left hvp (by linarith [u1_ge_one W hW hWnn a])
    refine hstep1.trans ?_
    have h4 : (4 : ℝ) ≤ CG W hW := le_max_left _ _
    have hexp : Real.exp (-(b - a)) * Real.exp (b - a) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show u1 W hW a * (2 / (Real.sqrt (1 + β * b ^ 6) * u1 W hW b)) =
        (2 * u1 W hW a / u1 W hW b) / Real.sqrt (1 + β * b ^ 6) by ring]
    apply div_le_div_of_nonneg_right _ hsq.le
    rw [div_le_iff₀ hub]
    have hnn : 0 ≤ Real.exp (-(b - a)) := (Real.exp_pos _).le
    have hmul : 4 * Real.exp (-(b - a)) * (u1 W hW a * (Real.exp (b - a) / 2)) ≤
        4 * Real.exp (-(b - a)) * u1 W hW b :=
      mul_le_mul_of_nonneg_left hu_ratio (by positivity)
    have hsimp : 4 * Real.exp (-(b - a)) * (u1 W hW a * (Real.exp (b - a) / 2)) =
        2 * u1 W hW a := by
      calc 4 * Real.exp (-(b - a)) * (u1 W hW a * (Real.exp (b - a) / 2))
          = 2 * u1 W hW a * (Real.exp (-(b - a)) * Real.exp (b - a)) := by ring
        _ = 2 * u1 W hW a := by rw [hexp, mul_one]
    have hcg : 4 * Real.exp (-(b - a)) * u1 W hW b ≤ CG W hW * Real.exp (-(b - a)) * u1 W hW b := by
      gcongr
    linarith
  have hcase_le : ∀ a b, a ≤ b →
      G W hW a b ≤ CG W hW * Real.exp (-|a - b|) / Real.sqrt (1 + β * (max |a| |b|) ^ 6) := by
    intro a b hab
    rcases le_total 0 a with ha | ha
    · exact hcase_nonneg a b ha hab
    · rcases le_total 0 b with hb | hb
      · -- a ≤ 0 ≤ b
        unfold G
        rw [min_eq_left hab, max_eq_right hab]
        have hvm : vMinus W hW a ≤ 2 / (Real.sqrt (1 + β * (-a) ^ 6) * u1 W hW (-a)) :=
          hv_le (-a) (by linarith)
        have hvp : vPlus W hW b ≤ 2 / (Real.sqrt (1 + β * b ^ 6) * u1 W hW b) := hv_le b hb
        have hua : Real.exp (-a) / 2 ≤ u1 W hW (-a) := by
          have := (exp_abs_div_two_le_cosh (-a)).trans (u1_ge_cosh W hW hWeven hW1 (-a))
          rwa [abs_of_nonneg (by linarith)] at this
        have hub : Real.exp b / 2 ≤ u1 W hW b := by
          have := (exp_abs_div_two_le_cosh b).trans (u1_ge_cosh W hW hWeven hW1 b)
          rwa [abs_of_nonneg hb] at this
        have hua_pos : 0 < u1 W hW (-a) := by linarith [Real.exp_pos (-a)]
        have hub_pos : 0 < u1 W hW b := by linarith [Real.exp_pos b]
        have hsqa : 1 ≤ Real.sqrt (1 + β * (-a) ^ 6) :=
          Real.one_le_sqrt.mpr (by linarith [show 0 ≤ β * (-a) ^ 6 by positivity])
        have hsqb : 1 ≤ Real.sqrt (1 + β * b ^ 6) :=
          Real.one_le_sqrt.mpr (by linarith [show 0 ≤ β * b ^ 6 by positivity])
        have hsq_max : Real.sqrt (1 + β * (max |a| |b|) ^ 6) ≤
            Real.sqrt (1 + β * (-a) ^ 6) * Real.sqrt (1 + β * b ^ 6) := by
          rw [abs_of_nonpos ha, abs_of_nonneg hb]
          rcases le_total (-a) b with h | h
          · rw [max_eq_right h]
            nlinarith
          · rw [max_eq_left h]
            nlinarith
        have hvm2 : vMinus W hW a ≤ 4 * Real.exp a / Real.sqrt (1 + β * (-a) ^ 6) := by
          refine hvm.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hexp : Real.exp a * Real.exp (-a) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 : 4 * Real.exp a * (Real.exp (-a) / 2) = 2 := by linarith
          have h2 : 4 * Real.exp a * (Real.exp (-a) / 2) ≤ 4 * Real.exp a * u1 W hW (-a) :=
            mul_le_mul_of_nonneg_left hua (by positivity)
          nlinarith
        have hvp2 : vPlus W hW b ≤ 4 * Real.exp (-b) / Real.sqrt (1 + β * b ^ 6) := by
          refine hvp.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hexp : Real.exp (-b) * Real.exp b = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have h1 : 4 * Real.exp (-b) * (Real.exp b / 2) = 2 := by linarith
          have h2 : 4 * Real.exp (-b) * (Real.exp b / 2) ≤ 4 * Real.exp (-b) * u1 W hW b :=
            mul_le_mul_of_nonneg_left hub (by positivity)
          nlinarith
        have hprod : (CW W hW)⁻¹ * vMinus W hW a * vPlus W hW b ≤
            (16 / CW W hW) * Real.exp (a - b) /
              (Real.sqrt (1 + β * (-a) ^ 6) * Real.sqrt (1 + β * b ^ 6)) := by
          have h1 := mul_le_mul hvm2 hvp2 (vPlus_pos W hW hWeven hW1 b).le (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCW.le)
          rw [mul_assoc]
          refine h2.trans_eq ?_
          rw [show Real.exp (a - b) = Real.exp a * Real.exp (-b) by
            rw [← Real.exp_add, sub_eq_add_neg]]
          ring_nf
        refine hprod.trans ?_
        have habs : -|a - b| = a - b := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; ring
        rw [habs]
        have hcg : 16 / CW W hW ≤ CG W hW := le_max_right _ _
        have hsq_pos : 0 < Real.sqrt (1 + β * (max |a| |b|) ^ 6) := Real.sqrt_pos.mpr (by positivity)
        calc (16 / CW W hW) * Real.exp (a - b) /
                (Real.sqrt (1 + β * (-a) ^ 6) * Real.sqrt (1 + β * b ^ 6))
            ≤ (16 / CW W hW) * Real.exp (a - b) / Real.sqrt (1 + β * (max |a| |b|) ^ 6) :=
              div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_max
          _ ≤ CG W hW * Real.exp (a - b) / Real.sqrt (1 + β * (max |a| |b|) ^ 6) := by
              gcongr
      · -- a ≤ b ≤ 0
        rw [← G_neg_neg W hW a b]
        have h := hcase_nonneg (-b) (-a) (by linarith) (by linarith)
        have h1 : |-b - -a| = |a - b| := by congr 1; ring
        simpa only [abs_neg, max_comm, h1] using h
  rcases le_total x y with hxy | hyx
  · exact hcase_le x y hxy
  · rw [G_symm, abs_sub_comm, max_comm]
    exact hcase_le y x hyx

lemma inv_one_add_mul_pow_six_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    (1 + β * x ^ 6)⁻¹ ≤ max 2 (min 1 β)⁻¹ * (1 + x ^ 2)⁻¹ := by
  have h1 : 0 < 1 + β * x ^ 6 := by positivity
  have h2 : 0 < 1 + x ^ 2 := by positivity
  by_cases hx : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have hle1 : (1 + β * x ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show 0 ≤ β * x ^ 6 by positivity])
    have hle2 : 1 ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div h2]
      linarith
    have hle3 : 2 * (1 + x ^ 2)⁻¹ ≤ max 2 (min 1 β)⁻¹ * (1 + x ^ 2)⁻¹ := by
      gcongr; exact le_max_left _ _
    linarith
  · push Not at hx
    have hx2 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have hx6 : x ^ 2 ≤ x ^ 6 := by
      have : 0 ≤ x ^ 2 * (x ^ 4 - 1) := by nlinarith [sq_nonneg (x ^ 2)]
      nlinarith
    have hm : min 1 β * (1 + x ^ 2) ≤ 1 + β * x ^ 6 := by
      have hmin1 : min 1 β ≤ 1 := min_le_left _ _
      have hminb : min 1 β ≤ β := min_le_right _ _
      have : min 1 β * x ^ 2 ≤ β * x ^ 6 := by nlinarith
      linarith
    have hm_pos : 0 < min 1 β := lt_min one_pos hβ
    have hinv : (1 + β * x ^ 6)⁻¹ ≤ (min 1 β)⁻¹ * (1 + x ^ 2)⁻¹ := by
      rw [← mul_inv, inv_le_inv₀ h1 (mul_pos hm_pos h2)]
      exact hm
    refine hinv.trans ?_
    gcongr
    exact le_max_right _ _

lemma G_sq_slice_integrable (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) (x : ℝ) :
    Integrable (fun y => G W hW x y ^ 2) volume ∧
      ∫ y : ℝ, G W hW x y ^ 2 ≤ CG W hW ^ 2 / (1 + β * x ^ 6) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hcont : Continuous (fun y => G W hW x y ^ 2) :=
    ((continuous_G W hW hWeven hW1).comp (continuous_const.prodMk continuous_id)).pow 2
  have hdom : ∀ y : ℝ, G W hW x y ^ 2 ≤
      CG W hW ^ 2 / (1 + β * x ^ 6) * Real.exp (-2 * |y - x|) := by
    intro y
    have hb := G_bound W hW hWeven hβ hWge x y
    have hpos := (G_pos W hW hWeven hW1 x y).le
    have hsq := pow_le_pow_left₀ hpos hb 2
    refine hsq.trans ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hmax : x ^ 6 ≤ (max |x| |y|) ^ 6 := by
      have : |x| ^ 6 = x ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      rw [← this]
      exact pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) 6
    have hdenom : 1 + β * x ^ 6 ≤ 1 + β * (max |x| |y|) ^ 6 := by nlinarith
    have h1 : CG W hW ^ 2 * Real.exp (↑2 * -|x - y|) / (1 + β * (max |x| |y|) ^ 6) ≤
        CG W hW ^ 2 * Real.exp (↑2 * -|x - y|) / (1 + β * x ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
    refine h1.trans_eq ?_
    rw [abs_sub_comm]
    ring_nf
  have hexp_int : Integrable (fun y : ℝ => Real.exp (-2 * |y - x|)) volume :=
    (exp_neg_abs_integrable (show (0 : ℝ) < 2 by norm_num)).comp_sub_right x
  have hexp_val : ∫ y : ℝ, Real.exp (-2 * |y - x|) = 1 := by
    rw [integral_sub_right_eq_self (f := fun u : ℝ => Real.exp (-2 * |u|)) x]
    have hsplit : ∫ u : ℝ, Real.exp (-2 * |u|) =
        (∫ u in Iic (0 : ℝ), Real.exp (-2 * |u|)) + (∫ u in Ioi (0 : ℝ), Real.exp (-2 * |u|)) := by
      have hint2 : Integrable (fun u : ℝ => Real.exp (-2 * |u|)) volume :=
        exp_neg_abs_integrable (show (0 : ℝ) < 2 by norm_num)
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint2.integrableOn hint2.integrableOn, Iic_union_Ioi, setIntegral_univ]
    rw [hsplit]
    have hpos_half : ∫ u in Ioi (0 : ℝ), Real.exp (-2 * |u|) = 1 / 2 := by
      have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-2 * |u|) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-2 * (u - 0)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => by
          rw [abs_of_pos hu, sub_zero]
      rw [hcongr, integral_exp_neg_mul_Ioi (by norm_num) 0]
    have hneg_half : ∫ u in Iic (0 : ℝ), Real.exp (-2 * |u|) = 1 / 2 := by
      have h1 := integral_comp_neg_Ioi (f := fun u : ℝ => Real.exp (-2 * |u|)) (0 : ℝ)
      simp only [neg_zero, abs_neg] at h1
      rw [← h1, hpos_half]
    linarith
  have hint : Integrable (fun y => G W hW x y ^ 2) volume := by
    refine (hexp_int.const_mul (CG W hW ^ 2 / (1 + β * x ^ 6))).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom y
  refine ⟨hint, ?_⟩
  have hle := integral_mono hint (hexp_int.const_mul _) hdom
  rw [integral_const_mul, hexp_val, mul_one] at hle
  exact hle

lemma G_sq_prod_integrable (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) :
    Integrable (fun p : ℝ × ℝ => G W hW p.1 p.2 ^ 2) (volume.prod volume) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hcont : Continuous (fun p : ℝ × ℝ => G W hW p.1 p.2 ^ 2) :=
    (continuous_G W hW hWeven hW1).pow 2
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x => (G_sq_slice_integrable W hW hWeven hβ hWge x).1, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ∫ y : ℝ, ‖G W hW x y ^ 2‖) volume :=
    hcont.norm.aestronglyMeasurable.integral_prod_right'
  have hinv_int : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  refine (hinv_int.const_mul (CG W hW ^ 2 * max 2 (min 1 β)⁻¹)).mono' hmeas ?_
  filter_upwards with x
  have hnn : 0 ≤ ∫ y : ℝ, ‖G W hW x y ^ 2‖ := integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (G_sq_slice_integrable W hW hWeven hβ hWge x).2.trans ?_
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_one_add_mul_pow_six_le hβ x) (sq_nonneg _)

/-! ### Section 4: Hilbert-Schmidt integral operators and the resolvent T_W on L²(ℝ) -/

abbrev L2R := Lp ℝ 2 (volume : Measure ℝ)

lemma L2R_inner (f g : L2R) : ⟪f, g⟫ = ∫ x : ℝ, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [RCLike.inner_apply, mul_comm]

lemma L2R_norm_sq (f : L2R) : ‖f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2R_inner]
  simp_rw [sq]

lemma memLp_two_mul_integrable {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => u x * v x) volume := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)
  refine h.congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
  simp [RCLike.inner_apply, hxu, hxv, mul_comm]

lemma sq_integral_mul_le {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ x : ℝ, u x * v x) ^ 2 ≤ (∫ x : ℝ, u x ^ 2) * (∫ x : ℝ, v x ^ 2) := by
  let fu : L2R := hu.toLp u
  let fv : L2R := hv.toLp v
  have hinner : ∫ x : ℝ, u x * v x = ⟪fu, fv⟫ := by
    rw [L2R_inner]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
    rw [hxu, hxv]
  have hnu : ∫ x : ℝ, u x ^ 2 = ‖fu‖ ^ 2 := by
    rw [L2R_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hxu
    rw [hxu]
  have hnv : ∫ x : ℝ, v x ^ 2 = ‖fv‖ ^ 2 := by
    rw [L2R_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with x hxv
    rw [hxv]
  rw [hinner, hnu, hnv]
  have hcs := abs_real_inner_le_norm fu fv
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [sq_abs, mul_pow] using hsq

lemma hsOp_memLp {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (hK2 : Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (volume.prod volume))
    (f : L2R) :
    MemLp (fun x => ∫ y : ℝ, K x y * f y) 2 volume ∧
      ∫ x : ℝ, (∫ y : ℝ, K x y * f y) ^ 2 ≤
        (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume)) * ‖f‖ ^ 2 := by
  have hf_mem : MemLp f 2 volume := Lp.memLp f
  have hslice_ae : ∀ᵐ x ∂volume, Integrable (fun y => K x y ^ 2) volume :=
    (integrable_prod_iff hK2.aestronglyMeasurable).mp hK2 |>.1
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2 * f p.2)
      (volume.prod volume) :=
    hKm.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).comp_snd)
  have hout_meas : AEStronglyMeasurable (fun x : ℝ => ∫ y : ℝ, K x y * f y) volume :=
    hprod_meas.integral_prod_right'
  have houter_int : Integrable (fun x : ℝ => ∫ y : ℝ, K x y ^ 2) volume := by
    have h := (integrable_prod_iff hK2.aestronglyMeasurable).mp hK2 |>.2
    refine h.congr (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact Real.norm_of_nonneg (sq_nonneg _)
  have hdom : ∀ᵐ x ∂volume, (∫ y : ℝ, K x y * f y) ^ 2 ≤ (∫ y : ℝ, K x y ^ 2) * ‖f‖ ^ 2 := by
    filter_upwards [hslice_ae] with x hx
    have hKx_meas : AEStronglyMeasurable (K x) volume :=
      (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hKx_mem : MemLp (K x) 2 volume := (memLp_two_iff_integrable_sq hKx_meas).mpr hx
    have hcs := sq_integral_mul_le hKx_mem hf_mem
    rwa [← L2R_norm_sq f] at hcs
  have hsq_int : Integrable (fun x : ℝ => (∫ y : ℝ, K x y * f y) ^ 2) volume := by
    refine (houter_int.mul_const (‖f‖ ^ 2)).mono' (hout_meas.pow 2) ?_
    filter_upwards [hdom] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hmem : MemLp (fun x => ∫ y : ℝ, K x y * f y) 2 volume :=
    (memLp_two_iff_integrable_sq hout_meas).mpr hsq_int
  refine ⟨hmem, ?_⟩
  have hle := integral_mono_ae hsq_int (houter_int.mul_const (‖f‖ ^ 2)) hdom
  rw [integral_mul_const] at hle
  rw [← integral_prod _ hK2] at hle
  exact hle

def hsOp (K : ℝ → ℝ → ℝ) (hKm : Measurable (Function.uncurry K))
    (hK2 : Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (volume.prod volume)) :
    L2R →L[ℝ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => (hsOp_memLp hKm hK2 f).1.toLp (fun x => ∫ y : ℝ, K x y * f y)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hsOp_memLp hKm hK2 (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((hsOp_memLp hKm hK2 f).1.toLp _) ((hsOp_memLp hKm hK2 g).1.toLp _),
          (hsOp_memLp hKm hK2 f).1.coeFn_toLp,
          (hsOp_memLp hKm hK2 g).1.coeFn_toLp,
          (integrable_prod_iff hK2.aestronglyMeasurable).mp hK2 |>.1] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        have hKx_meas : AEStronglyMeasurable (K x) volume :=
          (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        have hKx_mem : MemLp (K x) 2 volume := (memLp_two_iff_integrable_sq hKx_meas).mpr hx
        have hif := memLp_two_mul_integrable hKx_mem (Lp.memLp f)
        have hig := memLp_two_mul_integrable hKx_mem (Lp.memLp g)
        rw [← integral_add hif hig]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun r f => by
        apply Lp.ext
        filter_upwards [(hsOp_memLp hKm hK2 (r • f)).1.coeFn_toLp,
          Lp.coeFn_smul r ((hsOp_memLp hKm hK2 f).1.toLp _),
          (hsOp_memLp hKm hK2 f).1.coeFn_toLp] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    (Real.sqrt (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume)))
    (fun f => by
      have hsq : ‖(hsOp_memLp hKm hK2 f).1.toLp (fun x => ∫ y : ℝ, K x y * f y)‖ ^ 2 ≤
          (Real.sqrt (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume)) * ‖f‖) ^ 2 := by
        rw [L2R_norm_sq, mul_pow,
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have heq : ∫ x : ℝ,
            ((hsOp_memLp hKm hK2 f).1.toLp (fun x => ∫ y : ℝ, K x y * f y) x) ^ 2 =
            ∫ x : ℝ, (∫ y : ℝ, K x y * f y) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(hsOp_memLp hKm hK2 f).1.coeFn_toLp] with x hx
          rw [hx]
        rw [heq]
        exact (hsOp_memLp hKm hK2 f).2
      exact le_of_sq_le_sq hsq (by positivity))

lemma hsOp_apply_ae {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (hK2 : Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (volume.prod volume)) (f : L2R) :
    ∀ᵐ x ∂volume, hsOp K hKm hK2 f x = ∫ y : ℝ, K x y * f y :=
  (hsOp_memLp hKm hK2 f).1.coeFn_toLp

lemma hsOp_opNorm_le {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (hK2 : Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (volume.prod volume)) :
    ‖hsOp K hKm hK2‖ ≤ Real.sqrt (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

lemma hsOp_sub {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : Measurable (Function.uncurry K₁))
    (hK₁2 : Integrable (fun p : ℝ × ℝ => K₁ p.1 p.2 ^ 2) (volume.prod volume))
    (hK₂m : Measurable (Function.uncurry K₂))
    (hK₂2 : Integrable (fun p : ℝ × ℝ => K₂ p.1 p.2 ^ 2) (volume.prod volume))
    (hsub_m : Measurable (Function.uncurry (fun x y => K₁ x y - K₂ x y)))
    (hsub_2 : Integrable (fun p : ℝ × ℝ => (K₁ p.1 p.2 - K₂ p.1 p.2) ^ 2) (volume.prod volume)) :
    hsOp K₁ hK₁m hK₁2 - hsOp K₂ hK₂m hK₂2 = hsOp (fun x y => K₁ x y - K₂ x y) hsub_m hsub_2 := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (hsOp K₁ hK₁m hK₁2 f) (hsOp K₂ hK₂m hK₂2 f),
    hsOp_apply_ae hK₁m hK₁2 f, hsOp_apply_ae hK₂m hK₂2 f, hsOp_apply_ae hsub_m hsub_2 f,
    (integrable_prod_iff hK₁2.aestronglyMeasurable).mp hK₁2 |>.1,
    (integrable_prod_iff hK₂2.aestronglyMeasurable).mp hK₂2 |>.1] with x hsub h1 h2 h3 hx1 hx2
  rw [sub_apply, hsub, Pi.sub_apply, h1, h2, h3]
  have hm1 : MemLp (K₁ x) 2 volume :=
    (memLp_two_iff_integrable_sq (hK₁m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx1
  have hm2 : MemLp (K₂ x) 2 volume :=
    (memLp_two_iff_integrable_sq (hK₂m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx2
  rw [← integral_sub (memLp_two_mul_integrable hm1 (Lp.memLp f))
    (memLp_two_mul_integrable hm2 (Lp.memLp f))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

private def rankOne (u v : L2R) : L2R →L[ℝ] L2R :=
  (innerSL ℝ v).smulRight u

private lemma isCompactOperator_rankOne (u v : L2R) : IsCompactOperator (rankOne u v) := by
  have h1 : IsCompactOperator (innerSL ℝ v : L2R →L[ℝ] ℝ) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ v)
  let sm : ℝ →L[ℝ] L2R := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
  have heq : (rankOne u v : L2R → L2R) = sm ∘ (innerSL ℝ v) := by
    ext f; simp [rankOne, sm]
  rw [heq]
  exact h1.clm_comp sm

private lemma isCompactOperator_finset_sum {α : Type*} (s : Finset α)
    (F : α → L2R →L[ℝ] L2R) (hF : ∀ i ∈ s, IsCompactOperator (F i)) :
    IsCompactOperator (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma Ioc_partition (R : ℝ) (hR : 0 < R) (N : ℕ) (hN : 0 < N) :
    let h : ℝ := 2 * R / (N : ℝ)
    let J : Fin N → Set ℝ := fun i => Ioc (-R + (i : ℝ) * h) (-R + ((i : ℝ) + 1) * h)
    (∀ i : Fin N, J i ⊆ Ioc (-R) R) ∧
      (∀ i j : Fin N, i ≠ j → Disjoint (J i) (J j)) ∧
      (∀ x ∈ Ioc (-R) R, ∃ i : Fin N, x ∈ J i) := by
  intro h J
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hhpos : 0 < h := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ (i : ℝ) * h := by positivity
      linarith [hx.1]
    · have hi : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
      have hNh : (N : ℝ) * h = 2 * R := by dsimp [h]; field_simp [hNpos.ne']
      have : ((i : ℝ) + 1) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hi hhpos.le
      linarith [hx.2]
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h := mul_le_mul_of_nonneg_right hle hhpos.le
      linarith [hxi.2, hxj.1]
    · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : ((j : ℝ) + 1) * h ≤ (i : ℝ) * h := mul_le_mul_of_nonneg_right hle hhpos.le
      linarith [hxj.2, hxi.1]
  · intro x hx
    let t : ℝ := (x + R) / h
    have ht_pos : 0 < t := div_pos (by linarith [hx.1]) hhpos
    have ht_le : t ≤ (N : ℝ) := by
      rw [div_le_iff₀ hhpos]
      have hNh : (N : ℝ) * h = 2 * R := by dsimp [h]; field_simp [hNpos.ne']
      linarith [hx.2]
    let k : ℕ := Nat.ceil t - 1
    have hceil_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (by
      intro hc
      have : t ≤ 0 := by simpa [hc] using Nat.le_ceil t
      linarith)
    have hceil_le : Nat.ceil t ≤ N := Nat.ceil_le.mpr ht_le
    have hk_lt : k < N := by omega
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hkl : (k : ℝ) < t := by
        have h1 : k < Nat.ceil t := by omega
        exact Nat.lt_ceil.mp h1
      have h2 : (k : ℝ) * h < t * h := mul_lt_mul_of_pos_right hkl hhpos
      have hth : t * h = x + R := div_mul_cancel₀ _ hhpos.ne'
      linarith
    · have hk1 : (k : ℝ) + 1 = (Nat.ceil t : ℝ) := by
        have : k + 1 = Nat.ceil t := by omega
        exact_mod_cast this
      rw [hk1]
      have h2 : t * h ≤ (Nat.ceil t : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.le_ceil t) hhpos.le
      have hth : t * h = x + R := div_mul_cancel₀ _ hhpos.ne'
      linarith

lemma isCompactOperator_hsOp_of_continuous {K : ℝ → ℝ → ℝ}
    (hKc : Continuous (Function.uncurry K))
    (hK2 : Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (volume.prod volume)) :
    IsCompactOperator (hsOp K hKc.measurable hK2) := by
  change hsOp K hKc.measurable hK2 ∈ {f : L2R →L[ℝ] L2R | IsCompactOperator f}
  rw [← isClosed_setOfPred_isCompactOperator.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: pick R > 0 so tail L2 integral outside (-R, R]^2 is < ε^2 / 4
  have htail : ∃ R : ℝ, 0 < R ∧
      ∫ p in (Ioc (-R) R ×ˢ Ioc (-R) R)ᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) < ε ^ 2 / 4 := by
    let B : ℕ → Set (ℝ × ℝ) := fun n => Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Ioc (-(n : ℝ)) (n : ℝ)
    have hB_union : (⋃ n : ℕ, B n) = Set.univ := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, mem_univ, iff_true, B, mem_prod, mem_Ioc]
      refine ⟨Nat.ceil (max |x| |y|) + 1, ?_, ?_⟩
      · have hx : |x| ≤ Nat.ceil (max |x| |y|) := (le_max_left _ _).trans (Nat.le_ceil _)
        push_cast
        constructor <;> linarith [neg_abs_le x, le_abs_self x]
      · have hy : |y| ≤ Nat.ceil (max |x| |y|) := (le_max_right _ _).trans (Nat.le_ceil _)
        push_cast
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have htend : Tendsto (fun n : ℕ => ∫ p in B n, K p.1 p.2 ^ 2 ∂(volume.prod volume))
        atTop (𝓝 (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume))) := by
      rw [← setIntegral_univ, ← hB_union]
      refine tendsto_setIntegral_of_monotone (fun n => measurableSet_Ioc.prod measurableSet_Ioc)
        (fun m n hmn => Set.prod_mono (Ioc_subset_Ioc (by gcongr) (by gcongr))
          (Ioc_subset_Ioc (by gcongr) (by gcongr)))
        hK2.integrableOn
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2 / 4) (by positivity)
    let n : ℕ := max N 1
    have hn_ge : N ≤ n := le_max_left _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨(n : ℝ), hn_pos, ?_⟩
    have hdist := hN n hn_ge
    have hsplit : (∫ p in B n, K p.1 p.2 ^ 2 ∂(volume.prod volume)) +
        (∫ p in (B n)ᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume)) =
        ∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume) :=
      integral_add_compl (measurableSet_Ioc.prod measurableSet_Ioc) hK2
    have hnn : 0 ≤ ∫ p in (B n)ᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) :=
      setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc).compl fun _ _ => sq_nonneg _
    rw [Real.dist_eq] at hdist
    have habs : |∫ p in B n, K p.1 p.2 ^ 2 ∂(volume.prod volume) -
        ∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume)| =
        ∫ p in (B n)ᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) := by
      rw [show (∫ p in B n, K p.1 p.2 ^ 2 ∂(volume.prod volume)) -
          (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂(volume.prod volume)) =
          -(∫ p in (B n)ᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume)) by linarith,
        abs_neg, abs_of_nonneg hnn]
    rwa [habs] at hdist
  obtain ⟨R, hR, hR_tail⟩ := htail
  -- Step 2: uniform continuity of K on [-R, R]^2
  have huc : UniformContinuousOn (Function.uncurry K) (Icc (-R) R ×ˢ Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hKc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδK⟩ := huc (ε / (4 * R)) (by positivity)
  let N : ℕ := Nat.ceil (2 * R / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := 2 * R / (N : ℝ)
  have hh_lt : h < δ := by
    have h1 : 2 * R / δ < (N : ℝ) := by
      have := Nat.le_ceil (2 * R / δ)
      dsimp [N]; push_cast; linarith
    dsimp [h]
    rw [div_lt_iff₀ hN_cast_pos]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  let J : Fin N → Set ℝ := fun i => Ioc (-R + (i : ℝ) * h) (-R + ((i : ℝ) + 1) * h)
  let pt : Fin N → ℝ := fun i => -R + ((i : ℝ) + 1) * h
  have hpart := Ioc_partition R hR N hN_pos
  have hpt_mem : ∀ i : Fin N, pt i ∈ Icc (-R) R := by
    intro i
    have hi : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    have hNh : (N : ℝ) * h = 2 * R := by dsimp [h]; field_simp [hN_cast_pos.ne']
    have hhpos : 0 < h := by positivity
    refine ⟨by dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1], ?_⟩
    dsimp [pt]
    have : ((i : ℝ) + 1) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hi hhpos.le
    linarith
  -- Step 3: step kernel Kstep and finite-rank operator F
  let Kstep : ℝ → ℝ → ℝ := fun x y =>
    ∑ i : Fin N, ∑ j : Fin N, K (pt i) (pt j) * (J i).indicator 1 x * (J j).indicator 1 y
  have hJ_meas : ∀ i : Fin N, MeasurableSet (J i) := fun _ => measurableSet_Ioc
  have hJ_fin : ∀ i : Fin N, volume (J i) ≠ ⊤ := fun i => by
    simp [J, Real.volume_Ioc]
  have hKstep_meas : Measurable (Function.uncurry Kstep) := by
    change Measurable (fun p : ℝ × ℝ =>
      ∑ i : Fin N, ∑ j : Fin N, K (pt i) (pt j) * (J i).indicator 1 p.1 * (J j).indicator 1 p.2)
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_const.mul ((measurable_const.indicator (hJ_meas i)).comp measurable_fst)).mul
      ((measurable_const.indicator (hJ_meas j)).comp measurable_snd)
  have hKstep_zero : ∀ p : ℝ × ℝ, p ∉ Ioc (-R) R ×ˢ Ioc (-R) R → Kstep p.1 p.2 = 0 := by
    intro ⟨x, y⟩ hp
    dsimp only [Kstep]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hxi : x ∈ J i
    · by_cases hyj : y ∈ J j
      · exact False.elim (hp ⟨hpart.1 i hxi, hpart.1 j hyj⟩)
      · simp [Set.indicator_of_notMem hyj]
    · simp [Set.indicator_of_notMem hxi]
  have hKstep_val : ∀ (i j : Fin N) (x y : ℝ), x ∈ J i → y ∈ J j →
      Kstep x y = K (pt i) (pt j) := by
    intro i j x y hxi hyj
    dsimp only [Kstep]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Set.indicator_of_mem hxi, Set.indicator_of_mem hyj]
      · intro j' _ hj'
        have hnot : y ∉ J j' := Set.disjoint_left.mp (hpart.2.1 j j' hj'.symm) hyj
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hnot : x ∉ J i' := Set.disjoint_left.mp (hpart.2.1 i i' hi'.symm) hxi
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hKstep_sq_int : Integrable (fun p : ℝ × ℝ => Kstep p.1 p.2 ^ 2) (volume.prod volume) := by
    let M : ℝ := ∑ i : Fin N, ∑ j : Fin N, |K (pt i) (pt j)|
    have hprod_fin : (volume.prod volume) (Ioc (-R) R ×ˢ Ioc (-R) R) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    have hind : Integrable (fun p : ℝ × ℝ => (Ioc (-R) R ×ˢ Ioc (-R) R).indicator (fun _ => M ^ 2) p)
        (volume.prod volume) :=
      (integrableOn_const hprod_fin.ne).integrable_indicator
        (measurableSet_Ioc.prod measurableSet_Ioc)
    refine hind.mono' (hKstep_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ioc (-R) R ×ˢ Ioc (-R) R
    · rw [Set.indicator_of_mem hp]
      obtain ⟨i, hxi⟩ := hpart.2.2 p.1 hp.1
      obtain ⟨j, hyj⟩ := hpart.2.2 p.2 hp.2
      rw [hKstep_val i j p.1 p.2 hxi hyj]
      have hle : |K (pt i) (pt j)| ≤ M := by
        dsimp [M]
        have h1 : |K (pt i) (pt j)| ≤ ∑ j' : Fin N, |K (pt i) (pt j')| :=
          Finset.single_le_sum (f := fun j' : Fin N => |K (pt i) (pt j')|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ j' : Fin N, |K (pt i) (pt j')| ≤
            ∑ i' : Fin N, ∑ j' : Fin N, |K (pt i') (pt j')| :=
          Finset.single_le_sum (f := fun i' : Fin N => ∑ j' : Fin N, |K (pt i') (pt j')|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      have := pow_le_pow_left₀ (abs_nonneg _) hle 2
      simpa [sq_abs] using this
    · rw [Set.indicator_of_notMem hp, hKstep_zero p hp]
      norm_num
  -- Identify hsOp Kstep as a finite sum of rank-one compact operators
  let ind : Fin N → L2R := fun i => indicatorConstLp 2 (hJ_meas i) (hJ_fin i) (1 : ℝ)
  let F : L2R →L[ℝ] L2R := ∑ i : Fin N, ∑ j : Fin N, K (pt i) (pt j) • rankOne (ind i) (ind j)
  have hF_compact : IsCompactOperator F := by
    have hsum_comp : ∀ {α : Type} (s : Finset α) (G : α → L2R →L[ℝ] L2R),
        (∀ i ∈ s, IsCompactOperator (G i)) → IsCompactOperator (∑ i ∈ s, G i : L2R →L[ℝ] L2R) := by
      intro α s G hG
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hG a (Finset.mem_insert_self a s)).add
          (ih fun i hi => hG i (Finset.mem_insert_of_mem hi))
    refine hsum_comp (Finset.univ : Finset (Fin N)) _ fun i _ => ?_
    refine hsum_comp (Finset.univ : Finset (Fin N)) _ fun j _ => ?_
    exact (isCompactOperator_rankOne (ind i) (ind j)).smul (K (pt i) (pt j))
  have hF_eq : F = hsOp Kstep hKstep_meas hKstep_sq_int := by
    ext1 f
    apply Lp.ext
    have hF_sum : ∀ᵐ x ∂volume, F f x =
        ∑ i : Fin N, ∑ j : Fin N, K (pt i) (pt j) * ⟪ind j, f⟫ * (J i).indicator 1 x := by
      have h1 : F f = ∑ i : Fin N, ∑ j : Fin N, (K (pt i) (pt j) * ⟪ind j, f⟫) • ind i := by
        simp [F, rankOne, mul_smul]
      rw [h1]
      have hsum_ae : ∀ (s : Finset (Fin N)) (g : Fin N → L2R),
          (∑ i ∈ s, g i : L2R) =ᵐ[volume] fun x => ∑ i ∈ s, g i x := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ 2 volume).mono fun _ hx => hx
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      filter_upwards [hsum_ae Finset.univ (fun i => ∑ j : Fin N, (K (pt i) (pt j) * ⟪ind j, f⟫) • ind i),
        ae_all_iff.mpr (fun i : Fin N =>
          hsum_ae Finset.univ (fun j => (K (pt i) (pt j) * ⟪ind j, f⟫) • ind i)),
        ae_all_iff.mpr (fun i : Fin N => ae_all_iff.mpr (fun j : Fin N =>
          Lp.coeFn_smul (K (pt i) (pt j) * ⟪ind j, f⟫) (ind i))),
        ae_all_iff.mpr (fun i : Fin N => indicatorConstLp_coeFn (p := 2) (hs := hJ_meas i) (hμs := hJ_fin i) (c := (1 : ℝ)))]
        with x hx1 hx2 hx3 hx4
      rw [hx1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx2 i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx3 i j, Pi.smul_apply, smul_eq_mul, hx4 i]
      rfl
    filter_upwards [hF_sum, hsOp_apply_ae hKstep_meas hKstep_sq_int f] with x hFx hKx
    rw [hFx, hKx]
    dsimp only [Kstep]
    have hint_term : ∀ i j : Fin N, Integrable
        (fun y : ℝ => K (pt i) (pt j) * (J i).indicator 1 x * (J j).indicator 1 y * f y) volume := by
      intro i j
      have hmem : MemLp (fun y : ℝ => (J j).indicator (1 : ℝ → ℝ) y) 2 volume :=
        memLp_indicator_const 2 (hJ_meas j) (1 : ℝ) (Or.inr (hJ_fin j))
      have hmul := memLp_two_mul_integrable hmem (Lp.memLp f)
      simpa [mul_assoc] using hmul.const_mul (K (pt i) (pt j) * (J i).indicator 1 x)
    have hsum_int : ∀ i : Fin N, Integrable
        (fun y : ℝ => (∑ j : Fin N, K (pt i) (pt j) * (J i).indicator 1 x * (J j).indicator 1 y) * f y)
        volume := by
      intro i
      simp_rw [Finset.sum_mul]
      exact integrable_finsetSum _ fun j _ => hint_term i j
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => by
      have := hsum_int i; simpa [Finset.sum_mul] using this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_term i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner_j : ⟪ind j, f⟫ = ∫ y : ℝ, (J j).indicator 1 y * f y := by
      rw [L2R_inner]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hJ_meas j) (hμs := hJ_fin j) (c := (1 : ℝ))]
        with y hy
      rw [hy]; rfl
    rw [hinner_j, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  -- Step 4: bound ‖hsOp K - F‖ < ε
  refine ⟨F, hF_compact, ?_⟩
  rw [dist_eq_norm, hF_eq]
  have hsub_m : Measurable (Function.uncurry (fun x y => K x y - Kstep x y)) :=
    hKc.measurable.sub hKstep_meas
  have hsub_2 : Integrable (fun p : ℝ × ℝ => (K p.1 p.2 - Kstep p.1 p.2) ^ 2)
      (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => 2 * (K p.1 p.2 ^ 2 + Kstep p.1 p.2 ^ 2))
        (volume.prod volume) := (hK2.add hKstep_sq_int).const_mul 2
    refine hdom.mono' (hsub_m.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (K p.1 p.2 + Kstep p.1 p.2)]
  rw [hsOp_sub hKc.measurable hK2 hKstep_meas hKstep_sq_int hsub_m hsub_2]
  refine (hsOp_opNorm_le hsub_m hsub_2).trans_lt ?_
  rw [Real.sqrt_lt' hε]
  let S : Set (ℝ × ℝ) := Ioc (-R) R ×ˢ Ioc (-R) R
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  rw [← integral_add_compl hS_meas hsub_2]
  have hcompl : ∫ p in Sᶜ, (K p.1 p.2 - Kstep p.1 p.2) ^ 2 ∂(volume.prod volume) =
      ∫ p in Sᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) := by
    refine setIntegral_congr_fun hS_meas.compl fun p hp => ?_
    rw [hKstep_zero p hp, sub_zero]
  have hinside : ∫ p in S, (K p.1 p.2 - Kstep p.1 p.2) ^ 2 ∂(volume.prod volume) ≤
      ε ^ 2 / 4 := by
    have hpt_err : ∀ p ∈ S, (K p.1 p.2 - Kstep p.1 p.2) ^ 2 ≤ (ε / (4 * R)) ^ 2 := by
      intro p hp
      obtain ⟨i, hxi⟩ := hpart.2.2 p.1 hp.1
      obtain ⟨j, hyj⟩ := hpart.2.2 p.2 hp.2
      rw [hKstep_val i j p.1 p.2 hxi hyj]
      have hdist_p : dist p (pt i, pt j) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_lt]
          dsimp [pt]
          constructor <;> linarith [hxi.1, hxi.2, hh_lt]
        · rw [Real.dist_eq, abs_lt]
          dsimp [pt]
          constructor <;> linarith [hyj.1, hyj.2, hh_lt]
      have hp_icc : p ∈ Icc (-R) R ×ˢ Icc (-R) R :=
        ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
      have hpt_icc : (pt i, pt j) ∈ Icc (-R) R ×ˢ Icc (-R) R := ⟨hpt_mem i, hpt_mem j⟩
      have hdiff := hδK p hp_icc (pt i, pt j) hpt_icc hdist_p
      rw [Real.dist_eq] at hdiff
      calc (K p.1 p.2 - K (pt i) (pt j)) ^ 2
          = |K p.1 p.2 - K (pt i) (pt j)| ^ 2 := (sq_abs _).symm
        _ ≤ (ε / (4 * R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
    have hS_fin : (volume.prod volume) S ≠ ⊤ := by
      dsimp [S]
      rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
    have hmono := setIntegral_mono_on hsub_2.integrableOn (integrableOn_const hS_fin) hS_meas hpt_err
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : (volume.prod volume).real S = (2 * R) ^ 2 := by
      dsimp [S]
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvol] at hmono
    refine hmono.trans_eq ?_
    field_simp [hR.ne']
    ring
  rw [hcompl]
  dsimp only [S] at hinside ⊢
  linarith [hinside, hR_tail, sq_pos_of_pos hε]

/-! #### Resolvent operator T_W and its analytic properties -/

def resolventOp (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) : L2R →L[ℝ] L2R :=
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  hsOp (G W hW) (continuous_G W hW hWeven hW1).measurable (G_sq_prod_integrable W hW hWeven hβ hWge)

lemma resolventOp_apply_ae (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) (f : L2R) :
    ∀ᵐ x ∂volume, resolventOp W hW hWeven hβ hWge f x = ∫ y : ℝ, G W hW x y * f y := by
  unfold resolventOp
  exact hsOp_apply_ae _ _ f

lemma resolventOp_isCompact (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) :
    IsCompactOperator (resolventOp W hW hWeven hβ hWge) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  exact isCompactOperator_hsOp_of_continuous
    (show Continuous (Function.uncurry (G W hW)) from continuous_G W hW hWeven hW1)
    (G_sq_prod_integrable W hW hWeven hβ hWge)

lemma resolventOp_isSymmetric (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) :
    (resolventOp W hW hWeven hβ hWge : L2R →ₗ[ℝ] L2R).IsSymmetric := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hGc := continuous_G W hW hWeven hW1
  have hG2 := G_sq_prod_integrable W hW hWeven hβ hWge
  intro f g
  have hjoint : Integrable (fun p : ℝ × ℝ => G W hW p.1 p.2 * f p.2 * g p.1)
      (volume.prod volume) := by
    have hfg_sq : Integrable (fun p : ℝ × ℝ => g p.1 ^ 2 * f p.2 ^ 2) (volume.prod volume) :=
      (Lp.memLp g).integrable_sq.mul_prod (Lp.memLp f).integrable_sq
    have hdom : Integrable (fun p : ℝ × ℝ => (G W hW p.1 p.2 ^ 2 + g p.1 ^ 2 * f p.2 ^ 2) / 2)
        (volume.prod volume) := (hG2.add hfg_sq).div_const 2
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => G W hW p.1 p.2 * f p.2 * g p.1)
        (volume.prod volume) :=
      (hGc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul
        (Lp.aestronglyMeasurable g).comp_fst
    refine hdom.mono' hmeas ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|G W hW p.1 p.2| - |g p.1 * f p.2|) ^ 2 := sq_nonneg _
    have h1 : |G W hW p.1 p.2 * f p.2 * g p.1| = |G W hW p.1 p.2| * |g p.1 * f p.2| := by
      rw [abs_mul, abs_mul, abs_mul]; ring
    rw [h1]
    nlinarith [sq_abs (G W hW p.1 p.2), sq_abs (g p.1 * f p.2),
      show (g p.1 * f p.2) ^ 2 = g p.1 ^ 2 * f p.2 ^ 2 by ring]
  change ⟪resolventOp W hW hWeven hβ hWge f, g⟫ = ⟪f, resolventOp W hW hWeven hβ hWge g⟫
  rw [L2R_inner, L2R_inner]
  have hL : ∫ x : ℝ, resolventOp W hW hWeven hβ hWge f x * g x =
      ∫ x : ℝ, ∫ y : ℝ, G W hW x y * f y * g x := by
    refine integral_congr_ae ?_
    filter_upwards [resolventOp_apply_ae W hW hWeven hβ hWge f] with x hx
    rw [hx, ← integral_mul_const]
  have hR : ∫ x : ℝ, f x * resolventOp W hW hWeven hβ hWge g x =
      ∫ x : ℝ, ∫ y : ℝ, G W hW x y * g y * f x := by
    refine integral_congr_ae ?_
    filter_upwards [resolventOp_apply_ae W hW hWeven hβ hWge g] with x hx
    rw [hx, mul_comm, ← integral_mul_const]
  rw [hL, hR, integral_integral_swap hjoint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [G_symm]; ring

lemma resolventOp_nonneg_preserving (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) {f : L2R}
    (hf : ∀ᵐ y ∂volume, 0 ≤ f y) :
    ∀ᵐ x ∂volume, 0 ≤ resolventOp W hW hWeven hβ hWge f x := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  filter_upwards [resolventOp_apply_ae W hW hWeven hβ hWge f] with x hx
  rw [hx]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf] with y hy
  exact mul_nonneg (G_pos W hW hWeven hW1 x y).le hy

lemma intOpFun_continuous_tendsto_zero (W : ℝ → ℝ) (hW : Continuous W)
    (hWeven : ∀ x, W (-x) = W x) {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Continuous (fun x => ∫ y : ℝ, G W hW x y * f y) ∧
      (∀ x, |∫ y : ℝ, G W hW x y * f y| ≤
        CG W hW / Real.sqrt (1 + β * x ^ 6) * Real.sqrt (∫ y : ℝ, f y ^ 2)) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hGc := continuous_G W hW hWeven hW1
  have hpt : ∀ x, |∫ y : ℝ, G W hW x y * f y| ≤
      CG W hW / Real.sqrt (1 + β * x ^ 6) * Real.sqrt (∫ y : ℝ, f y ^ 2) := by
    intro x
    have hGx : MemLp (G W hW x) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
        (G_sq_slice_integrable W hW hWeven hβ hWge x).1
    have hcs := sq_integral_mul_le hGx hf
    have hslice := (G_sq_slice_integrable W hW hWeven hβ hWge x).2
    have hsq : |∫ y : ℝ, G W hW x y * f y| ^ 2 ≤
        (CG W hW / Real.sqrt (1 + β * x ^ 6) * Real.sqrt (∫ y : ℝ, f y ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hslice (integral_nonneg fun _ => sq_nonneg _))
    have hCG := CG_pos W hW
    exact le_of_sq_le_sq hsq (by positivity)
  refine ⟨?_, hpt⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  -- Dominated convergence on [x₀ - 1, x₀ + 1]
  have hbound : ∀ x ∈ Metric.closedBall x₀ 1, ∀ y : ℝ,
      G W hW x y ≤ CG W hW * Real.exp 1 * Real.exp (-|y - x₀|) := by
    intro x hx y
    have hxb := G_bound W hW hWeven hβ hWge x y
    have hsq1 : 1 ≤ Real.sqrt (1 + β * (max |x| |y|) ^ 6) :=
      Real.one_le_sqrt.mpr (by linarith [show 0 ≤ β * (max |x| |y|) ^ 6 by positivity])
    have h1 : CG W hW * Real.exp (-|x - y|) / Real.sqrt (1 + β * (max |x| |y|) ^ 6) ≤
        CG W hW * Real.exp (-|x - y|) :=
      div_le_self (mul_nonneg (CG_pos W hW).le (Real.exp_pos _).le) hsq1
    refine (hxb.trans h1).trans ?_
    have htri : |y - x₀| - 1 ≤ |x - y| := by
      rw [Metric.mem_closedBall, Real.dist_eq] at hx
      have h2 := abs_sub_le y x x₀
      rw [abs_sub_comm x y]
      linarith
    have hexp : Real.exp (-|x - y|) ≤ Real.exp 1 * Real.exp (-|y - x₀|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc CG W hW * Real.exp (-|x - y|)
        ≤ CG W hW * (Real.exp 1 * Real.exp (-|y - x₀|)) :=
          mul_le_mul_of_nonneg_left hexp (CG_pos W hW).le
      _ = CG W hW * Real.exp 1 * Real.exp (-|y - x₀|) := by ring
  have hdom_mem : MemLp (fun y : ℝ => CG W hW * Real.exp 1 * Real.exp (-|y - x₀|)) 2 volume := by
    have hcont : Continuous (fun y : ℝ => CG W hW * Real.exp 1 * Real.exp (-|y - x₀|)) := by
      fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have hbase : Integrable (fun y : ℝ => Real.exp (-2 * |y - x₀|)) volume :=
      (exp_neg_abs_integrable (show (0 : ℝ) < 2 by norm_num)).comp_sub_right x₀
    refine (hbase.const_mul ((CG W hW * Real.exp 1) ^ 2)).congr (Eventually.of_forall fun y => ?_)
    show (CG W hW * Real.exp 1) ^ 2 * Real.exp (-2 * |y - x₀|) =
      (CG W hW * Real.exp 1 * Real.exp (-|y - x₀|)) ^ 2
    symm
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hdom_int : Integrable (fun y : ℝ => CG W hW * Real.exp 1 * Real.exp (-|y - x₀|) * |f y|)
      volume := memLp_two_mul_integrable hdom_mem hf.norm
  exact continuousAt_of_dominated
    (Eventually.of_forall fun x =>
      ((hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds x₀ one_pos) fun x hx =>
      Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_pos W hW hWeven hW1 x y).le]
        exact mul_le_mul_of_nonneg_right (hbound x hx y) (abs_nonneg _))
    hdom_int
    (Eventually.of_forall fun y =>
      ((hGc.comp (continuous_id.prodMk continuous_const)).continuousAt).mul continuousAt_const)

lemma intOpFun_hasDerivAt_ode (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mem : MemLp f 2 volume) :
    let u : ℝ → ℝ := fun x => ∫ y : ℝ, G W hW x y * f y
    let u' : ℝ → ℝ := fun x => (CW W hW)⁻¹ *
      (vPlusDeriv W hW x * (∫ y in Iic x, vMinus W hW y * f y) +
        vMinusDeriv W hW x * (∫ y in Ioi x, vPlus W hW y * f y))
    (∀ x, HasDerivAt u (u' x) x) ∧
      (∀ x, HasDerivAt u' (W x * u x - f x) x) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hGc := continuous_G W hW hWeven hW1
  have hCW : 0 < CW W hW := CW_pos W hW hWeven hW1
  have hvp_cont : Continuous (vPlus W hW) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_vPlus W hW hWeven hW1 x).continuousAt
  have hvm_cont : Continuous (vMinus W hW) := hvp_cont.comp continuous_neg
  have hGf_int : ∀ x, Integrable (fun y => G W hW x y * f y) volume := fun x =>
    memLp_two_mul_integrable
      ((memLp_two_iff_integrable_sq
        (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
        (G_sq_slice_integrable W hW hWeven hβ hWge x).1) hf_mem
  have hint_left : ∀ x, IntegrableOn (fun y => vMinus W hW y * f y) (Iic x) volume := by
    intro x
    have hvp_pos := vPlus_pos W hW hWeven hW1 x
    have h1 : IntegrableOn (fun y => (CW W hW * (vPlus W hW x)⁻¹) * (G W hW x y * f y))
        (Iic x) volume := ((hGf_int x).const_mul _).integrableOn
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Iic
    dsimp only
    unfold G
    rw [min_eq_right hy, max_eq_left hy]
    field_simp [hCW.ne', hvp_pos.ne']
  have hint_right : ∀ x, IntegrableOn (fun y => vPlus W hW y * f y) (Ioi x) volume := by
    intro x
    have hvm_pos := vMinus_pos W hW hWeven hW1 x
    have h1 : IntegrableOn (fun y => (CW W hW * (vMinus W hW x)⁻¹) * (G W hW x y * f y))
        (Ioi x) volume := ((hGf_int x).const_mul _).integrableOn
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    unfold G
    rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]
    field_simp [hCW.ne', hvm_pos.ne']
  let I₁ : ℝ → ℝ := fun x => ∫ y in Iic x, vMinus W hW y * f y
  let I₂ : ℝ → ℝ := fun x => ∫ y in Ioi x, vPlus W hW y * f y
  have hu_eq : ∀ x, (∫ y : ℝ, G W hW x y * f y) =
      (CW W hW)⁻¹ * (vPlus W hW x * I₁ x + vMinus W hW x * I₂ x) := by
    intro x
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hGf_int x).integrableOn (hGf_int x).integrableOn]
    have hL : ∫ y in Iic x, G W hW x y * f y = (CW W hW)⁻¹ * vPlus W hW x * I₁ x := by
      dsimp only [I₁]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold G
      rw [min_eq_right hy, max_eq_left hy]
      ring
    have hR : ∫ y in Ioi x, G W hW x y * f y = (CW W hW)⁻¹ * vMinus W hW x * I₂ x := by
      dsimp only [I₂]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold G
      rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]
      ring
    rw [hL, hR]; ring
  have hI₁_deriv : ∀ x, HasDerivAt I₁ (vMinus W hW x * f x) x := by
    intro x
    have hloc : I₁ =ᶠ[𝓝 x] fun t => I₁ (x - 1) + ∫ y in (x - 1)..t, vMinus W hW y * f y := by
      filter_upwards [Ioo_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith)]
        with t ht
      dsimp only [I₁]
      rw [intervalIntegral.integral_of_le ht.1.le,
        ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (hint_left (x - 1)) ((hvm_cont.mul hf_cont).integrableOn_Ioc),
        Iic_union_Ioc_eq_Iic ht.1.le]
    have hd : HasDerivAt (fun t => I₁ (x - 1) + ∫ y in (x - 1)..t, vMinus W hW y * f y)
        (vMinus W hW x * f x) x := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        ((hvm_cont.mul hf_cont).intervalIntegrable (x - 1) x)
        ((hvm_cont.mul hf_cont).stronglyMeasurableAtFilter volume (𝓝 x))
        (hvm_cont.mul hf_cont).continuousAt
      exact (h1.const_add _).congr_deriv rfl
    exact hd.congr_of_eventuallyEq hloc
  have hI₂_deriv : ∀ x, HasDerivAt I₂ (-(vPlus W hW x * f x)) x := by
    intro x
    have hloc : I₂ =ᶠ[𝓝 x] fun t => I₂ (x - 1) - ∫ y in (x - 1)..t, vPlus W hW y * f y := by
      filter_upwards [Ioo_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith)]
        with t ht
      dsimp only [I₂]
      rw [intervalIntegral.integral_of_le ht.1.le]
      have hunion : Ioi (x - 1) = Ioc (x - 1) t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht.1.le).symm
      have hint_ioc : IntegrableOn (fun y => vPlus W hW y * f y) (Ioc (x - 1) t) volume :=
        (hvp_cont.mul hf_cont).integrableOn_Ioc
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_ioc (hint_right t)]
      ring
    have hd : HasDerivAt (fun t => I₂ (x - 1) - ∫ y in (x - 1)..t, vPlus W hW y * f y)
        (-(vPlus W hW x * f x)) x := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        ((hvp_cont.mul hf_cont).intervalIntegrable (x - 1) x)
        ((hvp_cont.mul hf_cont).stronglyMeasurableAtFilter volume (𝓝 x))
        (hvp_cont.mul hf_cont).continuousAt
      exact (h1.const_sub _).congr_deriv rfl
    exact hd.congr_of_eventuallyEq hloc
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have heq : (fun t => ∫ y : ℝ, G W hW t y * f y) =
        fun t => (CW W hW)⁻¹ * (vPlus W hW t * I₁ t + vMinus W hW t * I₂ t) := funext hu_eq
    rw [heq]
    have h1 := (hasDerivAt_vPlus W hW hWeven hW1 x).mul (hI₁_deriv x)
    have h2 := (hasDerivAt_vMinus W hW hWeven hW1 x).mul (hI₂_deriv x)
    exact ((h1.add h2).const_mul (CW W hW)⁻¹).congr_deriv (by dsimp only [I₁, I₂]; ring)
  · have h1 := (hasDerivAt_vPlusDeriv W hW hWeven hW1 x).mul (hI₁_deriv x)
    have h2 := (hasDerivAt_vMinusDeriv W hW hWeven hW1 x).mul (hI₂_deriv x)
    refine ((h1.add h2).const_mul (CW W hW)⁻¹).congr_deriv ?_
    dsimp only
    rw [hu_eq x]
    have hwr := wronskian_vMinus_vPlus W hW hWeven hW1 x
    dsimp only [I₁, I₂]
    have hcalc : (CW W hW)⁻¹ *
        (W x * vPlus W hW x * I₁ x + vPlusDeriv W hW x * (vMinus W hW x * f x) +
          (W x * vMinus W hW x * I₂ x + vMinusDeriv W hW x * -(vPlus W hW x * f x))) =
        W x * ((CW W hW)⁻¹ * (vPlus W hW x * I₁ x + vMinus W hW x * I₂ x)) -
        ((vMinusDeriv W hW x * vPlus W hW x - vMinus W hW x * vPlusDeriv W hW x) / CW W hW) *
          f x := by
      field_simp [hCW.ne']; ring
    rw [hcalc, hwr, div_self hCW.ne', one_mul]

lemma green_left_inverse (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    (hW1 : ∀ x, 1 ≤ W x) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ' : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hφ''c : Continuous φ'')
    (hbot : Tendsto (fun y => vMinusDeriv W hW y * φ y - vMinus W hW y * φ' y) atBot (𝓝 0))
    (htop : Tendsto (fun y => vPlusDeriv W hW y * φ y - vPlus W hW y * φ' y) atTop (𝓝 0))
    {x : ℝ} (hint : Integrable (fun y => G W hW x y * (-φ'' y + W y * φ y)) volume) :
    ∫ y : ℝ, G W hW x y * (-φ'' y + W y * φ y) = φ x := by
  have hCW : 0 < CW W hW := CW_pos W hW hWeven hW1
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ y).continuousAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.mpr fun y => (hφ' y).continuousAt
  have hvp_c : Continuous (vPlus W hW) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_vPlus W hW hWeven hW1 y).continuousAt
  have hvm_c : Continuous (vMinus W hW) := hvp_c.comp continuous_neg
  have hF1_deriv : ∀ y, HasDerivAt (fun y => vMinusDeriv W hW y * φ y - vMinus W hW y * φ' y)
      (vMinus W hW y * (-φ'' y + W y * φ y)) y := fun y => by
    have h1 := (hasDerivAt_vMinusDeriv W hW hWeven hW1 y).mul (hφ y)
    have h2 := (hasDerivAt_vMinus W hW hWeven hW1 y).mul (hφ' y)
    exact (h1.sub h2).congr_deriv (by ring)
  have hF2_deriv : ∀ y, HasDerivAt (fun y => vPlusDeriv W hW y * φ y - vPlus W hW y * φ' y)
      (vPlus W hW y * (-φ'' y + W y * φ y)) y := fun y => by
    have h1 := (hasDerivAt_vPlusDeriv W hW hWeven hW1 y).mul (hφ y)
    have h2 := (hasDerivAt_vPlus W hW hWeven hW1 y).mul (hφ' y)
    exact (h1.sub h2).congr_deriv (by ring)
  have hlim1 : Tendsto (fun A : ℝ => ∫ y in (-A)..A, G W hW x y * (-φ'' y + W y * φ y))
      atTop (𝓝 (∫ y : ℝ, G W hW x y * (-φ'' y + W y * φ y))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun A : ℝ => ∫ y in (-A)..A, G W hW x y * (-φ'' y + W y * φ y))
      atTop (𝓝 (φ x)) := by
    have hformula : ∀ᶠ A : ℝ in atTop,
        ∫ y in (-A)..A, G W hW x y * (-φ'' y + W y * φ y) =
          φ x - (CW W hW)⁻¹ * vPlus W hW x *
              (vMinusDeriv W hW (-A) * φ (-A) - vMinus W hW (-A) * φ' (-A)) +
            (CW W hW)⁻¹ * vMinus W hW x *
              (vPlusDeriv W hW A * φ A - vPlus W hW A * φ' A) := by
      filter_upwards [eventually_gt_atTop |x|] with A hA
      have hAx1 : -A ≤ x := by linarith [neg_abs_le x]
      have hAx2 : x ≤ A := by linarith [le_abs_self x]
      have hGc := continuous_G W hW hWeven hW1
      have hcont : Continuous (fun y => G W hW x y * (-φ'' y + W y * φ y)) :=
        (hGc.comp (continuous_const.prodMk continuous_id)).mul (hφ''c.neg.add (hW.mul hφc))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-A) x) (hcont.intervalIntegrable x A)]
      have hleft : ∫ y in (-A)..x, G W hW x y * (-φ'' y + W y * φ y) =
          (CW W hW)⁻¹ * vPlus W hW x *
            ((vMinusDeriv W hW x * φ x - vMinus W hW x * φ' x) -
              (vMinusDeriv W hW (-A) * φ (-A) - vMinus W hW (-A) * φ' (-A))) := by
        have hcongr : ∫ y in (-A)..x, G W hW x y * (-φ'' y + W y * φ y) =
            (CW W hW)⁻¹ * vPlus W hW x *
              ∫ y in (-A)..x, vMinus W hW y * (-φ'' y + W y * φ y) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le hAx1] at hy
          unfold G
          rw [min_eq_right hy.2, max_eq_left hy.2]
          ring
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF1_deriv y)
          ((hvm_c.mul (hφ''c.neg.add (hW.mul hφc))).intervalIntegrable (-A) x)]
      have hright : ∫ y in x..A, G W hW x y * (-φ'' y + W y * φ y) =
          (CW W hW)⁻¹ * vMinus W hW x *
            ((vPlusDeriv W hW A * φ A - vPlus W hW A * φ' A) -
              (vPlusDeriv W hW x * φ x - vPlus W hW x * φ' x)) := by
        have hcongr : ∫ y in x..A, G W hW x y * (-φ'' y + W y * φ y) =
            (CW W hW)⁻¹ * vMinus W hW x *
              ∫ y in x..A, vPlus W hW y * (-φ'' y + W y * φ y) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le hAx2] at hy
          unfold G
          rw [min_eq_left hy.1, max_eq_right hy.1]
          ring
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF2_deriv y)
          ((hvp_c.mul (hφ''c.neg.add (hW.mul hφc))).intervalIntegrable x A)]
      rw [hleft, hright]
      have hwr := wronskian_vMinus_vPlus W hW hWeven hW1 x
      have hmid : (CW W hW)⁻¹ * vPlus W hW x *
            (vMinusDeriv W hW x * φ x - vMinus W hW x * φ' x) -
          (CW W hW)⁻¹ * vMinus W hW x *
            (vPlusDeriv W hW x * φ x - vPlus W hW x * φ' x) = φ x := by
        have h1 : (CW W hW)⁻¹ * vPlus W hW x *
              (vMinusDeriv W hW x * φ x - vMinus W hW x * φ' x) -
            (CW W hW)⁻¹ * vMinus W hW x *
              (vPlusDeriv W hW x * φ x - vPlus W hW x * φ' x) =
            ((vMinusDeriv W hW x * vPlus W hW x - vMinus W hW x * vPlusDeriv W hW x) /
              CW W hW) * φ x := by
          field_simp [hCW.ne']; ring
        rw [h1, hwr, div_self hCW.ne', one_mul]
      linarith
    have ht1 : Tendsto (fun A : ℝ => (CW W hW)⁻¹ * vPlus W hW x *
        (vMinusDeriv W hW (-A) * φ (-A) - vMinus W hW (-A) * φ' (-A))) atTop (𝓝 0) := by
      simpa using (hbot.comp tendsto_neg_atTop_atBot).const_mul ((CW W hW)⁻¹ * vPlus W hW x)
    have ht2 : Tendsto (fun A : ℝ => (CW W hW)⁻¹ * vMinus W hW x *
        (vPlusDeriv W hW A * φ A - vPlus W hW A * φ' A)) atTop (𝓝 0) := by
      simpa using htop.const_mul ((CW W hW)⁻¹ * vMinus W hW x)
    have ht : Tendsto (fun A : ℝ =>
        φ x - (CW W hW)⁻¹ * vPlus W hW x *
            (vMinusDeriv W hW (-A) * φ (-A) - vMinus W hW (-A) * φ' (-A)) +
          (CW W hW)⁻¹ * vMinus W hW x *
            (vPlusDeriv W hW A * φ A - vPlus W hW A * φ' A)) atTop (𝓝 (φ x)) := by
      simpa using (tendsto_const_nhds.sub ht1).add ht2
    exact ht.congr' (hformula.mono fun A hA => hA.symm)
  exact tendsto_nhds_unique hlim1 hlim2

lemma resolventOp_injective (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) :
    Function.Injective (resolventOp W hW hWeven hβ hWge) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- Step 1: for every φ ∈ C_c^\infty, ∫ φ * f = 0
  have horth : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ y : ℝ, φ y * f y = 0 := by
    intro φ hφ_sm hφ_cs
    let φ' : ℝ → ℝ := deriv φ
    let φ'' : ℝ → ℝ := deriv φ'
    have hφ1 : ∀ y, HasDerivAt φ (φ' y) y := fun y =>
      (hφ_sm.differentiable (by simp)).differentiableAt.hasDerivAt
    have hφ'sm : ContDiff ℝ ∞ φ' := hφ_sm.deriv' (n := ∞)
    have hφ2 : ∀ y, HasDerivAt φ' (φ'' y) y := fun y =>
      (hφ'sm.differentiable (by simp)).differentiableAt.hasDerivAt
    have hφ''c : Continuous φ'' := (hφ'sm.deriv' (n := ∞)).continuous
    have hφ'_cs : HasCompactSupport φ' := hφ_cs.deriv
    have hφ''_cs : HasCompactSupport φ'' := hφ'_cs.deriv
    let g : ℝ → ℝ := fun y => -φ'' y + W y * φ y
    have hg_cont : Continuous g := hφ''c.neg.add (hW.mul hφ_sm.continuous)
    have hg_cs : HasCompactSupport g := hφ''_cs.neg.add (hφ_cs.mul_left)
    have hg_mem : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_cs
    have hφ_mem : MemLp φ 2 volume := hφ_sm.continuous.memLp_of_hasCompactSupport hφ_cs
    have hbot : Tendsto (fun y => vMinusDeriv W hW y * φ y - vMinus W hW y * φ' y) atBot (𝓝 0) := by
      obtain ⟨R, hR⟩ := (hφ_cs.union hφ'_cs).isBounded.subset_closedBall (0 : ℝ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (-R)] with y hy
      have h1 : φ y = 0 := by
        by_contra hne
        have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR (Or.inl (subset_tsupport φ hne))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
        linarith
      have h2 : φ' y = 0 := by
        by_contra hne
        have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR (Or.inr (subset_tsupport φ' hne))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
        linarith
      simp [h1, h2]
    have htop : Tendsto (fun y => vPlusDeriv W hW y * φ y - vPlus W hW y * φ' y) atTop (𝓝 0) := by
      obtain ⟨R, hR⟩ := (hφ_cs.union hφ'_cs).isBounded.subset_closedBall (0 : ℝ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R] with y hy
      have h1 : φ y = 0 := by
        by_contra hne
        have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR (Or.inl (subset_tsupport φ hne))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
        linarith
      have h2 : φ' y = 0 := by
        by_contra hne
        have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR (Or.inr (subset_tsupport φ' hne))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
        linarith
      simp [h1, h2]
    have hTg : resolventOp W hW hWeven hβ hWge (hg_mem.toLp g) = hφ_mem.toLp φ := by
      apply Lp.ext
      filter_upwards [resolventOp_apply_ae W hW hWeven hβ hWge (hg_mem.toLp g),
        hφ_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      have hcongr : ∫ y : ℝ, G W hW x y * hg_mem.toLp g y = ∫ y : ℝ, G W hW x y * g y := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with y hy
        rw [hy]
      rw [hcongr]
      have hGc := continuous_G W hW hWeven hW1
      have hGx : MemLp (G W hW x) 2 volume :=
        (memLp_two_iff_integrable_sq
          (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
          (G_sq_slice_integrable W hW hWeven hβ hWge x).1
      exact green_left_inverse W hW hWeven hW1 hφ1 hφ2 hφ''c hbot htop
        (memLp_two_mul_integrable hGx hg_mem)
    have hinner : ∫ y : ℝ, φ y * f y = ⟪hφ_mem.toLp φ, f⟫ := by
      rw [L2R_inner]
      refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with y hy
      rw [hy]
    rw [hinner, ← hTg]
    exact (resolventOp_isSymmetric W hW hWeven hβ hWge _ _).trans
      (by change ⟪_, resolventOp W hW hWeven hβ hWge f⟫ = 0; rw [hf, inner_zero_right])
  -- Step 2: deduce f = 0 via ContDiffBump convolution
  apply Lp.ext
  filter_upwards [Lp.coeFn_zero ℝ 2 volume,
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := fun n : ℕ =>
        (⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) hn]; linarith⟩ : ContDiffBump (0 : ℝ)))
      (K := 2)
      (by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n => by
        dsimp only
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hn.ne']; linarith)
      ((Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))] with x hx0 htend
  rw [hx0, Pi.zero_apply]
  have hconv_zero : ∀ n : ℕ,
      (((⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) hn]; linarith⟩ : ContDiffBump (0 : ℝ)).normed volume ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℝ → ℝ)) x) = 0 := by
    intro n
    let b : ContDiffBump (0 : ℝ) :=
      ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]; linarith⟩
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsm : ContDiff ℝ ∞ (fun y : ℝ => b.normed volume (x - y)) :=
      (b.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
    have hcs : HasCompactSupport (fun y : ℝ => b.normed volume (x - y)) :=
      b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    change (∫ t : ℝ, b.normed volume t * f (x - t)) = 0
    have heq : (∫ t : ℝ, b.normed volume t * f (x - t)) =
        ∫ y : ℝ, b.normed volume (x - y) * f y := by
      have h := integral_sub_left_eq_self (fun y => b.normed volume (x - y) * f y) volume x
      simpa [sub_sub_cancel] using h
    rw [heq]
    exact horth _ hsm hcs
  simp_rw [hconv_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

lemma intOpFun_tail_of_compactSupport (W : ℝ → ℝ) (hW : Continuous W)
    (hWeven : ∀ x, W (-x) = W x) {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    let u : ℝ → ℝ := fun x => ∫ y : ℝ, G W hW x y * g y
    let u' : ℝ → ℝ := fun x => (CW W hW)⁻¹ *
      (vPlusDeriv W hW x * (∫ y in Iic x, vMinus W hW y * g y) +
        vMinusDeriv W hW x * (∫ y in Ioi x, vPlus W hW y * g y))
    Tendsto u atTop (𝓝 0) ∧ Tendsto u' atTop (𝓝 0) ∧
      Tendsto u atBot (𝓝 0) ∧ Tendsto u' atBot (𝓝 0) := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hg_mem : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_cs
  have hvp_c : Continuous (vPlus W hW) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_vPlus W hW hWeven hW1 t).continuousAt
  have hvm_c : Continuous (vMinus W hW) := hvp_c.comp continuous_neg
  have hvm_int : Integrable (fun y => vMinus W hW y * g y) volume :=
    (hvm_c.mul hg_cont).integrable_of_hasCompactSupport hg_cs.mul_left
  have hvp_int : Integrable (fun y => vPlus W hW y * g y) volume :=
    (hvp_c.mul hg_cont).integrable_of_hasCompactSupport hg_cs.mul_left
  obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : ℝ)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [le_max_right R 0]
  have hg_zero : ∀ y, R₁ ≤ |y| → g y = 0 := by
    intro y hy
    by_contra hne
    have hmem := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    dsimp [R₁] at hy
    linarith [le_max_left R 0]
  have hGf_int : ∀ x, Integrable (fun y => G W hW x y * g y) volume := fun x =>
    memLp_two_mul_integrable
      ((memLp_two_iff_integrable_sq
        ((continuous_G W hW hWeven hW1).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
        (G_sq_slice_integrable W hW hWeven hβ hWge x).1) hg_mem
  let cPos : ℝ := (CW W hW)⁻¹ * ∫ y in Iic R₁, vMinus W hW y * g y
  let cNeg : ℝ := (CW W hW)⁻¹ * ∫ y in Ioi (-R₁), vPlus W hW y * g y
  have htop_eq : ∀ᶠ x in atTop,
      (∫ y : ℝ, G W hW x y * g y) = cPos * vPlus W hW x ∧
      (CW W hW)⁻¹ *
        (vPlusDeriv W hW x * (∫ y in Iic x, vMinus W hW y * g y) +
          vMinusDeriv W hW x * (∫ y in Ioi x, vPlus W hW y * g y)) = cPos * vPlusDeriv W hW x := by
    filter_upwards [eventually_gt_atTop R₁] with x hx
    have hI2 : ∫ y in Ioi x, vPlus W hW y * g y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have : R₁ ≤ |y| := by rw [abs_of_pos (hR₁_pos.trans (hx.trans hy))]; linarith [hy.out]
      simp [hg_zero y this]
    have hI1 : ∫ y in Iic x, vMinus W hW y * g y = ∫ y in Iic R₁, vMinus W hW y * g y := by
      rw [← Iic_union_Ioc_eq_Iic hx.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hvm_int.integrableOn hvm_int.integrableOn]
      have h0 : ∫ y in Ioc R₁ x, vMinus W hW y * g y = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have : R₁ ≤ |y| := by rw [abs_of_pos (hR₁_pos.trans hy.1)]; exact hy.1.le
        simp [hg_zero y this]
      rw [h0, add_zero]
    refine ⟨?_, ?_⟩
    · rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hGf_int x).integrableOn (hGf_int x).integrableOn]
      have hR0 : ∫ y in Ioi x, G W hW x y * g y = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have : R₁ ≤ |y| := by rw [abs_of_pos (hR₁_pos.trans (hx.trans hy))]; linarith [hy.out]
        simp [hg_zero y this]
      rw [hR0, add_zero]
      dsimp only [cPos]
      rw [← hI1, ← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold G; rw [min_eq_right hy, max_eq_left hy]; ring
    · dsimp only [cPos]
      rw [hI1, hI2, mul_zero, add_zero]; ring
  have hbot_eq : ∀ᶠ x in atBot,
      (∫ y : ℝ, G W hW x y * g y) = cNeg * vMinus W hW x ∧
      (CW W hW)⁻¹ *
        (vPlusDeriv W hW x * (∫ y in Iic x, vMinus W hW y * g y) +
          vMinusDeriv W hW x * (∫ y in Ioi x, vPlus W hW y * g y)) = cNeg * vMinusDeriv W hW x := by
    filter_upwards [eventually_lt_atBot (-R₁)] with x hx
    have hI1 : ∫ y in Iic x, vMinus W hW y * g y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hyn : y < 0 := by linarith [hy.out]
      have : R₁ ≤ |y| := by rw [abs_of_neg hyn]; linarith [hy.out]
      simp [hg_zero y this]
    have hI2 : ∫ y in Ioi x, vPlus W hW y * g y = ∫ y in Ioi (-R₁), vPlus W hW y * g y := by
      rw [← Ioc_union_Ioi_eq_Ioi hx.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          hvp_int.integrableOn hvp_int.integrableOn]
      have h0 : ∫ y in Ioc x (-R₁), vPlus W hW y * g y = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have hyn : y < 0 := by linarith [hy.2]
        have : R₁ ≤ |y| := by rw [abs_of_neg hyn]; linarith [hy.2]
        simp [hg_zero y this]
      rw [h0, zero_add]
    refine ⟨?_, ?_⟩
    · rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hGf_int x).integrableOn (hGf_int x).integrableOn]
      have hL0 : ∫ y in Iic x, G W hW x y * g y = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have hyn : y < 0 := by linarith [hy.out]
        have : R₁ ≤ |y| := by rw [abs_of_neg hyn]; linarith [hy.out]
        simp [hg_zero y this]
      rw [hL0, zero_add]
      dsimp only [cNeg]
      rw [← hI2, ← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold G; rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]; ring
    · dsimp only [cNeg]
      rw [hI1, hI2, mul_zero, zero_add]; ring
  have hvpt := vPlus_tendsto_zero W hW hWeven hW1
  have hvmt := vMinus_tendsto_zero W hW hWeven hW1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (by simpa using hvpt.1.const_mul cPos : Tendsto (fun x => cPos * vPlus W hW x) atTop (𝓝 0)).congr'
      (htop_eq.mono fun x hx => hx.1.symm)
  · exact (by simpa using hvpt.2.const_mul cPos : Tendsto (fun x => cPos * vPlusDeriv W hW x) atTop (𝓝 0)).congr'
      (htop_eq.mono fun x hx => hx.2.symm)
  · exact (by simpa using hvmt.1.const_mul cNeg : Tendsto (fun x => cNeg * vMinus W hW x) atBot (𝓝 0)).congr'
      (hbot_eq.mono fun x hx => hx.1.symm)
  · exact (by simpa using hvmt.2.const_mul cNeg : Tendsto (fun x => cNeg * vMinusDeriv W hW x) atBot (𝓝 0)).congr'
      (hbot_eq.mono fun x hx => hx.2.symm)

lemma resolventOp_inner_nonneg (W : ℝ → ℝ) (hW : Continuous W) (hWeven : ∀ x, W (-x) = W x)
    {β : ℝ} (hβ : 0 < β) (hWge : ∀ x, 1 + β * x ^ 6 ≤ W x) (f : L2R) :
    0 ≤ ⟪resolventOp W hW hWeven hβ hWge f, f⟫ := by
  have hW1 : ∀ s, 1 ≤ W s := fun s => by linarith [hWge s, show 0 ≤ β * s ^ 6 by positivity]
  have hcc : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      (hg : MemLp g 2 volume) → 0 ≤ ⟪resolventOp W hW hWeven hβ hWge (hg.toLp g), hg.toLp g⟫ := by
    intro g hg_cont hg_cs hg_mem
    let u : ℝ → ℝ := fun x => ∫ y : ℝ, G W hW x y * g y
    let u' : ℝ → ℝ := fun x => (CW W hW)⁻¹ *
      (vPlusDeriv W hW x * (∫ y in Iic x, vMinus W hW y * g y) +
        vMinusDeriv W hW x * (∫ y in Ioi x, vPlus W hW y * g y))
    have hode := intOpFun_hasDerivAt_ode W hW hWeven hβ hWge hg_cont hg_mem
    have huc : Continuous u := (intOpFun_continuous_tendsto_zero W hW hWeven hβ hWge hg_mem).1
    have hu'c : Continuous u' :=
      continuous_iff_continuousAt.mpr fun x => (hode.2 x).continuousAt
    have htail := intOpFun_tail_of_compactSupport W hW hWeven hβ hWge hg_cont hg_cs
    have hinner : ⟪resolventOp W hW hWeven hβ hWge (hg_mem.toLp g), hg_mem.toLp g⟫ =
        ∫ x : ℝ, u x * g x := by
      rw [L2R_inner]
      refine integral_congr_ae ?_
      filter_upwards [resolventOp_apply_ae W hW hWeven hβ hWge (hg_mem.toLp g),
        hg_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with y hy
      rw [hy]
    rw [hinner]
    have hug_int : Integrable (fun x => u x * g x) volume :=
      (huc.mul hg_cont).integrable_of_hasCompactSupport hg_cs.mul_left
    have hlim : Tendsto (fun A : ℝ => ∫ x in (-A)..A, u x * g x) atTop
        (𝓝 (∫ x : ℝ, u x * g x)) :=
      intervalIntegral_tendsto_integral hug_int tendsto_neg_atTop_atBot tendsto_id
    have hbdry : Tendsto (fun A : ℝ => -(u A * u' A - u (-A) * u' (-A))) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun A : ℝ => u A * u' A) atTop (𝓝 0) := by
        simpa using htail.1.mul htail.2.1
      have ht2 : Tendsto (fun A : ℝ => u (-A) * u' (-A)) atTop (𝓝 0) := by
        simpa using (htail.2.2.1.comp tendsto_neg_atTop_atBot).mul
          (htail.2.2.2.comp tendsto_neg_atTop_atBot)
      simpa using (ht1.sub ht2).neg
    refine le_of_tendsto_of_tendsto hbdry hlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    have hderiv : ∀ x ∈ Set.uIcc (-A) A,
        HasDerivAt (fun x => u x * u' x) (u' x ^ 2 + W x * u x ^ 2 - u x * g x) x := fun x _ =>
      ((hode.1 x).mul (hode.2 x)).congr_deriv (by ring)
    have hint_diff : IntervalIntegrable (fun x => u' x ^ 2 + W x * u x ^ 2 - u x * g x)
        volume (-A) A :=
      ((hu'c.pow 2).add (hW.mul (huc.pow 2)) |>.sub (huc.mul hg_cont)).intervalIntegrable (-A) A
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_diff
    have hsplit : ∫ x in (-A)..A, (u' x ^ 2 + W x * u x ^ 2 - u x * g x) =
        (∫ x in (-A)..A, (u' x ^ 2 + W x * u x ^ 2)) - (∫ x in (-A)..A, u x * g x) :=
      intervalIntegral.integral_sub
        (((hu'c.pow 2).add (hW.mul (huc.pow 2))).intervalIntegrable (-A) A)
        ((huc.mul hg_cont).intervalIntegrable (-A) A)
    have hpos_int : 0 ≤ ∫ x in (-A)..A, (u' x ^ 2 + W x * u x ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => by
        have := hW1 x
        nlinarith [sq_nonneg (u' x), sq_nonneg (u x)]
    linarith
  -- Extend from C_c(ℝ) to all of L2R by density
  by_contra hneg
  push Not at hneg
  let T := resolventOp W hW hWeven hβ hWge
  have hcont_q : Continuous (fun v : L2R => ⟪T v, v⟫) :=
    (T.continuous.inner continuous_id)
  have hnhds : {v : L2R | ⟪T v, v⟫ < 0} ∈ 𝓝 f :=
    (isOpen_lt hcont_q continuous_const).mem_nhds hneg
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  obtain ⟨g, hg_cs, hdist, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
  have hmem_ball : hg_mem.toLp g ∈ Metric.ball f δ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, Lp.norm_def]
    have heq : eLpNorm (f - hg_mem.toLp g) 2 volume = eLpNorm (fun x => f x - g x) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (hg_mem.toLp g), hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [heq]
    have hle : (eLpNorm (fun x => f x - g x) 2 volume).toReal ≤ δ / 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
      rwa [ENNReal.toReal_ofReal (half_pos hδ).le] at h1
    linarith
  have hlt : ⟪T (hg_mem.toLp g), hg_mem.toLp g⟫ < 0 := hball hmem_ball
  have hge := hcc g hg_cont hg_cs hg_mem
  linarith

lemma resolventOp_resolvent_id {W₁ W₂ : ℝ → ℝ}
    (hW₁ : Continuous W₁) (hW₁e : ∀ x, W₁ (-x) = W₁ x)
    (hW₂ : Continuous W₂) (hW₂e : ∀ x, W₂ (-x) = W₂ x)
    {β δ : ℝ} (hβ : 0 < β)
    (hW₁ge : ∀ x, 1 + β * x ^ 6 ≤ W₁ x) (hW₂ge : ∀ x, 1 + β * x ^ 6 ≤ W₂ x)
    (hshift : ∀ x, W₂ x = W₁ x + δ) (f : L2R) :
    let T₁ := resolventOp W₁ hW₁ hW₁e hβ hW₁ge
    let T₂ := resolventOp W₂ hW₂ hW₂e hβ hW₂ge
    T₁ f - δ • T₁ (T₂ f) = T₂ f := by
  intro T₁ T₂
  have hW₁1 : ∀ s, 1 ≤ W₁ s := fun s => by linarith [hW₁ge s, show 0 ≤ β * s ^ 6 by positivity]
  have hW₂1 : ∀ s, 1 ≤ W₂ s := fun s => by linarith [hW₂ge s, show 0 ≤ β * s ^ 6 by positivity]
  have hcc : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → (hg : MemLp g 2 volume) →
      T₁ (hg.toLp g) - δ • T₁ (T₂ (hg.toLp g)) = T₂ (hg.toLp g) := by
    intro g hg_cont hg_cs hg_mem
    let u : ℝ → ℝ := fun x => ∫ y : ℝ, G W₂ hW₂ x y * g y
    let u' : ℝ → ℝ := fun x => (CW W₂ hW₂)⁻¹ *
      (vPlusDeriv W₂ hW₂ x * (∫ y in Iic x, vMinus W₂ hW₂ y * g y) +
        vMinusDeriv W₂ hW₂ x * (∫ y in Ioi x, vPlus W₂ hW₂ y * g y))
    have hode := intOpFun_hasDerivAt_ode W₂ hW₂ hW₂e hβ hW₂ge hg_cont hg_mem
    have huc : Continuous u := (intOpFun_continuous_tendsto_zero W₂ hW₂ hW₂e hβ hW₂ge hg_mem).1
    have htail := intOpFun_tail_of_compactSupport W₂ hW₂ hW₂e hβ hW₂ge hg_cont hg_cs
    have hT₂g : ∀ᵐ x ∂volume, T₂ (hg_mem.toLp g) x = u x := by
      filter_upwards [resolventOp_apply_ae W₂ hW₂ hW₂e hβ hW₂ge (hg_mem.toLp g)] with x hx
      rw [hx]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with y hy
      rw [hy]
    have hu_mem : MemLp u 2 volume := (Lp.memLp (T₂ (hg_mem.toLp g))).ae_eq hT₂g
    have hbot : Tendsto (fun y => vMinusDeriv W₁ hW₁ y * u y - vMinus W₁ hW₁ y * u' y) atBot (𝓝 0) := by
      have hv1 := vMinus_tendsto_zero W₁ hW₁ hW₁e hW₁1
      simpa using (hv1.2.mul htail.2.2.1).sub (hv1.1.mul htail.2.2.2)
    have htop : Tendsto (fun y => vPlusDeriv W₁ hW₁ y * u y - vPlus W₁ hW₁ y * u' y) atTop (𝓝 0) := by
      have hv1 := vPlus_tendsto_zero W₁ hW₁ hW₁e hW₁1
      simpa using (hv1.2.mul htail.1).sub (hv1.1.mul htail.2.1)
    have hT₁_sub : T₁ (hg_mem.toLp g) - δ • T₁ (T₂ (hg_mem.toLp g)) =
        T₁ (hg_mem.toLp g - δ • T₂ (hg_mem.toLp g)) := by
      rw [map_sub, map_smul]
    rw [hT₁_sub]
    apply Lp.ext
    filter_upwards [resolventOp_apply_ae W₁ hW₁ hW₁e hβ hW₁ge
        (hg_mem.toLp g - δ • T₂ (hg_mem.toLp g)), hT₂g] with x hx1 hx2
    rw [hx1, hx2]
    have hcongr : ∫ y : ℝ, G W₁ hW₁ x y * (hg_mem.toLp g - δ • T₂ (hg_mem.toLp g)) y =
        ∫ y : ℝ, G W₁ hW₁ x y * (-(W₂ y * u y - g y) + W₁ y * u y) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) (δ • T₂ (hg_mem.toLp g)),
        hg_mem.coeFn_toLp, Lp.coeFn_smul δ (T₂ (hg_mem.toLp g)), hT₂g] with y h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, hshift y]
      ring
    rw [hcongr]
    have hG1x : MemLp (G W₁ hW₁ x) 2 volume :=
      (memLp_two_iff_integrable_sq
        ((continuous_G W₁ hW₁ hW₁e hW₁1).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
        (G_sq_slice_integrable W₁ hW₁ hW₁e hβ hW₁ge x).1
    have hrhs_mem : MemLp (fun y => -(W₂ y * u y - g y) + W₁ y * u y) 2 volume := by
      have heq : (fun y => -(W₂ y * u y - g y) + W₁ y * u y) = fun y => g y - δ * u y := by
        ext y; rw [hshift y]; ring
      rw [heq]
      exact hg_mem.sub (hu_mem.const_mul δ)
    exact green_left_inverse W₁ hW₁ hW₁e hW₁1 hode.1 hode.2
      ((hW₂.mul huc).sub hg_cont) hbot htop (memLp_two_mul_integrable hG1x hrhs_mem)
  -- Extend from C_c(ℝ) to all f : L2R by continuity
  let D : L2R →L[ℝ] L2R := T₁ - δ • (T₁.comp T₂) - T₂
  suffices hD : D f = 0 by
    have : T₁ f - δ • T₁ (T₂ f) - T₂ f = 0 := by simpa [D] using hD
    exact sub_eq_zero.mp this
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let η : ℝ := ε / (‖D‖ + 1)
  have hη : 0 < η := by positivity
  obtain ⟨g, hg_cs, hdist, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ENNReal.ofReal_pos.mpr hη).ne'
  have hDg : D (hg_mem.toLp g) = 0 := by
    dsimp [D]
    exact sub_eq_zero.mpr (hcc g hg_cont hg_cs hg_mem)
  have hsub : D f = D (f - hg_mem.toLp g) := by rw [map_sub, hDg, sub_zero]
  rw [hsub]
  have hnorm_sub : ‖f - hg_mem.toLp g‖ ≤ η := by
    rw [Lp.norm_def]
    have heq : eLpNorm (f - hg_mem.toLp g) 2 volume = eLpNorm (fun x => f x - g x) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (hg_mem.toLp g), hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [heq]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
    rwa [ENNReal.toReal_ofReal hη.le] at h1
  calc ‖D (f - hg_mem.toLp g)‖ ≤ ‖D‖ * ‖f - hg_mem.toLp g‖ := D.le_opNorm _
    _ ≤ ‖D‖ * η := mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg D)
    _ ≤ (‖D‖ + 1) * η := by nlinarith
    _ = ε := by dsimp [η]; field_simp [(show 0 < ‖D‖ + 1 by positivity).ne']

/-! ### Section 5: Spectral basis, Hilbert-Schmidt bound, and uniform eigenfunction bounds -/

def betaA (a : ℝ) : ℝ := a ^ 2 / 8

lemma betaA_pos {a : ℝ} (ha : 0 < a) : 0 < betaA a := by
  unfold betaA; positivity

def W0 (a : ℝ) : ℝ → ℝ := Wshift a (c0 a)

lemma continuous_W0 (a : ℝ) : Continuous (W0 a) := continuous_Wshift a (c0 a)

lemma W0_even (a : ℝ) (x : ℝ) : W0 a (-x) = W0 a x := Wshift_even a (c0 a) x

lemma W0_ge {a : ℝ} (ha : 0 < a) (x : ℝ) : 1 + betaA a * x ^ 6 ≤ W0 a x :=
  Wshift_ge ha le_rfl x

lemma W0_ge_one {a : ℝ} (ha : 0 < a) (x : ℝ) : 1 ≤ W0 a x := by
  have := W0_ge ha x
  have : 0 ≤ betaA a * x ^ 6 := by unfold betaA; positivity
  linarith

def T0 (a : ℝ) (ha : 0 < a) : L2R →L[ℝ] L2R :=
  resolventOp (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha)

lemma T0_isCompact {a : ℝ} (ha : 0 < a) : IsCompactOperator (T0 a ha) :=
  resolventOp_isCompact (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha)

lemma T0_isSymmetric {a : ℝ} (ha : 0 < a) : (T0 a ha : L2R →ₗ[ℝ] L2R).IsSymmetric :=
  resolventOp_isSymmetric (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha)

lemma T0_injective {a : ℝ} (ha : 0 < a) : Function.Injective (T0 a ha) :=
  resolventOp_injective (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha)

lemma T0_inner_nonneg {a : ℝ} (ha : 0 < a) (f : L2R) : 0 ≤ ⟪T0 a ha f, f⟫ :=
  resolventOp_inner_nonneg (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha) f

abbrev EigenValSet (a : ℝ) (ha : 0 < a) : Type :=
  {μ : ℝ // Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ ≠ ⊥}

lemma eigenVal_pos {a : ℝ} (ha : 0 < a) (μ : EigenValSet a ha) : 0 < μ.1 := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot μ.2
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hinner : ⟪T0 a ha v, v⟫ = μ.1 * ‖v‖ ^ 2 := by
    change ⟪(T0 a ha : Module.End ℝ L2R) v, v⟫ = μ.1 * ‖v‖ ^ 2
    rw [hv_mem, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ μ.1 := by
    have := T0_inner_nonneg ha v
    rw [hinner] at this
    exact nonneg_of_mul_nonneg_left this hv_norm_pos
  have hne : μ.1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv_mem
    have : v = 0 := T0_injective ha (by simpa using hv_mem)
    exact hv_ne this
  exact lt_of_le_of_ne hnn hne.symm

lemma eigenSpace_finiteDimensional {a : ℝ} (ha : 0 < a) (μ : EigenValSet a ha) :
    FiniteDimensional ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (T0_isCompact ha) μ.1 (eigenVal_pos ha μ).ne'

abbrev EigenIdx (a : ℝ) (ha : 0 < a) : Type :=
  Σ μ : EigenValSet a ha,
    Fin (Module.finrank ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1))

def eigenMu {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) : ℝ := i.1.1

lemma eigenMu_pos {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) : 0 < eigenMu ha i :=
  eigenVal_pos ha i.1

def eigenVec {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) : L2R :=
  haveI : FiniteDimensional ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) i.1.1) :=
    eigenSpace_finiteDimensional ha i.1
  (stdOrthonormalBasis ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) i.1.1) i.2 : L2R)

lemma eigenVec_mem_eigenspace {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    T0 a ha (eigenVec ha i) = eigenMu ha i • eigenVec ha i := by
  have : FiniteDimensional ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) i.1.1) :=
    eigenSpace_finiteDimensional ha i.1
  have hmem := (stdOrthonormalBasis ℝ
    (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) i.1.1) i.2).2
  rw [Module.End.mem_eigenspace_iff] at hmem
  exact hmem

lemma eigenVec_orthonormal {a : ℝ} (ha : 0 < a) : Orthonormal ℝ (eigenVec ha) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with ⟨μ, k⟩
  rcases j with ⟨ν, l⟩
  have : FiniteDimensional ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1) :=
    eigenSpace_finiteDimensional ha μ
  have : FiniteDimensional ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) ν.1) :=
    eigenSpace_finiteDimensional ha ν
  by_cases hμν : μ = ν
  · subst hμν
    have horth := (stdOrthonormalBasis ℝ
      (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1)).orthonormal
    have hkl := (orthonormal_iff_ite.mp horth) k l
    have hiff : (⟨μ, k⟩ : EigenIdx a ha) = ⟨μ, l⟩ ↔ k = l := by
      simp
    simp only [hiff]
    change ⟪(stdOrthonormalBasis ℝ
      (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1) k : L2R),
      (stdOrthonormalBasis ℝ
      (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1) l : L2R)⟫ = _
    simpa [Submodule.coe_inner] using hkl
  · have hne_idx : (⟨μ, k⟩ : EigenIdx a ha) ≠ ⟨ν, l⟩ := fun h => hμν (congrArg Sigma.fst h)
    simp only [hne_idx, ↓reduceIte]
    have hval_ne : μ.1 ≠ ν.1 := fun h => hμν (Subtype.ext h)
    exact (T0_isSymmetric ha).orthogonalFamily_eigenspaces hval_ne
      (stdOrthonormalBasis ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ.1) k)
      (stdOrthonormalBasis ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) ν.1) l)

lemma eigenVec_span_ortho_bot {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℝ (Set.range (eigenVec ha)))ᗮ = ⊥ := by
  have hle : (⨆ μ : ℝ, Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ) ≤
      Submodule.span ℝ (Set.range (eigenVec ha)) := by
    refine iSup_le fun μ v hv => ?_
    by_cases hbot : Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ = ⊥
    · rw [hbot, Submodule.mem_bot] at hv
      rw [hv]
      exact Submodule.zero_mem _
    · let μ' : EigenValSet a ha := ⟨μ, hbot⟩
      have : FiniteDimensional ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ'.1) :=
        eigenSpace_finiteDimensional ha μ'
      let B := stdOrthonormalBasis ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ'.1)
      have hsum := B.sum_repr ⟨v, hv⟩
      have hcoe : v = ∑ j, (B.repr ⟨v, hv⟩ j) • (B j : L2R) := by
        have := congrArg Subtype.val hsum.symm
        simpa [AddSubmonoidClass.coe_finsetSum] using this
      rw [hcoe]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨μ', j⟩, rfl⟩
  have horth_le := Submodule.orthogonal_le hle
  have hbot_eq : (⨆ μ : ℝ, Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (T0_isCompact ha)
      (T0_isSymmetric ha)
  exact le_antisymm (horth_le.trans hbot_eq.le) bot_le

def eigenBasis {a : ℝ} (ha : 0 < a) : HilbertBasis (EigenIdx a ha) ℝ L2R :=
  HilbertBasis.mkOfOrthogonalEqBot (eigenVec_orthonormal ha) (eigenVec_span_ortho_bot ha)

lemma eigenBasis_apply {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    eigenBasis ha i = eigenVec ha i := by
  unfold eigenBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

lemma T0_eigenBasis {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    T0 a ha (eigenBasis ha i) = eigenMu ha i • eigenBasis ha i := by
  rw [eigenBasis_apply]
  exact eigenVec_mem_eigenspace ha i

lemma summable_eigenMu_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun i : EigenIdx a ha => eigenMu ha i ^ 2) := by
  have hG2 := G_sq_prod_integrable (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha)
  have hGc := continuous_G (W0 a) (continuous_W0 a) (W0_even a) (W0_ge_one ha)
  refine summable_of_sum_le (fun i => sq_nonneg _)
    (c := ∫ p : ℝ × ℝ, G (W0 a) (continuous_W0 a) p.1 p.2 ^ 2 ∂(volume.prod volume)) fun s => ?_
  have hterm : ∀ i : EigenIdx a ha,
      eigenMu ha i ^ 2 = ∫ x : ℝ, (∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * eigenBasis ha i y) ^ 2 := by
    intro i
    have hnorm1 : ‖eigenBasis ha i‖ = 1 := (eigenBasis ha).orthonormal.1 i
    have h1 : eigenMu ha i ^ 2 = ‖T0 a ha (eigenBasis ha i)‖ ^ 2 := by
      rw [T0_eigenBasis ha i, norm_smul, hnorm1, mul_one, Real.norm_eq_abs, sq_abs]
    rw [h1, L2R_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [resolventOp_apply_ae (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha)
      (W0_ge ha) (eigenBasis ha i)] with x hx
    unfold T0
    rw [hx]
  simp_rw [hterm]
  have hint_i : ∀ i : EigenIdx a ha,
      Integrable (fun x : ℝ => (∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * eigenBasis ha i y) ^ 2)
        volume := fun i =>
    (hsOp_memLp (show Measurable (Function.uncurry (G (W0 a) (continuous_W0 a))) from hGc.measurable)
      hG2 (eigenBasis ha i)).1.integrable_sq
  rw [← integral_finsetSum s (fun i _ => hint_i i)]
  have houter : Integrable (fun x : ℝ => ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y ^ 2) volume := by
    have h := (integrable_prod_iff hG2.aestronglyMeasurable).mp hG2 |>.2
    refine h.congr (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact Real.norm_of_nonneg (sq_nonneg _)
  have hle : ∫ x : ℝ, ∑ i ∈ s, (∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * eigenBasis ha i y) ^ 2 ≤
      ∫ x : ℝ, ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y ^ 2 := by
    refine integral_mono (integrable_finsetSum s fun i _ => hint_i i) houter fun x => ?_
    have hGx_mem : MemLp (G (W0 a) (continuous_W0 a) x) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
        (G_sq_slice_integrable (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha) x).1
    let Gx : L2R := hGx_mem.toLp (G (W0 a) (continuous_W0 a) x)
    have hbes := (eigenBasis ha).orthonormal.sum_inner_products_le (s := s) Gx
    have hnorm_Gx : ‖Gx‖ ^ 2 = ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y ^ 2 := by
      rw [L2R_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hGx_mem.coeFn_toLp] with y hy
      rw [hy]
    rw [← hnorm_Gx]
    refine le_trans ?_ hbes
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hinner : ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * eigenBasis ha i y =
        ⟪eigenBasis ha i, Gx⟫ := by
      rw [L2R_inner]
      refine integral_congr_ae ?_
      filter_upwards [hGx_mem.coeFn_toLp] with y hy
      rw [hy, mul_comm]
    rw [hinner, Real.norm_eq_abs, sq_abs]
  rw [← integral_prod _ hG2] at hle
  exact hle

lemma countable_eigenIdx {a : ℝ} (ha : 0 < a) : Countable (EigenIdx a ha) := by
  have hsupp : Function.support (fun i : EigenIdx a ha => eigenMu ha i ^ 2) = Set.univ := by
    ext i
    simp [Function.mem_support, (eigenMu_pos ha i).ne']
  have hc := (summable_eigenMu_sq ha).countable_support
  rw [hsupp] at hc
  exact Set.countable_univ_iff.mp hc

/-! #### Smooth eigenfunctions φ_i, ψ_i and eigenvalue bounds -/

def phiEig {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) (x : ℝ) : ℝ :=
  (eigenMu ha i)⁻¹ * ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * eigenBasis ha i y

def lambdaEig {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) : ℝ :=
  (eigenMu ha i)⁻¹ - c0 a

def psiEig {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) (x : ℝ) : ℝ :=
  Real.exp (a * x ^ 4 / 8) * phiEig ha i x

lemma phiEig_ae_eq {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    phiEig ha i =ᵐ[volume] eigenBasis ha i := by
  filter_upwards [resolventOp_apply_ae (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha)
    (W0_ge ha) (eigenBasis ha i),
    Lp.coeFn_smul (eigenMu ha i) (eigenBasis ha i)] with x h1 h2
  have hT := congrArg (fun f : L2R => f x) (T0_eigenBasis ha i)
  -- Use ae equality directly on T0_eigenBasis:
  dsimp only [phiEig]
  have hμ := (eigenMu_pos ha i).ne'
  rw [← h1]
  have heq : T0 a ha (eigenBasis ha i) x = eigenMu ha i * eigenBasis ha i x := by
    rw [T0_eigenBasis ha i, h2, Pi.smul_apply, smul_eq_mul]
  change (eigenMu ha i)⁻¹ * T0 a ha (eigenBasis ha i) x = eigenBasis ha i x
  rw [heq, inv_mul_cancel_left₀ hμ]

lemma phiEig_memLp {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    MemLp (phiEig ha i) 2 volume :=
  (Lp.memLp (eigenBasis ha i)).ae_eq (phiEig_ae_eq ha i).symm

lemma phiEig_norm_sq {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    ∫ x : ℝ, phiEig ha i x ^ 2 = 1 := by
  have h1 : ∫ x : ℝ, phiEig ha i x ^ 2 = ∫ x : ℝ, eigenBasis ha i x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [phiEig_ae_eq ha i] with x hx
    rw [hx]
  rw [h1, ← L2R_norm_sq, (eigenBasis ha).orthonormal.1 i, one_pow]

lemma phiEig_int_eq {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) (x : ℝ) :
    phiEig ha i x =
      (eigenMu ha i)⁻¹ * ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y := by
  conv_lhs => unfold phiEig
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [phiEig_ae_eq ha i] with y hy
  rw [hy]

lemma phiEig_continuous_and_decay {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    Continuous (phiEig ha i) ∧
      ∀ x : ℝ, |phiEig ha i x| ≤
        (eigenMu ha i)⁻¹ * CG (W0 a) (continuous_W0 a) / Real.sqrt (1 + betaA a * x ^ 6) := by
  have hcont := intOpFun_continuous_tendsto_zero (W0 a) (continuous_W0 a) (W0_even a)
    (betaA_pos ha) (W0_ge ha) (phiEig_memLp ha i)
  have heq : phiEig ha i = fun x => (eigenMu ha i)⁻¹ *
      ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y := funext (phiEig_int_eq ha i)
  refine ⟨by rw [heq]; exact continuous_const.mul hcont.1, fun x => ?_⟩
  rw [phiEig_int_eq ha i x, abs_mul, abs_of_pos (inv_pos.mpr (eigenMu_pos ha i))]
  have hpt := hcont.2 x
  rw [phiEig_norm_sq ha i, Real.sqrt_one, mul_one] at hpt
  have := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr (eigenMu_pos ha i).le)
  refine this.trans_eq ?_
  ring

lemma phiEig_tendsto_zero {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    Tendsto (phiEig ha i) atTop (𝓝 0) ∧ Tendsto (phiEig ha i) atBot (𝓝 0) ∧
      Tendsto (fun x => x ^ 3 * phiEig ha i x ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ 3 * phiEig ha i x ^ 2) atBot (𝓝 0) := by
  have hdec := (phiEig_continuous_and_decay ha i).2
  set C : ℝ := (eigenMu ha i)⁻¹ * CG (W0 a) (continuous_W0 a)
  have hC : 0 < C := mul_pos (inv_pos.mpr (eigenMu_pos ha i)) (CG_pos _ _)
  have hβ := betaA_pos ha
  have hphi_top : Tendsto (phiEig ha i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C / Real.sqrt (1 + betaA a * x ^ 6))
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hdec x) ?_
    have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + betaA a * x ^ 6)) atTop atTop := by
      refine Real.tendsto_sqrt_atTop.comp ?_
      refine tendsto_atTop_add_const_left atTop 1 ?_
      exact Tendsto.const_mul_atTop hβ (tendsto_pow_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop h1
  have hphi_bot : Tendsto (phiEig ha i) atBot (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C / Real.sqrt (1 + betaA a * x ^ 6))
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hdec x) ?_
    have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + betaA a * x ^ 6)) atBot atTop := by
      refine Real.tendsto_sqrt_atTop.comp ?_
      refine tendsto_atTop_add_const_left atBot 1 ?_
      have hpow : Tendsto (fun x : ℝ => x ^ 6) atBot atTop := by
        have h := (tendsto_pow_atTop (α := ℝ) (n := 6) (by norm_num)).comp tendsto_neg_atBot_atTop
        exact h.congr fun x => by dsimp only [Function.comp_def]; ring
      exact Tendsto.const_mul_atTop hβ hpow
    exact tendsto_const_nhds.div_atTop h1
  have hcube_bound : ∀ x : ℝ, 1 ≤ |x| → |x ^ 3 * phiEig ha i x ^ 2| ≤ C ^ 2 / (betaA a * |x| ^ 3) := by
    intro x hx
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdec x) 2
    rw [sq_abs, div_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (phiEig ha i x))]
    have hxpos : 0 < |x| := by linarith
    have h1 : |x| ^ 3 * phiEig ha i x ^ 2 ≤ |x| ^ 3 * (C ^ 2 / (1 + betaA a * x ^ 6)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    refine h1.trans ?_
    have h2 : betaA a * |x| ^ 6 ≤ 1 + betaA a * x ^ 6 := by
      have hx6 : |x| ^ 6 = x ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hx6]; linarith
    have h3 : C ^ 2 / (1 + betaA a * x ^ 6) ≤ C ^ 2 / (betaA a * |x| ^ 6) :=
      div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) h2
    calc |x| ^ 3 * (C ^ 2 / (1 + betaA a * x ^ 6))
        ≤ |x| ^ 3 * (C ^ 2 / (betaA a * |x| ^ 6)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C ^ 2 / (betaA a * |x| ^ 3) := by field_simp [hxpos.ne', hβ.ne']
  have hcube_top : Tendsto (fun x => x ^ 3 * phiEig ha i x ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C ^ 2 / (betaA a * |x| ^ 3))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx => by
        rw [Real.norm_eq_abs]; exact hcube_bound x (by rw [abs_of_nonneg (by linarith)]; exact hx)) ?_
    have hden : Tendsto (fun x : ℝ => betaA a * |x| ^ 3) atTop atTop :=
      Tendsto.const_mul_atTop hβ ((tendsto_pow_atTop (by norm_num)).comp tendsto_abs_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hden
  have hcube_bot : Tendsto (fun x => x ^ 3 * phiEig ha i x ^ 2) atBot (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C ^ 2 / (betaA a * |x| ^ 3))
      (eventually_le_atBot (-1 : ℝ) |>.mono fun x hx => by
        rw [Real.norm_eq_abs]; exact hcube_bound x (by rw [abs_of_nonpos (by linarith)]; linarith)) ?_
    have hden : Tendsto (fun x : ℝ => betaA a * |x| ^ 3) atBot atTop :=
      Tendsto.const_mul_atTop hβ ((tendsto_pow_atTop (by norm_num)).comp tendsto_abs_atBot_atTop)
    exact tendsto_const_nhds.div_atTop hden
  exact ⟨hphi_top, hphi_bot, hcube_top, hcube_bot⟩

def phiEigDeriv {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) (x : ℝ) : ℝ :=
  (eigenMu ha i)⁻¹ * (CW (W0 a) (continuous_W0 a))⁻¹ *
    (vPlusDeriv (W0 a) (continuous_W0 a) x *
        (∫ y in Iic x, vMinus (W0 a) (continuous_W0 a) y * phiEig ha i y) +
      vMinusDeriv (W0 a) (continuous_W0 a) x *
        (∫ y in Ioi x, vPlus (W0 a) (continuous_W0 a) y * phiEig ha i y))

lemma phiEig_ode {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    (∀ x, HasDerivAt (phiEig ha i) (phiEigDeriv ha i x) x) ∧
      (∀ x, HasDerivAt (phiEigDeriv ha i) ((V a x - lambdaEig ha i) * phiEig ha i x) x) := by
  have hode := intOpFun_hasDerivAt_ode (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha)
    (W0_ge ha) (phiEig_continuous_and_decay ha i).1 (phiEig_memLp ha i)
  have heq : phiEig ha i = fun x => (eigenMu ha i)⁻¹ *
      ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y := funext (phiEig_int_eq ha i)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [heq]
    exact ((hode.1 x).const_mul (eigenMu ha i)⁻¹).congr_deriv (by unfold phiEigDeriv; ring)
  · have h1 : HasDerivAt (fun t => (eigenMu ha i)⁻¹ *
        ((CW (W0 a) (continuous_W0 a))⁻¹ *
          (vPlusDeriv (W0 a) (continuous_W0 a) t *
              (∫ y in Iic t, vMinus (W0 a) (continuous_W0 a) y * phiEig ha i y) +
            vMinusDeriv (W0 a) (continuous_W0 a) t *
              (∫ y in Ioi t, vPlus (W0 a) (continuous_W0 a) y * phiEig ha i y))))
        ((eigenMu ha i)⁻¹ * (W0 a x * (∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y) -
          phiEig ha i x)) x := (hode.2 x).const_mul (eigenMu ha i)⁻¹
    have hfun : phiEigDeriv ha i = fun t => (eigenMu ha i)⁻¹ *
        ((CW (W0 a) (continuous_W0 a))⁻¹ *
          (vPlusDeriv (W0 a) (continuous_W0 a) t *
              (∫ y in Iic t, vMinus (W0 a) (continuous_W0 a) y * phiEig ha i y) +
            vMinusDeriv (W0 a) (continuous_W0 a) t *
              (∫ y in Ioi t, vPlus (W0 a) (continuous_W0 a) y * phiEig ha i y))) := by
      ext t; unfold phiEigDeriv; ring
    rw [hfun]
    refine h1.congr_deriv ?_
    have hmul : (eigenMu ha i)⁻¹ * ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y =
        phiEig ha i x := (phiEig_int_eq ha i x).symm
    calc (eigenMu ha i)⁻¹ *
            (W0 a x * (∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y) - phiEig ha i x)
        = W0 a x * ((eigenMu ha i)⁻¹ * ∫ y : ℝ, G (W0 a) (continuous_W0 a) x y * phiEig ha i y) -
            (eigenMu ha i)⁻¹ * phiEig ha i x := by ring
      _ = W0 a x * phiEig ha i x - (eigenMu ha i)⁻¹ * phiEig ha i x := by rw [hmul]
      _ = (V a x - lambdaEig ha i) * phiEig ha i x := by
            unfold W0 Wshift lambdaEig; ring

lemma phiEig_mul_deriv_tendsto_zero {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    Tendsto (fun x => phiEig ha i x * phiEigDeriv ha i x) atTop (𝓝 0) ∧
      Tendsto (fun x => phiEig ha i x * phiEigDeriv ha i x) atBot (𝓝 0) := by
  have hode := phiEig_ode ha i
  have htend := phiEig_tendsto_zero ha i
  let R₀ : ℝ := max 1 ((c0 a + |lambdaEig ha i|) / betaA a)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hV_ge : ∀ x, R₀ ≤ |x| → lambdaEig ha i ≤ V a x := by
    intro x hx
    have h1 : 1 ≤ |x| := hR₀_ge1.trans hx
    have hx6 : |x| ≤ x ^ 6 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have h2 : |x| ≤ x ^ 2 := by nlinarith
      have h3 : x ^ 2 ≤ x ^ 6 := by nlinarith [sq_nonneg (x ^ 2)]
      linarith
    have hβ := betaA_pos ha
    have h2 : c0 a + |lambdaEig ha i| ≤ betaA a * |x| := by
      have hle : (c0 a + |lambdaEig ha i|) / betaA a ≤ |x| := (le_max_right _ _).trans hx
      have := (div_le_iff₀ hβ).mp hle
      linarith
    have h3 : 1 + betaA a * x ^ 6 ≤ V a x + c0 a := W0_ge ha x
    nlinarith [le_abs_self (lambdaEig ha i)]
  have htop : Tendsto (fun x => phiEig ha i x * phiEigDeriv ha i x) atTop (𝓝 0) := by
    let g : ℝ → ℝ := fun x => phiEig ha i x ^ 2
    let g' : ℝ → ℝ := fun x => 2 * phiEig ha i x * phiEigDeriv ha i x
    have hg1 : ∀ x, HasDerivAt g (g' x) x := fun x => by
      exact ((hode.1 x).pow 2).congr_deriv (by dsimp [g']; ring)
    have hg2 : ∀ x, HasDerivAt g' (2 * (phiEigDeriv ha i x ^ 2 +
        (V a x - lambdaEig ha i) * phiEig ha i x ^ 2)) x := fun x => by
      exact (((hode.1 x).const_mul 2).mul (hode.2 x)).congr_deriv (by ring)
    have hmono : MonotoneOn g' (Ici R₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici R₀)
        (fun x _ => (hg2 x).continuousAt.continuousWithinAt)
        (fun x _ => (hg2 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hg2 x).deriv]
      have hx' : R₀ ≤ |x| := by
        have hxge : R₀ ≤ x := interior_subset hx
        rw [abs_of_nonneg (by linarith)]; exact hxge
      have := hV_ge x hx'
      nlinarith [sq_nonneg (phiEigDeriv ha i x), sq_nonneg (phiEig ha i x)]
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      simpa [g] using htend.1.pow 2
    have hres := (convex_tendsto_zero_deriv_tendsto_zero hg1 (fun _ _ => sq_nonneg _) hmono hg_tend).2
    have hdiv := hres.div_const (2 : ℝ)
    simpa [g', mul_assoc] using hdiv
  have hbot : Tendsto (fun x => phiEig ha i x * phiEigDeriv ha i x) atBot (𝓝 0) := by
    let g : ℝ → ℝ := fun x => phiEig ha i (-x) ^ 2
    let g' : ℝ → ℝ := fun x => -2 * phiEig ha i (-x) * phiEigDeriv ha i (-x)
    have hg1 : ∀ x, HasDerivAt g (g' x) x := fun x => by
      have h1 := (hode.1 (-x)).comp x (hasDerivAt_neg x)
      exact (h1.pow 2).congr_deriv (by dsimp [g']; ring)
    have hg2 : ∀ x, HasDerivAt g' (2 * (phiEigDeriv ha i (-x) ^ 2 +
        (V a (-x) - lambdaEig ha i) * phiEig ha i (-x) ^ 2)) x := fun x => by
      have h1 := ((hode.1 (-x)).comp x (hasDerivAt_neg x)).const_mul (-2)
      have h2 := (hode.2 (-x)).comp x (hasDerivAt_neg x)
      exact (h1.mul h2).congr_deriv (by dsimp only [Function.comp_def]; ring)
    have hmono : MonotoneOn g' (Ici R₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici R₀)
        (fun x _ => (hg2 x).continuousAt.continuousWithinAt)
        (fun x _ => (hg2 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hg2 x).deriv]
      have hx' : R₀ ≤ |-x| := by
        have hxge : R₀ ≤ x := interior_subset hx
        rw [abs_neg, abs_of_nonneg (by linarith)]; exact hxge
      have := hV_ge (-x) hx'
      nlinarith [sq_nonneg (phiEigDeriv ha i (-x)), sq_nonneg (phiEig ha i (-x))]
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      simpa [g] using (htend.2.1.comp tendsto_neg_atTop_atBot).pow 2
    have hres := (convex_tendsto_zero_deriv_tendsto_zero hg1 (fun _ _ => sq_nonneg _) hmono hg_tend).2
    have hcomp : Tendsto (fun x : ℝ => g' (-x) / -2) atBot (𝓝 0) := by
      simpa using (hres.comp tendsto_neg_atBot_atTop).div_const (-2 : ℝ)
    refine hcomp.congr fun x => ?_
    dsimp only [g']
    rw [neg_neg]; ring
  exact ⟨htop, hbot⟩

lemma lambdaEig_nonneg_and_phi_bound {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) :
    0 ≤ lambdaEig ha i ∧
      ∀ x : ℝ, |phiEig ha i x| ≤ Real.sqrt 2 * (lambdaEig ha i + c0 a) ^ (1 / 4 : ℝ) := by
  have hode := phiEig_ode ha i
  have hphic : Continuous (phiEig ha i) := (phiEig_continuous_and_decay ha i).1
  have hphi'c : Continuous (phiEigDeriv ha i) :=
    continuous_iff_continuousAt.mpr fun x => (hode.2 x).continuousAt
  have hbd := phiEig_mul_deriv_tendsto_zero ha i
  have htend := phiEig_tendsto_zero ha i
  -- Part 1: 0 ≤ lambdaEig ha i
  have hlam_nn : 0 ≤ lambdaEig ha i := by
    let F : ℝ → ℝ := fun x => phiEig ha i x * phiEigDeriv ha i x + a / 2 * x ^ 3 * phiEig ha i x ^ 2
    have hF_deriv : ∀ x, HasDerivAt F
        ((phiEigDeriv ha i x + a / 2 * x ^ 3 * phiEig ha i x) ^ 2 -
          lambdaEig ha i * phiEig ha i x ^ 2) x := fun x => by
      have h1 := (hode.1 x).mul (hode.2 x)
      have h2 := (((hasDerivAt_pow 3 x).const_mul (a / 2)).mul ((hode.1 x).pow 2))
      exact (h1.add h2).congr_deriv (by dsimp only [Pi.pow_apply]; unfold V; ring)
    have hF_top : Tendsto F atTop (𝓝 0) := by
      simpa [F, mul_assoc] using hbd.1.add (htend.2.2.1.const_mul (a / 2))
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      simpa [F, mul_assoc] using hbd.2.add (htend.2.2.2.const_mul (a / 2))
    have hlim_bd : Tendsto (fun A : ℝ => F (-A) - F A) atTop (𝓝 0) := by
      simpa using (hF_bot.comp tendsto_neg_atTop_atBot).sub hF_top
    have hlim_rhs : Tendsto (fun A : ℝ => lambdaEig ha i * ∫ x in (-A)..A, phiEig ha i x ^ 2)
        atTop (𝓝 (lambdaEig ha i)) := by
      have hphi2 := intervalIntegral_tendsto_integral (phiEig_memLp ha i).integrable_sq
        tendsto_neg_atTop_atBot tendsto_id
      rw [phiEig_norm_sq ha i] at hphi2
      simpa using hphi2.const_mul (lambdaEig ha i)
    refine le_of_tendsto_of_tendsto hlim_bd hlim_rhs ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    have hint1 : IntervalIntegrable
        (fun x => (phiEigDeriv ha i x + a / 2 * x ^ 3 * phiEig ha i x) ^ 2) volume (-A) A :=
      (Continuous.pow (hphi'c.add ((continuous_const.mul (continuous_pow 3)).mul hphic)) 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x => lambdaEig ha i * phiEig ha i x ^ 2) volume (-A) A :=
      (continuous_const.mul (hphic.pow 2)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hnn_int : 0 ≤ ∫ x in (-A)..A, (phiEigDeriv ha i x + a / 2 * x ^ 3 * phiEig ha i x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    linarith
  -- Part 2: ∫_{-B}^B (phi')^2 ≤ lambda + c0 a for all B ≥ 0, then AM-GM
  have hlc_pos : 0 < lambdaEig ha i + c0 a := by linarith [c0_pos ha]
  have hderiv_sq_le : ∀ B : ℝ, 0 ≤ B → ∫ s in (-B)..B, phiEigDeriv ha i s ^ 2 ≤ lambdaEig ha i + c0 a := by
    intro B hB
    have hlim_rhs : Tendsto (fun A : ℝ =>
        (lambdaEig ha i + c0 a) * (∫ s in (-A)..A, phiEig ha i s ^ 2) +
          (phiEig ha i A * phiEigDeriv ha i A - phiEig ha i (-A) * phiEigDeriv ha i (-A)))
        atTop (𝓝 (lambdaEig ha i + c0 a)) := by
      have hphi2 := intervalIntegral_tendsto_integral (phiEig_memLp ha i).integrable_sq
        tendsto_neg_atTop_atBot tendsto_id
      rw [phiEig_norm_sq ha i] at hphi2
      have h1 : Tendsto (fun A : ℝ => (lambdaEig ha i + c0 a) * ∫ s in (-A)..A, phiEig ha i s ^ 2)
          atTop (𝓝 (lambdaEig ha i + c0 a)) := by simpa using hphi2.const_mul (lambdaEig ha i + c0 a)
      have h2 : Tendsto (fun A : ℝ =>
          phiEig ha i A * phiEigDeriv ha i A - phiEig ha i (-A) * phiEigDeriv ha i (-A))
          atTop (𝓝 0) := by simpa using hbd.1.sub (hbd.2.comp tendsto_neg_atTop_atBot)
      simpa using h1.add h2
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [eventually_ge_atTop B] with A hA
    have hAB : 0 ≤ A := hB.trans hA
    have hmono : ∫ s in (-B)..B, phiEigDeriv ha i s ^ 2 ≤ ∫ s in (-A)..A, phiEigDeriv ha i s ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set (hphi'c.pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hderiv_id : ∀ s, HasDerivAt (fun t => phiEig ha i t * phiEigDeriv ha i t)
        (phiEigDeriv ha i s ^ 2 + W0 a s * phiEig ha i s ^ 2 -
          (lambdaEig ha i + c0 a) * phiEig ha i s ^ 2) s := fun s =>
      ((hode.1 s).mul (hode.2 s)).congr_deriv (by unfold W0 Wshift; ring)
    have h1int : IntervalIntegrable (fun s => phiEigDeriv ha i s ^ 2) volume (-A) A :=
      (hphi'c.pow 2).intervalIntegrable _ _
    have h2int : IntervalIntegrable (fun s => W0 a s * phiEig ha i s ^ 2) volume (-A) A :=
      ((continuous_W0 a).mul (hphic.pow 2)).intervalIntegrable _ _
    have h3int : IntervalIntegrable (fun s => (lambdaEig ha i + c0 a) * phiEig ha i s ^ 2)
        volume (-A) A := (continuous_const.mul (hphic.pow 2)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_id s)
      ((h1int.add h2int).sub h3int)
    rw [intervalIntegral.integral_sub (h1int.add h2int) h3int,
      intervalIntegral.integral_add h1int h2int, intervalIntegral.integral_const_mul] at hftc
    have hW_nn : 0 ≤ ∫ s in (-A)..A, W0 a s * phiEig ha i s ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ =>
        mul_nonneg (by linarith [W0_ge_one ha s]) (sq_nonneg _)
    linarith
  refine ⟨hlam_nn, fun x => ?_⟩
  let t : ℝ := Real.sqrt (lambdaEig ha i + c0 a)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlc_pos
  have hphi_sq_le : phiEig ha i x ^ 2 ≤ 2 * t := by
    have hlim : Tendsto (fun B : ℝ => phiEig ha i x ^ 2 - phiEig ha i (-B) ^ 2)
        atTop (𝓝 (phiEig ha i x ^ 2)) := by
      simpa using tendsto_const_nhds.sub ((htend.2.1.comp tendsto_neg_atTop_atBot).pow 2)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (|x| + 1)] with B hB
    have hBx1 : -B ≤ x := by linarith [neg_abs_le x]
    have hBx2 : x ≤ B := by linarith [le_abs_self x]
    have hB_nn : 0 ≤ B := by linarith [abs_nonneg x]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -B) (b := x) (f := fun s => phiEig ha i s ^ 2)
      (f' := fun s => 2 * phiEig ha i s * phiEigDeriv ha i s)
      (fun s _ => ((hode.1 s).pow 2).congr_deriv (by ring))
      (((continuous_const.mul hphic).mul hphi'c).intervalIntegrable _ _)
    rw [← hftc]
    have hamgm : ∀ s ∈ Icc (-B) x,
        2 * phiEig ha i s * phiEigDeriv ha i s ≤
          t * phiEig ha i s ^ 2 + t⁻¹ * phiEigDeriv ha i s ^ 2 := fun s _ => by
      have hsq : 0 ≤ (Real.sqrt t * phiEig ha i s - (Real.sqrt t)⁻¹ * phiEigDeriv ha i s) ^ 2 :=
        sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hexp : (Real.sqrt t * phiEig ha i s - (Real.sqrt t)⁻¹ * phiEigDeriv ha i s) ^ 2 =
          t * phiEig ha i s ^ 2 - 2 * phiEig ha i s * phiEigDeriv ha i s +
            t⁻¹ * phiEigDeriv ha i s ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, inv_pow, hst]
        have hmid : 2 * (Real.sqrt t * phiEig ha i s) * ((Real.sqrt t)⁻¹ * phiEigDeriv ha i s) =
            2 * phiEig ha i s * phiEigDeriv ha i s := by
          field_simp [hst_ne]
        linarith
      linarith
    have hint_am : ∫ s in (-B)..x, 2 * phiEig ha i s * phiEigDeriv ha i s ≤
        ∫ s in (-B)..x, (t * phiEig ha i s ^ 2 + t⁻¹ * phiEigDeriv ha i s ^ 2) :=
      intervalIntegral.integral_mono_on hBx1
        (((continuous_const.mul hphic).mul hphi'c).intervalIntegrable _ _)
        (((continuous_const.mul (hphic.pow 2)).add (continuous_const.mul (hphi'c.pow 2))).intervalIntegrable _ _)
        hamgm
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_am
    have hphi_le1 : ∫ s in (-B)..x, phiEig ha i s ^ 2 ≤ 1 := by
      rw [intervalIntegral.integral_of_le hBx1, ← phiEig_norm_sq ha i]
      exact setIntegral_le_integral (phiEig_memLp ha i).integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)
    have hphi'_le : ∫ s in (-B)..x, phiEigDeriv ha i s ^ 2 ≤ lambdaEig ha i + c0 a := by
      refine le_trans ?_ (hderiv_sq_le B hB_nn)
      rw [intervalIntegral.integral_of_le hBx1, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hphi'c.pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans hBx2⟩)
    have ht_inv_mul : t⁻¹ * (lambdaEig ha i + c0 a) = t := by
      have hsqt : t * t = lambdaEig ha i + c0 a := Real.mul_self_sqrt hlc_pos.le
      rw [← hsqt, inv_mul_cancel_left₀ ht_pos.ne']
    calc ∫ s in (-B)..x, 2 * phiEig ha i s * phiEigDeriv ha i s
        ≤ t * (∫ s in (-B)..x, phiEig ha i s ^ 2) + t⁻¹ * (∫ s in (-B)..x, phiEigDeriv ha i s ^ 2) := hint_am
      _ ≤ t * 1 + t⁻¹ * (lambdaEig ha i + c0 a) := by
          gcongr
      _ = 2 * t := by rw [mul_one, ht_inv_mul]; ring
  have hsq_rhs : (Real.sqrt 2 * (lambdaEig ha i + c0 a) ^ (1 / 4 : ℝ)) ^ 2 = 2 * t := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((lambdaEig ha i + c0 a) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hlc_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hsq : |phiEig ha i x| ^ 2 ≤ (Real.sqrt 2 * (lambdaEig ha i + c0 a) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [sq_abs, hsq_rhs]; exact hphi_sq_le
  exact le_of_sq_le_sq hsq (by positivity)

/-! #### Barrier maximum principle for uniform L∞ bound on ψ_i -/

private lemma isLocalMax_second_deriv_nonpos {q q' q'' : ℝ → ℝ} {a₀ b₀ x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a₀ b₀)
    (hq : ∀ x ∈ Ioo a₀ b₀, HasDerivAt q (q' x) x)
    (hq' : ∀ x ∈ Ioo a₀ b₀, HasDerivAt q' (q'' x) x)
    (hmax : IsLocalMax q x₀) :
    q' x₀ = 0 ∧ q'' x₀ ≤ 0 := by
  have hq'0 : q' x₀ = 0 := hmax.hasDerivAt_eq_zero (hq x₀ hx₀)
  refine ⟨hq'0, ?_⟩
  by_contra hpos
  push Not at hpos
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hq' x₀ hx₀))
  have hpos_slope : ∀ᶠ x in 𝓝[≠] x₀, 0 < (x - x₀)⁻¹ * (q' x - 0) :=
    (hslope.eventually (lt_mem_nhds hpos)).mono fun x hx => by
      simpa [slope_def_field, hq'0, div_eq_inv_mul] using hx
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_slope
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hpos_slope
  have hmax_nhds : ∀ᶠ x in 𝓝 x₀, q x ≤ q x₀ := hmax
  rw [Metric.eventually_nhds_iff] at hmax_nhds
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := hmax_nhds
  let δ : ℝ := min (min δ₁ δ₂) (b₀ - x₀) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < b₀ - x₀ := sub_pos.mpr hx₀.2
    positivity
  have hδ_lt1 : δ < δ₁ := by
    have : min (min δ₁ δ₂) (b₀ - x₀) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [δ]; linarith
  have hδ_lt2 : δ < δ₂ := by
    have : min (min δ₁ δ₂) (b₀ - x₀) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [δ]; linarith
  have hδ_ltb : x₀ + δ < b₀ := by
    have h1 : min (min δ₁ δ₂) (b₀ - x₀) ≤ b₀ - x₀ := min_le_right _ _
    have h2 : 0 < b₀ - x₀ := sub_pos.mpr hx₀.2
    dsimp only [δ]; linarith
  have hsub : Icc x₀ (x₀ + δ) ⊆ Ioo a₀ b₀ := fun x hx =>
    ⟨lt_of_lt_of_le hx₀.1 hx.1, lt_of_le_of_lt hx.2 hδ_ltb⟩
  have hstrict : StrictMonoOn q (Icc x₀ (x₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₀ (x₀ + δ))
      (fun x hx => (hq x (hsub hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hq x (hsub ⟨hx.1.le, hx.2.le⟩)).deriv]
    have hdist : dist x x₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    have hsl := hδ₁_prop hdist (ne_of_gt hx.1)
    rw [sub_zero] at hsl
    exact pos_of_mul_pos_right hsl (inv_nonneg.mpr (sub_pos.mpr hx.1).le)
  have hgt : q x₀ < q (x₀ + δ) :=
    hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hle : q (x₀ + δ) ≤ q x₀ := hδ₂_prop (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt2)
  linarith

private lemma psi_barrier_nonneg {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam)
    {ψ ψ' ψ'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt ψ (ψ' x) x) (h2 : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hode : ∀ x, ψ'' x - a * x ^ 3 * ψ' x + lam * ψ x = 0)
    (hdecay : Tendsto (fun x => Real.exp (-a * x ^ 4 / 8) * ψ x) atTop (𝓝 0)) :
    let R : ℝ := (16 * (lam + c0 a + 1) / a ^ 2) ^ (1 / 6 : ℝ)
    ∀ x : ℝ, R ≤ x → |ψ x| ≤ |ψ R| * Real.exp ((lam + 1) / (a * R ^ 2)) := by
  intro R
  have hc0 := c0_pos ha
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR6 : R ^ 6 = 16 * (lam + c0 a + 1) / a ^ 2 := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, Real.rpow_one]
  let Λ : ℝ := lam + 1
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  let u : ℝ → ℝ := fun x => Real.exp (-Λ / (a * x ^ 2))
  let v : ℝ → ℝ := fun x => Real.exp (a * x ^ 4 / 8)
  have hu_pos : ∀ x, 0 < u x := fun _ => Real.exp_pos _
  have hv_pos : ∀ x, 0 < v x := fun _ => Real.exp_pos _
  have hu_le1 : ∀ x, x ≠ 0 → u x ≤ 1 := fun x _ =>
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hu_ode : ∀ x : ℝ, R ≤ x →
      let u' : ℝ → ℝ := fun t => (2 * Λ / (a * t ^ 3)) * u t
      let u'' : ℝ → ℝ := fun t => (4 * Λ ^ 2 / (a ^ 2 * t ^ 6) - 6 * Λ / (a * t ^ 4)) * u t
      HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x ∧
        u'' x - a * x ^ 3 * u' x + lam * u x < 0 := by
    intro x hx
    have hxpos : 0 < x := hR_pos.trans_le hx
    have hxne : x ≠ 0 := hxpos.ne'
    have hd_arg : HasDerivAt (fun t => -Λ / (a * t ^ 2)) (2 * Λ / (a * x ^ 3)) x := by
      have hden : HasDerivAt (fun t => a * t ^ 2) (2 * a * x) x :=
        ((hasDerivAt_pow 2 x).const_mul a).congr_deriv (by ring)
      have hdiv := (hasDerivAt_const x (-Λ)).div hden (by positivity)
      exact hdiv.congr_deriv (by field_simp [ha.ne', hxne]; ring)
    have hdu : HasDerivAt u ((2 * Λ / (a * x ^ 3)) * u x) x :=
      (hd_arg.exp).congr_deriv (by dsimp [u]; ring)
    have hd_coeff : HasDerivAt (fun t => 2 * Λ / (a * t ^ 3)) (-6 * Λ / (a * x ^ 4)) x := by
      have hden : HasDerivAt (fun t => a * t ^ 3) (3 * a * x ^ 2) x :=
        ((hasDerivAt_pow 3 x).const_mul a).congr_deriv (by ring)
      have hdiv := (hasDerivAt_const x (2 * Λ)).div hden (by positivity)
      exact hdiv.congr_deriv (by field_simp [ha.ne', hxne]; ring)
    have hdu' : HasDerivAt (fun t => (2 * Λ / (a * t ^ 3)) * u t)
        ((4 * Λ ^ 2 / (a ^ 2 * x ^ 6) - 6 * Λ / (a * x ^ 4)) * u x) x :=
      (hd_coeff.mul hdu).congr_deriv (by field_simp [ha.ne', hxne]; ring)
    refine ⟨hdu, hdu', ?_⟩
    have hx6 : 16 * (lam + c0 a + 1) / a ^ 2 ≤ x ^ 6 := by
      rw [← hR6]; exact pow_le_pow_left₀ hR_pos.le hx 6
    have h1 : 4 * Λ ^ 2 / (a ^ 2 * x ^ 6) ≤ Λ := by
      rw [div_le_iff₀ (by positivity)]
      have hax : 16 * (lam + c0 a + 1) ≤ a ^ 2 * x ^ 6 := by
        have := (div_le_iff₀ (sq_pos_of_pos ha)).mp hx6
        linarith
      dsimp [Λ]
      nlinarith
    have h2 : 0 < 6 * Λ / (a * x ^ 4) := by positivity
    have hcalc : (4 * Λ ^ 2 / (a ^ 2 * x ^ 6) - 6 * Λ / (a * x ^ 4)) * u x -
        a * x ^ 3 * ((2 * Λ / (a * x ^ 3)) * u x) + lam * u x =
        (4 * Λ ^ 2 / (a ^ 2 * x ^ 6) - 6 * Λ / (a * x ^ 4) - Λ - 1) * u x := by
      dsimp [Λ]; field_simp [ha.ne', hxne]; ring
    rw [hcalc]
    exact mul_neg_of_neg_of_pos (by linarith) (hu_pos x)
  have hv_ode : ∀ x : ℝ, R ≤ x →
      let v' : ℝ → ℝ := fun t => (a / 2 * t ^ 3) * v t
      let v'' : ℝ → ℝ := fun t => (a ^ 2 / 4 * t ^ 6 + 3 * a / 2 * t ^ 2) * v t
      HasDerivAt v (v' x) x ∧ HasDerivAt v' (v'' x) x ∧
        v'' x - a * x ^ 3 * v' x + lam * v x < 0 := by
    intro x hx
    have hdv : HasDerivAt v ((a / 2 * x ^ 3) * v x) x := by
      have ha1 : HasDerivAt (fun t => a * t ^ 4 / 8) (a / 2 * x ^ 3) x :=
        (((hasDerivAt_pow 4 x).const_mul a).div_const 8).congr_deriv (by ring)
      exact ha1.exp.congr_deriv (by dsimp [v]; ring)
    have hdv' : HasDerivAt (fun t => (a / 2 * t ^ 3) * v t)
        ((a ^ 2 / 4 * x ^ 6 + 3 * a / 2 * x ^ 2) * v x) x := by
      have hc1 : HasDerivAt (fun t => a / 2 * t ^ 3) (3 * a / 2 * x ^ 2) x :=
        ((hasDerivAt_pow 3 x).const_mul (a / 2)).congr_deriv (by ring)
      exact (hc1.mul hdv).congr_deriv (by ring)
    refine ⟨hdv, hdv', ?_⟩
    have hcalc : (a ^ 2 / 4 * x ^ 6 + 3 * a / 2 * x ^ 2) * v x -
        a * x ^ 3 * ((a / 2 * x ^ 3) * v x) + lam * v x =
        (-(V a x) + lam) * v x := by
      unfold V; ring
    rw [hcalc]
    have hx6 : 16 * (lam + c0 a + 1) / a ^ 2 ≤ x ^ 6 := by
      rw [← hR6]; exact pow_le_pow_left₀ hR_pos.le hx 6
    have hax : 16 * (lam + c0 a + 1) ≤ a ^ 2 * x ^ 6 := by
      have := (div_le_iff₀ (sq_pos_of_pos ha)).mp hx6
      linarith
    have hVge : 1 + a ^ 2 / 8 * x ^ 6 ≤ V a x + c0 a := Wshift_ge ha le_rfl x
    exact mul_neg_of_neg_of_pos (by linarith) (hv_pos x)
  -- Core one-sided bound for any solution φ of (L + lam) φ = 0
  have hone_side : ∀ (φ φ' φ'' : ℝ → ℝ),
      (∀ x, HasDerivAt φ (φ' x) x) → (∀ x, HasDerivAt φ' (φ'' x) x) →
      (∀ x, φ'' x - a * x ^ 3 * φ' x + lam * φ x = 0) →
      Tendsto (fun x => Real.exp (-a * x ^ 4 / 8) * φ x) atTop (𝓝 0) →
      ∀ x : ℝ, R ≤ x → φ x ≤ |φ R| * Real.exp ((lam + 1) / (a * R ^ 2)) := by
    intro φ φ' φ'' hφ1 hφ2 hφode hφdec x hx
    have hstep : ∀ ε : ℝ, 0 < ε → φ x ≤ (|φ R| / u R) * (u x + ε * v x) := by
      intro ε hε
      let Wε : ℝ → ℝ := fun t => u t + ε * v t
      let Wε' : ℝ → ℝ := fun t => (2 * Λ / (a * t ^ 3)) * u t + ε * ((a / 2 * t ^ 3) * v t)
      let Wε'' : ℝ → ℝ := fun t =>
        (4 * Λ ^ 2 / (a ^ 2 * t ^ 6) - 6 * Λ / (a * t ^ 4)) * u t +
          ε * ((a ^ 2 / 4 * t ^ 6 + 3 * a / 2 * t ^ 2) * v t)
      have hWε_pos : ∀ t, 0 < Wε t := fun t => by dsimp [Wε]; positivity [hu_pos t, hv_pos t]
      let q : ℝ → ℝ := fun t => φ t / Wε t
      have hq_tend : Tendsto q atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun t => |Real.exp (-a * t ^ 4 / 8) * φ t| / ε)
          (Eventually.of_forall fun t => ?_) ?_
        · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hWε_pos t)]
          have h1 : ε * v t ≤ Wε t := by dsimp [Wε]; linarith [hu_pos t]
          have h2 : |φ t| / Wε t ≤ |φ t| / (ε * v t) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε (hv_pos t)) h1
          refine h2.trans_eq ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          dsimp [v]
          have hexp : Real.exp (-a * t ^ 4 / 8) = (Real.exp (a * t ^ 4 / 8))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hexp]
          field_simp [hε.ne', (Real.exp_pos (a * t ^ 4 / 8)).ne']
        · simpa using hφdec.abs.div_const ε
      have hq_le : q x ≤ max 0 (q R) := by
        by_contra hgt
        push Not at hgt
        have hqx_pos : 0 < q x := lt_of_le_of_lt (le_max_left _ _) hgt
        have hqx_gtR : q R < q x := lt_of_le_of_lt (le_max_right _ _) hgt
        have hxgtR : R < x := lt_of_le_of_ne hx (fun h => by subst h; linarith)
        obtain ⟨B0, hB0⟩ := (hq_tend.eventually (gt_mem_nhds hqx_pos)).exists_forall_of_atTop
        let B : ℝ := max (x + 1) B0
        have hxB : x < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hRB : R < B := hxgtR.trans hxB
        have hqB : q B < q x := hB0 B (le_max_right _ _)
        have hqc : ContinuousOn q (Icc R B) := fun t ht => by
          have ht1 : HasDerivAt Wε (Wε' t) t :=
            (hu_ode t ht.1).1.add ((hv_ode t ht.1).1.const_mul ε)
          exact ((hφ1 t).div ht1 (hWε_pos t).ne').continuousAt.continuousWithinAt
        obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx, hxB.le⟩ hqc
        have hqx₀_ge : q x ≤ q x₀ := hx₀_max ⟨hx, hxB.le⟩
        have hx₀_gtR : R < x₀ := lt_of_le_of_ne hx₀_mem.1 (fun h => by subst h; linarith)
        have hx₀_ltB : x₀ < B := lt_of_le_of_ne hx₀_mem.2 (fun h => by subst h; linarith)
        have hloc_max : IsLocalMax q x₀ :=
          hx₀_max.isLocalMax (Icc_mem_nhds hx₀_gtR hx₀_ltB)
        let q' : ℝ → ℝ := fun t => (φ' t * Wε t - φ t * Wε' t) / Wε t ^ 2
        let q'' : ℝ → ℝ := fun t =>
          ((φ'' t * Wε t - φ t * Wε'' t) * Wε t -
            2 * (φ' t * Wε t - φ t * Wε' t) * Wε' t) / Wε t ^ 3
        have hq1 : ∀ t ∈ Ioo R B, HasDerivAt q (q' t) t := fun t ht => by
          have hW1 : HasDerivAt Wε (Wε' t) t :=
            (hu_ode t ht.1.le).1.add ((hv_ode t ht.1.le).1.const_mul ε)
          exact (hφ1 t).div hW1 (hWε_pos t).ne'
        have hq2 : ∀ t ∈ Ioo R B, HasDerivAt q' (q'' t) t := fun t ht => by
          have hW1 : HasDerivAt Wε (Wε' t) t :=
            (hu_ode t ht.1.le).1.add ((hv_ode t ht.1.le).1.const_mul ε)
          have hW2 : HasDerivAt Wε' (Wε'' t) t :=
            (hu_ode t ht.1.le).2.1.add ((hv_ode t ht.1.le).2.1.const_mul ε)
          have hnum : HasDerivAt (fun t => φ' t * Wε t - φ t * Wε' t)
              (φ'' t * Wε t - φ t * Wε'' t) t :=
            (((hφ2 t).mul hW1).sub ((hφ1 t).mul hW2)).congr_deriv (by ring)
          have hden : HasDerivAt (fun t => Wε t ^ 2) (2 * Wε t * Wε' t) t :=
            (hW1.pow 2).congr_deriv (by ring)
          exact (hnum.div hden (pow_ne_zero 2 (hWε_pos t).ne')).congr_deriv (by
            dsimp only [q'']; field_simp [(hWε_pos t).ne'])
        have hcrit := isLocalMax_second_deriv_nonpos ⟨hx₀_gtR, hx₀_ltB⟩ hq1 hq2 hloc_max
        have hWε_neg : Wε'' x₀ - a * x₀ ^ 3 * Wε' x₀ + lam * Wε x₀ < 0 := by
          have hu_n := (hu_ode x₀ hx₀_gtR.le).2.2
          have hv_n := (hv_ode x₀ hx₀_gtR.le).2.2
          dsimp only [Wε, Wε', Wε'']
          nlinarith
        have hφ'_eq : φ' x₀ = q x₀ * Wε' x₀ := by
          have h0 : φ' x₀ * Wε x₀ - φ x₀ * Wε' x₀ = 0 := by
            have := hcrit.1
            dsimp only [q'] at this
            exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 (hWε_pos x₀).ne')
          dsimp only [q]
          field_simp [(hWε_pos x₀).ne']
          linarith
        have hnum_le : φ'' x₀ * Wε x₀ - φ x₀ * Wε'' x₀ ≤ 0 := by
          have h0 : φ' x₀ * Wε x₀ - φ x₀ * Wε' x₀ = 0 := by
            have := hcrit.1
            dsimp only [q'] at this
            exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 (hWε_pos x₀).ne')
          have hle := hcrit.2
          dsimp only [q''] at hle
          rw [h0, mul_zero, zero_mul, sub_zero, div_nonpos_iff] at hle
          have hpos3 : 0 < Wε x₀ ^ 3 := pow_pos (hWε_pos x₀) 3
          have hmul_le : (φ'' x₀ * Wε x₀ - φ x₀ * Wε'' x₀) * Wε x₀ ≤ 0 := by
            rcases hle with ⟨_, hbad⟩ | ⟨hgood, _⟩
            · linarith
            · exact hgood
          exact nonpos_of_mul_nonpos_left hmul_le (hWε_pos x₀)
        have hφ_eq : φ x₀ = q x₀ * Wε x₀ := by
          dsimp only [q]; field_simp [(hWε_pos x₀).ne']
        have hcontra : φ'' x₀ * Wε x₀ - φ x₀ * Wε'' x₀ =
            -q x₀ * Wε x₀ * (Wε'' x₀ - a * x₀ ^ 3 * Wε' x₀ + lam * Wε x₀) := by
          have hode0 := hφode x₀
          have hφ''_eq : φ'' x₀ = a * x₀ ^ 3 * φ' x₀ - lam * φ x₀ := by linarith
          rw [hφ''_eq, hφ'_eq, hφ_eq]
          ring
        have hpos_rhs : 0 < -q x₀ * Wε x₀ * (Wε'' x₀ - a * x₀ ^ 3 * Wε' x₀ + lam * Wε x₀) := by
          have hqx₀_pos : 0 < q x₀ := hqx_pos.trans_le hqx₀_ge
          have h1 : 0 < q x₀ * Wε x₀ := mul_pos hqx₀_pos (hWε_pos x₀)
          nlinarith
        linarith
      have hqR_le : max 0 (q R) ≤ |φ R| / u R := by
        refine max_le (div_nonneg (abs_nonneg _) (hu_pos R).le) ?_
        dsimp only [q]
        have h1 : φ R / Wε R ≤ |φ R| / Wε R :=
          div_le_div_of_nonneg_right (le_abs_self _) (hWε_pos R).le
        have h2 : |φ R| / Wε R ≤ |φ R| / u R :=
          div_le_div_of_nonneg_left (abs_nonneg _) (hu_pos R)
            (by dsimp [Wε]; linarith [mul_pos hε (hv_pos R)])
        exact h1.trans h2
      have hqx_le := hq_le.trans hqR_le
      exact (div_le_iff₀ (hWε_pos x)).mp hqx_le
    -- Send ε → 0+
    have htend_rhs : Tendsto (fun ε : ℝ => (|φ R| / u R) * (u x + ε * v x))
        (𝓝[>] 0) (𝓝 ((|φ R| / u R) * u x)) := by
      have h1 : Tendsto (fun ε : ℝ => (|φ R| / u R) * (u x + ε * v x))
          (𝓝 0) (𝓝 ((|φ R| / u R) * (u x + 0 * v x))) :=
        (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).const_mul (|φ R| / u R)
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hle_u : φ x ≤ (|φ R| / u R) * u x :=
      ge_of_tendsto htend_rhs (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε)
    have hux : u x ≤ 1 := hu_le1 x (hR_pos.trans_le hx).ne'
    have h1 : (|φ R| / u R) * u x ≤ |φ R| / u R :=
      mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (hu_pos R).le) hux
    refine (hle_u.trans h1).trans_eq ?_
    dsimp only [u, Λ]
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg]
  intro x hx
  rw [abs_le]
  refine ⟨?_, hone_side ψ ψ' ψ'' h1 h2 hode hdecay x hx⟩
  have hneg := hone_side (fun t => -ψ t) (fun t => -ψ' t) (fun t => -ψ'' t)
    (fun t => (h1 t).neg) (fun t => (h2 t).neg)
    (fun t => by linarith [hode t])
    (by
      have := hdecay.neg
      simpa [mul_neg] using this) x hx
  simpa [abs_neg] using neg_le.mp hneg

def Cpsi (a : ℝ) : ℝ := 2 * a ^ (-(1 / 3 : ℝ)) + 1

def psiBound (a lam : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (Cpsi a * (lam + c0 a + 1) ^ (2 / 3 : ℝ))

lemma psiBound_pos {a lam : ℝ} : 0 < psiBound a lam := by
  unfold psiBound; positivity

lemma psiEig_bound {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) (x : ℝ) :
    |psiEig ha i x| ≤ psiBound a (lambdaEig ha i) := by
  have hode := phiEig_ode ha i
  have hlam := (lambdaEig_nonneg_and_phi_bound ha i).1
  have hphi_bd := (lambdaEig_nonneg_and_phi_bound ha i).2
  have htend := phiEig_tendsto_zero ha i
  have hc0 := c0_pos ha
  let lam := lambdaEig ha i
  let R : ℝ := (16 * (lam + c0 a + 1) / a ^ 2) ^ (1 / 6 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  -- ψ satisfies ψ'' - a x^3 ψ' + lam ψ = 0
  let ψ' : ℝ → ℝ := fun t => Real.exp (a * t ^ 4 / 8) * (phiEigDeriv ha i t + a / 2 * t ^ 3 * phiEig ha i t)
  let ψ'' : ℝ → ℝ := fun t => a * t ^ 3 * ψ' t - lam * psiEig ha i t
  have hψ1 : ∀ t, HasDerivAt (psiEig ha i) (ψ' t) t := fun t => by
    have he : HasDerivAt (fun t => Real.exp (a * t ^ 4 / 8))
        (a / 2 * t ^ 3 * Real.exp (a * t ^ 4 / 8)) t := by
      have ha1 : HasDerivAt (fun t => a * t ^ 4 / 8) (a / 2 * t ^ 3) t :=
        (((hasDerivAt_pow 4 t).const_mul a).div_const 8).congr_deriv (by ring)
      exact ha1.exp.congr_deriv (by ring)
    exact (he.mul (hode.1 t)).congr_deriv (by dsimp [ψ']; ring)
  have hψ2 : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t => by
    have he : HasDerivAt (fun t => Real.exp (a * t ^ 4 / 8))
        (a / 2 * t ^ 3 * Real.exp (a * t ^ 4 / 8)) t := by
      have ha1 : HasDerivAt (fun t => a * t ^ 4 / 8) (a / 2 * t ^ 3) t :=
        (((hasDerivAt_pow 4 t).const_mul a).div_const 8).congr_deriv (by ring)
      exact ha1.exp.congr_deriv (by ring)
    have hf : HasDerivAt (fun t => phiEigDeriv ha i t + a / 2 * t ^ 3 * phiEig ha i t)
        ((V a t - lam) * phiEig ha i t + 3 * a / 2 * t ^ 2 * phiEig ha i t +
          a / 2 * t ^ 3 * phiEigDeriv ha i t) t := by
      have h1 := ((hasDerivAt_pow 3 t).const_mul (a / 2)).mul (hode.1 t)
      exact ((hode.2 t).add h1).congr_deriv (by ring)
    exact (he.mul hf).congr_deriv (by dsimp [ψ'', ψ', psiEig, V]; ring)
  have hψode : ∀ t, ψ'' t - a * t ^ 3 * ψ' t + lam * psiEig ha i t = 0 := fun t => by
    dsimp [ψ'']; ring
  have hψdec_top : Tendsto (fun t => Real.exp (-a * t ^ 4 / 8) * psiEig ha i t) atTop (𝓝 0) := by
    refine htend.1.congr fun t => ?_
    unfold psiEig
    rw [← mul_assoc, ← Real.exp_add, show -a * t ^ 4 / 8 + a * t ^ 4 / 8 = 0 by ring,
      Real.exp_zero, one_mul]
  have hψdec_bot : Tendsto (fun t => Real.exp (-a * t ^ 4 / 8) * psiEig ha i (-t)) atTop (𝓝 0) := by
    refine (htend.2.1.comp tendsto_neg_atTop_atBot).congr fun t => ?_
    dsimp [psiEig, Function.comp_def]
    rw [show (-t) ^ 4 = t ^ 4 by ring, ← mul_assoc, ← Real.exp_add,
      show -a * t ^ 4 / 8 + a * t ^ 4 / 8 = 0 by ring, Real.exp_zero, one_mul]
  -- Bound for |y| ≤ R: |ψ(y)| ≤ √2 * (lam + c0 a)^(1/4) * exp(a * R^4 / 8)
  have hmid : ∀ y : ℝ, |y| ≤ R →
      |psiEig ha i y| ≤ Real.sqrt 2 * (lam + c0 a) ^ (1 / 4 : ℝ) * Real.exp (a * R ^ 4 / 8) := by
    intro y hy
    unfold psiEig
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hy4 : y ^ 4 ≤ R ^ 4 := by
      have : |y| ^ 4 = y ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [← this]; exact pow_le_pow_left₀ (abs_nonneg y) hy 4
    have hexp : Real.exp (a * y ^ 4 / 8) ≤ Real.exp (a * R ^ 4 / 8) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (a * y ^ 4 / 8) * |phiEig ha i y|
        ≤ Real.exp (a * R ^ 4 / 8) * (Real.sqrt 2 * (lam + c0 a) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hexp (hphi_bd y) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.sqrt 2 * (lam + c0 a) ^ (1 / 4 : ℝ) * Real.exp (a * R ^ 4 / 8) := by ring
  -- Combine |x| ≤ R, x ≥ R, x ≤ -R into one bound:
  have hcombined : |psiEig ha i x| ≤
      Real.sqrt 2 * (lam + c0 a) ^ (1 / 4 : ℝ) *
        Real.exp (a * R ^ 4 / 8 + (lam + 1) / (a * R ^ 2)) := by
    have hfactor : 1 ≤ Real.exp ((lam + 1) / (a * R ^ 2)) :=
      Real.one_le_exp (by positivity)
    rcases le_or_gt |x| R with hxR | hxR
    · have h1 := hmid x hxR
      rw [Real.exp_add, ← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hfactor |>.trans' h1
    · rcases le_total 0 x with hx0 | hx0
      · have hRx : R ≤ x := by rw [abs_of_nonneg hx0] at hxR; exact hxR.le
        have hbar := psi_barrier_nonneg ha hlam hψ1 hψ2 hψode hψdec_top x hRx
        have hRmid := hmid R (by rw [abs_of_pos hR_pos])
        refine hbar.trans ?_
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hRmid (Real.exp_pos _).le
      · have hRx : R ≤ -x := by rw [abs_of_nonpos hx0] at hxR; exact hxR.le
        have hψ1n : ∀ t, HasDerivAt (fun s => psiEig ha i (-s)) (-ψ' (-t)) t := fun t =>
          ((hψ1 (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        have hψ2n : ∀ t, HasDerivAt (fun s => -ψ' (-s)) (ψ'' (-t)) t := fun t =>
          (((hψ2 (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
        have hψoden : ∀ t, ψ'' (-t) - a * t ^ 3 * (-ψ' (-t)) + lam * psiEig ha i (-t) = 0 := fun t => by
          have := hψode (-t)
          have hpow : (-t) ^ 3 = -(t ^ 3) := by ring
          rw [hpow] at this
          linarith
        have hbar := psi_barrier_nonneg ha hlam hψ1n hψ2n hψoden hψdec_bot (-x) hRx
        rw [neg_neg] at hbar
        have hRmid := hmid (-R) (by rw [abs_neg, abs_of_pos hR_pos])
        refine hbar.trans ?_
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hRmid (Real.exp_pos _).le
  -- Finally simplify exponent to Cpsi a * (lam + c0 a + 1)^(2/3)
  refine hcombined.trans ?_
  set S : ℝ := lam + c0 a + 1
  have hS1 : 1 ≤ S := by dsimp [S]; linarith
  have hSpos : 0 < S := by linarith
  have h1 : (lam + c0 a) ^ (1 / 4 : ℝ) ≤ Real.exp (S ^ (2 / 3 : ℝ)) := by
    have hle1 : (lam + c0 a) ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by dsimp [S]; linarith) (by norm_num)
    have hle2 : S ^ (1 / 4 : ℝ) ≤ S ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    have hle3 : S ^ (2 / 3 : ℝ) ≤ Real.exp (S ^ (2 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (S ^ (2 / 3 : ℝ))]
    exact hle1.trans (hle2.trans hle3)
  have hR4 : R ^ 4 = (16 * S / a ^ 2) ^ (2 / 3 : ℝ) := by
    dsimp [R, S]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hR2 : R ^ 2 = (16 * S / a ^ 2) ^ (1 / 3 : ℝ) := by
    dsimp [R, S]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hterm1 : a * R ^ 4 / 8 ≤ a ^ (-(1 / 3 : ℝ)) * S ^ (2 / 3 : ℝ) := by
    rw [hR4, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hSpos.le,
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
      show (2 : ℕ) * (2 / 3 : ℝ) = 4 / 3 by norm_num]
    have h16 : (16 : ℝ) ^ (2 / 3 : ℝ) ≤ 8 := by
      have hpow : ((16 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (8 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
    have ha_alg : a / a ^ (4 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one a]
      rw [← Real.rpow_sub ha]
      congr 1; norm_num
    calc a * ((16 : ℝ) ^ (2 / 3 : ℝ) * S ^ (2 / 3 : ℝ) / a ^ (4 / 3 : ℝ)) / 8
        = ((16 : ℝ) ^ (2 / 3 : ℝ) / 8) * (a / a ^ (4 / 3 : ℝ)) * S ^ (2 / 3 : ℝ) := by ring
      _ ≤ 1 * a ^ (-(1 / 3 : ℝ)) * S ^ (2 / 3 : ℝ) := by
          rw [ha_alg]
          have h16' : (16 : ℝ) ^ (2 / 3 : ℝ) / 8 ≤ 1 := (div_le_one (by norm_num)).mpr h16
          gcongr
      _ = a ^ (-(1 / 3 : ℝ)) * S ^ (2 / 3 : ℝ) := by rw [one_mul]
  have hterm2 : (lam + 1) / (a * R ^ 2) ≤ a ^ (-(1 / 3 : ℝ)) * S ^ (2 / 3 : ℝ) := by
    rw [hR2, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hSpos.le,
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
      show (2 : ℕ) * (1 / 3 : ℝ) = 2 / 3 by norm_num]
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hS_alg : S / S ^ (1 / 3 : ℝ) = S ^ (2 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one S]
      rw [← Real.rpow_sub hSpos]
      congr 1; norm_num
    have ha_alg2 : a ^ (2 / 3 : ℝ) / a = a ^ (-(1 / 3 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one a]
      rw [← Real.rpow_sub ha]
      congr 1; norm_num
    have h1 : (lam + 1) / (a * ((16 : ℝ) ^ (1 / 3 : ℝ) * S ^ (1 / 3 : ℝ) / a ^ (2 / 3 : ℝ))) ≤
        S / (a * (1 * S ^ (1 / 3 : ℝ) / a ^ (2 / 3 : ℝ))) := by
      refine div_le_div₀ hSpos.le (by dsimp [S]; linarith) (by positivity) ?_
      gcongr
    refine h1.trans_eq ?_
    rw [one_mul, ← ha_alg2, ← hS_alg]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha (2 / 3)).ne', (Real.rpow_pos_of_pos hSpos (1 / 3)).ne']
  unfold psiBound Cpsi
  calc Real.sqrt 2 * (lam + c0 a) ^ (1 / 4 : ℝ) * Real.exp (a * R ^ 4 / 8 + (lam + 1) / (a * R ^ 2))
      ≤ Real.sqrt 2 * Real.exp (S ^ (2 / 3 : ℝ)) *
          Real.exp (2 * a ^ (-(1 / 3 : ℝ)) * S ^ (2 / 3 : ℝ)) := by
        gcongr
        linarith
    _ = Real.sqrt 2 * Real.exp ((2 * a ^ (-(1 / 3 : ℝ)) + 1) * S ^ (2 / 3 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

private lemma rpow_two_thirds_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    u ^ (2 / 3 : ℝ) ≤ η * u + η ^ (-(2 : ℝ)) := by
  by_cases h : u ≤ η ^ (-(3 : ℝ))
  · have h1 : u ^ (2 / 3 : ℝ) ≤ (η ^ (-(3 : ℝ))) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hu h (by norm_num)
    rw [← Real.rpow_mul hη.le, show -(3 : ℝ) * (2 / 3 : ℝ) = -(2 : ℝ) by norm_num] at h1
    linarith [mul_nonneg hη.le hu]
  · push Not at h
    have hu_pos : 0 < u := lt_trans (Real.rpow_pos_of_pos hη _) h
    have h1 : (η ^ (-(3 : ℝ))) ^ (-(1 / 3 : ℝ)) ≥ u ^ (-(1 / 3 : ℝ)) := by
      have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hη _).le h.le (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_mul hη.le, show -(3 : ℝ) * (1 / 3 : ℝ) = -1 by norm_num] at this
      have hinv : u ^ (-(1 / 3 : ℝ)) = (u ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hu_pos.le (1 / 3)
      have hηinv : η ^ (-(1 : ℝ)) = η⁻¹ := Real.rpow_neg_one η
      rw [hηinv] at this
      rw [hinv, ← Real.rpow_mul hη.le, show -(3 : ℝ) * -(1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact (inv_le_comm₀ (Real.rpow_pos_of_pos hu_pos _) hη).mpr this
    have hprod : u ^ (2 / 3 : ℝ) = u * u ^ (-(1 / 3 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos]
      congr 1; norm_num
    rw [hprod]
    have h2 : u * u ^ (-(1 / 3 : ℝ)) ≤ u * η := by
      rw [← Real.rpow_mul hη.le, show -(3 : ℝ) * -(1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact mul_le_mul_of_nonneg_left h1 hu_pos.le
    have h3 : 0 ≤ η ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos hη _).le
    linarith

lemma summable_exp_mul_psiBound_sq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Summable (fun i : EigenIdx a ha =>
      Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) := by
  have hCpos : 0 < Cpsi a := by unfold Cpsi; positivity
  let η : ℝ := t / (4 * Cpsi a)
  have hη : 0 < η := by positivity
  let K : ℝ := 2 * Real.exp (t * (c0 a + 1 / 2) + 2 * Cpsi a * η ^ (-(2 : ℝ))) * (8 / t ^ 2)
  refine ((summable_eigenMu_sq ha).mul_left K).of_nonneg_of_le
    (fun i => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) fun i => ?_
  set S : ℝ := lambdaEig ha i + c0 a + 1
  have hlam := (lambdaEig_nonneg_and_phi_bound ha i).1
  have hS_nn : 0 ≤ S := by dsimp [S]; linarith [c0_pos ha]
  have h1 : 2 * Cpsi a * S ^ (2 / 3 : ℝ) ≤ t / 2 * S + 2 * Cpsi a * η ^ (-(2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (rpow_two_thirds_le hS_nn hη) (by positivity : 0 ≤ 2 * Cpsi a)
    have h2 : 2 * Cpsi a * (η * S) = t / 2 * S := by
      dsimp [η]; field_simp [hCpos.ne']; ring
    linarith
  have hmu_eq : lambdaEig ha i + c0 a = (eigenMu ha i)⁻¹ := by
    unfold lambdaEig; ring
  have h2 : Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 ≤
      2 * Real.exp (t * (c0 a + 1 / 2) + 2 * Cpsi a * η ^ (-(2 : ℝ))) *
        Real.exp (-(t / 2) * (eigenMu ha i)⁻¹) := by
    unfold psiBound
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    push_cast
    have hcombine : Real.exp (-lambdaEig ha i * t) *
        (2 * Real.exp (2 * (Cpsi a * (lambdaEig ha i + c0 a + 1) ^ (2 / 3 : ℝ)))) =
        2 * Real.exp (-lambdaEig ha i * t + 2 * Cpsi a * S ^ (2 / 3 : ℝ)) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [S]; ring
    rw [hcombine, mul_assoc (2 : ℝ) (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hS_eq : S = (eigenMu ha i)⁻¹ + 1 := by dsimp [S]; linarith [hmu_eq]
    rw [hS_eq] at h1 ⊢
    nlinarith [hmu_eq]
  refine h2.trans ?_
  have hexp_le : Real.exp (-(t / 2) * (eigenMu ha i)⁻¹) ≤ (8 / t ^ 2) * eigenMu ha i ^ 2 := by
    set u : ℝ := (t / 2) * (eigenMu ha i)⁻¹
    have hu_pos : 0 < u := mul_pos (half_pos ht) (inv_pos.mpr (eigenMu_pos ha i))
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hu2 : u ^ 2 / 2 ≤ Real.exp u := by linarith
    have hinv : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos u) (by positivity)]
      simpa [div_eq_mul_inv] using hu2
    have heq1 : -(t / 2) * (eigenMu ha i)⁻¹ = -u := by dsimp [u]; ring
    have heq2 : 2 / u ^ 2 = (8 / t ^ 2) * eigenMu ha i ^ 2 := by
      dsimp [u]
      field_simp [ht.ne', (eigenMu_pos ha i).ne']
      ring
    rw [heq1, ← heq2]
    exact hinv
  dsimp only [K]
  have hKnn : 0 ≤ 2 * Real.exp (t * (c0 a + 1 / 2) + 2 * Cpsi a * η ^ (-(2 : ℝ))) := by positivity
  calc 2 * Real.exp (t * (c0 a + 1 / 2) + 2 * Cpsi a * η ^ (-(2 : ℝ))) *
          Real.exp (-(t / 2) * (eigenMu ha i)⁻¹)
      ≤ 2 * Real.exp (t * (c0 a + 1 / 2) + 2 * Cpsi a * η ^ (-(2 : ℝ))) *
          ((8 / t ^ 2) * eigenMu ha i ^ 2) := mul_le_mul_of_nonneg_left hexp_le hKnn
    _ = 2 * Real.exp (t * (c0 a + 1 / 2) + 2 * Cpsi a * η ^ (-(2 : ℝ))) * (8 / t ^ 2) *
          eigenMu ha i ^ 2 := by ring

/-! ### Section 6: Diffusion kernel K and IsDiffusionKernel -/

irreducible_def diffKernel {a : ℝ} (ha : 0 < a) (t x y : ℝ) : ℝ :=
  ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiEig ha i x * psiEig ha i y

irreducible_def kernelSupBound {a : ℝ} (ha : 0 < a) (t : ℝ) : ℝ :=
  ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2

lemma kernelSupBound_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ kernelSupBound ha t := by
  rw [kernelSupBound_def]
  exact tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

lemma diffKernel_term_norm_le {a t : ℝ} (ha : 0 < a) (i : EigenIdx a ha) (x y : ℝ) :
    ‖Real.exp (-lambdaEig ha i * t) * psiEig ha i x * psiEig ha i y‖ ≤
      Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq, ← mul_assoc]
  have hx := psiEig_bound ha i x
  have hy := psiEig_bound ha i y
  have he := (Real.exp_pos (-lambdaEig ha i * t)).le
  have h1 : Real.exp (-lambdaEig ha i * t) * |psiEig ha i x| ≤
      Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) :=
    mul_le_mul_of_nonneg_left hx he
  exact mul_le_mul h1 hy (abs_nonneg _) (mul_nonneg he psiBound_pos.le)

lemma diffKernel_summable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x y : ℝ) :
    Summable (fun i : EigenIdx a ha =>
      Real.exp (-lambdaEig ha i * t) * psiEig ha i x * psiEig ha i y) :=
  (summable_exp_mul_psiBound_sq ha ht).of_norm_bounded (fun i => diffKernel_term_norm_le ha i x y)

lemma diffKernel_continuous {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun xy : ℝ × ℝ => diffKernel ha t xy.1 xy.2) := by
  simp_rw [diffKernel_def]
  refine continuous_tsum (u := fun i : EigenIdx a ha =>
      Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) ?_
    (summable_exp_mul_psiBound_sq ha ht) (fun i xy => diffKernel_term_norm_le ha i xy.1 xy.2)
  intro i
  have hψc : Continuous (psiEig ha i) := by
    unfold psiEig
    exact (Real.continuous_exp.comp (by fun_prop)).mul (phiEig_continuous_and_decay ha i).1
  exact (continuous_const.mul (hψc.comp continuous_fst)).mul (hψc.comp continuous_snd)

lemma diffKernel_continuous_right {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    Continuous (fun y => diffKernel ha t x y) :=
  (diffKernel_continuous ha ht).comp (Continuous.prodMk (continuous_const (y := x)) continuous_id)

lemma diffKernel_continuous_left {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (y : ℝ) :
    Continuous (fun x => diffKernel ha t x y) :=
  (diffKernel_continuous ha ht).comp (Continuous.prodMk continuous_id (continuous_const (y := y)))

lemma diffKernel_bound {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x y : ℝ) :
    |diffKernel ha t x y| ≤ kernelSupBound ha t := by
  rw [diffKernel_def, kernelSupBound_def]
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (diffKernel_summable ha ht x y).norm).trans ?_
  exact Summable.tsum_le_tsum (fun i => diffKernel_term_norm_le ha i x y)
    (diffKernel_summable ha ht x y).norm (summable_exp_mul_psiBound_sq ha ht)

lemma diffKernel_symm {a : ℝ} (ha : 0 < a) (t x y : ℝ) :
    diffKernel ha t x y = diffKernel ha t y x := by
  rw [diffKernel_def, diffKernel_def]
  refine tsum_congr fun i => by ring

lemma diffKernel_integrable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    Integrable (diffKernel ha t x) (OMA.S_mo_299043.speedMeasure a) := by
  have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
  have hc : Continuous (fun y => diffKernel ha t x y) := diffKernel_continuous_right ha ht x
  refine Integrable.of_bound hc.aestronglyMeasurable (kernelSupBound ha t) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact diffKernel_bound ha ht x y

lemma applyKernel_continuous_and_bound {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {u : ℝ → ℝ} (hu : Integrable u (OMA.S_mo_299043.speedMeasure a)) :
    let μ := OMA.S_mo_299043.speedMeasure a
    Continuous (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t u) ∧
      ∀ x : ℝ, |OMA.S_mo_299043.applyKernel μ (diffKernel ha) t u x| ≤
        kernelSupBound ha t * ∫ y : ℝ, |u y| ∂μ := by
  intro μ
  refine ⟨?_, ?_⟩
  · refine continuous_of_dominated
      (fun x => (diffKernel_continuous_right ha ht x).aestronglyMeasurable.mul
        hu.aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (diffKernel_bound ha ht x y) (abs_nonneg _))
      (hu.norm.const_mul (kernelSupBound ha t))
      (Eventually.of_forall fun y => (diffKernel_continuous_left ha ht y).mul continuous_const)
  · intro x
    unfold OMA.S_mo_299043.applyKernel
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    have hint_xy : Integrable (fun y => diffKernel ha t x y * u y) μ := by
      refine (hu.norm.const_mul (kernelSupBound ha t)).mono'
        ((diffKernel_continuous_right ha ht x).aestronglyMeasurable.mul
          hu.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (diffKernel_bound ha ht x y) (abs_nonneg _)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint_xy.norm (hu.abs.const_mul (kernelSupBound ha t)) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (diffKernel_bound ha ht x y) (abs_nonneg _)

lemma psiEig_continuous {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) : Continuous (psiEig ha i) := by
  unfold psiEig
  exact (Real.continuous_exp.comp (by fun_prop)).mul (phiEig_continuous_and_decay ha i).1

lemma psiEig_mul_integrable {a : ℝ} (ha : 0 < a) (i : EigenIdx a ha) {u : ℝ → ℝ}
    (hu : Integrable u (OMA.S_mo_299043.speedMeasure a)) :
    Integrable (fun y => psiEig ha i y * u y) (OMA.S_mo_299043.speedMeasure a) := by
  refine (hu.norm.const_mul (psiBound a (lambdaEig ha i))).mono'
    ((psiEig_continuous ha i).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (psiEig_bound ha i y) (abs_nonneg _)

lemma applyKernel_eq_tsum {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {u : ℝ → ℝ}
    (hu : Integrable u (OMA.S_mo_299043.speedMeasure a)) (x : ℝ) :
    OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t u x =
      ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiEig ha i x *
        (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)) := by
  have : Countable (EigenIdx a ha) := countable_eigenIdx ha
  unfold OMA.S_mo_299043.applyKernel
  have hpoint : ∀ y : ℝ, diffKernel ha t x y * u y =
      ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiEig ha i x * (psiEig ha i y * u y) := by
    intro y
    rw [diffKernel_def]
    rw [← tsum_mul_right]
    refine tsum_congr fun i => by ring
  simp_rw [hpoint]
  have hF_int : ∀ i : EigenIdx a ha, Integrable
      (fun y => Real.exp (-lambdaEig ha i * t) * psiEig ha i x * (psiEig ha i y * u y))
      (OMA.S_mo_299043.speedMeasure a) := fun i =>
    (psiEig_mul_integrable ha i hu).const_mul _
  have hF_sum : Summable (fun i : EigenIdx a ha =>
      ∫ y : ℝ, ‖Real.exp (-lambdaEig ha i * t) * psiEig ha i x * (psiEig ha i y * u y)‖
        ∂(OMA.S_mo_299043.speedMeasure a)) := by
    refine ((summable_exp_mul_psiBound_sq ha ht).mul_right
      (∫ y : ℝ, ‖u y‖ ∂(OMA.S_mo_299043.speedMeasure a))).of_nonneg_of_le
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => ?_
    rw [← integral_const_mul]
    refine integral_mono (hF_int i).norm (hu.norm.const_mul _) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      sq, ← mul_assoc]
    have hx := psiEig_bound ha i x
    have hy := psiEig_bound ha i y
    have he := (Real.exp_pos (-lambdaEig ha i * t)).le
    have h1 : Real.exp (-lambdaEig ha i * t) * |psiEig ha i x| ≤
        Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) :=
      mul_le_mul_of_nonneg_left hx he
    have h2 : Real.exp (-lambdaEig ha i * t) * |psiEig ha i x| * |psiEig ha i y| ≤
        Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) * psiBound a (lambdaEig ha i) :=
      mul_le_mul h1 hy (abs_nonneg _) (mul_nonneg he psiBound_pos.le)
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (u y))
    linarith [show Real.exp (-lambdaEig ha i * t) * |psiEig ha i x| * (|psiEig ha i y| * |u y|) =
      Real.exp (-lambdaEig ha i * t) * |psiEig ha i x| * |psiEig ha i y| * |u y| by ring]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun i => ?_
  rw [integral_const_mul]

lemma integral_psiEig_mul_psiEig {a : ℝ} (ha : 0 < a) (i j : EigenIdx a ha)
    [DecidableEq (EigenIdx a ha)] :
    ∫ y : ℝ, psiEig ha i y * psiEig ha j y ∂(OMA.S_mo_299043.speedMeasure a) =
      if i = j then 1 else 0 := by
  rw [integral_speedMeasure]
  have heq : (fun y : ℝ => weight a y * (psiEig ha i y * psiEig ha j y)) =
      fun y => phiEig ha i y * phiEig ha j y := by
    ext y
    unfold weight psiEig
    have hexp : Real.exp (-a * y ^ 4 / 4) * Real.exp (a * y ^ 4 / 8) * Real.exp (a * y ^ 4 / 8) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show -a * y ^ 4 / 4 + a * y ^ 4 / 8 + a * y ^ 4 / 8 = 0 by ring, Real.exp_zero]
    calc Real.exp (-a * y ^ 4 / 4) * (Real.exp (a * y ^ 4 / 8) * phiEig ha i y *
            (Real.exp (a * y ^ 4 / 8) * phiEig ha j y))
        = (Real.exp (-a * y ^ 4 / 4) * Real.exp (a * y ^ 4 / 8) * Real.exp (a * y ^ 4 / 8)) *
            (phiEig ha i y * phiEig ha j y) := by ring
      _ = phiEig ha i y * phiEig ha j y := by rw [hexp, one_mul]
  rw [heq]
  have hinner : ∫ y : ℝ, phiEig ha i y * phiEig ha j y = ⟪eigenBasis ha i, eigenBasis ha j⟫ := by
    rw [L2R_inner]
    refine integral_congr_ae ?_
    filter_upwards [phiEig_ae_eq ha i, phiEig_ae_eq ha j] with y hyi hyj
    rw [hyi, hyj]
  rw [hinner]
  exact orthonormal_iff_ite.mp (eigenBasis ha).orthonormal i j

lemma diffKernel_chapman_kolmogorov {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    diffKernel ha (s + t) x z =
      ∫ y : ℝ, diffKernel ha s x y * diffKernel ha t y z ∂(OMA.S_mo_299043.speedMeasure a) := by
  classical
  have : Countable (EigenIdx a ha) := countable_eigenIdx ha
  have hu : Integrable (fun y => diffKernel ha t y z) (OMA.S_mo_299043.speedMeasure a) := by
    have heq : (fun y => diffKernel ha t y z) = diffKernel ha t z := funext fun y => diffKernel_symm ha t y z
    rw [heq]
    exact diffKernel_integrable ha ht z
  change diffKernel ha (s + t) x z =
    OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) s
      (fun y => diffKernel ha t y z) x
  rw [applyKernel_eq_tsum ha hs hu x]
  have hinner : ∀ i : EigenIdx a ha,
      ∫ y : ℝ, psiEig ha i y * diffKernel ha t y z ∂(OMA.S_mo_299043.speedMeasure a) =
        Real.exp (-lambdaEig ha i * t) * psiEig ha i z := by
    intro i
    have hpt : ∀ y : ℝ, psiEig ha i y * diffKernel ha t y z =
        ∑' j : EigenIdx a ha, Real.exp (-lambdaEig ha j * t) * psiEig ha j z *
          (psiEig ha i y * psiEig ha j y) := by
      intro y
      rw [diffKernel_def]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => by ring
    simp_rw [hpt]
    have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
    have hterm_bd : ∀ j y,
        ‖Real.exp (-lambdaEig ha j * t) * psiEig ha j z * (psiEig ha i y * psiEig ha j y)‖ ≤
          Real.exp (-lambdaEig ha j * t) * psiBound a (lambdaEig ha j) ^ 2 *
            psiBound a (lambdaEig ha i) := by
      intro j y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq]
      have h1 := psiEig_bound ha j z
      have h2 := psiEig_bound ha i y
      have h3 := psiEig_bound ha j y
      have he := (Real.exp_pos (-lambdaEig ha j * t)).le
      have ha1 : Real.exp (-lambdaEig ha j * t) * |psiEig ha j z| ≤
          Real.exp (-lambdaEig ha j * t) * psiBound a (lambdaEig ha j) :=
        mul_le_mul_of_nonneg_left h1 he
      have ha2 : |psiEig ha i y| * |psiEig ha j y| ≤
          psiBound a (lambdaEig ha i) * psiBound a (lambdaEig ha j) :=
        mul_le_mul h2 h3 (abs_nonneg _) psiBound_pos.le
      have hle := mul_le_mul ha1 ha2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg he psiBound_pos.le)
      refine hle.trans_eq ?_; ring
    have hFi_int : ∀ j : EigenIdx a ha, Integrable
        (fun y => Real.exp (-lambdaEig ha j * t) * psiEig ha j z * (psiEig ha i y * psiEig ha j y))
        (OMA.S_mo_299043.speedMeasure a) := fun j => by
      have hc : Continuous (fun y => Real.exp (-lambdaEig ha j * t) * psiEig ha j z *
          (psiEig ha i y * psiEig ha j y)) :=
        continuous_const.mul ((psiEig_continuous ha i).mul (psiEig_continuous ha j))
      exact Integrable.of_bound hc.aestronglyMeasurable _ (Eventually.of_forall (hterm_bd j))
    have hFi_sum : Summable (fun j : EigenIdx a ha =>
        ∫ y : ℝ, ‖Real.exp (-lambdaEig ha j * t) * psiEig ha j z * (psiEig ha i y * psiEig ha j y)‖
          ∂(OMA.S_mo_299043.speedMeasure a)) := by
      let C : ℝ := psiBound a (lambdaEig ha i) * (OMA.S_mo_299043.speedMeasure a).real Set.univ
      refine ((summable_exp_mul_psiBound_sq ha ht).mul_right C).of_nonneg_of_le
        (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
      have hconst : Integrable (fun _ : ℝ =>
          Real.exp (-lambdaEig ha j * t) * psiBound a (lambdaEig ha j) ^ 2 *
            psiBound a (lambdaEig ha i)) (OMA.S_mo_299043.speedMeasure a) := integrable_const _
      have hle := integral_mono (hFi_int j).norm hconst (hterm_bd j)
      rw [integral_const, smul_eq_mul] at hle
      refine hle.trans_eq ?_
      dsimp only [C]; ring
    rw [← integral_tsum_of_summable_integral_norm hFi_int hFi_sum]
    simp_rw [integral_const_mul, integral_psiEig_mul_psiEig ha i]
    rw [tsum_eq_single i]
    · simp
    · intro j hj
      simp [hj.symm]
  simp_rw [hinner]
  rw [diffKernel_def]
  refine tsum_congr fun i => ?_
  have hexp : Real.exp (-lambdaEig ha i * (s + t)) =
      Real.exp (-lambdaEig ha i * s) * Real.exp (-lambdaEig ha i * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

lemma diffKernel_integral_eq_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, diffKernel ha t x y ∂(OMA.S_mo_299043.speedMeasure a) = 1 := by
  classical
  have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
  let Z : ℝ := ∫ s : ℝ, weight a s
  have hZ : 0 < Z := integral_weight_pos ha
  let cZ : ℝ := (Real.sqrt Z)⁻¹
  have hcZ : 0 < cZ := inv_pos.mpr (Real.sqrt_pos.mpr hZ)
  let phi0 : ℝ → ℝ := fun y => cZ * sqrtWeight a y
  have hphi0_c : Continuous phi0 := continuous_const.mul (continuous_sqrtWeight a)
  have hphi0_mem : MemLp phi0 2 volume := by
    rw [memLp_two_iff_integrable_sq hphi0_c.aestronglyMeasurable]
    have heq : (fun y => phi0 y ^ 2) = fun y => cZ ^ 2 * weight a y := by
      ext y; dsimp [phi0]; rw [mul_pow, sq (sqrtWeight a y), sqrtWeight_sq]
    rw [heq]
    exact (integrable_weight ha).const_mul (cZ ^ 2)
  let phi0L : L2R := hphi0_mem.toLp phi0
  -- Prove T0 phi0L = (c0 a)⁻¹ • phi0L via green_left_inverse
  have hT0_phi0 : T0 a ha phi0L = (c0 a)⁻¹ • phi0L := by
    let phi0' : ℝ → ℝ := fun y => (-a / 2 * y ^ 3) * phi0 y
    let phi0'' : ℝ → ℝ := fun y => V a y * phi0 y
    have hd1 : ∀ y, HasDerivAt phi0 (phi0' y) y := fun y => by
      have ha1 : HasDerivAt (fun s => -a * s ^ 4 / 8) (-a / 2 * y ^ 3) y :=
        (((hasDerivAt_pow 4 y).const_mul (-a)).div_const 8).congr_deriv (by ring)
      exact (ha1.exp.const_mul cZ).congr_deriv (by dsimp [phi0', phi0, sqrtWeight]; ring)
    have hd2 : ∀ y, HasDerivAt phi0' (phi0'' y) y := fun y => by
      have hc1 : HasDerivAt (fun s => -a / 2 * s ^ 3) (-3 * a / 2 * y ^ 2) y :=
        ((hasDerivAt_pow 3 y).const_mul (-a / 2)).congr_deriv (by ring)
      exact (hc1.mul (hd1 y)).congr_deriv (by dsimp [phi0'', phi0', V]; ring)
    have hphi0_tend : Tendsto phi0 atTop (𝓝 0) ∧ Tendsto phi0 atBot (𝓝 0) := by
      have hbound : ∀ y : ℝ, |y| ≥ 1 → |phi0 y| ≤ cZ * (8 / (a * |y|)) := by
        intro y hy
        dsimp [phi0, sqrtWeight]
        rw [abs_mul, abs_of_pos hcZ, abs_of_pos (Real.exp_pos _)]
        have hypos : 0 < |y| := by linarith
        have hy4_eq : |y| ^ 4 = y ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have hy4_pos : 0 < y ^ 4 := by rw [← hy4_eq]; positivity
        have hpos : 0 < a * y ^ 4 / 8 := by positivity
        have hexp : Real.exp (-a * y ^ 4 / 8) ≤ (a * y ^ 4 / 8)⁻¹ := by
          rw [show -a * y ^ 4 / 8 = -(a * y ^ 4 / 8) by ring, Real.exp_neg]
          have h1 : a * y ^ 4 / 8 ≤ Real.exp (a * y ^ 4 / 8) := by
            linarith [Real.add_one_le_exp (a * y ^ 4 / 8)]
          exact inv_anti₀ hpos h1
        have hy4 : |y| ≤ y ^ 4 := by
          rw [← hy4_eq]
          have h1 : |y| ≤ |y| ^ 2 := by nlinarith
          have h2 : |y| ^ 2 ≤ |y| ^ 4 := by nlinarith [sq_nonneg |y|]
          linarith
        have h2 : (a * y ^ 4 / 8)⁻¹ ≤ 8 / (a * |y|) := by
          rw [inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_left (hexp.trans h2) hcZ.le
      refine ⟨squeeze_zero_norm' (a := fun y => cZ * (8 / (a * |y|)))
          (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy => by
            rw [Real.norm_eq_abs]; exact hbound y (by rw [abs_of_nonneg (by linarith)]; exact hy))
          (by simpa using (tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop ha tendsto_abs_atTop_atTop)).const_mul cZ),
        squeeze_zero_norm' (a := fun y => cZ * (8 / (a * |y|)))
          (eventually_le_atBot (-1 : ℝ) |>.mono fun y hy => by
            rw [Real.norm_eq_abs]; exact hbound y (by rw [abs_of_nonpos (by linarith)]; linarith))
          (by simpa using (tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop ha tendsto_abs_atBot_atTop)).const_mul cZ)⟩
    have hphi0'_tend : Tendsto phi0' atTop (𝓝 0) ∧ Tendsto phi0' atBot (𝓝 0) := by
      have hbound : ∀ y : ℝ, |y| ≥ 1 → |phi0' y| ≤ 4 * cZ / |y| := by
        intro y hy
        dsimp [phi0', phi0, sqrtWeight]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hcZ, abs_of_pos (Real.exp_pos _),
          abs_div, abs_neg, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        have hypos : 0 < |y| := by linarith
        have hy4_eq : |y| ^ 4 = y ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have hy4_pos : 0 < y ^ 4 := by rw [← hy4_eq]; positivity
        have hpos : 0 < a * y ^ 4 / 8 := by positivity
        have hexp : Real.exp (-a * y ^ 4 / 8) ≤ 8 / (a * |y| ^ 4) := by
          have h1 : Real.exp (-a * y ^ 4 / 8) ≤ (a * y ^ 4 / 8)⁻¹ := by
            rw [show -a * y ^ 4 / 8 = -(a * y ^ 4 / 8) by ring, Real.exp_neg]
            exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (a * y ^ 4 / 8)])
          refine h1.trans_eq ?_
          rw [hy4_eq, inv_div]
        have h1 : a / 2 * |y| ^ 3 * (cZ * Real.exp (-a * y ^ 4 / 8)) ≤
            a / 2 * |y| ^ 3 * (cZ * (8 / (a * |y| ^ 4))) := by gcongr
        refine h1.trans_eq ?_
        field_simp [ha.ne', hypos.ne']; ring
      refine ⟨squeeze_zero_norm' (a := fun y => 4 * cZ / |y|)
          (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy => by
            rw [Real.norm_eq_abs]; exact hbound y (by rw [abs_of_nonneg (by linarith)]; exact hy))
          (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop),
        squeeze_zero_norm' (a := fun y => 4 * cZ / |y|)
          (eventually_le_atBot (-1 : ℝ) |>.mono fun y hy => by
            rw [Real.norm_eq_abs]; exact hbound y (by rw [abs_of_nonpos (by linarith)]; linarith))
          (tendsto_const_nhds.div_atTop tendsto_abs_atBot_atTop)⟩
    have hvp := vPlus_tendsto_zero (W0 a) (continuous_W0 a) (W0_even a) (W0_ge_one ha)
    have hvm := vMinus_tendsto_zero (W0 a) (continuous_W0 a) (W0_even a) (W0_ge_one ha)
    have htop : Tendsto (fun y => vPlusDeriv (W0 a) (continuous_W0 a) y * phi0 y -
        vPlus (W0 a) (continuous_W0 a) y * phi0' y) atTop (𝓝 0) := by
      simpa using (hvp.2.mul hphi0_tend.1).sub (hvp.1.mul hphi0'_tend.1)
    have hbot : Tendsto (fun y => vMinusDeriv (W0 a) (continuous_W0 a) y * phi0 y -
        vMinus (W0 a) (continuous_W0 a) y * phi0' y) atBot (𝓝 0) := by
      simpa using (hvm.2.mul hphi0_tend.2).sub (hvm.1.mul hphi0'_tend.2)
    apply Lp.ext
    filter_upwards [resolventOp_apply_ae (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha)
        (W0_ge ha) phi0L, Lp.coeFn_smul (c0 a)⁻¹ phi0L, hphi0_mem.coeFn_toLp] with y hy1 hy2 hy3
    unfold T0
    rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, hy3]
    have hcongr : ∫ s : ℝ, G (W0 a) (continuous_W0 a) y s * phi0L s =
        (c0 a)⁻¹ * ∫ s : ℝ, G (W0 a) (continuous_W0 a) y s * (-phi0'' s + W0 a s * phi0 s) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hphi0_mem.coeFn_toLp] with s hs
      rw [hs]
      dsimp only [phi0'', W0, Wshift]
      field_simp [(c0_pos ha).ne']; ring
    rw [hcongr]
    congr 1
    have hGc := continuous_G (W0 a) (continuous_W0 a) (W0_even a) (W0_ge_one ha)
    have hGy : MemLp (G (W0 a) (continuous_W0 a) y) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mpr
        (G_sq_slice_integrable (W0 a) (continuous_W0 a) (W0_even a) (betaA_pos ha) (W0_ge ha) y).1
    have hrhs_mem : MemLp (fun s => -phi0'' s + W0 a s * phi0 s) 2 volume := by
      have heq : (fun s => -phi0'' s + W0 a s * phi0 s) = fun s => c0 a * phi0 s := by
        ext s; dsimp [phi0'', W0, Wshift]; ring
      rw [heq]; exact hphi0_mem.const_mul (c0 a)
    exact green_left_inverse (W0 a) (continuous_W0 a) (W0_even a) (W0_ge_one ha) hd1 hd2
      ((continuous_W0 a).sub continuous_const |>.mul hphi0_c |>.congr fun s => by
        dsimp [phi0'', W0, Wshift]; ring)
      hbot htop (memLp_two_mul_integrable hGy hrhs_mem)
  -- Express ∫ K(t, x, y) dμ(y) in terms of ⟪b i, phi0L⟫
  have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) (OMA.S_mo_299043.speedMeasure a) :=
    integrable_const 1
  have hstep1 := applyKernel_eq_tsum ha ht h1_int x
  unfold OMA.S_mo_299043.applyKernel at hstep1
  simp only [mul_one] at hstep1
  rw [hstep1]
  have hcoeff : ∀ i : EigenIdx a ha,
      ∫ y : ℝ, psiEig ha i y ∂(OMA.S_mo_299043.speedMeasure a) =
        Real.sqrt Z * ⟪eigenBasis ha i, phi0L⟫ := by
    intro i
    rw [integral_speedMeasure, L2R_inner, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [phiEig_ae_eq ha i, hphi0_mem.coeFn_toLp] with y hyi hy0
    rw [← hyi, hy0]
    dsimp only [weight, psiEig, phi0, sqrtWeight, cZ]
    have hexp : Real.exp (-a * y ^ 4 / 4) * Real.exp (a * y ^ 4 / 8) = Real.exp (-a * y ^ 4 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : Real.sqrt Z * (Real.sqrt Z)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hZ).ne'
    calc Real.exp (-a * y ^ 4 / 4) * (Real.exp (a * y ^ 4 / 8) * phiEig ha i y)
        = (Real.exp (-a * y ^ 4 / 4) * Real.exp (a * y ^ 4 / 8)) * phiEig ha i y := by ring
      _ = Real.exp (-a * y ^ 4 / 8) * phiEig ha i y := by rw [hexp]
      _ = (Real.sqrt Z * (Real.sqrt Z)⁻¹) * (Real.exp (-a * y ^ 4 / 8) * phiEig ha i y) := by
          rw [hsq, one_mul]
      _ = Real.sqrt Z * (phiEig ha i y * ((Real.sqrt Z)⁻¹ * Real.exp (-a * y ^ 4 / 8))) := by ring
  have horth : ∀ i : EigenIdx a ha, lambdaEig ha i ≠ 0 → ⟪eigenBasis ha i, phi0L⟫ = 0 := by
    intro i hne
    have hmu_ne : eigenMu ha i ≠ (c0 a)⁻¹ := by
      intro heq
      apply hne
      unfold lambdaEig
      rw [heq, inv_inv, sub_self]
    have h1 : eigenMu ha i * ⟪eigenBasis ha i, phi0L⟫ = (c0 a)⁻¹ * ⟪eigenBasis ha i, phi0L⟫ := by
      calc eigenMu ha i * ⟪eigenBasis ha i, phi0L⟫
          = ⟪eigenMu ha i • eigenBasis ha i, phi0L⟫ := (real_inner_smul_left _ _ _).symm
        _ = ⟪T0 a ha (eigenBasis ha i), phi0L⟫ := by rw [T0_eigenBasis ha i]
        _ = ⟪eigenBasis ha i, T0 a ha phi0L⟫ := T0_isSymmetric ha _ _
        _ = ⟪eigenBasis ha i, (c0 a)⁻¹ • phi0L⟫ := by rw [hT0_phi0]
        _ = (c0 a)⁻¹ * ⟪eigenBasis ha i, phi0L⟫ := real_inner_smul_right _ _ _
    have h2 : (eigenMu ha i - (c0 a)⁻¹) * ⟪eigenBasis ha i, phi0L⟫ = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hmu_ne)
  -- The set of indices with lambdaEig = 0 is finite!
  have hphi0_ne : phi0L ≠ 0 := by
    intro h0
    have hsq : ‖phi0L‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow (by norm_num)]
    rw [L2R_norm_sq] at hsq
    have hint1 : ∫ y : ℝ, phi0L y ^ 2 = 1 := by
      have heq : ∫ y : ℝ, phi0L y ^ 2 = ∫ y : ℝ, cZ ^ 2 * weight a y := by
        refine integral_congr_ae ?_
        filter_upwards [hphi0_mem.coeFn_toLp] with y hy
        rw [hy]; dsimp [phi0]; rw [mul_pow, sq (sqrtWeight a y), sqrtWeight_sq]
      rw [heq, integral_const_mul]
      dsimp [cZ]
      rw [inv_pow, Real.sq_sqrt hZ.le, inv_mul_cancel₀ hZ.ne']
    linarith
  have hne_bot : Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) (c0 a)⁻¹ ≠ ⊥ := by
    intro hbot
    have hmem : phi0L ∈ Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) (c0 a)⁻¹ := by
      rw [Module.End.mem_eigenspace_iff]; exact hT0_phi0
    rw [hbot, Submodule.mem_bot] at hmem
    exact hphi0_ne hmem
  let μ0 : EigenValSet a ha := ⟨(c0 a)⁻¹, hne_bot⟩
  let s0 : Finset (EigenIdx a ha) :=
    Finset.univ.image (fun j : Fin (Module.finrank ℝ (Module.End.eigenspace (T0 a ha : Module.End ℝ L2R) μ0.1)) =>
      (⟨μ0, j⟩ : EigenIdx a ha))
  have hs0_supp : ∀ i : EigenIdx a ha, i ∉ s0 → ⟪eigenBasis ha i, phi0L⟫ = 0 := by
    intro i hi
    refine horth i fun hlam0 => hi ?_
    have hmu : i.1 = μ0 := by
      apply Subtype.ext
      have : (eigenMu ha i)⁻¹ = c0 a := by unfold lambdaEig at hlam0; linarith
      dsimp [μ0, eigenMu] at *
      rw [← this, inv_inv]
    rcases i with ⟨μ, j⟩
    dsimp only at hmu
    subst hmu
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hphi0_sum_L2 : ∑ i ∈ s0, ⟪eigenBasis ha i, phi0L⟫ • eigenBasis ha i = phi0L := by
    have hhas := (eigenBasis ha).hasSum_repr phi0L
    have hfin : HasSum (fun i : EigenIdx a ha => (eigenBasis ha).repr phi0L i • eigenBasis ha i)
        (∑ i ∈ s0, (eigenBasis ha).repr phi0L i • eigenBasis ha i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        rw [(eigenBasis ha).repr_apply_apply, hs0_supp i hi, zero_smul]
    have heq := hfin.unique hhas
    simpa only [HilbertBasis.repr_apply_apply] using heq
  have hphi0_sum_ae : (fun y : ℝ => ∑ i ∈ s0, ⟪eigenBasis ha i, phi0L⟫ * phiEig ha i y) =ᵐ[volume] phi0 := by
    have hsum_ae : ∀ (s : Finset (EigenIdx a ha)) (g : EigenIdx a ha → L2R),
        (∑ i ∈ s, g i : L2R) =ᵐ[volume] fun y => ∑ i ∈ s, g i y := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (Lp.coeFn_zero ℝ 2 volume).mono fun _ hy => hy
      | @insert a₀ s ha₀ ih =>
        rw [Finset.sum_insert ha₀]
        filter_upwards [Lp.coeFn_add (g a₀) (∑ i ∈ s, g i), ih] with y hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha₀]
    have h1 := hsum_ae s0 (fun i => ⟪eigenBasis ha i, phi0L⟫ • eigenBasis ha i)
    rw [hphi0_sum_L2] at h1
    have h2 : ∀ᵐ y ∂volume, ∀ i ∈ (s0 : Set (EigenIdx a ha)),
        (⟪eigenBasis ha i, phi0L⟫ • eigenBasis ha i) y = ⟪eigenBasis ha i, phi0L⟫ * phiEig ha i y := by
      rw [ae_ball_iff s0.countable_toSet]
      intro i _
      filter_upwards [Lp.coeFn_smul ⟪eigenBasis ha i, phi0L⟫ (eigenBasis ha i),
        phiEig_ae_eq ha i] with y hsm hph
      rw [hsm, Pi.smul_apply, smul_eq_mul, hph]
    filter_upwards [h1, h2, hphi0_mem.coeFn_toLp] with y hy1 hy2 hy3
    rw [← hy3, hy1]
    exact Finset.sum_congr rfl fun i hi => (hy2 i hi).symm
  have hcont_lhs : Continuous (fun y : ℝ => ∑ i ∈ s0, ⟪eigenBasis ha i, phi0L⟫ * phiEig ha i y) :=
    continuous_finsetSum s0 fun i _ => continuous_const.mul (phiEig_continuous_and_decay ha i).1
  have hpt_all : (fun y : ℝ => ∑ i ∈ s0, ⟪eigenBasis ha i, phi0L⟫ * phiEig ha i y) = phi0 :=
    hcont_lhs.ae_eq_iff_eq volume hphi0_c |>.mp hphi0_sum_ae
  have hpt_x : ∑ i ∈ s0, ⟪eigenBasis ha i, phi0L⟫ * phiEig ha i x = phi0 x :=
    congrFun hpt_all x
  simp_rw [hcoeff]
  rw [tsum_eq_sum (s := s0) (fun i hi => by rw [hs0_supp i hi, mul_zero, mul_zero])]
  have hs0_lam : ∀ i ∈ s0, lambdaEig ha i = 0 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    unfold lambdaEig eigenMu
    dsimp [μ0]
    rw [inv_inv, sub_self]
  calc ∑ i ∈ s0, Real.exp (-lambdaEig ha i * t) * psiEig ha i x * (Real.sqrt Z * ⟪eigenBasis ha i, phi0L⟫)
      = Real.sqrt Z * Real.exp (a * x ^ 4 / 8) *
          ∑ i ∈ s0, ⟪eigenBasis ha i, phi0L⟫ * phiEig ha i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hs0_lam i hi, neg_zero, zero_mul, Real.exp_zero, one_mul]
        unfold psiEig; ring
    _ = Real.sqrt Z * Real.exp (a * x ^ 4 / 8) * phi0 x := by rw [hpt_x]
    _ = 1 := by
        dsimp only [phi0, sqrtWeight, cZ]
        have hsq : Real.sqrt Z * (Real.sqrt Z)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hZ).ne'
        have hexp : Real.exp (a * x ^ 4 / 8) * Real.exp (-a * x ^ 4 / 8) = 1 := by
          rw [← Real.exp_add, show a * x ^ 4 / 8 + -a * x ^ 4 / 8 = 0 by ring, Real.exp_zero]
        calc Real.sqrt Z * Real.exp (a * x ^ 4 / 8) * ((Real.sqrt Z)⁻¹ * Real.exp (-a * x ^ 4 / 8))
            = (Real.sqrt Z * (Real.sqrt Z)⁻¹) *
                (Real.exp (a * x ^ 4 / 8) * Real.exp (-a * x ^ 4 / 8)) := by ring
          _ = 1 := by rw [hsq, hexp, mul_one]

private lemma tendsto_inv_one_add_div_pow (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun m : ℕ => (1 + c / (m : ℝ))⁻¹ ^ m) atTop (𝓝 (Real.exp (-c))) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hlog : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (1 + c / (m : ℝ))) atTop (𝓝 c) := by
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hseq : Tendsto (fun m : ℕ => c / (m : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_ge_atTop 1 |>.mono fun m hm => by
        have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        exact ne_of_gt (div_pos hc_pos this)⟩
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp := (hsl.comp hseq).const_mul c
    simp only [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def]
    simp only [smul_eq_mul, Real.log_one, sub_zero]
    field_simp [hc_pos.ne', hm_ne]
  have hexp := (Real.continuous_exp.tendsto (-c)).comp hlog.neg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < 1 + c / (m : ℝ) := by positivity
  dsimp only [Function.comp_def]
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, inv_pow]

private lemma diffKernel_bilinear_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {f g : ℝ → ℝ} (hf_c : Continuous f) (hf_cs : HasCompactSupport f) (hf_nn : ∀ y, 0 ≤ f y)
    (hg_c : Continuous g) (hg_cs : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x) :
    0 ≤ ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) *
      (∫ y : ℝ, phiEig ha i y * f y) * (∫ x : ℝ, phiEig ha i x * g x) := by
  have hf_mem : MemLp f 2 volume := hf_c.memLp_of_hasCompactSupport hf_cs
  have hg_mem : MemLp g 2 volume := hg_c.memLp_of_hasCompactSupport hg_cs
  let fL : L2R := hf_mem.toLp f
  let gL : L2R := hg_mem.toLp g
  have hfL_nn : ∀ᵐ y ∂volume, 0 ≤ fL y := by
    filter_upwards [hf_mem.coeFn_toLp] with y hy; rw [hy]; exact hf_nn y
  have hgL_nn : ∀ᵐ x ∂volume, 0 ≤ gL x := by
    filter_upwards [hg_mem.coeFn_toLp] with x hx; rw [hx]; exact hg_nn x
  have hinner_f : ∀ i : EigenIdx a ha, ⟪eigenBasis ha i, fL⟫ = ∫ y : ℝ, phiEig ha i y * f y := by
    intro i; rw [L2R_inner]
    refine integral_congr_ae ?_
    filter_upwards [phiEig_ae_eq ha i, hf_mem.coeFn_toLp] with y hyi hyf
    rw [← hyi, hyf]
  have hinner_g : ∀ i : EigenIdx a ha, ⟪eigenBasis ha i, gL⟫ = ∫ x : ℝ, phiEig ha i x * g x := by
    intro i; rw [L2R_inner]
    refine integral_congr_ae ?_
    filter_upwards [phiEig_ae_eq ha i, hg_mem.coeFn_toLp] with x hxi hxg
    rw [← hxi, hxg]
  let M0 : ℕ := Nat.ceil (c0 a * t) + 1
  have hstep_m : ∀ m : ℕ, M0 ≤ m →
      0 ≤ ∑' i : EigenIdx a ha, (1 + lambdaEig ha i * t / (m : ℝ))⁻¹ ^ m *
        ⟪eigenBasis ha i, fL⟫ * ⟪eigenBasis ha i, gL⟫ := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [M0] at hm; omega)
    let α : ℝ := (m : ℝ) / t
    have hα_ge : c0 a ≤ α := by
      dsimp [α]
      rw [le_div_iff₀ ht]
      have h1 : c0 a * t ≤ (Nat.ceil (c0 a * t) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (c0 a * t) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hα_pos : 0 < α := lt_of_lt_of_le (c0_pos ha) hα_ge
    let Tm : L2R →L[ℝ] L2R := resolventOp (Wshift a α) (continuous_Wshift a α)
      (Wshift_even a α) (betaA_pos ha) (Wshift_ge ha hα_ge)
    let Am : L2R →L[ℝ] L2R := α • Tm
    let Sm : L2R →L[ℝ] L2R := Am ^ m
    have hAm_nn : ∀ v : L2R, (∀ᵐ x ∂volume, 0 ≤ v x) → ∀ᵐ x ∂volume, 0 ≤ Am v x := by
      intro v hv
      filter_upwards [Lp.coeFn_smul α (Tm v),
        resolventOp_nonneg_preserving (Wshift a α) (continuous_Wshift a α)
          (Wshift_even a α) (betaA_pos ha) (Wshift_ge ha hα_ge) hv] with x hx1 hx2
      change 0 ≤ (α • Tm v) x
      rw [hx1, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hα_pos.le hx2
    have hpow_nn : ∀ k : ℕ, ∀ v : L2R, (∀ᵐ x ∂volume, 0 ≤ v x) →
        ∀ᵐ x ∂volume, 0 ≤ (Am ^ k) v x := by
      intro k
      induction k with
      | zero => intro v hv; simpa using hv
      | succ k ih =>
        intro v hv
        rw [pow_succ']
        exact hAm_nn _ (ih v hv)
    have hSm_nonneg : 0 ≤ ⟪Sm fL, gL⟫ := by
      rw [L2R_inner]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpow_nn m fL hfL_nn, hgL_nn] with x hx1 hx2
      exact mul_nonneg hx1 hx2
    have hAm_eig : ∀ (v : L2R) (i : EigenIdx a ha),
        ⟪eigenBasis ha i, Am v⟫ = (1 + lambdaEig ha i * t / (m : ℝ))⁻¹ * ⟪eigenBasis ha i, v⟫ := by
      intro v i
      have hres := resolventOp_resolvent_id (continuous_W0 a) (W0_even a)
        (continuous_Wshift a α) (Wshift_even a α) (betaA_pos ha) (W0_ge ha)
        (Wshift_ge ha hα_ge) (δ := α - c0 a) (fun x => by unfold W0 Wshift; ring) v
      have hinner_res : ⟪eigenBasis ha i, T0 a ha v - (α - c0 a) • T0 a ha (Tm v)⟫ =
          ⟪eigenBasis ha i, Tm v⟫ := congrArg (fun w => ⟪eigenBasis ha i, w⟫) hres
      rw [inner_sub_right, inner_smul_right] at hinner_res
      have hsym1 : ⟪eigenBasis ha i, T0 a ha v⟫ = eigenMu ha i * ⟪eigenBasis ha i, v⟫ := by
        have h := (T0_isSymmetric ha (eigenBasis ha i) v).symm
        change ⟪eigenBasis ha i, T0 a ha v⟫ = ⟪T0 a ha (eigenBasis ha i), v⟫ at h
        rw [h, T0_eigenBasis ha i, real_inner_smul_left]
      have hsym2 : ⟪eigenBasis ha i, T0 a ha (Tm v)⟫ = eigenMu ha i * ⟪eigenBasis ha i, Tm v⟫ := by
        have h := (T0_isSymmetric ha (eigenBasis ha i) (Tm v)).symm
        change ⟪eigenBasis ha i, T0 a ha (Tm v)⟫ = ⟪T0 a ha (eigenBasis ha i), Tm v⟫ at h
        rw [h, T0_eigenBasis ha i, real_inner_smul_left]
      rw [hsym1, hsym2] at hinner_res
      have hlam_nn := (lambdaEig_nonneg_and_phi_bound ha i).1
      have hden : 1 + (α - c0 a) * eigenMu ha i = (lambdaEig ha i + α) * eigenMu ha i := by
        unfold lambdaEig
        field_simp [(eigenMu_pos ha i).ne']; ring
      have hfactor : (lambdaEig ha i + α) * eigenMu ha i * ⟪eigenBasis ha i, Tm v⟫ =
          eigenMu ha i * ⟪eigenBasis ha i, v⟫ := by
        calc (lambdaEig ha i + α) * eigenMu ha i * ⟪eigenBasis ha i, Tm v⟫
            = (1 + (α - c0 a) * eigenMu ha i) * ⟪eigenBasis ha i, Tm v⟫ := by rw [← hden]
          _ = eigenMu ha i * ⟪eigenBasis ha i, v⟫ := by linarith [hinner_res]
      have hTm_eq : ⟪eigenBasis ha i, Tm v⟫ = (lambdaEig ha i + α)⁻¹ * ⟪eigenBasis ha i, v⟫ := by
        have hpos_sum : 0 < lambdaEig ha i + α := by linarith
        have h1 : (lambdaEig ha i + α) * ⟪eigenBasis ha i, Tm v⟫ = ⟪eigenBasis ha i, v⟫ :=
          mul_left_cancel₀ (eigenMu_pos ha i).ne' (by linarith)
        calc ⟪eigenBasis ha i, Tm v⟫
            = (lambdaEig ha i + α)⁻¹ * ((lambdaEig ha i + α) * ⟪eigenBasis ha i, Tm v⟫) :=
              (inv_mul_cancel_left₀ hpos_sum.ne' _).symm
          _ = (lambdaEig ha i + α)⁻¹ * ⟪eigenBasis ha i, v⟫ := by rw [h1]
      change ⟪eigenBasis ha i, α • Tm v⟫ = _
      rw [inner_smul_right, hTm_eq, ← mul_assoc]
      congr 1
      dsimp only [α]
      have hpos_sum : 0 < lambdaEig ha i + (m : ℝ) / t := by linarith
      field_simp [ht.ne', hm_pos.ne', hpos_sum.ne']
      ring
    have hpow_eig : ∀ (k : ℕ) (v : L2R) (i : EigenIdx a ha),
        ⟪eigenBasis ha i, (Am ^ k) v⟫ =
          (1 + lambdaEig ha i * t / (m : ℝ))⁻¹ ^ k * ⟪eigenBasis ha i, v⟫ := by
      intro k
      induction k with
      | zero => intro v i; simp
      | succ k ih =>
        intro v i
        rw [pow_succ']
        change ⟪eigenBasis ha i, Am ((Am ^ k) v)⟫ = _
        rw [hAm_eig, ih, pow_succ', mul_assoc]
    have hparseval := (eigenBasis ha).tsum_inner_mul_inner (Sm fL) gL
    have hrew : ∑' i : EigenIdx a ha, ⟪eigenBasis ha i, Sm fL⟫ * ⟪eigenBasis ha i, gL⟫ =
        ⟪Sm fL, gL⟫ := by
      rw [← hparseval]
      refine tsum_congr fun i => ?_
      rw [real_inner_comm (Sm fL)]
    rw [← hrew] at hSm_nonneg
    refine hSm_nonneg.trans_eq (tsum_congr fun i => ?_)
    rw [hpow_eig m fL i]
  have hdom_sum : Summable (fun i : EigenIdx a ha => |⟪eigenBasis ha i, fL⟫ * ⟪eigenBasis ha i, gL⟫|) := by
    have hf2 : Summable (fun i : EigenIdx a ha => ⟪eigenBasis ha i, fL⟫ ^ 2) :=
      ((eigenBasis ha).summable_inner_mul_inner fL fL).congr fun i => by
        rw [real_inner_comm fL, sq]
    have hg2 : Summable (fun i : EigenIdx a ha => ⟪eigenBasis ha i, gL⟫ ^ 2) :=
      ((eigenBasis ha).summable_inner_mul_inner gL gL).congr fun i => by
        rw [real_inner_comm gL, sq]
    refine ((hf2.add hg2).div_const 2).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|⟪eigenBasis ha i, fL⟫| - |⟪eigenBasis ha i, gL⟫|),
      sq_abs ⟪eigenBasis ha i, fL⟫, sq_abs ⟪eigenBasis ha i, gL⟫]
  have htend : Tendsto (fun m : ℕ =>
      ∑' i : EigenIdx a ha, (1 + lambdaEig ha i * t / (m : ℝ))⁻¹ ^ m *
        ⟪eigenBasis ha i, fL⟫ * ⟪eigenBasis ha i, gL⟫)
      atTop (𝓝 (∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) *
        ⟪eigenBasis ha i, fL⟫ * ⟪eigenBasis ha i, gL⟫)) := by
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun i => ?_) ?_
    · have h1 := tendsto_inv_one_add_div_pow (lambdaEig ha i * t)
        (mul_nonneg (lambdaEig_nonneg_and_phi_bound ha i).1 ht.le)
      rw [show -(lambdaEig ha i * t) = -lambdaEig ha i * t by ring] at h1
      exact (h1.mul_const ⟪eigenBasis ha i, fL⟫).mul_const ⟪eigenBasis ha i, gL⟫
    · filter_upwards [eventually_ge_atTop 1] with m hm i
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      have hlam_nn := (lambdaEig_nonneg_and_phi_bound ha i).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hge1 : 1 ≤ 1 + lambdaEig ha i * t / (m : ℝ) := by
        linarith [show 0 ≤ lambdaEig ha i * t / (m : ℝ) by positivity]
      have hle1 : (1 + lambdaEig ha i * t / (m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      have hpow_le1 : (1 + lambdaEig ha i * t / (m : ℝ))⁻¹ ^ m ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr (by linarith)) hle1
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) m)]
      exact mul_le_of_le_one_left (abs_nonneg _) hpow_le1
  have hge0 := ge_of_tendsto htend (eventually_ge_atTop M0 |>.mono hstep_m)
  simpa only [hinner_f, hinner_g] using hge0

private lemma diffKernel_double_integral_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {u v : ℝ → ℝ} (hu : Integrable u (OMA.S_mo_299043.speedMeasure a))
    (hv : Integrable v (OMA.S_mo_299043.speedMeasure a)) :
    ∫ x : ℝ,
      OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t u x * v x
      ∂(OMA.S_mo_299043.speedMeasure a) =
    ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) *
      (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)) *
      (∫ x : ℝ, psiEig ha i x * v x ∂(OMA.S_mo_299043.speedMeasure a)) := by
  have : Countable (EigenIdx a ha) := countable_eigenIdx ha
  simp_rw [applyKernel_eq_tsum ha ht hu]
  have hpt : ∀ x : ℝ,
      (∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiEig ha i x *
        (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a))) * v x =
      ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) *
        (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * v x) := by
    intro x
    rw [← tsum_mul_right]
    refine tsum_congr fun i => by ring
  simp_rw [hpt]
  have hFi_int : ∀ i : EigenIdx a ha, Integrable
      (fun x => Real.exp (-lambdaEig ha i * t) *
        (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * v x)) (OMA.S_mo_299043.speedMeasure a) := fun i =>
    (psiEig_mul_integrable ha i hv).const_mul _
  have hFi_sum : Summable (fun i : EigenIdx a ha =>
      ∫ x : ℝ, ‖Real.exp (-lambdaEig ha i * t) *
        (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * v x)‖ ∂(OMA.S_mo_299043.speedMeasure a)) := by
    let C : ℝ := (∫ y : ℝ, ‖u y‖ ∂(OMA.S_mo_299043.speedMeasure a)) *
      (∫ x : ℝ, ‖v x‖ ∂(OMA.S_mo_299043.speedMeasure a))
    refine ((summable_exp_mul_psiBound_sq ha ht).mul_right C).of_nonneg_of_le
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => ?_
    have hby : |∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)| ≤
        psiBound a (lambdaEig ha i) * ∫ y : ℝ, ‖u y‖ ∂(OMA.S_mo_299043.speedMeasure a) := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (psiEig_mul_integrable ha i hu).norm (hu.norm.const_mul _) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (psiEig_bound ha i y) (abs_nonneg _)
    have hle_x : ∫ x : ℝ, ‖Real.exp (-lambdaEig ha i * t) *
          (∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)) *
            (psiEig ha i x * v x)‖ ∂(OMA.S_mo_299043.speedMeasure a) ≤
        ∫ x : ℝ, (Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 *
          (∫ y : ℝ, ‖u y‖ ∂(OMA.S_mo_299043.speedMeasure a))) * ‖v x‖
          ∂(OMA.S_mo_299043.speedMeasure a) := by
      refine integral_mono (hFi_int i).norm (hv.norm.const_mul _) fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.norm_eq_abs, sq]
      have hx := psiEig_bound ha i x
      have he := (Real.exp_pos (-lambdaEig ha i * t)).le
      have h1a : Real.exp (-lambdaEig ha i * t) *
          |∫ y : ℝ, psiEig ha i y * u y ∂(OMA.S_mo_299043.speedMeasure a)| ≤
        Real.exp (-lambdaEig ha i * t) *
          (psiBound a (lambdaEig ha i) * ∫ y : ℝ, ‖u y‖ ∂(OMA.S_mo_299043.speedMeasure a)) :=
        mul_le_mul_of_nonneg_left hby he
      have h1b : |psiEig ha i x| * |v x| ≤ psiBound a (lambdaEig ha i) * |v x| :=
        mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      have h1c : 0 ≤ Real.exp (-lambdaEig ha i * t) *
          (psiBound a (lambdaEig ha i) * ∫ y : ℝ, ‖u y‖ ∂(OMA.S_mo_299043.speedMeasure a)) :=
        mul_nonneg he (mul_nonneg psiBound_pos.le (integral_nonneg fun _ => norm_nonneg _))
      have h1 := mul_le_mul h1a h1b (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1c
      refine h1.trans_eq ?_; ring
    rw [integral_const_mul] at hle_x
    refine hle_x.trans_eq ?_
    dsimp only [C]; ring
  rw [← integral_tsum_of_summable_integral_norm hFi_int hFi_sum]
  refine tsum_congr fun i => ?_
  rw [integral_const_mul]

lemma diffKernel_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x₀ y₀ : ℝ) :
    0 ≤ diffKernel ha t x₀ y₀ := by
  have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
  by_contra hneg
  push Not at hneg
  have hopen : IsOpen {p : ℝ × ℝ | diffKernel ha t p.1 p.2 < 0} :=
    isOpen_lt (diffKernel_continuous ha ht) continuous_const
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨δ, hδ, hball⟩ := hopen (x₀, y₀) hneg
  let tent : ℝ → ℝ → ℝ := fun c z => max 0 (δ - |z - c|)
  have htent_c : ∀ c, Continuous (tent c) := fun c => by dsimp [tent]; fun_prop
  have htent_nn : ∀ c z, 0 ≤ tent c z := fun c z => le_max_left _ _
  have htent_cs : ∀ c, HasCompactSupport (tent c) := fun c => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c - δ) (b := c + δ)) ?_
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    have hpos : 0 < δ - |z - c| := by
      by_contra hle; push Not at hle
      exact hz (max_eq_left hle)
    rw [mem_Icc]
    have habs := abs_lt.mp (by linarith : |z - c| < δ)
    constructor <;> linarith
  have hge0 := diffKernel_bilinear_nonneg ha ht
    ((continuous_sqrtWeight a).mul (htent_c y₀)) (htent_cs y₀).mul_left
    (fun y => mul_nonneg (sqrtWeight_pos a y).le (htent_nn y₀ y))
    ((continuous_sqrtWeight a).mul (htent_c x₀)) (htent_cs x₀).mul_left
    (fun x => mul_nonneg (sqrtWeight_pos a x).le (htent_nn x₀ x))
  have hμ_tent_y : Integrable (tent y₀) (OMA.S_mo_299043.speedMeasure a) :=
    (htent_c y₀).integrable_of_hasCompactSupport (htent_cs y₀)
  have hμ_tent_x : Integrable (tent x₀) (OMA.S_mo_299043.speedMeasure a) :=
    (htent_c x₀).integrable_of_hasCompactSupport (htent_cs x₀)
  have hcoeff_eq : ∀ (c : ℝ) (i : EigenIdx a ha),
      ∫ z : ℝ, phiEig ha i z * (sqrtWeight a z * tent c z) =
        ∫ z : ℝ, psiEig ha i z * tent c z ∂(OMA.S_mo_299043.speedMeasure a) := by
    intro c i
    rw [integral_speedMeasure]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [psiEig, weight, sqrtWeight]
    have hexp : Real.exp (-a * z ^ 4 / 4) * Real.exp (a * z ^ 4 / 8) = Real.exp (-a * z ^ 4 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    calc phiEig ha i z * (Real.exp (-a * z ^ 4 / 8) * tent c z)
        = (Real.exp (-a * z ^ 4 / 4) * Real.exp (a * z ^ 4 / 8)) * phiEig ha i z * tent c z := by
            rw [hexp]; ring
      _ = Real.exp (-a * z ^ 4 / 4) * (Real.exp (a * z ^ 4 / 8) * phiEig ha i z * tent c z) := by ring
  have hdouble : 0 ≤ ∫ x : ℝ,
      OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t (tent y₀) x *
        tent x₀ x ∂(OMA.S_mo_299043.speedMeasure a) := by
    rw [diffKernel_double_integral_eq ha ht hμ_tent_y hμ_tent_x]
    refine hge0.trans_eq (tsum_congr fun i => ?_)
    simp only [Pi.mul_apply, hcoeff_eq]
  let h : ℝ → ℝ := fun x =>
    -(OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t (tent y₀) x *
      tent x₀ x)
  have hcont_apply : Continuous (OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a)
      (diffKernel ha) t (tent y₀)) := (applyKernel_continuous_and_bound ha ht hμ_tent_y).1
  have hh_c : Continuous h := (hcont_apply.mul (htent_c x₀)).neg
  have hKneg_of_lt : ∀ x y, |x - x₀| < δ → |y - y₀| < δ → diffKernel ha t x y < 0 := by
    intro x y hx hy
    have hdist : (x, y) ∈ Metric.ball (x₀, y₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rwa [Real.dist_eq], by rwa [Real.dist_eq]⟩
    exact hball hdist
  have hh_nn : ∀ x, 0 ≤ h x := by
    intro x
    dsimp only [h]
    by_cases hx : |x - x₀| < δ
    · rw [neg_mul_eq_neg_mul]
      refine mul_nonneg ?_ (htent_nn x₀ x)
      unfold OMA.S_mo_299043.applyKernel
      rw [← integral_neg]
      refine integral_nonneg fun y => ?_
      change 0 ≤ -(diffKernel ha t x y * tent y₀ y)
      by_cases hy : |y - y₀| < δ
      · have hKneg : diffKernel ha t x y < 0 := hKneg_of_lt x y hx hy
        nlinarith [htent_nn y₀ y]
      · push Not at hy
        have h0 : tent y₀ y = 0 := max_eq_left (by linarith)
        simp [h0]
    · push Not at hx
      have h0 : tent x₀ x = 0 := max_eq_left (by linarith)
      simp [h0]
  have hh_pos0 : 0 < h x₀ := by
    dsimp only [h]
    have htx0 : tent x₀ x₀ = δ := by simp [tent, hδ.le]
    rw [htx0, neg_mul_eq_neg_mul]
    refine mul_pos ?_ hδ
    unfold OMA.S_mo_299043.applyKernel
    rw [← integral_neg, integral_speedMeasure]
    have hcont_y : Continuous (fun y : ℝ => weight a y * -(diffKernel ha t x₀ y * tent y₀ y)) :=
      (continuous_weight a).mul (((diffKernel_continuous_right ha ht x₀).mul (htent_c y₀)).neg)
    have hint_y : Integrable (fun y : ℝ => weight a y * -(diffKernel ha t x₀ y * tent y₀ y)) volume := by
      rw [← integrable_speedMeasure_iff]
      refine (hμ_tent_y.norm.const_mul (kernelSupBound ha t)).mono'
        (((diffKernel_continuous_right ha ht x₀).mul (htent_c y₀)).neg).aestronglyMeasurable ?_
      filter_upwards with y
      rw [norm_neg, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (diffKernel_bound ha ht x₀ y) (abs_nonneg _)
    refine integral_pos_of_integrable_nonneg_nonzero (x := y₀) hcont_y hint_y (fun y => ?_) ?_
    · refine mul_nonneg (weight_pos a y).le ?_
      by_cases hy : |y - y₀| < δ
      · have hKneg : diffKernel ha t x₀ y < 0 := hKneg_of_lt x₀ y (by simpa using hδ) hy
        nlinarith [htent_nn y₀ y]
      · push Not at hy
        have h0 : tent y₀ y = 0 := max_eq_left (by linarith)
        simp [h0]
    · have hty0 : tent y₀ y₀ = δ := by simp [tent, hδ.le]
      have hpos : 0 < weight a y₀ * -(diffKernel ha t x₀ y₀ * tent y₀ y₀) := by
        rw [hty0]
        exact mul_pos (weight_pos a y₀) (by nlinarith)
      exact ne_of_gt hpos
  have hh_int : Integrable (fun x => weight a x * h x) volume := by
    rw [← integrable_speedMeasure_iff]
    exact hh_c.integrable_of_hasCompactSupport ((htent_cs x₀).mul_left.neg)
  have hint_pos : 0 < ∫ x : ℝ, h x ∂(OMA.S_mo_299043.speedMeasure a) := by
    rw [integral_speedMeasure]
    exact integral_pos_of_integrable_nonneg_nonzero ((continuous_weight a).mul hh_c) hh_int
      (fun x => mul_nonneg (weight_pos a x).le (hh_nn x))
      (ne_of_gt (mul_pos (weight_pos a x₀) hh_pos0))
  have hint_neg : ∫ x : ℝ, h x ∂(OMA.S_mo_299043.speedMeasure a) =
      -(∫ x : ℝ, OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t
        (tent y₀) x * tent x₀ x ∂(OMA.S_mo_299043.speedMeasure a)) := integral_neg _
  linarith

private lemma diffKernel_generator_ibp {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (i : EigenIdx a ha) :
    ∫ x : ℝ, (deriv (deriv φ) x - a * x ^ 3 * deriv φ x) * psiEig ha i x
      ∂(OMA.S_mo_299043.speedMeasure a) =
    -lambdaEig ha i * ∫ x : ℝ, φ x * psiEig ha i x ∂(OMA.S_mo_299043.speedMeasure a) := by
  have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
  let φ' : ℝ → ℝ := deriv φ
  let φ'' : ℝ → ℝ := deriv φ'
  let Lφ : ℝ → ℝ := fun x => φ'' x - a * x ^ 3 * φ' x
  have hφ_c : Continuous φ := hφ_sm.continuous
  have hφ'sm : ContDiff ℝ ∞ φ' := hφ_sm.deriv' (n := ∞)
  have hφ'_c : Continuous φ' := hφ'sm.continuous
  have hφ''_c : Continuous φ'' := (hφ'sm.deriv' (n := ∞)).continuous
  have hφ1 : ∀ x, HasDerivAt φ (φ' x) x := fun x =>
    (hφ_sm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφ2 : ∀ x, HasDerivAt φ' (φ'' x) x := fun x =>
    (hφ'sm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφ'_cs : HasCompactSupport φ' := hφ_cs.deriv
  have hφ''_cs : HasCompactSupport φ'' := hφ'_cs.deriv
  have hLφ_c : Continuous Lφ := hφ''_c.sub ((continuous_const.mul (continuous_pow 3)).mul hφ'_c)
  have hLφ_cs : HasCompactSupport Lφ := hφ''_cs.sub (hφ'_cs.mul_left)
  change ∫ x : ℝ, Lφ x * psiEig ha i x ∂(OMA.S_mo_299043.speedMeasure a) = _
  rw [integral_speedMeasure, integral_speedMeasure, ← integral_const_mul]
  have hode := phiEig_ode ha i
  let ψ' : ℝ → ℝ := fun x =>
    Real.exp (a * x ^ 4 / 8) * (phiEigDeriv ha i x + a / 2 * x ^ 3 * phiEig ha i x)
  have hψ1 : ∀ x, HasDerivAt (psiEig ha i) (ψ' x) x := fun x => by
    have he : HasDerivAt (fun s => Real.exp (a * s ^ 4 / 8))
        (a / 2 * x ^ 3 * Real.exp (a * x ^ 4 / 8)) x := by
      have ha1 : HasDerivAt (fun s => a * s ^ 4 / 8) (a / 2 * x ^ 3) x :=
        (((hasDerivAt_pow 4 x).const_mul a).div_const 8).congr_deriv (by ring)
      exact ha1.exp.congr_deriv (by ring)
    exact (he.mul (hode.1 x)).congr_deriv (by dsimp [ψ']; ring)
  have hψ2 : ∀ x, HasDerivAt ψ' (a * x ^ 3 * ψ' x - lambdaEig ha i * psiEig ha i x) x := fun x => by
    have he : HasDerivAt (fun s => Real.exp (a * s ^ 4 / 8))
        (a / 2 * x ^ 3 * Real.exp (a * x ^ 4 / 8)) x := by
      have ha1 : HasDerivAt (fun s => a * s ^ 4 / 8) (a / 2 * x ^ 3) x :=
        (((hasDerivAt_pow 4 x).const_mul a).div_const 8).congr_deriv (by ring)
      exact ha1.exp.congr_deriv (by ring)
    have hf : HasDerivAt (fun s => phiEigDeriv ha i s + a / 2 * s ^ 3 * phiEig ha i s)
        ((V a x - lambdaEig ha i) * phiEig ha i x + 3 * a / 2 * x ^ 2 * phiEig ha i x +
          a / 2 * x ^ 3 * phiEigDeriv ha i x) x := by
      have h1 := ((hasDerivAt_pow 3 x).const_mul (a / 2)).mul (hode.1 x)
      exact ((hode.2 x).add h1).congr_deriv (by ring)
    exact (he.mul hf).congr_deriv (by dsimp [ψ', psiEig, V]; ring)
  have hw_deriv : ∀ x, HasDerivAt (weight a) (-a * x ^ 3 * weight a x) x := fun x => by
    have ha1 : HasDerivAt (fun s => -a * s ^ 4 / 4) (-a * x ^ 3) x :=
      (((hasDerivAt_pow 4 x).const_mul (-a)).div_const 4).congr_deriv (by ring)
    exact ha1.exp.congr_deriv (by unfold weight; ring)
  let F : ℝ → ℝ := fun x => weight a x * (φ' x * psiEig ha i x - φ x * ψ' x)
  have hF_deriv : ∀ x, HasDerivAt F
      (weight a x * (Lφ x * psiEig ha i x) -
        (-lambdaEig ha i * (weight a x * (φ x * psiEig ha i x)))) x := fun x => by
    have hinner : HasDerivAt (fun s => φ' s * psiEig ha i s - φ s * ψ' s)
        (φ'' x * psiEig ha i x - φ x * (a * x ^ 3 * ψ' x - lambdaEig ha i * psiEig ha i x)) x :=
      (((hφ2 x).mul (hψ1 x)).sub ((hφ1 x).mul (hψ2 x))).congr_deriv (by ring)
    exact ((hw_deriv x).mul hinner).congr_deriv (by dsimp [Lφ]; ring)
  obtain ⟨R, hR⟩ := (hφ_cs.union (hφ'_cs.union hLφ_cs)).isBounded.subset_closedBall (0 : ℝ)
  let R₁ : ℝ := max R 0 + 1
  have hvan : ∀ x, R₁ ≤ |x| → φ x = 0 ∧ φ' x = 0 ∧ Lφ x = 0 := by
    intro x hx
    have hnot : ∀ f : ℝ → ℝ, tsupport f ⊆ Metric.closedBall 0 R → f x = 0 := by
      intro f hf
      by_contra hne
      have hmem := hf (subset_tsupport f hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      dsimp [R₁] at hx; linarith [le_max_left R 0]
    exact ⟨hnot φ (fun y hy => hR (Or.inl hy)),
      hnot φ' (fun y hy => hR (Or.inr (Or.inl hy))),
      hnot Lφ (fun y hy => hR (Or.inr (Or.inr hy)))⟩
  have hdiff_zero : ∫ x : ℝ, (weight a x * (Lφ x * psiEig ha i x) -
      (-lambdaEig ha i * (weight a x * (φ x * psiEig ha i x)))) = 0 := by
    have hsupp_zero : ∀ x, x ∉ Ioc (-R₁) R₁ →
        weight a x * (Lφ x * psiEig ha i x) -
          (-lambdaEig ha i * (weight a x * (φ x * psiEig ha i x))) = 0 := by
      intro x hx
      have hge : R₁ ≤ |x| := by
        by_contra hlt; push Not at hlt
        have h1 := abs_lt.mp hlt
        exact hx ⟨h1.1, h1.2.le⟩
      have hv := hvan x hge
      simp [hv.1, hv.2.2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero,
      ← intervalIntegral.integral_of_le (by dsimp [R₁]; linarith [le_max_right R 0])]
    have hcont_d : Continuous (fun x => weight a x * (Lφ x * psiEig ha i x) -
        (-lambdaEig ha i * (weight a x * (φ x * psiEig ha i x)))) :=
      ((continuous_weight a).mul (hLφ_c.mul (psiEig_continuous ha i))).sub
        (continuous_const.mul ((continuous_weight a).mul (hφ_c.mul (psiEig_continuous ha i))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      (hcont_d.intervalIntegrable (-R₁) R₁)]
    have h1 := hvan R₁ (by rw [abs_of_pos (by dsimp [R₁]; linarith [le_max_right R 0])])
    have h2 := hvan (-R₁) (by rw [abs_neg, abs_of_pos (by dsimp [R₁]; linarith [le_max_right R 0])])
    simp [F, h1.1, h1.2.1, h2.1, h2.2.1]
  have hint1 : Integrable (fun x => weight a x * (Lφ x * psiEig ha i x)) volume := by
    rw [← integrable_speedMeasure_iff]
    exact (hLφ_c.mul (psiEig_continuous ha i)).integrable_of_hasCompactSupport hLφ_cs.mul_right
  have hint2 : Integrable (fun x => -lambdaEig ha i * (weight a x * (φ x * psiEig ha i x))) volume := by
    have h0 : Integrable (fun x => weight a x * (φ x * psiEig ha i x)) volume := by
      rw [← integrable_speedMeasure_iff]
      exact (hφ_c.mul (psiEig_continuous ha i)).integrable_of_hasCompactSupport hφ_cs.mul_right
    exact h0.const_mul _
  rw [integral_sub hint1 hint2] at hdiff_zero
  linarith

private lemma diffKernel_apply_psiEig_inner {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ_int : Integrable φ (OMA.S_mo_299043.speedMeasure a)) (i : EigenIdx a ha) :
    ∫ x : ℝ, psiEig ha i x *
        OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t φ x
      ∂(OMA.S_mo_299043.speedMeasure a) =
    Real.exp (-lambdaEig ha i * t) *
      ∫ y : ℝ, φ y * psiEig ha i y ∂(OMA.S_mo_299043.speedMeasure a) := by
  classical
  have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
  have : Countable (EigenIdx a ha) := countable_eigenIdx ha
  simp_rw [applyKernel_eq_tsum ha ht hφ_int]
  have hpt : ∀ x : ℝ,
      psiEig ha i x * (∑' j : EigenIdx a ha, Real.exp (-lambdaEig ha j * t) * psiEig ha j x *
        (∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a))) =
      ∑' j : EigenIdx a ha, Real.exp (-lambdaEig ha j * t) *
        (∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * psiEig ha j x) := by
    intro x; rw [← tsum_mul_left]; refine tsum_congr fun j => by ring
  simp_rw [hpt]
  have hFj_int : ∀ j : EigenIdx a ha, Integrable
      (fun x => Real.exp (-lambdaEig ha j * t) *
        (∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * psiEig ha j x)) (OMA.S_mo_299043.speedMeasure a) := fun j => by
    have hc : Continuous (fun x => Real.exp (-lambdaEig ha j * t) *
        (∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * psiEig ha j x)) :=
      continuous_const.mul ((psiEig_continuous ha i).mul (psiEig_continuous ha j))
    refine Integrable.of_bound hc.aestronglyMeasurable
      (|Real.exp (-lambdaEig ha j * t) *
        ∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)| *
        (psiBound a (lambdaEig ha i) * psiBound a (lambdaEig ha j))) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul (psiEig ha i x)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (psiEig_bound ha i x) (psiEig_bound ha j x) (abs_nonneg _) psiBound_pos.le)
      (abs_nonneg _)
  have hFj_sum : Summable (fun j : EigenIdx a ha =>
      ∫ x : ℝ, ‖Real.exp (-lambdaEig ha j * t) *
        (∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)) *
          (psiEig ha i x * psiEig ha j x)‖ ∂(OMA.S_mo_299043.speedMeasure a)) := by
    let C : ℝ := psiBound a (lambdaEig ha i) *
      (∫ y : ℝ, ‖φ y‖ ∂(OMA.S_mo_299043.speedMeasure a)) *
      (OMA.S_mo_299043.speedMeasure a).real Set.univ
    refine ((summable_exp_mul_psiBound_sq ha ht).mul_right C).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    have hby : |∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)| ≤
        psiBound a (lambdaEig ha j) * ∫ y : ℝ, ‖φ y‖ ∂(OMA.S_mo_299043.speedMeasure a) := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (psiEig_mul_integrable ha j hφ_int).norm (hφ_int.norm.const_mul _) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (psiEig_bound ha j y) (abs_nonneg _)
    have hconst : Integrable (fun _ : ℝ =>
        Real.exp (-lambdaEig ha j * t) * psiBound a (lambdaEig ha j) ^ 2 *
          psiBound a (lambdaEig ha i) * (∫ y : ℝ, ‖φ y‖ ∂(OMA.S_mo_299043.speedMeasure a)))
        (OMA.S_mo_299043.speedMeasure a) := integrable_const _
    have hle := integral_mono (hFj_int j).norm hconst fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq]
      have he := (Real.exp_pos (-lambdaEig ha j * t)).le
      have h1a : Real.exp (-lambdaEig ha j * t) *
          |∫ y : ℝ, psiEig ha j y * φ y ∂(OMA.S_mo_299043.speedMeasure a)| ≤
        Real.exp (-lambdaEig ha j * t) *
          (psiBound a (lambdaEig ha j) * ∫ y : ℝ, ‖φ y‖ ∂(OMA.S_mo_299043.speedMeasure a)) :=
        mul_le_mul_of_nonneg_left hby he
      have h1b : |psiEig ha i x| * |psiEig ha j x| ≤
          psiBound a (lambdaEig ha i) * psiBound a (lambdaEig ha j) :=
        mul_le_mul (psiEig_bound ha i x) (psiEig_bound ha j x) (abs_nonneg _) psiBound_pos.le
      have h1c : 0 ≤ Real.exp (-lambdaEig ha j * t) *
          (psiBound a (lambdaEig ha j) * ∫ y : ℝ, ‖φ y‖ ∂(OMA.S_mo_299043.speedMeasure a)) :=
        mul_nonneg he (mul_nonneg psiBound_pos.le (integral_nonneg fun _ => norm_nonneg _))
      have hle' := mul_le_mul h1a h1b (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1c
      refine hle'.trans_eq ?_; ring
    rw [integral_const, smul_eq_mul] at hle
    refine hle.trans_eq ?_
    dsimp only [C]; ring
  rw [← integral_tsum_of_summable_integral_norm hFj_int hFj_sum]
  simp_rw [integral_const_mul, integral_psiEig_mul_psiEig ha i]
  rw [tsum_eq_single i]
  · simp only [↓reduceIte, mul_one]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  · intro j hj; simp [hj.symm]

lemma diffKernel_generator {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    Tendsto
      (fun t : ℝ => lpNorm
        (fun x => (OMA.S_mo_299043.applyKernel (OMA.S_mo_299043.speedMeasure a) (diffKernel ha) t φ x - φ x) / t -
          (deriv (deriv φ) x - a * x ^ 3 * deriv φ x)) 2 (OMA.S_mo_299043.speedMeasure a))
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
  have : IsFiniteMeasure (OMA.S_mo_299043.speedMeasure a) := isFiniteMeasure_speedMeasure ha
  have : Countable (EigenIdx a ha) := countable_eigenIdx ha
  let μ := OMA.S_mo_299043.speedMeasure a
  let φ' : ℝ → ℝ := deriv φ
  let φ'' : ℝ → ℝ := deriv φ'
  let Lφ : ℝ → ℝ := fun x => φ'' x - a * x ^ 3 * φ' x
  have hφ_c : Continuous φ := hφ_sm.continuous
  have hφ'sm : ContDiff ℝ ∞ φ' := hφ_sm.deriv' (n := ∞)
  have hφ'_c : Continuous φ' := hφ'sm.continuous
  have hφ''_c : Continuous φ'' := (hφ'sm.deriv' (n := ∞)).continuous
  have hφ'_cs : HasCompactSupport φ' := hφ_cs.deriv
  have hφ''_cs : HasCompactSupport φ'' := hφ'_cs.deriv
  have hLφ_c : Continuous Lφ := hφ''_c.sub ((continuous_const.mul (continuous_pow 3)).mul hφ'_c)
  have hLφ_cs : HasCompactSupport Lφ := hφ''_cs.sub (hφ'_cs.mul_left)
  have hφ_int : Integrable φ μ := hφ_c.integrable_of_hasCompactSupport hφ_cs
  have hibp : ∀ i : EigenIdx a ha,
      ∫ x : ℝ, Lφ x * psiEig ha i x ∂μ = -lambdaEig ha i * ∫ x : ℝ, φ x * psiEig ha i x ∂μ :=
    fun i => diffKernel_generator_ibp ha φ hφ_sm hφ_cs i
  have hLφ_mem : MemLp (fun x => sqrtWeight a x * Lφ x) 2 volume :=
    ((continuous_sqrtWeight a).mul hLφ_c).memLp_of_hasCompactSupport hLφ_cs.mul_left
  let LφL : L2R := hLφ_mem.toLp (fun x => sqrtWeight a x * Lφ x)
  have hLφ_inner : ∀ i : EigenIdx a ha,
      ⟪eigenBasis ha i, LφL⟫ = -lambdaEig ha i * ∫ y : ℝ, φ y * psiEig ha i y ∂μ := by
    intro i
    rw [← hibp i, L2R_inner, integral_speedMeasure]
    refine integral_congr_ae ?_
    filter_upwards [phiEig_ae_eq ha i, hLφ_mem.coeFn_toLp] with x hxi hxL
    rw [← hxi, hxL]
    unfold weight sqrtWeight psiEig
    have hexp : Real.exp (-a * x ^ 4 / 4) * Real.exp (a * x ^ 4 / 8) = Real.exp (-a * x ^ 4 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    calc phiEig ha i x * (Real.exp (-a * x ^ 4 / 8) * Lφ x)
        = (Real.exp (-a * x ^ 4 / 4) * Real.exp (a * x ^ 4 / 8)) * (Lφ x * phiEig ha i x) := by
            rw [hexp]; ring
      _ = Real.exp (-a * x ^ 4 / 4) * (Lφ x * (Real.exp (a * x ^ 4 / 8) * phiEig ha i x)) := by ring
  let err : ℝ → ℝ → ℝ := fun t x =>
    (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x - φ x) / t - Lφ x
  have herr_sq_eq : ∀ t : ℝ, 0 < t →
      lpNorm (err t) 2 μ ^ 2 =
        ∑' i : EigenIdx a ha,
          ((Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i) ^ 2 *
            (∫ y : ℝ, φ y * psiEig ha i y ∂μ) ^ 2 := by
    intro t ht
    have hcb := applyKernel_continuous_and_bound ha ht hφ_int
    have happly_c : Continuous (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ) := hcb.1
    have happly_bd : ∀ x, |OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x| ≤
        kernelSupBound ha t * ∫ y : ℝ, |φ y| ∂μ := hcb.2
    have herr_c : Continuous (err t) := ((happly_c.sub hφ_c).div_const t).sub hLφ_c
    obtain ⟨Bφ, hBφ⟩ := hφ_cs.exists_bound_of_continuous hφ_c
    simp_rw [Real.norm_eq_abs] at hBφ
    obtain ⟨BL, hBL⟩ := hLφ_cs.exists_bound_of_continuous hLφ_c
    simp_rw [Real.norm_eq_abs] at hBL
    let Berr : ℝ := (kernelSupBound ha t * (∫ y : ℝ, |φ y| ∂μ) + Bφ) / t + BL
    have herr_bd : ∀ x, |err t x| ≤ Berr := by
      intro x
      dsimp only [err, Berr]
      have h1 := abs_sub (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x) (φ x)
      have h2 := abs_sub ((OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x - φ x) / t) (Lφ x)
      rw [abs_div, abs_of_pos ht] at h2
      have h3 : |OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x - φ x| / t ≤
          (kernelSupBound ha t * (∫ y : ℝ, |φ y| ∂μ) + Bφ) / t :=
        div_le_div_of_nonneg_right (h1.trans (add_le_add (happly_bd x) (hBφ x))) ht.le
      linarith [hBL x]
    have herr_memL2 : MemLp (fun x => sqrtWeight a x * err t x) 2 volume := by
      have hsc : Continuous (fun x => sqrtWeight a x * err t x) := (continuous_sqrtWeight a).mul herr_c
      rw [memLp_two_iff_integrable_sq hsc.aestronglyMeasurable]
      refine ((integrable_weight ha).const_mul (Berr ^ 2)).mono'
        (hsc.pow 2).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq (sqrtWeight a x), sqrtWeight_sq,
        mul_comm (Berr ^ 2)]
      have hsq : err t x ^ 2 ≤ Berr ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr_bd x) 2
      exact mul_le_mul_of_nonneg_left hsq (weight_pos a x).le
    let eL : L2R := herr_memL2.toLp (fun x => sqrtWeight a x * err t x)
    have hlp_eq : lpNorm (err t) 2 μ ^ 2 = ‖eL‖ ^ 2 := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) herr_c.aestronglyMeasurable,
        L2R_norm_sq]
      simp only [ENNReal.toReal_ofNat]
      have hnn : 0 ≤ ∫ x : ℝ, ‖err t x‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ => by positivity
      rw [← Real.rpow_natCast ((∫ x : ℝ, ‖err t x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) 2,
        ← Real.rpow_mul hnn, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
        integral_speedMeasure]
      refine integral_congr_ae ?_
      filter_upwards [herr_memL2.coeFn_toLp] with x hx
      rw [hx, mul_pow, Real.norm_eq_abs, Real.rpow_two, sq_abs, sq (sqrtWeight a x), sqrtWeight_sq]
    rw [hlp_eq, ← real_inner_self_eq_norm_sq]
    have hparseval := (eigenBasis ha).tsum_inner_mul_inner eL eL
    have hrew : ⟪eL, eL⟫ = ∑' i : EigenIdx a ha, ⟪eigenBasis ha i, eL⟫ ^ 2 := by
      rw [← hparseval]
      refine tsum_congr fun i => ?_
      rw [real_inner_comm eL, sq]
    rw [hrew]
    refine tsum_congr fun i => ?_
    have hcoef_i : ⟪eigenBasis ha i, eL⟫ =
        ((Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i) *
          ∫ y : ℝ, φ y * psiEig ha i y ∂μ := by
      rw [L2R_inner]
      have h1 : ∫ x : ℝ, eigenBasis ha i x * eL x = ∫ x : ℝ, psiEig ha i x * err t x ∂μ := by
        rw [integral_speedMeasure]
        refine integral_congr_ae ?_
        filter_upwards [phiEig_ae_eq ha i, herr_memL2.coeFn_toLp] with x hxi hxe
        rw [← hxi, hxe]
        unfold weight sqrtWeight psiEig
        have hexp : Real.exp (-a * x ^ 4 / 4) * Real.exp (a * x ^ 4 / 8) = Real.exp (-a * x ^ 4 / 8) := by
          rw [← Real.exp_add]; congr 1; ring
        calc phiEig ha i x * (Real.exp (-a * x ^ 4 / 8) * err t x)
            = (Real.exp (-a * x ^ 4 / 4) * Real.exp (a * x ^ 4 / 8)) * (phiEig ha i x * err t x) := by
                rw [hexp]; ring
          _ = Real.exp (-a * x ^ 4 / 4) * (Real.exp (a * x ^ 4 / 8) * phiEig ha i x * err t x) := by ring
      rw [h1]
      have happly_inner := diffKernel_apply_psiEig_inner ha ht hφ_int i
      have hInt_app : Integrable (fun x => psiEig ha i x *
          OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x) μ := by
        refine Integrable.of_bound ((psiEig_continuous ha i).mul happly_c).aestronglyMeasurable
          (psiBound a (lambdaEig ha i) * (kernelSupBound ha t * ∫ y : ℝ, |φ y| ∂μ)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (psiEig_bound ha i x) (happly_bd x) (abs_nonneg _) psiBound_pos.le
      have hInt_phi : Integrable (fun x => psiEig ha i x * φ x) μ :=
        psiEig_mul_integrable ha i hφ_int
      have hInt_Lphi : Integrable (fun x => psiEig ha i x * Lφ x) μ :=
        psiEig_mul_integrable ha i (hLφ_c.integrable_of_hasCompactSupport hLφ_cs)
      have hsplit : ∫ x : ℝ, psiEig ha i x * err t x ∂μ =
          ((∫ x : ℝ, psiEig ha i x * OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x ∂μ) -
            (∫ x : ℝ, psiEig ha i x * φ x ∂μ)) / t - (∫ x : ℝ, psiEig ha i x * Lφ x ∂μ) := by
        have hrew_err : (fun x => psiEig ha i x * err t x) =
            fun x => (psiEig ha i x * OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x -
              psiEig ha i x * φ x) / t - psiEig ha i x * Lφ x := by
          ext x; dsimp [err]; ring
        have hsub_int : Integrable (fun x =>
            psiEig ha i x * OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x -
              psiEig ha i x * φ x) μ := hInt_app.sub hInt_phi
        have hdiv_int : Integrable (fun x =>
            (psiEig ha i x * OMA.S_mo_299043.applyKernel μ (diffKernel ha) t φ x -
              psiEig ha i x * φ x) / t) μ := hsub_int.div_const t
        rw [hrew_err, integral_sub hdiv_int hInt_Lphi, integral_div, integral_sub hInt_app hInt_phi]
      rw [hsplit, happly_inner]
      have hcomm1 : ∫ x : ℝ, psiEig ha i x * φ x ∂μ = ∫ y : ℝ, φ y * psiEig ha i y ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      have hcomm2 : ∫ x : ℝ, psiEig ha i x * Lφ x ∂μ = ∫ x : ℝ, Lφ x * psiEig ha i x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      rw [hcomm1, hcomm2, hibp i]
      ring
    rw [hcoef_i, mul_pow]
  have hsum_dom : Summable (fun i : EigenIdx a ha =>
      lambdaEig ha i ^ 2 * (∫ y : ℝ, φ y * psiEig ha i y ∂μ) ^ 2) := by
    have hL2 : Summable (fun i : EigenIdx a ha => ⟪eigenBasis ha i, LφL⟫ ^ 2) :=
      ((eigenBasis ha).summable_inner_mul_inner LφL LφL).congr fun i => by
        rw [real_inner_comm LφL, sq]
    refine hL2.congr fun i => ?_
    rw [hLφ_inner i, mul_pow, neg_sq]
  have htend_sq : Tendsto (fun t : ℝ => lpNorm (err t) 2 μ ^ 2) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ =>
        ∑' i : EigenIdx a ha,
          ((Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i) ^ 2 *
            (∫ y : ℝ, φ y * psiEig ha i y ∂μ) ^ 2)
        (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (∑' _ : EigenIdx a ha, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hsum_dom (fun i => ?_) ?_
      · have hd : HasDerivAt (fun t : ℝ => Real.exp (-lambdaEig ha i * t)) (-lambdaEig ha i) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => -lambdaEig ha i * t) (-lambdaEig ha i) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lambdaEig ha i)
          simpa using h1.exp
        have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
          (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
        have hlim1 : Tendsto (fun t : ℝ => (Real.exp (-lambdaEig ha i * t) - 1) / t)
            (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (-lambdaEig ha i)) := by
          refine hsl.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
          simp [smul_eq_mul, div_eq_inv_mul]
        have hlim2 : Tendsto (fun t : ℝ => (Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i)
            (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
          simpa using hlim1.add (tendsto_const_nhds (x := lambdaEig ha i))
        simpa using (hlim2.pow 2).mul_const ((∫ y : ℝ, φ y * psiEig ha i y ∂μ) ^ 2)
      · filter_upwards [self_mem_nhdsWithin] with t ht i
        have ht_pos : 0 < t := ht
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hlam_nn := (lambdaEig_nonneg_and_phi_bound ha i).1
        have h1 : 1 - lambdaEig ha i * t ≤ Real.exp (-lambdaEig ha i * t) := by
          linarith [Real.add_one_le_exp (-lambdaEig ha i * t)]
        have h2 : Real.exp (-lambdaEig ha i * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have h3 : 0 ≤ (Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i := by
          have : -lambdaEig ha i ≤ (Real.exp (-lambdaEig ha i * t) - 1) / t := by
            rw [le_div_iff₀ ht_pos]; linarith
          linarith
        have h4 : (Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i ≤ lambdaEig ha i := by
          have : (Real.exp (-lambdaEig ha i * t) - 1) / t ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le
          linarith
        have hsq : ((Real.exp (-lambdaEig ha i * t) - 1) / t + lambdaEig ha i) ^ 2 ≤
            lambdaEig ha i ^ 2 := pow_le_pow_left₀ h3 h4 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    simp only [tsum_zero] at ht0
    exact ht0.congr' (eventually_nhdsWithin_of_forall fun t ht => (herr_sq_eq t ht).symm)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  dsimp only [Function.comp_def]
  exact Real.sqrt_sq lpNorm_nonneg

lemma diffKernel_isDiffusionKernel {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_299043.IsDiffusionKernel a (diffKernel ha) := by
  refine ⟨fun t ht => ⟨diffKernel_continuous ha ht,
      fun x y => ⟨diffKernel_nonneg ha ht x y, diffKernel_symm ha t x y⟩,
      fun x => ⟨diffKernel_integrable ha ht x, diffKernel_integral_eq_one ha ht x⟩⟩,
    fun s t hs ht x z => diffKernel_chapman_kolmogorov ha hs ht x z,
    fun φ hφ_sm hφ_cs => diffKernel_generator ha φ hφ_sm hφ_cs⟩

/-! ### Section 7: Boundedness and sequential compactness on every Lᵖ (1 ≤ p ≤ ∞) -/

private lemma rpow_le_max_one {Z θ : ℝ} (hZ : 0 < Z) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Z ^ θ ≤ max 1 Z := by
  rcases le_total Z 1 with h | h
  · exact (Real.rpow_le_one hZ.le h hθ0).trans (le_max_left 1 Z)
  · have := Real.rpow_le_rpow_of_exponent_le h hθ1
    rw [Real.rpow_one] at this
    exact this.trans (le_max_right 1 Z)

lemma integrable_and_l1_le_of_memLp {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℝ → ℝ} (hu : MemLp u p (OMA.S_mo_299043.speedMeasure a)) :
    Integrable u (OMA.S_mo_299043.speedMeasure a) ∧
      ∫ y : ℝ, |u y| ∂(OMA.S_mo_299043.speedMeasure a) ≤
        lpNorm u p (OMA.S_mo_299043.speedMeasure a) *
          max 1 ((OMA.S_mo_299043.speedMeasure a).real Set.univ) := by
  let μ := OMA.S_mo_299043.speedMeasure a
  have : IsFiniteMeasure μ := isFiniteMeasure_speedMeasure ha
  have hu1 : MemLp u 1 μ := hu.mono_exponent hp
  have hint : Integrable u μ := memLp_one_iff_integrable.mp hu1
  refine ⟨hint, ?_⟩
  change ∫ y : ℝ, |u y| ∂μ ≤ lpNorm u p μ * max 1 (μ.real Set.univ)
  have hl1 : ∫ y : ℝ, |u y| ∂μ = lpNorm u 1 μ := by
    rw [lpNorm_one_eq_integral_norm hu.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs]
    rfl
  rw [hl1, ← toReal_eLpNorm hu.aestronglyMeasurable, ← toReal_eLpNorm hu.aestronglyMeasurable]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hp hu.aestronglyMeasurable
  have hθ0 : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    by_cases hpt : p = ⊤
    · simp [hpt]
    · have hp1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hpt hp
      have hle : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by linarith)
      simp only [ENNReal.toReal_one, div_one]
      linarith
  have hθ1 : 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal ≤ 1 := by
    simp only [ENNReal.toReal_one, div_one]
    have : 0 ≤ 1 / p.toReal := by positivity
    linarith
  have hrhs_ne : eLpNorm u p μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hu.eLpNorm_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hθ0 (measure_ne_top μ Set.univ)).ne
  have htoR := ENNReal.toReal_mono hrhs_ne hcomp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoR
  refine htoR.trans ?_
  have hZpos : 0 < μ.real Set.univ := speedMeasure_univ_pos ha
  exact mul_le_mul_of_nonneg_left (rpow_le_max_one hZpos hθ0 hθ1) ENNReal.toReal_nonneg

lemma memLp_and_lpNorm_le_of_bound {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 ≤ δ) (hgb : ∀ x, |g x| ≤ δ) :
    MemLp g p (OMA.S_mo_299043.speedMeasure a) ∧
      lpNorm g p (OMA.S_mo_299043.speedMeasure a) ≤
        δ * max 1 ((OMA.S_mo_299043.speedMeasure a).real Set.univ) := by
  let μ := OMA.S_mo_299043.speedMeasure a
  have : IsFiniteMeasure μ := isFiniteMeasure_speedMeasure ha
  have hmem : MemLp g p μ := MemLp.of_bound hg.aestronglyMeasurable δ
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgb x)
  refine ⟨hmem, ?_⟩
  change lpNorm g p μ ≤ δ * max 1 (μ.real Set.univ)
  rw [← toReal_eLpNorm (hg.aestronglyMeasurable (μ := μ))]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := p) (q := ⊤) le_top
    (hg.aestronglyMeasurable (μ := μ))
  have htop_le : eLpNorm g ⊤ μ ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hgb x)
  have hθ0 : 0 ≤ 1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_top, div_zero, sub_zero]; positivity
  have hθ1 : 1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal ≤ 1 := by
    simp only [ENNReal.toReal_top, div_zero, sub_zero]
    by_cases hpt : p = ⊤
    · simp [hpt]
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
      exact div_le_one_of_le₀ hp1 (by linarith)
  have hle_enn : eLpNorm g p μ ≤
      ENNReal.ofReal δ * μ Set.univ ^ (1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal) :=
    hcomp.trans (mul_le_mul_left htop_le _)
  have hrhs_ne : ENNReal.ofReal δ * μ Set.univ ^ (1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hθ0 (measure_ne_top μ Set.univ)).ne
  have htoR := ENNReal.toReal_mono hrhs_ne hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ, ← ENNReal.toReal_rpow] at htoR
  refine htoR.trans ?_
  have hZpos : 0 < μ.real Set.univ := speedMeasure_univ_pos ha
  exact mul_le_mul_of_nonneg_left (rpow_le_max_one hZpos hθ0 hθ1) hδ

lemma diffKernel_memLp_and_compact {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    let μ := OMA.S_mo_299043.speedMeasure a
    (∀ u, MemLp u p μ → MemLp (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t u) p μ) ∧
      ∀ f : ℕ → ℝ → ℝ, (∀ n, MemLp (f n) p μ) →
        (∃ B : ℝ, ∀ n, lpNorm (f n) p μ ≤ B) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
            lpNorm (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t (f (σ i)) -
              OMA.S_mo_299043.applyKernel μ (diffKernel ha) t (f (σ j))) p μ < ε := by
  intro μ
  have : IsFiniteMeasure μ := isFiniteMeasure_speedMeasure ha
  have : Countable (EigenIdx a ha) := countable_eigenIdx ha
  refine ⟨fun u hu => ?_, fun f hf ⟨B, hB⟩ => ?_⟩
  · have hu1 := (integrable_and_l1_le_of_memLp ha hp hu).1
    have hcb := applyKernel_continuous_and_bound ha ht hu1
    exact (memLp_and_lpNorm_le_of_bound ha hp hcb.1
      (mul_nonneg (kernelSupBound_nonneg ha t) (integral_nonneg fun _ => abs_nonneg _)) hcb.2).1
  · let Zmax : ℝ := max 1 (μ.real Set.univ)
    have hZmax : 1 ≤ Zmax := le_max_left _ _
    have hZmax_pos : 0 < Zmax := by linarith
    let B1 : ℝ := max B 0 * Zmax
    have hB1_nn : 0 ≤ B1 := mul_nonneg (le_max_right _ _) hZmax_pos.le
    have hf_int : ∀ n, Integrable (f n) μ := fun n =>
      (integrable_and_l1_le_of_memLp ha hp (hf n)).1
    have hf_l1 : ∀ n, ∫ y : ℝ, |f n y| ∂μ ≤ B1 := fun n => by
      have h1 := (integrable_and_l1_le_of_memLp ha hp (hf n)).2
      have h2 : lpNorm (f n) p μ ≤ max B 0 := (hB n).trans (le_max_left _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hZmax_pos.le)
    let coeff : ℕ → EigenIdx a ha → ℝ := fun n i => ∫ y : ℝ, psiEig ha i y * f n y ∂μ
    have hcoeff_bd : ∀ n i, |coeff n i| ≤ psiBound a (lambdaEig ha i) * B1 := by
      intro n i
      dsimp only [coeff]
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ y : ℝ, psiEig ha i y * f n y ∂μ‖ ≤
          ∫ y : ℝ, psiBound a (lambdaEig ha i) * |f n y| ∂μ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono (psiEig_mul_integrable ha i (hf_int n)).norm
          ((hf_int n).abs.const_mul _) fun y => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (psiEig_bound ha i y) (abs_nonneg _)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hf_l1 n) psiBound_pos.le)
    let X := Π i : EigenIdx a ha, Icc (-(psiBound a (lambdaEig ha i) * B1))
      (psiBound a (lambdaEig ha i) * B1)
    let seq : ℕ → X := fun n i =>
      ⟨coeff n i, abs_le.mp (hcoeff_bd n i)⟩
    have : CompactSpace X := Pi.compactSpace
    have : FirstCountableTopology X := inferInstance
    obtain ⟨lim, σ, hσ_mono, hσ_tend⟩ := CompactSpace.tendsto_subseq seq
    have hcoord_tend : ∀ i : EigenIdx a ha, Tendsto (fun k => coeff (σ k) i) atTop (𝓝 (lim i).1) := by
      intro i
      have h1 := (continuous_apply i).tendsto lim |>.comp hσ_tend
      exact continuous_subtype_val.continuousAt.tendsto.comp h1
    refine ⟨σ, hσ_mono, fun ε hε => ?_⟩
    let δ : ℝ := ε / (2 * Zmax)
    have hδ : 0 < δ := by positivity
    have hsum := summable_exp_mul_psiBound_sq ha ht
    have hhas := hsum.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨S, hS⟩ := hhas (δ / (4 * (B1 + 1))) (by positivity)
    have htail_lt : ∑' i : EigenIdx a ha,
        (if i ∈ S then (0 : ℝ) else Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) <
        δ / (4 * (B1 + 1)) := by
      have hS_dist := hS S le_rfl
      rw [Real.dist_eq] at hS_dist
      have hsplit : (∑ i ∈ S, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) +
          (∑' i : EigenIdx a ha,
            if i ∈ S then (0 : ℝ)
            else Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) =
          ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 := by
        have hsum_in : Summable (fun i : EigenIdx a ha =>
            if i ∈ S then Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 else 0) :=
          summable_of_ne_finset_zero (s := S) fun i hi => by simp [hi]
        have hsum_out : Summable (fun i : EigenIdx a ha =>
            if i ∈ S then (0 : ℝ) else Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) := by
          refine hsum.of_nonneg_of_le (fun i => by split_ifs <;> positivity) fun i => by
            split_ifs
            · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
            · exact le_rfl
        have hsum_in_eq : ∑' i : EigenIdx a ha,
            (if i ∈ S then Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 else 0) =
            ∑ i ∈ S, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 := by
          rw [tsum_eq_sum (s := S) (fun i hi => by simp [hi])]
          exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [← hsum_in_eq, ← hsum_in.tsum_add hsum_out]
        refine tsum_congr fun i => by split_ifs <;> ring
      have hnn : 0 ≤ ∑' i : EigenIdx a ha,
          if i ∈ S then (0 : ℝ) else Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 :=
        tsum_nonneg fun i => by split_ifs <;> positivity
      have habs : |(∑ i ∈ S, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) -
          ∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2| =
          ∑' i : EigenIdx a ha,
            if i ∈ S then (0 : ℝ) else Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2 := by
        rw [show (∑ i ∈ S, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) -
            (∑' i : EigenIdx a ha, Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) =
            -(∑' i : EigenIdx a ha,
              if i ∈ S then (0 : ℝ) else Real.exp (-lambdaEig ha i * t) * psiBound a (lambdaEig ha i) ^ 2) by
              linarith, abs_neg, abs_of_nonneg hnn]
      rwa [habs] at hS_dist
    have hN_each : ∀ k : EigenIdx a ha, ∃ Nk : ℕ, ∀ i j, Nk ≤ i → Nk ≤ j →
        Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
          |coeff (σ i) k - coeff (σ j) k| < δ / (2 * ((S.card : ℝ) + 1)) := by
      intro k
      have hcauchy := (hcoord_tend k).cauchySeq
      rw [Metric.cauchySeq_iff] at hcauchy
      let wk : ℝ := Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k)
      have hwk_pos : 0 < wk := mul_pos (Real.exp_pos _) psiBound_pos
      obtain ⟨Nk, hNk⟩ := hcauchy (δ / (2 * ((S.card : ℝ) + 1) * wk)) (by positivity)
      refine ⟨Nk, fun i j hi hj => ?_⟩
      have hd := hNk i hi j hj
      rw [Real.dist_eq] at hd
      have h1 : wk * |coeff (σ i) k - coeff (σ j) k| <
          wk * (δ / (2 * ((S.card : ℝ) + 1) * wk)) := mul_lt_mul_of_pos_left hd hwk_pos
      refine h1.trans_eq ?_
      field_simp [hwk_pos.ne']
    choose Nk hNk using hN_each
    refine ⟨S.sup Nk, fun i j hi hj => ?_⟩
    have hdiff_c : Continuous (OMA.S_mo_299043.applyKernel μ (diffKernel ha) t (f (σ i)) -
        OMA.S_mo_299043.applyKernel μ (diffKernel ha) t (f (σ j))) :=
      (applyKernel_continuous_and_bound ha ht (hf_int (σ i))).1.sub
        (applyKernel_continuous_and_bound ha ht (hf_int (σ j))).1
    have hpt_bound : ∀ x : ℝ,
        |(OMA.S_mo_299043.applyKernel μ (diffKernel ha) t (f (σ i)) -
          OMA.S_mo_299043.applyKernel μ (diffKernel ha) t (f (σ j))) x| ≤ δ := by
      intro x
      rw [Pi.sub_apply]
      dsimp only [μ]
      rw [applyKernel_eq_tsum ha ht (hf_int (σ i)) x,
        applyKernel_eq_tsum ha ht (hf_int (σ j)) x]
      have hsum_coeff : ∀ m : ℕ, Summable (fun k : EigenIdx a ha =>
          Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff m k) := by
        intro m
        refine (hsum.mul_right B1).of_norm_bounded fun k => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq]
        have hx := psiEig_bound ha k x
        have hc := hcoeff_bd m k
        have he := (Real.exp_pos (-lambdaEig ha k * t)).le
        have h1a : Real.exp (-lambdaEig ha k * t) * |psiEig ha k x| ≤
            Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) :=
          mul_le_mul_of_nonneg_left hx he
        have h1 := mul_le_mul h1a hc (abs_nonneg _) (mul_nonneg he psiBound_pos.le)
        refine h1.trans_eq ?_; ring
      have hsum_i := hsum_coeff (σ i)
      have hsum_j := hsum_coeff (σ j)
      change |(∑' k, Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff (σ i) k) -
          (∑' k, Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff (σ j) k)| ≤ δ
      rw [← hsum_i.tsum_sub hsum_j, ← Real.norm_eq_abs]
      have hsub_sum : Summable (fun k : EigenIdx a ha =>
          Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff (σ i) k -
            Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff (σ j) k) :=
        hsum_i.sub hsum_j
      refine (norm_tsum_le_tsum_norm hsub_sum.norm).trans ?_
      have hterm_norm : ∀ k : EigenIdx a ha,
          ‖Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff (σ i) k -
              Real.exp (-lambdaEig ha k * t) * psiEig ha k x * coeff (σ j) k‖ ≤
            (if k ∈ S then Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
                |coeff (σ i) k - coeff (σ j) k| else 0) +
            (if k ∈ S then 0 else
              2 * B1 * (Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) ^ 2)) := by
        intro k
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hx := psiEig_bound ha k x
        have he := (Real.exp_pos (-lambdaEig ha k * t)).le
        have h1a : Real.exp (-lambdaEig ha k * t) * |psiEig ha k x| ≤
            Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) :=
          mul_le_mul_of_nonneg_left hx he
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_right h1a (abs_nonneg _)
        · simp only [hk, ↓reduceIte, zero_add]
          have hcd : |coeff (σ i) k - coeff (σ j) k| ≤ 2 * (psiBound a (lambdaEig ha k) * B1) := by
            have := abs_sub (coeff (σ i) k) (coeff (σ j) k)
            linarith [hcoeff_bd (σ i) k, hcoeff_bd (σ j) k]
          have h1 := mul_le_mul h1a hcd (abs_nonneg _) (mul_nonneg he psiBound_pos.le)
          refine h1.trans_eq ?_; ring
      have hsum_in : Summable (fun k : EigenIdx a ha =>
          if k ∈ S then Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
              |coeff (σ i) k - coeff (σ j) k| else 0) :=
        summable_of_ne_finset_zero (s := S) fun k hk => by simp [hk]
      have hsum_out : Summable (fun k : EigenIdx a ha =>
          if k ∈ S then (0 : ℝ) else
            2 * B1 * (Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) ^ 2)) := by
        refine (hsum.mul_left (2 * B1)).of_nonneg_of_le (fun k => by split_ifs <;> positivity) fun k => by
          split_ifs
          · exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          · exact le_rfl
      refine (Summable.tsum_le_tsum hterm_norm hsub_sum.norm (hsum_in.add hsum_out)).trans ?_
      have hsum_in_eq : ∑' k : EigenIdx a ha,
          (if k ∈ S then Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
              |coeff (σ i) k - coeff (σ j) k| else 0) =
          ∑ k ∈ S, Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
              |coeff (σ i) k - coeff (σ j) k| := by
        rw [tsum_eq_sum (s := S) (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      rw [hsum_in.tsum_add hsum_out, hsum_in_eq]
      have hpart1 : ∑ k ∈ S, Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
            |coeff (σ i) k - coeff (σ j) k| ≤ δ / 2 := by
        have hle_sum : ∑ k ∈ S, Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) *
              |coeff (σ i) k - coeff (σ j) k| ≤
            ∑ _k ∈ S, (δ / (2 * ((S.card : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hNk_le : Nk k ≤ S.sup Nk := Finset.le_sup hk
          exact (hNk k i j (hNk_le.trans hi) (hNk_le.trans hj)).le
        rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
        refine hle_sum.trans ?_
        have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
        rw [show (S.card : ℝ) * (δ / (2 * ((S.card : ℝ) + 1))) =
            ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (δ / 2) by field_simp [hpos.ne']]
        have hle1 : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith)
        exact mul_le_of_le_one_left (by positivity) hle1
      have hpart2 : ∑' k : EigenIdx a ha,
            (if k ∈ S then (0 : ℝ) else
              2 * B1 * (Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) ^ 2)) ≤ δ / 2 := by
        have hpull : (fun k : EigenIdx a ha =>
            if k ∈ S then (0 : ℝ) else
              2 * B1 * (Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) ^ 2)) =
            fun k => 2 * B1 *
              (if k ∈ S then (0 : ℝ) else
                Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) ^ 2) := by
          ext k; split_ifs <;> ring
        rw [hpull, tsum_mul_left]
        have h1 : 2 * B1 * (∑' k : EigenIdx a ha,
            if k ∈ S then (0 : ℝ) else
              Real.exp (-lambdaEig ha k * t) * psiBound a (lambdaEig ha k) ^ 2) ≤
            2 * B1 * (δ / (4 * (B1 + 1))) :=
          mul_le_mul_of_nonneg_left htail_lt.le (by positivity)
        refine h1.trans ?_
        have hpos : 0 < B1 + 1 := by linarith
        rw [show 2 * B1 * (δ / (4 * (B1 + 1))) = (B1 / (B1 + 1)) * (δ / 2) by
          field_simp [hpos.ne']; ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hpos).mpr (by linarith))
      linarith
    have hlp := (memLp_and_lpNorm_le_of_bound ha hp hdiff_c hδ.le hpt_bound).2
    have hcalc : δ * Zmax = ε / 2 := by
      dsimp only [δ]; field_simp [hZmax_pos.ne']
    dsimp only [μ, Zmax] at hlp hcalc ⊢
    linarith

end
end MO299043

/-! ### Section 8: Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_299043.main := by
  intro a ha
  exact ⟨MO299043.diffKernel ha, MO299043.diffKernel_isDiffusionKernel ha,
    fun t ht p hp => MO299043.diffKernel_memLp_and_compact ha ht p hp⟩

