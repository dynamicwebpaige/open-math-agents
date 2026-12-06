import OMAReductions.R_arxiv_2412_07500_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of Hypothesis H1 for Conjecture 26 (arxiv-2412.07500)

We prove `OMA.R_arxiv_2412_07500_R1.H1` unconditionally for all `q > 1`:
1. `(betaStarSet q).Nonempty`, constructed via a Gaussian-modulated cosine `cos(x) * exp(-(x/R)^2)`.
2. `∀ β ∈ betaStarSet q, β ≤ 1`, via `H²(ℝ)` integration by parts proved from Fubini's theorem
   without extra regularity assumptions on `v₂`.
3. `∀ β ∈ betaHatSet q, β ≤ 1`, via the `T`-periodic `C⁴` energy identity.
4. `∀ β ∈ betaHatSet q, ∀ ε > 0, ∃ β' ∈ betaStarSet q, β - ε ≤ β'`, via Gaussian localization
   `exp(-(x/R)^2) * v(x)` of a periodic Fučík eigenfunction `v` combined with a periodic-Gaussian
   averaging bound.
-/

namespace BeamFucikH1

open MeasureTheory Filter Topology
open OMA.S_arxiv_2412_07500

/-! ### Section 1: Pointwise positive and negative part identities -/

private lemma max_sq_add_neg_sq (y : ℝ) :
    (max y 0) ^ 2 + (max (-y) 0) ^ 2 = y ^ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
    ring
  · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    ring

private lemma max_pos_mul (y : ℝ) : max y 0 * y = (max y 0) ^ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy]
    ring
  · rw [max_eq_left hy]
    ring

private lemma neg_max_neg_mul (y : ℝ) : -(max (-y) 0) * y = (max (-y) 0) ^ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_left (neg_nonneg.mpr hy)]
    ring
  · rw [max_eq_right (neg_nonpos.mpr hy)]
    ring

private lemma max_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    max (c * y) 0 = c * max y 0 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hy), max_eq_right hy, mul_zero]
  · rw [max_eq_left (mul_nonneg hc hy), max_eq_left hy]

private lemma max_neg_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    max (-(c * y)) 0 = c * max (-y) 0 := by
  rw [← mul_neg]
  exact max_mul_of_nonneg hc (-y)

private lemma weighted_sq_ge {q β y : ℝ} (hq : 1 ≤ q) (hβ : 0 ≤ β) :
    β * y ^ 2 ≤ (q * β) * (max y 0) ^ 2 + β * (max (-y) 0) ^ 2 := by
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have h1 : 0 ≤ (q - 1) * β * (max y 0) ^ 2 := by positivity
  have h2 := max_sq_add_neg_sq y
  nlinarith

private lemma weighted_sq_ge_sq {q y : ℝ} (hq : 1 ≤ q) :
    y ^ 2 ≤ q * (max y 0) ^ 2 + (max (-y) 0) ^ 2 := by
  simpa using weighted_sq_ge hq zero_le_one (y := y)

private lemma max_sq_le_sq (y : ℝ) : (max y 0) ^ 2 ≤ y ^ 2 := by
  have h := max_sq_add_neg_sq y
  have h2 : 0 ≤ (max (-y) 0) ^ 2 := sq_nonneg _
  linarith

private lemma max_neg_sq_le_sq (y : ℝ) : (max (-y) 0) ^ 2 ≤ y ^ 2 := by
  have h := max_sq_add_neg_sq y
  have h1 : 0 ≤ (max y 0) ^ 2 := sq_nonneg _
  linarith

/-! ### Section 2: Positivity, periodicity, and continuity helpers -/

private lemma integral_pos_of_continuous_nonneg_nonzero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hne : ∃ x₀ : ℝ, 0 < f x₀) :
    0 < ∫ x : ℝ, f x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f x₀ / 2) (half_pos hx₀)
  let s : Set ℝ := Set.Ioc (x₀ - δ / 2) (x₀ + δ / 2)
  have hle_s : ∀ x ∈ s, f x₀ / 2 ≤ f x := by
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hfx := hball hdist
    rw [Real.dist_eq, abs_lt] at hfx
    linarith
  have hconst_int : IntegrableOn (fun _ : ℝ => f x₀ / 2) s volume :=
    integrableOn_const (by simp [s, Real.volume_Ioc])
  have hmono1 : ∫ _ in s, (f x₀ / 2) ≤ ∫ x in s, f x :=
    setIntegral_mono_on hconst_int hf_int.integrableOn measurableSet_Ioc hle_s
  have hmono2 : ∫ x in s, f x ≤ ∫ x : ℝ, f x :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
  have hval : ∫ _ in s, (f x₀ / 2) = δ * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real s = δ := by
      simp [s, Measure.real, Real.volume_Ioc, hδ.le]
    rw [hvol]
  have hpos : 0 < δ * (f x₀ / 2) := mul_pos hδ (half_pos hx₀)
  linarith

private lemma intervalIntegral_pos_of_continuous_nonneg_nonzero {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hne : ∃ x₀ ∈ Set.Icc (0 : ℝ) T, 0 < f x₀) :
    0 < ∫ x in (0 : ℝ)..T, f x := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f x₀ / 2) (half_pos hfx₀)
  let a : ℝ := max 0 (x₀ - δ / 2)
  let b : ℝ := min T (x₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hbT : b ≤ T := min_le_left _ _
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hT, by linarith [hx₀.1]⟩, ⟨by linarith [hx₀.2], by linarith⟩⟩
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 T := fun x hx => ⟨lt_of_le_of_lt ha0 hx.1, le_trans hx.2 hbT⟩
  have hle_ab : ∀ x ∈ Set.Ioc a b, f x₀ / 2 ≤ f x := by
    intro x hx
    have h1 : x₀ - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have h2 : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hfx := hball hdist
    rw [Real.dist_eq, abs_lt] at hfx
    linarith
  have hconst_int : IntegrableOn (fun _ : ℝ => f x₀ / 2) (Set.Ioc a b) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hf_int_0T : IntegrableOn f (Set.Ioc 0 T) volume := hf_cont.integrableOn_Ioc
  have hf_int_ab : IntegrableOn f (Set.Ioc a b) volume := hf_cont.integrableOn_Ioc
  have hmono1 : ∫ _ in Set.Ioc a b, (f x₀ / 2) ≤ ∫ x in Set.Ioc a b, f x :=
    setIntegral_mono_on hconst_int hf_int_ab measurableSet_Ioc hle_ab
  have hmono2 : ∫ x in Set.Ioc a b, f x ≤ ∫ x in Set.Ioc 0 T, f x :=
    setIntegral_mono_set hf_int_0T (Eventually.of_forall hf_nonneg) (Eventually.of_forall hsub)
  have hval : ∫ _ in Set.Ioc a b, (f x₀ / 2) = (b - a) * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real (Set.Ioc a b) = b - a := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    rw [hvol]
  rw [intervalIntegral.integral_of_le hT.le]
  have hpos : 0 < (b - a) * (f x₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hfx₀)
  linarith

private lemma exists_mem_Icc_of_periodic_ne_zero {T : ℝ} (hT : 0 < T)
    {v : ℝ → ℝ} (hper : Function.Periodic v T) (hne : v ≠ 0) :
    ∃ y ∈ Set.Icc (0 : ℝ) T, v y ≠ 0 := by
  have hex : ∃ x₀ : ℝ, v x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let k : ℤ := ⌊x₀ / T⌋
  let y : ℝ := x₀ - (k : ℝ) * T
  have hk1 : (k : ℝ) ≤ x₀ / T := Int.floor_le (x₀ / T)
  have hk2 : x₀ / T < (k : ℝ) + 1 := Int.lt_floor_add_one (x₀ / T)
  have hy0 : 0 ≤ y := by
    have := (le_div_iff₀ hT).mp hk1
    dsimp [y]
    linarith
  have hyT : y ≤ T := by
    have := (div_lt_iff₀ hT).mp hk2
    dsimp [y]
    linarith
  have hvy : v y = v x₀ := by
    have hp := hper.int_mul k y
    have heq : y + (k : ℝ) * T = x₀ := by dsimp [y]; ring
    rw [heq] at hp
    exact hp.symm
  exact ⟨y, ⟨hy0, hyT⟩, hvy.symm ▸ hx₀⟩

private lemma periodic_continuous_bounded {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  let k : ℤ := ⌊x / T⌋
  let y : ℝ := x - (k : ℝ) * T
  have hk1 : (k : ℝ) ≤ x / T := Int.floor_le (x / T)
  have hk2 : x / T < (k : ℝ) + 1 := Int.lt_floor_add_one (x / T)
  have hy0 : 0 ≤ y := by
    have := (le_div_iff₀ hT).mp hk1
    dsimp [y]
    linarith
  have hyT : y ≤ T := by
    have := (div_lt_iff₀ hT).mp hk2
    dsimp [y]
    linarith
  have hfx : f x = f y := by
    have hp := hper.int_mul k y
    have heq : y + (k : ℝ) * T = x := by dsimp [y]; ring
    rw [heq] at hp
    exact hp
  rw [hfx]
  have hb := hC y ⟨hy0, hyT⟩
  rw [Real.norm_eq_abs] at hb
  exact le_trans hb (le_max_left _ _)

private lemma periodic_deriv {T : ℝ} {f : ℝ → ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have hfun : (fun y => f (y + T)) = f := funext hper
  have hc : deriv (fun y => f (y + T)) x = deriv f (x + T) := deriv_comp_add_const f T x
  rw [← hc, hfun]

private lemma periodic_iteratedDeriv {T : ℝ} {f : ℝ → ℝ} (hper : Function.Periodic f T) :
    ∀ n : ℕ, Function.Periodic (iteratedDeriv n f) T
  | 0 => by simpa [iteratedDeriv_zero] using hper
  | n + 1 => by
      rw [iteratedDeriv_succ]
      exact periodic_deriv (periodic_iteratedDeriv hper n)

private lemma not_ae_zero_of_continuous_ne_zero {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∃ x₀ : ℝ, v x₀ ≠ 0) :
    ¬ (v =ᵐ[volume] 0) := by
  intro hae
  obtain ⟨x₀, hx₀⟩ := hne
  have hopen : IsOpen {x : ℝ | v x ≠ 0} := isOpen_ne.preimage hv
  have hpos : volume {x : ℝ | v x ≠ 0} ≠ 0 := hopen.measure_ne_zero volume ⟨x₀, hx₀⟩
  have hzero : volume {x : ℝ | v x ≠ 0} = 0 := by
    have hcompl : {x : ℝ | v x ≠ 0} = {x : ℝ | v x = 0}ᶜ := by ext x; simp
    rw [hcompl]
    exact hae
  exact hpos hzero

/-! ### Section 3: H²(ℝ) integration by parts and `betaStarSet` upper bound -/

private lemma memLp_two_intervalIntegrable {f : ℝ → ℝ} (hf : MemLp f 2 volume) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  constructor
  · have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact (hf.restrict (Set.Ioc a b)).integrable (by norm_num)
  · have : IsFiniteMeasure (volume.restrict (Set.Ioc b a)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact (hf.restrict (Set.Ioc b a)).integrable (by norm_num)

private lemma isH2_continuous_v1 {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    Continuous v₁ := by
  obtain ⟨_, _, hv2, _, hftc2⟩ := hv
  have heq : v₁ = fun b => v₁ 0 + ∫ x in (0 : ℝ)..b, v₂ x := by
    ext b
    linarith [hftc2 0 b]
  rw [heq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => memLp_two_intervalIntegrable hv2 a b) 0)

private lemma isH2_continuous_v {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    Continuous v := by
  obtain ⟨_, hv1, _, hftc1, _⟩ := hv
  have heq : v = fun b => v 0 + ∫ x in (0 : ℝ)..b, v₁ x := by
    ext b
    linarith [hftc1 0 b]
  rw [heq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => memLp_two_intervalIntegrable hv1 a b) 0)

private lemma isH2_integrable_max_pos_sq {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    Integrable (fun x => (max (v x) 0) ^ 2) volume := by
  have hv_sq : Integrable (fun x => (v x) ^ 2) volume := hv.1.integrable_sq
  have hcont : Continuous (fun x => (max (v x) 0) ^ 2) :=
    ((isH2_continuous_v hv).max continuous_const).pow 2
  refine hv_sq.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact max_sq_le_sq (v x)

private lemma isH2_integrable_max_neg_sq {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := by
  have hv_sq : Integrable (fun x => (v x) ^ 2) volume := hv.1.integrable_sq
  have hcont : Continuous (fun x => (max (-(v x)) 0) ^ 2) :=
    (((isH2_continuous_v hv).neg).max continuous_const).pow 2
  refine hv_sq.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact max_neg_sq_le_sq (v x)

private lemma isH2_ibp_interval {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, (v₂ x * v x + (v₁ x) ^ 2) = v₁ b * v b - v₁ a * v a := by
  obtain ⟨hv_L2, hv1_L2, hv2_L2, hftc1, hftc2⟩ := hv
  have hv1_cont : Continuous v₁ := isH2_continuous_v1 ⟨hv_L2, hv1_L2, hv2_L2, hftc1, hftc2⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hv2_int : Integrable v₂ μ :=
    (memLp_two_intervalIntegrable hv2_L2 a b).1
  have hv1_int : Integrable v₁ μ :=
    hv1_cont.integrableOn_Ioc
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator (fun p => v₂ p.1 * v₁ p.2)
  have hF_int : Integrable F (μ.prod μ) := (hv2_int.mul_prod hv1_int).indicator hS
  have hswap : ∫ t, (∫ s, F (t, s) ∂μ) ∂μ = ∫ s, (∫ t, F (t, s) ∂μ) ∂μ :=
    integral_integral_swap hF_int
  have hlhs : ∫ t, (∫ s, F (t, s) ∂μ) ∂μ = ∫ t in Set.Ioc a b, v₂ t * (v t - v a) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have hfun : (fun s => F (t, s)) = (Set.Iic t).indicator (fun s => v₂ t * v₁ s) := by
      ext s
      by_cases hst : s ≤ t <;> simp [F, S, hst]
    rw [hfun, setIntegral_indicator measurableSet_Iic]
    have hinter : Set.Ioc a b ∩ Set.Iic t = Set.Ioc a t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, le_trans h.2 ht.2⟩, h.2⟩
    rw [hinter, integral_const_mul, ← intervalIntegral.integral_of_le ht.1.le, hftc1 a t]
  have hrhs : ∫ s, (∫ t, F (t, s) ∂μ) ∂μ = ∫ s in Set.Ioc a b, (v₁ b - v₁ s) * v₁ s := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have hfun : (fun t => F (t, s)) = (Set.Ici s).indicator (fun t => v₂ t * v₁ s) := by
      ext t
      by_cases hst : s ≤ t <;> simp [F, S, hst]
    rw [hfun, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioc a b ∩ Set.Ici s = Set.Icc s b := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_Ici]
      constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨lt_of_lt_of_le hs.1 h.1, h.2⟩, h.1⟩
    rw [hinter, integral_Icc_eq_integral_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hs.2, hftc2 s b]
  have hmain : ∫ t in a..b, v₂ t * (v t - v a) = ∫ s in a..b, (v₁ b - v₁ s) * v₁ s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← hlhs, ← hrhs]
    exact hswap
  have hint_v2v : IntervalIntegrable (fun t => v₂ t * v t) volume a b :=
    (hv2_L2.integrable_mul hv_L2).intervalIntegrable
  have hint_v2va : IntervalIntegrable (fun t => v₂ t * v a) volume a b :=
    (memLp_two_intervalIntegrable hv2_L2 a b).mul_const (v a)
  have hint_v1b : IntervalIntegrable (fun s => v₁ b * v₁ s) volume a b :=
    (memLp_two_intervalIntegrable hv1_L2 a b).const_mul (v₁ b)
  have hint_v1sq : IntervalIntegrable (fun s => (v₁ s) ^ 2) volume a b :=
    (hv1_L2.integrable_sq).intervalIntegrable
  have hlhs_exp : ∫ t in a..b, v₂ t * (v t - v a) =
      (∫ t in a..b, v₂ t * v t) - (v₁ b - v₁ a) * v a := by
    have hfun : (fun t => v₂ t * (v t - v a)) = fun t => v₂ t * v t - v₂ t * v a := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub hint_v2v hint_v2va,
      intervalIntegral.integral_mul_const, hftc2 a b]
  have hrhs_exp : ∫ s in a..b, (v₁ b - v₁ s) * v₁ s =
      v₁ b * (v b - v a) - ∫ s in a..b, (v₁ s) ^ 2 := by
    have hfun : (fun s => (v₁ b - v₁ s) * v₁ s) = fun s => v₁ b * v₁ s - (v₁ s) ^ 2 := by
      ext s; ring
    rw [hfun, intervalIntegral.integral_sub hint_v1b hint_v1sq,
      intervalIntegral.integral_const_mul, hftc1 a b]
  rw [intervalIntegral.integral_add hint_v2v hint_v1sq]
  linarith

private lemma tendsto_zero_of_integrable_of_tendsto_atTop {p : ℝ → ℝ} {L : ℝ}
    (hp : Integrable p volume) (hlim : Tendsto p atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hε : 0 < |L| / 2 := half_pos (abs_pos.mpr hL)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (|L| / 2) hε
  have hge : ∀ x, M ≤ x → |L| / 2 ≤ |p x| := by
    intro x hx
    have hdist := hM x hx
    rw [Real.dist_eq] at hdist
    have htri : |L| - |p x| ≤ |p x - L| := by
      have := abs_sub_abs_le_abs_sub L (p x)
      rw [abs_sub_comm] at this
      exact this
    linarith
  let I : ℝ := ∫ x : ℝ, |p x|
  have hI_nonneg : 0 ≤ I := integral_nonneg fun x => abs_nonneg (p x)
  let N : ℝ := max 1 ((I + 1) / (|L| / 2))
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN_mul : I + 1 ≤ N * (|L| / 2) := by
    have hle : (I + 1) / (|L| / 2) ≤ N := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hle hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this
  let s : Set ℝ := Set.Ioc M (M + N)
  have hconst_int : IntegrableOn (fun _ : ℝ => |L| / 2) s volume :=
    integrableOn_const (by simp [s, Real.volume_Ioc])
  have hp_abs : Integrable (fun x => |p x|) volume := hp.abs
  have hmono1 : ∫ _ in s, (|L| / 2) ≤ ∫ x in s, |p x| :=
    setIntegral_mono_on hconst_int hp_abs.integrableOn measurableSet_Ioc
      (fun x hx => hge x hx.1.le)
  have hmono2 : ∫ x in s, |p x| ≤ I :=
    setIntegral_le_integral hp_abs (Eventually.of_forall fun x => abs_nonneg (p x))
  have hval : ∫ _ in s, (|L| / 2) = N * (|L| / 2) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real s = N := by
      simp [s, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hN_pos.le]
    rw [hvol]
  linarith

private lemma tendsto_zero_of_integrable_of_tendsto_atBot {p : ℝ → ℝ} {L : ℝ}
    (hp : Integrable p volume) (hlim : Tendsto p atBot (𝓝 L)) : L = 0 := by
  exact tendsto_zero_of_integrable_of_tendsto_atTop hp.comp_neg
    (hlim.comp tendsto_neg_atTop_atBot)

private lemma isH2_ibp_univ {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    ∫ x : ℝ, (v₂ x * v x + (v₁ x) ^ 2) = 0 := by
  let w : ℝ → ℝ := fun x => v₂ x * v x + (v₁ x) ^ 2
  let p : ℝ → ℝ := fun x => v₁ x * v x
  have hw : Integrable w volume := (hv.2.2.1.integrable_mul hv.1).add hv.2.1.integrable_sq
  have hp : Integrable p volume := hv.2.1.integrable_mul hv.1
  have hlim_top_int : Tendsto (fun b => ∫ x in (0 : ℝ)..b, w x) atTop (𝓝 (∫ x in Set.Ioi 0, w x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hw.integrableOn tendsto_id
  have hlim_top : Tendsto p atTop (𝓝 (p 0 + ∫ x in Set.Ioi 0, w x)) := by
    have hev : ∀ᶠ b in atTop, p b = p 0 + ∫ x in (0 : ℝ)..b, w x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      linarith [isH2_ibp_interval hv hb]
    exact (tendsto_const_nhds.add hlim_top_int).congr' (hev.mono fun _ h => h.symm)
  have hLtop : p 0 + ∫ x in Set.Ioi 0, w x = 0 :=
    tendsto_zero_of_integrable_of_tendsto_atTop hp hlim_top
  have hlim_bot_int : Tendsto (fun a => ∫ x in a..(0 : ℝ), w x) atBot (𝓝 (∫ x in Set.Iic 0, w x)) :=
    intervalIntegral_tendsto_integral_Iic 0 hw.integrableOn tendsto_id
  have hlim_bot : Tendsto p atBot (𝓝 (p 0 - ∫ x in Set.Iic 0, w x)) := by
    have hev : ∀ᶠ a in atBot, p a = p 0 - ∫ x in a..(0 : ℝ), w x := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
      linarith [isH2_ibp_interval hv ha]
    exact (tendsto_const_nhds.sub hlim_bot_int).congr' (hev.mono fun _ h => h.symm)
  have hLbot : p 0 - ∫ x in Set.Iic 0, w x = 0 :=
    tendsto_zero_of_integrable_of_tendsto_atBot hp hlim_bot
  have hsplit : (∫ x in Set.Iic (0 : ℝ), w x) + (∫ x in Set.Ioi (0 : ℝ), w x) = ∫ x : ℝ, w x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hw.integrableOn hw.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  linarith

private lemma J_linearity {β β' q : ℝ} {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    J (q * β') β' v v₁ v₂ = J (q * β) β v v₁ v₂ +
      (β' - β) * ∫ x : ℝ, (q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2) := by
  have hint_v2 : Integrable (fun x => (v₂ x) ^ 2) volume := hv.2.2.1.integrable_sq
  have hint_v1 : Integrable (fun x => (v₁ x) ^ 2) volume := hv.2.1.integrable_sq
  have hint_vp : Integrable (fun x => (max (v x) 0) ^ 2) volume := isH2_integrable_max_pos_sq hv
  have hint_vn : Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := isH2_integrable_max_neg_sq hv
  have hint_J : Integrable (fun x => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
      (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) volume :=
    ((hint_v2.sub (hint_v1.const_mul 2)).add (hint_vp.const_mul (q * β))).add (hint_vn.const_mul β)
  have hint_D : Integrable (fun x => q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2) volume :=
    (hint_vp.const_mul q).add hint_vn
  unfold J
  have hfun : (fun x => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
        (q * β') * (max (v x) 0) ^ 2 + β' * (max (-(v x)) 0) ^ 2) =
      fun x => ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
        (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) +
        (β' - β) * (q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2) := by
    ext x
    ring
  rw [hfun, integral_add hint_J (hint_D.const_mul (β' - β)), integral_const_mul]

private lemma betaStarSet_le_one {q : ℝ} (hq : 1 < q) :
    ∀ β ∈ betaStarSet q, β ≤ 1 := by
  intro β ⟨hβpos, v, v₁, v₂, hv, hne, hJ⟩
  by_contra hlt
  push Not at hlt
  have hint_v : Integrable (fun x => (v x) ^ 2) volume := hv.1.integrable_sq
  have hint_v1 : Integrable (fun x => (v₁ x) ^ 2) volume := hv.2.1.integrable_sq
  have hint_v2 : Integrable (fun x => (v₂ x) ^ 2) volume := hv.2.2.1.integrable_sq
  have hint_v2v : Integrable (fun x => v₂ x * v x) volume := hv.2.2.1.integrable_mul hv.1
  have hint_vp : Integrable (fun x => (max (v x) 0) ^ 2) volume := isH2_integrable_max_pos_sq hv
  have hint_vn : Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := isH2_integrable_max_neg_sq hv
  have hint_sum_sq : Integrable (fun x => (v₂ x + v x) ^ 2) volume := by
    have hfun : (fun x => (v₂ x + v x) ^ 2) = fun x => (v₂ x) ^ 2 + 2 * (v₂ x * v x) + (v x) ^ 2 := by
      ext x; ring
    rw [hfun]
    exact (hint_v2.add (hint_v2v.const_mul 2)).add hint_v
  have hint_ibp : Integrable (fun x => v₂ x * v x + (v₁ x) ^ 2) volume := hint_v2v.add hint_v1
  have hint_rem : Integrable (fun x => (q * β) * (max (v x) 0) ^ 2 +
      β * (max (-(v x)) 0) ^ 2 - (v x) ^ 2) volume :=
    ((hint_vp.const_mul (q * β)).add (hint_vn.const_mul β)).sub hint_v
  have hJ_eq : J (q * β) β v v₁ v₂ =
      (∫ x : ℝ, (v₂ x + v x) ^ 2) - 2 * (∫ x : ℝ, (v₂ x * v x + (v₁ x) ^ 2)) +
      ∫ x : ℝ, ((q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2 - (v x) ^ 2) := by
    unfold J
    have hfun : (fun x => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
          (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) =
        fun x => ((v₂ x + v x) ^ 2 - 2 * (v₂ x * v x + (v₁ x) ^ 2)) +
          ((q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2 - (v x) ^ 2) := by
      ext x; ring
    have hsub_int : Integrable (fun x => (v₂ x + v x) ^ 2 - 2 * (v₂ x * v x + (v₁ x) ^ 2)) volume :=
      hint_sum_sq.sub (hint_ibp.const_mul 2)
    rw [hfun, integral_add hsub_int hint_rem,
      integral_sub hint_sum_sq (hint_ibp.const_mul 2), integral_const_mul]
  rw [isH2_ibp_univ hv, mul_zero, sub_zero] at hJ_eq
  have h1 : 0 ≤ ∫ x : ℝ, (v₂ x + v x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 : (β - 1) * ∫ x : ℝ, (v x) ^ 2 ≤
      ∫ x : ℝ, ((q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2 - (v x) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono (hint_v.const_mul (β - 1)) hint_rem (fun x => ?_)
    have hw := weighted_sq_ge hq.le hβpos.le (y := v x)
    linarith
  have hv_ne : ∃ x₀ : ℝ, 0 < (v x₀) ^ 2 := by
    by_contra hall
    push Not at hall
    have hv0 : v = 0 := funext fun x => sq_eq_zero_iff.mp (le_antisymm (hall x) (sq_nonneg _))
    exact hne (by simp [hv0])
  have hv_pos : 0 < ∫ x : ℝ, (v x) ^ 2 :=
    integral_pos_of_continuous_nonneg_nonzero ((isH2_continuous_v hv).pow 2)
      (fun x => sq_nonneg _) hint_v hv_ne
  have hprod_pos : 0 < (β - 1) * ∫ x : ℝ, (v x) ^ 2 := mul_pos (sub_pos.mpr hlt) hv_pos
  linarith

/-! ### Section 4: `T`-periodic `C⁴` energy identity and `betaHatSet` upper bound -/

private lemma periodic_energy_identity {q β T : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) (hper : Function.Periodic v T)
    (hode : ∀ x : ℝ, iteratedDeriv 4 v x + 2 * iteratedDeriv 2 v x
      + (q * β) * max (v x) 0 - β * max (-(v x)) 0 = 0) :
    ∫ x in (0 : ℝ)..T, ((iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2
      + (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) = 0 := by
  have hv0 := (contDiff_succ_iff_deriv (n := 3)).mp hv
  have hv1 := (contDiff_succ_iff_deriv (n := 2)).mp hv0.2.2
  have hv2_eq : deriv (deriv v) = iteratedDeriv 2 v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hv2_cd : ContDiff ℝ 2 (iteratedDeriv 2 v) := hv2_eq ▸ hv1.2.2
  have hv2 := (contDiff_succ_iff_deriv (n := 1)).mp hv2_cd
  have hv3_eq : deriv (iteratedDeriv 2 v) = iteratedDeriv 3 v :=
    (iteratedDeriv_succ (n := 2) (f := v)).symm
  have hv3_cd : ContDiff ℝ 1 (iteratedDeriv 3 v) := hv3_eq ▸ hv2.2.2
  have hv3 := (contDiff_succ_iff_deriv (n := 0)).mp hv3_cd
  have hv4_eq : deriv (iteratedDeriv 3 v) = iteratedDeriv 4 v :=
    (iteratedDeriv_succ (n := 3) (f := v)).symm
  have hcont0 : Continuous v := hv0.1.continuous
  have hcont1 : Continuous (deriv v) := hv1.1.continuous
  have hcont2 : Continuous (iteratedDeriv 2 v) := hv2.1.continuous
  have hcont4 : Continuous (iteratedDeriv 4 v) := hv4_eq ▸ hv3.2.2.continuous
  have hd0 : ∀ x, HasDerivAt v (deriv v x) x := fun x => (hv0.1 x).hasDerivAt
  have hd1 : ∀ x, HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := fun x => by
    rw [← hv2_eq]; exact (hv1.1 x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v x) x := fun x => by
    rw [← hv3_eq]; exact (hv2.1 x).hasDerivAt
  have hd3 : ∀ x, HasDerivAt (iteratedDeriv 3 v) (iteratedDeriv 4 v x) x := fun x => by
    rw [← hv4_eq]; exact (hv3.1 x).hasDerivAt
  let F₁ : ℝ → ℝ := fun x => iteratedDeriv 3 v x * v x - iteratedDeriv 2 v x * deriv v x
  let F₂ : ℝ → ℝ := fun x => deriv v x * v x
  have hF1_deriv : ∀ x, HasDerivAt F₁ (iteratedDeriv 4 v x * v x - (iteratedDeriv 2 v x) ^ 2) x :=
    fun x => (((hd3 x).mul (hd0 x)).sub ((hd2 x).mul (hd1 x))).congr_deriv (by ring)
  have hF2_deriv : ∀ x, HasDerivAt F₂ (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) x :=
    fun x => ((hd1 x).mul (hd0 x)).congr_deriv (by ring)
  have hF1_int : IntervalIntegrable (fun x => iteratedDeriv 4 v x * v x - (iteratedDeriv 2 v x) ^ 2) volume 0 T :=
    ((hcont4.mul hcont0).sub (hcont2.pow 2)).intervalIntegrable 0 T
  have hF2_int : IntervalIntegrable (fun x => iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) volume 0 T :=
    ((hcont2.mul hcont0).add (hcont1.pow 2)).intervalIntegrable 0 T
  have hI1 : ∫ x in (0 : ℝ)..T, (iteratedDeriv 4 v x * v x - (iteratedDeriv 2 v x) ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF1_deriv x) hF1_int]
    have hp0 : v T = v 0 := by simpa using hper 0
    have hp1 : deriv v T = deriv v 0 := by simpa using periodic_deriv hper 0
    have hp2 : iteratedDeriv 2 v T = iteratedDeriv 2 v 0 := by simpa using periodic_iteratedDeriv hper 2 0
    have hp3 : iteratedDeriv 3 v T = iteratedDeriv 3 v 0 := by simpa using periodic_iteratedDeriv hper 3 0
    dsimp [F₁]
    rw [hp0, hp1, hp2, hp3]
    ring
  have hI2 : ∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF2_deriv x) hF2_int]
    have hp0 : v T = v 0 := by simpa using hper 0
    have hp1 : deriv v T = deriv v 0 := by simpa using periodic_deriv hper 0
    dsimp [F₂]
    rw [hp0, hp1]
    ring
  have hpoint : ∀ x : ℝ,
      (iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2
        + (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2 =
      -(iteratedDeriv 4 v x * v x - (iteratedDeriv 2 v x) ^ 2) -
        2 * (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) := by
    intro x
    have hmul : (iteratedDeriv 4 v x + 2 * iteratedDeriv 2 v x
        + (q * β) * max (v x) 0 - β * max (-(v x)) 0) * v x = 0 := by
      rw [hode x, zero_mul]
    have hp := max_pos_mul (v x)
    have hn := neg_max_neg_mul (v x)
    linear_combination hmul - (q * β) * hp - β * hn
  have hfun : (fun x => (iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2
        + (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) =
      fun x => -(iteratedDeriv 4 v x * v x - (iteratedDeriv 2 v x) ^ 2) -
        2 * (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) := funext hpoint
  have hF1_neg : IntervalIntegrable (fun x => -(iteratedDeriv 4 v x * v x - (iteratedDeriv 2 v x) ^ 2)) volume 0 T :=
    hF1_int.neg
  have hF2_mul : IntervalIntegrable (fun x => 2 * (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2)) volume 0 T :=
    hF2_int.const_mul 2
  rw [hfun, intervalIntegral.integral_sub hF1_neg hF2_mul,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hI1, hI2]
  ring

private lemma betaHatSet_le_one {q : ℝ} (hq : 1 < q) :
    ∀ β ∈ betaHatSet q, β ≤ 1 := by
  intro β ⟨hβpos, T, hT, v, hv, hper, hne, hode⟩
  by_contra hlt
  push Not at hlt
  have hE := periodic_energy_identity hv hper hode
  have hv0 := (contDiff_succ_iff_deriv (n := 3)).mp hv
  have hv1 := (contDiff_succ_iff_deriv (n := 2)).mp hv0.2.2
  have hv2_eq : deriv (deriv v) = iteratedDeriv 2 v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hcont0 : Continuous v := hv0.1.continuous
  have hcont1 : Continuous (deriv v) := hv1.1.continuous
  have hcont2 : Continuous (iteratedDeriv 2 v) := hv2_eq ▸ hv1.2.2.continuous
  have hd0 : ∀ x, HasDerivAt v (deriv v x) x := fun x => (hv0.1 x).hasDerivAt
  have hd1 : ∀ x, HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := fun x => by
    rw [← hv2_eq]; exact (hv1.1 x).hasDerivAt
  have hF2_int : IntervalIntegrable (fun x => iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) volume 0 T :=
    ((hcont2.mul hcont0).add (hcont1.pow 2)).intervalIntegrable 0 T
  have hI2 : ∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => deriv v x * v x)
      (fun x _ => ((hd1 x).mul (hd0 x)).congr_deriv (by ring)) hF2_int]
    have hp0 : v T = v 0 := by simpa using hper 0
    have hp1 : deriv v T = deriv v 0 := by simpa using periodic_deriv hper 0
    rw [hp0, hp1]
    ring
  have hint_sq : IntervalIntegrable (fun x => (v x) ^ 2) volume 0 T :=
    (hcont0.pow 2).intervalIntegrable 0 T
  have hint_sum : IntervalIntegrable (fun x => (iteratedDeriv 2 v x + v x) ^ 2) volume 0 T :=
    ((hcont2.add hcont0).pow 2).intervalIntegrable 0 T
  have hint_E : IntervalIntegrable (fun x => (iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2
      + (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) volume 0 T :=
    ((((hcont2.pow 2).sub (continuous_const.mul (hcont1.pow 2))).add
      (continuous_const.mul ((hcont0.max continuous_const).pow 2))).add
      (continuous_const.mul ((hcont0.neg.max continuous_const).pow 2))).intervalIntegrable 0 T
  have hquad_nonneg : 0 ≤ ∫ x in (0 : ℝ)..T, ((iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2 + (v x) ^ 2) := by
    have hfun : (fun x => (iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2 + (v x) ^ 2) =
        fun x => (iteratedDeriv 2 v x + v x) ^ 2 - 2 * (iteratedDeriv 2 v x * v x + (deriv v x) ^ 2) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_sub hint_sum (hF2_int.const_mul 2),
      intervalIntegral.integral_const_mul, hI2, mul_zero, sub_zero]
    exact intervalIntegral.integral_nonneg hT.le fun x _ => sq_nonneg _
  have hint_quad : IntervalIntegrable (fun x => (iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2 + (v x) ^ 2) volume 0 T :=
    (((hcont2.pow 2).sub (continuous_const.mul (hcont1.pow 2))).add (hcont0.pow 2)).intervalIntegrable 0 T
  have hmono : ∫ x in (0 : ℝ)..T, (((iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2 + (v x) ^ 2) +
        (β - 1) * (v x) ^ 2) ≤
      ∫ x in (0 : ℝ)..T, ((iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2
        + (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) := by
    refine intervalIntegral.integral_mono_on hT.le (hint_quad.add (hint_sq.const_mul (β - 1))) hint_E
      (fun x _ => ?_)
    have hw := weighted_sq_ge hq.le hβpos.le (y := v x)
    linarith
  rw [intervalIntegral.integral_add hint_quad (hint_sq.const_mul (β - 1)),
    intervalIntegral.integral_const_mul, hE] at hmono
  obtain ⟨y₀, hy₀, hvy₀⟩ := exists_mem_Icc_of_periodic_ne_zero hT hper hne
  have hv_pos : 0 < ∫ x in (0 : ℝ)..T, (v x) ^ 2 :=
    intervalIntegral_pos_of_continuous_nonneg_nonzero hT (hcont0.pow 2)
      (fun x => sq_nonneg _) ⟨y₀, hy₀, sq_pos_of_ne_zero hvy₀⟩
  have hprod_pos : 0 < (β - 1) * ∫ x in (0 : ℝ)..T, (v x) ^ 2 := mul_pos (sub_pos.mpr hlt) hv_pos
  linarith

/-! ### Section 5: Gaussian window toolkit and periodic-Gaussian averaging -/

private noncomputable def gauss (y : ℝ) : ℝ := Real.exp (-(y ^ 2))

private noncomputable def gauss1 (y : ℝ) : ℝ := -2 * y * Real.exp (-(y ^ 2))

private noncomputable def gauss2 (y : ℝ) : ℝ := (4 * y ^ 2 - 2) * Real.exp (-(y ^ 2))

private lemma gauss_pos (y : ℝ) : 0 < gauss y := Real.exp_pos _

private lemma hasDerivAt_gauss (y : ℝ) : HasDerivAt gauss (gauss1 y) y := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * y)) y :=
    ((hasDerivAt_pow 2 y).neg).congr_deriv (by norm_num)
  exact h1.exp.congr_deriv (by dsimp [gauss1]; ring)

private lemma hasDerivAt_gauss1 (y : ℝ) : HasDerivAt gauss1 (gauss2 y) y := by
  have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) y := by
    simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)
  exact (hlin.mul (hasDerivAt_gauss y)).congr_deriv (by dsimp [gauss, gauss1, gauss2]; ring)

private lemma hasDerivAt_gauss_div (R x : ℝ) :
    HasDerivAt (fun t : ℝ => gauss (t / R)) (gauss1 (x / R) * (1 / R)) x := by
  have hdiv : HasDerivAt (fun t : ℝ => t / R) (1 / R) x := (hasDerivAt_id x).div_const R
  have hc : HasDerivAt (gauss ∘ fun t : ℝ => t / R) (gauss1 (x / R) * (1 / R)) x :=
    (hasDerivAt_gauss (x / R)).comp x hdiv
  exact hc

private lemma hasDerivAt_gauss1_div (R x : ℝ) :
    HasDerivAt (fun t : ℝ => gauss1 (t / R)) (gauss2 (x / R) * (1 / R)) x := by
  have hdiv : HasDerivAt (fun t : ℝ => t / R) (1 / R) x := (hasDerivAt_id x).div_const R
  have hc : HasDerivAt (gauss1 ∘ fun t : ℝ => t / R) (gauss2 (x / R) * (1 / R)) x :=
    (hasDerivAt_gauss1 (x / R)).comp x hdiv
  exact hc

private lemma continuous_gauss : Continuous gauss :=
  Real.continuous_exp.comp (continuous_pow 2).neg

private lemma continuous_gauss1 : Continuous gauss1 :=
  (continuous_const.mul continuous_id).mul continuous_gauss

private lemma continuous_gauss2 : Continuous gauss2 :=
  ((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul continuous_gauss

private lemma exp_half_mul_exp_neg (y : ℝ) :
    Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2)) = Real.exp (-(y ^ 2) / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma exp_half_sq (y : ℝ) :
    (Real.exp (-(y ^ 2) / 2)) ^ 2 = gauss y := by
  rw [sq, ← Real.exp_add]
  dsimp [gauss]
  congr 1
  ring

private lemma abs_gauss_le (y : ℝ) : |gauss y| ≤ Real.exp (-(y ^ 2) / 2) := by
  rw [abs_of_pos (gauss_pos y)]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg y]

private lemma abs_gauss1_le (y : ℝ) : |gauss1 y| ≤ 2 * Real.exp (-(y ^ 2) / 2) := by
  have h1 : |y| ≤ Real.exp (y ^ 2 / 2) := by
    have hsq : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    have habs_sq : |y| ^ 2 = y ^ 2 := sq_abs y
    have hpoly : |y| ≤ y ^ 2 / 2 + 1 := by nlinarith
    exact le_trans hpoly (Real.add_one_le_exp (y ^ 2 / 2))
  dsimp [gauss1]
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (Real.exp_pos _)]
  calc
    2 * |y| * Real.exp (-(y ^ 2))
        ≤ 2 * Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2)) := by
          gcongr
    _ = 2 * (Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2))) := by ring
    _ = 2 * Real.exp (-(y ^ 2) / 2) := by rw [exp_half_mul_exp_neg]

private lemma abs_gauss2_le (y : ℝ) : |gauss2 y| ≤ 10 * Real.exp (-(y ^ 2) / 2) := by
  have h1 : |4 * y ^ 2 - 2| ≤ 10 * Real.exp (y ^ 2 / 2) := by
    have htri : |4 * y ^ 2 - 2| ≤ 4 * y ^ 2 + 2 := by
      have := abs_sub (4 * y ^ 2) 2
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * y ^ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      exact this
    have hpoly : 4 * y ^ 2 + 2 ≤ 10 * (y ^ 2 / 2 + 1) := by nlinarith [sq_nonneg y]
    have hexp : y ^ 2 / 2 + 1 ≤ Real.exp (y ^ 2 / 2) := Real.add_one_le_exp (y ^ 2 / 2)
    linarith
  dsimp [gauss2]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |4 * y ^ 2 - 2| * Real.exp (-(y ^ 2))
        ≤ (10 * Real.exp (y ^ 2 / 2)) * Real.exp (-(y ^ 2)) := by
          gcongr
    _ = 10 * (Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2))) := by ring
    _ = 10 * Real.exp (-(y ^ 2) / 2) := by rw [exp_half_mul_exp_neg]

private lemma integrable_gauss_scaled {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : ℝ => gauss (x / R)) volume := by
  have hc : 0 < 1 / R ^ 2 := by positivity
  have hfun : (fun x : ℝ => gauss (x / R)) = fun x => Real.exp (-(1 / R ^ 2) * x ^ 2) := by
    ext x
    dsimp [gauss]
    congr 1
    field_simp [hR.ne']
  rw [hfun]
  exact integrable_exp_neg_mul_sq hc

private lemma integrable_gauss : Integrable gauss volume := by
  simpa using integrable_gauss_scaled zero_lt_one

private lemma integrable_gauss_sq : Integrable (fun y : ℝ => (gauss y) ^ 2) volume := by
  have hfun : (fun y : ℝ => (gauss y) ^ 2) = fun y => Real.exp (-(2 : ℝ) * y ^ 2) := by
    ext y
    dsimp [gauss]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact integrable_exp_neg_mul_sq (by norm_num)

private lemma integral_gauss_sq_pos : 0 < ∫ y : ℝ, (gauss y) ^ 2 := by
  refine integral_pos_of_continuous_nonneg_nonzero (continuous_gauss.pow 2)
    (fun y => sq_nonneg _) integrable_gauss_sq ⟨0, ?_⟩
  simp [gauss]

private lemma integral_gauss_nonneg : 0 ≤ ∫ y : ℝ, gauss y :=
  integral_nonneg fun y => (gauss_pos y).le

private lemma integrable_of_continuous_bound_gauss {f : ℝ → ℝ} {R C : ℝ}
    (hf : Continuous f) (hR : 0 < R) (hbound : ∀ x : ℝ, |f x| ≤ C * gauss (x / R)) :
    Integrable f volume := by
  refine ((integrable_gauss_scaled hR).const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hbound x

private lemma memLp_of_continuous_bound_exp_half {f : ℝ → ℝ} {R C : ℝ}
    (hf : Continuous f) (hR : 0 < R)
    (hbound : ∀ x : ℝ, |f x| ≤ C * Real.exp (-((x / R) ^ 2) / 2)) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine integrable_of_continuous_bound_gauss (hf.pow 2) hR (C := C ^ 2) fun x => ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc
    |f x| ^ 2 ≤ (C * Real.exp (-((x / R) ^ 2) / 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
    _ = C ^ 2 * (Real.exp (-((x / R) ^ 2) / 2)) ^ 2 := by ring
    _ = C ^ 2 * gauss (x / R) := by rw [exp_half_sq]

private lemma tendsto_gauss_sq_zero_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun x : ℝ => (gauss (x / R)) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x / R) atTop atTop :=
    Tendsto.atTop_div_const hR tendsto_id
  have h2 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h3 : Tendsto (fun x : ℝ => -((x / R) ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h2.comp h1)
  have h4 : Tendsto (fun x : ℝ => gauss (x / R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h3
  simpa using h4.pow 2

private lemma tendsto_gauss_sq_zero_atBot {R : ℝ} (hR : 0 < R) :
    Tendsto (fun x : ℝ => (gauss (x / R)) ^ 2) atBot (𝓝 0) := by
  have h := tendsto_gauss_sq_zero_atTop hR
  have hcomp := h.comp tendsto_neg_atBot_atTop
  convert hcomp using 1
  ext x
  simp [gauss, neg_div]

private lemma integral_gauss_scaled_eq {R : ℝ} (hR : 0 < R) :
    ∫ x : ℝ, gauss (x / R) = R * ∫ y : ℝ, gauss y := by
  rw [Measure.integral_comp_div (g := gauss) R, abs_of_pos hR, smul_eq_mul]

private lemma integral_gauss_sq_scaled_eq {R : ℝ} (hR : 0 < R) :
    ∫ x : ℝ, (gauss (x / R)) ^ 2 = R * ∫ y : ℝ, (gauss y) ^ 2 := by
  rw [Measure.integral_comp_div (g := fun y => (gauss y) ^ 2) R, abs_of_pos hR, smul_eq_mul]

private lemma periodic_gaussian_zero_mean {T : ℝ} (hT : 0 < T)
    {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_per : Function.Periodic p T)
    (hp_int : ∫ x in (0 : ℝ)..T, p x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → |∫ x : ℝ, (gauss (x / R)) ^ 2 * p x| ≤ C := by
  let P : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, p s
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (p x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 x)
      (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt
  have hP_cont : Continuous P := Differentiable.continuous (fun x => (hP_deriv x).differentiableAt)
  have hP_per : Function.Periodic P T := by
    intro x
    dsimp [P]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hp_cont.intervalIntegrable (μ := volume) 0 x)
      (hp_cont.intervalIntegrable (μ := volume) x (x + T))
    have hshift : ∫ s in x..(x + T), p s = ∫ s in (0 : ℝ)..T, p s := by
      simpa using hp_per.intervalIntegral_add_eq x 0
    rw [← hadj, hshift, hp_int, add_zero]
  obtain ⟨CP, hCP_nonneg, hCP⟩ := periodic_continuous_bounded hT hP_cont hP_per
  obtain ⟨Cp, _, hCp⟩ := periodic_continuous_bounded hT hp_cont hp_per
  have hg_nn : 0 ≤ ∫ y : ℝ, gauss y := integral_gauss_nonneg
  refine ⟨4 * CP * ∫ y : ℝ, gauss y, by positivity, fun R hR => ?_⟩
  let φ : ℝ → ℝ := fun x => (gauss (x / R)) ^ 2 * P x
  let φ' : ℝ → ℝ := fun x => (2 / R) * gauss (x / R) * gauss1 (x / R) * P x + (gauss (x / R)) ^ 2 * p x
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have hg := hasDerivAt_gauss_div R x
    have hgsq : HasDerivAt (fun t => (gauss (t / R)) ^ 2)
        (2 * gauss (x / R) * (gauss1 (x / R) * (1 / R))) x :=
      (hg.pow 2).congr_deriv (by ring)
    exact (hgsq.mul (hP_deriv x)).congr_deriv (by dsimp [φ']; ring)
  have hterm1_bound : ∀ x : ℝ, |(2 / R) * gauss (x / R) * gauss1 (x / R) * P x| ≤
      (4 * CP / R) * gauss (x / R) := by
    intro x
    have h1 := abs_gauss_le (x / R)
    have h2 := abs_gauss1_le (x / R)
    have h3 := hCP x
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos (by norm_num) hR)]
    calc
      (2 / R) * |gauss (x / R)| * |gauss1 (x / R)| * |P x|
          ≤ (2 / R) * Real.exp (-((x / R) ^ 2) / 2) * (2 * Real.exp (-((x / R) ^ 2) / 2)) * CP := by
            gcongr
      _ = (4 * CP / R) * (Real.exp (-((x / R) ^ 2) / 2)) ^ 2 := by ring
      _ = (4 * CP / R) * gauss (x / R) := by rw [exp_half_sq]
  have hterm1_int : Integrable (fun x => (2 / R) * gauss (x / R) * gauss1 (x / R) * P x) volume :=
    integrable_of_continuous_bound_gauss
      ((((continuous_const.mul (continuous_gauss.comp (continuous_id.div_const R))).mul
        (continuous_gauss1.comp (continuous_id.div_const R)))).mul hP_cont)
      hR hterm1_bound
  have hterm2_int : Integrable (fun x => (gauss (x / R)) ^ 2 * p x) volume := by
    refine integrable_of_continuous_bound_gauss
      (((continuous_gauss.comp (continuous_id.div_const R)).pow 2).mul hp_cont) hR (C := Cp) fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hgsq : (gauss (x / R)) ^ 2 ≤ gauss (x / R) := by
      have hg1 : gauss (x / R) ≤ 1 := by
        dsimp [gauss]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x / R)])
      nlinarith [gauss_pos (x / R)]
    calc
      (gauss (x / R)) ^ 2 * |p x| ≤ gauss (x / R) * Cp :=
        mul_le_mul hgsq (hCp x) (abs_nonneg _) (gauss_pos (x / R)).le
      _ = Cp * gauss (x / R) := by ring
  have hφ'_int : Integrable φ' volume := hterm1_int.add hterm2_int
  have hφ_top : Tendsto φ atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => CP * (gauss (x / R)) ^ 2) (fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul_of_nonneg_left (hCP x) (sq_nonneg (gauss (x / R)))
      linarith
    · simpa using (tendsto_gauss_sq_zero_atTop hR).const_mul CP
  have hφ_bot : Tendsto φ atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => CP * (gauss (x / R)) ^ 2) (fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul_of_nonneg_left (hCP x) (sq_nonneg (gauss (x / R)))
      linarith
    · simpa using (tendsto_gauss_sq_zero_atBot hR).const_mul CP
  have hzero : ∫ x : ℝ, φ' x = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hφ_deriv hφ'_int hφ_bot hφ_top
  have hadd : (∫ x : ℝ, (2 / R) * gauss (x / R) * gauss1 (x / R) * P x) +
      (∫ x : ℝ, (gauss (x / R)) ^ 2 * p x) = 0 := by
    rw [← integral_add hterm1_int hterm2_int]
    exact hzero
  have heq : ∫ x : ℝ, (gauss (x / R)) ^ 2 * p x =
      - ∫ x : ℝ, (2 / R) * gauss (x / R) * gauss1 (x / R) * P x := by linarith
  rw [heq, abs_neg]
  calc
    |∫ x : ℝ, (2 / R) * gauss (x / R) * gauss1 (x / R) * P x|
        ≤ ∫ x : ℝ, |(2 / R) * gauss (x / R) * gauss1 (x / R) * P x| := by
          have h := norm_integral_le_integral_norm (μ := volume)
            (fun x => (2 / R) * gauss (x / R) * gauss1 (x / R) * P x)
          simp only [Real.norm_eq_abs] at h
          exact h
    _ ≤ ∫ x : ℝ, (4 * CP / R) * gauss (x / R) :=
          integral_mono hterm1_int.abs ((integrable_gauss_scaled hR).const_mul _) hterm1_bound
    _ = (4 * CP / R) * ∫ x : ℝ, gauss (x / R) := integral_const_mul _ _
    _ = (4 * CP / R) * (R * ∫ y : ℝ, gauss y) := by rw [integral_gauss_scaled_eq hR]
    _ = 4 * CP * ∫ y : ℝ, gauss y := by field_simp [hR.ne']

private lemma periodic_gaussian_avg {T : ℝ} (hT : 0 < T)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_per : Function.Periodic w T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      |(∫ x : ℝ, (gauss (x / R)) ^ 2 * w x) -
        ((∫ t in (0 : ℝ)..T, w t) / T) * R * (∫ y : ℝ, (gauss y) ^ 2)| ≤ C := by
  let m : ℝ := (∫ t in (0 : ℝ)..T, w t) / T
  let p : ℝ → ℝ := fun x => w x - m
  have hp_cont : Continuous p := hw_cont.sub continuous_const
  have hp_per : Function.Periodic p T := fun x => by simp [p, hw_per x]
  have hp_int : ∫ x in (0 : ℝ)..T, p x = 0 := by
    rw [intervalIntegral.integral_sub (hw_cont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp [m]
    field_simp [hT.ne']
    ring
  obtain ⟨C, hC_nonneg, hC⟩ := periodic_gaussian_zero_mean hT hp_cont hp_per hp_int
  obtain ⟨Cw, _, hCw⟩ := periodic_continuous_bounded hT hw_cont hw_per
  refine ⟨C, hC_nonneg, fun R hR => ?_⟩
  have hint_w : Integrable (fun x => (gauss (x / R)) ^ 2 * w x) volume := by
    refine integrable_of_continuous_bound_gauss
      (((continuous_gauss.comp (continuous_id.div_const R)).pow 2).mul hw_cont) hR (C := Cw) fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hgsq : (gauss (x / R)) ^ 2 ≤ gauss (x / R) := by
      have hg1 : gauss (x / R) ≤ 1 := by
        dsimp [gauss]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x / R)])
      nlinarith [gauss_pos (x / R)]
    calc
      (gauss (x / R)) ^ 2 * |w x| ≤ gauss (x / R) * Cw :=
        mul_le_mul hgsq (hCw x) (abs_nonneg _) (gauss_pos (x / R)).le
      _ = Cw * gauss (x / R) := by ring
  have hint_m : Integrable (fun x => (gauss (x / R)) ^ 2 * m) volume := by
    have hgsq_int : Integrable (fun x => (gauss (x / R)) ^ 2) volume := by
      refine integrable_of_continuous_bound_gauss
        ((continuous_gauss.comp (continuous_id.div_const R)).pow 2) hR (C := 1) fun x => ?_
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      have hg1 : gauss (x / R) ≤ 1 := by
        dsimp [gauss]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x / R)])
      nlinarith [gauss_pos (x / R)]
    exact hgsq_int.mul_const m
  have hdiff : ∫ x : ℝ, (gauss (x / R)) ^ 2 * p x =
      (∫ x : ℝ, (gauss (x / R)) ^ 2 * w x) - m * R * (∫ y : ℝ, (gauss y) ^ 2) := by
    have hfun : (fun x => (gauss (x / R)) ^ 2 * p x) =
        fun x => (gauss (x / R)) ^ 2 * w x - (gauss (x / R)) ^ 2 * m := by
      ext x; dsimp [p]; ring
    rw [hfun, integral_sub hint_w hint_m, integral_mul_const, integral_gauss_sq_scaled_eq hR]
    ring
  change |(∫ x : ℝ, (gauss (x / R)) ^ 2 * w x) - m * R * (∫ y : ℝ, (gauss y) ^ 2)| ≤ C
  rw [← hdiff]
  exact hC R hR

/-! ### Section 6: Shared Gaussian cutoff `IsH2` construction -/

private lemma gaussian_cutoff_isH2 {v v₁ v₂ : ℝ → ℝ} {M R : ℝ}
    (hv1 : ∀ x : ℝ, HasDerivAt v (v₁ x) x) (hv2 : ∀ x : ℝ, HasDerivAt v₁ (v₂ x) x)
    (hcont2 : Continuous v₂)
    (hbound : ∀ x : ℝ, |v x| ≤ M ∧ |v₁ x| ≤ M ∧ |v₂ x| ≤ M)
    (hne : ∃ x₀ : ℝ, v x₀ ≠ 0) (hR : 0 < R) :
    let u : ℝ → ℝ := fun x => gauss (x / R) * v x
    let u₁ : ℝ → ℝ := fun x => (1 / R) * gauss1 (x / R) * v x + gauss (x / R) * v₁ x
    let u₂ : ℝ → ℝ := fun x => (1 / R ^ 2) * gauss2 (x / R) * v x +
      (2 / R) * gauss1 (x / R) * v₁ x + gauss (x / R) * v₂ x
    IsH2 u u₁ u₂ ∧ ¬ (u =ᵐ[volume] 0) := by
  intro u u₁ u₂
  have hcont0 : Continuous v := Differentiable.continuous (fun x => (hv1 x).differentiableAt)
  have hcont1 : Continuous v₁ := Differentiable.continuous (fun x => (hv2 x).differentiableAt)
  have hu_cont : Continuous u := (continuous_gauss.comp (continuous_id.div_const R)).mul hcont0
  have hu1_cont : Continuous u₁ :=
    ((continuous_const.mul (continuous_gauss1.comp (continuous_id.div_const R))).mul hcont0).add
      ((continuous_gauss.comp (continuous_id.div_const R)).mul hcont1)
  have hu2_cont : Continuous u₂ :=
    (((continuous_const.mul (continuous_gauss2.comp (continuous_id.div_const R))).mul hcont0).add
      ((continuous_const.mul (continuous_gauss1.comp (continuous_id.div_const R))).mul hcont1)).add
      ((continuous_gauss.comp (continuous_id.div_const R)).mul hcont2)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u₁ x) x := by
    intro x
    exact ((hasDerivAt_gauss_div R x).mul (hv1 x)).congr_deriv (by dsimp [u₁]; ring)
  have hu1_deriv : ∀ x : ℝ, HasDerivAt u₁ (u₂ x) x := by
    intro x
    have hg := hasDerivAt_gauss_div R x
    have hg1 := hasDerivAt_gauss1_div R x
    have ht1 : HasDerivAt (fun t => (1 / R) * gauss1 (t / R) * v t)
        ((1 / R) * (gauss2 (x / R) * (1 / R)) * v x + (1 / R) * gauss1 (x / R) * v₁ x) x :=
      (hg1.const_mul (1 / R)).mul (hv1 x)
    have ht2 := hg.mul (hv2 x)
    exact (ht1.add ht2).congr_deriv (by dsimp [u₂]; ring)
  have hu_L2 : MemLp u 2 volume := by
    refine memLp_of_continuous_bound_exp_half hu_cont hR (C := M) fun x => ?_
    dsimp [u]
    rw [abs_mul]
    calc
      |gauss (x / R)| * |v x| ≤ Real.exp (-((x / R) ^ 2) / 2) * M := by
        gcongr
        · exact abs_gauss_le (x / R)
        · exact (hbound x).1
      _ = M * Real.exp (-((x / R) ^ 2) / 2) := by ring
  have hu1_L2 : MemLp u₁ 2 volume := by
    refine memLp_of_continuous_bound_exp_half hu1_cont hR (C := (2 / R + 1) * M) fun x => ?_
    dsimp [u₁]
    have htri := abs_add_le ((1 / R) * gauss1 (x / R) * v x) (gauss (x / R) * v₁ x)
    have h1 : |(1 / R) * gauss1 (x / R) * v x| ≤ (2 / R) * M * Real.exp (-((x / R) ^ 2) / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos hR)]
      calc
        1 / R * |gauss1 (x / R)| * |v x|
            ≤ 1 / R * (2 * Real.exp (-((x / R) ^ 2) / 2)) * M := by
              gcongr
              · exact abs_gauss1_le (x / R)
              · exact (hbound x).1
        _ = 2 / R * M * Real.exp (-((x / R) ^ 2) / 2) := by ring
    have h2 : |gauss (x / R) * v₁ x| ≤ M * Real.exp (-((x / R) ^ 2) / 2) := by
      rw [abs_mul]
      calc
        |gauss (x / R)| * |v₁ x| ≤ Real.exp (-((x / R) ^ 2) / 2) * M := by
          gcongr
          · exact abs_gauss_le (x / R)
          · exact (hbound x).2.1
        _ = M * Real.exp (-((x / R) ^ 2) / 2) := by ring
    linarith
  have hu2_L2 : MemLp u₂ 2 volume := by
    refine memLp_of_continuous_bound_exp_half hu2_cont hR
      (C := (10 / R ^ 2 + 4 / R + 1) * M) fun x => ?_
    dsimp [u₂]
    have htri1 := abs_add_le ((1 / R ^ 2) * gauss2 (x / R) * v x + (2 / R) * gauss1 (x / R) * v₁ x)
      (gauss (x / R) * v₂ x)
    have htri2 := abs_add_le ((1 / R ^ 2) * gauss2 (x / R) * v x) ((2 / R) * gauss1 (x / R) * v₁ x)
    have h1 : |(1 / R ^ 2) * gauss2 (x / R) * v x| ≤ (10 / R ^ 2) * M * Real.exp (-((x / R) ^ 2) / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / R ^ 2)]
      calc
        1 / R ^ 2 * |gauss2 (x / R)| * |v x|
            ≤ 1 / R ^ 2 * (10 * Real.exp (-((x / R) ^ 2) / 2)) * M := by
              gcongr
              · exact abs_gauss2_le (x / R)
              · exact (hbound x).1
        _ = 10 / R ^ 2 * M * Real.exp (-((x / R) ^ 2) / 2) := by ring
    have h2 : |(2 / R) * gauss1 (x / R) * v₁ x| ≤ (4 / R) * M * Real.exp (-((x / R) ^ 2) / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / R)]
      calc
        2 / R * |gauss1 (x / R)| * |v₁ x|
            ≤ 2 / R * (2 * Real.exp (-((x / R) ^ 2) / 2)) * M := by
              gcongr
              · exact abs_gauss1_le (x / R)
              · exact (hbound x).2.1
        _ = 4 / R * M * Real.exp (-((x / R) ^ 2) / 2) := by ring
    have h3 : |gauss (x / R) * v₂ x| ≤ M * Real.exp (-((x / R) ^ 2) / 2) := by
      rw [abs_mul]
      calc
        |gauss (x / R)| * |v₂ x| ≤ Real.exp (-((x / R) ^ 2) / 2) * M := by
          gcongr
          · exact abs_gauss_le (x / R)
          · exact (hbound x).2.2
        _ = M * Real.exp (-((x / R) ^ 2) / 2) := by ring
    linarith
  have hftc1 : ∀ a b : ℝ, ∫ x in a..b, u₁ x = u b - u a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu_deriv x) (hu1_cont.intervalIntegrable a b)
  have hftc2 : ∀ a b : ℝ, ∫ x in a..b, u₂ x = u₁ b - u₁ a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu1_deriv x) (hu2_cont.intervalIntegrable a b)
  refine ⟨⟨hu_L2, hu1_L2, hu2_L2, hftc1, hftc2⟩, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact not_ae_zero_of_continuous_ne_zero hu_cont ⟨x₀, mul_ne_zero (gauss_pos (x₀ / R)).ne' hx₀⟩

/-! ### Section 7: Nonemptiness of `betaStarSet q` (Part 1) -/

private lemma betaStarSet_nonempty {q : ℝ} (hq : 1 < q) : (betaStarSet q).Nonempty := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hT : 0 < 2 * Real.pi := by positivity
  let w : ℝ → ℝ := fun x => (Real.cos x) ^ 2
  have hw_cont : Continuous w := Real.continuous_cos.pow 2
  have hw_per : Function.Periodic w (2 * Real.pi) := fun x => by
    dsimp [w]
    rw [Real.cos_add_two_pi]
  have hw_int_pos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), w t := by
    refine intervalIntegral_pos_of_continuous_nonneg_nonzero hT hw_cont (fun x => sq_nonneg _)
      ⟨0, ⟨le_refl _, hT.le⟩, ?_⟩
    simp [w]
  let m : ℝ := (∫ t in (0 : ℝ)..(2 * Real.pi), w t) / (2 * Real.pi)
  have hm_pos : 0 < m := div_pos hw_int_pos hT
  obtain ⟨Cw, hCw_nonneg, hCw⟩ := periodic_gaussian_avg hT hw_cont hw_per
  let c₀ : ℝ := m * ∫ y : ℝ, (gauss y) ^ 2
  have hc₀_pos : 0 < c₀ := mul_pos hm_pos integral_gauss_sq_pos
  let B : ℝ := 196 * ∫ y : ℝ, gauss y
  let R : ℝ := max 1 ((Cw + B + 1) / c₀)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_bound : Cw + B + 1 ≤ c₀ * R := by
    have hle : (Cw + B + 1) / c₀ ≤ R := le_max_right _ _
    have := mul_le_mul_of_nonneg_left hle hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at this
  have hcut := gaussian_cutoff_isH2
    (v := Real.cos) (v₁ := fun x => -Real.sin x) (v₂ := fun x => -Real.cos x)
    (M := 1) (R := R)
    (fun x => Real.hasDerivAt_cos x)
    (fun x => (Real.hasDerivAt_sin x).neg)
    Real.continuous_cos.neg
    (fun x => ⟨Real.abs_cos_le_one x, by rw [abs_neg]; exact Real.abs_sin_le_one x,
      by rw [abs_neg]; exact Real.abs_cos_le_one x⟩)
    ⟨0, by simp⟩ hR
  dsimp only at hcut
  set u : ℝ → ℝ := fun x => gauss (x / R) * Real.cos x
  set u₁ : ℝ → ℝ := fun x => (1 / R) * gauss1 (x / R) * Real.cos x + gauss (x / R) * (-Real.sin x)
  set u₂ : ℝ → ℝ := fun x => (1 / R ^ 2) * gauss2 (x / R) * Real.cos x +
    (2 / R) * gauss1 (x / R) * (-Real.sin x) + gauss (x / R) * (-Real.cos x)
  obtain ⟨hu_H2, hu_ne⟩ := hcut
  have hsum_bound : ∀ x : ℝ, (u₂ x + u x) ^ 2 ≤ (196 / R ^ 2) * gauss (x / R) := by
    intro x
    have hsum_eq : u₂ x + u x = (1 / R ^ 2) * gauss2 (x / R) * Real.cos x -
        (2 / R) * gauss1 (x / R) * Real.sin x := by
      dsimp [u, u₂]
      ring
    have habs : |u₂ x + u x| ≤ (14 / R) * Real.exp (-((x / R) ^ 2) / 2) := by
      rw [hsum_eq]
      have htri := abs_sub ((1 / R ^ 2) * gauss2 (x / R) * Real.cos x)
        ((2 / R) * gauss1 (x / R) * Real.sin x)
      have hRsq : 1 / R ^ 2 ≤ 1 / R := by
        rw [div_le_div_iff₀ (pow_pos hR 2) hR]
        nlinarith
      have h1 : |(1 / R ^ 2) * gauss2 (x / R) * Real.cos x| ≤
          (10 / R) * Real.exp (-((x / R) ^ 2) / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / R ^ 2)]
        calc
          1 / R ^ 2 * |gauss2 (x / R)| * |Real.cos x|
              ≤ 1 / R * (10 * Real.exp (-((x / R) ^ 2) / 2)) * 1 := by
                gcongr
                · exact abs_gauss2_le (x / R)
                · exact Real.abs_cos_le_one x
          _ = 10 / R * Real.exp (-((x / R) ^ 2) / 2) := by ring
      have h2 : |(2 / R) * gauss1 (x / R) * Real.sin x| ≤
          (4 / R) * Real.exp (-((x / R) ^ 2) / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / R)]
        calc
          2 / R * |gauss1 (x / R)| * |Real.sin x|
              ≤ 2 / R * (2 * Real.exp (-((x / R) ^ 2) / 2)) * 1 := by
                gcongr
                · exact abs_gauss1_le (x / R)
                · exact Real.abs_sin_le_one x
          _ = 4 / R * Real.exp (-((x / R) ^ 2) / 2) := by ring
      calc
        |(1 / R ^ 2) * gauss2 (x / R) * Real.cos x - (2 / R) * gauss1 (x / R) * Real.sin x|
            ≤ |(1 / R ^ 2) * gauss2 (x / R) * Real.cos x| + |(2 / R) * gauss1 (x / R) * Real.sin x| := htri
        _ ≤ (10 / R) * Real.exp (-((x / R) ^ 2) / 2) + (4 / R) * Real.exp (-((x / R) ^ 2) / 2) :=
              add_le_add h1 h2
        _ = (14 / R) * Real.exp (-((x / R) ^ 2) / 2) := by ring
    calc
      (u₂ x + u x) ^ 2 = |u₂ x + u x| ^ 2 := (sq_abs _).symm
      _ ≤ ((14 / R) * Real.exp (-((x / R) ^ 2) / 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (196 / R ^ 2) * (Real.exp (-((x / R) ^ 2) / 2)) ^ 2 := by ring
      _ = (196 / R ^ 2) * gauss (x / R) := by rw [exp_half_sq]
  have hint_u : Integrable (fun x => (u x) ^ 2) volume := hu_H2.1.integrable_sq
  have hint_u1 : Integrable (fun x => (u₁ x) ^ 2) volume := hu_H2.2.1.integrable_sq
  have hint_u2 : Integrable (fun x => (u₂ x) ^ 2) volume := hu_H2.2.2.1.integrable_sq
  have hint_u2u : Integrable (fun x => u₂ x * u x) volume := hu_H2.2.2.1.integrable_mul hu_H2.1
  have hint_sum_sq : Integrable (fun x => (u₂ x + u x) ^ 2) volume := by
    have hfun : (fun x => (u₂ x + u x) ^ 2) = fun x => (u₂ x) ^ 2 + 2 * (u₂ x * u x) + (u x) ^ 2 := by
      ext x; ring
    rw [hfun]
    exact (hint_u2.add (hint_u2u.const_mul 2)).add hint_u
  have hsum_int_le : ∫ x : ℝ, (u₂ x + u x) ^ 2 ≤ B := by
    calc
      ∫ x : ℝ, (u₂ x + u x) ^ 2
          ≤ ∫ x : ℝ, (196 / R ^ 2) * gauss (x / R) :=
            integral_mono hint_sum_sq ((integrable_gauss_scaled hR).const_mul _) hsum_bound
      _ = (196 / R ^ 2) * ∫ x : ℝ, gauss (x / R) := integral_const_mul _ _
      _ = (196 / R ^ 2) * (R * ∫ y : ℝ, gauss y) := by rw [integral_gauss_scaled_eq hR]
      _ = (196 / R) * ∫ y : ℝ, gauss y := by field_simp [hR.ne']
      _ ≤ 196 * ∫ y : ℝ, gauss y := by
          have h1 : 196 / R ≤ 196 := div_le_self (by norm_num) hR1
          exact mul_le_mul_of_nonneg_right h1 integral_gauss_nonneg
  have hu_sq_ge : B + 1 ≤ ∫ x : ℝ, (u x) ^ 2 := by
    have hfun : (fun x => (u x) ^ 2) = fun x => (gauss (x / R)) ^ 2 * w x := by
      ext x; dsimp [u, w]; ring
    rw [hfun]
    have havg := hCw R hR
    rw [abs_le] at havg
    have hmul : ((∫ t in (0 : ℝ)..(2 * Real.pi), w t) / (2 * Real.pi)) * R *
        ∫ y : ℝ, (gauss y) ^ 2 = c₀ * R := by
      dsimp [c₀, m]; ring
    linarith
  have hquad_eq : ∫ x : ℝ, ((u₂ x) ^ 2 - 2 * (u₁ x) ^ 2) =
      (∫ x : ℝ, (u₂ x + u x) ^ 2) - ∫ x : ℝ, (u x) ^ 2 := by
    have hibp := isH2_ibp_univ hu_H2
    have hfun : (fun x => (u₂ x) ^ 2 - 2 * (u₁ x) ^ 2) =
        fun x => ((u₂ x + u x) ^ 2 - 2 * (u₂ x * u x + (u₁ x) ^ 2)) - (u x) ^ 2 := by
      ext x; ring
    have hint_ibp : Integrable (fun x => u₂ x * u x + (u₁ x) ^ 2) volume := hint_u2u.add hint_u1
    have hsub_int : Integrable (fun x => (u₂ x + u x) ^ 2 - 2 * (u₂ x * u x + (u₁ x) ^ 2)) volume :=
      hint_sum_sq.sub (hint_ibp.const_mul 2)
    rw [hfun, integral_sub hsub_int hint_u,
      integral_sub hint_sum_sq (hint_ibp.const_mul 2), integral_const_mul, hibp]
    ring
  let E : ℝ := - ∫ x : ℝ, ((u₂ x) ^ 2 - 2 * (u₁ x) ^ 2)
  have hE_pos : 0 < E := by
    dsimp [E]
    linarith
  let D : ℝ := ∫ x : ℝ, (q * (max (u x) 0) ^ 2 + (max (-(u x)) 0) ^ 2)
  have hint_vp : Integrable (fun x => (max (u x) 0) ^ 2) volume := isH2_integrable_max_pos_sq hu_H2
  have hint_vn : Integrable (fun x => (max (-(u x)) 0) ^ 2) volume := isH2_integrable_max_neg_sq hu_H2
  have hint_D : Integrable (fun x => q * (max (u x) 0) ^ 2 + (max (-(u x)) 0) ^ 2) volume :=
    (hint_vp.const_mul q).add hint_vn
  have hD_pos : 0 < D := by
    have hge : ∫ x : ℝ, (u x) ^ 2 ≤ D :=
      integral_mono hint_u hint_D fun x => weighted_sq_ge_sq hq.le
    have hg_nn : 0 ≤ ∫ y : ℝ, gauss y := integral_gauss_nonneg
    have hB_nonneg : 0 ≤ B := by positivity
    linarith
  let β : ℝ := E / D
  have hβ_pos : 0 < β := div_pos hE_pos hD_pos
  have hJ0 : J (q * β) β u u₁ u₂ = 0 := by
    have hlin := J_linearity (q := q) (β := 0) (β' := β) hu_H2
    have hJzero : J (q * 0) 0 u u₁ u₂ = -E := by
      unfold J
      dsimp [E]
      simp
    rw [hJzero, sub_zero] at hlin
    rw [hlin]
    dsimp [β]
    field_simp [hD_pos.ne']
    ring
  exact ⟨β, hβ_pos, u, u₁, u₂, hu_H2, hu_ne, hJ0⟩

/-! ### Section 8: Approximating `betaHatSet q` from `betaStarSet q` (Part 4) -/

private lemma cutoff_energy_remainder_bound {q β M R y0 y1 y2 x : ℝ}
    (hR1 : 1 ≤ R) (h0 : |y0| ≤ M) (h1 : |y1| ≤ M) (h2 : |y2| ≤ M) :
    let u : ℝ := gauss (x / R) * y0
    let u₁ : ℝ := (1 / R) * gauss1 (x / R) * y0 + gauss (x / R) * y1
    let u₂ : ℝ := (1 / R ^ 2) * gauss2 (x / R) * y0 + (2 / R) * gauss1 (x / R) * y1 + gauss (x / R) * y2
    |(u₂ ^ 2 - 2 * u₁ ^ 2 + (q * β) * (max u 0) ^ 2 + β * (max (-u) 0) ^ 2) -
      (gauss (x / R)) ^ 2 * (y2 ^ 2 - 2 * y1 ^ 2 + (q * β) * (max y0 0) ^ 2 + β * (max (-y0) 0) ^ 2)| ≤
      (240 * M ^ 2 / R) * gauss (x / R) := by
  intro u u₁ u₂
  have hM : 0 ≤ M := le_trans (abs_nonneg y0) h0
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_le_sq : R ≤ R ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hR.le hR1
  have hg_pos : 0 ≤ gauss (x / R) := (gauss_pos (x / R)).le
  have hmp : max u 0 = gauss (x / R) * max y0 0 := max_mul_of_nonneg hg_pos y0
  have hmn : max (-u) 0 = gauss (x / R) * max (-y0) 0 := max_neg_mul_of_nonneg hg_pos y0
  let e₁ : ℝ := (1 / R) * gauss1 (x / R) * y0
  let e₂ : ℝ := (1 / R ^ 2) * gauss2 (x / R) * y0 + (2 / R) * gauss1 (x / R) * y1
  have hr_eq : (u₂ ^ 2 - 2 * u₁ ^ 2 + (q * β) * (max u 0) ^ 2 + β * (max (-u) 0) ^ 2) -
      (gauss (x / R)) ^ 2 * (y2 ^ 2 - 2 * y1 ^ 2 + (q * β) * (max y0 0) ^ 2 + β * (max (-y0) 0) ^ 2) =
      (2 * gauss (x / R) * y2 * e₂ + e₂ ^ 2) - 2 * (2 * gauss (x / R) * y1 * e₁ + e₁ ^ 2) := by
    rw [hmp, hmn]
    dsimp [u₁, u₂, e₁, e₂]
    ring
  have hRsq : 1 / R ^ 2 ≤ 1 / R := div_le_div_of_nonneg_left zero_le_one hR hR_le_sq
  let E : ℝ := Real.exp (-((x / R) ^ 2) / 2)
  have he1 : |e₁| ≤ (2 * M / R) * E := by
    dsimp [e₁]
    rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos hR)]
    calc
      1 / R * |gauss1 (x / R)| * |y0|
          ≤ 1 / R * (2 * E) * M := by
            gcongr
            exact abs_gauss1_le (x / R)
      _ = 2 * M / R * E := by ring
  have he2 : |e₂| ≤ (14 * M / R) * E := by
    dsimp [e₂]
    have htri := abs_add_le ((1 / R ^ 2) * gauss2 (x / R) * y0)
      ((2 / R) * gauss1 (x / R) * y1)
    have ht1 : |(1 / R ^ 2) * gauss2 (x / R) * y0| ≤ (10 * M / R) * E := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / R ^ 2)]
      calc
        1 / R ^ 2 * |gauss2 (x / R)| * |y0|
            ≤ 1 / R * (10 * E) * M := by
              gcongr
              exact abs_gauss2_le (x / R)
        _ = 10 * M / R * E := by ring
    have ht2 : |(2 / R) * gauss1 (x / R) * y1| ≤ (4 * M / R) * E := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / R)]
      calc
        2 / R * |gauss1 (x / R)| * |y1|
            ≤ 2 / R * (2 * E) * M := by
              gcongr
              exact abs_gauss1_le (x / R)
        _ = 4 * M / R * E := by ring
    calc
      |(1 / R ^ 2) * gauss2 (x / R) * y0 + (2 / R) * gauss1 (x / R) * y1|
          ≤ |(1 / R ^ 2) * gauss2 (x / R) * y0| + |(2 / R) * gauss1 (x / R) * y1| := htri
      _ ≤ (10 * M / R) * E + (4 * M / R) * E := add_le_add ht1 ht2
      _ = (14 * M / R) * E := by ring
  have hEsq : E ^ 2 = gauss (x / R) := exp_half_sq (x / R)
  have ha1 : |2 * gauss (x / R) * y2 * e₂| ≤ (28 * M ^ 2 / R) * E ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |gauss (x / R)| * |y2| * |e₂|
          ≤ 2 * E * M * ((14 * M / R) * E) := by
            gcongr
            exact abs_gauss_le (x / R)
      _ = 28 * M ^ 2 / R * E ^ 2 := by ring
  have ha2 : |e₂ ^ 2| ≤ (196 * M ^ 2 / R) * E ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle := pow_le_pow_left₀ (abs_nonneg _) he2 2
    have hRle : 196 * M ^ 2 / R ^ 2 ≤ 196 * M ^ 2 / R :=
      div_le_div_of_nonneg_left (by positivity) hR hR_le_sq
    calc
      |e₂| ^ 2 ≤ ((14 * M / R) * E) ^ 2 := hle
      _ = (196 * M ^ 2 / R ^ 2) * E ^ 2 := by ring
      _ ≤ (196 * M ^ 2 / R) * E ^ 2 := mul_le_mul_of_nonneg_right hRle (sq_nonneg E)
  have ha3 : |2 * gauss (x / R) * y1 * e₁| ≤ (4 * M ^ 2 / R) * E ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |gauss (x / R)| * |y1| * |e₁|
          ≤ 2 * E * M * ((2 * M / R) * E) := by
            gcongr
            exact abs_gauss_le (x / R)
      _ = 4 * M ^ 2 / R * E ^ 2 := by ring
  have ha4 : |e₁ ^ 2| ≤ (4 * M ^ 2 / R) * E ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle := pow_le_pow_left₀ (abs_nonneg _) he1 2
    have hRle : 4 * M ^ 2 / R ^ 2 ≤ 4 * M ^ 2 / R :=
      div_le_div_of_nonneg_left (by positivity) hR hR_le_sq
    calc
      |e₁| ^ 2 ≤ ((2 * M / R) * E) ^ 2 := hle
      _ = (4 * M ^ 2 / R ^ 2) * E ^ 2 := by ring
      _ ≤ (4 * M ^ 2 / R) * E ^ 2 := mul_le_mul_of_nonneg_right hRle (sq_nonneg E)
  rw [hr_eq]
  have htri1 := abs_sub (2 * gauss (x / R) * y2 * e₂ + e₂ ^ 2)
    (2 * (2 * gauss (x / R) * y1 * e₁ + e₁ ^ 2))
  have htri2 := abs_add_le (2 * gauss (x / R) * y2 * e₂) (e₂ ^ 2)
  have htri3 := abs_add_le (2 * gauss (x / R) * y1 * e₁) (e₁ ^ 2)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
  calc
    |2 * gauss (x / R) * y2 * e₂ + e₂ ^ 2 -
        2 * (2 * gauss (x / R) * y1 * e₁ + e₁ ^ 2)|
        ≤ |2 * gauss (x / R) * y2 * e₂ + e₂ ^ 2| +
          2 * |2 * gauss (x / R) * y1 * e₁ + e₁ ^ 2| := htri1
    _ ≤ (|2 * gauss (x / R) * y2 * e₂| + |e₂ ^ 2|) +
          2 * (|2 * gauss (x / R) * y1 * e₁| + |e₁ ^ 2|) := by
          linarith [htri2, htri3]
    _ ≤ ((28 * M ^ 2 / R) * E ^ 2 + (196 * M ^ 2 / R) * E ^ 2) +
          2 * ((4 * M ^ 2 / R) * E ^ 2 + (4 * M ^ 2 / R) * E ^ 2) := by
          linarith [ha1, ha2, ha3, ha4]
    _ = (240 * M ^ 2 / R) * E ^ 2 := by ring
    _ = (240 * M ^ 2 / R) * gauss (x / R) := by rw [hEsq]

private lemma betaHatSet_approx_betaStarSet {q : ℝ} (hq : 1 < q) :
    ∀ β ∈ betaHatSet q, ∀ ε : ℝ, 0 < ε → ∃ β' ∈ betaStarSet q, β - ε ≤ β' := by
  intro β hβ ε hε
  by_cases hneg : β - ε ≤ 0
  · obtain ⟨β', hβ'⟩ := betaStarSet_nonempty hq
    exact ⟨β', hβ', le_trans hneg hβ'.1.le⟩
  · push Not at hneg
    obtain ⟨_, T, hT, v, hv, hper, hne, hode⟩ := hβ
    have hv0 := (contDiff_succ_iff_deriv (n := 3)).mp hv
    have hv1 := (contDiff_succ_iff_deriv (n := 2)).mp hv0.2.2
    have hv2_eq : deriv (deriv v) = iteratedDeriv 2 v := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcont0 : Continuous v := hv0.1.continuous
    have hcont1 : Continuous (deriv v) := hv1.1.continuous
    have hcont2 : Continuous (iteratedDeriv 2 v) := hv2_eq ▸ hv1.2.2.continuous
    have hd0 : ∀ x, HasDerivAt v (deriv v x) x := fun x => (hv0.1 x).hasDerivAt
    have hd1 : ∀ x, HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := fun x => by
      rw [← hv2_eq]; exact (hv1.1 x).hasDerivAt
    have hper1 : Function.Periodic (deriv v) T := periodic_deriv hper
    have hper2 : Function.Periodic (iteratedDeriv 2 v) T := periodic_iteratedDeriv hper 2
    obtain ⟨M0, _, hM0⟩ := periodic_continuous_bounded hT hcont0 hper
    obtain ⟨M1, _, hM1⟩ := periodic_continuous_bounded hT hcont1 hper1
    obtain ⟨M2, _, hM2⟩ := periodic_continuous_bounded hT hcont2 hper2
    let M : ℝ := max (max M0 M1) M2
    have hM_bound : ∀ x : ℝ, |v x| ≤ M ∧ |deriv v x| ≤ M ∧ |iteratedDeriv 2 v x| ≤ M := fun x =>
      ⟨le_trans (hM0 x) (le_trans (le_max_left _ _) (le_max_left _ _)),
       le_trans (hM1 x) (le_trans (le_max_right _ _) (le_max_left _ _)),
       le_trans (hM2 x) (le_max_right _ _)⟩
    let hfun : ℝ → ℝ := fun x => (iteratedDeriv 2 v x) ^ 2 - 2 * (deriv v x) ^ 2
      + (q * β) * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2
    have hh_cont : Continuous hfun :=
      (((hcont2.pow 2).sub (continuous_const.mul (hcont1.pow 2))).add
        (continuous_const.mul ((hcont0.max continuous_const).pow 2))).add
        (continuous_const.mul ((hcont0.neg.max continuous_const).pow 2))
    have hh_per : Function.Periodic hfun T := fun x => by
      dsimp [hfun]
      rw [hper x, hper1 x, hper2 x]
    have hh_int : ∫ x in (0 : ℝ)..T, hfun x = 0 := periodic_energy_identity hv hper hode
    obtain ⟨Ch, hCh_nn, hCh⟩ := periodic_gaussian_zero_mean hT hh_cont hh_per hh_int
    let w : ℝ → ℝ := fun x => q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2
    have hw_cont : Continuous w :=
      (continuous_const.mul ((hcont0.max continuous_const).pow 2)).add
        ((hcont0.neg.max continuous_const).pow 2)
    have hw_per : Function.Periodic w T := fun x => by
      dsimp [w]
      rw [hper x]
    obtain ⟨y₀, hy₀, hvy₀⟩ := exists_mem_Icc_of_periodic_ne_zero hT hper hne
    have hw_int_pos : 0 < ∫ t in (0 : ℝ)..T, w t := by
      refine intervalIntegral_pos_of_continuous_nonneg_nonzero hT hw_cont
        (fun x => le_trans (sq_nonneg (v x)) (weighted_sq_ge_sq hq.le))
        ⟨y₀, hy₀, lt_of_lt_of_le (sq_pos_of_ne_zero hvy₀) (weighted_sq_ge_sq hq.le)⟩
    let mw : ℝ := (∫ t in (0 : ℝ)..T, w t) / T
    have hmw_pos : 0 < mw := div_pos hw_int_pos hT
    obtain ⟨Cw, _, hCw⟩ := periodic_gaussian_avg hT hw_cont hw_per
    let CJ : ℝ := Ch + 240 * M ^ 2 * ∫ y : ℝ, gauss y
    have hg_nn : 0 ≤ ∫ y : ℝ, gauss y := integral_gauss_nonneg
    have hCJ_nn : 0 ≤ CJ := by positivity
    let c₀ : ℝ := mw * ∫ y : ℝ, (gauss y) ^ 2
    have hc₀_pos : 0 < c₀ := mul_pos hmw_pos integral_gauss_sq_pos
    let R : ℝ := max 1 ((Cw + CJ / ε + 1) / c₀)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hR_bound : Cw + CJ / ε + 1 ≤ c₀ * R := by
      have hle : (Cw + CJ / ε + 1) / c₀ ≤ R := le_max_right _ _
      have := mul_le_mul_of_nonneg_left hle hc₀_pos.le
      rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at this
    have hv_ne_pt : ∃ x₀ : ℝ, v x₀ ≠ 0 := ⟨y₀, hvy₀⟩
    have hcut := gaussian_cutoff_isH2 hd0 hd1 hcont2 hM_bound hv_ne_pt hR
    dsimp only at hcut
    set u : ℝ → ℝ := fun x => gauss (x / R) * v x
    set u₁ : ℝ → ℝ := fun x => (1 / R) * gauss1 (x / R) * v x + gauss (x / R) * deriv v x
    set u₂ : ℝ → ℝ := fun x => (1 / R ^ 2) * gauss2 (x / R) * v x +
      (2 / R) * gauss1 (x / R) * deriv v x + gauss (x / R) * iteratedDeriv 2 v x
    obtain ⟨hu_H2, hu_ne⟩ := hcut
    let r : ℝ → ℝ := fun x =>
      ((u₂ x) ^ 2 - 2 * (u₁ x) ^ 2 + (q * β) * (max (u x) 0) ^ 2 + β * (max (-(u x)) 0) ^ 2) -
      (gauss (x / R)) ^ 2 * hfun x
    have hr_bound : ∀ x : ℝ, |r x| ≤ (240 * M ^ 2 / R) * gauss (x / R) := fun x =>
      cutoff_energy_remainder_bound hR1 (hM_bound x).1 (hM_bound x).2.1 (hM_bound x).2.2
    have hint_J : Integrable (fun x => (u₂ x) ^ 2 - 2 * (u₁ x) ^ 2 +
        (q * β) * (max (u x) 0) ^ 2 + β * (max (-(u x)) 0) ^ 2) volume :=
      ((hu_H2.2.2.1.integrable_sq.sub (hu_H2.2.1.integrable_sq.const_mul 2)).add
        ((isH2_integrable_max_pos_sq hu_H2).const_mul (q * β))).add
        ((isH2_integrable_max_neg_sq hu_H2).const_mul β)
    obtain ⟨Ch_bnd, _, hCh_bnd⟩ := periodic_continuous_bounded hT hh_cont hh_per
    have hint_main : Integrable (fun x => (gauss (x / R)) ^ 2 * hfun x) volume := by
      refine integrable_of_continuous_bound_gauss
        (((continuous_gauss.comp (continuous_id.div_const R)).pow 2).mul hh_cont) hR
        (C := Ch_bnd) fun x => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hg1 : gauss (x / R) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (x / R)))
      have hgsq : (gauss (x / R)) ^ 2 ≤ gauss (x / R) := by
        rw [sq]
        exact mul_le_of_le_one_right (gauss_pos (x / R)).le hg1
      calc
        (gauss (x / R)) ^ 2 * |hfun x| ≤ gauss (x / R) * Ch_bnd :=
          mul_le_mul hgsq (hCh_bnd x) (abs_nonneg _) (gauss_pos (x / R)).le
        _ = Ch_bnd * gauss (x / R) := by ring
    have hint_r : Integrable r volume := hint_J.sub hint_main
    have hJ_split : J (q * β) β u u₁ u₂ =
        (∫ x : ℝ, (gauss (x / R)) ^ 2 * hfun x) + ∫ x : ℝ, r x := by
      unfold J
      have hfun_eq : (fun x => (u₂ x) ^ 2 - 2 * (u₁ x) ^ 2 +
            (q * β) * (max (u x) 0) ^ 2 + β * (max (-(u x)) 0) ^ 2) =
          fun x => (gauss (x / R)) ^ 2 * hfun x + r x := by
        ext x; dsimp [r]; ring
      rw [hfun_eq, integral_add hint_main hint_r]
    have hr_int_le : |∫ x : ℝ, r x| ≤ 240 * M ^ 2 * ∫ y : ℝ, gauss y := by
      calc
        |∫ x : ℝ, r x| ≤ ∫ x : ℝ, |r x| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm r
        _ ≤ ∫ x : ℝ, (240 * M ^ 2 / R) * gauss (x / R) :=
            integral_mono hint_r.abs ((integrable_gauss_scaled hR).const_mul _) hr_bound
        _ = (240 * M ^ 2 / R) * ∫ x : ℝ, gauss (x / R) := integral_const_mul _ _
        _ = (240 * M ^ 2 / R) * (R * ∫ y : ℝ, gauss y) := by rw [integral_gauss_scaled_eq hR]
        _ = 240 * M ^ 2 * ∫ y : ℝ, gauss y := by field_simp [hR.ne']
    have hJ_abs : |J (q * β) β u u₁ u₂| ≤ CJ := by
      rw [hJ_split]
      have htri := abs_add_le (∫ x : ℝ, (gauss (x / R)) ^ 2 * hfun x) (∫ x : ℝ, r x)
      have h1 := hCh R hR
      dsimp [CJ]
      linarith
    let D : ℝ := ∫ x : ℝ, (q * (max (u x) 0) ^ 2 + (max (-(u x)) 0) ^ 2)
    have hD_eq : D = ∫ x : ℝ, (gauss (x / R)) ^ 2 * w x := by
      dsimp [D, w]
      congr 1
      ext x
      have hg_pos : 0 ≤ gauss (x / R) := (gauss_pos (x / R)).le
      rw [max_mul_of_nonneg hg_pos (v x), max_neg_mul_of_nonneg hg_pos (v x)]
      ring
    have hD_ge : CJ / ε + 1 ≤ D := by
      rw [hD_eq]
      have havg := hCw R hR
      rw [abs_le] at havg
      have hmul : ((∫ t in (0 : ℝ)..T, w t) / T) * R * ∫ y : ℝ, (gauss y) ^ 2 = c₀ * R := by
        dsimp [c₀, mw]; ring
      linarith
    have hD_pos : 0 < D := by
      have : 0 ≤ CJ / ε := div_nonneg hCJ_nn hε.le
      linarith
    have hratio : |J (q * β) β u u₁ u₂| / D ≤ ε := by
      rw [div_le_iff₀ hD_pos]
      have h1 : CJ ≤ ε * (CJ / ε + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
        linarith
      have h2 : ε * (CJ / ε + 1) ≤ ε * D := mul_le_mul_of_nonneg_left hD_ge hε.le
      linarith
    let β' : ℝ := β - J (q * β) β u u₁ u₂ / D
    have happrox : β - ε ≤ β' := by
      have hle : J (q * β) β u u₁ u₂ / D ≤ ε :=
        le_trans (div_le_div_of_nonneg_right (le_abs_self _) hD_pos.le) hratio
      dsimp [β']
      linarith
    have hβ'_pos : 0 < β' := lt_of_lt_of_le hneg happrox
    have hJ0 : J (q * β') β' u u₁ u₂ = 0 := by
      rw [J_linearity (q := q) (β := β) (β' := β') hu_H2]
      change J (q * β) β u u₁ u₂ + (β' - β) * D = 0
      dsimp [β']
      field_simp [hD_pos.ne']
      ring
    exact ⟨β', ⟨hβ'_pos, u, u₁, u₂, hu_H2, hu_ne, hJ0⟩, happrox⟩

end BeamFucikH1

theorem OMA.solution : OMA.R_arxiv_2412_07500_R1.H1 := by
  intro q hq
  exact ⟨BeamFucikH1.betaStarSet_nonempty hq,
    BeamFucikH1.betaStarSet_le_one hq,
    BeamFucikH1.betaHatSet_le_one hq,
    BeamFucikH1.betaHatSet_approx_betaStarSet hq⟩
