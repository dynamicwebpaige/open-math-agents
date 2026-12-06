-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2507_06705_R1

/-!
# Proof of H1 for arxiv-2507.06705.R1

Proves both asymptotic forcing regimes of the Carmona et al. (2003) conjecture
for x' = a x + (b - a) sat(x) + mu sin t with a * b < 0:

1. Sharp small-forcing trapping regime (0 < mu < |b|):
   - No 2 pi-periodic solution can attain x = 1 or x = -1, since the vector field
     has strictly constant sign on each switching line.
   - By connectedness, every periodic solution stays strictly inside one of the
     three linear zones (-inf, -1), (-1, 1), (1, inf).
   - Uniqueness of periodic solutions of nondegenerate linear ODEs y' = c y (c != 0)
     together with explicit construction of the three periodic solutions yields
     exact 3 limit cycles: (limitCycleInits a b mu).encard = 3.

2. Large-forcing regime ((|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) < mu):
   - Every 2 pi-periodic solution satisfies the uniform a priori estimate
     |x(t) - y(t)| <= |b - a| / |a| around the linear sinusoidal response y(t).
   - Distinct periodic solutions cannot cross (Gronwall exponential energy estimate).
   - Integrating (log(x2 - x1))' over [0, 2 pi] yields
     int_0^{2 pi} q(t) dt = 2 pi / M where M = |b - a| / |a| and
     q(t) = (sat(x2(t)) - sat(x1(t))) / (x2(t) - x1(t)) in [0, 1].
   - Phase-shifting y(t) to a single sine wave and using Jordan's inequality
     shows q vanishes outside intervals of total length 2 pi * delta < 2 pi / M,
     contradicting the logarithmic integral identity.
   - Hence periodicInits is subsingleton and (limitCycleInits a b mu).encard <= 1.
-/

namespace OMA.Proof_arxiv_2507_06705_R1_H1

open OMA.S_arxiv_2507_06705

-- Section 1: Basic properties of sat and sign relations from a * b < 0

private lemma sat_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : sat x = 1 := by
  unfold sat
  rw [min_eq_right hx, max_eq_right (by norm_num)]

private lemma sat_eq_neg_one_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : sat x = -1 := by
  unfold sat
  rw [min_eq_left (by linarith), max_eq_left hx]

private lemma sat_eq_self_of_abs_le_one {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : sat x = x := by
  unfold sat
  rw [min_eq_left h2, max_eq_right h1]

private lemma abs_sat_le_one (x : ℝ) : |sat x| ≤ 1 := by
  unfold sat
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private lemma sat_mono {x y : ℝ} (hxy : x ≤ y) : sat x ≤ sat y := by
  unfold sat
  exact max_le_max_left (-1) (min_le_min_right 1 hxy)

private lemma sat_sub_le {x y : ℝ} (hxy : x ≤ y) : sat y - sat x ≤ y - x := by
  unfold sat
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma abs_sat_sub_le (x y : ℝ) : |sat x - sat y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (sat x) (sat y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (sat_mono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact sat_sub_le hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (sat_mono hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact sat_sub_le hyx

private lemma continuous_sat : Continuous sat := by
  unfold sat
  exact continuous_const.max (continuous_id.min continuous_const)

private lemma a_ne_zero {a b : ℝ} (hab : a * b < 0) : a ≠ 0 := by
  intro ha
  rw [ha, zero_mul] at hab
  exact lt_irrefl 0 hab

private lemma b_ne_zero {a b : ℝ} (hab : a * b < 0) : b ≠ 0 := by
  intro hb
  rw [hb, mul_zero] at hab
  exact lt_irrefl 0 hab

private lemma abs_sub_eq_add_abs {a b : ℝ} (hab : a * b < 0) : |b - a| = |b| + |a| := by
  rcases lt_or_gt_of_ne (a_ne_zero hab) with ha | ha
  · have hb : 0 < b := by nlinarith
    rw [abs_of_pos (by linarith : 0 < b - a), abs_of_pos hb, abs_of_neg ha]
    ring
  · have hb : b < 0 := by nlinarith
    rw [abs_of_neg (by linarith : b - a < 0), abs_of_neg hb, abs_of_pos ha]
    ring

private lemma neg_div_pos_of_mul_neg {a b : ℝ} (hab : a * b < 0) : 0 < -(b / a) := by
  have ha := a_ne_zero hab
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have hb : 0 < b := by nlinarith
    have hdiv : b / a < 0 := div_neg_of_pos_of_neg hb ha'
    linarith
  · have hb : b < 0 := by nlinarith
    have hdiv : b / a < 0 := div_neg_of_neg_of_pos hb ha'
    linarith

private lemma one_lt_ratio {a b : ℝ} (hab : a * b < 0) : 1 < |b - a| / |a| := by
  have ha : 0 < |a| := abs_pos.mpr (a_ne_zero hab)
  have hb : 0 < |b| := abs_pos.mpr (b_ne_zero hab)
  rw [one_lt_div ha, abs_sub_eq_add_abs hab]
  linarith

-- Section 2: General calculus and periodic ODE lemmas

private lemma hasDerivAt_linear_sin (c μ t : ℝ) :
    HasDerivAt (fun s => -μ * (c * Real.sin s + Real.cos s) / (c ^ 2 + 1))
      (c * (-μ * (c * Real.sin t + Real.cos t) / (c ^ 2 + 1)) + μ * Real.sin t) t := by
  have h1 : HasDerivAt (fun s => c * Real.sin s + Real.cos s)
      (c * Real.cos t + -Real.sin t) t :=
    ((Real.hasDerivAt_sin t).const_mul c).add (Real.hasDerivAt_cos t)
  have h2 := (h1.const_mul (-μ)).div_const (c ^ 2 + 1)
  exact h2.congr_deriv (by
    have hc : c ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring)

private lemma linear_sin_sq_le (c t : ℝ) : (c * Real.sin t + Real.cos t) ^ 2 ≤ c ^ 2 + 1 := by
  have h1 : 0 ≤ (c * Real.cos t - Real.sin t) ^ 2 := sq_nonneg _
  have h2 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma periodic_linear_sin (c μ : ℝ) :
    Function.Periodic (fun s => -μ * (c * Real.sin s + Real.cos s) / (c ^ 2 + 1))
      (2 * Real.pi) := by
  intro t
  simp [Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma periodic_linear_ode_eq_zero {c : ℝ} (hc : c ≠ 0) {d : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt d (c * d t) t) (hper : Function.Periodic d (2 * Real.pi)) :
    ∀ t, d t = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp (-c * t) * d t
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c * 1)) t :=
      ((hasDerivAt_id t).const_mul (-c)).exp
    exact (he.mul (hd t)).congr_deriv (by ring)
  have hconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have h2pi : g (2 * Real.pi) = g 0 := hconst (2 * Real.pi)
  have hd2pi : d (2 * Real.pi) = d 0 := by
    simpa using hper 0
  have hd0 : d 0 = 0 := by
    have hmul : (Real.exp (-c * (2 * Real.pi)) - 1) * d 0 = 0 := by
      have h' : Real.exp (-c * (2 * Real.pi)) * d (2 * Real.pi) = Real.exp (-c * 0) * d 0 := h2pi
      rw [hd2pi, mul_zero, Real.exp_zero, one_mul] at h'
      linarith
    rcases mul_eq_zero.mp hmul with hexp | h0
    · exfalso
      have h1 : Real.exp (-c * (2 * Real.pi)) = Real.exp 0 := by
        rw [Real.exp_zero]
        exact sub_eq_zero.mp hexp
      have harg : -c * (2 * Real.pi) = 0 := Real.exp_injective h1
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hneg : -c = 0 := (mul_eq_zero.mp harg).resolve_right hpi
      exact hc (neg_eq_zero.mp hneg)
    · exact h0
  intro t
  have ht : Real.exp (-c * t) * d t = 0 := by
    calc Real.exp (-c * t) * d t = g t := rfl
      _ = g 0 := hconst t
      _ = Real.exp (-c * 0) * d 0 := rfl
      _ = 0 := by rw [hd0, mul_zero]
  exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)

private lemma hasDerivAt_pos_locally {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t, t₀ < t → t < t₀ + δ → f t₀ < f t) ∧
      (∀ t, t₀ - δ < t → t < t₀ → f t < f t₀) := by
  have hlim := hasDerivAt_iff_tendsto_slope.mp hf
  have hev := hlim.eventually (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro t ht1 ht2
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hne : t ≠ t₀ := ne_of_gt ht1
    have hsl : 0 < slope f t₀ t := h hdist hne
    rw [slope_def_field] at hsl
    have hpos : 0 < t - t₀ := by linarith
    have hnum : 0 < f t - f t₀ := (div_pos_iff_of_pos_right hpos).mp hsl
    linarith
  · intro t ht1 ht2
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hne : t ≠ t₀ := ne_of_lt ht2
    have hsl : 0 < slope f t₀ t := h hdist hne
    rw [slope_def_field] at hsl
    have hneg : t - t₀ < 0 := by linarith
    have hnum : f t - f t₀ < 0 := by
      by_contra hge
      push Not at hge
      have : (f t - f t₀) / (t - t₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge hneg.le
      linarith
    linarith

private lemma not_zero_of_periodic_of_deriv_pos {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hper : Function.Periodic f (2 * Real.pi))
    (hpos : ∀ t, f t = 0 → 0 < f' t) : ∀ t, f t ≠ 0 := by
  intro t₀ ht0
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  obtain ⟨δ, hδ, hright, _⟩ := hasDerivAt_pos_locally (hf t₀) (hpos t₀ ht0)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hδ_le : t₀ + δ ≤ t₀ + 2 * Real.pi := by
    by_contra hgt
    push Not at hgt
    have h1 : f t₀ < f (t₀ + 2 * Real.pi) := hright (t₀ + 2 * Real.pi) (by linarith) hgt
    rw [hper t₀] at h1
    exact lt_irrefl _ h1
  let S : Set ℝ := Set.Icc (t₀ + δ) (t₀ + 2 * Real.pi) ∩ {t : ℝ | f t ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₀ + 2 * Real.pi, ⟨hδ_le, le_rfl⟩, by
    show f (t₀ + 2 * Real.pi) ≤ 0
    rw [hper t₀, ht0]⟩
  have hS_bdd : BddBelow S := ⟨t₀ + δ, fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  let t₁ : ℝ := sInf S
  have ht1_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht0_lt_t1 : t₀ < t₁ := lt_of_lt_of_le (by linarith) ht1_mem.1.1
  have hpos_open : ∀ t, t₀ < t → t < t₁ → 0 < f t := by
    intro t ht_lo ht_hi
    by_cases hlt : t < t₀ + δ
    · have := hright t ht_lo hlt
      linarith
    · push Not at hlt
      by_contra hle
      push Not at hle
      have ht_mem : t ∈ S := ⟨⟨hlt, le_trans ht_hi.le ht1_mem.1.2⟩, hle⟩
      have : t₁ ≤ t := csInf_le hS_bdd ht_mem
      linarith
  have ht1_ge : 0 ≤ f t₁ := by
    by_contra hlt
    push Not at hlt
    have hev := (hf_cont.continuousAt (x := t₁)).eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hη_lt⟩ := hev
    let t := t₁ - min (η / 2) ((t₁ - t₀) / 2)
    have hmin_pos : 0 < min (η / 2) ((t₁ - t₀) / 2) := lt_min (by linarith) (by linarith)
    have ht_gt : t₀ < t := by
      have : min (η / 2) ((t₁ - t₀) / 2) ≤ (t₁ - t₀) / 2 := min_le_right _ _
      linarith
    have ht_lt : t < t₁ := by linarith
    have hdist : dist t t₁ < η := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (η / 2) ((t₁ - t₀) / 2) ≤ η / 2 := min_le_left _ _
      linarith
    have hf_neg : f t < 0 := hη_lt hdist
    have hf_pos : 0 < f t := hpos_open t ht_gt ht_lt
    linarith
  have ht1_eq : f t₁ = 0 := le_antisymm ht1_mem.2 ht1_ge
  obtain ⟨η, hη, _, hleft⟩ := hasDerivAt_pos_locally (hf t₁) (hpos t₁ ht1_eq)
  let t := t₁ - min (η / 2) ((t₁ - t₀) / 2)
  have hmin_pos : 0 < min (η / 2) ((t₁ - t₀) / 2) := lt_min (by linarith) (by linarith)
  have ht_gt : t₀ < t := by
    have : min (η / 2) ((t₁ - t₀) / 2) ≤ (t₁ - t₀) / 2 := min_le_right _ _
    linarith
  have ht_lt : t < t₁ := by linarith
  have ht_eta : t₁ - η < t := by
    have : min (η / 2) ((t₁ - t₀) / 2) ≤ η / 2 := min_le_left _ _
    linarith
  have hf_neg : f t < f t₁ := hleft t ht_eta ht_lt
  have hf_pos : 0 < f t := hpos_open t ht_gt ht_lt
  linarith

private lemma continuous_lt_of_ne {f : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hne : ∀ t, f t ≠ c) (h0 : f 0 < c) : ∀ t, f t < c := by
  intro t
  by_contra h
  push Not at h
  have hmem : c ∈ Set.uIcc (f 0) (f t) := Set.Icc_subset_uIcc ⟨h0.le, h⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hf.continuousOn hmem
  exact hne s hs

private lemma continuous_gt_of_ne {f : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hne : ∀ t, f t ≠ c) (h0 : c < f 0) : ∀ t, c < f t := by
  have h := continuous_lt_of_ne (f := fun t => -f t) hf.neg
    (fun t ht => hne t (by linarith)) (by linarith : -f 0 < -c)
  intro t
  linarith [h t]

-- Section 3: Sharp small-mu trapping regime (0 < mu < |b|)

private lemma sol_ne_one_and_neg_one {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|)
    {x : ℝ → ℝ} (hx : IsPeriodicSol a b μ x) :
    (∀ t, x t ≠ 1) ∧ (∀ t, x t ≠ -1) := by
  have hsin : ∀ t, |μ * Real.sin t| ≤ μ := fun t => by
    rw [abs_mul, abs_of_pos hμ]
    nlinarith [Real.abs_sin_le_one t]
  rcases lt_or_gt_of_ne (b_ne_zero hab) with hb | hb
  · have hμ_lt : μ < -b := by rwa [abs_of_neg hb] at hμb
    constructor
    · intro t ht
      have h0 := not_zero_of_periodic_of_deriv_pos
        (f := fun s => 1 - x s)
        (f' := fun s => -(a * x s + (b - a) * sat (x s) + μ * Real.sin s))
        (fun s => (hx.1 s).const_sub 1)
        (fun s => by simp [hx.2 s])
        (fun s hs => by
          have hxs : x s = 1 := by linarith
          rw [hxs, sat_eq_one_of_one_le le_rfl]
          have hst := (abs_le.mp (hsin s)).2
          linarith) t
      exact h0 (by linarith)
    · intro t ht
      have h0 := not_zero_of_periodic_of_deriv_pos
        (f := fun s => x s + 1)
        (f' := fun s => a * x s + (b - a) * sat (x s) + μ * Real.sin s)
        (fun s => (hx.1 s).add_const 1)
        (fun s => by simp [hx.2 s])
        (fun s hs => by
          have hxs : x s = -1 := by linarith
          rw [hxs, sat_eq_neg_one_of_le_neg_one le_rfl]
          have hst := (abs_le.mp (hsin s)).1
          linarith) t
      exact h0 (by linarith)
  · have hμ_lt : μ < b := by rwa [abs_of_pos hb] at hμb
    constructor
    · intro t ht
      have h0 := not_zero_of_periodic_of_deriv_pos
        (f := fun s => x s - 1)
        (f' := fun s => a * x s + (b - a) * sat (x s) + μ * Real.sin s)
        (fun s => (hx.1 s).sub_const 1)
        (fun s => by simp [hx.2 s])
        (fun s hs => by
          have hxs : x s = 1 := by linarith
          rw [hxs, sat_eq_one_of_one_le le_rfl]
          have hst := (abs_le.mp (hsin s)).1
          linarith) t
      exact h0 (by linarith)
    · intro t ht
      have h0 := not_zero_of_periodic_of_deriv_pos
        (f := fun s => -(x s + 1))
        (f' := fun s => -(a * x s + (b - a) * sat (x s) + μ * Real.sin s))
        (fun s => ((hx.1 s).add_const 1).neg)
        (fun s => by simp [hx.2 s])
        (fun s hs => by
          have hxs : x s = -1 := by linarith
          rw [hxs, sat_eq_neg_one_of_le_neg_one le_rfl]
          have hst := (abs_le.mp (hsin s)).2
          linarith) t
      exact h0 (by linarith)

private noncomputable def xMid (b μ t : ℝ) : ℝ :=
  -μ * (b * Real.sin t + Real.cos t) / (b ^ 2 + 1)

private noncomputable def xPos (a b μ t : ℝ) : ℝ :=
  (1 - b / a) + (-μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1))

private noncomputable def xNeg (a b μ t : ℝ) : ℝ :=
  -(1 - b / a) + (-μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1))

private lemma abs_xMid_lt_one {b μ : ℝ} (hμ : 0 < μ) (hμb : μ < |b|) (t : ℝ) :
    |xMid b μ t| < 1 := by
  have hden : 0 < b ^ 2 + 1 := by positivity
  have hμsq : μ ^ 2 < b ^ 2 := by
    have h1 : μ ^ 2 < |b| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hμb
    simpa [sq_abs] using h1
  have hsq : xMid b μ t ^ 2 < 1 := by
    unfold xMid
    rw [div_pow, div_lt_one (by positivity)]
    have hsin := linear_sin_sq_le b t
    have hmul : (-μ * (b * Real.sin t + Real.cos t)) ^ 2 =
        μ ^ 2 * (b * Real.sin t + Real.cos t) ^ 2 := by ring
    rw [hmul]
    nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

private lemma abs_linear_a_lt_neg_div {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|)
    (t : ℝ) :
    |-μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1)| < -(b / a) := by
  have ha : a ≠ 0 := a_ne_zero hab
  have hpos : 0 < -(b / a) := neg_div_pos_of_mul_neg hab
  have hμsq : μ ^ 2 < b ^ 2 := by
    have h1 : μ ^ 2 < |b| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hμb
    simpa [sq_abs] using h1
  have hsq : (-μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1)) ^ 2 < (-(b / a)) ^ 2 := by
    have h1 : (-μ * (a * Real.sin t + Real.cos t)) ^ 2 ≤ μ ^ 2 * (a ^ 2 + 1) := by
      have hsin := linear_sin_sq_le a t
      have heq : (-μ * (a * Real.sin t + Real.cos t)) ^ 2 =
          μ ^ 2 * (a * Real.sin t + Real.cos t) ^ 2 := by ring
      rw [heq]
      nlinarith [sq_nonneg μ]
    have hden1 : 0 < (a ^ 2 + 1) ^ 2 := by positivity
    have hden2 : 0 < a ^ 2 := by positivity
    rw [div_pow, show (-(b / a)) ^ 2 = b ^ 2 / a ^ 2 by ring]
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

private lemma one_lt_xPos {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|) (t : ℝ) :
    1 < xPos a b μ t := by
  unfold xPos
  have h := (abs_lt.mp (abs_linear_a_lt_neg_div hab hμ hμb t)).1
  linarith

private lemma xNeg_lt_neg_one {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|) (t : ℝ) :
    xNeg a b μ t < -1 := by
  unfold xNeg
  have h := (abs_lt.mp (abs_linear_a_lt_neg_div hab hμ hμb t)).2
  linarith

private lemma isPeriodicSol_xMid {a b μ : ℝ} (hμ : 0 < μ) (hμb : μ < |b|) :
    IsPeriodicSol a b μ (xMid b μ) := by
  refine ⟨fun t => ?_, periodic_linear_sin b μ⟩
  have hbound := abs_lt.mp (abs_xMid_lt_one hμ hμb t)
  have hsat : sat (xMid b μ t) = xMid b μ t :=
    sat_eq_self_of_abs_le_one hbound.1.le hbound.2.le
  rw [hsat]
  exact (hasDerivAt_linear_sin b μ t).congr_deriv (by unfold xMid; ring)

private lemma isPeriodicSol_xPos {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|) :
    IsPeriodicSol a b μ (xPos a b μ) := by
  have ha : a ≠ 0 := a_ne_zero hab
  refine ⟨fun t => ?_, fun t => by unfold xPos; simp [Real.sin_add_two_pi, Real.cos_add_two_pi]⟩
  have hgt := one_lt_xPos hab hμ hμb t
  rw [sat_eq_one_of_one_le hgt.le]
  have hd := (hasDerivAt_linear_sin a μ t).const_add (1 - b / a)
  exact hd.congr_deriv (by unfold xPos; field_simp; ring)

private lemma isPeriodicSol_xNeg {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|) :
    IsPeriodicSol a b μ (xNeg a b μ) := by
  have ha : a ≠ 0 := a_ne_zero hab
  refine ⟨fun t => ?_, fun t => by unfold xNeg; simp [Real.sin_add_two_pi, Real.cos_add_two_pi]⟩
  have hlt := xNeg_lt_neg_one hab hμ hμb t
  rw [sat_eq_neg_one_of_le_neg_one hlt.le]
  have hd := (hasDerivAt_linear_sin a μ t).const_add (-(1 - b / a))
  exact hd.congr_deriv (by unfold xNeg; field_simp; ring)

private lemma periodicInits_eq_three {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|) :
    periodicInits a b μ = {xNeg a b μ 0, xMid b μ 0, xPos a b μ 0} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_cont : Continuous x :=
      continuous_iff_continuousAt.mpr (fun t => (hx.1 t).continuousAt)
    obtain ⟨hne1, hne_neg1⟩ := sol_ne_one_and_neg_one hab hμ hμb hx
    rcases lt_or_gt_of_ne (hne_neg1 0) with hlt | hgt
    · have hall : ∀ t, x t < -1 := continuous_lt_of_ne hx_cont hne_neg1 hlt
      have hneg := isPeriodicSol_xNeg hab hμ hμb
      have hd : ∀ t, HasDerivAt (fun s => x s - xNeg a b μ s) (a * (x t - xNeg a b μ t)) t := by
        intro t
        have h1 := (hx.1 t).sub (hneg.1 t)
        rw [sat_eq_neg_one_of_le_neg_one (hall t).le,
          sat_eq_neg_one_of_le_neg_one (xNeg_lt_neg_one hab hμ hμb t).le] at h1
        exact h1.congr_deriv (by ring)
      have hzero := periodic_linear_ode_eq_zero (a_ne_zero hab) hd (hx.2.sub hneg.2) 0
      left
      exact sub_eq_zero.mp hzero
    · rcases lt_or_gt_of_ne (hne1 0) with hlt1 | hgt1
      · have hall_lo : ∀ t, -1 < x t := continuous_gt_of_ne hx_cont hne_neg1 hgt
        have hall_hi : ∀ t, x t < 1 := continuous_lt_of_ne hx_cont hne1 hlt1
        have hmid := isPeriodicSol_xMid (a := a) hμ hμb
        have hd : ∀ t, HasDerivAt (fun s => x s - xMid b μ s) (b * (x t - xMid b μ t)) t := by
          intro t
          have h1 := (hx.1 t).sub (hmid.1 t)
          have hm := abs_lt.mp (abs_xMid_lt_one hμ hμb t)
          rw [sat_eq_self_of_abs_le_one (hall_lo t).le (hall_hi t).le,
            sat_eq_self_of_abs_le_one hm.1.le hm.2.le] at h1
          exact h1.congr_deriv (by ring)
        have hzero := periodic_linear_ode_eq_zero (b_ne_zero hab) hd (hx.2.sub hmid.2) 0
        right; left
        exact sub_eq_zero.mp hzero
      · have hall : ∀ t, 1 < x t := continuous_gt_of_ne hx_cont hne1 hgt1
        have hpos := isPeriodicSol_xPos hab hμ hμb
        have hd : ∀ t, HasDerivAt (fun s => x s - xPos a b μ s) (a * (x t - xPos a b μ t)) t := by
          intro t
          have h1 := (hx.1 t).sub (hpos.1 t)
          rw [sat_eq_one_of_one_le (hall t).le,
            sat_eq_one_of_one_le (one_lt_xPos hab hμ hμb t).le] at h1
          exact h1.congr_deriv (by ring)
        have hzero := periodic_linear_ode_eq_zero (a_ne_zero hab) hd (hx.2.sub hpos.2) 0
        right; right
        exact sub_eq_zero.mp hzero
  · rintro (rfl | rfl | rfl)
    · exact ⟨xNeg a b μ, isPeriodicSol_xNeg hab hμ hμb, rfl⟩
    · exact ⟨xMid b μ, isPeriodicSol_xMid hμ hμb, rfl⟩
    · exact ⟨xPos a b μ, isPeriodicSol_xPos hab hμ hμb, rfl⟩

private lemma small_mu_encard_eq_three {a b μ : ℝ} (hab : a * b < 0) (hμ : 0 < μ) (hμb : μ < |b|) :
    (limitCycleInits a b μ).encard = 3 := by
  have hper := periodicInits_eq_three hab hμ hμb
  let p₁ := xNeg a b μ 0
  let p₂ := xMid b μ 0
  let p₃ := xPos a b μ 0
  have hp1 : p₁ < -1 := xNeg_lt_neg_one hab hμ hμb 0
  have hp2 := abs_lt.mp (abs_xMid_lt_one hμ hμb 0)
  have hp3 : 1 < p₃ := one_lt_xPos hab hμ hμb 0
  have h12 : p₁ < p₂ := by linarith [hp2.1]
  have h23 : p₂ < p₃ := by linarith [hp2.2]
  have hlim : limitCycleInits a b μ = {p₁, p₂, p₃} := by
    ext p
    simp only [limitCycleInits, Set.mem_ofPred_eq, hper]
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, min (p₂ - p₁) (p₃ - p₂), lt_min (by linarith) (by linarith), ?_⟩
      intro q hq hdist
      rw [abs_lt] at hdist
      have hle1 : min (p₂ - p₁) (p₃ - p₂) ≤ p₂ - p₁ := min_le_left _ _
      have hle2 : min (p₂ - p₁) (p₃ - p₂) ≤ p₃ - p₂ := min_le_right _ _
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> linarith
  rw [hlim]
  rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
  · norm_num
  · simp only [Set.mem_singleton_iff]
    linarith
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not
    exact ⟨by linarith, by linarith⟩

-- Section 4: Large-mu uniqueness regime

private lemma periodic_sub_int_mul {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T)
    (t : ℝ) (k : ℤ) : f (t - (k : ℝ) * T) = f t := by
  have h := hf.int_mul (-k) t
  convert h using 2
  push_cast
  ring

private lemma abs_sub_linear_le {a b μ : ℝ} (hab : a * b < 0)
    {x : ℝ → ℝ} (hx : IsPeriodicSol a b μ x) :
    ∀ t, |x t - (-μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1))| ≤ |b - a| / |a| := by
  let y : ℝ → ℝ := fun t => -μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1)
  let z : ℝ → ℝ := fun t => x t - y t
  have hz_deriv : ∀ t, HasDerivAt z (a * z t + (b - a) * sat (x t)) t := by
    intro t
    have h1 := (hx.1 t).sub (hasDerivAt_linear_sin a μ t)
    exact h1.congr_deriv (by simp only [z, y]; ring)
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr (fun t => (hz_deriv t).continuousAt)
  have hz_per : Function.Periodic z (2 * Real.pi) :=
    hx.2.sub (periodic_linear_sin a μ)
  have hT : 0 < 2 * Real.pi := by positivity
  have hshift : ∀ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), z s = z t := by
    intro t
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    refine ⟨t - (k : ℝ) * (2 * Real.pi), ?_, periodic_sub_int_mul hz_per t k⟩
    have hlo : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
    have hhi : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo' : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ hT).mp hlo
    have hhi' : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hT).mp hhi
    exact ⟨by linarith, by linarith⟩
  have hcrit : ∀ t, a * z t + (b - a) * sat (x t) = 0 → |z t| ≤ |b - a| / |a| := by
    intro t ht
    have ha : 0 < |a| := abs_pos.mpr (a_ne_zero hab)
    rw [le_div_iff₀ ha]
    have h1 : |a * z t| = |(b - a) * sat (x t)| := by
      have heq : a * z t = -((b - a) * sat (x t)) := by linarith
      rw [heq, abs_neg]
    rw [abs_mul, abs_mul] at h1
    have hsat := abs_sat_le_one (x t)
    nlinarith [abs_nonneg (b - a)]
  obtain ⟨tmax, _, hmax_icc⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hz_cont.continuousOn
  have hmax_all : ∀ t, z t ≤ z tmax := by
    intro t
    obtain ⟨s, hs, hzs⟩ := hshift t
    rw [← hzs]
    exact hmax_icc hs
  have hmax_crit : a * z tmax + (b - a) * sat (x tmax) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax_all) (hz_deriv tmax)
  have hmax_le : z tmax ≤ |b - a| / |a| := (abs_le.mp (hcrit tmax hmax_crit)).2
  obtain ⟨tmin, _, hmin_icc⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hz_cont.continuousOn
  have hmin_all : ∀ t, z tmin ≤ z t := by
    intro t
    obtain ⟨s, hs, hzs⟩ := hshift t
    rw [← hzs]
    exact hmin_icc hs
  have hmin_crit : a * z tmin + (b - a) * sat (x tmin) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmin_all) (hz_deriv tmin)
  have hmin_ge : -(|b - a| / |a|) ≤ z tmin := (abs_le.mp (hcrit tmin hmin_crit)).1
  intro t
  rw [abs_le]
  exact ⟨le_trans hmin_ge (hmin_all t), le_trans (hmax_all t) hmax_le⟩

private lemma sub_pos_of_pos_at_zero {a b μ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsPeriodicSol a b μ x₁) (hx₂ : IsPeriodicSol a b μ x₂)
    (h0 : x₁ 0 < x₂ 0) : ∀ t, 0 < x₂ t - x₁ t := by
  let w : ℝ → ℝ := fun t => x₂ t - x₁ t
  let w' : ℝ → ℝ := fun t => a * w t + (b - a) * (sat (x₂ t) - sat (x₁ t))
  have hw : ∀ t, HasDerivAt w (w' t) t := by
    intro t
    exact ((hx₂.1 t).sub (hx₁.1 t)).congr_deriv (by simp only [w, w']; ring)
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  let L : ℝ := |a| + |b - a|
  have hbound : ∀ t, |w t * w' t| ≤ L * (w t) ^ 2 := by
    intro t
    have hw'_le : |w' t| ≤ L * |w t| := by
      have h1 : |w' t| ≤ |a * w t| + |(b - a) * (sat (x₂ t) - sat (x₁ t))| := abs_add_le _ _
      rw [abs_mul, abs_mul] at h1
      have h2 := abs_sat_sub_le (x₂ t) (x₁ t)
      have h3 : |b - a| * |sat (x₂ t) - sat (x₁ t)| ≤ |b - a| * |w t| :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      simp only [L]
      linarith
    rw [abs_mul]
    have h4 : |w t| * |w' t| ≤ |w t| * (L * |w t|) :=
      mul_le_mul_of_nonneg_left hw'_le (abs_nonneg _)
    calc |w t| * |w' t| ≤ |w t| * (L * |w t|) := h4
      _ = L * |w t| ^ 2 := by ring
      _ = L * (w t) ^ 2 := by rw [sq_abs]
  let F : ℝ → ℝ := fun t => Real.exp (-2 * L * t) * (w t) ^ 2
  have hF_deriv : ∀ t, HasDerivAt F
      (Real.exp (-2 * L * t) * (2 * w t * w' t - 2 * L * (w t) ^ 2)) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (-2 * L * s))
        (Real.exp (-2 * L * t) * (-2 * L * 1)) t :=
      ((hasDerivAt_id t).const_mul (-2 * L)).exp
    have hsq : HasDerivAt (fun s => (w s) ^ 2) (2 * w t ^ (2 - 1) * w' t) t :=
      (hw t).pow 2
    exact (he.mul hsq).congr_deriv (by ring)
  have hF_anti : Antitone F := antitone_of_deriv_nonpos
    (fun t => (hF_deriv t).differentiableAt)
    (fun t => by
      rw [(hF_deriv t).deriv]
      have hb := (abs_le.mp (hbound t)).2
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith))
  let G : ℝ → ℝ := fun t => Real.exp (2 * L * t) * (w t) ^ 2
  have hG_deriv : ∀ t, HasDerivAt G
      (Real.exp (2 * L * t) * (2 * w t * w' t + 2 * L * (w t) ^ 2)) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (2 * L * s))
        (Real.exp (2 * L * t) * (2 * L * 1)) t :=
      ((hasDerivAt_id t).const_mul (2 * L)).exp
    have hsq : HasDerivAt (fun s => (w s) ^ 2) (2 * w t ^ (2 - 1) * w' t) t :=
      (hw t).pow 2
    exact (he.mul hsq).congr_deriv (by ring)
  have hG_mono : Monotone G := monotone_of_deriv_nonneg
    (fun t => (hG_deriv t).differentiableAt)
    (fun t => by
      rw [(hG_deriv t).deriv]
      have hb := (abs_le.mp (hbound t)).1
      exact mul_nonneg (Real.exp_nonneg _) (by linarith))
  have hw_ne : ∀ t, w t ≠ 0 := by
    intro t₀ ht0
    have hw0_pos : 0 < (w 0) ^ 2 := by
      have : 0 < w 0 := sub_pos.mpr h0
      positivity
    rcases le_total t₀ 0 with hle | hge
    · have h1 : F 0 ≤ F t₀ := hF_anti hle
      have h2 : F t₀ = 0 := by simp [F, ht0]
      have h3 : F 0 = (w 0) ^ 2 := by simp [F]
      linarith
    · have h1 : G 0 ≤ G t₀ := hG_mono hge
      have h2 : G t₀ = 0 := by simp [G, ht0]
      have h3 : G 0 = (w 0) ^ 2 := by simp [G]
      linarith
  exact continuous_gt_of_ne hw_cont hw_ne (sub_pos.mpr h0)

private lemma eq_zero_on_Icc_of_Ioo {f : ℝ → ℝ} {u v : ℝ}
    (hf : Continuous f) (huv : u < v) (h : ∀ t ∈ Set.Ioo u v, f t = 0) :
    ∀ t ∈ Set.Icc u v, f t = 0 := by
  have hcl : Set.Icc u v ⊆ {t : ℝ | f t = 0} := by
    rw [← closure_Ioo huv.ne]
    exact closure_minimal h (isClosed_eq hf continuous_const)
  intro t ht
  exact hcl ht

private lemma integral_le_sub_of_le_one {f : ℝ → ℝ} {u v : ℝ}
    (hf : Continuous f) (huv : u ≤ v) (h1 : ∀ t, f t ≤ 1) :
    ∫ t in u..v, f t ≤ v - u := by
  calc ∫ t in u..v, f t ≤ ∫ _ in u..v, (1 : ℝ) :=
        intervalIntegral.integral_mono_on huv (hf.intervalIntegrable u v)
          intervalIntegrable_const (fun t _ => h1 t)
    _ = v - u := by simp

private lemma integral_eq_zero_of_eq_zero_on_Icc {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (h0 : ∀ t ∈ Set.Icc u v, f t = 0) :
    ∫ t in u..v, f t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
    (fun t ht => h0 t (by rwa [Set.uIcc_of_le huv] at ht))]
  simp

private lemma large_mu_subsingleton {a b μ : ℝ} (hab : a * b < 0)
    (hμ : (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) < μ) :
    (periodicInits a b μ).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  wlog hlt : p₁ < p₂ generalizing p₁ p₂
  · exact this hp₂ hp₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨x₁, hx₁, rfl⟩ := hp₁
  obtain ⟨x₂, hx₂, rfl⟩ := hp₂
  have hw_pos : ∀ t, 0 < x₂ t - x₁ t := sub_pos_of_pos_at_zero hx₁ hx₂ hlt
  have hx₁_cont : Continuous x₁ :=
    continuous_iff_continuousAt.mpr (fun t => (hx₁.1 t).continuousAt)
  have hx₂_cont : Continuous x₂ :=
    continuous_iff_continuousAt.mpr (fun t => (hx₂.1 t).continuousAt)
  let q : ℝ → ℝ := fun t => (sat (x₂ t) - sat (x₁ t)) / (x₂ t - x₁ t)
  have hq_cont : Continuous q := by
    exact ((continuous_sat.comp hx₂_cont).sub (continuous_sat.comp hx₁_cont)).div
      (hx₂_cont.sub hx₁_cont) (fun t => (hw_pos t).ne')
  have hq_nonneg : ∀ t, 0 ≤ q t := fun t =>
    div_nonneg (sub_nonneg.mpr (sat_mono (sub_pos.mp (hw_pos t)).le)) (hw_pos t).le
  have hq_le_one : ∀ t, q t ≤ 1 := fun t =>
    (div_le_one (hw_pos t)).mpr (sat_sub_le (sub_pos.mp (hw_pos t)).le)
  have hq_per : Function.Periodic q (2 * Real.pi) := fun t => by
    simp only [q, hx₁.2 t, hx₂.2 t]
  have hlog_deriv : ∀ t, HasDerivAt (fun s => Real.log (x₂ s - x₁ s)) (a + (b - a) * q t) t := by
    intro t
    have hw_d := (hx₂.1 t).sub (hx₁.1 t)
    have hlog := hw_d.log (hw_pos t).ne'
    exact hlog.congr_deriv (by
      have hwne : x₂ t - x₁ t ≠ 0 := (hw_pos t).ne'
      simp only [Pi.sub_apply, q]
      field_simp
      ring)
  have hint_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), (a + (b - a) * q t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hlog_deriv t)
      ((continuous_const.add (continuous_const.mul hq_cont)).intervalIntegrable 0 (2 * Real.pi))
    have hper_w : x₂ (2 * Real.pi) - x₁ (2 * Real.pi) = x₂ 0 - x₁ 0 := by
      have h1 := hx₁.2 0
      have h2 := hx₂.2 0
      simp only [zero_add] at h1 h2
      rw [h1, h2]
    rw [hftc, hper_w, sub_self]
  let M : ℝ := |b - a| / |a|
  have hM_gt_one : 1 < M := one_lt_ratio hab
  have hM_pos : 0 < M := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hint_q : ∫ t in (0 : ℝ)..(2 * Real.pi), q t = 2 * Real.pi / M := by
    have hsplit : ∫ t in (0 : ℝ)..(2 * Real.pi), (a + (b - a) * q t) =
        (2 * Real.pi) * a + (b - a) * ∫ t in (0 : ℝ)..(2 * Real.pi), q t := by
      have hmul_int : IntervalIntegrable (fun t => (b - a) * q t)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul hq_cont).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add (f := fun _ => a) (g := fun t => (b - a) * q t)
        intervalIntegrable_const hmul_int,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul]
    have hlin : (b - a) * ∫ t in (0 : ℝ)..(2 * Real.pi), q t = -((2 * Real.pi) * a) := by
      linarith
    have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), q t :=
      intervalIntegral.integral_nonneg (by positivity) (fun t _ => hq_nonneg t)
    have habs : |b - a| * ∫ t in (0 : ℝ)..(2 * Real.pi), q t = (2 * Real.pi) * |a| := by
      have h1 := congrArg abs hlin
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hint_nonneg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
      exact h1
    have hba_pos : 0 < |b - a| := by
      rw [abs_sub_eq_add_abs hab]
      linarith [abs_pos.mpr (a_ne_zero hab), abs_pos.mpr (b_ne_zero hab)]
    have ha_pos : 0 < |a| := abs_pos.mpr (a_ne_zero hab)
    simp only [M]
    field_simp
    linarith
  -- Phase-shift linear response y(t) = -(mu / R) * sin(t + phi)
  let R : ℝ := Real.sqrt (a ^ 2 + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hR_le : R ≤ |a| + 1 := by
    have h1 : R ^ 2 ≤ (|a| + 1) ^ 2 := by
      rw [hR_sq]
      nlinarith [abs_nonneg a, sq_abs a]
    nlinarith [abs_nonneg a]
  have haR_abs : |a / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    have h1 : |a| ^ 2 ≤ R ^ 2 := by rw [sq_abs, hR_sq]; linarith
    nlinarith [abs_nonneg a]
  let φ : ℝ := Real.arccos (a / R)
  have hcos_phi : Real.cos φ = a / R :=
    Real.cos_arccos (abs_le.mp haR_abs).1 (abs_le.mp haR_abs).2
  have hsin_phi : Real.sin φ = 1 / R := by
    simp only [φ, Real.sin_arccos]
    have hsub : 1 - (a / R) ^ 2 = (1 / R) ^ 2 := by
      rw [div_pow, div_pow, hR_sq]
      have hne : a ^ 2 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hsub, Real.sqrt_sq (by positivity)]
  let A : ℝ := μ / R
  have hμ_pos : 0 < μ := by
    have hprod : 0 < (|a| + 1) * (M + 1) * M := by
      have : 0 < |a| + 1 := by linarith [abs_nonneg a]
      positivity
    linarith
  have hA_pos : 0 < A := div_pos hμ_pos hR_pos
  have hy_eq : ∀ t, -μ * (a * Real.sin t + Real.cos t) / (a ^ 2 + 1) = -A * Real.sin (t + φ) := by
    intro t
    rw [Real.sin_add, hcos_phi, hsin_phi]
    simp only [A]
    have hRne : R ≠ 0 := hR_pos.ne'
    have hden : a ^ 2 + 1 = R ^ 2 := hR_sq.symm
    rw [hden]
    field_simp
  let δ : ℝ := (M + 1) / A
  have hδ_pos : 0 < δ := div_pos (by linarith) hA_pos
  have hδ_lt_inv : δ < 1 / M := by
    have hRM : R * (M + 1) * M < μ := by
      have h1 : R * ((M + 1) * M) ≤ (|a| + 1) * ((M + 1) * M) :=
        mul_le_mul_of_nonneg_right hR_le (by positivity)
      linarith
    have hMA : (M + 1) * M < A := by
      simp only [A]
      rw [lt_div_iff₀ hR_pos]
      linarith
    simp only [δ]
    rw [div_lt_div_iff₀ hA_pos hM_pos]
    linarith
  have hδ_lt_one : δ < 1 := by
    have hinv : 1 / M < 1 := (div_lt_one hM_pos).mpr hM_gt_one
    linarith
  let c : ℝ := (Real.pi / 2) * δ
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < Real.pi / 2 := by
    simp only [c]
    nlinarith
  let qt : ℝ → ℝ := fun t => q (t - φ)
  have hqt_cont : Continuous qt := hq_cont.comp (continuous_id.sub continuous_const)
  have hqt_le_one : ∀ t, qt t ≤ 1 := fun t => hq_le_one (t - φ)
  have hint_qt : ∫ t in (0 : ℝ)..(2 * Real.pi), qt t = 2 * Real.pi / M := by
    have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), q (t - φ) =
        ∫ u in (0 - φ)..(2 * Real.pi - φ), q u :=
      intervalIntegral.integral_comp_sub_right q φ
    have h2 : ∫ u in (-φ)..((-φ) + 2 * Real.pi), q u =
        ∫ u in (0 : ℝ)..(0 + 2 * Real.pi), q u :=
      hq_per.intervalIntegral_add_eq (-φ) 0
    have h3 : (0 : ℝ) - φ = -φ := by ring
    have h4 : 2 * Real.pi - φ = (-φ) + 2 * Real.pi := by ring
    have h5 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    simp only [qt]
    rw [h1, h3, h4, h2, h5, hint_q]
  have hqt_zero_of_sin : ∀ t, δ < |Real.sin t| → qt t = 0 := by
    intro t hsin
    have hy1 := abs_sub_linear_le hab hx₁ (t - φ)
    have hy2 := abs_sub_linear_le hab hx₂ (t - φ)
    rw [hy_eq (t - φ), sub_add_cancel] at hy1 hy2
    have hAy : M + 1 < |-A * Real.sin t| := by
      rw [abs_mul, abs_neg, abs_of_pos hA_pos]
      have hmul : A * δ = M + 1 := mul_div_cancel₀ (M + 1) hA_pos.ne'
      nlinarith
    have hsat_eq : sat (x₂ (t - φ)) = sat (x₁ (t - φ)) := by
      rcases lt_or_ge (-A * Real.sin t) 0 with hneg | hpos
      · rw [abs_of_neg hneg] at hAy
        have hx1_le : x₁ (t - φ) ≤ -1 := by
          linarith [(abs_le.mp hy1).2]
        have hx2_le : x₂ (t - φ) ≤ -1 := by
          linarith [(abs_le.mp hy2).2]
        rw [sat_eq_neg_one_of_le_neg_one hx2_le, sat_eq_neg_one_of_le_neg_one hx1_le]
      · rw [abs_of_nonneg hpos] at hAy
        have hx1_ge : 1 ≤ x₁ (t - φ) := by
          linarith [(abs_le.mp hy1).1]
        have hx2_ge : 1 ≤ x₂ (t - φ) := by
          linarith [(abs_le.mp hy2).1]
        rw [sat_eq_one_of_one_le hx2_ge, sat_eq_one_of_one_le hx1_ge]
    simp only [qt, q, hsat_eq, sub_self, zero_div]
  have hsin_gt_Ioo1 : ∀ t ∈ Set.Ioo c (Real.pi - c), δ < |Real.sin t| := by
    intro t ht
    have h2pi_c : (2 / Real.pi) * c = δ := by
      simp only [c]
      field_simp
    rcases le_total t (Real.pi / 2) with hle | hge
    · have hj := Real.mul_le_sin (by linarith [ht.1]) hle
      have hgt : δ < Real.sin t := by
        have hmul : (2 / Real.pi) * c < (2 / Real.pi) * t :=
          mul_lt_mul_of_pos_left ht.1 (by positivity)
        linarith
      exact lt_of_lt_of_le hgt (le_abs_self _)
    · have hs_lo : 0 ≤ Real.pi - t := by linarith [ht.2]
      have hs_hi : Real.pi - t ≤ Real.pi / 2 := by linarith
      have hj := Real.mul_le_sin hs_lo hs_hi
      rw [Real.sin_pi_sub] at hj
      have hgt : δ < Real.sin t := by
        have hmul : (2 / Real.pi) * c < (2 / Real.pi) * (Real.pi - t) :=
          mul_lt_mul_of_pos_left (by linarith [ht.2]) (by positivity)
        linarith
      exact lt_of_lt_of_le hgt (le_abs_self _)
  have hsin_gt_Ioo2 : ∀ t ∈ Set.Ioo (Real.pi + c) (2 * Real.pi - c), δ < |Real.sin t| := by
    intro t ht
    have hu : t - Real.pi ∈ Set.Ioo c (Real.pi - c) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hsin_gt_Ioo1 (t - Real.pi) hu
    have h2 : |Real.sin t| = |Real.sin (t - Real.pi)| := by
      conv_lhs => rw [show t = (t - Real.pi) + Real.pi by ring, Real.sin_add_pi, abs_neg]
    rwa [h2]
  have hzero1 : ∀ t ∈ Set.Icc c (Real.pi - c), qt t = 0 :=
    eq_zero_on_Icc_of_Ioo hqt_cont (by linarith) (fun t ht => hqt_zero_of_sin t (hsin_gt_Ioo1 t ht))
  have hzero2 : ∀ t ∈ Set.Icc (Real.pi + c) (2 * Real.pi - c), qt t = 0 :=
    eq_zero_on_Icc_of_Ioo hqt_cont (by linarith) (fun t ht => hqt_zero_of_sin t (hsin_gt_Ioo2 t ht))
  have hi1 : ∫ t in (0 : ℝ)..c, qt t ≤ c - 0 :=
    integral_le_sub_of_le_one hqt_cont hc_pos.le hqt_le_one
  have hi2 : ∫ t in c..(Real.pi - c), qt t = 0 :=
    integral_eq_zero_of_eq_zero_on_Icc (by linarith) hzero1
  have hi3 : ∫ t in (Real.pi - c)..(Real.pi + c), qt t ≤ (Real.pi + c) - (Real.pi - c) :=
    integral_le_sub_of_le_one hqt_cont (by linarith) hqt_le_one
  have hi4 : ∫ t in (Real.pi + c)..(2 * Real.pi - c), qt t = 0 :=
    integral_eq_zero_of_eq_zero_on_Icc (by linarith) hzero2
  have hi5 : ∫ t in (2 * Real.pi - c)..(2 * Real.pi), qt t ≤ 2 * Real.pi - (2 * Real.pi - c) :=
    integral_le_sub_of_le_one hqt_cont (by linarith) hqt_le_one
  have hsum : ∫ t in (0 : ℝ)..(2 * Real.pi), qt t =
      (∫ t in (0 : ℝ)..c, qt t) + (∫ t in c..(Real.pi - c), qt t) +
      (∫ t in (Real.pi - c)..(Real.pi + c), qt t) +
      (∫ t in (Real.pi + c)..(2 * Real.pi - c), qt t) +
      (∫ t in (2 * Real.pi - c)..(2 * Real.pi), qt t) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) c (Real.pi - c))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi - c))
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi - c) (Real.pi + c))
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi + c))
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi + c) (2 * Real.pi - c))
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi - c))
      (hqt_cont.intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.pi - c) (2 * Real.pi))
    linarith
  have hle_4c : ∫ t in (0 : ℝ)..(2 * Real.pi), qt t ≤ 4 * c := by linarith
  have h4c_lt : 4 * c < 2 * Real.pi / M := by
    have h4c : 4 * c = 2 * Real.pi * δ := by simp only [c]; ring
    rw [h4c]
    have hmul : 2 * Real.pi * δ < 2 * Real.pi * (1 / M) :=
      mul_lt_mul_of_pos_left hδ_lt_inv (by positivity)
    linarith [show 2 * Real.pi * (1 / M) = 2 * Real.pi / M by ring]
  linarith

private lemma large_mu_encard_le_one {a b μ : ℝ} (hab : a * b < 0)
    (hμ : (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) < μ) :
    (limitCycleInits a b μ).encard ≤ 1 := by
  have hsub : (limitCycleInits a b μ).Subsingleton :=
    (large_mu_subsingleton hab hμ).anti (fun _ hp => hp.1)
  rcases (limitCycleInits a b μ).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · simp [hemp]
  · have hsing : limitCycleInits a b μ = {p} := by
      ext q
      exact ⟨fun hq => hsub hq hp, fun hq => by rwa [Set.mem_singleton_iff.mp hq]⟩
    rw [hsing, Set.encard_singleton]

end OMA.Proof_arxiv_2507_06705_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_06705_R1.H1 := by
  intro a b hab
  exact ⟨fun μ hμ hμb => OMA.Proof_arxiv_2507_06705_R1_H1.small_mu_encard_eq_three hab hμ hμb,
    fun μ hμ => OMA.Proof_arxiv_2507_06705_R1_H1.large_mu_encard_le_one hab hμ⟩
