-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_1911_00339_R1

/-!
Proof of `OMA.R_arxiv_1911_00339_R1.H1` for Conjecture 1.3 of Germain, Iwabuchi, and Leger
(arXiv:1911.00339) on backward self-similar radial profiles of the full compressible
Navier-Stokes-Fourier system across all dimensions `d ≥ 1`.

Structure of the proof:
1. Radial ODE Liouville lemmas on `(0, ∞)` for bounded decaying `C¹`/`C²` profiles:
   - `radial_harmonic_liouville`: scalar radial Laplacian `Θ'' + ((d - 1) / r) Θ' = 0` ⇒ `Θ = 0`.
   - `radial_div_const_liouville`: constant radial divergence `U' + ((d - 1) / r) U = C₁` ⇒ `U = 0`.
   - `radial_vector_laplacian_liouville`: vector radial Laplacian
     `U'' + ((d - 1) / r) U' - ((d - 1) / r²) U = 0` ⇒ `U = 0`.
2. Four fundamental physical regimes proved in dependency order:
   - Regime 3 (`U = 0`): static velocity ⇒ constant density and harmonic temperature ⇒ trivial.
   - Regime 2 (`P = c`): vacuum (`c = 0`) uses vector-Laplacian Liouville; incompressible (`c ≠ 0`)
     uses divergence-free Liouville ⇒ static velocity ⇒ Regime 3.
   - Regime 1 (`d ≥ 2` and `r^d P(r) → 0`): monotone mass-flux identity
     `d/dr [r^{d-1} P (r/2 + U)] = (d/2) r^{d-1} P ≥ 0` forces `P = 0` ⇒ Regime 2.
   - Regime 4 (`Θ = 0`): subtracting `U` times Momentum from Energy cancels all transport terms
     via Continuity, leaving nonnegative viscous dissipation `= 0`, which via the exact Lamé
     decomposition identity forces `U = 0` ⇒ Regime 3.
-/

namespace OMA.Proof_arxiv_1911_00339_R1_H1

open Filter Set OMA.S_arxiv_1911_00339
open scoped Topology

/-! ### Part 1: Calculus and asymptotic helpers on `(0, ∞)` -/

private lemma differentiableAt_of_contDiffOn_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ f r :=
  (hf.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hr)

private lemma hasDerivAt_of_contDiffOn_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt f (deriv f r) r :=
  (differentiableAt_of_contDiffOn_one hf hr).hasDerivAt

private lemma contDiffOn_one_of_two {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContDiffOn ℝ 1 f (Ioi 0) :=
  hf.of_le (by norm_num)

private lemma contDiffOn_deriv_of_two {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
  hf.deriv_of_isOpen isOpen_Ioi (by norm_num)

private lemma hasDerivAt_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv f) (deriv (deriv f) r) r :=
  hasDerivAt_of_contDiffOn_one (contDiffOn_deriv_of_two hf) hr

private lemma deriv_eq_zero_of_const_on_Ioi {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ r > 0, f r = c) {r : ℝ} (hr : 0 < r) :
    deriv f r = 0 :=
  ((hasDerivAt_const r c).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) hf)).deriv

private lemma deriv_eq_zero_of_eq_zero_on_Ioi {f : ℝ → ℝ}
    (hf : ∀ r > 0, f r = 0) {r : ℝ} (hr : 0 < r) :
    deriv f r = 0 :=
  deriv_eq_zero_of_const_on_Ioi hf hr

private lemma deriv_eq_of_eq_on_Ioi {f g : ℝ → ℝ}
    (hfg : ∀ r > 0, f r = g r) {r : ℝ} (hr : 0 < r) :
    deriv f r = deriv g r :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hr) hfg)

private lemma eq_const_of_hasDerivAt_zero_on_Ioi {f : ℝ → ℝ}
    (hf : ∀ r > 0, HasDerivAt f 0 r) :
    ∀ r > 0, f r = f 1 := by
  intro r hr
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Icc r 1) := fun x hx =>
      (hf x (lt_of_lt_of_le hr hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo r 1, HasDerivAt f 0 x := fun x hx => hf x (lt_trans hr hx.1)
    rcases exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hdiff with ⟨c, _, hc⟩
    have hne : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hsub : f 1 - f r = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  · rfl
  · have hcont : ContinuousOn f (Icc 1 r) := fun x hx =>
      (hf x (lt_of_lt_of_le one_pos hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo 1 r, HasDerivAt f 0 x := fun x hx => hf x (lt_trans one_pos hx.1)
    rcases exists_hasDerivAt_eq_slope f (fun _ => 0) hgt hcont hdiff with ⟨c, _, hc⟩
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have hsub : f r - f 1 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

private lemma monotoneOn_of_hasDerivAt_nonneg_on_Ioi {f f' : ℝ → ℝ}
    (hf : ∀ r > 0, HasDerivAt f (f' r) r) (hnonneg : ∀ r > 0, 0 ≤ f' r) :
    ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → f a ≤ f b := by
  intro a b ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Icc a b) := fun x hx =>
      (hf x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x := fun x hx => hf x (lt_trans ha hx.1)
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont hdiff with ⟨c, hc, hslope⟩
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hfc : 0 ≤ f' c := hnonneg c (lt_trans ha hc.1)
    have hdiv : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hfc
    have hsub : 0 ≤ f b - f a := by
      have := mul_nonneg hdiv hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    linarith

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {a b r : ℝ}
    (h : HasDerivAt f a r) (hab : a = b) : HasDerivAt f b r :=
  hab ▸ h

private lemma hasDerivAt_pow_pred {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s ^ (d - 1)) (((d : ℝ) - 1) / r * r ^ (d - 1)) r := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.sub_self, pow_zero, Nat.cast_one, sub_self, zero_div, zero_mul]
    exact hasDerivAt_const r (1 : ℝ)
  · have hpow := hasDerivAt_pow (d - 1) r
    refine hasDerivAt_of_eq hpow ?_
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hpow_eq : r ^ (d - 1) = r ^ (d - 1 - 1) * r := by
      conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ]
    rw [hpow_eq, Nat.cast_sub hd, Nat.cast_one]
    field_simp [hr0]

private lemma tendsto_zero_of_tendsto_mul_r {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun r : ℝ => r * f r) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hmul : Tendsto (fun r : ℝ => (r * f r) * r⁻¹) atTop (𝓝 (L * 0)) :=
    hf.mul tendsto_inv_atTop_zero
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := by linarith
  field_simp [hr0]

private lemma tendsto_zero_of_tendsto_mul_r_sq {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun r : ℝ => r ^ 2 * f r) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hmul : Tendsto (fun r : ℝ => (r ^ 2 * f r) * (r⁻¹ * r⁻¹)) atTop (𝓝 (L * (0 * 0))) :=
    hf.mul (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero)
  simp only [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := by linarith
  field_simp [hr0]

private lemma tendsto_inv_pow_atTop_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun r : ℝ => (r ^ k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))

private lemma eq_zero_of_const_eq_tendsto_zero {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ r > 0, f r = c) (hlim : Tendsto f atTop (𝓝 0)) :
    c = 0 := by
  have hc : Tendsto f atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact (hf r (by linarith)).symm
  exact tendsto_nhds_unique hc hlim

private lemma eq_zero_of_bounded_div_pow {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} {C : ℝ}
    (hbdd : BoundedOnPos f) (hf : ∀ r > 0, f r = C / r ^ k) :
    C = 0 := by
  by_contra hC
  rcases hbdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f 1)) (hM 1 one_pos)
  let α : ℝ := |C|
  have hα : 0 < α := abs_pos.mpr hC
  let r : ℝ := min (1 / 2) (α / (2 * (M + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hα (by linarith))
  have hr_le_one : r ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hr_le_α : r ≤ α / (2 * (M + 1)) := min_le_right _ _
  have hpow_le : r ^ k ≤ r := by
    calc r ^ k ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le_one hk
      _ = r := pow_one r
  have hpow_pos : 0 < r ^ k := pow_pos hr_pos k
  have hfr := hM r hr_pos
  rw [hf r hr_pos, abs_div, abs_of_pos hpow_pos] at hfr
  have h1 : α ≤ M * r ^ k := (div_le_iff₀ hpow_pos).mp hfr
  have h2 : M * r ^ k ≤ M * r := mul_le_mul_of_nonneg_left hpow_le hM0
  have h3 : M * r ≤ M * (α / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hr_le_α hM0
  have h4 : M * (α / (2 * (M + 1))) < α := by
    rw [show M * (α / (2 * (M + 1))) = (M / (2 * (M + 1))) * α by ring]
    have hfrac : M / (2 * (M + 1)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    nlinarith
  linarith

/-! ### Part 2: Radial ODE Liouville lemmas -/

private lemma radial_harmonic_liouville {d : ℕ} (hd : 1 ≤ d) {Θ : ℝ → ℝ}
    (hΘ2 : ContDiffOn ℝ 2 Θ (Ioi 0)) (hbdd : BoundedOnPos Θ)
    (hlim : Tendsto Θ atTop (𝓝 0))
    (hode : ∀ r > 0, deriv (deriv Θ) r + ((d : ℝ) - 1) / r * deriv Θ r = 0) :
    ∀ r > 0, Θ r = 0 := by
  have hΘ1 : ContDiffOn ℝ 1 Θ (Ioi 0) := contDiffOn_one_of_two hΘ2
  let g : ℝ → ℝ := fun s => s ^ (d - 1) * deriv Θ s
  have hg_deriv : ∀ r > 0, HasDerivAt g 0 r := by
    intro r hr
    have hmul := (hasDerivAt_pow_pred hd hr).mul (hasDerivAt_deriv_of_contDiffOn_two hΘ2 hr)
    refine hasDerivAt_of_eq hmul ?_
    have h := hode r hr
    calc ((d : ℝ) - 1) / r * r ^ (d - 1) * deriv Θ r + r ^ (d - 1) * deriv (deriv Θ) r
        = r ^ (d - 1) * (deriv (deriv Θ) r + ((d : ℝ) - 1) / r * deriv Θ r) := by ring
      _ = 0 := by rw [h, mul_zero]
  let C₁ : ℝ := g 1
  have hg_const : ∀ r > 0, r ^ (d - 1) * deriv Θ r = C₁ :=
    eq_const_of_hasDerivAt_zero_on_Ioi hg_deriv
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hderiv_eq : ∀ r > 0, deriv Θ r = C₁ := by
      intro r hr
      simpa using hg_const r hr
    let h : ℝ → ℝ := fun s => Θ s - C₁ * s
    have hh_deriv : ∀ r > 0, HasDerivAt h 0 r := by
      intro r hr
      have hsub := (hasDerivAt_of_contDiffOn_one hΘ1 hr).sub
        ((hasDerivAt_id r).const_mul C₁)
      refine hasDerivAt_of_eq hsub ?_
      rw [hderiv_eq r hr]
      ring
    let C₂ : ℝ := h 1
    have hΘ_eq : ∀ r > 0, Θ r = C₁ * r + C₂ := by
      intro r hr
      have := eq_const_of_hasDerivAt_zero_on_Ioi hh_deriv r hr
      dsimp only [h] at this
      linarith
    have hC₁ : C₁ = 0 := by
      have hlim_div : Tendsto (fun r : ℝ => (Θ r - C₂) * r⁻¹) atTop (𝓝 0) := by
        simpa using (hlim.sub tendsto_const_nhds).mul tendsto_inv_atTop_zero
      refine eq_zero_of_const_eq_tendsto_zero (f := fun r => (Θ r - C₂) * r⁻¹) ?_ hlim_div
      intro r hr
      rw [hΘ_eq r hr]
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp [hr0]
      ring
    have hΘ_c : ∀ r > 0, Θ r = C₂ := by
      intro r hr
      rw [hΘ_eq r hr, hC₁, zero_mul, zero_add]
    have hC₂ : C₂ = 0 := eq_zero_of_const_eq_tendsto_zero hΘ_c hlim
    intro r hr
    rw [hΘ_c r hr, hC₂]
  · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd3
    · have hderiv_eq : ∀ r > 0, deriv Θ r = C₁ * r⁻¹ := by
        intro r hr
        have h := hg_const r hr
        simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h
        rw [eq_mul_inv_iff_mul_eq₀ (ne_of_gt hr), mul_comm]
        exact h
      let h : ℝ → ℝ := fun s => Θ s - C₁ * Real.log s
      have hh_deriv : ∀ r > 0, HasDerivAt h 0 r := by
        intro r hr
        have hsub := (hasDerivAt_of_contDiffOn_one hΘ1 hr).sub
          ((Real.hasDerivAt_log (ne_of_gt hr)).const_mul C₁)
        refine hasDerivAt_of_eq hsub ?_
        rw [hderiv_eq r hr]
        ring
      let C₂ : ℝ := h 1
      have hΘ_eq : ∀ r > 0, Θ r = C₁ * Real.log r + C₂ := by
        intro r hr
        have := eq_const_of_hasDerivAt_zero_on_Ioi hh_deriv r hr
        dsimp only [h] at this
        linarith
      have hC₁ : C₁ = 0 := by
        by_contra hne
        rcases hbdd with ⟨M, hM⟩
        have hM0 : 0 ≤ M := le_trans (abs_nonneg (Θ 1)) (hM 1 one_pos)
        have hpos : 0 < |C₁| := abs_pos.mpr hne
        let x : ℝ := (M + |C₂| + 1) / |C₁|
        let r : ℝ := Real.exp x
        have hr_pos : 0 < r := Real.exp_pos x
        have hbound := hM r hr_pos
        rw [hΘ_eq r hr_pos, Real.log_exp] at hbound
        have hx_nonneg : 0 ≤ x := div_nonneg (by positivity) hpos.le
        have hmul_abs : |C₁ * x| = M + |C₂| + 1 := by
          rw [abs_mul, abs_of_nonneg hx_nonneg]
          dsimp only [x]
          field_simp [hpos.ne']
        have htri : |C₁ * x| ≤ |C₁ * x + C₂| + |C₂| := by
          have := abs_add_le (C₁ * x + C₂) (-C₂)
          simpa [abs_neg] using this
        linarith
      have hΘ_c : ∀ r > 0, Θ r = C₂ := by
        intro r hr
        rw [hΘ_eq r hr, hC₁, zero_mul, zero_add]
      have hC₂ : C₂ = 0 := eq_zero_of_const_eq_tendsto_zero hΘ_c hlim
      intro r hr
      rw [hΘ_c r hr, hC₂]
    · let k : ℕ := d - 2
      have hk : 1 ≤ k := by omega
      have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hderiv_eq : ∀ r > 0, deriv Θ r = C₁ / r ^ (k + 1) := by
        intro r hr
        have h := hg_const r hr
        have hd_eq : d - 1 = k + 1 := by omega
        rw [hd_eq] at h
        rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hr)), mul_comm]
        exact h
      let h : ℝ → ℝ := fun s => Θ s + (C₁ / (k : ℝ)) * (s ^ k)⁻¹
      have hh_deriv : ∀ r > 0, HasDerivAt h 0 r := by
        intro r hr
        have hr0 : r ≠ 0 := ne_of_gt hr
        have hpow_ne : r ^ k ≠ 0 := pow_ne_zero k hr0
        have hinv := ((hasDerivAt_pow k r).inv hpow_ne).const_mul (C₁ / (k : ℝ))
        have hadd := (hasDerivAt_of_contDiffOn_one hΘ1 hr).add hinv
        refine hasDerivAt_of_eq hadd ?_
        rw [hderiv_eq r hr]
        have hpow_k : r ^ k = r ^ (k - 1) * r := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have hpow_k1 : r ^ (k + 1) = r ^ (k - 1) * r * r := by
          rw [pow_succ, hpow_k]
        rw [hpow_k1, hpow_k]
        have hrk1 : r ^ (k - 1) ≠ 0 := pow_ne_zero _ hr0
        field_simp [hkr, hr0, hrk1]
        ring
      let C₂ : ℝ := h 1
      have hΘ_eq : ∀ r > 0, Θ r = C₂ - (C₁ / (k : ℝ)) * (r ^ k)⁻¹ := by
        intro r hr
        have := eq_const_of_hasDerivAt_zero_on_Ioi hh_deriv r hr
        dsimp only [h] at this
        linarith
      have hC₂ : C₂ = 0 := by
        have hlim2 : Tendsto Θ atTop (𝓝 C₂) := by
          have hsub : Tendsto (fun r : ℝ => C₂ - (C₁ / (k : ℝ)) * (r ^ k)⁻¹) atTop
              (𝓝 (C₂ - (C₁ / (k : ℝ)) * 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_pow_atTop_zero hk))
          simp only [mul_zero, sub_zero] at hsub
          refine hsub.congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
          exact (hΘ_eq r (by linarith)).symm
        exact tendsto_nhds_unique hlim2 hlim
      have hΘ_div : ∀ r > 0, Θ r = (-(C₁ / (k : ℝ))) / r ^ k := by
        intro r hr
        rw [hΘ_eq r hr, hC₂]
        ring
      have hcoef : -(C₁ / (k : ℝ)) = 0 := eq_zero_of_bounded_div_pow hk hbdd hΘ_div
      intro r hr
      rw [hΘ_div r hr, hcoef, zero_div]

private lemma radial_div_const_liouville {d : ℕ} (hd : 1 ≤ d) {U : ℝ → ℝ}
    (hU1 : ContDiffOn ℝ 1 U (Ioi 0)) (hbdd : BoundedOnPos U)
    (hlim : Tendsto U atTop (𝓝 0)) {C₁ : ℝ}
    (hdiv : ∀ r > 0, deriv U r + ((d : ℝ) - 1) / r * U r = C₁) :
    ∀ r > 0, U r = 0 := by
  have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let v : ℝ → ℝ := fun s => s ^ (d - 1) * U s - (C₁ / (d : ℝ)) * s ^ d
  have hv_deriv : ∀ r > 0, HasDerivAt v 0 r := by
    intro r hr
    have h1 := (hasDerivAt_pow_pred hd hr).mul (hasDerivAt_of_contDiffOn_one hU1 hr)
    have h2 := (hasDerivAt_pow d r).const_mul (C₁ / (d : ℝ))
    have hsub := h1.sub h2
    refine hasDerivAt_of_eq hsub ?_
    have h := hdiv r hr
    have hstep : C₁ / (d : ℝ) * ((d : ℝ) * r ^ (d - 1)) = C₁ * r ^ (d - 1) := by
      field_simp [hdr]
    rw [hstep]
    calc ((d : ℝ) - 1) / r * r ^ (d - 1) * U r + r ^ (d - 1) * deriv U r -
            C₁ * r ^ (d - 1)
        = r ^ (d - 1) * (deriv U r + ((d : ℝ) - 1) / r * U r - C₁) := by ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  let C₂ : ℝ := v 1
  have hv_const : ∀ r > 0, r ^ (d - 1) * U r - (C₁ / (d : ℝ)) * r ^ d = C₂ :=
    eq_const_of_hasDerivAt_zero_on_Ioi hv_deriv
  have hU_eq : ∀ r > 0, U r = (C₁ / (d : ℝ)) * r + C₂ / r ^ (d - 1) := by
    intro r hr
    have h := hv_const r hr
    have hpow_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hr)
    have hpow_d : r ^ d = r ^ (d - 1) * r := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hpow_d] at h
    have hmul : r ^ (d - 1) * U r = (C₁ / (d : ℝ)) * (r ^ (d - 1) * r) + C₂ := by linarith
    calc U r = (r ^ (d - 1) * U r) / r ^ (d - 1) := by field_simp [hpow_ne]
      _ = ((C₁ / (d : ℝ)) * (r ^ (d - 1) * r) + C₂) / r ^ (d - 1) := by rw [hmul]
      _ = (C₁ / (d : ℝ)) * r + C₂ / r ^ (d - 1) := by field_simp [hpow_ne]
  have hC₁ : C₁ = 0 := by
    have hlim_lhs : Tendsto (fun r : ℝ => U r * r⁻¹) atTop (𝓝 0) := by
      simpa using hlim.mul tendsto_inv_atTop_zero
    have hlim_rhs : Tendsto (fun r : ℝ => U r * r⁻¹) atTop (𝓝 (C₁ / (d : ℝ))) := by
      have hadd : Tendsto (fun r : ℝ => C₁ / (d : ℝ) + C₂ * (r ^ d)⁻¹) atTop
          (𝓝 (C₁ / (d : ℝ) + C₂ * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_pow_atTop_zero hd))
      simp only [mul_zero, add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := by linarith
      have hr0 : r ≠ 0 := ne_of_gt hr_pos
      have hpow_d : r ^ d = r ^ (d - 1) * r := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hU_eq r hr_pos, hpow_d]
      have hpow_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr0
      field_simp [hr0, hpow_ne]
    have hdiv0 : C₁ / (d : ℝ) = 0 := tendsto_nhds_unique hlim_rhs hlim_lhs
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hdr
  have hU_rem : ∀ r > 0, U r = C₂ / r ^ (d - 1) := by
    intro r hr
    rw [hU_eq r hr, hC₁, zero_div, zero_mul, zero_add]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hU_c : ∀ r > 0, U r = C₂ := by
      intro r hr
      simpa using hU_rem r hr
    have hC₂ : C₂ = 0 := eq_zero_of_const_eq_tendsto_zero hU_c hlim
    intro r hr
    rw [hU_c r hr, hC₂]
  · have hC₂ : C₂ = 0 := eq_zero_of_bounded_div_pow (by omega : 1 ≤ d - 1) hbdd hU_rem
    intro r hr
    rw [hU_rem r hr, hC₂, zero_div]

private lemma radial_vector_laplacian_liouville {d : ℕ} (hd : 1 ≤ d) {U : ℝ → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (Ioi 0)) (hbdd : BoundedOnPos U)
    (hlim : Tendsto U atTop (𝓝 0))
    (hode : ∀ r > 0, deriv (deriv U) r + ((d : ℝ) - 1) / r * deriv U r -
      ((d : ℝ) - 1) / r ^ 2 * U r = 0) :
    ∀ r > 0, U r = 0 := by
  have hU1 : ContDiffOn ℝ 1 U (Ioi 0) := contDiffOn_one_of_two hU2
  let w : ℝ → ℝ := fun s => deriv U s + ((d : ℝ) - 1) / s * U s
  have hw_deriv : ∀ r > 0, HasDerivAt w 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hinv : HasDerivAt (fun s : ℝ => ((d : ℝ) - 1) / s) (-((d : ℝ) - 1) / r ^ 2) r := by
      have h := (hasDerivAt_inv hr0).const_mul ((d : ℝ) - 1)
      have hfun : (fun s : ℝ => ((d : ℝ) - 1) * s⁻¹) = (fun s : ℝ => ((d : ℝ) - 1) / s) := by
        ext s
        rw [div_eq_mul_inv]
      rw [hfun] at h
      refine hasDerivAt_of_eq h ?_
      ring
    have hadd := (hasDerivAt_deriv_of_contDiffOn_two hU2 hr).add
      (hinv.mul (hasDerivAt_of_contDiffOn_one hU1 hr))
    refine hasDerivAt_of_eq hadd ?_
    have h := hode r hr
    linear_combination h
  have hw_const : ∀ r > 0, deriv U r + ((d : ℝ) - 1) / r * U r = w 1 :=
    eq_const_of_hasDerivAt_zero_on_Ioi hw_deriv
  exact radial_div_const_liouville hd hU1 hbdd hlim hw_const

/-! ### Part 3: The four physical regimes -/

private lemma trivial_of_static_velocity {p : Params} {P U Θ : ℝ → ℝ}
    (hadm : AdmissibleProfile P U Θ)
    (hdec : HasSelfSimilarDecay P U Θ)
    (hode : SolvesBackwardSelfSimilarODE p P U Θ)
    (hU : ∀ r > 0, U r = 0) :
    (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c := by
  rcases hadm with ⟨_, hP1, _, hΘ2, _, _, _, hΘ_bdd, _⟩
  rcases hdec with ⟨_, _, _, _, _, hΘ_decay⟩
  have hΘ_lim : Tendsto Θ atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_r_sq hΘ_decay
  have hΘ1 : ContDiffOn ℝ 1 Θ (Ioi 0) := contDiffOn_one_of_two hΘ2
  have hU' : ∀ r > 0, deriv U r = 0 := fun r hr => deriv_eq_zero_of_eq_zero_on_Ioi hU hr
  have hU'' : ∀ r > 0, deriv (deriv U) r = 0 := fun r hr => deriv_eq_zero_of_eq_zero_on_Ioi hU' hr
  have hP_deriv0 : ∀ r > 0, HasDerivAt P 0 r := by
    intro r hr
    have hcont := (hode r hr).1
    rw [hU r hr, hU' r hr] at hcont
    have hP'0 : deriv P r = 0 := by
      have hmul : (1 / 2 : ℝ) * r * deriv P r = 0 := by linarith
      have hr2 : (1 / 2 : ℝ) * r ≠ 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr2
    rw [← hP'0]
    exact hasDerivAt_of_contDiffOn_one hP1 hr
  let c : ℝ := P 1
  have hP_const : ∀ r > 0, P r = c := eq_const_of_hasDerivAt_zero_on_Ioi hP_deriv0
  have hPRΘ_deriv0 : ∀ r > 0, HasDerivAt (fun s => P s * p.R * Θ s) 0 r := by
    intro r hr
    have hmom := (hode r hr).2.1
    have hPU' : deriv (fun s => P s * U s) r = 0 :=
      deriv_eq_zero_of_eq_zero_on_Ioi (fun s hs => by rw [hU s hs, mul_zero]) hr
    have hPU2' : deriv (fun s => P s * U s ^ 2) r = 0 :=
      deriv_eq_zero_of_eq_zero_on_Ioi (fun s hs => by rw [hU s hs]; ring) hr
    rw [hU r hr, hU' r hr, hU'' r hr, hPU', hPU2'] at hmom
    have hder0 : deriv (fun s => P s * p.R * Θ s) r = 0 := by linarith
    have hdiff : HasDerivAt (fun s => P s * p.R * Θ s)
        (deriv (fun s => P s * p.R * Θ s) r) r := by
      have h1 := (hasDerivAt_of_contDiffOn_one hP1 hr).mul_const p.R
      exact (h1.mul (hasDerivAt_of_contDiffOn_one hΘ1 hr)).differentiableAt.hasDerivAt
    rwa [hder0] at hdiff
  let K : ℝ := P 1 * p.R * Θ 1
  have hPRΘ_const : ∀ r > 0, P r * p.R * Θ r = K :=
    eq_const_of_hasDerivAt_zero_on_Ioi hPRΘ_deriv0
  have hK0 : K = 0 := by
    have hlim_prod : Tendsto (fun r : ℝ => P r * p.R * Θ r) atTop (𝓝 0) := by
      have hlim_c : Tendsto (fun r : ℝ => c * p.R * Θ r) atTop (𝓝 (c * p.R * 0)) :=
        (tendsto_const_nhds.mul hΘ_lim)
      rw [mul_zero] at hlim_c
      refine hlim_c.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [hP_const r (by linarith)]
    exact eq_zero_of_const_eq_tendsto_zero hPRΘ_const hlim_prod
  have hPΘ0 : ∀ r > 0, P r * Θ r = 0 := by
    intro r hr
    have h := hPRΘ_const r hr
    rw [hK0] at h
    have hmul : (P r * Θ r) * p.R = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right p.hR.ne'
  have hΘ_harm : ∀ r > 0, deriv (deriv Θ) r + ((p.d : ℝ) - 1) / r * deriv Θ r = 0 := by
    intro r hr
    have hener := (hode r hr).2.2
    dsimp only at hener
    have hPE0 : ∀ s > 0, P s * (U s ^ 2 / 2 + p.C_V * Θ s) = 0 := by
      intro s hs
      rw [hU s hs]
      have h := hPΘ0 s hs
      calc P s * (0 ^ 2 / 2 + p.C_V * Θ s) = p.C_V * (P s * Θ s) := by ring
        _ = 0 := by rw [h, mul_zero]
    have hflux0 : ∀ s > 0,
        U s * P s * (U s ^ 2 / 2 + p.C_V * Θ s) + U s * P s * p.R * Θ s = 0 := by
      intro s hs
      rw [hU s hs]
      ring
    have hPE' : deriv (fun s => P s * (U s ^ 2 / 2 + p.C_V * Θ s)) r = 0 :=
      deriv_eq_zero_of_eq_zero_on_Ioi hPE0 hr
    have hflux' : deriv (fun s =>
        U s * P s * (U s ^ 2 / 2 + p.C_V * Θ s) + U s * P s * p.R * Θ s) r = 0 :=
      deriv_eq_zero_of_eq_zero_on_Ioi hflux0 hr
    rw [hPE0 r hr, hPE', hflux', hflux0 r hr, hU r hr, hU' r hr, hU'' r hr] at hener
    have hκ0 : p.κ * (deriv (deriv Θ) r + ((p.d : ℝ) - 1) / r * deriv Θ r) = 0 := by
      linarith
    exact (mul_eq_zero.mp hκ0).resolve_left p.hκ.ne'
  have hΘ : ∀ r > 0, Θ r = 0 :=
    radial_harmonic_liouville p.hd hΘ2 hΘ_bdd hΘ_lim hΘ_harm
  exact ⟨fun r hr => ⟨hU r hr, hΘ r hr⟩, c, hP_const⟩

private lemma trivial_of_const_density {p : Params} {P U Θ : ℝ → ℝ}
    (hadm : AdmissibleProfile P U Θ)
    (hdec : HasSelfSimilarDecay P U Θ)
    (hode : SolvesBackwardSelfSimilarODE p P U Θ)
    (hconst : ∃ c : ℝ, ∀ r > 0, P r = c) :
    (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c := by
  rcases hconst with ⟨c, hP⟩
  have hadm' := hadm
  have hdec' := hdec
  rcases hadm' with ⟨_, _, hU2, _, _, hU_bdd, _, _, _⟩
  rcases hdec' with ⟨_, _, _, _, hU_decay, _⟩
  have hU_lim : Tendsto U atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_r hU_decay
  have hU : ∀ r > 0, U r = 0 := by
    by_cases hc : c = 0
    · have hP0 : ∀ r > 0, P r = 0 := fun r hr => by rw [hP r hr, hc]
      have hlap : ∀ r > 0, deriv (deriv U) r + ((p.d : ℝ) - 1) / r * deriv U r -
          ((p.d : ℝ) - 1) / r ^ 2 * U r = 0 := by
        intro r hr
        have hmom := (hode r hr).2.1
        have hPU' : deriv (fun s => P s * U s) r = 0 :=
          deriv_eq_zero_of_eq_zero_on_Ioi (fun s hs => by rw [hP0 s hs, zero_mul]) hr
        have hPU2' : deriv (fun s => P s * U s ^ 2) r = 0 :=
          deriv_eq_zero_of_eq_zero_on_Ioi (fun s hs => by rw [hP0 s hs, zero_mul]) hr
        have hPRΘ' : deriv (fun s => P s * p.R * Θ s) r = 0 :=
          deriv_eq_zero_of_eq_zero_on_Ioi (fun s hs => by rw [hP0 s hs]; ring) hr
        rw [hP0 r hr, hPU', hPU2', hPRΘ'] at hmom
        have hvisc0 : (2 * p.μ + p.lam) * (deriv (deriv U) r + ((p.d : ℝ) - 1) / r * deriv U r -
            ((p.d : ℝ) - 1) / r ^ 2 * U r) = 0 := by
          linarith
        exact (mul_eq_zero.mp hvisc0).resolve_left p.hvisc.ne'
      exact radial_vector_laplacian_liouville p.hd hU2 hU_bdd hU_lim hlap
    · have hdiv : ∀ r > 0, deriv U r + ((p.d : ℝ) - 1) / r * U r = 0 := by
        intro r hr
        have hcont := (hode r hr).1
        have hP' : deriv P r = 0 := deriv_eq_zero_of_const_on_Ioi hP hr
        rw [hP r hr, hP'] at hcont
        have hmul : c * (deriv U r + ((p.d : ℝ) - 1) / r * U r) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hc
      exact radial_div_const_liouville p.hd (contDiffOn_one_of_two hU2) hU_bdd hU_lim hdiv
  exact trivial_of_static_velocity hadm hdec hode hU

private lemma trivial_of_fast_decay_density {p : Params} {P U Θ : ℝ → ℝ}
    (hadm : AdmissibleProfile P U Θ)
    (hdec : HasSelfSimilarDecay P U Θ)
    (hode : SolvesBackwardSelfSimilarODE p P U Θ)
    (hd2 : 2 ≤ p.d)
    (hfast : Tendsto (fun r => r ^ p.d * P r) atTop (𝓝 0)) :
    (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c := by
  have hadm' := hadm
  have hdec' := hdec
  rcases hadm' with ⟨hnonneg, hP1, hU2, _, hP_bdd, hU_bdd, _, _, _⟩
  rcases hdec' with ⟨_, _, _, _, hU_decay, _⟩
  have hU1 : ContDiffOn ℝ 1 U (Ioi 0) := contDiffOn_one_of_two hU2
  have hU_lim : Tendsto U atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_r hU_decay
  let F : ℝ → ℝ := fun s => s ^ (p.d - 1) * P s * (s / 2 + U s)
  have hF_deriv : ∀ r > 0, HasDerivAt F ((p.d : ℝ) / 2 * r ^ (p.d - 1) * P r) r := by
    intro r hr
    have hpow := hasDerivAt_pow_pred p.hd hr
    have hP := hasDerivAt_of_contDiffOn_one hP1 hr
    have hU := hasDerivAt_of_contDiffOn_one hU1 hr
    have hlin : HasDerivAt (fun s : ℝ => s / 2 + U s) (1 / 2 + deriv U r) r :=
      ((hasDerivAt_id r).div_const (2 : ℝ)).add hU
    have hprod := (hpow.mul hP).mul hlin
    refine hasDerivAt_of_eq hprod ?_
    have hcont := (hode r hr).1
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hident :
        (((p.d : ℝ) - 1) / r * r ^ (p.d - 1) * P r + r ^ (p.d - 1) * deriv P r) *
          (r / 2 + U r) + r ^ (p.d - 1) * P r * (1 / 2 + deriv U r) =
        (p.d : ℝ) / 2 * r ^ (p.d - 1) * P r +
          r ^ (p.d - 1) * ((1 / 2 : ℝ) * r * deriv P r + deriv P r * U r +
            P r * (deriv U r + ((p.d : ℝ) - 1) / r * U r)) := by
      field_simp [hr0]
      ring
    simp only [Pi.mul_apply]
    rw [hident, hcont, mul_zero, add_zero]
  have hF_mono : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → F a ≤ F b :=
    monotoneOn_of_hasDerivAt_nonneg_on_Ioi hF_deriv fun r hr => by
      have hP0 : 0 ≤ P r := (hnonneg r hr).1
      positivity
  have hF_nonneg : ∀ r > 0, 0 ≤ F r := by
    intro r₀ hr₀
    by_contra hlt
    push Not at hlt
    rcases hP_bdd with ⟨MP, hMP⟩
    rcases hU_bdd with ⟨MU, hMU⟩
    have hMP0 : 0 ≤ MP := le_trans (abs_nonneg (P 1)) (hMP 1 one_pos)
    have hMU0 : 0 ≤ MU := le_trans (abs_nonneg (U 1)) (hMU 1 one_pos)
    let C : ℝ := MP * (1 / 2 + MU) + 1
    have hC_pos : 0 < C := by positivity
    let r : ℝ := min (min r₀ 1) ((-F r₀) / (2 * C))
    have hr_pos : 0 < r := lt_min (lt_min hr₀ one_pos) (div_pos (by linarith) (by linarith))
    have hr_le_r₀ : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_le_one : r ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_le_bound : r ≤ (-F r₀) / (2 * C) := min_le_right _ _
    have hFr_le : F r ≤ F r₀ := hF_mono hr_pos hr_le_r₀
    have habs_Fr : -F r₀ ≤ |F r| := by
      have : F r < 0 := lt_of_le_of_lt hFr_le hlt
      rw [abs_of_neg this]
      linarith
    have hpow_le : r ^ (p.d - 1) ≤ r := by
      calc r ^ (p.d - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le_one (by omega)
        _ = r := pow_one r
    have hlin_abs : |r / 2 + U r| ≤ 1 / 2 + MU := by
      calc |r / 2 + U r| ≤ |r / 2| + |U r| := abs_add_le _ _
        _ = r / 2 + |U r| := by rw [abs_of_pos (by linarith)]
        _ ≤ 1 / 2 + MU := by linarith [hMU r hr_pos]
    have hFr_abs_le : |F r| ≤ r * (MP * (1 / 2 + MU)) := by
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos _)]
      have h1 : r ^ (p.d - 1) * |P r| ≤ r * MP :=
        mul_le_mul hpow_le (hMP r hr_pos) (abs_nonneg _) hr_pos.le
      calc r ^ (p.d - 1) * |P r| * |r / 2 + U r|
          ≤ (r * MP) * (1 / 2 + MU) :=
            mul_le_mul h1 hlin_abs (abs_nonneg _) (mul_nonneg hr_pos.le hMP0)
        _ = r * (MP * (1 / 2 + MU)) := by ring
    have hstrict : r * (MP * (1 / 2 + MU)) < -F r₀ := by
      have hle1 : r * (MP * (1 / 2 + MU)) ≤ r * C := by
        dsimp only [C]
        nlinarith [hr_pos]
      have hle2 : r * C ≤ ((-F r₀) / (2 * C)) * C :=
        mul_le_mul_of_nonneg_right hr_le_bound hC_pos.le
      have heq : ((-F r₀) / (2 * C)) * C = (-F r₀) / 2 := by
        field_simp [hC_pos.ne']
      linarith
    linarith
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hfac : Tendsto (fun r : ℝ => (r ^ p.d * P r) * (1 / 2 + U r * r⁻¹)) atTop
        (𝓝 (0 * (1 / 2 + 0 * 0))) :=
      hfast.mul (tendsto_const_nhds.add (hU_lim.mul tendsto_inv_atTop_zero))
    simp only [mul_zero, add_zero, zero_mul] at hfac
    refine hfac.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : r ≠ 0 := by linarith
    have hpow_d : r ^ p.d = r ^ (p.d - 1) * r := by
      conv_lhs => rw [show p.d = (p.d - 1) + 1 by omega, pow_succ]
    dsimp only [F]
    rw [hpow_d]
    field_simp [hr0]
  have hF_nonpos : ∀ r > 0, F r ≤ 0 := by
    intro r₀ hr₀
    exact ge_of_tendsto hF_lim (eventually_atTop.mpr ⟨r₀, fun r hr => hF_mono hr₀ hr⟩)
  have hF_zero : ∀ r > 0, F r = 0 := fun r hr => le_antisymm (hF_nonpos r hr) (hF_nonneg r hr)
  have hP0 : ∀ r > 0, P r = 0 := by
    intro r hr
    have h0 : deriv F r = 0 := deriv_eq_zero_of_eq_zero_on_Ioi hF_zero hr
    rw [(hF_deriv r hr).deriv] at h0
    have hcoef_pos : 0 < (p.d : ℝ) / 2 * r ^ (p.d - 1) := by
      have hd_pos : (0 : ℝ) < (p.d : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact (mul_eq_zero.mp h0).resolve_left hcoef_pos.ne'
  exact trivial_of_const_density hadm hdec hode ⟨0, hP0⟩

private lemma viscous_dissipation_identity (d : ℕ) (μ lam a b : ℝ) :
    (d : ℝ) * (2 * μ * (a ^ 2 + ((d : ℝ) - 1) * b ^ 2) +
      lam * (a + ((d : ℝ) - 1) * b) ^ 2) =
    (2 * μ + (d : ℝ) * lam) * (a + ((d : ℝ) - 1) * b) ^ 2 +
      2 * μ * ((d : ℝ) - 1) * (a - b) ^ 2 := by
  ring

private lemma trivial_of_zero_temperature {p : Params} {P U Θ : ℝ → ℝ}
    (hadm : AdmissibleProfile P U Θ)
    (hdec : HasSelfSimilarDecay P U Θ)
    (hode : SolvesBackwardSelfSimilarODE p P U Θ)
    (hΘ : ∀ r > 0, Θ r = 0) :
    (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c := by
  have hadm' := hadm
  have hdec' := hdec
  rcases hadm' with ⟨_, hP1, hU2, _, _, _, _, _, _⟩
  rcases hdec' with ⟨_, _, _, _, hU_decay, _⟩
  have hU1 : ContDiffOn ℝ 1 U (Ioi 0) := contDiffOn_one_of_two hU2
  have hU_lim : Tendsto U atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_r hU_decay
  have hΘ' : ∀ r > 0, deriv Θ r = 0 := fun r hr => deriv_eq_zero_of_eq_zero_on_Ioi hΘ hr
  have hΘ'' : ∀ r > 0, deriv (deriv Θ) r = 0 := fun r hr => deriv_eq_zero_of_eq_zero_on_Ioi hΘ' hr
  have hdiss : ∀ r > 0,
      2 * p.μ * (deriv U r ^ 2 + ((p.d : ℝ) - 1) / r ^ 2 * U r ^ 2) +
        p.lam * (deriv U r + ((p.d : ℝ) - 1) / r * U r) ^ 2 = 0 := by
    intro r hr
    have hP := hasDerivAt_of_contDiffOn_one hP1 hr
    have hU := hasDerivAt_of_contDiffOn_one hU1 hr
    have hC := (hode r hr).1
    have hM := (hode r hr).2.1
    have hE := (hode r hr).2.2
    dsimp only at hC hM hE
    have hPU_d : deriv (fun s => P s * U s) r = deriv P r * U r + P r * deriv U r :=
      (hP.mul hU).deriv
    have hU2_hd : HasDerivAt (fun s => U s ^ 2) (2 * U r * deriv U r) r :=
      hasDerivAt_of_eq (hU.pow 2) (by ring)
    have hU3_hd : HasDerivAt (fun s => U s ^ 3) (3 * U r ^ 2 * deriv U r) r :=
      hasDerivAt_of_eq (hU.pow 3) (by ring)
    have hPU2_d : deriv (fun s => P s * U s ^ 2) r =
        deriv P r * U r ^ 2 + P r * (2 * U r * deriv U r) :=
      (hP.mul hU2_hd).deriv
    have hPRΘ_d : deriv (fun s => P s * p.R * Θ s) r = 0 :=
      deriv_eq_zero_of_eq_zero_on_Ioi (fun s hs => by rw [hΘ s hs, mul_zero]) hr
    have hPE_d : deriv (fun s => P s * (U s ^ 2 / 2 + p.C_V * Θ s)) r =
        (deriv P r * U r ^ 2 + P r * (2 * U r * deriv U r)) / 2 := by
      have heq : ∀ s > 0, P s * (U s ^ 2 / 2 + p.C_V * Θ s) = (P s * U s ^ 2) / 2 := by
        intro s hs
        rw [hΘ s hs]
        ring
      rw [deriv_eq_of_eq_on_Ioi heq hr]
      exact ((hP.mul hU2_hd).div_const 2).deriv
    have hflux_d : deriv (fun s =>
        U s * P s * (U s ^ 2 / 2 + p.C_V * Θ s) + U s * P s * p.R * Θ s) r =
        (deriv P r * U r ^ 3 + P r * (3 * U r ^ 2 * deriv U r)) / 2 := by
      have heq : ∀ s > 0,
          U s * P s * (U s ^ 2 / 2 + p.C_V * Θ s) + U s * P s * p.R * Θ s =
            (P s * U s ^ 3) / 2 := by
        intro s hs
        rw [hΘ s hs]
        ring
      rw [deriv_eq_of_eq_on_Ioi heq hr]
      exact ((hP.mul hU3_hd).div_const 2).deriv
    rw [hPU_d, hPU2_d, hPRΘ_d] at hM
    rw [hPE_d, hflux_d, hΘ r hr, hΘ' r hr, hΘ'' r hr] at hE
    linear_combination -hE + U r * hM - (1 / 2 : ℝ) * U r ^ 2 * hC
  have hU_zero : ∀ r > 0, U r = 0 := by
    rcases eq_or_lt_of_le p.hd with hd1 | hd2
    · have hU_deriv0 : ∀ r > 0, HasDerivAt U 0 r := by
        intro r hr
        have h := hdiss r hr
        rw [← hd1] at h
        simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero] at h
        have hsq : (2 * p.μ + p.lam) * deriv U r ^ 2 = 0 := by linarith
        have hder2 : deriv U r ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left p.hvisc.ne'
        have hder0 : deriv U r = 0 := sq_eq_zero_iff.mp hder2
        rw [← hder0]
        exact hasDerivAt_of_contDiffOn_one hU1 hr
      have hU_c : ∀ r > 0, U r = U 1 := eq_const_of_hasDerivAt_zero_on_Ioi hU_deriv0
      have hU1_0 : U 1 = 0 := eq_zero_of_const_eq_tendsto_zero hU_c hU_lim
      intro r hr
      rw [hU_c r hr, hU1_0]
    · have hratio : ∀ r > 0, deriv U r = U r / r := by
        intro r hr
        have hr0 : r ≠ 0 := ne_of_gt hr
        have h := hdiss r hr
        have hrew : 2 * p.μ * (deriv U r ^ 2 + ((p.d : ℝ) - 1) * (U r / r) ^ 2) +
            p.lam * (deriv U r + ((p.d : ℝ) - 1) * (U r / r)) ^ 2 = 0 := by
          convert h using 1
          field_simp [hr0]
        have hid := viscous_dissipation_identity p.d p.μ p.lam (deriv U r) (U r / r)
        rw [hrew, mul_zero] at hid
        have hterm1 : 0 ≤ (2 * p.μ + (p.d : ℝ) * p.lam) *
            (deriv U r + ((p.d : ℝ) - 1) * (U r / r)) ^ 2 :=
          mul_nonneg p.hlame (sq_nonneg _)
        have hd1_pos : (0 : ℝ) < (p.d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hd2
          linarith
        have hcoef_pos : 0 < 2 * p.μ * ((p.d : ℝ) - 1) := mul_pos (mul_pos two_pos p.hμ) hd1_pos
        have hterm2_nonneg : 0 ≤ 2 * p.μ * ((p.d : ℝ) - 1) * (deriv U r - U r / r) ^ 2 :=
          mul_nonneg hcoef_pos.le (sq_nonneg _)
        have hterm2_zero : 2 * p.μ * ((p.d : ℝ) - 1) * (deriv U r - U r / r) ^ 2 = 0 := by
          linarith
        have hsq0 : (deriv U r - U r / r) ^ 2 = 0 :=
          (mul_eq_zero.mp hterm2_zero).resolve_left hcoef_pos.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      let q : ℝ → ℝ := fun s => U s / s
      have hq_deriv0 : ∀ r > 0, HasDerivAt q 0 r := by
        intro r hr
        have hr0 : r ≠ 0 := ne_of_gt hr
        have hq := (hasDerivAt_of_contDiffOn_one hU1 hr).div (hasDerivAt_id r) hr0
        refine hasDerivAt_of_eq hq ?_
        dsimp only [id]
        rw [hratio r hr]
        field_simp [hr0]
        ring
      have hq_const : ∀ r > 0, U r / r = U 1 / 1 :=
        eq_const_of_hasDerivAt_zero_on_Ioi hq_deriv0
      have hq_lim : Tendsto (fun r : ℝ => U r / r) atTop (𝓝 0) := by
        have h : Tendsto (fun r : ℝ => U r * r⁻¹) atTop (𝓝 (0 * 0)) :=
          hU_lim.mul tendsto_inv_atTop_zero
        simpa [div_eq_mul_inv] using h
      have hU1_0 : U 1 / 1 = 0 := eq_zero_of_const_eq_tendsto_zero hq_const hq_lim
      intro r hr
      have h := hq_const r hr
      rw [hU1_0] at h
      exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hr)
  exact trivial_of_static_velocity hadm hdec hode hU_zero

end OMA.Proof_arxiv_1911_00339_R1_H1

theorem OMA.solution : OMA.R_arxiv_1911_00339_R1.H1 := by
  intro p P U Θ hadm hdec hode hreg
  rcases hreg with ⟨hd2, hfast⟩ | hconst | hU | hΘ
  · exact OMA.Proof_arxiv_1911_00339_R1_H1.trivial_of_fast_decay_density hadm hdec hode hd2 hfast
  · exact OMA.Proof_arxiv_1911_00339_R1_H1.trivial_of_const_density hadm hdec hode hconst
  · exact OMA.Proof_arxiv_1911_00339_R1_H1.trivial_of_static_velocity hadm hdec hode hU
  · exact OMA.Proof_arxiv_1911_00339_R1_H1.trivial_of_zero_temperature hadm hdec hode hΘ
