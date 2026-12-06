-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2609_07551_R1

open scoped ContDiff Topology

private lemma HasDerivAt.eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : E} {x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x :=
  hab ▸ h

private lemma eventuallyEq_of_eventually_hasDerivAt {L R L' R' : ℝ → ℝ} {x : ℝ}
    (hLR : L =ᶠ[𝓝 x] R)
    (hL : ∀ᶠ t in 𝓝 x, HasDerivAt L (L' t) t)
    (hR : ∀ᶠ t in 𝓝 x, HasDerivAt R (R' t) t) :
    L' =ᶠ[𝓝 x] R' := by
  filter_upwards [hLR.deriv, hL, hR] with t hdt hLt hRt
  rw [← hLt.deriv, hdt, hRt.deriv]

private lemma uIcc_subset_ball {t₀ δ s : ℝ} (hδ : 0 < δ) (hs : s ∈ Metric.ball t₀ δ) :
    Set.uIcc t₀ s ⊆ Metric.ball t₀ δ := by
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs ⊢
  simp only [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma integral_hasDerivAt_of_contDiffOn_ball {t₀ δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Metric.ball t₀ δ))
    {s : ℝ} (hs : s ∈ Metric.ball t₀ δ) :
    HasDerivAt (fun u => ∫ x in t₀..u, g x) (g s) s := by
  have hint : IntervalIntegrable g MeasureTheory.volume t₀ s :=
    (hg.continuousOn.mono (uIcc_subset_ball hδ hs)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g (𝓝 s) MeasureTheory.volume :=
    hg.continuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball s hs
  have hcont : ContinuousAt g s :=
    hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

private lemma contDiffOn_integral_ball {t₀ δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Metric.ball t₀ δ)) :
    ContDiffOn ℝ ∞ (fun u => ∫ x in t₀..u, g x) (Metric.ball t₀ δ) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun s hs =>
    (integral_hasDerivAt_of_contDiffOn_ball hδ hg hs).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun s hs => (integral_hasDerivAt_of_contDiffOn_ball hδ hg hs).deriv

private lemma contDiffAt_deriv_infty {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x :=
  hf.derivWithin (by simp)

private lemma contDiffAt_eventually_hasDerivAt {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, HasDerivAt f (deriv f y) y := by
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := h1.eventually (by simp)
  exact hev.mono fun y hy => (hy.differentiableAt (by simp)).hasDerivAt

private lemma deriv_add_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    deriv (fun t => f t + g t) =ᶠ[𝓝 x] fun t => deriv f t + deriv g t := by
  filter_upwards [contDiffAt_eventually_hasDerivAt hf, contDiffAt_eventually_hasDerivAt hg]
    with t hft hgt
  exact (hft.add hgt).deriv

private lemma fourth_deriv_add_eq_zero {p q : ℝ → ℝ} {c : ℝ}
    (hp : ContDiffAt ℝ ∞ p 0) (hq : ContDiffAt ℝ ∞ q 0)
    (hconst : (fun ε => p ε + q ε) =ᶠ[𝓝 (0 : ℝ)] fun _ => c) :
    deriv (deriv (deriv (deriv p))) 0 + deriv (deriv (deriv (deriv q))) 0 = 0 := by
  have h1 : (fun ε => deriv p ε + deriv q ε) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hd : deriv (fun ε => p ε + q ε) =ᶠ[𝓝 (0 : ℝ)] deriv (fun _ : ℝ => c) := hconst.deriv
    refine (deriv_add_eventuallyEq hp hq).symm.trans (hd.trans ?_)
    exact Filter.Eventually.of_forall fun _ => deriv_const _ c
  have hp1 : ContDiffAt ℝ ∞ (deriv p) 0 := contDiffAt_deriv_infty hp
  have hq1 : ContDiffAt ℝ ∞ (deriv q) 0 := contDiffAt_deriv_infty hq
  have h2 : (fun ε => deriv (deriv p) ε + deriv (deriv q) ε) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hd : deriv (fun ε => deriv p ε + deriv q ε) =ᶠ[𝓝 (0 : ℝ)] deriv (fun _ : ℝ => (0 : ℝ)) :=
      h1.deriv
    refine (deriv_add_eventuallyEq hp1 hq1).symm.trans (hd.trans ?_)
    exact Filter.Eventually.of_forall fun _ => deriv_const _ (0 : ℝ)
  have hp2 : ContDiffAt ℝ ∞ (deriv (deriv p)) 0 := contDiffAt_deriv_infty hp1
  have hq2 : ContDiffAt ℝ ∞ (deriv (deriv q)) 0 := contDiffAt_deriv_infty hq1
  have h3 : (fun ε => deriv (deriv (deriv p)) ε + deriv (deriv (deriv q)) ε) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => (0 : ℝ) := by
    have hd : deriv (fun ε => deriv (deriv p) ε + deriv (deriv q) ε) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun _ : ℝ => (0 : ℝ)) := h2.deriv
    refine (deriv_add_eventuallyEq hp2 hq2).symm.trans (hd.trans ?_)
    exact Filter.Eventually.of_forall fun _ => deriv_const _ (0 : ℝ)
  have hp3 : ContDiffAt ℝ ∞ (deriv (deriv (deriv p))) 0 := contDiffAt_deriv_infty hp2
  have hq3 : ContDiffAt ℝ ∞ (deriv (deriv (deriv q))) 0 := contDiffAt_deriv_infty hq2
  have h4 : (fun ε => deriv (deriv (deriv (deriv p))) ε + deriv (deriv (deriv (deriv q))) ε)
      =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hd : deriv (fun ε => deriv (deriv (deriv p)) ε + deriv (deriv (deriv q)) ε) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun _ : ℝ => (0 : ℝ)) := h3.deriv
    refine (deriv_add_eventuallyEq hp3 hq3).symm.trans (hd.trans ?_)
    exact Filter.Eventually.of_forall fun _ => deriv_const _ (0 : ℝ)
  exact h4.self_of_nhds

private lemma oneD_midpoint_branch {k : ℝ → ℝ} {t₀ δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hk : ContDiffOn ℝ ∞ k (Metric.ball t₀ δ)) :
    ∃ (p : ℝ → ℝ) (ε₀ : ℝ),
      0 < ε₀ ∧ ContDiffAt ℝ ∞ p 0 ∧ p 0 = t₀ ∧ (∀ ε, p (-ε) = p ε) ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∃ u : ℝ → ℝ,
        Set.MapsTo u (Set.Icc 0 1) (Metric.ball t₀ δ) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u τ) ∧
        (∀ τ ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv u) τ + k (u τ) * (deriv u τ) ^ 2 = 0) ∧
        u 0 = t₀ - ε ∧ u 1 = t₀ + ε ∧ |deriv u 0| < r ∧ u (1 / 2) = p ε) ∧
      deriv (deriv (deriv (deriv p))) 0 =
        deriv (deriv k) t₀ + 3 * k t₀ * deriv k t₀ - 2 * (k t₀) ^ 3 := by
  let A : ℝ → ℝ := fun s => ∫ x in t₀..s, k x
  have hA_deriv : ∀ s ∈ Metric.ball t₀ δ, HasDerivAt A (k s) s :=
    fun s hs => integral_hasDerivAt_of_contDiffOn_ball hδ hk hs
  have hA_smooth : ContDiffOn ℝ ∞ A (Metric.ball t₀ δ) :=
    contDiffOn_integral_ball hδ hk
  have hA0 : A t₀ = 0 := by simp [A]
  have hexpA_smooth : ContDiffOn ℝ ∞ (fun s => Real.exp (A s)) (Metric.ball t₀ δ) :=
    Real.contDiff_exp.comp_contDiffOn hA_smooth
  let F : ℝ → ℝ := fun s => ∫ x in t₀..s, Real.exp (A x)
  have hF_deriv : ∀ s ∈ Metric.ball t₀ δ, HasDerivAt F (Real.exp (A s)) s :=
    fun s hs => integral_hasDerivAt_of_contDiffOn_ball hδ hexpA_smooth hs
  have hF_smooth : ContDiffOn ℝ ∞ F (Metric.ball t₀ δ) :=
    contDiffOn_integral_ball hδ hexpA_smooth
  have hF0 : F t₀ = 0 := by simp [F]
  have hF_at : ContDiffAt ℝ ∞ F t₀ :=
    hF_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hF_deriv0 : HasDerivAt F 1 t₀ := by
    simpa [hA0] using hF_deriv t₀ (Metric.mem_ball_self hδ)
  have hF_fderiv0 :
      HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ := by
    have h : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
        ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) := by
      ext
      simp
    rw [← h]
    exact hF_deriv0.hasFDerivAt
  let fInv : ℝ → ℝ := hF_at.localInverse hF_fderiv0 (by simp)
  have hfInv0 : fInv 0 = t₀ := by
    rw [← hF0]
    exact hF_at.localInverse_apply_image hF_fderiv0 (by simp)
  have hfInv_at : ContDiffAt ℝ ∞ fInv 0 := by
    rw [← hF0]
    exact hF_at.to_localInverse hF_fderiv0 (by simp)
  have hleft : ∀ᶠ s in 𝓝 t₀, fInv (F s) = s :=
    (hF_at.hasStrictFDerivAt' hF_fderiv0 (by simp)).eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (0 : ℝ), F (fInv y) = y := by
    rw [← hF0]
    exact (hF_at.hasStrictFDerivAt' hF_fderiv0 (by simp)).eventually_right_inverse
  have h2_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have h2_ne_inf : (2 : WithTop ℕ∞) ≠ ∞ := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)
    simp
  have hfInv_c2_ev : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 fInv y :=
    (hfInv_at.of_le h2_le_inf).eventually h2_ne_inf
  have hfInv_ball_ev : ∀ᶠ y in 𝓝 (0 : ℝ), fInv y ∈ Metric.ball t₀ δ := by
    have hcont : Filter.Tendsto fInv (𝓝 (0 : ℝ)) (𝓝 t₀) := by
      simpa [hfInv0] using hfInv_at.continuousAt.tendsto
    exact hcont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hη_ev : ∀ᶠ y in 𝓝 (0 : ℝ),
      F (fInv y) = y ∧ ContDiffAt ℝ 2 fInv y ∧ fInv y ∈ Metric.ball t₀ δ :=
    hright.and (hfInv_c2_ev.and hfInv_ball_ev)
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hη_ev
  let p : ℝ → ℝ := fun ε => fInv ((F (t₀ - ε) + F (t₀ + ε)) / 2)
  have hF_sub_at : ContDiffAt ℝ ∞ (fun ε => F (t₀ - ε)) 0 := by
    have hsub : ContDiffAt ℝ ∞ (fun ε : ℝ => t₀ - ε) 0 := contDiffAt_const.sub contDiffAt_id
    have hF_at' : ContDiffAt ℝ ∞ F (t₀ - 0) := by simpa using hF_at
    exact hF_at'.comp (0 : ℝ) hsub
  have hF_add_at : ContDiffAt ℝ ∞ (fun ε => F (t₀ + ε)) 0 := by
    have hadd : ContDiffAt ℝ ∞ (fun ε : ℝ => t₀ + ε) 0 := contDiffAt_const.add contDiffAt_id
    have hF_at' : ContDiffAt ℝ ∞ F (t₀ + 0) := by simpa using hF_at
    exact hF_at'.comp (0 : ℝ) hadd
  have hmid_at : ContDiffAt ℝ ∞ (fun ε => (F (t₀ - ε) + F (t₀ + ε)) / 2) 0 :=
    (hF_sub_at.add hF_add_at).div_const 2
  have hp_smooth : ContDiffAt ℝ ∞ p 0 := by
    have hval : (F (t₀ - 0) + F (t₀ + 0)) / 2 = 0 := by simp [hF0]
    have hfInv_at' : ContDiffAt ℝ ∞ fInv ((F (t₀ - 0) + F (t₀ + 0)) / 2) := by
      rwa [hval]
    exact hfInv_at'.comp (0 : ℝ) hmid_at
  have hp0 : p 0 = t₀ := by simp [p, hF0, hfInv0]
  have hp_even : ∀ ε, p (-ε) = p ε := by
    intro ε
    simp only [p, sub_neg_eq_add]
    rw [← sub_eq_add_neg, add_comm]
  have hsub_tend : Filter.Tendsto (fun ε : ℝ => t₀ - ε) (𝓝 (0 : ℝ)) (𝓝 t₀) := by
    have h : ContinuousAt (fun ε : ℝ => t₀ - ε) 0 := by fun_prop
    simpa using h.tendsto
  have hadd_tend : Filter.Tendsto (fun ε : ℝ => t₀ + ε) (𝓝 (0 : ℝ)) (𝓝 t₀) := by
    have h : ContinuousAt (fun ε : ℝ => t₀ + ε) 0 := by fun_prop
    simpa using h.tendsto
  have hF_tend : Filter.Tendsto F (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    simpa [hF0] using hF_at.continuousAt.tendsto
  have hA_at : ContDiffAt ℝ ∞ A t₀ :=
    hA_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hvel_cont :
      ContinuousAt (fun ε : ℝ => |(F (t₀ + ε) - F (t₀ - ε)) / Real.exp (A (t₀ - ε))|) 0 := by
    have hnum : ContinuousAt (fun ε : ℝ => F (t₀ + ε) - F (t₀ - ε)) 0 :=
      hF_add_at.continuousAt.sub hF_sub_at.continuousAt
    have hA_sub : ContinuousAt (fun ε : ℝ => A (t₀ - ε)) 0 := by
      have hsub : ContinuousAt (fun ε : ℝ => t₀ - ε) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have hA_c : ContinuousAt A (t₀ - 0) := by simpa using hA_at.continuousAt
      exact hA_c.comp hsub
    have hden : ContinuousAt (fun ε : ℝ => Real.exp (A (t₀ - ε))) 0 :=
      Real.continuous_exp.continuousAt.comp hA_sub
    exact (hnum.div hden (Real.exp_ne_zero _)).abs
  have hvel_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      |(F (t₀ + ε) - F (t₀ - ε)) / Real.exp (A (t₀ - ε))| < r := by
    have hval : |(F (t₀ + 0) - F (t₀ - 0)) / Real.exp (A (t₀ - 0))| = 0 := by simp [hF0]
    have htend : Filter.Tendsto
        (fun ε : ℝ => |(F (t₀ + ε) - F (t₀ - ε)) / Real.exp (A (t₀ - ε))|)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [hval] using hvel_cont.tendsto
    exact htend.eventually (Iio_mem_nhds hr)
  have hε_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      fInv (F (t₀ - ε)) = t₀ - ε ∧
      fInv (F (t₀ + ε)) = t₀ + ε ∧
      F (t₀ - ε) ∈ Metric.ball (0 : ℝ) η ∧
      F (t₀ + ε) ∈ Metric.ball (0 : ℝ) η ∧
      |(F (t₀ + ε) - F (t₀ - ε)) / Real.exp (A (t₀ - ε))| < r := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), fInv (F (t₀ - ε)) = t₀ - ε := hsub_tend.eventually hleft
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), fInv (F (t₀ + ε)) = t₀ + ε := hadd_tend.eventually hleft
    have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), F (t₀ - ε) ∈ Metric.ball (0 : ℝ) η :=
      (hF_tend.comp hsub_tend).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
    have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), F (t₀ + ε) ∈ Metric.ball (0 : ℝ) η :=
      (hF_tend.comp hadd_tend).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
    exact h1.and (h2.and (h3.and (h4.and hvel_ev)))
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.mp hε_ev
  refine ⟨p, ε₀, hε₀_pos, hp_smooth, hp0, hp_even, ?_, ?_⟩
  · intro ε hε_pos hε_lt
    have hdist : dist ε 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt
    obtain ⟨hleft_a, hleft_b, hFa_mem, hFb_mem, hvel_lt⟩ := hε₀ hdist
    let a : ℝ := t₀ - ε
    let b : ℝ := t₀ + ε
    let y : ℝ → ℝ := fun τ => (1 - τ) * F a + τ * F b
    let u : ℝ → ℝ := fun τ => fInv (y τ)
    have hy_cont : Continuous y := by
      fun_prop
    have hy_smooth : ContDiff ℝ 2 y := by
      fun_prop
    have hy_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, y τ ∈ Metric.ball (0 : ℝ) η := by
      intro τ hτ
      have hconv := (convex_ball (0 : ℝ) η) hFa_mem hFb_mem
        (a := 1 - τ) (b := τ) (by linarith [hτ.2]) hτ.1 (by ring)
      simpa [y, a, b, smul_eq_mul] using hconv
    have hu_maps : Set.MapsTo u (Set.Icc 0 1) (Metric.ball t₀ δ) := by
      intro τ hτ
      exact (hη (Metric.mem_ball.mp (hy_mem τ hτ))).2.2
    have hu_c2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u τ := by
      intro τ hτ
      have hfInv_c2 := (hη (Metric.mem_ball.mp (hy_mem τ hτ))).2.1
      exact hfInv_c2.comp τ hy_smooth.contDiffAt
    have hu_first_integral : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (A (u τ)) * deriv u τ = F b - F a := by
      intro τ hτ
      have hFu_ev : (fun s => F (u s)) =ᶠ[𝓝 τ] y := by
        have hy_ev : ∀ᶠ s in 𝓝 τ, y s ∈ Metric.ball (0 : ℝ) η :=
          hy_cont.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds (hy_mem τ hτ))
        exact hy_ev.mono fun s hs => (hη (Metric.mem_ball.mp hs)).1
      have hu_d : HasDerivAt u (deriv u τ) τ :=
        ((hu_c2 τ hτ).differentiableAt (by simp)).hasDerivAt
      have hFu_d : HasDerivAt (fun s => F (u s)) (Real.exp (A (u τ)) * deriv u τ) τ :=
        (hF_deriv (u τ) (hu_maps hτ)).comp τ hu_d
      have hy_d : HasDerivAt y (F b - F a) τ := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * F a) ((0 - 1) * F a) τ :=
          ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).mul_const (F a)
        have h2 : HasDerivAt (fun s : ℝ => s * F b) (1 * F b) τ :=
          (hasDerivAt_id τ).mul_const (F b)
        exact (h1.add h2).eq_deriv (by ring)
      have hFu_d' : HasDerivAt (fun s => F (u s)) (F b - F a) τ :=
        (Filter.EventuallyEq.hasDerivAt_iff hFu_ev).mpr hy_d
      exact hFu_d.unique hFu_d'
    have hu0 : u 0 = t₀ - ε := by
      have hy0 : y 0 = F a := by simp [y]
      simpa [u, hy0, a] using hleft_a
    have hu1 : u 1 = t₀ + ε := by
      have hy1 : y 1 = F b := by simp [y]
      simpa [u, hy1, b] using hleft_b
    have hu_half : u (1 / 2) = p ε := by
      have hyh : y (1 / 2) = (F a + F b) / 2 := by
        simp only [y]
        ring
      dsimp only [u, p]
      rw [hyh]
    have hu_vel0 : |deriv u 0| < r := by
      have h0 := hu_first_integral 0 ⟨le_rfl, zero_le_one⟩
      rw [hu0] at h0
      have hdu0 : deriv u 0 = (F (t₀ + ε) - F (t₀ - ε)) / Real.exp (A (t₀ - ε)) := by
        rw [eq_div_iff (Real.exp_ne_zero _)]
        linarith
      rw [hdu0]
      exact hvel_lt
    have hu_ode : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv u) τ + k (u τ) * (deriv u τ) ^ 2 = 0 := by
      intro τ hτ
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hτ
      have hconst_ev :
          (fun s => Real.exp (A (u s)) * deriv u s) =ᶠ[𝓝 τ] fun _ => F b - F a := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
        exact hu_first_integral s (Set.Ioo_subset_Icc_self hs)
      have hu_d : HasDerivAt u (deriv u τ) τ :=
        ((hu_c2 τ hτ_icc).differentiableAt (by simp)).hasDerivAt
      have hAu_d : HasDerivAt (fun s => A (u s)) (k (u τ) * deriv u τ) τ :=
        (hA_deriv (u τ) (hu_maps hτ_icc)).comp τ hu_d
      have hexpAu_d :
          HasDerivAt (fun s => Real.exp (A (u s)))
            (Real.exp (A (u τ)) * (k (u τ) * deriv u τ)) τ :=
        hAu_d.exp
      have hdu_c1 : ContDiffAt ℝ 1 (deriv u) τ :=
        (hu_c2 τ hτ_icc).derivWithin (by norm_num)
      have hdu_d : HasDerivAt (deriv u) (deriv (deriv u) τ) τ :=
        (hdu_c1.differentiableAt (by simp)).hasDerivAt
      have hprod_d :
          HasDerivAt (fun s => Real.exp (A (u s)) * deriv u s)
            (Real.exp (A (u τ)) * (k (u τ) * deriv u τ) * deriv u τ +
              Real.exp (A (u τ)) * deriv (deriv u) τ) τ :=
        hexpAu_d.mul hdu_d
      have hprod_d0 : HasDerivAt (fun s => Real.exp (A (u s)) * deriv u s) 0 τ :=
        (Filter.EventuallyEq.hasDerivAt_iff hconst_ev).mpr (hasDerivAt_const τ (F b - F a))
      have heq :
          Real.exp (A (u τ)) * (deriv (deriv u) τ + k (u τ) * (deriv u τ) ^ 2) = 0 := by
        have h := hprod_d.unique hprod_d0
        linarith
      exact (mul_eq_zero.mp heq).resolve_left (Real.exp_ne_zero _)
    exact ⟨u, hu_maps, hu_c2, hu_ode, hu0, hu1, hu_vel0, hu_half⟩
  · have hk_at : ContDiffAt ℝ ∞ k t₀ :=
      hk.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    let k₁ : ℝ → ℝ := deriv k
    let k₂ : ℝ → ℝ := deriv k₁
    have hk₁_at : ContDiffAt ℝ ∞ k₁ t₀ := contDiffAt_deriv_infty hk_at
    have hk_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt k (k₁ s) s := contDiffAt_eventually_hasDerivAt hk_at
    have hk₁_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt k₁ (k₂ s) s := contDiffAt_eventually_hasDerivAt hk₁_at
    have hA_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt A (k s) s :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        fun s hs => hA_deriv s hs
    have hF_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt F (Real.exp (A s)) s :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        fun s hs => hF_deriv s hs
    let F₁ : ℝ → ℝ := fun s => Real.exp (A s)
    let F₂ : ℝ → ℝ := fun s => k s * Real.exp (A s)
    let F₃ : ℝ → ℝ := fun s => (k₁ s + (k s) ^ 2) * Real.exp (A s)
    let F₄ : ℝ → ℝ := fun s => (k₂ s + 3 * k s * k₁ s + (k s) ^ 3) * Real.exp (A s)
    have hF1_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt F₁ (F₂ s) s := by
      filter_upwards [hA_ev] with s hAs
      exact hAs.exp.eq_deriv (by dsimp only [F₂]; ring)
    have hF2_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt F₂ (F₃ s) s := by
      filter_upwards [hk_ev, hA_ev] with s hks hAs
      exact (hks.mul hAs.exp).eq_deriv (by dsimp only [F₃]; ring)
    have hF3_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt F₃ (F₄ s) s := by
      filter_upwards [hk_ev, hk₁_ev, hA_ev] with s hks hk₁s hAs
      have hsq : HasDerivAt (fun x => (k x) ^ 2) (2 * k s * k₁ s) s :=
        (hks.pow 2).eq_deriv (by ring)
      exact ((hk₁s.add hsq).mul hAs.exp).eq_deriv (by dsimp only [F₄, Pi.add_apply]; ring)
    let p₁ : ℝ → ℝ := deriv p
    let p₂ : ℝ → ℝ := deriv p₁
    let p₃ : ℝ → ℝ := deriv p₂
    let p₄ : ℝ → ℝ := deriv p₃
    have hp₁_at : ContDiffAt ℝ ∞ p₁ 0 := contDiffAt_deriv_infty hp_smooth
    have hp₂_at : ContDiffAt ℝ ∞ p₂ 0 := contDiffAt_deriv_infty hp₁_at
    have hp₃_at : ContDiffAt ℝ ∞ p₃ 0 := contDiffAt_deriv_infty hp₂_at
    have hp0_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt p (p₁ ε) ε :=
      contDiffAt_eventually_hasDerivAt hp_smooth
    have hp1_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt p₁ (p₂ ε) ε :=
      contDiffAt_eventually_hasDerivAt hp₁_at
    have hp2_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt p₂ (p₃ ε) ε :=
      contDiffAt_eventually_hasDerivAt hp₂_at
    have hp3_0 : HasDerivAt p₃ (p₄ 0) 0 := (hp₃_at.differentiableAt (by simp)).hasDerivAt
    have hp_tend : Filter.Tendsto p (𝓝 (0 : ℝ)) (𝓝 t₀) := by
      simpa [hp0] using hp_smooth.continuousAt.tendsto
    let L₀ : ℝ → ℝ := fun ε => F (p ε)
    let L₁ : ℝ → ℝ := fun ε => F₁ (p ε) * p₁ ε
    let L₂ : ℝ → ℝ := fun ε => F₂ (p ε) * (p₁ ε) ^ 2 + F₁ (p ε) * p₂ ε
    let L₃ : ℝ → ℝ := fun ε =>
      F₃ (p ε) * (p₁ ε) ^ 3 + 3 * F₂ (p ε) * p₁ ε * p₂ ε + F₁ (p ε) * p₃ ε
    let R₀ : ℝ → ℝ := fun ε => (F (t₀ - ε) + F (t₀ + ε)) / 2
    let R₁ : ℝ → ℝ := fun ε => (-F₁ (t₀ - ε) + F₁ (t₀ + ε)) / 2
    let R₂ : ℝ → ℝ := fun ε => (F₂ (t₀ - ε) + F₂ (t₀ + ε)) / 2
    let R₃ : ℝ → ℝ := fun ε => (-F₃ (t₀ - ε) + F₃ (t₀ + ε)) / 2
    have h0 : L₀ =ᶠ[𝓝 (0 : ℝ)] R₀ := by
      have hmid_tend : Filter.Tendsto R₀ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [R₀, hF0] using hmid_at.continuousAt.tendsto
      exact (hmid_tend.eventually hright).mono fun ε hε => by simpa [L₀, p, R₀] using hε
    have hL0_d : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt L₀ (L₁ ε) ε := by
      filter_upwards [hp_tend.eventually hF_ev, hp0_ev] with ε hFε hpε
      exact hFε.comp ε hpε
    have hR0_d : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt R₀ (R₁ ε) ε := by
      filter_upwards [hsub_tend.eventually hF_ev, hadd_tend.eventually hF_ev] with ε hFs hFa
      have h1 : HasDerivAt (fun x => F (t₀ - x)) (-F₁ (t₀ - ε)) ε :=
        (hFs.comp ε ((hasDerivAt_const ε t₀).sub (hasDerivAt_id ε))).eq_deriv
          (by dsimp only [F₁]; ring)
      have h2 : HasDerivAt (fun x => F (t₀ + x)) (F₁ (t₀ + ε)) ε :=
        (hFa.comp ε ((hasDerivAt_const ε t₀).add (hasDerivAt_id ε))).eq_deriv
          (by dsimp only [F₁]; ring)
      exact (h1.add h2).div_const 2
    have h1 : L₁ =ᶠ[𝓝 (0 : ℝ)] R₁ := eventuallyEq_of_eventually_hasDerivAt h0 hL0_d hR0_d
    have hp₁0 : p₁ 0 = 0 := by
      have h := h1.self_of_nhds
      simp only [L₁, R₁, F₁, hp0, hA0, Real.exp_zero, one_mul, sub_zero, add_zero] at h
      linarith
    have hL1_d : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt L₁ (L₂ ε) ε := by
      filter_upwards [hp_tend.eventually hF1_ev, hp0_ev, hp1_ev] with ε hF1ε hpε hp1ε
      exact ((hF1ε.comp ε hpε).mul hp1ε).eq_deriv
        (by dsimp only [L₂, Function.comp_apply]; ring)
    have hR1_d : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt R₁ (R₂ ε) ε := by
      filter_upwards [hsub_tend.eventually hF1_ev, hadd_tend.eventually hF1_ev] with ε hFs hFa
      have h1 : HasDerivAt (fun x => -F₁ (t₀ - x)) (F₂ (t₀ - ε)) ε :=
        ((hFs.comp ε ((hasDerivAt_const ε t₀).sub (hasDerivAt_id ε))).neg).eq_deriv (by ring)
      have h2 : HasDerivAt (fun x => F₁ (t₀ + x)) (F₂ (t₀ + ε)) ε :=
        (hFa.comp ε ((hasDerivAt_const ε t₀).add (hasDerivAt_id ε))).eq_deriv (by ring)
      exact (h1.add h2).div_const 2
    have h2 : L₂ =ᶠ[𝓝 (0 : ℝ)] R₂ := eventuallyEq_of_eventually_hasDerivAt h1 hL1_d hR1_d
    have hp₂0 : p₂ 0 = k t₀ := by
      have h := h2.self_of_nhds
      simp only [L₂, R₂, F₁, F₂, hp0, hp₁0, hA0, Real.exp_zero, mul_one, one_mul,
        sub_zero, add_zero] at h
      linarith
    have hL2_d : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt L₂ (L₃ ε) ε := by
      filter_upwards [hp_tend.eventually hF1_ev, hp_tend.eventually hF2_ev,
        hp0_ev, hp1_ev, hp2_ev] with ε hF1ε hF2ε hpε hp1ε hp2ε
      have ht1 :
          HasDerivAt (fun x => F₂ (p x) * (p₁ x) ^ 2)
            (F₃ (p ε) * p₁ ε * (p₁ ε) ^ 2 + F₂ (p ε) * (2 * p₁ ε * p₂ ε)) ε := by
        have hsq : HasDerivAt (fun x => (p₁ x) ^ 2) (2 * p₁ ε * p₂ ε) ε :=
          (hp1ε.pow 2).eq_deriv (by ring)
        exact (hF2ε.comp ε hpε).mul hsq
      have ht2 :
          HasDerivAt (fun x => F₁ (p x) * p₂ x)
            (F₂ (p ε) * p₁ ε * p₂ ε + F₁ (p ε) * p₃ ε) ε :=
        (hF1ε.comp ε hpε).mul hp2ε
      exact (ht1.add ht2).eq_deriv (by dsimp only [L₃]; ring)
    have hR2_d : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt R₂ (R₃ ε) ε := by
      filter_upwards [hsub_tend.eventually hF2_ev, hadd_tend.eventually hF2_ev] with ε hFs hFa
      have h1 : HasDerivAt (fun x => F₂ (t₀ - x)) (-F₃ (t₀ - ε)) ε :=
        (hFs.comp ε ((hasDerivAt_const ε t₀).sub (hasDerivAt_id ε))).eq_deriv (by ring)
      have h2 : HasDerivAt (fun x => F₂ (t₀ + x)) (F₃ (t₀ + ε)) ε :=
        (hFa.comp ε ((hasDerivAt_const ε t₀).add (hasDerivAt_id ε))).eq_deriv (by ring)
      exact (h1.add h2).div_const 2
    have h3 : L₃ =ᶠ[𝓝 (0 : ℝ)] R₃ := eventuallyEq_of_eventually_hasDerivAt h2 hL2_d hR2_d
    have hp₃0 : p₃ 0 = 0 := by
      have h := h3.self_of_nhds
      simp only [L₃, R₃, F₁, hp0, hp₁0, hA0, Real.exp_zero, one_mul, sub_zero, add_zero] at h
      linarith
    have hF1_0 : HasDerivAt F₁ (F₂ t₀) (p 0) := by
      rw [hp0]
      exact hF1_ev.self_of_nhds
    have hF2_0 : HasDerivAt F₂ (F₃ t₀) (p 0) := by
      rw [hp0]
      exact hF2_ev.self_of_nhds
    have hF3_0 : HasDerivAt F₃ (F₄ t₀) (p 0) := by
      rw [hp0]
      exact hF3_ev.self_of_nhds
    have hp0_0 : HasDerivAt p (p₁ 0) 0 := hp0_ev.self_of_nhds
    have hp1_0 : HasDerivAt p₁ (p₂ 0) 0 := hp1_ev.self_of_nhds
    have hp2_0 : HasDerivAt p₂ (p₃ 0) 0 := hp2_ev.self_of_nhds
    have hL3_0 : HasDerivAt L₃ (3 * F₂ t₀ * (p₂ 0) ^ 2 + F₁ t₀ * p₄ 0) 0 := by
      have ht1 : HasDerivAt (fun x => F₃ (p x) * (p₁ x) ^ 3) 0 0 := by
        have hc3 : HasDerivAt (fun x => (p₁ x) ^ 3) (3 * (p₁ 0) ^ 2 * p₂ 0) 0 :=
          (hp1_0.pow 3).eq_deriv (by ring)
        have hF3p : HasDerivAt (fun x => F₃ (p x)) (F₄ t₀ * p₁ 0) 0 :=
          hF3_0.comp (0 : ℝ) hp0_0
        exact (hF3p.mul hc3).eq_deriv (by simp [hp₁0])
      have ht2 : HasDerivAt (fun x => 3 * F₂ (p x) * p₁ x * p₂ x)
          (3 * F₂ t₀ * (p₂ 0) ^ 2) 0 := by
        have hF2p : HasDerivAt (fun x => F₂ (p x)) (F₃ t₀ * p₁ 0) 0 :=
          hF2_0.comp (0 : ℝ) hp0_0
        have h3F2 : HasDerivAt (fun x => 3 * F₂ (p x)) (3 * (F₃ t₀ * p₁ 0)) 0 :=
          hF2p.const_mul 3
        have h3F2p1 : HasDerivAt (fun x => 3 * F₂ (p x) * p₁ x)
            (3 * (F₃ t₀ * p₁ 0) * p₁ 0 + 3 * F₂ (p 0) * p₂ 0) 0 :=
          h3F2.mul hp1_0
        exact (h3F2p1.mul hp2_0).eq_deriv (by simp [hp0, hp₁0, hp₃0]; ring)
      have ht3 : HasDerivAt (fun x => F₁ (p x) * p₃ x) (F₁ t₀ * p₄ 0) 0 := by
        have hF1p : HasDerivAt (fun x => F₁ (p x)) (F₂ t₀ * p₁ 0) 0 :=
          hF1_0.comp (0 : ℝ) hp0_0
        exact (hF1p.mul hp3_0).eq_deriv (by simp [hp0, hp₁0, hp₃0])
      exact ((ht1.add ht2).add ht3).eq_deriv (by ring)
    have hR3_0 : HasDerivAt R₃ (F₄ t₀) 0 := by
      have hF3_sub : HasDerivAt F₃ (F₄ t₀) (t₀ - 0) := by simpa using hF3_ev.self_of_nhds
      have hF3_add : HasDerivAt F₃ (F₄ t₀) (t₀ + 0) := by simpa using hF3_ev.self_of_nhds
      have h1 : HasDerivAt (fun x => -F₃ (t₀ - x)) (F₄ t₀) 0 :=
        ((hF3_sub.comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) t₀).sub (hasDerivAt_id (0 : ℝ)))).neg).eq_deriv (by ring)
      have h2 : HasDerivAt (fun x => F₃ (t₀ + x)) (F₄ t₀) 0 :=
        (hF3_add.comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) t₀).add (hasDerivAt_id (0 : ℝ)))).eq_deriv (by ring)
      exact ((h1.add h2).div_const 2).eq_deriv (by ring)
    have heq4 : 3 * F₂ t₀ * (p₂ 0) ^ 2 + F₁ t₀ * p₄ 0 = F₄ t₀ := by
      calc
        3 * F₂ t₀ * (p₂ 0) ^ 2 + F₁ t₀ * p₄ 0 = deriv L₃ 0 := hL3_0.deriv.symm
        _ = deriv R₃ 0 := h3.deriv.self_of_nhds
        _ = F₄ t₀ := hR3_0.deriv
    simp only [F₁, F₂, F₄, hA0, Real.exp_zero, mul_one, one_mul, hp₂0] at heq4
    linarith

private lemma oneD_local_k_mul_deriv_eq_zero {k : ℝ → ℝ} {t₀ δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hk : ContDiffOn ℝ ∞ k (Metric.ball t₀ δ))
    (hmid : ∀ u v : ℝ → ℝ,
      Set.MapsTo u (Set.Icc 0 1) (Metric.ball t₀ δ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u τ) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv u) τ + k (u τ) * (deriv u τ) ^ 2 = 0) →
      Set.MapsTo v (Set.Icc 0 1) (Metric.ball t₀ δ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 v τ) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv v) τ - k (v τ) * (deriv v τ) ^ 2 = 0) →
      u 0 = v 0 → u 1 = v 1 → |deriv u 0| < r → |deriv v 0| < r →
      u (1 / 2) + v (1 / 2) = u 0 + u 1) :
    k t₀ * deriv k t₀ = 0 := by
  obtain ⟨p, ε₁, hε₁, hp_smooth, hp0, hp_even, hp_geo, hp4⟩ :=
    oneD_midpoint_branch hδ hr hk
  have hk_neg : ContDiffOn ℝ ∞ (-k) (Metric.ball t₀ δ) := hk.neg
  obtain ⟨q, ε₂, hε₂, hq_smooth, hq0, hq_even, hq_geo, hq4⟩ :=
    oneD_midpoint_branch hδ hr hk_neg
  have hsum_ev : (fun ε => p ε + q ε) =ᶠ[𝓝 (0 : ℝ)] fun _ => 2 * t₀ := by
    change ∀ᶠ ε in 𝓝 (0 : ℝ), p ε + q ε = 2 * t₀
    rw [Metric.eventually_nhds_iff]
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    intro ε hε
    rw [Real.dist_eq, sub_zero] at hε
    have hpos_case : ∀ e : ℝ, 0 < e → e < min ε₁ ε₂ → p e + q e = 2 * t₀ := by
      intro e he_pos he_lt
      obtain ⟨u, hu_maps, hu_c2, hu_ode, hu0, hu1, hu_vel, hu_half⟩ :=
        hp_geo e he_pos (lt_of_lt_of_le he_lt (min_le_left _ _))
      obtain ⟨v, hv_maps, hv_c2, hv_ode, hv0, hv1, hv_vel, hv_half⟩ :=
        hq_geo e he_pos (lt_of_lt_of_le he_lt (min_le_right _ _))
      have hv_ode' : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
          deriv (deriv v) τ - k (v τ) * (deriv v τ) ^ 2 = 0 := by
        intro τ hτ
        have h := hv_ode τ hτ
        change deriv (deriv v) τ + (-k (v τ)) * (deriv v τ) ^ 2 = 0 at h
        linarith
      have hm := hmid u v hu_maps hu_c2 hu_ode hv_maps hv_c2 hv_ode'
        (by rw [hu0, hv0]) (by rw [hu1, hv1]) hu_vel hv_vel
      rw [hu_half, hv_half, hu0, hu1] at hm
      linarith
    rcases lt_trichotomy ε 0 with hneg | rfl | hpos
    · have hne : 0 < -ε := neg_pos.mpr hneg
      have hlt : -ε < min ε₁ ε₂ := by simpa [abs_of_neg hneg] using hε
      rw [← hp_even ε, ← hq_even ε]
      exact hpos_case (-ε) hne hlt
    · rw [hp0, hq0]
      ring
    · have hlt : ε < min ε₁ ε₂ := by simpa [abs_of_pos hpos] using hε
      exact hpos_case ε hpos hlt
  have h4zero :
      deriv (deriv (deriv (deriv p))) 0 + deriv (deriv (deriv (deriv q))) 0 = 0 :=
    fourth_deriv_add_eq_zero hp_smooth hq_smooth hsum_ev
  have hd1 : deriv (-k) t₀ = -deriv k t₀ := deriv.neg
  have hd2 : deriv (deriv (-k)) t₀ = -deriv (deriv k) t₀ := by
    have hfun : deriv (-k) = -(deriv k) := by
      ext s
      exact deriv.neg
    rw [hfun]
    exact deriv.neg
  rw [hp4, hq4, hd1, hd2] at h4zero
  simp only [Pi.neg_apply] at h4zero
  linarith

private lemma const_of_mul_deriv_eq_zero {U : Set ℝ} (hopen : IsOpen U) (hconn : IsConnected U)
    {k : ℝ → ℝ} (hk : ∀ t ∈ U, ContDiffAt ℝ ∞ k t)
    (hzero : ∀ t ∈ U, k t * deriv k t = 0) :
    ∀ x ∈ U, ∀ y ∈ U, k x = k y := by
  have hsq_diff : DifferentiableOn ℝ (fun t => (k t) ^ 2) U := by
    intro t ht
    exact (((hk t ht).differentiableAt (by simp)).pow 2).differentiableWithinAt
  have hsq_deriv : U.EqOn (deriv (fun t => (k t) ^ 2)) 0 := by
    intro t ht
    have hkt : HasDerivAt k (deriv k t) t := ((hk t ht).differentiableAt (by simp)).hasDerivAt
    have hsqt : HasDerivAt (fun s => (k s) ^ 2) (2 * k t * deriv k t) t :=
      (hkt.pow 2).eq_deriv (by ring)
    rw [hsqt.deriv]
    simp only [Pi.zero_apply]
    have hz := hzero t ht
    linarith
  have hsq_const : ∀ x ∈ U, ∀ y ∈ U, (k x) ^ 2 = (k y) ^ 2 :=
    fun x hx y hy => hopen.is_const_of_deriv_eq_zero hconn.isPreconnected hsq_diff hsq_deriv hx hy
  intro x hx y hy
  have hxy_sq : (k y) ^ 2 = (k x) ^ 2 := (hsq_const x hx y hy).symm
  by_cases hkx : k x = 0
  · rw [hkx] at hxy_sq ⊢
    exact (by simpa using hxy_sq : k y = 0).symm
  · by_contra hne
    have hky : k y = -(k x) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy_sq with h | h
      · exact (hne h.symm).elim
      · exact h
    have himg : IsPreconnected (k '' U) :=
      hconn.isPreconnected.image k fun t ht => (hk t ht).continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ k '' U := by
      rcases lt_or_gt_of_ne hkx with hlt | hgt
      · have hsub : Set.Icc (k x) (k y) ⊆ k '' U :=
          himg.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact hsub ⟨hlt.le, by linarith⟩
      · have hsub : Set.Icc (k y) (k x) ⊆ k '' U :=
          himg.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
        exact hsub ⟨by linarith, hgt.le⟩
    obtain ⟨z, hz, hkz⟩ := h0_mem
    have hz_sq : (k z) ^ 2 = (k x) ^ 2 := hsq_const z hz x hx
    rw [hkz] at hz_sq
    have : k x = 0 := by simpa using hz_sq.symm
    exact hkx this

private lemma line_dist {d : ℕ} (x₀ : OMA.S_arxiv_2609_07551.Space d) (i : Fin d) (s : ℝ) :
    dist (x₀ + (s - x₀ i) • EuclideanSpace.single i (1 : ℝ)) x₀ = |s - x₀ i| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  simp

private lemma deriv_line_comp {d : ℕ} (x₀ : OMA.S_arxiv_2609_07551.Space d) (i : Fin d)
    {u : ℝ → ℝ} {τ : ℝ} (hu : DifferentiableAt ℝ u τ) :
    HasDerivAt (fun t => x₀ + (u t - x₀ i) • EuclideanSpace.single i (1 : ℝ))
      (deriv u τ • EuclideanSpace.single i (1 : ℝ)) τ := by
  have h1 : HasDerivAt (fun t => u t - x₀ i) (deriv u τ) τ := by
    simpa using hu.hasDerivAt.sub_const (x₀ i)
  have h2 := h1.smul_const (EuclideanSpace.single i (1 : ℝ))
  exact ((hasDerivAt_const τ x₀).add h2).eq_deriv (by simp)

private lemma coord_diagonal_const {d : ℕ}
    (Ω : Set (OMA.S_arxiv_2609_07551.Space d))
    (K : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hsmooth : ContDiffOn ℝ ∞ K Ω)
    (hmid : OMA.S_arxiv_2609_07551.MidpointInvariant Ω K)
    (f : Fin d → ℝ → ℝ)
    (hdiag : ∀ x ∈ Ω, ∀ u v : OMA.S_arxiv_2609_07551.Space d, ∀ i : Fin d,
      (K x u v) i = f i (x i) * u i * v i) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, K x = K y := by
  have hfi_const : ∀ i : Fin d, ∀ x ∈ Ω, ∀ y ∈ Ω, f i (x i) = f i (y i) := by
    intro i
    let U : Set ℝ := (fun x : OMA.S_arxiv_2609_07551.Space d => x i) '' Ω
    have hU_conn : IsConnected U :=
      hconn.image (fun x : OMA.S_arxiv_2609_07551.Space d => x i)
        (EuclideanSpace.proj i).continuous.continuousOn
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨x₀, hx₀, rfl⟩ := ht
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
      refine ⟨δ, hδ, ?_⟩
      intro s hs
      have hmem : x₀ + (s - x₀ i) • EuclideanSpace.single i (1 : ℝ) ∈ Ω := by
        apply hball
        rw [Metric.mem_ball, line_dist]
        simpa [Metric.mem_ball, Real.dist_eq] using hs
      refine ⟨x₀ + (s - x₀ i) • EuclideanSpace.single i (1 : ℝ), hmem, ?_⟩
      simp
    have hf_smooth : ∀ t ∈ U, ContDiffAt ℝ ∞ (f i) t := by
      intro t ht
      obtain ⟨x₀, hx₀, rfl⟩ := ht
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
      let eᵢ : OMA.S_arxiv_2609_07551.Space d := EuclideanSpace.single i (1 : ℝ)
      let L : ℝ → OMA.S_arxiv_2609_07551.Space d := fun s => x₀ + (s - x₀ i) • eᵢ
      have hL_smooth : ContDiff ℝ ∞ L := by
        fun_prop
      have hK_at : ContDiffAt ℝ ∞ K (L (x₀ i)) := by
        have hLx : L (x₀ i) = x₀ := by simp [L]
        rw [hLx]
        exact hsmooth.contDiffAt (hopen.mem_nhds hx₀)
      have hKL_at : ContDiffAt ℝ ∞ (fun s => K (L s)) (x₀ i) :=
        hK_at.comp (x₀ i) hL_smooth.contDiffAt
      have hg_at : ContDiffAt ℝ ∞ (fun s => (K (L s) eᵢ eᵢ) i) (x₀ i) := by
        have h1 : ContDiffAt ℝ ∞ (fun s => K (L s) eᵢ) (x₀ i) :=
          hKL_at.clm_apply contDiffAt_const
        have h2 : ContDiffAt ℝ ∞ (fun s => K (L s) eᵢ eᵢ) (x₀ i) :=
          h1.clm_apply contDiffAt_const
        exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp (x₀ i) h2
      have heq : f i =ᶠ[𝓝 (x₀ i)] fun s => (K (L s) eᵢ eᵢ) i := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
        have hLs : L s ∈ Ω := by
          apply hball
          rw [Metric.mem_ball, line_dist]
          simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hval := hdiag (L s) hLs eᵢ eᵢ i
        have hLsi : (L s) i = s := by simp [L, eᵢ]
        have heii : eᵢ i = 1 := by simp [eᵢ]
        rw [hval, hLsi, heii]
        ring
      exact hg_at.congr_of_eventuallyEq heq
    have hf_zero : ∀ t ∈ U, f i t * deriv (f i) t = 0 := by
      intro t ht
      obtain ⟨x₀, hx₀, rfl⟩ := ht
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
      obtain ⟨δ₂, r, hδ₂, hr, hmid_x₀⟩ := hmid x₀ hx₀
      let δ : ℝ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hball_Ω : ∀ s ∈ Metric.ball (x₀ i) δ,
          x₀ + (s - x₀ i) • EuclideanSpace.single i (1 : ℝ) ∈ Ω := by
        intro s hs
        apply hball₁
        rw [Metric.mem_ball, line_dist]
        have hs' : |s - x₀ i| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        exact lt_of_lt_of_le hs' (min_le_left _ _)
      have hball_U : Metric.ball (x₀ i) δ ⊆ U := by
        intro s hs
        exact ⟨x₀ + (s - x₀ i) • EuclideanSpace.single i (1 : ℝ), hball_Ω s hs, by simp⟩
      have hfk : ContDiffOn ℝ ∞ (f i) (Metric.ball (x₀ i) δ) :=
        fun s hs => (hf_smooth s (hball_U hs)).contDiffWithinAt
      apply oneD_local_k_mul_deriv_eq_zero hδ hr hfk
      intro u v hu_maps hu_c2 hu_ode hv_maps hv_c2 hv_ode huv0 huv1 hu_vel hv_vel
      let eᵢ : OMA.S_arxiv_2609_07551.Space d := EuclideanSpace.single i (1 : ℝ)
      let L : ℝ → OMA.S_arxiv_2609_07551.Space d := fun s => x₀ + (s - x₀ i) • eᵢ
      have hL_smooth : ContDiff ℝ 2 L := by
        fun_prop
      let γ : ℝ → OMA.S_arxiv_2609_07551.Space d := fun τ => L (u τ)
      let η : ℝ → OMA.S_arxiv_2609_07551.Space d := fun τ => L (v τ)
      have hγ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, deriv γ τ = deriv u τ • eᵢ := fun τ hτ =>
        (deriv_line_comp x₀ i ((hu_c2 τ hτ).differentiableAt (by simp))).deriv
      have hη_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, deriv η τ = deriv v τ • eᵢ := fun τ hτ =>
        (deriv_line_comp x₀ i ((hv_c2 τ hτ).differentiableAt (by simp))).deriv
      have hγ_geo : OMA.S_arxiv_2609_07551.Geodesic Ω K γ := by
        refine ⟨fun τ hτ => hball_Ω (u τ) (hu_maps hτ),
          fun τ hτ => hL_smooth.contDiffAt.comp τ (hu_c2 τ hτ), ?_⟩
        intro τ hτ
        have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hτ
        have hderiv_ev : deriv γ =ᶠ[𝓝 τ] fun s => deriv u s • eᵢ := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
          exact hγ_deriv s (Set.Ioo_subset_Icc_self hs)
        have hdu_c1 : ContDiffAt ℝ 1 (deriv u) τ := (hu_c2 τ hτ_icc).derivWithin (by norm_num)
        have hdu_d : HasDerivAt (deriv u) (deriv (deriv u) τ) τ :=
          (hdu_c1.differentiableAt (by simp)).hasDerivAt
        have hddγ : deriv (deriv γ) τ = deriv (deriv u) τ • eᵢ := by
          rw [hderiv_ev.deriv.self_of_nhds]
          exact (hdu_d.smul_const eᵢ).deriv
        ext j
        rw [PiLp.add_apply, hddγ, hγ_deriv τ hτ_icc,
          hdiag (γ τ) (hball_Ω (u τ) (hu_maps hτ_icc)) (deriv u τ • eᵢ) (deriv u τ • eᵢ) j]
        by_cases hji : j = i
        · subst hji
          have hγj : (γ τ) j = u τ := by simp [γ, L, eᵢ]
          have hej : eᵢ j = 1 := by simp [eᵢ]
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hγj, hej, mul_one]
          have hode := hu_ode τ hτ
          linarith
        · have hej : eᵢ j = 0 := by simp [eᵢ, hji]
          simp [PiLp.smul_apply, smul_eq_mul, hej]
      have hη_geo : OMA.S_arxiv_2609_07551.Geodesic Ω (-K) η := by
        refine ⟨fun τ hτ => hball_Ω (v τ) (hv_maps hτ),
          fun τ hτ => hL_smooth.contDiffAt.comp τ (hv_c2 τ hτ), ?_⟩
        intro τ hτ
        have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hτ
        have hderiv_ev : deriv η =ᶠ[𝓝 τ] fun s => deriv v s • eᵢ := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
          exact hη_deriv s (Set.Ioo_subset_Icc_self hs)
        have hdv_c1 : ContDiffAt ℝ 1 (deriv v) τ := (hv_c2 τ hτ_icc).derivWithin (by norm_num)
        have hdv_d : HasDerivAt (deriv v) (deriv (deriv v) τ) τ :=
          (hdv_c1.differentiableAt (by simp)).hasDerivAt
        have hddη : deriv (deriv η) τ = deriv (deriv v) τ • eᵢ := by
          rw [hderiv_ev.deriv.self_of_nhds]
          exact (hdv_d.smul_const eᵢ).deriv
        ext j
        rw [PiLp.add_apply, hddη, hη_deriv τ hτ_icc]
        have hneg : ((-K) (η τ) (deriv v τ • eᵢ) (deriv v τ • eᵢ)) j =
            -(K (η τ) (deriv v τ • eᵢ) (deriv v τ • eᵢ)) j := by
          simp
        rw [hneg, hdiag (η τ) (hball_Ω (v τ) (hv_maps hτ_icc)) (deriv v τ • eᵢ) (deriv v τ • eᵢ) j]
        by_cases hji : j = i
        · subst hji
          have hηj : (η τ) j = v τ := by simp [η, L, eᵢ]
          have hej : eᵢ j = 1 := by simp [eᵢ]
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hηj, hej, mul_one]
          have hode := hv_ode τ hτ
          linarith
        · have hej : eᵢ j = 0 := by simp [eᵢ, hji]
          simp [PiLp.smul_apply, smul_eq_mul, hej]
      have hγ0_ball : γ 0 ∈ Metric.ball x₀ δ₂ := by
        rw [Metric.mem_ball]
        change dist (x₀ + (u 0 - x₀ i) • eᵢ) x₀ < δ₂
        rw [line_dist]
        have hu0_ball : |u 0 - x₀ i| < δ := by
          simpa [Metric.mem_ball, Real.dist_eq] using hu_maps ⟨le_rfl, zero_le_one⟩
        exact lt_of_lt_of_le hu0_ball (min_le_right _ _)
      have hγ0_eq : γ 0 = η 0 := by simp [γ, η, huv0]
      have hγ1_eq : γ 1 = η 1 := by simp [γ, η, huv1]
      have hγ0_norm : ‖deriv γ 0‖ < r := by
        rw [hγ_deriv 0 ⟨le_rfl, zero_le_one⟩, norm_smul, Real.norm_eq_abs]
        simpa [eᵢ] using hu_vel
      have hη0_norm : ‖deriv η 0‖ < r := by
        rw [hη_deriv 0 ⟨le_rfl, zero_le_one⟩, norm_smul, Real.norm_eq_abs]
        simpa [eᵢ] using hv_vel
      have hres := hmid_x₀ γ η hγ_geo hη_geo hγ0_ball hγ0_eq hγ1_eq hγ0_norm hη0_norm
      have hres_i := congrArg (fun w : OMA.S_arxiv_2609_07551.Space d => w i) hres
      simpa [γ, η, L, eᵢ] using hres_i
    intro x hx y hy
    exact const_of_mul_deriv_eq_zero hU_open hU_conn hf_smooth hf_zero
      (x i) ⟨x, hx, rfl⟩ (y i) ⟨y, hy, rfl⟩
  intro x hx y hy
  ext u v i
  rw [hdiag x hx u v i, hdiag y hy u v i, hfi_const i x hx y hy]

private noncomputable def conjTensor {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space d)
    (T : OMA.S_arxiv_2609_07551.ConnectionTensor d) :
    OMA.S_arxiv_2609_07551.ConnectionTensor d :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun u : OMA.S_arxiv_2609_07551.Space d =>
        LinearMap.toContinuousLinearMap
          ({ toFun := fun v : OMA.S_arxiv_2609_07551.Space d => B (T (B.symm u) (B.symm v))
             map_add' := fun v₁ v₂ => by simp
             map_smul' := fun c v => by simp } :
            OMA.S_arxiv_2609_07551.Space d →ₗ[ℝ] OMA.S_arxiv_2609_07551.Space d)
       map_add' := fun u₁ u₂ => by
         ext v
         simp
       map_smul' := fun c u => by
         ext v
         simp } :
      OMA.S_arxiv_2609_07551.Space d →ₗ[ℝ]
        (OMA.S_arxiv_2609_07551.Space d →L[ℝ] OMA.S_arxiv_2609_07551.Space d))

private lemma conjTensor_apply {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space d)
    (T : OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (u v : OMA.S_arxiv_2609_07551.Space d) :
    conjTensor B T u v = B (T (B.symm u) (B.symm v)) := rfl

private lemma deriv_linearIsometryEquiv_comp {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d ≃ₗᵢ[ℝ] OMA.S_arxiv_2609_07551.Space d)
    {γ : ℝ → OMA.S_arxiv_2609_07551.Space d} {τ : ℝ} (hγ : DifferentiableAt ℝ γ τ) :
    HasDerivAt (fun t => B (γ t)) (B (deriv γ τ)) τ := by
  have h := (hasDerivAt_const τ B.toContinuousLinearMap).clm_apply hγ.hasDerivAt
  simpa using h

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1.H1 := by
  intro d Ω K _hd hopen hconn hsmooth _hsym hmid hdec
  obtain ⟨B, f, hBf⟩ := hdec
  let Ω' : Set (OMA.S_arxiv_2609_07551.Space d) := B.symm ⁻¹' Ω
  let K' : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d :=
    fun y => conjTensor B (K (B.symm y))
  have hΩ'_open : IsOpen Ω' := hopen.preimage B.symm.continuous
  have hΩ'_eq_image : Ω' = B '' Ω := by
    ext y
    constructor
    · intro hy
      exact ⟨B.symm y, hy, B.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [Ω'] using hx
  have hΩ'_conn : IsConnected Ω' := by
    rw [hΩ'_eq_image]
    exact hconn.image B B.continuous.continuousOn
  have hK'_smooth : ContDiffOn ℝ ∞ K' Ω' := by
    rw [contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v
    have h1 : ContDiffOn ℝ ∞ (fun y => K (B.symm y)) Ω' :=
      hsmooth.comp B.symm.toContinuousLinearMap.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
    have h2 : ContDiffOn ℝ ∞ (fun y => K (B.symm y) (B.symm u) (B.symm v)) Ω' :=
      (h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    exact B.toContinuousLinearMap.contDiff.comp_contDiffOn h2
  have hgeo_pull : ∀ (K₁ K₂ : OMA.S_arxiv_2609_07551.Space d →
        OMA.S_arxiv_2609_07551.ConnectionTensor d),
      (∀ y ∈ Ω', ∀ u v : OMA.S_arxiv_2609_07551.Space d,
        K₂ y u v = B (K₁ (B.symm y) (B.symm u) (B.symm v))) →
      ∀ γ' : ℝ → OMA.S_arxiv_2609_07551.Space d,
        OMA.S_arxiv_2609_07551.Geodesic Ω' K₂ γ' →
        OMA.S_arxiv_2609_07551.Geodesic Ω K₁ (fun t => B.symm (γ' t)) := by
    intro K₁ K₂ hK12 γ' ⟨hmaps, hc2, hode⟩
    refine ⟨fun t ht => hmaps ht,
      fun t ht => B.symm.toContinuousLinearMap.contDiff.contDiffAt.comp t (hc2 t ht), ?_⟩
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hd1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun r => B.symm (γ' r)) τ = B.symm (deriv γ' τ) := fun τ hτ =>
      (deriv_linearIsometryEquiv_comp B.symm ((hc2 τ hτ).differentiableAt (by simp))).deriv
    have hd1_ev : deriv (fun r => B.symm (γ' r)) =ᶠ[𝓝 t] fun r => B.symm (deriv γ' r) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact hd1 r (Set.Ioo_subset_Icc_self hr)
    have hdγ'_c1 : ContDiffAt ℝ 1 (deriv γ') t := (hc2 t ht_icc).derivWithin (by norm_num)
    have hdd : deriv (deriv (fun r => B.symm (γ' r))) t = B.symm (deriv (deriv γ') t) := by
      rw [hd1_ev.deriv.self_of_nhds]
      exact (deriv_linearIsometryEquiv_comp B.symm (hdγ'_c1.differentiableAt (by simp))).deriv
    rw [hdd, hd1 t ht_icc]
    have hode_t := hode t ht
    rw [hK12 (γ' t) (hmaps ht_icc) (deriv γ' t) (deriv γ' t)] at hode_t
    have hmap := congrArg B.symm hode_t
    simpa [map_add, map_zero] using hmap
  have hmid' : OMA.S_arxiv_2609_07551.MidpointInvariant Ω' K' := by
    intro y hy
    obtain ⟨δ, r, hδ, hr, hmid_x⟩ := hmid (B.symm y) hy
    refine ⟨δ, r, hδ, hr, ?_⟩
    intro γ' η' hγ' hη' hball h0 h1 hrγ hrη
    have hγ : OMA.S_arxiv_2609_07551.Geodesic Ω K (fun t => B.symm (γ' t)) :=
      hgeo_pull K K' (fun _ _ _ _ => rfl) γ' hγ'
    have hη : OMA.S_arxiv_2609_07551.Geodesic Ω (-K) (fun t => B.symm (η' t)) :=
      hgeo_pull (-K) (-K') (fun _ _ _ _ => by simp [K', conjTensor_apply]) η' hη'
    have hball' : B.symm (γ' 0) ∈ Metric.ball (B.symm y) δ := by
      rw [Metric.mem_ball, B.symm.isometry.dist_eq]
      exact Metric.mem_ball.mp hball
    have h0' : B.symm (γ' 0) = B.symm (η' 0) := congrArg B.symm h0
    have h1' : B.symm (γ' 1) = B.symm (η' 1) := congrArg B.symm h1
    have hγ_d0 : deriv (fun t => B.symm (γ' t)) 0 = B.symm (deriv γ' 0) :=
      (deriv_linearIsometryEquiv_comp B.symm
        ((hγ'.2.1 0 ⟨le_rfl, zero_le_one⟩).differentiableAt (by simp))).deriv
    have hη_d0 : deriv (fun t => B.symm (η' t)) 0 = B.symm (deriv η' 0) :=
      (deriv_linearIsometryEquiv_comp B.symm
        ((hη'.2.1 0 ⟨le_rfl, zero_le_one⟩).differentiableAt (by simp))).deriv
    have hrγ' : ‖deriv (fun t => B.symm (γ' t)) 0‖ < r := by
      rw [hγ_d0, B.symm.norm_map]
      exact hrγ
    have hrη' : ‖deriv (fun t => B.symm (η' t)) 0‖ < r := by
      rw [hη_d0, B.symm.norm_map]
      exact hrη
    have hres := hmid_x (fun t => B.symm (γ' t)) (fun t => B.symm (η' t))
      hγ hη hball' h0' h1' hrγ' hrη'
    have hmap := congrArg B hres
    simpa [map_add] using hmap
  have hdiag' : ∀ y ∈ Ω', ∀ u v : OMA.S_arxiv_2609_07551.Space d, ∀ i : Fin d,
      (K' y u v) i = f i (y i) * u i * v i := by
    intro y hy u v i
    have h := hBf (B.symm y) hy (B.symm u) (B.symm v) i
    simpa [K', conjTensor_apply] using h
  have hK'_const : ∀ y₁ ∈ Ω', ∀ y₂ ∈ Ω', K' y₁ = K' y₂ :=
    coord_diagonal_const Ω' K' hΩ'_open hΩ'_conn hK'_smooth hmid' f hdiag'
  intro x hx y hy
  have hBx : B x ∈ Ω' := by simpa [Ω'] using hx
  have hBy : B y ∈ Ω' := by simpa [Ω'] using hy
  have heq := hK'_const (B x) hBx (B y) hBy
  ext u v i
  have h := congrArg (fun T : OMA.S_arxiv_2609_07551.ConnectionTensor d => T (B u) (B v)) heq
  simp only [K', conjTensor_apply, LinearIsometryEquiv.symm_apply_apply] at h
  exact congrArg (fun w : OMA.S_arxiv_2609_07551.Space d => w i) (B.injective h)
