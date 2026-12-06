-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2208_09939_R1

/-!
# Differential-Topology Proof of `OMA.R_arxiv_2208_09939_R1.H1`

Constructs an explicit cylindrical ball neighborhood `H` for every isolated critical point
`x₀` of a smooth function `f` on an open set `U ⊆ ℝ^n` across three geometric regimes:

1. Low dimensions `n ≤ 1`: all smooth 0D and 1D isolated critical points, including
   arbitrarily degenerate local extrema and inflection points.
2. Radially monotone local extrema in arbitrary dimension `n`: positive or negative
   radial directional derivative `fderiv ℝ f x (x - x₀)` on a closed ball around `x₀`,
   via radial homeomorphisms, implicit boundary charts, and Euclidean gradient saturation.
3. All nondegenerate Morse critical points in arbitrary dimension `n` and arbitrary
   Morse index (`B.det ≠ 0`): a self-contained smooth Morse Lemma (parametric interval
   integral Hadamard matrix, smooth `B`-self-adjoint matrix square root via Jordan product,
   orthogonal diagonalization) combined with an explicit saddle cylindrical ball
   `H_model = {z | |b(z) - a(z)| ≤ ε ∧ a(z) * b(z) ≤ c}`, homogeneous gauge homeomorphism
   to the unit ball, smooth corner and face charts, bump-glued pullback Riemannian metric
   making `a · b` a first integral of the gradient flow, and flow saturation.
-/

open Set OMA.S_arxiv_2208_09939
open scoped BigOperators ContDiff Topology

noncomputable section

/-! ### Section 1: General infrastructure -/

private lemma exists_smooth_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {x : E} {V₀ : Set E} (hV₀ : IsOpen V₀) (hx : x ∈ V₀)
    (hF : ContDiffOn ℝ ∞ F V₀)
    {L : E ≃L[ℝ] E} (hL : HasFDerivAt F (L : E →L[ℝ] E) x) :
    ∃ chart : OpenPartialHomeomorph E E,
      x ∈ chart.source ∧ chart.source ⊆ V₀ ∧ (∀ y, chart y = F y) ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target := by
  have hFat : ContDiffAt ℝ ∞ F x := hF.contDiffAt (hV₀.mem_nhds hx)
  let chart₀ := hFat.toOpenPartialHomeomorph F hL (by simp)
  have hF1 : ContDiffOn ℝ (1 : ℕ) F V₀ := hF.of_le (by simp)
  have hF_deriv_cont : ContinuousOn (fderiv ℝ F) V₀ := by
    have h0 : ContDiffOn ℝ (0 : ℕ) (fderiv ℝ F) V₀ :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : ℕ)) hV₀).mp hF1).2.2
    exact contDiffOn_zero.mp h0
  have hV₁_open : IsOpen (V₀ ∩ fderiv ℝ F ⁻¹' {T : E →L[ℝ] E | IsUnit T}) :=
    hF_deriv_cont.isOpen_inter_preimage hV₀ Units.isOpen
  have hx_unit : IsUnit (fderiv ℝ F x) := by
    rw [hL.fderiv]
    refine ⟨⟨(L : E →L[ℝ] E), (L.symm : E →L[ℝ] E), ?_, ?_⟩, rfl⟩
    · ext v; change L (L.symm v) = v; simp
    · ext v; change L.symm (L v) = v; simp
  let S : Set E := chart₀.source ∩ (V₀ ∩ fderiv ℝ F ⁻¹' {T : E →L[ℝ] E | IsUnit T})
  have hS_open : IsOpen S := chart₀.open_source.inter hV₁_open
  let chart : OpenPartialHomeomorph E E := chart₀.restrOpen S hS_open
  have hsrc : chart.source = S := by
    change chart₀.source ∩ S = S
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have hx_src : x ∈ chart.source := by
    rw [hsrc]
    exact ⟨hFat.mem_toOpenPartialHomeomorph_source hL (by simp), hx, hx_unit⟩
  have hsub : chart.source ⊆ V₀ := by
    rw [hsrc]
    intro y hy
    exact hy.2.1
  have hcoe : ∀ y, chart y = F y := fun _ => rfl
  have hcont : ContDiffOn ℝ ∞ chart chart.source := hF.mono hsub
  have hcont_symm : ContDiffOn ℝ ∞ chart.symm chart.target := by
    intro a ha
    have hy_src : chart.symm a ∈ chart.source := chart.map_target ha
    have hy_S : chart.symm a ∈ S := hsrc ▸ hy_src
    have hy_V₀ : chart.symm a ∈ V₀ := hy_S.2.1
    obtain ⟨u, hu⟩ := hy_S.2.2
    let Ly : E ≃L[ℝ] E :=
      { toLinearEquiv :=
          { toFun := u.val
            invFun := u.inv
            map_add' := map_add u.val
            map_smul' := map_smul u.val
            left_inv := fun v => by
              change (u.inv * u.val) v = v
              rw [u.inv_val]; rfl
            right_inv := fun v => by
              change (u.val * u.inv) v = v
              rw [u.val_inv]; rfl }
        continuous_toFun := u.val.continuous
        continuous_invFun := u.inv.continuous }
    have hF_diff : DifferentiableAt ℝ F (chart.symm a) :=
      (hF.differentiableOn (by simp)).differentiableAt (hV₀.mem_nhds hy_V₀)
    have hLy : HasFDerivAt (chart : E → E) (Ly : E →L[ℝ] E) (chart.symm a) := by
      have heq : (Ly : E →L[ℝ] E) = fderiv ℝ F (chart.symm a) := by
        ext v
        exact congrArg (fun T : E →L[ℝ] E => T v) hu
      rw [heq]
      exact hF_diff.hasFDerivAt
    have hFat_y : ContDiffAt ℝ ∞ (chart : E → E) (chart.symm a) :=
      hF.contDiffAt (hV₀.mem_nhds hy_V₀)
    exact (chart.contDiffAt_symm ha hLy hFat_y).contDiffWithinAt
  exact ⟨chart, hx_src, hsub, hcoe, hcont, hcont_symm⟩

private lemma hasLocalModel_of_mem_interior
    {n : ℕ} {S : Set (Coordinates n)} {x : Coordinates n} (hx : x ∈ interior S) :
    HasLocalModel S x {u | ∀ i ∈ (∅ : Finset (Fin n)), 0 ≤ u i} := by
  let chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n) :=
    (Homeomorph.subRight x).toOpenPartialHomeomorph.restrOpen (interior S) isOpen_interior
  refine ⟨chart, ⟨trivial, hx⟩, by simp [chart],
    (contDiff_id.sub contDiff_const).contDiffOn,
    (contDiff_id.add contDiff_const).contDiffOn, ?_⟩
  intro y hy
  have hyS : y ∈ S := interior_subset hy.2
  simp [hyS]

private lemma coord_eq_sum_single {n : ℕ} (v : Coordinates n) :
    v = ∑ i : Fin n, (v i) • (PiLp.single 2 i (1 : ℝ) : Coordinates n) := by
  ext j
  simp [Pi.single_apply]

private lemma isMetricGradient_euclidean
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ} :
    IsMetricGradient U f
      (fun x => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ f x (PiLp.single 2 i 1))) := by
  refine ⟨fun _ => (1 : Matrix (Fin n) (Fin n) ℝ), fun _ _ => contDiffOn_const,
    fun _ _ => Matrix.PosDef.one, ?_⟩
  intro x _ v
  conv_lhs => rw [coord_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply, mul_comm]

private lemma isFlowSaturated_of_eq_inter_isOpen
    {n : ℕ} {slab H W : Set (Coordinates n)} {X : Coordinates n → Coordinates n}
    (hH_closed : IsClosed H) (hW_open : IsOpen W) (hEq : H = slab ∩ W) :
    IsFlowSaturated slab H X := by
  intro γ s t _ hmaps hderiv ⟨r₀, hr₀, hγr₀⟩
  have hcont : ContinuousOn γ (Icc s t) := fun r hr => (hderiv r hr).continuousWithinAt
  have hpre : IsPreconnected (γ '' Icc s t) := isPreconnected_Icc.image γ hcont
  intro r hr
  by_contra hnotH
  have hsub : γ '' Icc s t ⊆ W ∪ Hᶜ := by
    intro y hy
    by_cases hyH : y ∈ H
    · exact Or.inl (hEq ▸ hyH).2
    · exact Or.inr hyH
  have hneW : (γ '' Icc s t ∩ W).Nonempty :=
    ⟨γ r₀, ⟨r₀, hr₀, rfl⟩, (hEq ▸ hγr₀).2⟩
  have hneC : (γ '' Icc s t ∩ Hᶜ).Nonempty :=
    ⟨γ r, ⟨r, hr, rfl⟩, hnotH⟩
  obtain ⟨y, ⟨r₁, hr₁, rfl⟩, hyW, hyC⟩ := hpre W Hᶜ hW_open hH_closed.isOpen_compl hsub hneW hneC
  exact hyC (hEq ▸ ⟨hmaps hr₁, hyW⟩)

private lemma isCylindricalBall_neg
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ}
    {x₀ : Coordinates n} {H : Set (Coordinates n)}
    (h : IsCylindricalBall U (-f) x₀ H) :
    IsCylindricalBall U f x₀ H := by
  rcases h with ⟨hcomp, hint, hsub, hhomeo, hcorn, ε, hε, X, hHslab, hlow, hhigh, hgrad, hsat⟩
  refine ⟨hcomp, hint, hsub, hhomeo, hcorn, ε, hε, fun x => -X x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := hHslab hx
    refine ⟨hx'.1, ?_, ?_⟩
    · have := hx'.2.2; simp only [Pi.neg_apply] at this; linarith
    · have := hx'.2.1; simp only [Pi.neg_apply] at this; linarith
  · have hset : H ∩ f ⁻¹' {f x₀ - ε} = H ∩ (-f) ⁻¹' {(-f) x₀ + ε} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.neg_apply]
      constructor <;> rintro ⟨hxH, hfx⟩ <;> exact ⟨hxH, by linarith⟩
    rw [hset]; exact hhigh
  · have hset : H ∩ f ⁻¹' {f x₀ + ε} = H ∩ (-f) ⁻¹' {(-f) x₀ - ε} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.neg_apply]
      constructor <;> rintro ⟨hxH, hfx⟩ <;> exact ⟨hxH, by linarith⟩
    rw [hset]; exact hlow
  · rcases hgrad with ⟨g, hg_smooth, hg_pd, hg_eq⟩
    refine ⟨g, hg_smooth, hg_pd, ?_⟩
    intro x hx v
    have hneg : fderiv ℝ (-f) x = -(fderiv ℝ f x) := fderiv_neg
    have hv := hg_eq x hx v
    rw [hneg, neg_apply] at hv
    have hsum : ∑ i, ∑ j, (-X x) i * g x i j * v j = -(∑ i, ∑ j, X x i * g x i j * v j) := by
      simp [Finset.sum_neg_distrib]
    rw [hsum, ← hv, neg_neg]
  · intro γ s t hst hmaps hderiv ⟨r₀, hr₀, hγr₀⟩
    let γ' : ℝ → Coordinates n := fun r => γ (-r)
    have hmaps' : MapsTo γ' (Icc (-t) (-s)) {x ∈ U | (-f) x ∈ Icc ((-f) x₀ - ε) ((-f) x₀ + ε)} := by
      intro r hr
      have hr' : -r ∈ Icc s t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hmr := hmaps hr'
      refine ⟨hmr.1, ?_, ?_⟩
      · simp only [Pi.neg_apply]; linarith [hmr.2.2]
      · simp only [Pi.neg_apply]; linarith [hmr.2.1]
    have hderiv' : ∀ r ∈ Icc (-t) (-s), HasDerivWithinAt γ' (X (γ' r)) (Icc (-t) (-s)) r := by
      intro r hr
      have hr' : -r ∈ Icc s t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h1 : HasDerivWithinAt γ (-X (γ (-r))) (Icc s t) (-r) := hderiv (-r) hr'
      have h2 : HasDerivWithinAt (fun u : ℝ => -u) (-1 : ℝ) (Icc (-t) (-s)) r :=
        (hasDerivAt_neg r).hasDerivWithinAt
      have hmap_neg : MapsTo (fun u : ℝ => -u) (Icc (-t) (-s)) (Icc s t) :=
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcomp_d := HasFDerivWithinAt.comp r h1.hasFDerivWithinAt h2.hasFDerivWithinAt hmap_neg
      have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (-X (γ (-r)))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)) =
          ContinuousLinearMap.toSpanSingleton ℝ (X (γ (-r))) := by
        ext
        simp
      rw [hlin] at hcomp_d
      exact hcomp_d
    have hhit' : ∃ r ∈ Icc (-t) (-s), γ' r ∈ H :=
      ⟨-r₀, ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩, by simpa [γ'] using hγr₀⟩
    have hres := hsat γ' (-t) (-s) (by linarith) hmaps' hderiv' hhit'
    intro r hr
    have hr' : -r ∈ Icc (-t) (-s) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simpa [γ'] using hres hr'

/-! ### Section 2: Dimension 0 -/

private lemma cylindricalBall_zero
    {U : Set (Coordinates 0)} {f : Coordinates 0 → ℝ} {x₀ : Coordinates 0}
    (hx₀ : x₀ ∈ U) :
    ∃ H : Set (Coordinates 0), IsCylindricalBall U f x₀ H := by
  refine ⟨Set.univ, isCompact_univ, by simp, ?_, ?_, ?_, 1, zero_lt_one, fun _ => 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    have hx : x = x₀ := Subsingleton.elim x x₀
    rwa [hx]
  · refine ⟨{ toFun := fun _ => ⟨0, by simp⟩
              invFun := fun _ => ⟨0, trivial⟩
              left_inv := fun _ => Subtype.ext (Subsingleton.elim _ _)
              right_inv := fun _ => Subtype.ext (Subsingleton.elim _ _)
              continuous_toFun := continuous_const
              continuous_invFun := continuous_const }⟩
  · intro x _
    exact ⟨∅, hasLocalModel_of_mem_interior (by simp)⟩
  · intro x _
    have hx : x = x₀ := Subsingleton.elim x x₀
    subst hx
    exact ⟨hx₀, by linarith, by linarith⟩
  · intro x hx
    have hxx₀ : x = x₀ := Subsingleton.elim x x₀
    have hfx : f x = f x₀ - 1 := hx.2
    rw [hxx₀] at hfx
    linarith
  · intro x hx
    have hxx₀ : x = x₀ := Subsingleton.elim x x₀
    have hfx : f x = f x₀ + 1 := hx.2
    rw [hxx₀] at hfx
    linarith
  · refine ⟨fun _ => 1, fun i => Fin.elim0 i, fun _ _ => Matrix.PosDef.one, ?_⟩
    intro x _ v
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  · intro _ _ _ _ _ _ _ _ _
    trivial

/-! ### Section 3: Radially monotone local extrema in arbitrary dimension n ≥ 1 -/

private lemma cylindricalBall_radial_pos
    {n : ℕ} (hn : 1 ≤ n) {U : Set (Coordinates n)} {f : Coordinates n → ℝ}
    {x₀ : Coordinates n} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {δ : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall x₀ δ ⊆ U)
    (hrad : ∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → 0 < fderiv ℝ f x (x - x₀)) :
    ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H := by
  have hf_diff : DifferentiableOn ℝ f U := hf.differentiableOn (by simp)
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hray_strict : ∀ u : Coordinates n, ‖u‖ = 1 →
      StrictMonoOn (fun t : ℝ => f (x₀ + t • u)) (Icc 0 δ) := by
    intro u hu
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
    · refine hf_cont.comp ?_ ?_
      · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      · intro t ht
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg ht.1]
        exact ht.2
    · intro t ht
      rw [interior_Icc] at ht
      set x := x₀ + t • u
      have hx_cb : x ∈ Metric.closedBall x₀ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (le_of_lt ht.1)]
        exact le_of_lt ht.2
      have hx_ne : x ≠ x₀ := by
        intro hEq
        have h1 : t • u = 0 := by simpa [x] using hEq
        have h2 : ‖t • u‖ = 0 := by rw [h1, norm_zero]
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (le_of_lt ht.1)] at h2
        linarith [ht.1]
      have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
        (hf_diff.differentiableAt (hU.mem_nhds (hball hx_cb))).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ => x₀ + s • u) u t := by
        simpa using ((hasDerivAt_id t).smul_const u).const_add x₀
      have hderiv : HasDerivAt (fun s : ℝ => f (x₀ + s • u)) (fderiv ℝ f x u) t :=
        hfd.comp_hasDerivAt t hlin
      rw [hderiv.deriv]
      have hpos := hrad x hx_cb hx_ne
      have hsub : x - x₀ = t • u := by simp [x]
      rw [hsub, map_smul, smul_eq_mul] at hpos
      exact pos_of_mul_pos_right hpos (le_of_lt ht.1)
  have hsphere_ne : (Metric.sphere (0 : Coordinates n) 1).Nonempty := by
    refine ⟨PiLp.single 2 ⟨0, by omega⟩ (1 : ℝ), ?_⟩
    simp [PiLp.norm_single]
  have hsphere_comp : IsCompact (Metric.sphere (0 : Coordinates n) 1) := isCompact_sphere 0 1
  have hcont_bdry : ContinuousOn (fun u : Coordinates n => f (x₀ + δ • u))
      (Metric.sphere (0 : Coordinates n) 1) := by
    refine hf_cont.comp ?_ ?_
    · exact ((continuous_const : Continuous fun _ : Coordinates n => x₀).add
        ((continuous_const : Continuous fun _ : Coordinates n => δ).smul continuous_id)).continuousOn
    · intro u hu
      apply hball
      have hu_norm : ‖u‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hu
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (le_of_lt hδ)]
  obtain ⟨u_min, hu_min, hu_min_le⟩ := hsphere_comp.exists_isMinOn hsphere_ne hcont_bdry
  set m : ℝ := f (x₀ + δ • u_min)
  have hm_gt : f x₀ < m := by
    have hnorm : ‖u_min‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hu_min
    have hst := hray_strict u_min hnorm ⟨le_refl 0, le_of_lt hδ⟩ ⟨le_of_lt hδ, le_refl δ⟩ hδ
    simpa [m] using hst
  set ε : ℝ := (m - f x₀) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set low : ℝ := f x₀ - ε
  set high : ℝ := f x₀ + ε
  have hhigh_lt_m : high < m := by dsimp only [high, ε]; linarith
  have hfx0_lt_high : f x₀ < high := by dsimp only [high]; linarith
  set H : Set (Coordinates n) := {x ∈ Metric.closedBall x₀ δ | f x ≤ high}
  have hfx_ge : ∀ x ∈ Metric.closedBall x₀ δ, f x₀ ≤ f x := by
    intro x hx
    by_cases hxx₀ : x = x₀
    · rw [hxx₀]
    · set t := ‖x - x₀‖
      have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
      have ht_le : t ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm, t] using hx
      set u := t⁻¹ • (x - x₀)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)),
          inv_mul_cancel₀ (ne_of_gt ht_pos)]
      have hx_eq : x₀ + t • u = x := by
        simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul, add_sub_cancel]
      have hst := hray_strict u hu ⟨le_refl 0, le_of_lt hδ⟩ ⟨le_of_lt ht_pos, ht_le⟩ ht_pos
      simpa [hx_eq] using le_of_lt hst
  have hH_sub_ball : H ⊆ Metric.ball x₀ δ := by
    intro x hx
    rw [Metric.mem_ball]
    have hle : dist x x₀ ≤ δ := Metric.mem_closedBall.mp hx.1
    refine lt_of_le_of_ne hle ?_
    intro heq
    set u := δ⁻¹ • (x - x₀)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hδ)),
        ← dist_eq_norm, heq, inv_mul_cancel₀ (ne_of_gt hδ)]
    have hu_sph : u ∈ Metric.sphere (0 : Coordinates n) 1 := by
      simpa [Metric.mem_sphere] using hu_norm
    have hx_eq : x₀ + δ • u = x := by
      simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hδ), one_smul, add_sub_cancel]
    have hm_le : m ≤ f x := by
      simpa [hx_eq] using hu_min_le hu_sph
    linarith [hx.2, hhigh_lt_m]
  have hH_sub_U : H ⊆ U := fun x hx => hball hx.1
  have hH_closed : IsClosed H := by
    have hcb_cont : ContinuousOn f (Metric.closedBall x₀ δ) := hf_cont.mono hball
    exact hcb_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hH_comp : IsCompact H := (isCompact_closedBall x₀ δ).of_isClosed_subset hH_closed (fun _ hx => hx.1)
  have hx₀_int : x₀ ∈ interior H := by
    have hopen : IsOpen (Metric.ball x₀ δ ∩ f ⁻¹' Iio high) := by
      have hcont_ball : ContinuousOn f (Metric.ball x₀ δ) :=
        hf_cont.mono (Metric.ball_subset_closedBall.trans hball)
      exact hcont_ball.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
    refine mem_interior.mpr ⟨Metric.ball x₀ δ ∩ f ⁻¹' Iio high, ?_, hopen, ?_⟩
    · intro y hy
      exact ⟨Metric.ball_subset_closedBall hy.1, le_of_lt hy.2⟩
    · exact ⟨Metric.mem_ball_self hδ, hfx0_lt_high⟩
  -- Radial boundary radius r(u) for u ∈ sphere 0 1
  have hr_exists : ∀ u : Metric.sphere (0 : Coordinates n) 1,
      ∃ r ∈ Ioo (0 : ℝ) δ, f (x₀ + r • u.1) = high := by
    intro u
    have hu_norm : ‖u.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u.2
    have hcont_ray : ContinuousOn (fun t : ℝ => f (x₀ + t • u.1)) (Icc 0 δ) := by
      refine hf_cont.comp ?_ ?_
      · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      · intro t ht
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg ht.1]
        exact ht.2
    have hm_le : m ≤ f (x₀ + δ • u.1) := hu_min_le u.2
    have hmem : high ∈ Icc (f (x₀ + (0 : ℝ) • u.1)) (f (x₀ + δ • u.1)) := by
      simp only [zero_smul, add_zero]
      exact ⟨le_of_lt hfx0_lt_high, le_of_lt (lt_of_lt_of_le hhigh_lt_m hm_le)⟩
    obtain ⟨r, hr_Icc, hfr⟩ := intermediate_value_Icc (le_of_lt hδ) hcont_ray hmem
    dsimp only at hfr
    refine ⟨r, ⟨?_, ?_⟩, hfr⟩
    · refine lt_of_le_of_ne hr_Icc.1 ?_
      intro h0
      rw [← h0, zero_smul, add_zero] at hfr
      linarith
    · refine lt_of_le_of_ne hr_Icc.2 ?_
      intro hEq
      rw [hEq] at hfr
      linarith
  choose r hr_mem hr_eq using hr_exists
  -- Continuity of r on sphere 0 1
  have hr_cont : Continuous r := by
    rw [Metric.continuous_iff]
    intro u η hη
    set r_lo := max (0 : ℝ) (r u - η / 2)
    set r_hi := min δ (r u + η / 2)
    have hu_norm : ‖u.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u.2
    have hr_lo_lt : r_lo < r u := max_lt (hr_mem u).1 (by linarith)
    have hr_hi_gt : r u < r_hi := lt_min (hr_mem u).2 (by linarith)
    have hr_lo_Icc : r_lo ∈ Icc (0 : ℝ) δ :=
      ⟨le_max_left _ _, le_of_lt (lt_trans hr_lo_lt (hr_mem u).2)⟩
    have hr_hi_Icc : r_hi ∈ Icc (0 : ℝ) δ :=
      ⟨le_of_lt (lt_trans (hr_mem u).1 hr_hi_gt), min_le_left _ _⟩
    have hlo_lt : f (x₀ + r_lo • u.1) < high := by
      rw [← hr_eq u]
      exact hray_strict u.1 hu_norm hr_lo_Icc ⟨le_of_lt (hr_mem u).1, le_of_lt (hr_mem u).2⟩ hr_lo_lt
    have hhi_gt : high < f (x₀ + r_hi • u.1) := by
      rw [← hr_eq u]
      exact hray_strict u.1 hu_norm ⟨le_of_lt (hr_mem u).1, le_of_lt (hr_mem u).2⟩ hr_hi_Icc hr_hi_gt
    have hcont_lo : ContinuousAt (fun v : Metric.sphere (0 : Coordinates n) 1 =>
        f (x₀ + r_lo • v.1)) u := by
      have hx_mem : x₀ + r_lo • u.1 ∈ U := by
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg hr_lo_Icc.1]
        exact hr_lo_Icc.2
      have harg : Continuous (fun v : Metric.sphere (0 : Coordinates n) 1 => x₀ + r_lo • v.1) :=
        continuous_const.add ((continuous_const : Continuous fun _ : Metric.sphere (0 : Coordinates n) 1 => r_lo).smul continuous_subtype_val)
      exact ContinuousAt.comp (g := f) (f := fun v : Metric.sphere (0 : Coordinates n) 1 => x₀ + r_lo • v.1)
        (hf_cont.continuousAt (hU.mem_nhds hx_mem)) harg.continuousAt
    have hcont_hi : ContinuousAt (fun v : Metric.sphere (0 : Coordinates n) 1 =>
        f (x₀ + r_hi • v.1)) u := by
      have hx_mem : x₀ + r_hi • u.1 ∈ U := by
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg hr_hi_Icc.1]
        exact hr_hi_Icc.2
      have harg : Continuous (fun v : Metric.sphere (0 : Coordinates n) 1 => x₀ + r_hi • v.1) :=
        continuous_const.add ((continuous_const : Continuous fun _ : Metric.sphere (0 : Coordinates n) 1 => r_hi).smul continuous_subtype_val)
      exact ContinuousAt.comp (g := f) (f := fun v : Metric.sphere (0 : Coordinates n) 1 => x₀ + r_hi • v.1)
        (hf_cont.continuousAt (hU.mem_nhds hx_mem)) harg.continuousAt
    have hev : ∀ᶠ v in 𝓝 u, f (x₀ + r_lo • v.1) < high ∧ high < f (x₀ + r_hi • v.1) :=
      (hcont_lo.eventually (Iio_mem_nhds hlo_lt)).and (hcont_hi.eventually (Ioi_mem_nhds hhi_gt))
    obtain ⟨γ, hγ_pos, hγ_sub⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨γ, hγ_pos, fun v hv => ?_⟩
    obtain ⟨hv_lo, hv_hi⟩ := hγ_sub hv
    have hv_norm : ‖v.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp v.2
    have hst := hray_strict v.1 hv_norm
    have hrv_Icc : r v ∈ Icc (0 : ℝ) δ := ⟨le_of_lt (hr_mem v).1, le_of_lt (hr_mem v).2⟩
    have h1 : r_lo < r v := by
      by_contra hle
      push Not at hle
      have hge : f (x₀ + r v • v.1) ≤ f (x₀ + r_lo • v.1) := hst.monotoneOn hrv_Icc hr_lo_Icc hle
      rw [hr_eq v] at hge
      linarith
    have h2 : r v < r_hi := by
      by_contra hle
      push Not at hle
      have hge : f (x₀ + r_hi • v.1) ≤ f (x₀ + r v • v.1) := hst.monotoneOn hr_hi_Icc hrv_Icc hle
      rw [hr_eq v] at hge
      linarith
    rw [Real.dist_eq, abs_lt]
    have hlo_ge : r u - η / 2 ≤ r_lo := le_max_right _ _
    have hhi_le : r_hi ≤ r u + η / 2 := min_le_right _ _
    constructor <;> linarith
  -- Uniform lower bound r_min / 2 ≤ r u from x₀ ∈ interior H
  obtain ⟨r_min, hr_min_pos, hr_min_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  have hr_ge : ∀ u : Metric.sphere (0 : Coordinates n) 1, r_min / 2 ≤ r u := by
    intro u
    by_contra hlt
    push Not at hlt
    have hu_norm : ‖u.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u.2
    have hmem_ball : x₀ + (r_min / 2) • u.1 ∈ Metric.ball x₀ r_min := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hmem_H : x₀ + (r_min / 2) • u.1 ∈ H := hr_min_sub hmem_ball
    have hle_δ : r_min / 2 ≤ δ := by
      have hcb := Metric.mem_closedBall.mp hmem_H.1
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by linarith)] at hcb
      exact hcb
    have hst := hray_strict u.1 hu_norm ⟨le_of_lt (hr_mem u).1, le_of_lt (hr_mem u).2⟩
      ⟨by linarith, hle_δ⟩ hlt
    dsimp only at hst
    rw [hr_eq u] at hst
    linarith [hmem_H.2]
  -- Radial homeomorphism H ≃ₜ closedBall 0 1
  have hdir_mem : ∀ z : Coordinates n, z ≠ 0 → ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Coordinates n) 1 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let fwdFun : Coordinates n → Coordinates n := fun x =>
    if h : x = x₀ then 0 else (r ⟨‖x - x₀‖⁻¹ • (x - x₀), hdir_mem (x - x₀) (sub_ne_zero.mpr h)⟩)⁻¹ • (x - x₀)
  let invFun : Coordinates n → Coordinates n := fun y =>
    if h : y = 0 then x₀ else x₀ + (r ⟨‖y‖⁻¹ • y, hdir_mem y h⟩) • y
  have hfwd_mem : ∀ x ∈ H, fwdFun x ∈ Metric.closedBall (0 : Coordinates n) 1 := by
    intro x hx
    simp only [fwdFun]
    split_ifs with h
    · simp
    · set t := ‖x - x₀‖
      have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have ht_le : t ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm, t] using hx.1
      let u : Metric.sphere (0 : Coordinates n) 1 := ⟨t⁻¹ • (x - x₀), hdir_mem (x - x₀) (sub_ne_zero.mpr h)⟩
      have hx_eq : x₀ + t • u.1 = x := by
        simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul, add_sub_cancel]
      have hru_pos : 0 < r u := (hr_mem u).1
      have ht_le_ru : t ≤ r u := by
        by_contra hgt
        push Not at hgt
        have hu_norm : ‖u.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u.2
        have hst := hray_strict u.1 hu_norm ⟨le_of_lt hru_pos, le_of_lt (hr_mem u).2⟩
          ⟨le_of_lt ht_pos, ht_le⟩ hgt
        dsimp only at hst
        rw [hr_eq u, hx_eq] at hst
        linarith [hx.2]
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hru_pos))]
      exact (inv_mul_le_one₀ hru_pos).mpr ht_le_ru
  have hinv_mem : ∀ y ∈ Metric.closedBall (0 : Coordinates n) 1, invFun y ∈ H := by
    intro y hy
    simp only [invFun]
    split_ifs with h
    · exact ⟨Metric.mem_closedBall_self (le_of_lt hδ), le_of_lt hfx0_lt_high⟩
    · set s := ‖y‖
      have hs_pos : 0 < s := norm_pos_iff.mpr h
      have hs_le : s ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, s] using hy
      let u : Metric.sphere (0 : Coordinates n) 1 := ⟨s⁻¹ • y, hdir_mem y h⟩
      have hy_eq : s • u.1 = y := by
        simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
      have hru_pos : 0 < r u := (hr_mem u).1
      have hru_lt : r u < δ := (hr_mem u).2
      have hsru_le : r u * s ≤ r u := mul_le_of_le_one_right (le_of_lt hru_pos) hs_le
      have hpt_eq : x₀ + r u • y = x₀ + (r u * s) • u.1 := by
        rw [← hy_eq, smul_smul]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hru_pos)]
        exact le_trans hsru_le (le_of_lt hru_lt)
      · rw [hpt_eq, ← hr_eq u]
        have hu_norm : ‖u.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u.2
        exact (hray_strict u.1 hu_norm).monotoneOn
          ⟨by positivity, le_trans hsru_le (le_of_lt hru_lt)⟩
          ⟨le_of_lt hru_pos, le_of_lt hru_lt⟩ hsru_le
  have hleft_inv : ∀ x, invFun (fwdFun x) = x := by
    intro x
    by_cases hx : x = x₀
    · simp [fwdFun, invFun, hx]
    · set u : Metric.sphere (0 : Coordinates n) 1 :=
        ⟨‖x - x₀‖⁻¹ • (x - x₀), hdir_mem (x - x₀) (sub_ne_zero.mpr hx)⟩
      have hru_pos : 0 < r u := (hr_mem u).1
      have hfwd_eq : fwdFun x = (r u)⁻¹ • (x - x₀) := dif_neg hx
      have hfwd_ne : fwdFun x ≠ 0 := by
        rw [hfwd_eq]
        exact smul_ne_zero (inv_ne_zero (ne_of_gt hru_pos)) (sub_ne_zero.mpr hx)
      have hdir_eq : (⟨‖fwdFun x‖⁻¹ • fwdFun x, hdir_mem (fwdFun x) hfwd_ne⟩ :
          Metric.sphere (0 : Coordinates n) 1) = u := by
        ext1
        simp only [hfwd_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hru_pos)),
          mul_inv, inv_inv, smul_smul, u]
        have : r u * ‖x - x₀‖⁻¹ * (r u)⁻¹ = ‖x - x₀‖⁻¹ := by
          field_simp [ne_of_gt hru_pos]
        rw [this]
      change (if h : fwdFun x = 0 then x₀ else x₀ + r ⟨‖fwdFun x‖⁻¹ • fwdFun x, hdir_mem _ h⟩ • fwdFun x) = x
      rw [dif_neg hfwd_ne, hdir_eq, hfwd_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hru_pos),
        one_smul, add_sub_cancel]
  have hright_inv : ∀ y, fwdFun (invFun y) = y := by
    intro y
    by_cases hy : y = 0
    · simp [fwdFun, invFun, hy]
    · set u : Metric.sphere (0 : Coordinates n) 1 := ⟨‖y‖⁻¹ • y, hdir_mem y hy⟩
      have hru_pos : 0 < r u := (hr_mem u).1
      have hinv_eq : invFun y = x₀ + r u • y := dif_neg hy
      have hinv_ne : invFun y ≠ x₀ := by
        rw [hinv_eq]
        intro hEq
        have h1 : r u • y = 0 := by simpa using hEq
        exact (smul_ne_zero (ne_of_gt hru_pos) hy) h1
      have hdir_eq : (⟨‖invFun y - x₀‖⁻¹ • (invFun y - x₀),
          hdir_mem (invFun y - x₀) (sub_ne_zero.mpr hinv_ne)⟩ :
          Metric.sphere (0 : Coordinates n) 1) = u := by
        ext1
        simp only [hinv_eq, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hru_pos), mul_inv, smul_smul, u]
        have : (r u)⁻¹ * ‖y‖⁻¹ * r u = ‖y‖⁻¹ := by
          field_simp [ne_of_gt hru_pos]
        rw [this]
      change (if h : invFun y = x₀ then 0 else
        (r ⟨‖invFun y - x₀‖⁻¹ • (invFun y - x₀), hdir_mem _ (sub_ne_zero.mpr h)⟩)⁻¹ • (invFun y - x₀)) = y
      rw [dif_neg hinv_ne, hdir_eq, hinv_eq, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hru_pos), one_smul]
  have hfwd_cont : Continuous fwdFun := by
    have hcont_ne : ContinuousOn fwdFun {y : Coordinates n | y ≠ x₀} := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g_sph : {y : Coordinates n | y ≠ x₀} → Metric.sphere (0 : Coordinates n) 1 :=
        fun y => ⟨‖y.1 - x₀‖⁻¹ • (y.1 - x₀), hdir_mem (y.1 - x₀) (sub_ne_zero.mpr y.2)⟩
      have hsub_cont : Continuous (fun y : {y : Coordinates n | y ≠ x₀} => y.1 - x₀) :=
        continuous_subtype_val.sub continuous_const
      have hg_sph : Continuous g_sph :=
        Continuous.subtype_mk
          ((hsub_cont.norm.inv₀ fun y => norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.2)).smul hsub_cont) _
      have hr_inv : Continuous (fun y : {y : Coordinates n | y ≠ x₀} => (r (g_sph y))⁻¹) :=
        (hr_cont.comp hg_sph).inv₀ (fun y => ne_of_gt (hr_mem (g_sph y)).1)
      have hres : Continuous (fun y : {y : Coordinates n | y ≠ x₀} =>
          (r (g_sph y))⁻¹ • (y.1 - x₀)) :=
        hr_inv.smul hsub_cont
      refine hres.congr fun y => ?_
      simp [fwdFun, dif_neg y.2, g_sph]
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = x₀
    · rw [hx, Metric.continuousAt_iff]
      intro η hη
      refine ⟨η * (r_min / 2), by positivity, fun y hy => ?_⟩
      simp only [fwdFun, dif_pos rfl, dist_zero_right]
      split_ifs with hy0
      · simpa using hη
      · let u : Metric.sphere (0 : Coordinates n) 1 :=
          ⟨‖y - x₀‖⁻¹ • (y - x₀), hdir_mem (y - x₀) (sub_ne_zero.mpr hy0)⟩
        have hru_ge : r_min / 2 ≤ r u := hr_ge u
        have hru_pos : 0 < r u := (hr_mem u).1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hru_pos))]
        have h1 : (r u)⁻¹ * ‖y - x₀‖ ≤ (r_min / 2)⁻¹ * ‖y - x₀‖ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hru_ge) (norm_nonneg _)
        have h2 : ‖y - x₀‖ < η * (r_min / 2) := by simpa [dist_eq_norm] using hy
        calc (r u)⁻¹ * ‖y - x₀‖ ≤ (r_min / 2)⁻¹ * ‖y - x₀‖ := h1
          _ < (r_min / 2)⁻¹ * (η * (r_min / 2)) :=
            mul_lt_mul_of_pos_left h2 (inv_pos.mpr (by linarith))
          _ = η := by field_simp [ne_of_gt hr_min_pos]
    · exact hcont_ne.continuousAt (isOpen_ne.mem_nhds hx)
  have hinv_cont : Continuous invFun := by
    have hcont_ne : ContinuousOn invFun {z : Coordinates n | z ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g_sph : {z : Coordinates n | z ≠ 0} → Metric.sphere (0 : Coordinates n) 1 :=
        fun z => ⟨‖z.1‖⁻¹ • z.1, hdir_mem z.1 z.2⟩
      have hg_sph : Continuous g_sph := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.2)).smul
          continuous_subtype_val
      have hres : Continuous (fun z : {z : Coordinates n | z ≠ 0} =>
          x₀ + (r (g_sph z)) • z.1) :=
        continuous_const.add ((hr_cont.comp hg_sph).smul continuous_subtype_val)
      refine hres.congr fun z => ?_
      simp [invFun, dif_neg z.2, g_sph]
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · rw [hy, Metric.continuousAt_iff]
      intro η hη
      refine ⟨η / δ, by positivity, fun z hz => ?_⟩
      simp only [invFun, dif_pos rfl]
      split_ifs with hz0
      · simpa using hη
      · let u : Metric.sphere (0 : Coordinates n) 1 := ⟨‖z‖⁻¹ • z, hdir_mem z hz0⟩
        have hru_pos : 0 < r u := (hr_mem u).1
        have hru_lt : r u < δ := (hr_mem u).2
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hru_pos)]
        have hz_lt : ‖z‖ < η / δ := by simpa [dist_zero_right] using hz
        calc r u * ‖z‖ ≤ δ * ‖z‖ := mul_le_mul_of_nonneg_right (le_of_lt hru_lt) (norm_nonneg z)
          _ < δ * (η / δ) := mul_lt_mul_of_pos_left hz_lt hδ
          _ = η := mul_div_cancel₀ η (ne_of_gt hδ)
    · exact hcont_ne.continuousAt (isOpen_ne.mem_nhds hy)
  let hhomeo : H ≃ₜ Metric.closedBall (0 : Coordinates n) 1 :=
    { toFun := fun x => ⟨fwdFun x.1, hfwd_mem x.1 x.2⟩
      invFun := fun y => ⟨invFun y.1, hinv_mem y.1 y.2⟩
      left_inv := fun x => Subtype.ext (hleft_inv x.1)
      right_inv := fun y => Subtype.ext (hright_inv y.1)
      continuous_toFun := (hfwd_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hinv_cont.comp continuous_subtype_val).subtype_mk _ }
  -- Smooth boundary chart at any x ∈ H with f x = high
  have hbdry_chart : ∀ x ∈ H, f x = high →
      ∃ k : Fin n, ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
        x ∈ chart.source ∧ chart x = 0 ∧
        ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
        chart.source ⊆ Metric.ball x₀ δ ∧
        ∀ y ∈ chart.source, (chart y) k = high - f y := by
    intro x hx hfx
    have hx_ne : x ≠ x₀ := by
      intro hEq
      rw [hEq] at hfx
      linarith
    have hgrad_ne : fderiv ℝ f x ≠ 0 := by
      intro h0
      have hpos := hrad x hx.1 hx_ne
      rw [h0, zero_apply] at hpos
      exact lt_irrefl 0 hpos
    have hex_k : ∃ k : Fin n, fderiv ℝ f x (PiLp.single 2 k 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hgrad_ne
      ext v
      rw [coord_eq_sum_single v, map_sum]
      simp [map_smul, hall]
    obtain ⟨k, hk⟩ := hex_k
    let F : Coordinates n → Coordinates n := fun y =>
      WithLp.toLp 2 (fun i : Fin n => if i = k then high - f y else (y - x) i)
    have hF_smooth : ContDiffOn ℝ ∞ F (Metric.ball x₀ δ) := by
      have hf_ball : ContDiffOn ℝ ∞ f (Metric.ball x₀ δ) :=
        hf.mono (Metric.ball_subset_closedBall.trans hball)
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn ?_
      rw [contDiffOn_pi]
      intro i
      by_cases hi : i = k
      · subst hi
        simpa using contDiffOn_const.sub hf_ball
      · simp only [if_neg hi]
        exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff.comp
          (contDiff_id.sub contDiff_const)).contDiffOn
    let L_clm : Coordinates n →L[ℝ] Coordinates n :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (fun i : Fin n =>
          if i = k then -(fderiv ℝ f x) else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i))
    have hL_inj : Function.Injective L_clm := by
      intro v₁ v₂ hv_eq'
      set v := v₁ - v₂
      have hv : L_clm v = 0 := by rw [map_sub, hv_eq', sub_self]
      have hv_coord : ∀ i : Fin n, (if i = k then -(fderiv ℝ f x v) else v i) = 0 := by
        intro i
        have h := congrArg (fun w : Coordinates n => w i) hv
        by_cases hi : i = k <;> simpa [L_clm, hi] using h
      have hv_other : ∀ i : Fin n, i ≠ k → v i = 0 := by
        intro i hi
        have h := hv_coord i
        rwa [if_neg hi] at h
      have hv_eq : v = (v k) • (PiLp.single 2 k (1 : ℝ) : Coordinates n) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi, hv_other i hi]
      have hvk_eq : -(fderiv ℝ f x v) = 0 := by
        have h := hv_coord k
        rwa [if_pos rfl] at h
      rw [hv_eq, map_smul, smul_eq_mul, neg_eq_zero, mul_eq_zero] at hvk_eq
      have hvk : v k = 0 := hvk_eq.resolve_right hk
      exact sub_eq_zero.mp (by change v = 0; rw [hv_eq, hvk, zero_smul])
    let L_equiv : Coordinates n ≃L[ℝ] Coordinates n :=
      (LinearEquiv.ofBijective L_clm.toLinearMap
        ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
    have hL_coe : (L_equiv : Coordinates n →L[ℝ] Coordinates n) = L_clm := rfl
    have hF_deriv : HasFDerivAt F (L_equiv : Coordinates n →L[ℝ] Coordinates n) x := by
      rw [hL_coe]
      have hfx_diff : HasFDerivAt f (fderiv ℝ f x) x :=
        (hf_diff.differentiableAt (hU.mem_nhds (hball hx.1))).hasFDerivAt
      have hpi : HasFDerivAt
          (fun y : Coordinates n => fun i : Fin n => if i = k then high - f y else (y - x) i)
          (ContinuousLinearMap.pi (fun i : Fin n =>
            if i = k then -(fderiv ℝ f x) else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)) x := by
        rw [hasFDerivAt_pi]
        intro i
        by_cases hi : i = k
        · subst hi
          have hsub : HasFDerivAt (fun y : Coordinates n => high - f y) (0 - fderiv ℝ f x) x :=
            (hasFDerivAt_const high x).sub hfx_diff
          rw [zero_sub] at hsub
          simpa using hsub
        · simp only [if_neg hi]
          have hsub_x : HasFDerivAt (fun y : Coordinates n => y - x)
              (ContinuousLinearMap.id ℝ (Coordinates n)) x := by
            have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const x x)
            rwa [sub_zero] at h
          have hcomp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).hasFDerivAt.comp x hsub_x
          rw [ContinuousLinearMap.comp_id] at hcomp
          exact hcomp
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp x hpi
    obtain ⟨chart, hx_src, hsrc_sub, hcoe, hcont, hcont_symm⟩ :=
      exists_smooth_chart Metric.isOpen_ball (hH_sub_ball hx) hF_smooth hF_deriv
    refine ⟨k, chart, hx_src, ?_, hcont, hcont_symm, hsrc_sub, ?_⟩
    · ext i
      rw [hcoe x]
      by_cases hi : i = k
      · subst hi; simp [F, hfx]
      · simp [F, hi]
    · intro y _
      rw [hcoe y]
      simp [F]
  -- Assemble IsCylindricalBall
  refine ⟨H, hH_comp, hx₀_int, hH_sub_U, ⟨hhomeo⟩, ?_, ε, hε,
    fun x => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ f x (PiLp.single 2 i 1)),
    ?_, ?_, ?_, isMetricGradient_euclidean, ?_⟩
  · -- HasSmoothCorners H
    intro x hx
    by_cases hfx : f x = high
    · obtain ⟨k, chart, hx_src, hzero, hcont, hcont_symm, hsrc_sub, hchart_k⟩ :=
        hbdry_chart x hx hfx
      refine ⟨{k}, chart, hx_src, hzero, hcont, hcont_symm, ?_⟩
      intro y hy
      have hy_cb : y ∈ Metric.closedBall x₀ δ := Metric.ball_subset_closedBall (hsrc_sub hy)
      simp only [Finset.mem_singleton, forall_eq, mem_ofPred_eq, hchart_k y hy, sub_nonneg]
      exact ⟨fun hyH => hyH.2, fun hle => ⟨hy_cb, hle⟩⟩
    · have hfx_lt : f x < high := lt_of_le_of_ne hx.2 hfx
      have hx_int : x ∈ interior H := by
        have hcont_ball : ContinuousOn f (Metric.ball x₀ δ) :=
          hf_cont.mono (Metric.ball_subset_closedBall.trans hball)
        have hopen : IsOpen (Metric.ball x₀ δ ∩ f ⁻¹' Iio high) :=
          hcont_ball.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
        exact mem_interior.mpr ⟨Metric.ball x₀ δ ∩ f ⁻¹' Iio high,
          fun y hy => ⟨Metric.ball_subset_closedBall hy.1, le_of_lt hy.2⟩,
          hopen, ⟨hH_sub_ball hx, hfx_lt⟩⟩
      exact ⟨∅, hasLocalModel_of_mem_interior hx_int⟩
  · -- H ⊆ slab
    intro x hx
    exact ⟨hH_sub_U hx, ⟨by linarith [hfx_ge x hx.1], hx.2⟩⟩
  · -- IsSmoothFace (H ∩ f⁻¹ {low}) — empty!
    intro x hx
    have hge := hfx_ge x hx.1.1
    have hfx : f x = low := hx.2
    dsimp only [low] at hfx
    linarith
  · -- IsSmoothFace (H ∩ f⁻¹ {high})
    intro x hx
    obtain ⟨k, chart, hx_src, hzero, hcont, hcont_symm, hsrc_sub, hchart_k⟩ :=
      hbdry_chart x hx.1 hx.2
    refine ⟨k, ∅, by simp, by simp, chart, hx_src, hzero, hcont, hcont_symm, ?_⟩
    intro y hy
    have hy_cb : y ∈ Metric.closedBall x₀ δ := Metric.ball_subset_closedBall (hsrc_sub hy)
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Finset.notMem_empty,
      false_implies, implies_true, and_true, hchart_k y hy, sub_eq_zero]
    constructor
    · rintro ⟨_, hfy⟩; exact hfy.symm
    · intro hfy; exact ⟨⟨hy_cb, le_of_eq hfy.symm⟩, hfy.symm⟩
  · -- IsFlowSaturated slab H X
    apply isFlowSaturated_of_eq_inter_isOpen hH_closed Metric.isOpen_ball
    ext x
    constructor
    · intro hx
      exact ⟨⟨hH_sub_U hx, ⟨by linarith [hfx_ge x hx.1], hx.2⟩⟩, hH_sub_ball hx⟩
    · rintro ⟨⟨_, _, hle⟩, hball_x⟩
      exact ⟨Metric.ball_subset_closedBall hball_x, hle⟩

private lemma cylindricalBall_radial_neg
    {n : ℕ} (hn : 1 ≤ n) {U : Set (Coordinates n)} {f : Coordinates n → ℝ}
    {x₀ : Coordinates n} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {δ : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall x₀ δ ⊆ U)
    (hrad : ∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → fderiv ℝ f x (x - x₀) < 0) :
    ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H := by
  have hneg_rad : ∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → 0 < fderiv ℝ (-f) x (x - x₀) := by
    intro x hx hne
    rw [fderiv_neg, neg_apply]
    linarith [hrad x hx hne]
  obtain ⟨H, hH⟩ := cylindricalBall_radial_pos hn hU hf.neg hδ hball hneg_rad
  exact ⟨H, isCylindricalBall_neg hH⟩

/-! ### Section 4: Dimension 1 (all smooth isolated critical points) -/

private lemma cylindricalBall_one_monotone_inc
    {U : Set (Coordinates 1)} {f : Coordinates 1 → ℝ} {x₀ : Coordinates 1}
    (hf : ContDiffOn ℝ ∞ f U)
    {δ : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall x₀ δ ⊆ U)
    (hpos : ∀ t ∈ Icc (x₀ 0 - δ) (x₀ 0 + δ), t ≠ x₀ 0 →
      0 < deriv (fun s : ℝ => f (WithLp.toLp 2 (fun _ : Fin 1 => s))) t) :
    ∃ H : Set (Coordinates 1), IsCylindricalBall U f x₀ H := by
  let emb : ℝ → Coordinates 1 := fun s => WithLp.toLp 2 (fun _ : Fin 1 => s)
  let g : ℝ → ℝ := fun s => f (emb s)
  set t₀ : ℝ := x₀ 0
  have hemb_dist : ∀ s : ℝ, dist (emb s) x₀ = |s - t₀| := by
    intro s
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [emb, t₀, Real.sqrt_sq_eq_abs]
  have hemb_mem : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), emb s ∈ Metric.closedBall x₀ δ := by
    intro s hs
    rw [Metric.mem_closedBall, hemb_dist, abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hemb_smooth : ContDiff ℝ ∞ emb :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun _ => contDiff_id)
  have hg_cont : ContinuousOn g (Icc (t₀ - δ) (t₀ + δ)) :=
    hf.continuousOn.comp hemb_smooth.continuous.continuousOn (fun s hs => hball (hemb_mem s hs))
  have hg_strict_left : StrictMonoOn g (Icc (t₀ - δ) t₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (t₀ - δ) t₀)
    · exact hg_cont.mono (Icc_subset_Icc_right (by linarith))
    · intro t ht
      rw [interior_Icc] at ht
      exact hpos t ⟨le_of_lt ht.1, by linarith [ht.2]⟩ (ne_of_lt ht.2)
  have hg_strict_right : StrictMonoOn g (Icc t₀ (t₀ + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t₀ (t₀ + δ))
    · exact hg_cont.mono (Icc_subset_Icc_left (by linarith))
    · intro t ht
      rw [interior_Icc] at ht
      exact hpos t ⟨by linarith [ht.1], le_of_lt ht.2⟩ (ne_of_gt ht.1)
  have hg_strict : StrictMonoOn g (Icc (t₀ - δ) (t₀ + δ)) := by
    intro s hs t ht hst
    by_cases hs0 : s ≤ t₀
    · by_cases ht0 : t ≤ t₀
      · exact hg_strict_left ⟨hs.1, hs0⟩ ⟨ht.1, ht0⟩ hst
      · push Not at ht0
        exact lt_of_le_of_lt
          (hg_strict_left.monotoneOn ⟨hs.1, hs0⟩ ⟨by linarith, le_refl t₀⟩ hs0)
          (hg_strict_right ⟨le_refl t₀, by linarith⟩ ⟨le_of_lt ht0, ht.2⟩ ht0)
    · push Not at hs0
      exact hg_strict_right ⟨le_of_lt hs0, hs.2⟩ ⟨le_of_lt (lt_trans hs0 hst), ht.2⟩ hst
  have hlt_lo : g (t₀ - δ) < g t₀ :=
    hg_strict ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hlt_hi : g t₀ < g (t₀ + δ) :=
    hg_strict ⟨by linarith, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  have hgt0 : g t₀ = f x₀ := by
    change f (emb t₀) = f x₀
    congr 1
    ext i
    fin_cases i
    rfl
  set ε : ℝ := min (g t₀ - g (t₀ - δ)) (g (t₀ + δ) - g t₀) / 2
  have hε : 0 < ε := by
    have : 0 < min (g t₀ - g (t₀ - δ)) (g (t₀ + δ) - g t₀) :=
      lt_min (by linarith) (by linarith)
    dsimp only [ε]
    linarith
  set low : ℝ := f x₀ - ε
  set high : ℝ := f x₀ + ε
  have hlow_gt : g (t₀ - δ) < low := by
    have : ε ≤ (g t₀ - g (t₀ - δ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp only [low]
    linarith [hgt0]
  have hhigh_lt : high < g (t₀ + δ) := by
    have : ε ≤ (g (t₀ + δ) - g t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp only [high]
    linarith [hgt0]
  obtain ⟨a, ha_Icc, hga⟩ := intermediate_value_Icc (by linarith : t₀ - δ ≤ t₀)
    (hg_cont.mono (Icc_subset_Icc_right (by linarith)))
    ⟨le_of_lt hlow_gt, by dsimp only [low]; linarith [hgt0]⟩
  obtain ⟨b, hb_Icc, hgb⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + δ)
    (hg_cont.mono (Icc_subset_Icc_left (by linarith)))
    ⟨by dsimp only [high]; linarith [hgt0], le_of_lt hhigh_lt⟩
  have ha_gt : t₀ - δ < a := lt_of_le_of_ne ha_Icc.1 (fun h => by rw [← h] at hga; linarith)
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_Icc.2 (fun h => by rw [h] at hga; dsimp only [low] at hga; linarith [hgt0])
  have hb_gt : t₀ < b := lt_of_le_of_ne hb_Icc.1 (fun h => by rw [← h] at hgb; dsimp only [high] at hgb; linarith [hgt0])
  have hb_lt : b < t₀ + δ := lt_of_le_of_ne hb_Icc.2 (fun h => by rw [h] at hgb; linarith)
  have hab : a < b := lt_trans ha_lt hb_gt
  set H : Set (Coordinates 1) := {x : Coordinates 1 | x 0 ∈ Icc a b}
  have hcoord_eq : ∀ x : Coordinates 1, emb (x 0) = x := by
    intro x; ext i; fin_cases i; rfl
  have hH_eq_img : H = emb '' Icc a b := by
    ext x
    constructor
    · intro hx; exact ⟨x 0, hx, hcoord_eq x⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  have hH_comp : IsCompact H := by
    rw [hH_eq_img]
    exact isCompact_Icc.image hemb_smooth.continuous
  have hx₀_int : x₀ ∈ interior H := by
    have hopen : IsOpen {x : Coordinates 1 | x 0 ∈ Ioo a b} :=
      isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous
    exact mem_interior.mpr ⟨{x : Coordinates 1 | x 0 ∈ Ioo a b},
      fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩, hopen, ⟨ha_lt, hb_gt⟩⟩
  have hH_sub_U : H ⊆ U := by
    intro x hx
    rw [← hcoord_eq x]
    exact hball (hemb_mem (x 0) ⟨le_trans (le_of_lt ha_gt) hx.1, le_trans hx.2 (le_of_lt hb_lt)⟩)
  -- Homeomorphism H ≃ₜ closedBall 0 1
  have hball1_iff : ∀ y : Coordinates 1, y ∈ Metric.closedBall (0 : Coordinates 1) 1 ↔ y 0 ∈ Icc (-1) 1 := by
    intro y
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_le]
  let hhomeo : H ≃ₜ Metric.closedBall (0 : Coordinates 1) 1 :=
    { toFun := fun x =>
        ⟨emb ((2 * x.1 0 - (a + b)) / (b - a)), by
          rw [hball1_iff]
          change (2 * x.1 0 - (a + b)) / (b - a) ∈ Icc (-1) 1
          have hba : 0 < b - a := by linarith
          rw [mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
          exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
      invFun := fun y =>
        ⟨emb (((b - a) * y.1 0 + (a + b)) / 2), by
          change ((b - a) * y.1 0 + (a + b)) / 2 ∈ Icc a b
          have hy := (hball1_iff y.1).mp y.2
          have hba : 0 < b - a := by linarith
          constructor
          · nlinarith [hy.1]
          · nlinarith [hy.2]⟩
      left_inv := fun x => by
        apply Subtype.ext
        ext i; fin_cases i
        change ((b - a) * ((2 * x.1 0 - (a + b)) / (b - a)) + (a + b)) / 2 = x.1 0
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba]
        ring
      right_inv := fun y => by
        apply Subtype.ext
        ext i; fin_cases i
        change (2 * (((b - a) * y.1 0 + (a + b)) / 2) - (a + b)) / (b - a) = y.1 0
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba]
        ring
      continuous_toFun := by
        have h0 : Continuous (fun x : H => (x : Coordinates 1).ofLp 0) :=
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous.comp continuous_subtype_val
        have h1 : Continuous (fun x : H => (2 * (x : Coordinates 1).ofLp 0 - (a + b)) / (b - a)) :=
          ((continuous_const.mul h0).sub continuous_const).div_const _
        exact Continuous.subtype_mk (hemb_smooth.continuous.comp h1) _
      continuous_invFun := by
        have h0 : Continuous (fun y : Metric.closedBall (0 : Coordinates 1) 1 => (y : Coordinates 1).ofLp 0) :=
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous.comp continuous_subtype_val
        have h1 : Continuous (fun y : Metric.closedBall (0 : Coordinates 1) 1 =>
            ((b - a) * (y : Coordinates 1).ofLp 0 + (a + b)) / 2) :=
          ((continuous_const.mul h0).add continuous_const).div_const _
        exact Continuous.subtype_mk (hemb_smooth.continuous.comp h1) _ }
  -- Helper: singleton is a smooth face in dim 1
  have hsingleton_face : ∀ p : Coordinates 1, IsSmoothFace ({p} : Set (Coordinates 1)) := by
    intro p x hx
    rw [mem_singleton_iff] at hx
    subst x
    refine ⟨0, ∅, by simp, by simp, (Homeomorph.subRight p).toOpenPartialHomeomorph,
      trivial, by simp, (contDiff_id.sub contDiff_const).contDiffOn,
      (contDiff_id.add contDiff_const).contDiffOn, ?_⟩
    intro y _
    simp only [mem_singleton_iff, mem_ofPred_eq, Finset.notMem_empty, false_implies, implies_true,
      and_true]
    change y = p ↔ (y - p) 0 = 0
    constructor
    · intro h; simp [h]
    · intro h
      ext i; fin_cases i
      exact sub_eq_zero.mp h
  refine ⟨H, hH_comp, hx₀_int, hH_sub_U, ⟨hhomeo⟩, ?_, ε, hε,
    fun x => WithLp.toLp 2 (fun i : Fin 1 => fderiv ℝ f x (PiLp.single 2 i 1)),
    ?_, ?_, ?_, isMetricGradient_euclidean, ?_⟩
  · -- HasSmoothCorners H
    intro x hx
    by_cases hxa : x 0 = a
    · let S_a : Set (Coordinates 1) := {y | y 0 < b}
      have hSa_open : IsOpen S_a := isOpen_Iio.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous
      let chart := (Homeomorph.subRight x).toOpenPartialHomeomorph.restrOpen S_a hSa_open
      refine ⟨{0}, chart, ⟨trivial, show x 0 < b by rw [hxa]; exact hab⟩, by simp [chart],
        (contDiff_id.sub contDiff_const).contDiffOn,
        (contDiff_id.add contDiff_const).contDiffOn, ?_⟩
      intro y hy
      have hyb : y 0 < b := hy.2
      simp only [Finset.mem_singleton, forall_eq, mem_ofPred_eq]
      change y 0 ∈ Icc a b ↔ 0 ≤ (y - x) 0
      rw [PiLp.sub_apply, hxa, sub_nonneg]
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hyb⟩⟩
    · by_cases hxb : x 0 = b
      · let S_b : Set (Coordinates 1) := {y | a < y 0}
        have hSb_open : IsOpen S_b := isOpen_Ioi.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous
        let hflip : Coordinates 1 ≃ₜ Coordinates 1 :=
          (Homeomorph.subRight x).trans (Homeomorph.neg (Coordinates 1))
        let chart := hflip.toOpenPartialHomeomorph.restrOpen S_b hSb_open
        refine ⟨{0}, chart, ⟨trivial, show a < x 0 by rw [hxb]; exact hab⟩, by simp [chart, hflip],
          (contDiff_id.sub contDiff_const).neg.contDiffOn,
          (contDiff_id.neg.add contDiff_const).contDiffOn, ?_⟩
        intro y hy
        have hya : a < y 0 := hy.2
        simp only [Finset.mem_singleton, forall_eq, mem_ofPred_eq]
        change y 0 ∈ Icc a b ↔ 0 ≤ (-(y - x)) 0
        rw [PiLp.neg_apply, PiLp.sub_apply, hxb, neg_sub, sub_nonneg]
        exact ⟨fun h => h.2, fun h => ⟨le_of_lt hya, h⟩⟩
      · have hx_int : x ∈ interior H := by
          have hopen : IsOpen {y : Coordinates 1 | y 0 ∈ Ioo a b} :=
            isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous
          exact mem_interior.mpr ⟨{y : Coordinates 1 | y 0 ∈ Ioo a b},
            fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩, hopen,
            ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩⟩
        exact ⟨∅, hasLocalModel_of_mem_interior hx_int⟩
  · -- H ⊆ slab
    intro x hx
    refine ⟨hH_sub_U hx, ?_, ?_⟩
    · rw [← hcoord_eq x]
      have h1 := hg_strict.monotoneOn
        ⟨le_of_lt ha_gt, le_trans (le_of_lt hab) (le_of_lt hb_lt)⟩
        ⟨le_trans (le_of_lt ha_gt) hx.1, le_trans hx.2 (le_of_lt hb_lt)⟩ hx.1
      change f x₀ - ε ≤ g (x 0)
      dsimp only [low] at hga
      linarith
    · rw [← hcoord_eq x]
      have h1 := hg_strict.monotoneOn
        ⟨le_trans (le_of_lt ha_gt) hx.1, le_trans hx.2 (le_of_lt hb_lt)⟩
        ⟨le_trans (le_of_lt ha_gt) (le_of_lt hab), le_of_lt hb_lt⟩ hx.2
      change g (x 0) ≤ f x₀ + ε
      dsimp only [high] at hgb
      linarith
  · -- H ∩ f⁻¹ {low} = {emb a}
    have hset : H ∩ f ⁻¹' {low} = {emb a} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hxH, hfx⟩
        have hx0 : x 0 = a := by
          by_contra hne
          have hgt : a < x 0 := lt_of_le_of_ne hxH.1 (Ne.symm hne)
          have hst := hg_strict
            ⟨le_of_lt ha_gt, le_trans (le_of_lt hab) (le_of_lt hb_lt)⟩
            ⟨le_trans (le_of_lt ha_gt) hxH.1, le_trans hxH.2 (le_of_lt hb_lt)⟩ hgt
          have : g (x 0) = f x := by rw [← hcoord_eq x]
          linarith [hga, hfx]
        rw [← hcoord_eq x, hx0]
      · rintro rfl
        exact ⟨⟨le_refl a, le_of_lt hab⟩, hga⟩
    rw [hset]
    exact hsingleton_face (emb a)
  · -- H ∩ f⁻¹ {high} = {emb b}
    have hset : H ∩ f ⁻¹' {high} = {emb b} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hxH, hfx⟩
        have hx0 : x 0 = b := by
          by_contra hne
          have hlt : x 0 < b := lt_of_le_of_ne hxH.2 hne
          have hst := hg_strict
            ⟨le_trans (le_of_lt ha_gt) hxH.1, le_trans hxH.2 (le_of_lt hb_lt)⟩
            ⟨le_trans (le_of_lt ha_gt) (le_of_lt hab), le_of_lt hb_lt⟩ hlt
          have : g (x 0) = f x := by rw [← hcoord_eq x]
          linarith [hgb, hfx]
        rw [← hcoord_eq x, hx0]
      · rintro rfl
        exact ⟨⟨le_of_lt hab, le_refl b⟩, hgb⟩
    rw [hset]
    exact hsingleton_face (emb b)
  · -- IsFlowSaturated via clopen in slab
    let W : Set (Coordinates 1) := {x | x 0 ∈ Ioo (t₀ - δ) (t₀ + δ)}
    have hW_open : IsOpen W := isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).continuous
    apply isFlowSaturated_of_eq_inter_isOpen hH_comp.isClosed hW_open
    ext x
    constructor
    · intro hx
      have hslab : x ∈ {y ∈ U | f y ∈ Icc low high} := by
        refine ⟨hH_sub_U hx, ?_, ?_⟩
        · rw [← hcoord_eq x]
          have h1 := hg_strict.monotoneOn
            ⟨le_of_lt ha_gt, le_trans (le_of_lt hab) (le_of_lt hb_lt)⟩
            ⟨le_trans (le_of_lt ha_gt) hx.1, le_trans hx.2 (le_of_lt hb_lt)⟩ hx.1
          change low ≤ g (x 0)
          linarith [hga]
        · rw [← hcoord_eq x]
          have h1 := hg_strict.monotoneOn
            ⟨le_trans (le_of_lt ha_gt) hx.1, le_trans hx.2 (le_of_lt hb_lt)⟩
            ⟨le_trans (le_of_lt ha_gt) (le_of_lt hab), le_of_lt hb_lt⟩ hx.2
          change g (x 0) ≤ high
          linarith [hgb]
      exact ⟨hslab, ⟨lt_of_lt_of_le ha_gt hx.1, lt_of_le_of_lt hx.2 hb_lt⟩⟩
    · rintro ⟨⟨_, hlo, hhi⟩, hW⟩
      have hgx : g (x 0) = f x := by rw [← hcoord_eq x]
      have hx_Icc : x 0 ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_of_lt hW.1, le_of_lt hW.2⟩
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hst := hg_strict hx_Icc
          ⟨le_of_lt ha_gt, le_trans (le_of_lt hab) (le_of_lt hb_lt)⟩ hlt
        linarith [hga, hgx]
      · by_contra hgt
        push Not at hgt
        have hst := hg_strict
          ⟨le_trans (le_of_lt ha_gt) (le_of_lt hab), le_of_lt hb_lt⟩ hx_Icc hgt
        linarith [hgb, hgx]

private lemma cylindricalBall_one
    {U : Set (Coordinates 1)} {f : Coordinates 1 → ℝ} {x₀ : Coordinates 1}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hisol : ∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) :
    ∃ H : Set (Coordinates 1), IsCylindricalBall U f x₀ H := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set δ : ℝ := r / 2
  have hδ : 0 < δ := by positivity
  have hball : Metric.closedBall x₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hr_sub
  let emb : ℝ → Coordinates 1 := fun s => WithLp.toLp 2 (fun _ : Fin 1 => s)
  let g : ℝ → ℝ := fun s => f (emb s)
  set t₀ : ℝ := x₀ 0
  have hemb_eq_smul : ∀ s : ℝ, emb s = s • (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : Coordinates 1) := by
    intro s; ext i; fin_cases i; simp [emb]
  have hemb_dist : ∀ s : ℝ, dist (emb s) x₀ = |s - t₀| := by
    intro s
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [emb, t₀, Real.sqrt_sq_eq_abs]
  have hemb_mem : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), emb s ∈ Metric.closedBall x₀ δ := by
    intro s hs
    rw [Metric.mem_closedBall, hemb_dist, abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hemb_smooth : ContDiff ℝ ∞ emb := by
    have : emb = fun s : ℝ => s • (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : Coordinates 1) :=
      funext hemb_eq_smul
    rw [this]
    exact contDiff_id.smul contDiff_const
  have hemb_deriv : ∀ s : ℝ, HasDerivAt emb (PiLp.single 2 (0 : Fin 1) 1) s := by
    intro s
    have : emb = fun t : ℝ => t • (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : Coordinates 1) :=
      funext hemb_eq_smul
    rw [this]
    simpa using (hasDerivAt_id s).smul_const (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : Coordinates 1)
  have hg_deriv_eq : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ),
      deriv g s = fderiv ℝ f (emb s) (PiLp.single 2 0 1) := by
    intro s hs
    have hfd : HasFDerivAt f (fderiv ℝ f (emb s)) (emb s) :=
      ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hball (hemb_mem s hs)))).hasFDerivAt
    exact (hfd.comp_hasDerivAt s (hemb_deriv s)).deriv
  have hg_deriv_cont : ContinuousOn (deriv g) (Icc (t₀ - δ) (t₀ + δ)) := by
    have hopen : IsOpen (emb ⁻¹' U) := hU.preimage hemb_smooth.continuous
    have hg_smooth : ContDiffOn ℝ ∞ g (emb ⁻¹' U) :=
      hf.comp hemb_smooth.contDiffOn (fun _ h => h)
    have h1 : ContDiffOn ℝ (1 : ℕ) g (emb ⁻¹' U) := hg_smooth.of_le (by simp)
    have hfd_cont : ContinuousOn (fderiv ℝ g) (emb ⁻¹' U) :=
      contDiffOn_zero.mp (((contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : ℕ)) hopen).mp h1).2.2)
    have hdg_cont : ContinuousOn (deriv g) (emb ⁻¹' U) := by
      have heq : deriv g = fun s => fderiv ℝ g s 1 := by
        ext s; rw [fderiv_eq_smul_deriv]; simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd_cont
    exact hdg_cont.mono (fun s hs => hball (hemb_mem s hs))
  have hg_deriv_ne : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), s ≠ t₀ → deriv g s ≠ 0 := by
    intro s hs hne h0
    rw [hg_deriv_eq s hs] at h0
    have hemb_ne : emb s ≠ x₀ := by
      intro hEq
      have := congrArg (fun v : Coordinates 1 => v 0) hEq
      exact hne this
    apply hisol (emb s) (hball (hemb_mem s hs)) hemb_ne
    ext v
    have hv : v = (v 0) • (PiLp.single 2 (0 : Fin 1) 1 : Coordinates 1) := by
      ext i; fin_cases i; simp
    rw [hv, map_smul, h0, smul_zero, zero_apply]
  have hsign_right : (∀ s ∈ Ioc t₀ (t₀ + δ), 0 < deriv g s) ∨
      (∀ s ∈ Ioc t₀ (t₀ + δ), deriv g s < 0) := by
    have hne_end := hg_deriv_ne (t₀ + δ) ⟨by linarith, le_refl _⟩ (by linarith)
    rcases lt_or_gt_of_ne hne_end with hneg | hpos
    · right
      intro s hs
      by_contra hge
      push Not at hge
      have hpos_s : 0 < deriv g s := lt_of_le_of_ne hge (Ne.symm (hg_deriv_ne s ⟨by linarith [hs.1], hs.2⟩ (ne_of_gt hs.1)))
      have hcont_sub : ContinuousOn (deriv g) (Icc s (t₀ + δ)) :=
        hg_deriv_cont.mono (Icc_subset_Icc (by linarith [hs.1]) (le_refl _))
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hs.2 hcont_sub ⟨le_of_lt hneg, le_of_lt hpos_s⟩
      exact hg_deriv_ne c ⟨by linarith [hs.1, hc.1], hc.2⟩ (by linarith [hs.1, hc.1]) hgc
    · left
      intro s hs
      by_contra hle
      push Not at hle
      have hneg_s : deriv g s < 0 := lt_of_le_of_ne hle (hg_deriv_ne s ⟨by linarith [hs.1], hs.2⟩ (ne_of_gt hs.1))
      have hcont_sub : ContinuousOn (deriv g) (Icc s (t₀ + δ)) :=
        hg_deriv_cont.mono (Icc_subset_Icc (by linarith [hs.1]) (le_refl _))
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hs.2 hcont_sub ⟨le_of_lt hneg_s, le_of_lt hpos⟩
      exact hg_deriv_ne c ⟨by linarith [hs.1, hc.1], hc.2⟩ (by linarith [hs.1, hc.1]) hgc
  have hsign_left : (∀ s ∈ Ico (t₀ - δ) t₀, 0 < deriv g s) ∨
      (∀ s ∈ Ico (t₀ - δ) t₀, deriv g s < 0) := by
    have hne_end := hg_deriv_ne (t₀ - δ) ⟨le_refl _, by linarith⟩ (by linarith)
    rcases lt_or_gt_of_ne hne_end with hneg | hpos
    · right
      intro s hs
      by_contra hge
      push Not at hge
      have hpos_s : 0 < deriv g s := lt_of_le_of_ne hge (Ne.symm (hg_deriv_ne s ⟨hs.1, by linarith [hs.2]⟩ (ne_of_lt hs.2)))
      have hcont_sub : ContinuousOn (deriv g) (Icc (t₀ - δ) s) :=
        hg_deriv_cont.mono (Icc_subset_Icc (le_refl _) (by linarith [hs.2]))
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hs.1 hcont_sub ⟨le_of_lt hneg, le_of_lt hpos_s⟩
      exact hg_deriv_ne c ⟨hc.1, by linarith [hs.2, hc.2]⟩ (by linarith [hs.2, hc.2]) hgc
    · left
      intro s hs
      by_contra hle
      push Not at hle
      have hneg_s : deriv g s < 0 := lt_of_le_of_ne hle (hg_deriv_ne s ⟨hs.1, by linarith [hs.2]⟩ (ne_of_lt hs.2))
      have hcont_sub : ContinuousOn (deriv g) (Icc (t₀ - δ) s) :=
        hg_deriv_cont.mono (Icc_subset_Icc (le_refl _) (by linarith [hs.2]))
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hs.1 hcont_sub ⟨le_of_lt hneg_s, le_of_lt hpos⟩
      exact hg_deriv_ne c ⟨hc.1, by linarith [hs.2, hc.2]⟩ (by linarith [hs.2, hc.2]) hgc
  have hrad_formula : ∀ x ∈ Metric.closedBall x₀ δ,
      fderiv ℝ f x (x - x₀) = (x 0 - t₀) * deriv g (x 0) := by
    intro x hx
    have hcb : x 0 ∈ Icc (t₀ - δ) (t₀ + δ) := by
      have hd : |x 0 - t₀| ≤ δ := by
        have h1 : emb (x 0) = x := by ext i; fin_cases i; rfl
        rw [← hemb_dist, h1]
        exact Metric.mem_closedBall.mp hx
      rw [abs_le] at hd
      exact ⟨by linarith, by linarith⟩
    have hsub : x - x₀ = (x 0 - t₀) • (PiLp.single 2 (0 : Fin 1) 1 : Coordinates 1) := by
      ext i; fin_cases i; simp [t₀]
    have h1 : emb (x 0) = x := by ext i; fin_cases i; rfl
    rw [hsub, map_smul, smul_eq_mul, hg_deriv_eq (x 0) hcb, h1]
  rcases hsign_left with hl_pos | hl_neg <;> rcases hsign_right with hr_pos | hr_neg
  · refine cylindricalBall_one_monotone_inc hf hδ hball ?_
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hl_pos t ⟨ht.1, hlt⟩
    · exact hr_pos t ⟨hgt, ht.2⟩
  · refine cylindricalBall_radial_neg (le_refl 1) hU hf hδ hball ?_
    intro x hx hne
    rw [hrad_formula x hx]
    have hx0_ne : x 0 ≠ t₀ := fun h => hne (by ext i; fin_cases i; exact h)
    have hx_Icc : x 0 ∈ Icc (t₀ - δ) (t₀ + δ) := by
      have hd : |x 0 - t₀| ≤ δ := by
        have h1 : emb (x 0) = x := by ext i; fin_cases i; rfl
        rw [← hemb_dist, h1]
        exact Metric.mem_closedBall.mp hx
      rw [abs_le] at hd
      exact ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
    · exact mul_neg_of_neg_of_pos (by linarith) (hl_pos (x 0) ⟨hx_Icc.1, hlt⟩)
    · exact mul_neg_of_pos_of_neg (by linarith) (hr_neg (x 0) ⟨hgt, hx_Icc.2⟩)
  · refine cylindricalBall_radial_pos (le_refl 1) hU hf hδ hball ?_
    intro x hx hne
    rw [hrad_formula x hx]
    have hx0_ne : x 0 ≠ t₀ := fun h => hne (by ext i; fin_cases i; exact h)
    have hx_Icc : x 0 ∈ Icc (t₀ - δ) (t₀ + δ) := by
      have hd : |x 0 - t₀| ≤ δ := by
        have h1 : emb (x 0) = x := by ext i; fin_cases i; rfl
        rw [← hemb_dist, h1]
        exact Metric.mem_closedBall.mp hx
      rw [abs_le] at hd
      exact ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (by linarith) (hl_neg (x 0) ⟨hx_Icc.1, hlt⟩)
    · exact mul_pos (by linarith) (hr_pos (x 0) ⟨hgt, hx_Icc.2⟩)
  · have hneg_pos : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ →
        0 < deriv (fun s : ℝ => (-f) (emb s)) t := by
      intro t ht hne
      have heq : (fun s : ℝ => (-f) (emb s)) = -g := rfl
      rw [heq, deriv.neg]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hl_neg t ⟨ht.1, hlt⟩]
      · linarith [hr_neg t ⟨hgt, ht.2⟩]
    obtain ⟨H, hH⟩ := cylindricalBall_one_monotone_inc hf.neg hδ hball hneg_pos
    exact ⟨H, isCylindricalBall_neg hH⟩


private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

private lemma minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact two_le_infty

private lemma hasLocalModel_of_chart_pullback
    {n : ℕ} {S S' model : Set (Coordinates n)} {x : Coordinates n}
    (φ : OpenPartialHomeomorph (Coordinates n) (Coordinates n))
    (hx : x ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ_symm : ContDiffOn ℝ ∞ φ.symm φ.target)
    (heq : ∀ y ∈ φ.source, y ∈ S ↔ φ y ∈ S')
    (hmodel : HasLocalModel S' (φ x) model) :
    HasLocalModel S x model := by
  obtain ⟨chart, hx_chart, hzero, hchart, hchart_symm, hiff⟩ := hmodel
  let c := φ.trans chart
  refine ⟨c, ⟨hx, hx_chart⟩, by simpa [c] using hzero, ?_, ?_, ?_⟩
  · exact hchart.comp (hφ.mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
  · exact hφ_symm.comp (hchart_symm.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · intro y hy
    rw [heq y hy.1]
    exact hiff (φ y) hy.2

/-! ### Section 5a: Parametric smoothness of interval integrals -/

private lemma hasFDerivAt_intervalIntegral_unit
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s)
    {g : E × ℝ → F} (hg : ContDiffOn ℝ ∞ g (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)))
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, g (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ g (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have hs_prod : IsOpen (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := hs.prod isOpen_Ioo
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  set r : ℝ := ρ / 2
  have hr_pos : 0 < r := by positivity
  have hcb_sub : Metric.closedBall x₀ r ⊆ s :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hρ_sub
  let F' : E → ℝ → (E →L[ℝ] F) :=
    fun x t => (fderiv ℝ g (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hdg_cont : ContinuousOn (fderiv ℝ g) (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) :=
    contDiffOn_zero.mp (((contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : ℕ)) hs_prod).mp
      (hg.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))).2.2)
  have hF'_cont : ContinuousOn (fun p : E × ℝ => F' p.1 p.2) (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := by
    let compInl : (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
    exact compInl.continuous.comp_continuousOn hdg_cont
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 / 2 : ℝ) (3 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK_sub : Metric.closedBall x₀ r ×ˢ Icc (0 : ℝ) 1 ⊆ s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2) :=
    Set.prod_mono hcb_sub hIcc_sub
  have hK_comp : IsCompact (Metric.closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ r).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF'_cont.mono hK_sub)
  have huIoc_sub : Set.uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Ioc_subset_Icc_self
  have huIcc_eq : Set.uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall x₀ r) (F := fun x t => g (x, t)) (F' := F') (bound := fun _ => M)
  · exact Metric.closedBall_mem_nhds x₀ hr_pos
  · filter_upwards [hs.mem_nhds hx₀] with x hx
    have hcont_t : ContinuousOn (fun t : ℝ => g (x, t)) (Set.uIoc 0 1) := by
      refine hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro t ht
      exact ⟨hx, hIcc_sub (huIoc_sub ht)⟩
    exact hcont_t.aestronglyMeasurable measurableSet_uIoc
  · refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc_eq]
    exact hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hx₀, hIcc_sub ht⟩)
  · have hcont_t : ContinuousOn (fun t : ℝ => F' x₀ t) (Set.uIoc 0 1) := by
      refine hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro t ht
      exact ⟨hx₀, hIcc_sub (huIoc_sub ht)⟩
    exact hcont_t.aestronglyMeasurable measurableSet_uIoc
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    exact hM (x, t) ⟨hx, huIoc_sub ht⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    have hmem : (x, t) ∈ s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨hcb_sub hx, hIcc_sub (huIoc_sub ht)⟩
    have hg_diff : HasFDerivAt g (fderiv ℝ g (x, t)) (x, t) :=
      ((hg.differentiableOn (by simp)).differentiableAt (hs_prod.mem_nhds hmem)).hasFDerivAt
    have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
      have heq : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) = ContinuousLinearMap.inl ℝ E ℝ := by
        ext v <;> rfl
      rwa [heq] at h1
    exact hg_diff.comp x hinl

private lemma contDiffOn_intervalIntegral_unit_nat
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsOpen s) :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : E × ℝ → F},
      ContDiffOn ℝ ∞ g (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) →
      ContDiffOn ℝ (k : ℕ) (fun x => ∫ t in (0 : ℝ)..1, g (x, t)) s
  | 0, F, _, _, _, g, hg => by
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (hasFDerivAt_intervalIntegral_unit hs hg hx).continuousAt.continuousWithinAt
  | k + 1, F, _, _, _, g, hg => by
    have hs_prod : IsOpen (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := hs.prod isOpen_Ioo
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
      push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (hasFDerivAt_intervalIntegral_unit hs hg hx).differentiableAt.differentiableWithinAt
    · intro hEq
      exact absurd hEq (by simp)
    · let compInl : (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
        (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
      let g' : E × ℝ → (E →L[ℝ] F) := fun p => compInl (fderiv ℝ g p)
      have hg'_smooth : ContDiffOn ℝ ∞ g' (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := by
        have hfd_smooth : ContDiffOn ℝ ∞ (fderiv ℝ g) (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := by
          rw [contDiffOn_infty]
          intro m
          have hm1 : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) :=
            hg.of_le (WithTop.coe_le_coe.mpr (le_top : ((m : ℕ∞) + 1) ≤ ⊤))
          exact ((contDiffOn_succ_iff_fderiv_of_isOpen hs_prod).mp hm1).2.2
        exact compInl.contDiff.comp_contDiffOn hfd_smooth
      have ih := contDiffOn_intervalIntegral_unit_nat hs k hg'_smooth
      refine ih.congr fun x hx => ?_
      exact (hasFDerivAt_intervalIntegral_unit hs hg hx).fderiv

private lemma contDiffOn_intervalIntegral_unit
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s)
    {g : E × ℝ → F} (hg : ContDiffOn ℝ ∞ g (s ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2))) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, g (x, t)) s :=
  contDiffOn_infty.mpr fun k => contDiffOn_intervalIntegral_unit_nat hs k hg

/-! ### Section 5b: Hessian symmetry, definiteness, Hadamard matrix, square root, and Morse Lemma -/

private lemma hessian_isHermitian
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ} {x₀ : Coordinates n}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ v w : Coordinates n,
      fderiv ℝ (fderiv ℝ f) x₀ v w = ∑ i, ∑ j, v i * B i j * w j) :
    B.IsHermitian := by
  have hsymm := (hf.contDiffAt (hU.mem_nhds hx₀)).isSymmSndFDerivAt minSmoothness_two_le_infty
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  have h1 := hB (PiLp.single 2 j 1) (PiLp.single 2 i 1)
  have h2 := hB (PiLp.single 2 i 1) (PiLp.single 2 j 1)
  have h3 : fderiv ℝ (fderiv ℝ f) x₀ (PiLp.single 2 j 1) (PiLp.single 2 i 1) =
      fderiv ℝ (fderiv ℝ f) x₀ (PiLp.single 2 i 1) (PiLp.single 2 j 1) :=
    hsymm.eq _ _
  simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
  linarith

private lemma hessian_quad_eq_eigenvalues
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (u : Coordinates n) :
    (∑ i : Fin n, ∑ j : Fin n, u i * B i j * u j) =
      ∑ k : Fin n, hB.eigenvalues k * (inner ℝ (hB.eigenvectorBasis k) u) ^ 2 := by
  let eb := hB.eigenvectorBasis
  let ev := hB.eigenvalues
  have hu_exp : u = ∑ k : Fin n, inner ℝ (eb k) u • eb k := (eb.sum_repr' u).symm
  have hmul : B.mulVec u.ofLp = ∑ k : Fin n, (ev k * inner ℝ (eb k) u) • (eb k).ofLp := by
    have hu_of : u.ofLp = ∑ k : Fin n, inner ℝ (eb k) u • (eb k).ofLp := by
      conv_lhs => rw [hu_exp]
      ext i; simp
    rw [hu_of, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
  have hlhs : (∑ i : Fin n, ∑ j : Fin n, u i * B i j * u j) =
      inner ℝ u (WithLp.toLp 2 (B.mulVec u.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs]
  have htoLp : WithLp.toLp 2 (B.mulVec u.ofLp) = ∑ k : Fin n, (ev k * inner ℝ (eb k) u) • eb k := by
    ext i; simp [hmul]
  rw [htoLp, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, real_inner_comm]
  ring

private lemma hadamard_matrix
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ} {x₀ : Coordinates n}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hcrit : fderiv ℝ f x₀ = 0)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ v w : Coordinates n,
      fderiv ℝ (fderiv ℝ f) x₀ v w = ∑ i, ∑ j, v i * B i j * w j) :
    ∃ (δ : ℝ) (A_mat : Coordinates n → Fin n → Fin n → ℝ),
      0 < δ ∧ (∀ h ∈ Metric.ball (0 : Coordinates n) δ, x₀ + h ∈ U) ∧
      (∀ i j : Fin n, ContDiffOn ℝ ∞ (fun h => A_mat h i j) (Metric.ball (0 : Coordinates n) δ)) ∧
      (∀ i j : Fin n, A_mat 0 i j = (1 / 2) * B i j) ∧
      (∀ h ∈ Metric.ball (0 : Coordinates n) δ, ∀ i j : Fin n, A_mat h i j = A_mat h j i) ∧
      (∀ h ∈ Metric.ball (0 : Coordinates n) δ,
        f (x₀ + h) - f x₀ = ∑ i : Fin n, ∑ j : Fin n, h i * A_mat h i j * h j) := by
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set δ : ℝ := rU / 4
  have hδ_pos : 0 < δ := by positivity
  have hmaps_U : ∀ p ∈ Metric.ball (0 : Coordinates n) δ ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2),
      x₀ + p.2 • p.1 ∈ U := by
    intro p hp
    apply hrU_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hp1 : ‖p.1‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
    have hp2 : |p.2| < 3 / 2 := abs_lt.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
    have hmul : |p.2| * ‖p.1‖ ≤ (3 / 2) * δ :=
      mul_le_mul (le_of_lt hp2) (le_of_lt hp1) (norm_nonneg _) (by norm_num)
    dsimp only [δ] at hmul
    linarith
  have hfd1_smooth : ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
    rw [contDiffOn_infty]
    intro m
    have hm1 : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f U :=
      hf.of_le (WithTop.coe_le_coe.mpr (le_top : ((m : ℕ∞) + 1) ≤ ⊤))
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hm1).2.2
  have hfd2_smooth : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U := by
    rw [contDiffOn_infty]
    intro m
    have hm1 : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fderiv ℝ f) U :=
      hfd1_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : ((m : ℕ∞) + 1) ≤ ⊤))
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hm1).2.2
  let g_entry : Fin n → Fin n → Coordinates n × ℝ → ℝ := fun i j p =>
    (1 - p.2) * fderiv ℝ (fderiv ℝ f) (x₀ + p.2 • p.1) (PiLp.single 2 i 1) (PiLp.single 2 j 1)
  have hg_entry_smooth : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (g_entry i j) (Metric.ball (0 : Coordinates n) δ ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := by
    intro i j
    have hcomp : ContDiffOn ℝ ∞ (fun p : Coordinates n × ℝ => x₀ + p.2 • p.1)
        (Metric.ball (0 : Coordinates n) δ ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) :=
      (contDiff_const.add (contDiff_snd.smul contDiff_fst)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun p : Coordinates n × ℝ =>
        fderiv ℝ (fderiv ℝ f) (x₀ + p.2 • p.1) (PiLp.single 2 i 1) (PiLp.single 2 j 1))
        (Metric.ball (0 : Coordinates n) δ ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) :=
      ((hfd2_smooth.comp hcomp hmaps_U).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    exact (contDiff_const.sub contDiff_snd).contDiffOn.mul h2
  let A_mat : Coordinates n → Fin n → Fin n → ℝ := fun h i j =>
    ∫ t in (0 : ℝ)..1, g_entry i j (h, t)
  refine ⟨δ, A_mat, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    simpa using hmaps_U (h, 1) ⟨hh, ⟨by norm_num, by norm_num⟩⟩
  · intro i j
    exact contDiffOn_intervalIntegral_unit Metric.isOpen_ball (hg_entry_smooth i j)
  · intro i j
    simp only [A_mat, g_entry, smul_zero, add_zero]
    rw [intervalIntegral.integral_mul_const]
    have hint_half : (∫ t in (0 : ℝ)..1, (1 - t : ℝ)) = 1 / 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - (2 * t ^ (2 - 1)) / 2) t :=
          (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
        have hval : 1 - (2 * t ^ (2 - 1)) / 2 = 1 - t := by ring
        rwa [hval] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    rw [hint_half]
    have hBij := hB (PiLp.single 2 i 1) (PiLp.single 2 j 1)
    simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hBij
    rw [hBij]
  · intro h hh i j
    simp only [A_mat, g_entry]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hmem : x₀ + t • h ∈ U := hmaps_U (h, t) ⟨hh, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hsymm := (hf.contDiffAt (hU.mem_nhds hmem)).isSymmSndFDerivAt minSmoothness_two_le_infty
    rw [hsymm.eq]
  · intro h hh
    let φ₁ : ℝ → ℝ := fun t => f (x₀ + t • h)
    let φ₂ : ℝ → ℝ := fun t => fderiv ℝ f (x₀ + t • h) h
    let ψ : ℝ → ℝ := fun t => φ₁ t + (1 - t) * φ₂ t
    have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt ψ ((1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hmem : x₀ + t • h ∈ U := hmaps_U (h, t) ⟨hh, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      have hlin : HasDerivAt (fun s : ℝ => x₀ + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
      have hd1 : HasDerivAt φ₁ (φ₂ t) t :=
        ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt t hlin
      have hfd1_diff : DifferentiableAt ℝ (fderiv ℝ f) (x₀ + t • h) :=
        (hfd1_smooth.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
      have hd2 : HasDerivAt φ₂ (fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h) t := by
        have hclm := hfd1_diff.hasFDerivAt.comp_hasDerivAt t hlin
        exact (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt t hclm
      have h1sub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1 : ℝ) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hsum : HasDerivAt ψ
          (φ₂ t + ((0 - 1 : ℝ) * φ₂ t + (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h)) t :=
        hd1.add (h1sub.mul hd2)
      have hval : φ₂ t + ((0 - 1 : ℝ) * φ₂ t + (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h) =
          (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h := by ring
      rwa [hval] at hsum
    have hentry_int : ∀ i j : Fin n,
        IntervalIntegrable (fun t : ℝ => g_entry i j (h, t)) MeasureTheory.volume 0 1 := by
      intro i j
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      exact (hg_entry_smooth i j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hh, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    have hbilin_exp : ∀ t : ℝ,
        (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h =
          ∑ i : Fin n, ∑ j : Fin n, h i * g_entry i j (h, t) * h j := by
      intro t
      have h_eq := coord_eq_sum_single h
      calc (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h
          = (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h)
              (∑ i : Fin n, h i • PiLp.single 2 i 1)
              (∑ j : Fin n, h j • PiLp.single 2 j 1) := by rw [← h_eq]
        _ = ∑ j : Fin n, ∑ i : Fin n, h i * g_entry i j (h, t) * h j := by
            simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
              smul_eq_mul, Finset.mul_sum, g_entry]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, h i * g_entry i j (h, t) * h j := Finset.sum_comm
    have hint_inner : ∀ i : Fin n,
        IntervalIntegrable (fun t : ℝ => ∑ j : Fin n, h i * g_entry i j (h, t) * h j)
          MeasureTheory.volume 0 1 := by
      intro i
      have hfn : (fun t : ℝ => ∑ j : Fin n, h i * g_entry i j (h, t) * h j) =
          ∑ j : Fin n, fun t : ℝ => h i * g_entry i j (h, t) * h j := by ext t; simp
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun j _ =>
        ((hentry_int i j).const_mul (h i)).mul_const (h j)
    have hint_eq : (∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h) =
        ∑ i : Fin n, ∑ j : Fin n, h i * A_mat h i j * h j := by
      simp_rw [hbilin_exp]
      rw [intervalIntegral.integral_finsetSum fun i _ => hint_inner i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => ((hentry_int i j).const_mul (h i)).mul_const (h j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A_mat]
      have : (fun t : ℝ => h i * g_entry i j (h, t) * h j) =
          fun t : ℝ => (h i * h j) * g_entry i j (h, t) := by ext t; ring
      rw [this, intervalIntegral.integral_const_mul]
      ring
    have hcont_tot : IntervalIntegrable
        (fun t : ℝ => (1 - t) * fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h) MeasureTheory.volume 0 1 := by
      simp_rw [hbilin_exp]
      have hfn : (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n, h i * g_entry i j (h, t) * h j) =
          ∑ i : Fin n, fun t : ℝ => ∑ j : Fin n, h i * g_entry i j (h, t) * h j := by ext t; simp
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun i _ => hint_inner i
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hcont_tot
    rw [← hint_eq, hftc]
    simp [ψ, φ₁, φ₂, hcrit]

private lemma exists_smooth_matrix_sqrt
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    let V : Submodule ℝ (Fin n → Fin n → ℝ) :=
      { carrier := {S | ∀ i j : Fin n, ∑ k : Fin n, S k i * B k j = ∑ k : Fin n, B i k * S k j}
        add_mem' := fun h₁ h₂ i j => by
          simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, h₁ i j, h₂ i j]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c S hS i j => by
          have hl : ∑ k : Fin n, (c * S k i) * B k j = c * ∑ k : Fin n, S k i * B k j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          have hr : ∑ k : Fin n, B i k * (c * S k j) = c * ∑ k : Fin n, B i k * S k j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          simp only [Pi.smul_apply, smul_eq_mul, hl, hr, hS i j] }
    let I_V : V := ⟨fun i j => if i = j then 1 else 0, fun i j => by simp⟩
    ∃ sqChart : OpenPartialHomeomorph V V,
      I_V ∈ sqChart.source ∧ I_V ∈ sqChart.target ∧ sqChart.symm I_V = I_V ∧
      ContDiffOn ℝ ∞ sqChart.symm sqChart.target ∧
      ∀ (S : V) (i j : Fin n), (sqChart S).1 i j = ∑ k : Fin n, S.1 i k * S.1 k j := by
  intro V I_V
  let J_bil : V × V → V := fun p =>
    ⟨fun i j => (1 / 2 : ℝ) * (∑ k : Fin n, p.1.1 i k * p.2.1 k j +
        ∑ k : Fin n, p.2.1 i k * p.1.1 k j), fun i j => by
      have hprod : ∀ (X Y : V),
          ∑ k : Fin n, (∑ m : Fin n, X.1 k m * Y.1 m i) * B k j =
            ∑ m : Fin n, B i m * (∑ k : Fin n, Y.1 m k * X.1 k j) := by
        intro X Y
        calc ∑ k : Fin n, (∑ m : Fin n, X.1 k m * Y.1 m i) * B k j
            = ∑ m : Fin n, Y.1 m i * (∑ k : Fin n, X.1 k m * B k j) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ m : Fin n, Y.1 m i * (∑ k : Fin n, B m k * X.1 k j) := by
              refine Finset.sum_congr rfl fun m _ => by rw [X.2 m j]
          _ = ∑ k : Fin n, (∑ m : Fin n, Y.1 m i * B m k) * X.1 k j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ k : Fin n, (∑ m : Fin n, B i m * Y.1 m k) * X.1 k j := by
              refine Finset.sum_congr rfl fun k _ => by rw [Y.2 i k]
          _ = ∑ m : Fin n, B i m * (∑ k : Fin n, Y.1 m k * X.1 k j) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
      have hl : ∑ k : Fin n, ((1 / 2 : ℝ) * (∑ m : Fin n, p.1.1 k m * p.2.1 m i +
            ∑ m : Fin n, p.2.1 k m * p.1.1 m i)) * B k j =
          (1 / 2 : ℝ) * (∑ k : Fin n, (∑ m : Fin n, p.1.1 k m * p.2.1 m i) * B k j +
            ∑ k : Fin n, (∑ m : Fin n, p.2.1 k m * p.1.1 m i) * B k j) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hr : ∑ k : Fin n, B i k * ((1 / 2 : ℝ) * (∑ m : Fin n, p.1.1 k m * p.2.1 m j +
            ∑ m : Fin n, p.2.1 k m * p.1.1 m j)) =
          (1 / 2 : ℝ) * (∑ k : Fin n, B i k * (∑ m : Fin n, p.1.1 k m * p.2.1 m j) +
            ∑ k : Fin n, B i k * (∑ m : Fin n, p.2.1 k m * p.1.1 m j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hl, hr, hprod p.1 p.2, hprod p.2 p.1, add_comm]⟩
  have hJ_bil : IsBoundedBilinearMap ℝ J_bil :=
    { add_left := fun S₁ S₁' S₂ => by
        apply Subtype.ext; ext i j
        simp only [J_bil, Submodule.coe_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      smul_left := fun c S₁ S₂ => by
        apply Subtype.ext; ext i j
        simp only [J_bil, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ k : Fin n, (c * S₁.1 i k) * S₂.1 k j = c * ∑ k : Fin n, S₁.1 i k * S₂.1 k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have h2 : ∑ k : Fin n, S₂.1 i k * (c * S₁.1 k j) = c * ∑ k : Fin n, S₂.1 i k * S₁.1 k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, h2]; ring
      add_right := fun S₁ S₂ S₃ => by
        apply Subtype.ext; ext i j
        simp only [J_bil, Submodule.coe_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      smul_right := fun c S₁ S₂ => by
        apply Subtype.ext; ext i j
        simp only [J_bil, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ k : Fin n, S₁.1 i k * (c * S₂.1 k j) = c * ∑ k : Fin n, S₁.1 i k * S₂.1 k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have h2 : ∑ k : Fin n, (c * S₂.1 i k) * S₁.1 k j = c * ∑ k : Fin n, S₂.1 i k * S₁.1 k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, h2]; ring
      bound := by
        refine ⟨(n : ℝ) + 1, by positivity, fun S₁ S₂ => ?_⟩
        change ‖(J_bil (S₁, S₂)).1‖ ≤ ((n : ℝ) + 1) * ‖S₁‖ * ‖S₂‖
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        have hentry : ∀ (X : V) (a b : Fin n), ‖X.1 a b‖ ≤ ‖X‖ := fun X a b =>
          (norm_le_pi_norm (X.1 a) b).trans (norm_le_pi_norm X.1 a)
        have hsum_le : ∀ (X Y : V), ‖∑ k : Fin n, X.1 i k * Y.1 k j‖ ≤ (n : ℝ) * ‖X‖ * ‖Y‖ := by
          intro X Y
          calc ‖∑ k : Fin n, X.1 i k * Y.1 k j‖
              ≤ ∑ k : Fin n, ‖X.1 i k * Y.1 k j‖ := norm_sum_le _ _
            _ ≤ ∑ _k : Fin n, (‖X‖ * ‖Y‖) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [norm_mul]
                exact mul_le_mul (hentry X i k) (hentry Y k j) (norm_nonneg _) (norm_nonneg _)
            _ = (n : ℝ) * ‖X‖ * ‖Y‖ := by simp [mul_assoc]
        have h1 := hsum_le S₁ S₂
        have h2 := hsum_le S₂ S₁
        have htri : ‖∑ k : Fin n, S₁.1 i k * S₂.1 k j + ∑ k : Fin n, S₂.1 i k * S₁.1 k j‖ ≤
            2 * ((n : ℝ) * ‖S₁‖ * ‖S₂‖) := by
          calc _ ≤ ‖∑ k : Fin n, S₁.1 i k * S₂.1 k j‖ + ‖∑ k : Fin n, S₂.1 i k * S₁.1 k j‖ :=
                norm_add_le _ _
            _ ≤ (n : ℝ) * ‖S₁‖ * ‖S₂‖ + (n : ℝ) * ‖S₂‖ * ‖S₁‖ := add_le_add h1 h2
            _ = 2 * ((n : ℝ) * ‖S₁‖ * ‖S₂‖) := by ring
        have hnn : 0 ≤ ‖S₁‖ * ‖S₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        change ‖(1 / 2 : ℝ) * (∑ k : Fin n, S₁.1 i k * S₂.1 k j +
            ∑ k : Fin n, S₂.1 i k * S₁.1 k j)‖ ≤ ((n : ℝ) + 1) * ‖S₁‖ * ‖S₂‖
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith }
  let sq : V → V := fun S => J_bil (S, S)
  have hsq_val : ∀ (S : V) (i j : Fin n), (sq S).1 i j = ∑ k : Fin n, S.1 i k * S.1 k j := by
    intro S i j
    change (1 / 2 : ℝ) * (∑ k : Fin n, S.1 i k * S.1 k j + ∑ k : Fin n, S.1 i k * S.1 k j) = _
    ring
  have hsq_smooth : ContDiff ℝ ∞ sq :=
    hJ_bil.contDiff.comp (contDiff_id.prodMk contDiff_id)
  let twoId : V ≃L[ℝ] V :=
    (ContinuousLinearEquiv.refl ℝ V).trans
      { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ V (2 : ℝ) (by norm_num)
        continuous_toFun := continuous_const.smul continuous_id
        continuous_invFun := continuous_const.smul continuous_id }
  have hsq_deriv : HasFDerivAt sq (twoId : V →L[ℝ] V) I_V := by
    have hbil := hJ_bil.hasFDerivAt (I_V, I_V)
    have hcomp := HasFDerivAt.comp (f := fun S : V => (S, S)) I_V hbil
      ((hasFDerivAt_id (𝕜 := ℝ) I_V).prodMk (hasFDerivAt_id (𝕜 := ℝ) I_V))
    have hder : (hJ_bil.deriv (I_V, I_V)).comp
        ((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)) =
        (twoId : V →L[ℝ] V) := by
      apply ContinuousLinearMap.ext
      intro H
      apply Subtype.ext
      ext i j
      change (1 / 2 : ℝ) * (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * H.1 k j +
          ∑ k : Fin n, H.1 i k * (if k = j then (1 : ℝ) else 0)) +
        (1 / 2 : ℝ) * (∑ k : Fin n, H.1 i k * (if k = j then (1 : ℝ) else 0) +
          ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * H.1 k j) = 2 * H.1 i j
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rwa [hder] at hcomp
  obtain ⟨sqChart, hIV_src, _, hsq_coe, _, hsq_symm_smooth⟩ :=
    exists_smooth_chart isOpen_univ (mem_univ I_V) hsq_smooth.contDiffOn hsq_deriv
  have hsq_IV : sqChart I_V = I_V := by
    rw [hsq_coe]; apply Subtype.ext; ext i j
    rw [hsq_val]
    simp [I_V]
  have hIV_tgt : I_V ∈ sqChart.target := hsq_IV ▸ sqChart.map_source hIV_src
  have hsymm_IV : sqChart.symm I_V = I_V := by
    conv_lhs => rw [← hsq_IV]
    exact sqChart.left_inv hIV_src
  exact ⟨sqChart, hIV_src, hIV_tgt, hsymm_IV, hsq_symm_smooth, fun S i j => hsq_coe S ▸ hsq_val S i j⟩

private lemma morse_lemma
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ}
    {x₀ : Coordinates n} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hcrit : fderiv ℝ f x₀ = 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_det : B.det ≠ 0)
    (hB : ∀ v w : Coordinates n,
      fderiv ℝ (fderiv ℝ f) x₀ v w = ∑ i, ∑ j, v i * B i j * w j) :
    ∃ (I_pos I_neg : Finset (Fin n)) (φ : OpenPartialHomeomorph (Coordinates n) (Coordinates n)),
      Disjoint I_neg I_pos ∧ I_neg ∪ I_pos = Finset.univ ∧
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source,
        f x = f x₀ + (∑ i ∈ I_pos, (φ x i) ^ 2) - (∑ i ∈ I_neg, (φ x i) ^ 2)) := by
  have hB_herm : B.IsHermitian := hessian_isHermitian hU hx₀ hf hB
  have hB_symm : ∀ i j : Fin n, B j i = B i j := by
    intro i j
    have := congrFun (congrFun hB_herm i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det)
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det)
  have hB_inv_symm : ∀ i j : Fin n, B⁻¹ j i = B⁻¹ i j := by
    have htr : (B⁻¹).transpose = B⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      have : B.transpose = B := by ext i j; exact hB_symm i j
      rw [this]
    intro i j
    have := congrFun (congrFun htr i) j
    simpa [Matrix.transpose_apply] using this
  let ev : Fin n → ℝ := hB_herm.eigenvalues
  let eb : OrthonormalBasis (Fin n) ℝ (Coordinates n) := hB_herm.eigenvectorBasis
  have hev_ne : ∀ i : Fin n, ev i ≠ 0 := by
    have hdet : B.det = ∏ i : Fin n, ev i := by simpa [ev] using hB_herm.det_eq_prod_eigenvalues
    rw [hdet] at hB_det
    intro i
    exact Finset.prod_ne_zero_iff.mp hB_det i (Finset.mem_univ i)
  let I_pos : Finset (Fin n) := Finset.univ.filter (fun i => 0 < ev i)
  let I_neg : Finset (Fin n) := Finset.univ.filter (fun i => ev i < 0)
  have hdisj : Disjoint I_neg I_pos := by
    rw [Finset.disjoint_left]
    intro i hi_neg hi_pos
    simp only [I_neg, I_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi_neg hi_pos
    linarith
  have hunion : I_neg ∪ I_pos = Finset.univ := by
    ext i
    simp only [I_neg, I_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hev_ne i)
  -- Step 1: Hadamard matrix A_mat
  obtain ⟨δ, A_mat, hδ_pos, hmaps_U, hA_mat_smooth, hA_mat_zero, hA_mat_symm, hHadamard⟩ :=
    hadamard_matrix hU hx₀ hf hcrit hB
  -- Step 2: Matrix square root R_mat in B-self-adjoint matrix subspace V
  let V : Submodule ℝ (Fin n → Fin n → ℝ) :=
    { carrier := {S | ∀ i j : Fin n, ∑ k : Fin n, S k i * B k j = ∑ k : Fin n, B i k * S k j}
      add_mem' := fun h₁ h₂ i j => by
        simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, h₁ i j, h₂ i j]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c S hS i j => by
        have hl : ∑ k : Fin n, (c * S k i) * B k j = c * ∑ k : Fin n, S k i * B k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have hr : ∑ k : Fin n, B i k * (c * S k j) = c * ∑ k : Fin n, B i k * S k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        simp only [Pi.smul_apply, smul_eq_mul, hl, hr, hS i j] }
  let I_V : V := ⟨fun i j => if i = j then 1 else 0, fun i j => by simp⟩
  obtain ⟨sqChart, _, hIV_tgt, hsymm_IV, hsq_symm_smooth, hsq_val⟩ :=
    exists_smooth_matrix_sqrt B
  let M_raw : Coordinates n → Fin n → Fin n → ℝ := fun h i j =>
    ∑ k : Fin n, (2 * B⁻¹ i k) * A_mat h k j
  have hB_M_raw : ∀ h i j, ∑ k : Fin n, B i k * M_raw h k j = 2 * A_mat h i j := by
    intro h i j
    simp only [M_raw, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ m : Fin n, ∑ k : Fin n, B i k * (2 * B⁻¹ k m * A_mat h m j) =
        ((1 : Matrix (Fin n) (Fin n) ℝ) i m) * (2 * A_mat h m j) := by
      intro m
      have h1 : ∑ k : Fin n, B i k * (2 * B⁻¹ k m * A_mat h m j) =
          (∑ k : Fin n, B i k * B⁻¹ k m) * (2 * A_mat h m j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      have hmul : ∑ k : Fin n, B i k * B⁻¹ k m = (1 : Matrix (Fin n) (Fin n) ℝ) i m := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hB_mul_inv i) m
      rw [hmul]
    simp only [hstep, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hM_mem_V : ∀ h ∈ Metric.ball (0 : Coordinates n) δ, M_raw h ∈ V := by
    intro h hh i j
    rw [hB_M_raw h i j]
    simp only [M_raw, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ m : Fin n, ∑ k : Fin n, 2 * B⁻¹ k m * A_mat h m i * B k j =
        ((1 : Matrix (Fin n) (Fin n) ℝ) m j) * (2 * A_mat h m i) := by
      intro m
      have h1 : ∑ k : Fin n, 2 * B⁻¹ k m * A_mat h m i * B k j =
          (∑ k : Fin n, B⁻¹ m k * B k j) * (2 * A_mat h m i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [hB_inv_symm m k]; ring
      rw [h1]
      have hmul : ∑ k : Fin n, B⁻¹ m k * B k j = (1 : Matrix (Fin n) (Fin n) ℝ) m j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hB_inv_mul m) j
      rw [hmul]
    simp only [hstep, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hA_mat_symm h hh j i]
  have hM_raw_smooth : ContDiffOn ℝ ∞ M_raw (Metric.ball (0 : Coordinates n) δ) := by
    rw [contDiffOn_pi]; intro i
    rw [contDiffOn_pi]; intro j
    exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (hA_mat_smooth k j)
  obtain ⟨projV, hprojV⟩ := Submodule.exists_isCompl V
  let pV : (Fin n → Fin n → ℝ) →L[ℝ] V := (V.projectionOnto projV hprojV).toContinuousLinearMap
  let M_V : Coordinates n → V := fun h => pV (M_raw h)
  have hM_V_smooth : ContDiffOn ℝ ∞ M_V (Metric.ball (0 : Coordinates n) δ) :=
    pV.contDiff.comp_contDiffOn hM_raw_smooth
  have hM_V_val : ∀ h ∈ Metric.ball (0 : Coordinates n) δ, (M_V h).1 = M_raw h := by
    intro h hh
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hprojV ⟨M_raw h, hM_mem_V h hh⟩)
  have hM_V_zero : M_V 0 = I_V := by
    apply Subtype.ext; ext i j
    rw [hM_V_val 0 (Metric.mem_ball_self hδ_pos)]
    simp only [M_raw, hA_mat_zero, I_V]
    have h1 : ∑ k : Fin n, 2 * B⁻¹ i k * (1 / 2 * B k j) = ∑ k : Fin n, B⁻¹ i k * B k j :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have hmul : ∑ k : Fin n, B⁻¹ i k * B k j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hB_inv_mul i) j
    simpa [Matrix.one_apply] using hmul
  have hM_V_cont : ContinuousAt M_V 0 :=
    hM_V_smooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  have hpre_open : Metric.ball (0 : Coordinates n) δ ∩ M_V ⁻¹' sqChart.target ∈ 𝓝 (0 : Coordinates n) :=
    Filter.inter_mem (Metric.ball_mem_nhds 0 hδ_pos)
      (hM_V_cont.preimage_mem_nhds (sqChart.open_target.mem_nhds (hM_V_zero ▸ hIV_tgt)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_open
  let R_mat : Coordinates n → Fin n → Fin n → ℝ := fun h => (sqChart.symm (M_V h)).1
  have hR_smooth : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun h => R_mat h i j) (Metric.ball (0 : Coordinates n) δ₁) := by
    have hR_all : ContDiffOn ℝ ∞ R_mat (Metric.ball (0 : Coordinates n) δ₁) := by
      have h1 : ContDiffOn ℝ ∞ (fun h => sqChart.symm (M_V h)) (Metric.ball (0 : Coordinates n) δ₁) :=
        hsq_symm_smooth.comp (hM_V_smooth.mono (fun h hh => (hδ₁_sub hh).1))
          (fun h hh => (hδ₁_sub hh).2)
      exact V.subtypeL.contDiff.comp_contDiffOn h1
    intro i j
    exact (contDiffOn_pi.mp ((contDiffOn_pi.mp hR_all) i)) j
  have hR_zero : ∀ i j : Fin n, R_mat 0 i j = if i = j then 1 else 0 := by
    intro i j
    change (sqChart.symm (M_V 0)).1 i j = _
    rw [hM_V_zero, hsymm_IV]
  have hR_quad : ∀ h ∈ Metric.ball (0 : Coordinates n) δ₁,
      let u : Coordinates n := WithLp.toLp 2 (fun i : Fin n => ∑ j : Fin n, R_mat h i j * h j)
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, u i * B i j * u j) =
        ∑ a : Fin n, ∑ b : Fin n, h a * A_mat h a b * h b := by
    intro h hh u
    let S : V := sqChart.symm (M_V h)
    have hS_sq : ∀ i j : Fin n, ∑ k : Fin n, S.1 i k * S.1 k j = M_raw h i j := by
      intro i j
      rw [← hsq_val S i j, sqChart.right_inv (hδ₁_sub hh).2, hM_V_val h (hδ₁_sub hh).1]
    have hinner_id : ∀ a b : Fin n,
        ∑ i : Fin n, ∑ j : Fin n, S.1 i a * B i j * S.1 j b = 2 * A_mat h a b := by
      intro a b
      calc ∑ i : Fin n, ∑ j : Fin n, S.1 i a * B i j * S.1 j b
          = ∑ j : Fin n, (∑ i : Fin n, S.1 i a * B i j) * S.1 j b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ j : Fin n, (∑ i : Fin n, B a i * S.1 i j) * S.1 j b := by
            refine Finset.sum_congr rfl fun j _ => by rw [S.2 a j]
        _ = ∑ i : Fin n, B a i * (∑ j : Fin n, S.1 i j * S.1 j b) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, B a i * M_raw h i b := by
            refine Finset.sum_congr rfl fun i _ => by rw [hS_sq i b]
        _ = 2 * A_mat h a b := hB_M_raw h a b
    have hexpand : ∑ i : Fin n, ∑ j : Fin n, u i * B i j * u j =
        ∑ a : Fin n, ∑ b : Fin n, h a * (∑ i : Fin n, ∑ j : Fin n, S.1 i a * B i j * S.1 j b) * h b := by
      simp only [u]
      calc ∑ i : Fin n, ∑ j : Fin n, (∑ a : Fin n, S.1 i a * h a) * B i j * (∑ b : Fin n, S.1 j b * h b)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, h a * (S.1 i a * B i j * S.1 j b) * h b := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n, h a * (S.1 i a * B i j * S.1 j b) * h b := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, h a * (S.1 i a * B i j * S.1 j b) * h b :=
            Finset.sum_comm
        _ = ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n, h a * (S.1 i a * B i j * S.1 j b) * h b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, h a * (S.1 i a * B i j * S.1 j b) * h b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, h a * (∑ i : Fin n, ∑ j : Fin n, S.1 i a * B i j * S.1 j b) * h b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hinner_id a b]
    ring
  -- Step 3: Diagonalizing linear equivalence L and Morse coordinate map Φ
  let scale : Fin n → ℝ := fun k => Real.sqrt (|ev k| / 2)
  have hscale_pos : ∀ k : Fin n, 0 < scale k := fun k =>
    Real.sqrt_pos.mpr (by positivity [abs_pos.mpr (hev_ne k)])
  let L_clm : Coordinates n →L[ℝ] Coordinates n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin n => scale k • (innerSL ℝ (eb k)))
  have hL_inj : Function.Injective L_clm := by
    intro v₁ v₂ hv
    have hsub : L_clm (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hv_inner : ∀ k : Fin n, inner ℝ (eb k) (v₁ - v₂) = 0 := by
      intro k
      have hk := congrArg (fun w : Coordinates n => w k) hsub
      change scale k * inner ℝ (eb k) (v₁ - v₂) = 0 at hk
      exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt (hscale_pos k))
    exact sub_eq_zero.mp (by rw [← eb.sum_repr' (v₁ - v₂)]; simp [hv_inner])
  let L_equiv : Coordinates n ≃L[ℝ] Coordinates n :=
    (LinearEquiv.ofBijective L_clm.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hL_quad : ∀ u : Coordinates n,
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, u i * B i j * u j) =
        (∑ i ∈ I_pos, (L_equiv u i) ^ 2) - (∑ i ∈ I_neg, (L_equiv u i) ^ 2) := by
    intro u
    rw [hessian_quad_eq_eigenvalues hB_herm u, Finset.mul_sum, ← hunion, Finset.sum_union hdisj,
      sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : 0 < ev k := (Finset.mem_filter.mp hk).2
      have hLk : L_equiv u k = scale k * inner ℝ (eb k) u := rfl
      rw [hLk, mul_pow, Real.sq_sqrt (by positivity), abs_of_pos hk_pos]
      ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_neg : ev k < 0 := (Finset.mem_filter.mp hk).2
      have hLk : L_equiv u k = scale k * inner ℝ (eb k) u := rfl
      rw [hLk, mul_pow, Real.sq_sqrt (by positivity), abs_of_neg hk_neg]
      ring
  let ψ_map : Coordinates n → Coordinates n := fun x =>
    WithLp.toLp 2 (fun i : Fin n => ∑ j : Fin n, R_mat (x - x₀) i j * (x - x₀) j)
  let Φ : Coordinates n → Coordinates n := fun x => L_equiv (ψ_map x)
  have hψ_smooth : ContDiffOn ℝ ∞ ψ_map (Metric.ball x₀ δ₁) := by
    have hsub_maps : MapsTo (fun x : Coordinates n => x - x₀)
        (Metric.ball x₀ δ₁) (Metric.ball (0 : Coordinates n) δ₁) := by
      intro x hx; simpa [Metric.mem_ball, dist_eq_norm] using hx
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    refine ContDiffOn.sum fun j _ => ?_
    exact ((hR_smooth i j).comp (contDiff_id.sub contDiff_const).contDiffOn hsub_maps).mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ (Metric.ball x₀ δ₁) :=
    L_equiv.contDiff.comp_contDiffOn hψ_smooth
  have hψ_deriv : HasFDerivAt ψ_map (ContinuousLinearMap.id ℝ (Coordinates n)) x₀ := by
    have hsub_x₀ : HasFDerivAt (fun x : Coordinates n => x - x₀)
        (ContinuousLinearMap.id ℝ (Coordinates n)) x₀ := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) x₀).sub (hasFDerivAt_const x₀ x₀)
      rwa [sub_zero] at h
    have hpi : HasFDerivAt
        (fun x : Coordinates n => fun i : Fin n => ∑ j : Fin n, R_mat (x - x₀) i j * (x - x₀) j)
        (ContinuousLinearMap.pi fun i : Fin n => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) x₀ := by
      rw [hasFDerivAt_pi]
      intro i
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasFDerivAt (fun x : Coordinates n => R_mat (x - x₀) i j * (x - x₀) j)
            ((if i = j then (1 : ℝ) else 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) x₀ := by
        intro j _
        have hR_d : DifferentiableAt ℝ (fun h => R_mat h i j) 0 :=
          ((hR_smooth i j).differentiableOn (by simp)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))
        have h1 : HasFDerivAt (fun x : Coordinates n => R_mat (x - x₀) i j)
            (fderiv ℝ (fun h => R_mat h i j) 0) x₀ := by
          have hR_d' : HasFDerivAt (fun h => R_mat h i j)
              (fderiv ℝ (fun h => R_mat h i j) 0) (x₀ - x₀) := by
            rw [sub_self]; exact hR_d.hasFDerivAt
          have hc := HasFDerivAt.comp (f := fun x : Coordinates n => x - x₀) x₀ hR_d' hsub_x₀
          rwa [ContinuousLinearMap.comp_id] at hc
        have h2 : HasFDerivAt (fun x : Coordinates n => (x - x₀) j)
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) x₀ := by
          have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).hasFDerivAt.comp x₀ hsub_x₀
          rwa [ContinuousLinearMap.comp_id] at hc
        have hmul := h1.mul h2
        have hval : R_mat (x₀ - x₀) i j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j +
            (x₀ - x₀) j • fderiv ℝ (fun h => R_mat h i j) 0 =
            (if i = j then (1 : ℝ) else 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j := by
          simp [sub_self, hR_zero]
        rwa [hval] at hmul
      have hsum := HasFDerivAt.fun_sum hterm
      have hsum_eq : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) =
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i := by
        ext v
        simp
      rwa [hsum_eq] at hsum
    have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp x₀ hpi
    have hid : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) =
        ContinuousLinearMap.id ℝ (Coordinates n) := by
      ext v i; rfl
    rwa [hid] at hcomp
  have hΦ_deriv : HasFDerivAt Φ (L_equiv : Coordinates n →L[ℝ] Coordinates n) x₀ := by
    have h := L_equiv.hasFDerivAt.comp x₀ hψ_deriv
    rwa [ContinuousLinearMap.comp_id] at h
  obtain ⟨φ, hx₀_src, hsrc_sub, hφ_coe, hφ_smooth, hφ_symm_smooth⟩ :=
    exists_smooth_chart Metric.isOpen_ball (Metric.mem_ball_self hδ₁_pos) hΦ_smooth hΦ_deriv
  refine ⟨I_pos, I_neg, φ, hdisj, hunion, hx₀_src, ?_, ?_, hφ_smooth, hφ_symm_smooth, ?_⟩
  · intro x hx
    have hx1 : x - x₀ ∈ Metric.ball (0 : Coordinates n) δ₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsrc_sub hx
    simpa using hmaps_U (x - x₀) (hδ₁_sub hx1).1
  · rw [hφ_coe]
    have hψ0 : ψ_map x₀ = 0 := by ext i; simp [ψ_map]
    simp [Φ, hψ0]
  · intro x hx
    have hx1 : x - x₀ ∈ Metric.ball (0 : Coordinates n) δ₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsrc_sub hx
    have hhad := hHadamard (x - x₀) (hδ₁_sub hx1).1
    rw [add_sub_cancel] at hhad
    have hquad := hR_quad (x - x₀) hx1
    have hL := hL_quad (ψ_map x)
    rw [hφ_coe]
    change f x = f x₀ + (∑ i ∈ I_pos, (L_equiv (ψ_map x) i) ^ 2) -
      (∑ i ∈ I_neg, (L_equiv (ψ_map x) i) ^ 2)
    linarith

/-! ### Section 6: Morse Saddle Cylindrical Ball Construction (modular) -/

private lemma sum_sq_hasFDerivAt {n : ℕ} (S : Finset (Fin n)) (z : Coordinates n) :
    HasFDerivAt (fun w : Coordinates n => ∑ i ∈ S, (w i) ^ 2)
      (∑ i ∈ S, (2 * z i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) z := by
  have hterm : ∀ i ∈ S, HasFDerivAt (fun w : Coordinates n => (w i) ^ 2)
      ((2 * z i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) z := by
    intro i _
    have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).hasFDerivAt (x := z)).pow 2
    have hval : ((2 : ℕ) • z i ^ (2 - 1)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i =
        (2 * z i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i := by
      ext v; simp
    exact hval ▸ h
  exact HasFDerivAt.fun_sum hterm

private lemma saddle_model_homeo
    {n : ℕ} {I_pos I_neg : Finset (Fin n)} (hdisj : Disjoint I_neg I_pos)
    (hunion : I_neg ∪ I_pos = Finset.univ)
    {ε c : ℝ} (hε_pos : 0 < ε) (hc_pos : 0 < c) :
    let a : Coordinates n → ℝ := fun z => ∑ i ∈ I_neg, (z i) ^ 2
    let b : Coordinates n → ℝ := fun z => ∑ i ∈ I_pos, (z i) ^ 2
    let H_model : Set (Coordinates n) := {z | b z - a z ∈ Icc (-ε) ε ∧ a z * b z ≤ c}
    Nonempty (H_model ≃ₜ Metric.closedBall (0 : Coordinates n) 1) := by
  intro a b H_model
  have ha_nonneg : ∀ z, 0 ≤ a z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nonneg : ∀ z, 0 ≤ b z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab_norm : ∀ z : Coordinates n, a z + b z = ‖z‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    simp only [a, b, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_union hdisj, hunion]
  have ha_cont : Continuous a :=
    continuous_finsetSum _ fun i _ => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).continuous.pow 2
  have hb_cont : Continuous b :=
    continuous_finsetSum _ fun i _ => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).continuous.pow 2
  let Ψ : Coordinates n → ℝ := fun z => max (|b z - a z| / ε) (Real.sqrt (a z * b z / c))
  let N : Coordinates n → ℝ := fun z => Real.sqrt (Ψ z)
  have hΨ_nonneg : ∀ z, 0 ≤ Ψ z := fun z => le_max_of_le_left (div_nonneg (abs_nonneg _) (le_of_lt hε_pos))
  have hN_nonneg : ∀ z, 0 ≤ N z := fun z => Real.sqrt_nonneg _
  have hΨ_cont : Continuous Ψ :=
    ((hb_cont.sub ha_cont).abs.div_const ε).max
      (Real.continuous_sqrt.comp ((ha_cont.mul hb_cont).div_const c))
  have hN_cont : Continuous N := Real.continuous_sqrt.comp hΨ_cont
  have hN_smul : ∀ (t : ℝ), 0 ≤ t → ∀ z : Coordinates n, N (t • z) = t * N z := by
    intro t ht z
    have ha_s : a (t • z) = t ^ 2 * a z := by
      simp only [a, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hb_s : b (t • z) = t ^ 2 * b z := by
      simp only [b, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hΨ_s : Ψ (t • z) = t ^ 2 * Ψ z := by
      simp only [Ψ, ha_s, hb_s]
      have h1 : |t ^ 2 * b z - t ^ 2 * a z| / ε = t ^ 2 * (|b z - a z| / ε) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t), mul_div_assoc]
      have h2 : Real.sqrt (t ^ 2 * a z * (t ^ 2 * b z) / c) =
          t ^ 2 * Real.sqrt (a z * b z / c) := by
        have hrew : t ^ 2 * a z * (t ^ 2 * b z) / c = (t ^ 2) ^ 2 * (a z * b z / c) := by ring
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg t)]
      rw [h1, h2, ← mul_max_of_nonneg _ _ (sq_nonneg t)]
    simp only [N, hΨ_s, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hN_le_one : ∀ z, z ∈ H_model ↔ N z ≤ 1 := by
    intro z
    have hsqrt_le : N z ≤ 1 ↔ Ψ z ≤ 1 := by
      constructor
      · intro h
        have := mul_self_le_mul_self (hN_nonneg z) h
        simpa [N, Real.mul_self_sqrt (hΨ_nonneg z)] using this
      · intro h
        exact Real.sqrt_le_one.mpr h
    rw [hsqrt_le]
    simp only [Ψ, max_le_iff, div_le_one hε_pos, Real.sqrt_le_one, div_le_one hc_pos, abs_le]
    rfl
  set C_hi_sq : ℝ := max (1 / ε) (1 / (2 * Real.sqrt c))
  have hC_hi_pos : 0 < C_hi_sq := lt_max_of_lt_left (by positivity)
  have hΨ_ub : ∀ z, Ψ z ≤ C_hi_sq * ‖z‖ ^ 2 := by
    intro z
    have hab := hab_norm z
    have h1 : |b z - a z| / ε ≤ C_hi_sq * ‖z‖ ^ 2 := by
      have habs : |b z - a z| ≤ a z + b z := abs_le.mpr ⟨by linarith [ha_nonneg z, hb_nonneg z],
        by linarith [ha_nonneg z, hb_nonneg z]⟩
      calc |b z - a z| / ε ≤ (a z + b z) / ε := div_le_div_of_nonneg_right habs (le_of_lt hε_pos)
        _ = (1 / ε) * ‖z‖ ^ 2 := by rw [hab]; ring
        _ ≤ C_hi_sq * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : Real.sqrt (a z * b z / c) ≤ C_hi_sq * ‖z‖ ^ 2 := by
      have ham : a z * b z ≤ (a z + b z) ^ 2 / 4 := by nlinarith [sq_nonneg (a z - b z)]
      have hdiv : a z * b z / c ≤ ((a z + b z) / (2 * Real.sqrt c)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hc_pos)]
        have : (a z + b z) ^ 2 / (2 ^ 2 * c) = ((a z + b z) ^ 2 / 4) / c := by ring
        rw [this]
        exact div_le_div_of_nonneg_right ham (le_of_lt hc_pos)
      calc Real.sqrt (a z * b z / c)
          ≤ Real.sqrt (((a z + b z) / (2 * Real.sqrt c)) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = (a z + b z) / (2 * Real.sqrt c) :=
          Real.sqrt_sq (div_nonneg (by linarith [ha_nonneg z, hb_nonneg z]) (by positivity))
        _ = (1 / (2 * Real.sqrt c)) * ‖z‖ ^ 2 := by rw [hab]; ring
        _ ≤ C_hi_sq * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    exact max_le h1 h2
  set C_lo_sq : ℝ := min (1 / (Real.sqrt 2 * ε)) (1 / (2 * Real.sqrt 2 * Real.sqrt c))
  have hC_lo_pos : 0 < C_lo_sq := lt_min (by positivity) (by positivity)
  have hΨ_lb : ∀ z, C_lo_sq * ‖z‖ ^ 2 ≤ Ψ z := by
    intro z
    have hab := hab_norm z
    have hid : (b z - a z) ^ 2 + 4 * (a z * b z) = (‖z‖ ^ 2) ^ 2 := by rw [← hab]; ring
    by_cases hcase : (‖z‖ ^ 2) ^ 2 / 2 ≤ (b z - a z) ^ 2
    · apply le_max_of_le_left
      have h1 : ‖z‖ ^ 2 / Real.sqrt 2 ≤ |b z - a z| := by
        have hsq : (‖z‖ ^ 2 / Real.sqrt 2) ^ 2 ≤ |b z - a z| ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
          exact hcase
        have hnn1 : 0 ≤ ‖z‖ ^ 2 / Real.sqrt 2 := by positivity
        nlinarith [abs_nonneg (b z - a z)]
      calc C_lo_sq * ‖z‖ ^ 2 ≤ (1 / (Real.sqrt 2 * ε)) * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ = (‖z‖ ^ 2 / Real.sqrt 2) / ε := by ring
        _ ≤ |b z - a z| / ε := div_le_div_of_nonneg_right h1 (le_of_lt hε_pos)
    · push Not at hcase
      have h4 : (‖z‖ ^ 2) ^ 2 / 2 ≤ 4 * (a z * b z) := by linarith
      apply le_max_of_le_right
      have hdiv : (‖z‖ ^ 2 / (2 * Real.sqrt 2 * Real.sqrt c)) ^ 2 ≤ a z * b z / c := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (le_of_lt hc_pos)]
        have hrew : (‖z‖ ^ 2) ^ 2 / (2 ^ 2 * 2 * c) = ((‖z‖ ^ 2) ^ 2 / 8) / c := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc_pos)
      calc C_lo_sq * ‖z‖ ^ 2 ≤ (1 / (2 * Real.sqrt 2 * Real.sqrt c)) * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = ‖z‖ ^ 2 / (2 * Real.sqrt 2 * Real.sqrt c) := by ring
        _ = Real.sqrt ((‖z‖ ^ 2 / (2 * Real.sqrt 2 * Real.sqrt c)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (a z * b z / c) := Real.sqrt_le_sqrt hdiv
  have hN_ub : ∀ z, N z ≤ Real.sqrt C_hi_sq * ‖z‖ := by
    intro z
    calc N z ≤ Real.sqrt (C_hi_sq * ‖z‖ ^ 2) := Real.sqrt_le_sqrt (hΨ_ub z)
      _ = Real.sqrt C_hi_sq * ‖z‖ := by rw [Real.sqrt_mul (le_of_lt hC_hi_pos), Real.sqrt_sq (norm_nonneg z)]
  have hN_lb : ∀ z, Real.sqrt C_lo_sq * ‖z‖ ≤ N z := by
    intro z
    calc Real.sqrt C_lo_sq * ‖z‖
        = Real.sqrt (C_lo_sq * ‖z‖ ^ 2) := by
          rw [Real.sqrt_mul (le_of_lt hC_lo_pos), Real.sqrt_sq (norm_nonneg z)]
      _ ≤ N z := Real.sqrt_le_sqrt (hΨ_lb z)
  have hN_pos : ∀ z : Coordinates n, z ≠ 0 → 0 < N z := by
    intro z hz
    have h1 := hN_lb z
    have h2 : 0 < Real.sqrt C_lo_sq * ‖z‖ := mul_pos (Real.sqrt_pos.mpr hC_lo_pos) (norm_pos_iff.mpr hz)
    linarith
  let fwdM : Coordinates n → Coordinates n := fun z => if z = 0 then 0 else (N z / ‖z‖) • z
  let invM : Coordinates n → Coordinates n := fun y => if y = 0 then 0 else (‖y‖ / N y) • y
  have hfwdM_mem : ∀ z ∈ H_model, fwdM z ∈ Metric.closedBall (0 : Coordinates n) 1 := by
    intro z hz
    simp only [fwdM]
    split_ifs with h0
    · simp
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg (hN_nonneg z) (norm_nonneg z)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
      exact (hN_le_one z).mp hz
  have hinvM_mem : ∀ y ∈ Metric.closedBall (0 : Coordinates n) 1, invM y ∈ H_model := by
    intro y hy
    rw [hN_le_one]
    simp only [invM]
    split_ifs with h0
    · simp [N, Ψ, a, b]
    · rw [hN_smul (‖y‖ / N y) (div_nonneg (norm_nonneg y) (hN_nonneg y)),
        div_mul_cancel₀ _ (ne_of_gt (hN_pos y h0))]
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hleft_M : ∀ z, invM (fwdM z) = z := by
    intro z
    by_cases h0 : z = 0
    · simp [fwdM, invM, h0]
    · have hN_p : 0 < N z := hN_pos z h0
      have hz_p : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have hw_ne : (N z / ‖z‖) • z ≠ 0 := smul_ne_zero (div_ne_zero (ne_of_gt hN_p) (ne_of_gt hz_p)) h0
      simp only [fwdM, if_neg h0, invM, if_neg hw_ne]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hN_p) (le_of_lt hz_p)),
        div_mul_cancel₀ _ (ne_of_gt hz_p),
        hN_smul (N z / ‖z‖) (div_nonneg (le_of_lt hN_p) (le_of_lt hz_p)), smul_smul]
      have hcoef : N z / (N z / ‖z‖ * N z) * (N z / ‖z‖) = 1 := by
        field_simp [ne_of_gt hN_p, ne_of_gt hz_p]
      rw [hcoef, one_smul]
  have hright_M : ∀ y, fwdM (invM y) = y := by
    intro y
    by_cases h0 : y = 0
    · simp [fwdM, invM, h0]
    · have hN_p : 0 < N y := hN_pos y h0
      have hy_p : 0 < ‖y‖ := norm_pos_iff.mpr h0
      have hw_ne : (‖y‖ / N y) • y ≠ 0 := smul_ne_zero (div_ne_zero (ne_of_gt hy_p) (ne_of_gt hN_p)) h0
      simp only [invM, if_neg h0, fwdM, if_neg hw_ne]
      rw [hN_smul (‖y‖ / N y) (div_nonneg (le_of_lt hy_p) (le_of_lt hN_p)),
        div_mul_cancel₀ _ (ne_of_gt hN_p),
        norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hy_p) (le_of_lt hN_p)), smul_smul]
      have hcoef : ‖y‖ / (‖y‖ / N y * ‖y‖) * (‖y‖ / N y) = 1 := by
        field_simp [ne_of_gt hN_p, ne_of_gt hy_p]
      rw [hcoef, one_smul]
  have hfwdM_cont : Continuous fwdM := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h0 : z = 0
    · rw [h0, Metric.continuousAt_iff]
      intro η hη
      refine ⟨η / Real.sqrt C_hi_sq, div_pos hη (Real.sqrt_pos.mpr hC_hi_pos), fun w hw => ?_⟩
      simp only [fwdM, if_pos rfl, dist_zero_right]
      split_ifs with hw0
      · simpa using hη
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hN_nonneg w) (norm_nonneg w)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
        have hw_lt : ‖w‖ < η / Real.sqrt C_hi_sq := by simpa [dist_zero_right] using hw
        calc N w ≤ Real.sqrt C_hi_sq * ‖w‖ := hN_ub w
          _ < Real.sqrt C_hi_sq * (η / Real.sqrt C_hi_sq) :=
            mul_lt_mul_of_pos_left hw_lt (Real.sqrt_pos.mpr hC_hi_pos)
          _ = η := mul_div_cancel₀ η (ne_of_gt (Real.sqrt_pos.mpr hC_hi_pos))
    · have hc : ContinuousAt (fun w : Coordinates n => (N w / ‖w‖) • w) z :=
        (hN_cont.continuousAt.div continuousAt_id.norm (norm_ne_zero_iff.mpr h0)).smul continuousAt_id
      refine hc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h0] with w hw
      simp [fwdM, if_neg hw]
  have hinvM_cont : Continuous invM := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h0 : y = 0
    · rw [h0, Metric.continuousAt_iff]
      intro η hη
      refine ⟨η * Real.sqrt C_lo_sq, mul_pos hη (Real.sqrt_pos.mpr hC_lo_pos), fun w hw => ?_⟩
      simp only [invM, if_pos rfl, dist_zero_right]
      split_ifs with hw0
      · simpa using hη
      · have hNp : 0 < N w := hN_pos w hw0
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg w) (le_of_lt hNp))]
        have hw_lt : ‖w‖ < η * Real.sqrt C_lo_sq := by simpa [dist_zero_right] using hw
        have h1 : ‖w‖ / N w * ‖w‖ ≤ ‖w‖ / Real.sqrt C_lo_sq := by
          have hlb := hN_lb w
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hNp (Real.sqrt_pos.mpr hC_lo_pos)]
          nlinarith [norm_nonneg w]
        calc ‖w‖ / N w * ‖w‖ ≤ ‖w‖ / Real.sqrt C_lo_sq := h1
          _ < (η * Real.sqrt C_lo_sq) / Real.sqrt C_lo_sq :=
            div_lt_div_of_pos_right hw_lt (Real.sqrt_pos.mpr hC_lo_pos)
          _ = η := mul_div_cancel_right₀ η (ne_of_gt (Real.sqrt_pos.mpr hC_lo_pos))
    · have hc : ContinuousAt (fun w : Coordinates n => (‖w‖ / N w) • w) y :=
        (continuousAt_id.norm.div hN_cont.continuousAt (ne_of_gt (hN_pos y h0))).smul continuousAt_id
      refine hc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h0] with w hw
      simp [invM, if_neg hw]
  exact ⟨{ toFun := fun z => ⟨fwdM z.1, hfwdM_mem z.1 z.2⟩
           invFun := fun y => ⟨invM y.1, hinvM_mem y.1 y.2⟩
           left_inv := fun z => Subtype.ext (hleft_M z.1)
           right_inv := fun y => Subtype.ext (hright_M y.1)
           continuous_toFun := (hfwdM_cont.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (hinvM_cont.comp continuous_subtype_val).subtype_mk _ }⟩

private lemma chart_one_coord
    {n : ℕ} (z : Coordinates n) (k : Fin n) (hfun : Coordinates n → ℝ)
    (hL : Coordinates n →L[ℝ] ℝ)
    (hsm : ContDiff ℝ ∞ hfun) (hfd : HasFDerivAt hfun hL z) (hz0 : hfun z = 0)
    (hne : hL (PiLp.single 2 k 1) ≠ 0)
    (V₀ : Set (Coordinates n)) (hV₀ : IsOpen V₀) (hzV₀ : z ∈ V₀) :
    ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
      z ∈ chart.source ∧ chart.source ⊆ V₀ ∧ chart z = 0 ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      ∀ w, (chart w) k = hfun w := by
  let F : Coordinates n → Coordinates n := fun w =>
    WithLp.toLp 2 (fun i : Fin n => if i = k then hfun w else (w - z) i)
  have hF_smooth : ContDiffOn ℝ ∞ F V₀ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    by_cases hi : i = k
    · subst hi; simpa using hsm.contDiffOn
    · simp only [if_neg hi]
      exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  let L_clm : Coordinates n →L[ℝ] Coordinates n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n =>
        if i = k then hL else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  have hL_inj : Function.Injective L_clm := by
    intro v₁ v₂ hv
    set v := v₁ - v₂
    have hsub : L_clm v = 0 := by rw [map_sub, hv, sub_self]
    have hcoord : ∀ i, (if i = k then hL v else v i) = 0 := by
      intro i
      have h := congrArg (fun u : Coordinates n => u i) hsub
      by_cases hi : i = k <;> simpa [L_clm, hi] using h
    have hv_eq : v = (v k) • (PiLp.single 2 k (1 : ℝ) : Coordinates n) := by
      ext i
      by_cases hi : i = k
      · subst hi; simp
      · have := hcoord i; rw [if_neg hi] at this; simp [hi, this]
    have hk0 : hL v = 0 := by simpa using hcoord k
    rw [hv_eq, map_smul, smul_eq_mul, mul_eq_zero] at hk0
    exact sub_eq_zero.mp (by change v = 0; rw [hv_eq, hk0.resolve_right hne, zero_smul])
  let L_eq : Coordinates n ≃L[ℝ] Coordinates n :=
    (LinearEquiv.ofBijective L_clm.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hF_deriv : HasFDerivAt F (L_eq : Coordinates n →L[ℝ] Coordinates n) z := by
    have hsub_z : HasFDerivAt (fun w : Coordinates n => w - z)
        (ContinuousLinearMap.id ℝ (Coordinates n)) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const z z)
      rwa [sub_zero] at h
    have hpi : HasFDerivAt
        (fun w : Coordinates n => fun i : Fin n => if i = k then hfun w else (w - z) i)
        (ContinuousLinearMap.pi fun i : Fin n =>
          if i = k then hL else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) z := by
      rw [hasFDerivAt_pi]
      intro i
      by_cases hi : i = k
      · subst hi; simpa using hfd
      · simp only [if_neg hi]
        have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).hasFDerivAt.comp z hsub_z
        rwa [ContinuousLinearMap.comp_id] at hc
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp z hpi
  obtain ⟨chart, hz_src, hsrc_sub, hcoe, hcont, hcont_symm⟩ :=
    exists_smooth_chart hV₀ hzV₀ hF_smooth hF_deriv
  refine ⟨chart, hz_src, hsrc_sub, ?_, hcont, hcont_symm, ?_⟩
  · ext i; rw [hcoe z]; by_cases hi : i = k <;> simp [F, hi, hz0]
  · intro w; rw [hcoe w]; simp [F]

private lemma chart_two_coords
    {n : ℕ} (z : Coordinates n) (k₁ k₂ : Fin n) (hne_k : k₁ ≠ k₂)
    (hfun₁ hfun₂ : Coordinates n → ℝ) (hL₁ hL₂ : Coordinates n →L[ℝ] ℝ)
    (hsm₁ : ContDiff ℝ ∞ hfun₁) (hsm₂ : ContDiff ℝ ∞ hfun₂)
    (hfd₁ : HasFDerivAt hfun₁ hL₁ z) (hfd₂ : HasFDerivAt hfun₂ hL₂ z)
    (hz₁ : hfun₁ z = 0) (hz₂ : hfun₂ z = 0)
    (hdet : hL₁ (PiLp.single 2 k₁ 1) * hL₂ (PiLp.single 2 k₂ 1) -
      hL₁ (PiLp.single 2 k₂ 1) * hL₂ (PiLp.single 2 k₁ 1) ≠ 0)
    (V₀ : Set (Coordinates n)) (hV₀ : IsOpen V₀) (hzV₀ : z ∈ V₀) :
    ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
      z ∈ chart.source ∧ chart.source ⊆ V₀ ∧ chart z = 0 ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ w, (chart w) k₁ = hfun₁ w) ∧ (∀ w, (chart w) k₂ = hfun₂ w) := by
  let F : Coordinates n → Coordinates n := fun w =>
    WithLp.toLp 2 (fun i : Fin n =>
      if i = k₁ then hfun₁ w else if i = k₂ then hfun₂ w else (w - z) i)
  have hF_smooth : ContDiffOn ℝ ∞ F V₀ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    by_cases hi₁ : i = k₁
    · subst hi₁; simpa using hsm₁.contDiffOn
    · by_cases hi₂ : i = k₂
      · subst hi₂; simp only [if_neg hi₁]; exact hsm₂.contDiffOn
      · simp only [if_neg hi₁, if_neg hi₂]
        exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  let L_clm : Coordinates n →L[ℝ] Coordinates n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n =>
        if i = k₁ then hL₁ else if i = k₂ then hL₂ else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  have hL_inj : Function.Injective L_clm := by
    intro v₁ v₂ hv
    set v := v₁ - v₂
    have hsub : L_clm v = 0 := by rw [map_sub, hv, sub_self]
    have hcoord : ∀ i, (if i = k₁ then hL₁ v else if i = k₂ then hL₂ v else v i) = 0 := by
      intro i
      have h := congrArg (fun u : Coordinates n => u i) hsub
      change (if i = k₁ then hL₁ else if i = k₂ then hL₂ else
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) v = 0 at h
      by_cases hi₁ : i = k₁
      · rw [if_pos hi₁] at h ⊢; exact h
      · by_cases hi₂ : i = k₂
        · rw [if_neg hi₁, if_pos hi₂] at h ⊢; exact h
        · rw [if_neg hi₁, if_neg hi₂] at h ⊢; exact h
    have hv_eq : v = (v k₁) • (PiLp.single 2 k₁ (1 : ℝ) : Coordinates n) +
        (v k₂) • (PiLp.single 2 k₂ (1 : ℝ) : Coordinates n) := by
      ext i
      by_cases hi₁ : i = k₁
      · subst hi₁; simp [hne_k]
      · by_cases hi₂ : i = k₂
        · subst hi₂; simp [hi₁]
        · have := hcoord i; simp only [if_neg hi₁, if_neg hi₂] at this
          simp [hi₁, hi₂, this]
    have hk₁0 : hL₁ v = 0 := by simpa using hcoord k₁
    have hk₂0 : hL₂ v = 0 := by
      have := hcoord k₂
      rwa [if_neg (Ne.symm hne_k), if_pos rfl] at this
    rw [hv_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hk₁0 hk₂0
    have h1 : v k₁ * (hL₁ (PiLp.single 2 k₁ 1) * hL₂ (PiLp.single 2 k₂ 1) -
        hL₁ (PiLp.single 2 k₂ 1) * hL₂ (PiLp.single 2 k₁ 1)) = 0 := by
      linear_combination hL₂ (PiLp.single 2 k₂ 1) * hk₁0 - hL₁ (PiLp.single 2 k₂ 1) * hk₂0
    have h2 : v k₂ * (hL₁ (PiLp.single 2 k₁ 1) * hL₂ (PiLp.single 2 k₂ 1) -
        hL₁ (PiLp.single 2 k₂ 1) * hL₂ (PiLp.single 2 k₁ 1)) = 0 := by
      linear_combination hL₁ (PiLp.single 2 k₁ 1) * hk₂0 - hL₂ (PiLp.single 2 k₁ 1) * hk₁0
    have hvk₁ : v k₁ = 0 := (mul_eq_zero.mp h1).resolve_right hdet
    have hvk₂ : v k₂ = 0 := (mul_eq_zero.mp h2).resolve_right hdet
    exact sub_eq_zero.mp (by change v = 0; rw [hv_eq, hvk₁, hvk₂, zero_smul, zero_smul, add_zero])
  let L_eq : Coordinates n ≃L[ℝ] Coordinates n :=
    (LinearEquiv.ofBijective L_clm.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hF_deriv : HasFDerivAt F (L_eq : Coordinates n →L[ℝ] Coordinates n) z := by
    have hsub_z : HasFDerivAt (fun w : Coordinates n => w - z)
        (ContinuousLinearMap.id ℝ (Coordinates n)) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const z z)
      rwa [sub_zero] at h
    have hpi : HasFDerivAt
        (fun w : Coordinates n => fun i : Fin n =>
          if i = k₁ then hfun₁ w else if i = k₂ then hfun₂ w else (w - z) i)
        (ContinuousLinearMap.pi fun i : Fin n =>
          if i = k₁ then hL₁ else if i = k₂ then hL₂ else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) z := by
      rw [hasFDerivAt_pi]
      intro i
      by_cases hi₁ : i = k₁
      · subst hi₁; simpa using hfd₁
      · by_cases hi₂ : i = k₂
        · subst hi₂; simp only [if_neg hi₁]; exact hfd₂
        · simp only [if_neg hi₁, if_neg hi₂]
          have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).hasFDerivAt.comp z hsub_z
          rwa [ContinuousLinearMap.comp_id] at hc
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp z hpi
  obtain ⟨chart, hz_src, hsrc_sub, hcoe, hcont, hcont_symm⟩ :=
    exists_smooth_chart hV₀ hzV₀ hF_smooth hF_deriv
  refine ⟨chart, hz_src, hsrc_sub, ?_, hcont, hcont_symm, ?_, ?_⟩
  · ext i; rw [hcoe z]
    by_cases hi₁ : i = k₁
    · subst hi₁; simp [F, hz₁]
    · by_cases hi₂ : i = k₂
      · subst hi₂; simp [F, hi₁, hz₂]
      · simp [F, hi₁, hi₂]
  · intro w; rw [hcoe w]; simp [F]
  · intro w; rw [hcoe w]; simp [F, Ne.symm hne_k]

private lemma saddle_model_corners_and_faces
    {n : ℕ} {I_pos I_neg : Finset (Fin n)} (hdisj : Disjoint I_neg I_pos)
    {ε c : ℝ} (hε_pos : 0 < ε) (hc_pos : 0 < c) :
    let a : Coordinates n → ℝ := fun z => ∑ i ∈ I_neg, (z i) ^ 2
    let b : Coordinates n → ℝ := fun z => ∑ i ∈ I_pos, (z i) ^ 2
    let H_model : Set (Coordinates n) := {z | b z - a z ∈ Icc (-ε) ε ∧ a z * b z ≤ c}
    HasSmoothCorners H_model ∧
      IsSmoothFace {z ∈ H_model | ε - (b z - a z) = 0} ∧
      IsSmoothFace {z ∈ H_model | ε + (b z - a z) = 0} := by
  intro a b H_model
  have ha_nonneg : ∀ z, 0 ≤ a z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nonneg : ∀ z, 0 ≤ b z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha_smooth : ContDiff ℝ ∞ a :=
    ContDiff.sum fun i _ => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff).pow 2
  have hb_smooth : ContDiff ℝ ∞ b :=
    ContDiff.sum fun i _ => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff).pow 2
  let g₁ : Coordinates n → ℝ := fun z => ε - (b z - a z)
  let g₂ : Coordinates n → ℝ := fun z => ε + (b z - a z)
  let g₃ : Coordinates n → ℝ := fun z => c - a z * b z
  have hg₁_smooth : ContDiff ℝ ∞ g₁ := contDiff_const.sub (hb_smooth.sub ha_smooth)
  have hg₂_smooth : ContDiff ℝ ∞ g₂ := contDiff_const.add (hb_smooth.sub ha_smooth)
  have hg₃_smooth : ContDiff ℝ ∞ g₃ := contDiff_const.sub (ha_smooth.mul hb_smooth)
  let dA : Coordinates n → Coordinates n →L[ℝ] ℝ :=
    fun z => ∑ i ∈ I_neg, (2 * z i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  let dB : Coordinates n → Coordinates n →L[ℝ] ℝ :=
    fun z => ∑ i ∈ I_pos, (2 * z i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  have hg₁_deriv : ∀ z, HasFDerivAt g₁ (dA z - dB z) z := by
    intro z
    have h := (hasFDerivAt_const ε z).sub ((sum_sq_hasFDerivAt I_pos z).sub (sum_sq_hasFDerivAt I_neg z))
    have hval : (0 : Coordinates n →L[ℝ] ℝ) - (dB z - dA z) = dA z - dB z := by ext v; simp
    rwa [hval] at h
  have hg₂_deriv : ∀ z, HasFDerivAt g₂ (dB z - dA z) z := by
    intro z
    have h := (hasFDerivAt_const ε z).add ((sum_sq_hasFDerivAt I_pos z).sub (sum_sq_hasFDerivAt I_neg z))
    have hval : (0 : Coordinates n →L[ℝ] ℝ) + (dB z - dA z) = dB z - dA z := by ext v; simp
    rwa [hval] at h
  have hg₃_deriv : ∀ z, HasFDerivAt g₃ (-(b z • dA z + a z • dB z)) z := by
    intro z
    have h := (hasFDerivAt_const c z).sub ((sum_sq_hasFDerivAt I_neg z).mul (sum_sq_hasFDerivAt I_pos z))
    have hval : (0 : Coordinates n →L[ℝ] ℝ) - (a z • dB z + b z • dA z) = -(b z • dA z + a z • dB z) := by
      ext v; simp; ring
    rwa [hval] at h
  have hH_iff : ∀ z, z ∈ H_model ↔ 0 ≤ g₁ z ∧ 0 ≤ g₂ z ∧ 0 ≤ g₃ z := by
    intro z
    simp only [H_model, mem_ofPred_eq, mem_Icc, g₁, g₂, g₃, sub_nonneg]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, by linarith, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, h1⟩, h3⟩
  have hex_pos : ∀ z, 0 < b z → ∃ p ∈ I_pos, z p ≠ 0 := by
    intro z hbz
    by_contra hall; push Not at hall
    have : b z = 0 := Finset.sum_eq_zero fun i hi => by simp [hall i hi]
    linarith
  have hex_neg : ∀ z, 0 < a z → ∃ q ∈ I_neg, z q ≠ 0 := by
    intro z haz
    by_contra hall; push Not at hall
    have : a z = 0 := Finset.sum_eq_zero fun i hi => by simp [hall i hi]
    linarith
  have hdA_single : ∀ z k, dA z (PiLp.single 2 k 1) = if k ∈ I_neg then 2 * z k else 0 := by
    intro z k
    simp only [dA, FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  have hdB_single : ∀ z k, dB z (PiLp.single 2 k 1) = if k ∈ I_pos then 2 * z k else 0 := by
    intro z k
    simp only [dB, FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  -- Reusable chart builders at g₁=0, g₂=0, g₃=0
  have hg1_chart : ∀ z ∈ H_model, g₁ z = 0 →
      (g₃ z = 0 → ∃ p q : Fin n, p ≠ q ∧ ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
        z ∈ chart.source ∧ chart z = 0 ∧ ContDiffOn ℝ ∞ chart chart.source ∧
        ContDiffOn ℝ ∞ chart.symm chart.target ∧
        (∀ w ∈ chart.source, 0 < g₂ w) ∧ (∀ w, (chart w) p = g₁ w) ∧ (∀ w, (chart w) q = g₃ w)) ∧
      (0 < g₃ z → ∃ p : Fin n, ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
        z ∈ chart.source ∧ chart z = 0 ∧ ContDiffOn ℝ ∞ chart chart.source ∧
        ContDiffOn ℝ ∞ chart.symm chart.target ∧
        (∀ w ∈ chart.source, 0 < g₂ w ∧ 0 < g₃ w) ∧ (∀ w, (chart w) p = g₁ w)) := by
    intro z _ h1
    have hg₂_pos : 0 < g₂ z := by simp only [g₁, g₂] at h1 ⊢; linarith
    have hbz_pos : 0 < b z := by simp only [g₁] at h1; linarith [ha_nonneg z]
    obtain ⟨p, hp_pos, hzp⟩ := hex_pos z hbz_pos
    have hp_not_neg : p ∉ I_neg := Finset.disjoint_right.mp hdisj hp_pos
    constructor
    · intro h3
      have haz_pos : 0 < a z := by
        simp only [g₃] at h3
        by_contra hle; push Not at hle
        rw [le_antisymm hle (ha_nonneg z), zero_mul] at h3; linarith
      obtain ⟨q, hq_neg, hzq⟩ := hex_neg z haz_pos
      have hq_not_pos : q ∉ I_pos := Finset.disjoint_left.mp hdisj hq_neg
      have hpq : p ≠ q := fun hEq => hp_not_neg (hEq ▸ hq_neg)
      have hdet : (dA z - dB z) (PiLp.single 2 p 1) * (-(b z • dA z + a z • dB z)) (PiLp.single 2 q 1) -
          (dA z - dB z) (PiLp.single 2 q 1) * (-(b z • dA z + a z • dB z)) (PiLp.single 2 p 1) ≠ 0 := by
        simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul,
          hdA_single, hdB_single, hp_pos, hp_not_neg, hq_neg, hq_not_pos, ↓reduceIte]
        have hval : (0 - 2 * z p) * -(b z * (2 * z q) + a z * 0) -
            (2 * z q - 0) * -(b z * 0 + a z * (2 * z p)) = 4 * (a z + b z) * z p * z q := by ring
        rw [hval]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) hzp) hzq
      obtain ⟨chart, hz_src, hsrc_sub, hz0, hcont, hcont_symm, hcp, hcq⟩ :=
        chart_two_coords z p q hpq g₁ g₃ _ _ hg₁_smooth hg₃_smooth (hg₁_deriv z) (hg₃_deriv z)
          h1 h3 hdet {w | 0 < g₂ w} (isOpen_Ioi.preimage hg₂_smooth.continuous) hg₂_pos
      exact ⟨p, q, hpq, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => hsrc_sub hw, hcp, hcq⟩
    · intro hg₃_pos
      have hne_p : (dA z - dB z) (PiLp.single 2 p 1) ≠ 0 := by
        simp only [sub_apply, hdA_single, hdB_single, hp_pos, hp_not_neg, ↓reduceIte, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hzp)
      obtain ⟨chart, hz_src, hsrc_sub, hz0, hcont, hcont_symm, hcp⟩ :=
        chart_one_coord z p g₁ _ hg₁_smooth (hg₁_deriv z) h1 hne_p
          {w | 0 < g₂ w ∧ 0 < g₃ w}
          ((isOpen_Ioi.preimage hg₂_smooth.continuous).inter (isOpen_Ioi.preimage hg₃_smooth.continuous))
          ⟨hg₂_pos, hg₃_pos⟩
      exact ⟨p, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => hsrc_sub hw, hcp⟩
  have hg2_chart : ∀ z ∈ H_model, g₂ z = 0 →
      (g₃ z = 0 → ∃ q p : Fin n, q ≠ p ∧ ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
        z ∈ chart.source ∧ chart z = 0 ∧ ContDiffOn ℝ ∞ chart chart.source ∧
        ContDiffOn ℝ ∞ chart.symm chart.target ∧
        (∀ w ∈ chart.source, 0 < g₁ w) ∧ (∀ w, (chart w) q = g₂ w) ∧ (∀ w, (chart w) p = g₃ w)) ∧
      (0 < g₃ z → ∃ q : Fin n, ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
        z ∈ chart.source ∧ chart z = 0 ∧ ContDiffOn ℝ ∞ chart chart.source ∧
        ContDiffOn ℝ ∞ chart.symm chart.target ∧
        (∀ w ∈ chart.source, 0 < g₁ w ∧ 0 < g₃ w) ∧ (∀ w, (chart w) q = g₂ w)) := by
    intro z _ h2
    have hg₁_pos : 0 < g₁ z := by simp only [g₁, g₂] at h2 ⊢; linarith
    have haz_pos : 0 < a z := by simp only [g₂] at h2; linarith [hb_nonneg z]
    obtain ⟨q, hq_neg, hzq⟩ := hex_neg z haz_pos
    have hq_not_pos : q ∉ I_pos := Finset.disjoint_left.mp hdisj hq_neg
    constructor
    · intro h3
      have hbz_pos : 0 < b z := by
        simp only [g₃] at h3
        by_contra hle; push Not at hle
        rw [le_antisymm hle (hb_nonneg z), mul_zero] at h3; linarith
      obtain ⟨p, hp_pos, hzp⟩ := hex_pos z hbz_pos
      have hp_not_neg : p ∉ I_neg := Finset.disjoint_right.mp hdisj hp_pos
      have hqp : q ≠ p := fun hEq => hq_not_pos (hEq ▸ hp_pos)
      have hdet : (dB z - dA z) (PiLp.single 2 q 1) * (-(b z • dA z + a z • dB z)) (PiLp.single 2 p 1) -
          (dB z - dA z) (PiLp.single 2 p 1) * (-(b z • dA z + a z • dB z)) (PiLp.single 2 q 1) ≠ 0 := by
        simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul,
          hdA_single, hdB_single, hp_pos, hp_not_neg, hq_neg, hq_not_pos, ↓reduceIte]
        have hval : (0 - 2 * z q) * -(b z * 0 + a z * (2 * z p)) -
            (2 * z p - 0) * -(b z * (2 * z q) + a z * 0) = 4 * (a z + b z) * z p * z q := by ring
        rw [hval]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) hzp) hzq
      obtain ⟨chart, hz_src, hsrc_sub, hz0, hcont, hcont_symm, hcq, hcp⟩ :=
        chart_two_coords z q p hqp g₂ g₃ _ _ hg₂_smooth hg₃_smooth (hg₂_deriv z) (hg₃_deriv z)
          h2 h3 hdet {w | 0 < g₁ w} (isOpen_Ioi.preimage hg₁_smooth.continuous) hg₁_pos
      exact ⟨q, p, hqp, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => hsrc_sub hw, hcq, hcp⟩
    · intro hg₃_pos
      have hne_q : (dB z - dA z) (PiLp.single 2 q 1) ≠ 0 := by
        simp only [sub_apply, hdA_single, hdB_single, hq_neg, hq_not_pos, ↓reduceIte, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hzq)
      obtain ⟨chart, hz_src, hsrc_sub, hz0, hcont, hcont_symm, hcq⟩ :=
        chart_one_coord z q g₂ _ hg₂_smooth (hg₂_deriv z) h2 hne_q
          {w | 0 < g₁ w ∧ 0 < g₃ w}
          ((isOpen_Ioi.preimage hg₁_smooth.continuous).inter (isOpen_Ioi.preimage hg₃_smooth.continuous))
          ⟨hg₁_pos, hg₃_pos⟩
      exact ⟨q, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => hsrc_sub hw, hcq⟩
  refine ⟨?_, ?_, ?_⟩
  · -- HasSmoothCorners H_model
    intro z hz
    obtain ⟨hg₁_nn, hg₂_nn, hg₃_nn⟩ := (hH_iff z).mp hz
    by_cases h1 : g₁ z = 0
    · by_cases h3 : g₃ z = 0
      · obtain ⟨p, q, _, chart, hz_src, hz0, hcont, hcont_symm, hw2, hcp, hcq⟩ := (hg1_chart z hz h1).1 h3
        refine ⟨{p, q}, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
        rw [hH_iff w]
        simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
          forall_eq, hcp w, hcq w]
        exact ⟨fun ⟨h1', _, h3'⟩ => ⟨h1', h3'⟩, fun ⟨h1', h3'⟩ => ⟨h1', le_of_lt (hw2 w hw), h3'⟩⟩
      · obtain ⟨p, chart, hz_src, hz0, hcont, hcont_symm, hw23, hcp⟩ :=
          (hg1_chart z hz h1).2 (lt_of_le_of_ne hg₃_nn (Ne.symm h3))
        refine ⟨{p}, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
        rw [hH_iff w]
        simp only [mem_ofPred_eq, Finset.mem_singleton, forall_eq, hcp w]
        exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt (hw23 w hw).1, le_of_lt (hw23 w hw).2⟩⟩
    · have hg₁_pos : 0 < g₁ z := lt_of_le_of_ne hg₁_nn (Ne.symm h1)
      by_cases h2 : g₂ z = 0
      · by_cases h3 : g₃ z = 0
        · obtain ⟨q, p, _, chart, hz_src, hz0, hcont, hcont_symm, hw1, hcq, hcp⟩ := (hg2_chart z hz h2).1 h3
          refine ⟨{q, p}, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
          rw [hH_iff w]
          simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
            forall_eq, hcq w, hcp w]
          exact ⟨fun ⟨_, h2', h3'⟩ => ⟨h2', h3'⟩, fun ⟨h2', h3'⟩ => ⟨le_of_lt (hw1 w hw), h2', h3'⟩⟩
        · obtain ⟨q, chart, hz_src, hz0, hcont, hcont_symm, hw13, hcq⟩ :=
            (hg2_chart z hz h2).2 (lt_of_le_of_ne hg₃_nn (Ne.symm h3))
          refine ⟨{q}, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
          rw [hH_iff w]
          simp only [mem_ofPred_eq, Finset.mem_singleton, forall_eq, hcq w]
          exact ⟨fun h => h.2.1, fun h => ⟨le_of_lt (hw13 w hw).1, h, le_of_lt (hw13 w hw).2⟩⟩
      · have hg₂_pos : 0 < g₂ z := lt_of_le_of_ne hg₂_nn (Ne.symm h2)
        by_cases h3 : g₃ z = 0
        · have haz_pos : 0 < a z := by
            simp only [g₃] at h3
            by_contra hle; push Not at hle
            rw [le_antisymm hle (ha_nonneg z), zero_mul] at h3; linarith
          have hbz_pos : 0 < b z := by
            simp only [g₃] at h3
            by_contra hle; push Not at hle
            rw [le_antisymm hle (hb_nonneg z), mul_zero] at h3; linarith
          obtain ⟨p, hp_pos, hzp⟩ := hex_pos z hbz_pos
          have hp_not_neg : p ∉ I_neg := Finset.disjoint_right.mp hdisj hp_pos
          have hne_p : (-(b z • dA z + a z • dB z)) (PiLp.single 2 p 1) ≠ 0 := by
            simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, hdA_single, hdB_single,
              hp_pos, hp_not_neg, ↓reduceIte, mul_zero, zero_add]
            exact neg_ne_zero.mpr (mul_ne_zero (ne_of_gt haz_pos) (mul_ne_zero (by norm_num) hzp))
          obtain ⟨chart, hz_src, hsrc_sub, hz0, hcont, hcont_symm, hcp⟩ :=
            chart_one_coord z p g₃ _ hg₃_smooth (hg₃_deriv z) h3 hne_p
              {w | 0 < g₁ w ∧ 0 < g₂ w}
              ((isOpen_Ioi.preimage hg₁_smooth.continuous).inter (isOpen_Ioi.preimage hg₂_smooth.continuous))
              ⟨hg₁_pos, hg₂_pos⟩
          refine ⟨{p}, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
          rw [hH_iff w]
          simp only [mem_ofPred_eq, Finset.mem_singleton, forall_eq, hcp w]
          exact ⟨fun h => h.2.2, fun h => ⟨le_of_lt (hsrc_sub hw).1, le_of_lt (hsrc_sub hw).2, h⟩⟩
        · have hg₃_pos : 0 < g₃ z := lt_of_le_of_ne hg₃_nn (Ne.symm h3)
          have hz_int : z ∈ interior H_model :=
            mem_interior.mpr ⟨{w | 0 < g₁ w ∧ 0 < g₂ w ∧ 0 < g₃ w},
              fun w hw => (hH_iff w).mpr ⟨le_of_lt hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2⟩,
              (isOpen_Ioi.preimage hg₁_smooth.continuous).inter
                ((isOpen_Ioi.preimage hg₂_smooth.continuous).inter (isOpen_Ioi.preimage hg₃_smooth.continuous)),
              ⟨hg₁_pos, hg₂_pos, hg₃_pos⟩⟩
          exact ⟨∅, hasLocalModel_of_mem_interior hz_int⟩
  · -- IsSmoothFace {z ∈ H_model | g₁ z = 0}
    intro z ⟨hzH, h1⟩
    obtain ⟨_, _, hg₃_nn⟩ := (hH_iff z).mp hzH
    by_cases h3 : g₃ z = 0
    · obtain ⟨p, q, hpq, chart, hz_src, hz0, hcont, hcont_symm, hw2, hcp, hcq⟩ := (hg1_chart z hzH h1).1 h3
      refine ⟨p, {q}, by simp [hpq], by simp, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
      simp only [mem_ofPred_eq, hH_iff w, Finset.mem_singleton, forall_eq, hcp w, hcq w]
      exact ⟨fun ⟨⟨_, _, h3'⟩, h1'⟩ => ⟨h1', h3'⟩, fun ⟨h1', h3'⟩ => ⟨⟨le_of_eq h1'.symm, le_of_lt (hw2 w hw), h3'⟩, h1'⟩⟩
    · obtain ⟨p, chart, hz_src, hz0, hcont, hcont_symm, hw23, hcp⟩ :=
        (hg1_chart z hzH h1).2 (lt_of_le_of_ne hg₃_nn (Ne.symm h3))
      refine ⟨p, ∅, by simp, by simp, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
      simp only [mem_ofPred_eq, hH_iff w, Finset.notMem_empty, false_implies, implies_true, and_true, hcp w]
      exact ⟨fun ⟨_, h1'⟩ => h1', fun h1' => ⟨⟨le_of_eq h1'.symm, le_of_lt (hw23 w hw).1, le_of_lt (hw23 w hw).2⟩, h1'⟩⟩
  · -- IsSmoothFace {z ∈ H_model | g₂ z = 0}
    intro z ⟨hzH, h2⟩
    obtain ⟨_, _, hg₃_nn⟩ := (hH_iff z).mp hzH
    by_cases h3 : g₃ z = 0
    · obtain ⟨q, p, hqp, chart, hz_src, hz0, hcont, hcont_symm, hw1, hcq, hcp⟩ := (hg2_chart z hzH h2).1 h3
      refine ⟨q, {p}, by simp [hqp], by simp, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
      simp only [mem_ofPred_eq, hH_iff w, Finset.mem_singleton, forall_eq, hcq w, hcp w]
      exact ⟨fun ⟨⟨_, _, h3'⟩, h2'⟩ => ⟨h2', h3'⟩, fun ⟨h2', h3'⟩ => ⟨⟨le_of_lt (hw1 w hw), le_of_eq h2'.symm, h3'⟩, h2'⟩⟩
    · obtain ⟨q, chart, hz_src, hz0, hcont, hcont_symm, hw13, hcq⟩ :=
        (hg2_chart z hzH h2).2 (lt_of_le_of_ne hg₃_nn (Ne.symm h3))
      refine ⟨q, ∅, by simp, by simp, chart, hz_src, hz0, hcont, hcont_symm, fun w hw => ?_⟩
      simp only [mem_ofPred_eq, hH_iff w, Finset.notMem_empty, false_implies, implies_true, and_true, hcq w]
      exact ⟨fun ⟨_, h2'⟩ => h2', fun h2' => ⟨⟨le_of_lt (hw13 w hw).1, le_of_eq h2'.symm, le_of_lt (hw13 w hw).2⟩, h2'⟩⟩

private lemma saddle_metric_and_gradient
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ} {x₀ : Coordinates n}
    {I_pos I_neg : Finset (Fin n)} (hdisj : Disjoint I_neg I_pos)
    (hunion : I_neg ∪ I_pos = Finset.univ)
    {φ : OpenPartialHomeomorph (Coordinates n) (Coordinates n)}
    (hsrc_U : φ.source ⊆ U)
    (hφ_smooth : ContDiffOn ℝ ∞ φ φ.source) (hφ_symm_smooth : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hmodel_eq : ∀ x ∈ φ.source,
      f x = f x₀ + (∑ i ∈ I_pos, (φ x i) ^ 2) - (∑ i ∈ I_neg, (φ x i) ^ 2))
    {R : ℝ} (hR_pos : 0 < R) (hR_sub : Metric.ball x₀ R ⊆ φ.source) :
    ∃ X : Coordinates n → Coordinates n,
      IsMetricGradient U f X ∧
      ∀ y ∈ Metric.ball x₀ (R / 4),
        fderiv ℝ φ y (X y) =
          WithLp.toLp 2 (fun i : Fin n => if i ∈ I_pos then 2 * φ y i else -2 * φ y i) := by
  let χ : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let M_D : Coordinates n → Matrix (Fin n) (Fin n) ℝ :=
    fun y k i => (fderiv ℝ φ y (PiLp.single 2 i 1)) k
  let g_loc : Coordinates n → Matrix (Fin n) (Fin n) ℝ := fun y => (M_D y).transpose * M_D y
  have hD_smooth : ContDiffOn ℝ ∞ (fderiv ℝ φ) φ.source := by
    rw [contDiffOn_infty]
    intro m
    have hm1 : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) φ φ.source :=
      hφ_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : ((m : ℕ∞) + 1) ≤ ⊤))
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen φ.open_source).mp hm1).2.2
  have hMD_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun y => M_D y k i) φ.source := by
    intro k i
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ y (PiLp.single 2 i 1)) φ.source :=
      hD_smooth.clm_apply contDiffOn_const
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).contDiff.comp_contDiffOn h1
  have hgloc_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y => g_loc y i j) φ.source := by
    intro i j
    have heq : (fun y => g_loc y i j) = fun y => ∑ k : Fin n, M_D y k i * M_D y k j := by
      ext y; simp [g_loc, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    exact ContDiffOn.sum fun k _ => (hMD_smooth k i).mul (hMD_smooth k j)
  have hMD_mulVec : ∀ y ∈ φ.source, ∀ v : Coordinates n,
      (M_D y).mulVec v.ofLp = (fderiv ℝ φ y v).ofLp := by
    intro y _ v
    ext k
    conv_rhs => rw [coord_eq_sum_single v]
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, M_D, map_smul]
    have hsum : (∑ i : Fin n, v.ofLp i • (fderiv ℝ φ y) (PiLp.single 2 i 1)).ofLp k =
        ∑ i : Fin n, v.ofLp i * ((fderiv ℝ φ y) (PiLp.single 2 i 1)).ofLp k := by
      simp
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hgloc_pd : ∀ y ∈ φ.source, (g_loc y).PosDef := by
    intro y hy
    have hinv : Function.Injective (M_D y).mulVec := by
      intro u₁ u₂ hu
      have hfd_φ : HasFDerivAt φ (fderiv ℝ φ y) y :=
        ((hφ_smooth.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hy)).hasFDerivAt
      have hfd_symm : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ y)) (φ y) :=
        ((hφ_symm_smooth.differentiableOn (by simp)).differentiableAt
          (φ.open_target.mem_nhds (φ.map_source hy))).hasFDerivAt
      have hcomp_id : (fderiv ℝ φ.symm (φ y)).comp (fderiv ℝ φ y) =
          ContinuousLinearMap.id ℝ (Coordinates n) := by
        have hcomp := hfd_symm.comp y hfd_φ
        have hcongr : (φ.symm ∘ φ) =ᶠ[𝓝 y] id := by
          filter_upwards [φ.open_source.mem_nhds hy] with w hw
          exact φ.left_inv hw
        exact hcomp.unique ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq hcongr)
      have heq_lp : fderiv ℝ φ y (WithLp.toLp 2 u₁) = fderiv ℝ φ y (WithLp.toLp 2 u₂) := by
        ext k
        have h1 := congrFun (hMD_mulVec y hy (WithLp.toLp 2 u₁)) k
        have h2 := congrFun (hMD_mulVec y hy (WithLp.toLp 2 u₂)) k
        have h3 := congrFun hu k
        simpa using h1.symm.trans (h3.trans h2)
      have h5 : (fderiv ℝ φ.symm (φ y)).comp (fderiv ℝ φ y) (WithLp.toLp 2 u₁) =
          (fderiv ℝ φ.symm (φ y)).comp (fderiv ℝ φ y) (WithLp.toLp 2 u₂) :=
        congrArg (fderiv ℝ φ.symm (φ y)) heq_lp
      rw [hcomp_id] at h5
      exact congrArg WithLp.ofLp h5
    have hpd := Matrix.PosDef.conjTranspose_mul_mul_same (A := (1 : Matrix (Fin n) (Fin n) ℝ))
      Matrix.PosDef.one hinv
    simpa [g_loc, Matrix.conjTranspose_eq_transpose_of_trivial] using hpd
  classical
  let g : Coordinates n → Matrix (Fin n) (Fin n) ℝ := fun y =>
    if y ∈ Metric.ball x₀ R then χ y • g_loc y + (1 - χ y) • (1 : Matrix (Fin n) (Fin n) ℝ) else 1
  have hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U := by
    intro i j y _
    by_cases hyR : y ∈ Metric.ball x₀ R
    · have hcont_ball : ContDiffOn ℝ ∞ (fun w => χ w * g_loc w i j + (1 - χ w) * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
          (Metric.ball x₀ R) :=
        ((χ.contDiff (n := ⊤)).contDiffOn.mul ((hgloc_smooth i j).mono hR_sub)).add
          ((contDiffOn_const.sub (χ.contDiff (n := ⊤)).contDiffOn).mul contDiffOn_const)
      have hat : ContDiffAt ℝ ∞ (fun w => g w i j) y := by
        refine (hcont_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hyR)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hyR] with w hw
        simp only [g, if_pos hw, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact hat.contDiffWithinAt
    · have hdist : R / 2 < dist y x₀ := by
        have : R ≤ dist y x₀ := by simpa [Metric.mem_ball] using hyR
        linarith
      have hopen_out : IsOpen {w : Coordinates n | R / 2 < dist w x₀} :=
        isOpen_Ioi.preimage (continuous_id.dist continuous_const)
      have hat : ContDiffAt ℝ ∞ (fun w => g w i j) y := by
        refine (contDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq ?_
        filter_upwards [hopen_out.mem_nhds hdist] with w hw
        have hχ0 : χ w = 0 := χ.zero_of_le_dist (le_of_lt hw)
        by_cases hwR : w ∈ Metric.ball x₀ R
        · simp only [g, if_pos hwR, hχ0, zero_smul, sub_zero, one_smul, zero_add]
        · simp only [g, if_neg hwR]
      exact hat.contDiffWithinAt
  have hg_pd : ∀ y ∈ U, (g y).PosDef := by
    intro y _
    by_cases hyR : y ∈ Metric.ball x₀ R
    · simp only [g, if_pos hyR]
      have h0 : 0 ≤ χ y := χ.nonneg
      have h1 : χ y ≤ 1 := χ.le_one
      by_cases hχ0 : χ y = 0
      · simp [hχ0, Matrix.PosDef.one]
      · by_cases hχ1 : χ y = 1
        · simp [hχ1, hgloc_pd y (hR_sub hyR)]
        · exact ((hgloc_pd y (hR_sub hyR)).smul (lt_of_le_of_ne h0 (Ne.symm hχ0))).add
            (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne h1 hχ1)))
    · simp only [g, if_neg hyR]
      exact Matrix.PosDef.one
  let X : Coordinates n → Coordinates n := fun y =>
    WithLp.toLp 2 (fun i : Fin n => ∑ k : Fin n, (g y)⁻¹ i k * fderiv ℝ f y (PiLp.single 2 k 1))
  have hX_pair : ∀ y ∈ U, ∀ v : Coordinates n,
      fderiv ℝ f y v = ∑ i : Fin n, ∑ j : Fin n, X y i * g y i j * v j := by
    intro y hy v
    have hpd := hg_pd y hy
    have hdet_ne : (g y).det ≠ 0 := by
      rw [hpd.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hpd.eigenvalues_pos i)
    have hinv_mul : (g y)⁻¹ * g y = 1 := Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.mpr hdet_ne)
    have hinv_symm : ((g y)⁻¹).transpose = (g y)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      have hsym : (g y).transpose = g y := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hpd.isHermitian.eq
      rw [hsym]
    have hsum_step : ∀ j : Fin n, ∑ i : Fin n, X y i * g y i j = fderiv ℝ f y (PiLp.single 2 j 1) := by
      intro j
      simp only [X, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin n, ∑ i : Fin n, (g y)⁻¹ i k * fderiv ℝ f y (PiLp.single 2 k 1) * g y i j =
          ((1 : Matrix (Fin n) (Fin n) ℝ) k j) * fderiv ℝ f y (PiLp.single 2 k 1) := by
        intro k
        have h1 : ∑ i : Fin n, (g y)⁻¹ i k * fderiv ℝ f y (PiLp.single 2 k 1) * g y i j =
            (∑ i : Fin n, (g y)⁻¹ k i * g y i j) * fderiv ℝ f y (PiLp.single 2 k 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hik : (g y)⁻¹ i k = (g y)⁻¹ k i := by
            have := congrFun (congrFun hinv_symm k) i
            simpa [Matrix.transpose_apply] using this
          rw [hik]; ring
        rw [h1]
        have hmul_kj : ∑ i : Fin n, (g y)⁻¹ k i * g y i j = (1 : Matrix (Fin n) (Fin n) ℝ) k j := by
          simpa [Matrix.mul_apply] using congrFun (congrFun hinv_mul k) j
        rw [hmul_kj]
      simp only [hinner, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [coord_eq_sum_single v]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hsum_step j, map_smul, smul_eq_mul, mul_comm]
  refine ⟨X, ⟨g, hg_smooth, hg_pd, hX_pair⟩, ?_⟩
  intro y hy
  have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
  have hy_src : y ∈ φ.source := hR_sub hyR
  have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hg_eq : g y = g_loc y := by
    simp only [g, if_pos hyR, hχ1, one_smul, sub_self, zero_smul, add_zero]
  apply ext_inner_right ℝ
  intro w
  have hfd_φ : HasFDerivAt φ (fderiv ℝ φ y) y :=
    ((hφ_smooth.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hy_src)).hasFDerivAt
  have hfd_symm : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ y)) (φ y) :=
    ((hφ_symm_smooth.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds (φ.map_source hy_src))).hasFDerivAt
  have hcomp_id : (fderiv ℝ φ y).comp (fderiv ℝ φ.symm (φ y)) =
      ContinuousLinearMap.id ℝ (Coordinates n) := by
    have hfd_φ' : HasFDerivAt φ (fderiv ℝ φ y) (φ.symm (φ y)) := by
      rw [φ.left_inv hy_src]; exact hfd_φ
    have hcomp := hfd_φ'.comp (φ y) hfd_symm
    have hcongr : (φ ∘ φ.symm) =ᶠ[𝓝 (φ y)] id := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hy_src)] with z hz
      exact φ.right_inv hz
    exact hcomp.unique ((hasFDerivAt_id (𝕜 := ℝ) (φ y)).congr_of_eventuallyEq hcongr)
  let v : Coordinates n := fderiv ℝ φ.symm (φ y) w
  have hDv : fderiv ℝ φ y v = w := by
    have := congrArg (fun T : Coordinates n →L[ℝ] Coordinates n => T w) hcomp_id
    simpa [v] using this
  rw [← hDv]
  have hinner_gloc : inner ℝ (fderiv ℝ φ y (X y)) (fderiv ℝ φ y v) =
      ∑ i : Fin n, ∑ j : Fin n, X y i * g_loc y i j * v j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, ← hMD_mulVec y hy_src, Matrix.mulVec, g_loc,
      Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ k : Fin n, (∑ j : Fin n, M_D y k j * v j) * (∑ i : Fin n, M_D y k i * X y i)
        = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, X y i * (M_D y k i * M_D y k j) * v j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n, X y i * (∑ k : Fin n, M_D y k i * M_D y k j) * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [hinner_gloc, ← hg_eq, ← hX_pair y (hsrc_U hy_src) v]
  have hf_eq_ev : f =ᶠ[𝓝 y] (fun u => f x₀ + (∑ i ∈ I_pos, (φ u i) ^ 2) - (∑ i ∈ I_neg, (φ u i) ^ 2)) := by
    filter_upwards [φ.open_source.mem_nhds hy_src] with u hu
    exact hmodel_eq u hu
  have hf_model_deriv : HasFDerivAt
      (fun z : Coordinates n => f x₀ + (∑ i ∈ I_pos, (z i) ^ 2) - (∑ i ∈ I_neg, (z i) ^ 2))
      ((∑ i ∈ I_pos, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) -
       (∑ i ∈ I_neg, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)) (φ y) := by
    have h := ((hasFDerivAt_const (f x₀) (φ y)).add (sum_sq_hasFDerivAt I_pos (φ y))).sub
      (sum_sq_hasFDerivAt I_neg (φ y))
    have hval : (0 : Coordinates n →L[ℝ] ℝ) +
        (∑ i ∈ I_pos, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) -
        (∑ i ∈ I_neg, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) =
        (∑ i ∈ I_pos, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) -
        (∑ i ∈ I_neg, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) := by
      ext u; simp
    rwa [hval] at h
  have hfd_f : HasFDerivAt f
      (((∑ i ∈ I_pos, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) -
        (∑ i ∈ I_neg, (2 * φ y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)).comp (fderiv ℝ φ y)) y :=
    (hf_model_deriv.comp y hfd_φ).congr_of_eventuallyEq hf_eq_ev
  rw [hfd_f.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, PiLp.proj_apply, smul_eq_mul, hDv]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_not_pos : i ∉ I_pos := Finset.disjoint_left.mp hdisj hi
    rw [if_neg hi_not_pos]; ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos hi]; ring

private lemma cylindricalBall_morse_saddle
    {n : ℕ} {U : Set (Coordinates n)} {f : Coordinates n → ℝ} {x₀ : Coordinates n}
    {I_pos I_neg : Finset (Fin n)} (hdisj : Disjoint I_neg I_pos)
    (hunion : I_neg ∪ I_pos = Finset.univ)
    {φ : OpenPartialHomeomorph (Coordinates n) (Coordinates n)}
    (hx₀_src : x₀ ∈ φ.source) (hsrc_U : φ.source ⊆ U) (hφ_zero : φ x₀ = 0)
    (hφ_smooth : ContDiffOn ℝ ∞ φ φ.source) (hφ_symm_smooth : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hmodel_eq : ∀ x ∈ φ.source,
      f x = f x₀ + (∑ i ∈ I_pos, (φ x i) ^ 2) - (∑ i ∈ I_neg, (φ x i) ^ 2)) :
    ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H := by
  let a : Coordinates n → ℝ := fun z => ∑ i ∈ I_neg, (z i) ^ 2
  let b : Coordinates n → ℝ := fun z => ∑ i ∈ I_pos, (z i) ^ 2
  have ha_cont : Continuous a :=
    continuous_finsetSum _ fun i _ => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).continuous.pow 2
  have hb_cont : Continuous b :=
    continuous_finsetSum _ fun i _ => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).continuous.pow 2
  have hab_norm : ∀ z : Coordinates n, a z + b z = ‖z‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    simp only [a, b, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_union hdisj, hunion]
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp φ.open_source x₀ hx₀_src
  have hzero_tgt : (0 : Coordinates n) ∈ φ.target := hφ_zero ▸ φ.map_source hx₀_src
  have hsymm_zero : φ.symm 0 = x₀ := by rw [← hφ_zero, φ.left_inv hx₀_src]
  have hsymm_cont : ContinuousAt φ.symm 0 :=
    hφ_symm_smooth.continuousOn.continuousAt (φ.open_target.mem_nhds hzero_tgt)
  have hρ_nhds : φ.target ∩ φ.symm ⁻¹' Metric.ball x₀ (R / 4) ∈ 𝓝 (0 : Coordinates n) :=
    Filter.inter_mem (φ.open_target.mem_nhds hzero_tgt)
      (hsymm_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (by rw [hsymm_zero]; exact Metric.mem_ball_self (by positivity))))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hρ_nhds
  set ε : ℝ := ρ ^ 2 / 4
  set c : ℝ := ρ ^ 4 / 16
  have hε_pos : 0 < ε := by positivity
  have hc_pos : 0 < c := by positivity
  set H_model : Set (Coordinates n) := {z | b z - a z ∈ Icc (-ε) ε ∧ a z * b z ≤ c}
  have hH_model_sub_ball : H_model ⊆ Metric.ball (0 : Coordinates n) ρ := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hab := hab_norm z
    have hsq_diff : (b z - a z) ^ 2 ≤ ε ^ 2 := by
      have habs : |b z - a z| ≤ ε := abs_le.mpr hz.1
      nlinarith [sq_abs (b z - a z), abs_nonneg (b z - a z)]
    have h4 : (‖z‖ ^ 2) ^ 2 < (ρ ^ 2) ^ 2 := by
      have hid : (a z + b z) ^ 2 = (b z - a z) ^ 2 + 4 * (a z * b z) := by ring
      rw [← hab, hid]
      have hlt : ε ^ 2 + 4 * c < (ρ ^ 2) ^ 2 := by
        simp only [ε, c]; nlinarith [pow_pos hρ_pos 4]
      linarith [hz.2]
    have h2 : ‖z‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg ρ]
    nlinarith [norm_nonneg z]
  have hH_model_closed : IsClosed H_model :=
    (isClosed_Icc.preimage (hb_cont.sub ha_cont)).inter (isClosed_Iic.preimage (ha_cont.mul hb_cont))
  have hH_model_comp : IsCompact H_model :=
    (isCompact_closedBall (0 : Coordinates n) ρ).of_isClosed_subset hH_model_closed
      (hH_model_sub_ball.trans Metric.ball_subset_closedBall)
  have hzero_int_model : (0 : Coordinates n) ∈ interior H_model := by
    refine mem_interior.mpr ⟨{z | b z - a z ∈ Ioo (-ε) ε ∧ a z * b z < c},
      fun z hz => ⟨⟨le_of_lt hz.1.1, le_of_lt hz.1.2⟩, le_of_lt hz.2⟩,
      (isOpen_Ioo.preimage (hb_cont.sub ha_cont)).inter (isOpen_Iio.preimage (ha_cont.mul hb_cont)), ?_⟩
    simp [a, b, hε_pos, hc_pos]
  obtain ⟨hhomeo_model⟩ := saddle_model_homeo hdisj hunion hε_pos hc_pos
  obtain ⟨hmodel_corners, hface_high_model, hface_low_model⟩ :=
    saddle_model_corners_and_faces hdisj hε_pos hc_pos
  obtain ⟨X, hX_grad, hDX_eq⟩ :=
    saddle_metric_and_gradient hdisj hunion hsrc_U hφ_smooth hφ_symm_smooth hmodel_eq hR_pos hR_sub
  set H : Set (Coordinates n) := φ.symm '' H_model
  have hH_sub_ball4 : H ⊆ Metric.ball x₀ (R / 4) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρ_sub (hH_model_sub_ball hz)).2
  have hH_sub_src : H ⊆ φ.source :=
    hH_sub_ball4.trans ((Metric.ball_subset_ball (by linarith : R / 4 ≤ R)).trans hR_sub)
  have hH_sub_U : H ⊆ U := hH_sub_src.trans hsrc_U
  have hH_iff_src : ∀ y ∈ φ.source, y ∈ H ↔ φ y ∈ H_model := by
    intro y hy
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [φ.right_inv (hρ_sub (hH_model_sub_ball hz)).1]
      exact hz
    · intro hφy
      exact ⟨φ y, hφy, φ.left_inv hy⟩
  have hH_comp : IsCompact H :=
    hH_model_comp.image_of_continuousOn
      (hφ_symm_smooth.continuousOn.mono (fun z hz => (hρ_sub (hH_model_sub_ball hz)).1))
  have hx₀_int : x₀ ∈ interior H := by
    have hopen : IsOpen (φ.source ∩ φ ⁻¹' interior H_model) :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_interior
    refine mem_interior.mpr ⟨φ.source ∩ φ ⁻¹' interior H_model, ?_, hopen, ⟨hx₀_src, ?_⟩⟩
    · intro y hy
      exact (hH_iff_src y hy.1).mpr (interior_subset hy.2)
    · simpa [hφ_zero] using hzero_int_model
  let hhomeo_H_model : H ≃ₜ H_model :=
    { toFun := fun x => ⟨φ x.1, (hH_iff_src x.1 (hH_sub_src x.2)).mp x.2⟩
      invFun := fun z => ⟨φ.symm z.1, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (φ.left_inv (hH_sub_src x.2))
      right_inv := fun z => Subtype.ext (φ.right_inv (hρ_sub (hH_model_sub_ball z.2)).1)
      continuous_toFun :=
        (hφ_smooth.continuousOn.comp_continuous continuous_subtype_val
          (fun x => hH_sub_src x.2)).subtype_mk _
      continuous_invFun :=
        (hφ_symm_smooth.continuousOn.comp_continuous continuous_subtype_val
          (fun z => (hρ_sub (hH_model_sub_ball z.2)).1)).subtype_mk _ }
  refine ⟨H, hH_comp, hx₀_int, hH_sub_U, ⟨hhomeo_H_model.trans hhomeo_model⟩, ?_, ε, hε_pos, X,
    ?_, ?_, ?_, hX_grad, ?_⟩
  · intro x hx
    have hx_src : x ∈ φ.source := hH_sub_src hx
    obtain ⟨constrained, hlm⟩ := hmodel_corners (φ x) ((hH_iff_src x hx_src).mp hx)
    exact ⟨constrained, hasLocalModel_of_chart_pullback φ hx_src hφ_smooth hφ_symm_smooth hH_iff_src hlm⟩
  · intro x hx
    have hx_src : x ∈ φ.source := hH_sub_src hx
    have hφx : φ x ∈ H_model := (hH_iff_src x hx_src).mp hx
    refine ⟨hsrc_U hx_src, ?_, ?_⟩
    · rw [hmodel_eq x hx_src]; linarith [hφx.1.1]
    · rw [hmodel_eq x hx_src]; linarith [hφx.1.2]
  · intro x ⟨hxH, hfx⟩
    have hx_src : x ∈ φ.source := hH_sub_src hxH
    have hφx_mem : φ x ∈ {z ∈ H_model | ε + (b z - a z) = 0} := by
      refine ⟨(hH_iff_src x hx_src).mp hxH, ?_⟩
      have hfx' : f x = f x₀ - ε := hfx
      rw [hmodel_eq x hx_src] at hfx'
      simp only [a, b]; linarith
    obtain ⟨normal, constrained, hnot, hcard, hlm⟩ := hface_low_model (φ x) hφx_mem
    refine ⟨normal, constrained, hnot, hcard,
      hasLocalModel_of_chart_pullback φ hx_src hφ_smooth hφ_symm_smooth ?_ hlm⟩
    intro y hy
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, hH_iff_src y hy,
      hmodel_eq y hy]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · intro x ⟨hxH, hfx⟩
    have hx_src : x ∈ φ.source := hH_sub_src hxH
    have hφx_mem : φ x ∈ {z ∈ H_model | ε - (b z - a z) = 0} := by
      refine ⟨(hH_iff_src x hx_src).mp hxH, ?_⟩
      have hfx' : f x = f x₀ + ε := hfx
      rw [hmodel_eq x hx_src] at hfx'
      simp only [a, b]; linarith
    obtain ⟨normal, constrained, hnot, hcard, hlm⟩ := hface_high_model (φ x) hφx_mem
    refine ⟨normal, constrained, hnot, hcard,
      hasLocalModel_of_chart_pullback φ hx_src hφ_smooth hφ_symm_smooth ?_ hlm⟩
    intro y hy
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, hH_iff_src y hy,
      hmodel_eq y hy]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · intro γ s t hst hmaps hderiv ⟨r₀, hr₀, hγr₀⟩
    have hcont_γ : ContinuousOn γ (Icc s t) := fun r hr => (hderiv r hr).continuousWithinAt
    let W : Set (Coordinates n) := φ.source ∩ φ ⁻¹' Metric.ball 0 ρ
    have hW_open : IsOpen W := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have hH_sub_W : H ⊆ W := fun y hy =>
      ⟨hH_sub_src hy, hH_model_sub_ball ((hH_iff_src y (hH_sub_src hy)).mp hy)⟩
    have hW_sub_ball4 : W ⊆ Metric.ball x₀ (R / 4) := by
      intro y ⟨hy_src, hφy⟩
      have h := (hρ_sub hφy).2
      simpa [φ.left_inv hy_src] using h
    have : ConnectedSpace (Icc s t) := Subtype.connectedSpace (isConnected_Icc hst)
    let K : Set (Icc s t) := {r | γ r.1 ∈ H}
    have hK_closed : IsClosed K :=
      hH_comp.isClosed.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_γ)
    have hK_open : IsOpen K := by
      rw [Metric.isOpen_iff]
      intro r hr
      have hγr_W : γ r.1 ∈ W := hH_sub_W hr
      have hcont_r : ContinuousAt (fun u : Icc s t => γ u.1) r :=
        (continuousOn_iff_continuous_domRestrict.mp hcont_γ).continuousAt
      obtain ⟨δW, hδW_pos, hδW_sub⟩ := Metric.isOpen_iff.mp hW_open (γ r.1) hγr_W
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hcont_r.tendsto δW hδW_pos
      have hη_W : ∀ u : Icc s t, dist u r < η → γ u.1 ∈ W := fun u hu => hδW_sub (hη hu)
      refine ⟨η, hη_pos, fun u hu => ?_⟩
      let J : Set ℝ := Icc s t ∩ Metric.ball r.1 η
      have hJ_conv : Convex ℝ J := (convex_Icc s t).inter (convex_ball r.1 η)
      have hJ_sub : J ⊆ Icc s t := Set.inter_subset_left
      have hr_J : r.1 ∈ J := ⟨r.2, Metric.mem_ball_self hη_pos⟩
      have hu_J : u.1 ∈ J := ⟨u.2, hu⟩
      have hJ_W : ∀ τ ∈ J, γ τ ∈ W := fun τ hτ => hη_W ⟨τ, hτ.1⟩ hτ.2
      let inv_fun : ℝ → ℝ := fun τ => a (φ (γ τ)) * b (φ (γ τ))
      have hinv_deriv : ∀ τ ∈ J, HasDerivWithinAt inv_fun 0 J τ := by
        intro τ hτ
        have hγτ_W : γ τ ∈ W := hJ_W τ hτ
        have hγτ_src : γ τ ∈ φ.source := hγτ_W.1
        have hγτ_b4 : γ τ ∈ Metric.ball x₀ (R / 4) := hW_sub_ball4 hγτ_W
        have hγ_d : HasDerivWithinAt γ (X (γ τ)) J τ := (hderiv τ hτ.1).mono hJ_sub
        have hφ_d : HasFDerivAt φ (fderiv ℝ φ (γ τ)) (γ τ) :=
          ((hφ_smooth.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hγτ_src)).hasFDerivAt
        let Xm : Coordinates n := WithLp.toLp 2 (fun i : Fin n => if i ∈ I_pos then 2 * φ (γ τ) i else -2 * φ (γ τ) i)
        have hζ_d : HasDerivWithinAt (fun s' => φ (γ s')) Xm J τ := by
          have hcomp := hφ_d.hasFDerivWithinAt.comp τ hγ_d.hasFDerivWithinAt (mapsTo_univ _ _)
          have hlin : (fderiv ℝ φ (γ τ)).comp (ContinuousLinearMap.toSpanSingleton ℝ (X (γ τ))) =
              ContinuousLinearMap.toSpanSingleton ℝ Xm := by
            ext
            simp [hDX_eq (γ τ) hγτ_b4, Xm]
          rwa [hlin] at hcomp
        have ha_d : HasDerivWithinAt (fun s' => a (φ (γ s'))) (-4 * a (φ (γ τ))) J τ := by
          have hcomp := (sum_sq_hasFDerivAt I_neg (φ (γ τ))).hasFDerivWithinAt.comp τ
            hζ_d.hasFDerivWithinAt (mapsTo_univ _ _)
          have hlin : (∑ i ∈ I_neg, (2 * φ (γ τ) i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).comp
              (ContinuousLinearMap.toSpanSingleton ℝ Xm) =
              ContinuousLinearMap.toSpanSingleton ℝ (-4 * a (φ (γ τ))) := by
            ext
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
              one_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply,
              smul_eq_mul, Xm, a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_not_pos : i ∉ I_pos := Finset.disjoint_left.mp hdisj hi
            rw [if_neg hi_not_pos]; ring
          rwa [hlin] at hcomp
        have hb_d : HasDerivWithinAt (fun s' => b (φ (γ s'))) (4 * b (φ (γ τ))) J τ := by
          have hcomp := (sum_sq_hasFDerivAt I_pos (φ (γ τ))).hasFDerivWithinAt.comp τ
            hζ_d.hasFDerivWithinAt (mapsTo_univ _ _)
          have hlin : (∑ i ∈ I_pos, (2 * φ (γ τ) i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).comp
              (ContinuousLinearMap.toSpanSingleton ℝ Xm) =
              ContinuousLinearMap.toSpanSingleton ℝ (4 * b (φ (γ τ))) := by
            ext
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
              one_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply,
              smul_eq_mul, Xm, b, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [if_pos hi]; ring
          rwa [hlin] at hcomp
        have hprod := ha_d.mul hb_d
        have hzero : (-4 * a (φ (γ τ))) * b (φ (γ τ)) + a (φ (γ τ)) * (4 * b (φ (γ τ))) = 0 := by ring
        rwa [hzero] at hprod
      have hconst : inv_fun u.1 = inv_fun r.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (congrArg inv_fun h)) with hlt | hlt
        · have hsub : Icc u.1 r.1 ⊆ J := hJ_conv.ordConnected.out hu_J hr_J
          have hcont : ContinuousOn inv_fun (Icc u.1 r.1) :=
            fun τ hτ => (hinv_deriv τ (hsub hτ)).continuousWithinAt.mono hsub
          have hdiff : ∀ τ ∈ Ioo u.1 r.1, HasDerivAt inv_fun 0 τ :=
            fun τ hτ => (hinv_deriv τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
              (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) (Ioo_subset_Icc_self.trans hsub))
          obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope inv_fun (fun _ => 0) hlt hcont hdiff
          have hzero : inv_fun r.1 - inv_fun u.1 = 0 :=
            (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
          exact hne (by linarith)
        · have hsub : Icc r.1 u.1 ⊆ J := hJ_conv.ordConnected.out hr_J hu_J
          have hcont : ContinuousOn inv_fun (Icc r.1 u.1) :=
            fun τ hτ => (hinv_deriv τ (hsub hτ)).continuousWithinAt.mono hsub
          have hdiff : ∀ τ ∈ Ioo r.1 u.1, HasDerivAt inv_fun 0 τ :=
            fun τ hτ => (hinv_deriv τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
              (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) (Ioo_subset_Icc_self.trans hsub))
          obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope inv_fun (fun _ => 0) hlt hcont hdiff
          have hzero : inv_fun u.1 - inv_fun r.1 = 0 :=
            (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
          exact hne (by linarith)
      have hle_c : a (φ (γ u.1)) * b (φ (γ u.1)) ≤ c := by
        change inv_fun u.1 ≤ c
        rw [hconst]
        exact ((hH_iff_src (γ r.1) (hH_sub_src hr)).mp hr).2
      have hγu_W : γ u.1 ∈ W := hJ_W u.1 hu_J
      have hslab_u := hmaps u.2
      refine (hH_iff_src (γ u.1) hγu_W.1).mpr ⟨?_, hle_c⟩
      have hfu := hmodel_eq (γ u.1) hγu_W.1
      exact ⟨by linarith [hslab_u.2.1], by linarith [hslab_u.2.2]⟩
    have hK_univ : K = Set.univ :=
      (isClopen_iff.mp ⟨hK_closed, hK_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨⟨r₀, hr₀⟩, hγr₀⟩)
    intro r hr
    have hmem : (⟨r, hr⟩ : Icc s t) ∈ K := by rw [hK_univ]; trivial
    exact hmem

end

/-! ### Main theorem -/

theorem OMA.solution : OMA.R_arxiv_2208_09939_R1.H1 := by
  intro n U f x₀ hU hx₀ hf hcrit hisol hcond
  rcases hcond with hn | ⟨δ, hδ, hball, hrad | hrad⟩ | ⟨B, hB_det, hB⟩
  · interval_cases n
    · exact cylindricalBall_zero hx₀
    · exact cylindricalBall_one hU hx₀ hf hisol
  · by_cases hn0 : n = 0
    · subst hn0; exact cylindricalBall_zero hx₀
    · exact cylindricalBall_radial_pos (by omega) hU hf hδ hball hrad
  · by_cases hn0 : n = 0
    · subst hn0; exact cylindricalBall_zero hx₀
    · exact cylindricalBall_radial_neg (by omega) hU hf hδ hball hrad
  · obtain ⟨I_pos, I_neg, φ, hdisj, hunion, hx₀_src, hsrc_U, hφ_zero,
      hφ_smooth, hφ_symm_smooth, hmodel_eq⟩ :=
      morse_lemma hU hx₀ hf hcrit hB_det hB
    exact cylindricalBall_morse_saddle hdisj hunion hx₀_src hsrc_U hφ_zero
      hφ_smooth hφ_symm_smooth hmodel_eq
