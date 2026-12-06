-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2610_34320_R1

namespace OMA.P_arxiv_2610_34320_R1_H1

open MeasureTheory Filter Topology
open scoped ContDiff
open OMA.S_arxiv_2610_34320 OMA.R_arxiv_2610_34320_R1

/-! ### Part 1: Nonnegative Robin parameter (`0 ≤ α`) -/

private lemma robinQuotient_nonneg {α : ℝ} (hα : 0 ≤ α) (Ω : Set Plane) (u : Plane → ℝ) :
    0 ≤ robinQuotient α Ω u := by
  unfold robinQuotient
  refine div_nonneg (add_nonneg ?_ (mul_nonneg hα ?_)) ?_
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact integral_nonneg fun _ => sq_nonneg _

private lemma secondLevel_nonneg {α : ℝ} (hα : 0 ≤ α) (Ω : Set Plane) :
    0 ≤ secondLevel α Ω := by
  unfold secondLevel
  refine Real.sInf_nonneg fun a ha => ?_
  rcases ha with ⟨W, _, _, _, _, rfl⟩
  refine Real.sSup_nonneg fun b hb => ?_
  rcases hb with ⟨u, _, rfl⟩
  exact robinQuotient_nonneg hα Ω u.val

private lemma secondLevel_bddBelow {α : ℝ} (hα : 0 ≤ α) (Ω : Set Plane) :
    BddBelow {a | ∃ W : Submodule ℝ (Plane → ℝ),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
      (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      Function.Injective (fun u : W => (exterior Ω).domRestrict u.val) ∧
      a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = robinQuotient α Ω u.val}} := by
  refine ⟨0, fun a ha => ?_⟩
  rcases ha with ⟨W, _, _, _, _, rfl⟩
  refine Real.sSup_nonneg fun b hb => ?_
  rcases hb with ⟨u, _, rfl⟩
  exact robinQuotient_nonneg hα Ω u.val

private noncomputable def baseBump : ContDiffBump (0 : Plane) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bumpAt (c : Plane) (L : ℝ) (x : Plane) : ℝ :=
  baseBump (L⁻¹ • (x - c))

private lemma finrank_plane : Module.finrank ℝ Plane = 2 := by
  simp [Plane]

private lemma baseBump_zero : baseBump (0 : Plane) = 1 :=
  baseBump.one_of_mem_closedBall (by simp [baseBump])

private lemma bumpAt_self (c : Plane) (L : ℝ) : bumpAt c L c = 1 := by
  simp [bumpAt, baseBump_zero]

private lemma bumpAt_contDiff (c : Plane) (L : ℝ) : ContDiff ℝ ∞ (bumpAt c L) := by
  have haff : ContDiff ℝ ∞ (fun x : Plane => L⁻¹ • (x - c)) :=
    (contDiff_id.sub contDiff_const).const_smul L⁻¹
  exact (baseBump.contDiff (n := ⊤)).comp haff

private lemma tsupport_bumpAt_subset (c : Plane) {L : ℝ} (hL : 0 < L) :
    tsupport (bumpAt c L) ⊆ Metric.closedBall c L := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have hmem : L⁻¹ • (x - c) ∈ tsupport (fun y : Plane => (baseBump y : ℝ)) :=
    subset_tsupport (fun y : Plane => (baseBump y : ℝ)) (by simpa [bumpAt] using hx)
  rw [baseBump.tsupport_eq] at hmem
  have hnorm : ‖L⁻¹ • (x - c)‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, baseBump] using hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at hnorm
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hmul := mul_le_mul_of_nonneg_left hnorm hL.le
  simpa [hL.ne'] using hmul

private lemma bumpAt_hasCompactSupport (c : Plane) {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (bumpAt c L) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c L)
    ((subset_tsupport _).trans (tsupport_bumpAt_subset c hL))

private lemma bumpAt_eq_zero_of_notMem_closedBall (c : Plane) {L : ℝ} (hL : 0 < L)
    {x : Plane} (hx : x ∉ Metric.closedBall c L) : bumpAt c L x = 0 :=
  Function.notMem_support.mp fun hsupp =>
    hx (tsupport_bumpAt_subset c hL (subset_tsupport _ hsupp))

private lemma fderiv_bumpAt_eq_zero_of_notMem_closedBall (c : Plane) {L : ℝ} (hL : 0 < L)
    {x : Plane} (hx : x ∉ Metric.closedBall c L) : fderiv ℝ (bumpAt c L) x = 0 := by
  have hev : bumpAt c L =ᶠ[𝓝 x] (0 : Plane → ℝ) := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact bumpAt_eq_zero_of_notMem_closedBall c hL hy
  rw [hev.fderiv_eq]
  simp

private lemma fderiv_bumpAt (c : Plane) (L : ℝ) (x : Plane) :
    fderiv ℝ (bumpAt c L) x =
      L⁻¹ • fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) (L⁻¹ • (x - c)) := by
  have h1 : HasFDerivAt (fun y : Plane => L⁻¹ • (y - c))
      (L⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul L⁻¹
  have h2 : HasFDerivAt (fun y : Plane => (baseBump y : ℝ))
      (fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) (L⁻¹ • (x - c))) (L⁻¹ • (x - c)) :=
    ((baseBump.contDiff (n := ⊤)).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (bumpAt c L)
      ((fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) (L⁻¹ • (x - c))).comp
        (L⁻¹ • ContinuousLinearMap.id ℝ Plane)) x :=
    h2.comp x h1
  rw [hcomp.fderiv]
  ext v
  simp

private lemma norm_fderiv_bumpAt_sq (c : Plane) {L : ℝ} (hL : 0 < L) (x : Plane) :
    ‖fderiv ℝ (bumpAt c L) x‖ ^ 2 =
      (L⁻¹) ^ 2 * ‖fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) (L⁻¹ • (x - c))‖ ^ 2 := by
  rw [fderiv_bumpAt, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), mul_pow]

private lemma integral_baseBump_sq_pos :
    0 < ∫ x : Plane, (baseBump x) ^ 2 := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Plane)) ?_ ?_ ?_ ?_
  · exact baseBump.continuous.pow 2
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 1)
      fun x hx => ?_
    have hmem : x ∈ tsupport (fun y : Plane => (baseBump y : ℝ)) :=
      subset_tsupport (fun y : Plane => (baseBump y : ℝ)) fun hz => hx (by simp [hz])
    rw [baseBump.tsupport_eq] at hmem
    exact hmem
  · exact fun x => sq_nonneg _
  · rw [baseBump_zero]
    norm_num

private lemma integral_bumpAt_sq (c : Plane) {L : ℝ} (hL : 0 < L) :
    ∫ x : Plane, (bumpAt c L x) ^ 2 = L ^ 2 * ∫ x : Plane, (baseBump x) ^ 2 := by
  change ∫ x : Plane, (baseBump (L⁻¹ • (x - c))) ^ 2 = _
  rw [MeasureTheory.integral_sub_right_eq_self (fun y : Plane => (baseBump (L⁻¹ • y)) ^ 2) c]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y : Plane => (baseBump y) ^ 2) hL.le]
  simp

private lemma integral_norm_fderiv_bumpAt_sq (c : Plane) {L : ℝ} (hL : 0 < L) :
    ∫ x : Plane, ‖fderiv ℝ (bumpAt c L) x‖ ^ 2 =
      ∫ x : Plane, ‖fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) x‖ ^ 2 := by
  have hfun : (fun x : Plane => ‖fderiv ℝ (bumpAt c L) x‖ ^ 2) =
      fun x : Plane =>
        (L⁻¹) ^ 2 * ‖fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) (L⁻¹ • (x - c))‖ ^ 2 := by
    ext x
    exact norm_fderiv_bumpAt_sq c hL x
  rw [hfun, integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self
    (fun y : Plane => ‖fderiv ℝ (fun z : Plane => (baseBump z : ℝ)) (L⁻¹ • y)‖ ^ 2) c]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : Plane => ‖fderiv ℝ (fun z : Plane => (baseBump z : ℝ)) y‖ ^ 2) hL.le]
  simp only [finrank_plane, smul_eq_mul]
  field_simp [hL.ne']

private lemma integrable_bumpAt_sq (c : Plane) {L : ℝ} (hL : 0 < L) :
    Integrable (fun x : Plane => (bumpAt c L x) ^ 2) := by
  refine ((bumpAt_contDiff c L).continuous.pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c L) fun x hx => ?_
  by_contra hnot
  have hz : bumpAt c L x = 0 := bumpAt_eq_zero_of_notMem_closedBall c hL hnot
  simp [Function.mem_support, hz] at hx

private lemma integrable_norm_fderiv_bumpAt_sq (c : Plane) {L : ℝ} (hL : 0 < L) :
    Integrable (fun x : Plane => ‖fderiv ℝ (bumpAt c L) x‖ ^ 2) := by
  refine (((bumpAt_contDiff c L).continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c L) fun x hx => ?_
  by_contra hnot
  have hz : fderiv ℝ (bumpAt c L) x = 0 := fderiv_bumpAt_eq_zero_of_notMem_closedBall c hL hnot
  simp [Function.mem_support, hz] at hx

private lemma secondLevel_le_inv_sq_mul {α : ℝ} (hα : 0 ≤ α) {Ω : Set Plane}
    (hΩ : Bornology.IsBounded Ω) {L : ℝ} (hL : 0 < L) :
    secondLevel α Ω ≤
      (∫ x : Plane, ‖fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) x‖ ^ 2) /
        (L ^ 2 * ∫ x : Plane, (baseBump x) ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp hΩ.closure
  let M : ℝ := max R₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hcl_sub : closure Ω ⊆ Metric.ball (0 : Plane) M :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let e₀ : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₁ : Plane := (M + 2 * L) • e₀
  let c₂ : Plane := (-(M + 2 * L)) • e₀
  have hc₁_norm : ‖c₁‖ = M + 2 * L := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hc₂_norm : ‖c₂‖ = M + 2 * L := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hc_sub_norm : ‖c₁ - c₂‖ = 2 * (M + 2 * L) := by
    have hdiff : c₁ - c₂ = (2 * (M + 2 * L)) • e₀ := by
      simp only [c₁, c₂, ← sub_smul]
      ring_nf
    rw [hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hball₁_ext : Metric.closedBall c₁ L ⊆ exterior Ω := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    intro hmem
    have hlt : ‖x‖ < M := by
      simpa [Metric.mem_ball, dist_zero_right] using hcl_sub hmem
    have htri : ‖c₁‖ ≤ ‖c₁ - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (c₁ - x) x
    rw [norm_sub_rev, hc₁_norm] at htri
    linarith
  have hball₂_ext : Metric.closedBall c₂ L ⊆ exterior Ω := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    intro hmem
    have hlt : ‖x‖ < M := by
      simpa [Metric.mem_ball, dist_zero_right] using hcl_sub hmem
    have htri : ‖c₂‖ ≤ ‖c₂ - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (c₂ - x) x
    rw [norm_sub_rev, hc₂_norm] at htri
    linarith
  have hdisj : Disjoint (Metric.closedBall c₁ L) (Metric.closedBall c₂ L) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ hx₂
    have htri : ‖c₁ - c₂‖ ≤ ‖c₁ - x‖ + ‖x - c₂‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (c₁ - x) (x - c₂)
    rw [norm_sub_rev c₁ x, hc_sub_norm] at htri
    linarith
  let u₁ : Plane → ℝ := bumpAt c₁ L
  let u₂ : Plane → ℝ := bumpAt c₂ L
  have hc₁_mem : c₁ ∈ Metric.closedBall c₁ L := Metric.mem_closedBall_self hL.le
  have hc₂_mem : c₂ ∈ Metric.closedBall c₂ L := Metric.mem_closedBall_self hL.le
  have hc₁_not₂ : c₁ ∉ Metric.closedBall c₂ L := Set.disjoint_left.mp hdisj hc₁_mem
  have hc₂_not₁ : c₂ ∉ Metric.closedBall c₁ L := Set.disjoint_right.mp hdisj hc₂_mem
  have hu₁_c₁ : u₁ c₁ = 1 := bumpAt_self c₁ L
  have hu₂_c₂ : u₂ c₂ = 1 := bumpAt_self c₂ L
  have hu₁_c₂ : u₁ c₂ = 0 := bumpAt_eq_zero_of_notMem_closedBall c₁ hL hc₂_not₁
  have hu₂_c₁ : u₂ c₁ = 0 := bumpAt_eq_zero_of_notMem_closedBall c₂ hL hc₁_not₂
  let W : Submodule ℝ (Plane → ℝ) := Submodule.span ℝ ({u₁, u₂} : Set (Plane → ℝ))
  have hlin : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg c₁
    have h1 := congrFun hg c₂
    simp [Fin.sum_univ_two, hu₁_c₁, hu₂_c₁, hu₁_c₂, hu₂_c₂] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  have hrange : Set.range ![u₁, u₂] = ({u₁, u₂} : Set (Plane → ℝ)) := by
    ext f
    simp
    tauto
  have hfin : Module.Finite ℝ W :=
    Module.Finite.span_of_finite ℝ (Set.toFinite ({u₁, u₂} : Set (Plane → ℝ)))
  have hrank : Module.finrank ℝ W = 2 := by
    have hW : W = Submodule.span ℝ (Set.range ![u₁, u₂]) := by rw [hrange]
    rw [hW, finrank_span_eq_card hlin, Fintype.card_fin]
  have hsmooth_comp : ∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u := by
    intro u hu
    rw [Submodule.mem_span_pair] at hu
    rcases hu with ⟨a₁, a₂, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ((bumpAt_contDiff c₁ L).const_smul a₁).add ((bumpAt_contDiff c₂ L).const_smul a₂)
    · exact ((bumpAt_hasCompactSupport c₁ hL).comp_left (g := fun y : ℝ => a₁ • y) (smul_zero a₁)).add
        ((bumpAt_hasCompactSupport c₂ hL).comp_left (g := fun y : ℝ => a₂ • y) (smul_zero a₂))
  have hvanish_compl : ∀ u ∈ W, ∀ x, x ∉ exterior Ω → u x = 0 := by
    intro u hu x hx
    rw [Submodule.mem_span_pair] at hu
    rcases hu with ⟨a₁, a₂, rfl⟩
    have hx₁ : x ∉ Metric.closedBall c₁ L := fun h => hx (hball₁_ext h)
    have hx₂ : x ∉ Metric.closedBall c₂ L := fun h => hx (hball₂_ext h)
    simp [u₁, u₂, bumpAt_eq_zero_of_notMem_closedBall c₁ hL hx₁,
      bumpAt_eq_zero_of_notMem_closedBall c₂ hL hx₂]
  have hinj : Function.Injective (fun u : W => (exterior Ω).domRestrict u.val) := by
    intro u v huv
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ exterior Ω
    · exact congrFun huv ⟨x, hx⟩
    · rw [hvanish_compl u.val u.property x hx, hvanish_compl v.val v.property x hx]
  let I₀ : ℝ := ∫ x : Plane, (baseBump x) ^ 2
  let I₁ : ℝ := ∫ x : Plane, ‖fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) x‖ ^ 2
  have hquot : ∀ u : W, u ≠ 0 → robinQuotient α Ω u.val = I₁ / (L ^ 2 * I₀) := by
    intro u hu_ne
    have hmem := u.property
    rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨a₁, a₂, hrep⟩
    have ha_ne : a₁ ^ 2 + a₂ ^ 2 ≠ 0 := by
      intro hzero
      have ha₁ : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
      have ha₂ : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
      apply hu_ne
      apply Subtype.ext
      rw [← hrep, ha₁, ha₂]
      simp
    have hfront : ∫ x in frontier Ω, (u.val x) ^ 2 ∂μH[1] = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hx_not : x ∉ exterior Ω := fun h => h (frontier_subset_closure hx)
      simp [hvanish_compl u.val u.property x hx_not]
    have hsq_pt : ∀ x : Plane, (u.val x) ^ 2 = a₁ ^ 2 * (u₁ x) ^ 2 + a₂ ^ 2 * (u₂ x) ^ 2 := by
      intro x
      rw [← hrep]
      by_cases hx₁ : x ∈ Metric.closedBall c₁ L
      · have hx₂ : x ∉ Metric.closedBall c₂ L := Set.disjoint_left.mp hdisj hx₁
        have hz₂ : u₂ x = 0 := bumpAt_eq_zero_of_notMem_closedBall c₂ hL hx₂
        simp [hz₂, mul_pow]
      · have hz₁ : u₁ x = 0 := bumpAt_eq_zero_of_notMem_closedBall c₁ hL hx₁
        simp [hz₁, mul_pow]
    have hgrad_pt : ∀ x : Plane,
        ‖fderiv ℝ u.val x‖ ^ 2 =
          a₁ ^ 2 * ‖fderiv ℝ u₁ x‖ ^ 2 + a₂ ^ 2 * ‖fderiv ℝ u₂ x‖ ^ 2 := by
      intro x
      have hfd : fderiv ℝ u.val x = a₁ • fderiv ℝ u₁ x + a₂ • fderiv ℝ u₂ x := by
        rw [← hrep]
        have hd₁ : DifferentiableAt ℝ u₁ x :=
          (bumpAt_contDiff c₁ L).differentiable (by simp) x
        have hd₂ : DifferentiableAt ℝ u₂ x :=
          (bumpAt_contDiff c₂ L).differentiable (by simp) x
        rw [fderiv_add (hd₁.const_smul a₁) (hd₂.const_smul a₂),
          fderiv_const_smul hd₁, fderiv_const_smul hd₂]
      rw [hfd]
      by_cases hx₁ : x ∈ Metric.closedBall c₁ L
      · have hx₂ : x ∉ Metric.closedBall c₂ L := Set.disjoint_left.mp hdisj hx₁
        have hz₂ : fderiv ℝ u₂ x = 0 := fderiv_bumpAt_eq_zero_of_notMem_closedBall c₂ hL hx₂
        simp [hz₂, norm_smul, mul_pow]
      · have hz₁ : fderiv ℝ u₁ x = 0 := fderiv_bumpAt_eq_zero_of_notMem_closedBall c₁ hL hx₁
        simp [hz₁, norm_smul, mul_pow]
    have hden_ext : ∫ x in exterior Ω, (u.val x) ^ 2 = ∫ x : Plane, (u.val x) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hvanish_compl u.val u.property x hx]
    have hnum_ext : ∫ x in exterior Ω, ‖fderiv ℝ u.val x‖ ^ 2 =
        ∫ x : Plane, ‖fderiv ℝ u.val x‖ ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx₁ : x ∉ Metric.closedBall c₁ L := fun h => hx (hball₁_ext h)
      have hx₂ : x ∉ Metric.closedBall c₂ L := fun h => hx (hball₂_ext h)
      rw [hgrad_pt x, fderiv_bumpAt_eq_zero_of_notMem_closedBall c₁ hL hx₁,
        fderiv_bumpAt_eq_zero_of_notMem_closedBall c₂ hL hx₂]
      simp
    have hden : ∫ x in exterior Ω, (u.val x) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) * (L ^ 2 * I₀) := by
      rw [hden_ext]
      have hfun : (fun x : Plane => (u.val x) ^ 2) =
          fun x : Plane => a₁ ^ 2 * (u₁ x) ^ 2 + a₂ ^ 2 * (u₂ x) ^ 2 := funext hsq_pt
      rw [hfun, integral_add ((integrable_bumpAt_sq c₁ hL).const_mul _)
        ((integrable_bumpAt_sq c₂ hL).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_bumpAt_sq c₁ hL, integral_bumpAt_sq c₂ hL]
      ring
    have hnum : ∫ x in exterior Ω, ‖fderiv ℝ u.val x‖ ^ 2 = (a₁ ^ 2 + a₂ ^ 2) * I₁ := by
      rw [hnum_ext]
      have hfun : (fun x : Plane => ‖fderiv ℝ u.val x‖ ^ 2) =
          fun x : Plane => a₁ ^ 2 * ‖fderiv ℝ u₁ x‖ ^ 2 + a₂ ^ 2 * ‖fderiv ℝ u₂ x‖ ^ 2 :=
        funext hgrad_pt
      rw [hfun, integral_add ((integrable_norm_fderiv_bumpAt_sq c₁ hL).const_mul _)
        ((integrable_norm_fderiv_bumpAt_sq c₂ hL).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_norm_fderiv_bumpAt_sq c₁ hL, integral_norm_fderiv_bumpAt_sq c₂ hL]
      ring
    unfold robinQuotient
    rw [hnum, hfront, hden, mul_zero, add_zero]
    exact mul_div_mul_left I₁ (L ^ 2 * I₀) ha_ne
  have hset_eq : {b | ∃ u : W, u ≠ 0 ∧ b = robinQuotient α Ω u.val} =
      {I₁ / (L ^ 2 * I₀)} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hquot u hu
    · rintro rfl
      refine ⟨⟨u₁, Submodule.subset_span (by simp)⟩, ?_, (hquot _ ?_).symm⟩
      · intro hzero
        have hval := congrFun (congrArg Subtype.val hzero) c₁
        simp [hu₁_c₁] at hval
      · intro hzero
        have hval := congrFun (congrArg Subtype.val hzero) c₁
        simp [hu₁_c₁] at hval
  have hmem_sInf : I₁ / (L ^ 2 * I₀) ∈
      {a | ∃ W : Submodule ℝ (Plane → ℝ),
        Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
        (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
        Function.Injective (fun u : W => (exterior Ω).domRestrict u.val) ∧
        a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = robinQuotient α Ω u.val}} := by
    refine ⟨W, hfin, hrank, hsmooth_comp, hinj, ?_⟩
    rw [hset_eq, csSup_singleton]
  exact csInf_le (secondLevel_bddBelow hα Ω) hmem_sInf

private lemma secondLevel_eq_zero_of_nonneg {α : ℝ} (hα : 0 ≤ α) {Ω : Set Plane}
    (hΩ : Bornology.IsBounded Ω) : secondLevel α Ω = 0 := by
  apply le_antisymm _ (secondLevel_nonneg hα Ω)
  by_contra hnot
  have hpos : 0 < secondLevel α Ω := lt_of_not_ge hnot
  let I₀ : ℝ := ∫ x : Plane, (baseBump x) ^ 2
  let I₁ : ℝ := ∫ x : Plane, ‖fderiv ℝ (fun y : Plane => (baseBump y : ℝ)) x‖ ^ 2
  have hI₀ : 0 < I₀ := integral_baseBump_sq_pos
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ => sq_nonneg _
  let t : ℝ := I₁ / (secondLevel α Ω * I₀)
  have ht : 0 ≤ t := div_nonneg hI₁ (mul_pos hpos hI₀).le
  let L : ℝ := Real.sqrt t + 1
  have hL : 0 < L := by positivity
  have hbound := secondLevel_le_inv_sq_mul hα hΩ hL
  have hsq_gt : t < L ^ 2 := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    have hsr : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    dsimp only [L]
    nlinarith
  have hlt : I₁ / (L ^ 2 * I₀) < secondLevel α Ω := by
    rw [div_lt_iff₀ (mul_pos (pow_pos hL 2) hI₀)]
    have hmul := mul_lt_mul_of_pos_right hsq_gt (mul_pos hpos hI₀)
    have ht_mul : t * (secondLevel α Ω * I₀) = I₁ :=
      div_mul_cancel₀ I₁ (mul_pos hpos hI₀).ne'
    linarith
  exact not_le_of_gt hlt hbound

/-! ### Part 2: Translation invariance (`Ω = Metric.ball c R`) -/

private def shiftIso (c : Plane) : Plane ≃ᵢ Plane where
  toEquiv := Equiv.addRight c
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y => by
    simp [dist_eq_norm]

private lemma shiftIso_apply (c x : Plane) : shiftIso c x = x + c := rfl

private lemma shiftIso_symm_apply (c x : Plane) : (shiftIso c).symm x = x - c := by
  rw [sub_eq_add_neg]
  rfl

private lemma ball_eq_shiftIso_image (c : Plane) (R : ℝ) :
    Metric.ball c R = (shiftIso c) '' Metric.ball (0 : Plane) R := by
  ext y
  constructor
  · intro hy
    refine ⟨y - c, ?_, by simp [shiftIso_apply]⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  · rintro ⟨x, hx, rfl⟩
    simpa [Metric.mem_ball, dist_eq_norm, shiftIso_apply] using hx

private def shiftFun (c : Plane) : (Plane → ℝ) ≃ₗ[ℝ] (Plane → ℝ) where
  toFun u x := u (x - c)
  invFun v x := v (x + c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by ext x; simp
  right_inv v := by ext x; simp

private lemma exterior_shiftIso_image (c : Plane) (Ω : Set Plane) :
    exterior ((shiftIso c) '' Ω) = (shiftIso c) '' exterior Ω := by
  have hcl : closure ((shiftIso c) '' Ω) = (shiftIso c) '' closure Ω :=
    ((shiftIso c).toHomeomorph.image_closure Ω).symm
  unfold exterior
  rw [hcl, Set.image_compl_eq (shiftIso c).bijective]

private lemma frontier_shiftIso_image (c : Plane) (Ω : Set Plane) :
    frontier ((shiftIso c) '' Ω) = (shiftIso c) '' frontier Ω := by
  have hcl : closure ((shiftIso c) '' Ω) = (shiftIso c) '' closure Ω :=
    ((shiftIso c).toHomeomorph.image_closure Ω).symm
  have hint : interior ((shiftIso c) '' Ω) = (shiftIso c) '' interior Ω :=
    ((shiftIso c).toHomeomorph.image_interior Ω).symm
  unfold frontier
  rw [hcl, hint, Set.image_sdiff (shiftIso c).injective]

private lemma fderiv_shiftFun {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (c x : Plane) :
    fderiv ℝ (shiftFun c u) (x + c) = fderiv ℝ u x := by
  have h1 : HasFDerivAt (fun y : Plane => y - c) (ContinuousLinearMap.id ℝ Plane) (x + c) :=
    (hasFDerivAt_id (x + c)).sub_const c
  have h2 : HasFDerivAt u (fderiv ℝ u x) ((fun y : Plane => y - c) (x + c)) := by
    dsimp only
    rw [add_sub_cancel_right]
    exact (hu.differentiable (by simp) x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Plane => u (y - c))
      ((fderiv ℝ u x).comp (ContinuousLinearMap.id ℝ Plane)) (x + c) :=
    h2.comp (x + c) h1
  change HasFDerivAt (shiftFun c u) _ (x + c) at hcomp
  rw [hcomp.fderiv]
  ext v
  simp

private lemma robinQuotient_shift (α : ℝ) (Ω : Set Plane) (c : Plane)
    {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    robinQuotient α ((shiftIso c) '' Ω) (shiftFun c u) = robinQuotient α Ω u := by
  have hmp_vol : MeasurePreserving (shiftIso c) volume volume :=
    measurePreserving_add_right volume c
  have hmp_H : MeasurePreserving (shiftIso c) μH[1] μH[1] :=
    (shiftIso c).measurePreserving_hausdorffMeasure 1
  have hemb : MeasurableEmbedding (shiftIso c) :=
    (shiftIso c).toHomeomorph.measurableEmbedding
  unfold robinQuotient
  rw [exterior_shiftIso_image, frontier_shiftIso_image]
  rw [hmp_vol.setIntegral_image_emb hemb (fun y => ‖fderiv ℝ (shiftFun c u) y‖ ^ 2) (exterior Ω)]
  rw [hmp_H.setIntegral_image_emb hemb (fun y => (shiftFun c u y) ^ 2) (frontier Ω)]
  rw [hmp_vol.setIntegral_image_emb hemb (fun y => (shiftFun c u y) ^ 2) (exterior Ω)]
  have h1 : (fun x : Plane => ‖fderiv ℝ (shiftFun c u) (shiftIso c x)‖ ^ 2) =
      fun x : Plane => ‖fderiv ℝ u x‖ ^ 2 := by
    ext x
    rw [shiftIso_apply, fderiv_shiftFun hu c x]
  have h2 : (fun x : Plane => (shiftFun c u (shiftIso c x)) ^ 2) =
      fun x : Plane => (u x) ^ 2 := by
    ext x
    simp [shiftFun, shiftIso_apply]
  rw [h1, h2]

private lemma secondLevel_set_shift_subset (α : ℝ) (Ω : Set Plane) (c : Plane) :
    {a | ∃ W : Submodule ℝ (Plane → ℝ),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
      (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      Function.Injective (fun u : W => (exterior Ω).domRestrict u.val) ∧
      a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = robinQuotient α Ω u.val}} ⊆
    {a | ∃ W : Submodule ℝ (Plane → ℝ),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
      (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      Function.Injective (fun u : W => (exterior ((shiftIso c) '' Ω)).domRestrict u.val) ∧
      a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = robinQuotient α ((shiftIso c) '' Ω) u.val}} := by
  rintro a ⟨W, hfin, hrank, hreg, hinj, rfl⟩
  let W' : Submodule ℝ (Plane → ℝ) := W.map (shiftFun c).toLinearMap
  let eW : W ≃ₗ[ℝ] W' :=
    Submodule.equivMapOfInjective (shiftFun c).toLinearMap (shiftFun c).injective W
  refine ⟨W', Module.Finite.equiv eW, by rw [← eW.finrank_eq, hrank], ?_, ?_, ?_⟩
  · intro v hv
    rcases hv with ⟨u, hu, rfl⟩
    obtain ⟨hsm, hcp⟩ := hreg u hu
    refine ⟨hsm.comp (contDiff_id.sub contDiff_const), ?_⟩
    have hcomp : (shiftFun c).toLinearMap u = u ∘ (shiftIso c).symm.toHomeomorph := by
      ext x
      simp [shiftFun, shiftIso_symm_apply]
    rw [hcomp]
    exact hcp.comp_homeomorph (shiftIso c).symm.toHomeomorph
  · intro v₁ v₂ hv
    rcases v₁.property with ⟨u₁, hu₁, hrep₁⟩
    rcases v₂.property with ⟨u₂, hu₂, hrep₂⟩
    have hu_eq : (⟨u₁, hu₁⟩ : W) = ⟨u₂, hu₂⟩ := by
      apply hinj
      ext ⟨x, hx⟩
      have hx' : shiftIso c x ∈ exterior ((shiftIso c) '' Ω) := by
        rw [exterior_shiftIso_image]
        exact ⟨x, hx, rfl⟩
      have hval := congrFun hv ⟨shiftIso c x, hx'⟩
      change v₁.val (shiftIso c x) = v₂.val (shiftIso c x) at hval
      rw [← hrep₁, ← hrep₂] at hval
      simpa [shiftFun, shiftIso_apply] using hval
    have hu_val : u₁ = u₂ := congrArg Subtype.val hu_eq
    apply Subtype.ext
    rw [← hrep₁, ← hrep₂, hu_val]
  · congr 1
    ext b
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu_ne, rfl⟩
      refine ⟨eW u, ?_, ?_⟩
      · intro hzero
        exact hu_ne (eW.injective (by simpa using hzero))
      · exact (robinQuotient_shift α Ω c (hreg u.val u.property).1).symm
    · rintro ⟨v, hv_ne, rfl⟩
      refine ⟨eW.symm v, ?_, ?_⟩
      · intro hzero
        exact hv_ne (eW.symm.injective (by simpa using hzero))
      · have heq : v.val = shiftFun c (eW.symm v).val := by
          have h := congrArg Subtype.val (eW.apply_symm_apply v)
          exact h.symm
        rw [heq]
        exact robinQuotient_shift α Ω c (hreg (eW.symm v).val (eW.symm v).property).1

private lemma secondLevel_shiftIso_image (α : ℝ) (Ω : Set Plane) (c : Plane) :
    secondLevel α ((shiftIso c) '' Ω) = secondLevel α Ω := by
  unfold secondLevel
  congr 1
  apply Set.Subset.antisymm _ (secondLevel_set_shift_subset α Ω c)
  have hback : (shiftIso (-c)) '' ((shiftIso c) '' Ω) = Ω := by
    ext x
    simp [shiftIso_apply]
  have hsub := secondLevel_set_shift_subset α ((shiftIso c) '' Ω) (-c)
  rwa [hback] at hsub

lemma h1_proof : OMA.R_arxiv_2610_34320_R1.H1 := by
  intro Ω hΩ α R _ hcase
  rcases hcase with hα | ⟨c, rfl⟩
  · rw [secondLevel_eq_zero_of_nonneg hα hΩ.2.2.1,
      secondLevel_eq_zero_of_nonneg hα Metric.isBounded_ball]
  · rw [ball_eq_shiftIso_image c R, secondLevel_shiftIso_image]

end OMA.P_arxiv_2610_34320_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_34320_R1.H1 :=
  OMA.P_arxiv_2610_34320_R1_H1.h1_proof
