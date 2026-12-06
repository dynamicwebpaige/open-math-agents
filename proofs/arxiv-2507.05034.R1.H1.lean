-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2507_05034_R1

open MeasureTheory OMA.S_arxiv_2507_05034
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace OMA.Proof_arxiv_2507_05034_R1_H1

noncomputable section

/-! ### Section 1: 1D and 2D Sobolev weight integrability -/

private lemma integrable_one_add_sq_rpow_real {r : ℝ} (hr : 1 < r) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(r / 2))) volume := by
  let f : ℝ → ℝ := fun x => (1 + x ^ 2) ^ (-(r / 2))
  have hf_cont : Continuous f :=
    Continuous.rpow (continuous_const.add (continuous_pow 2)) continuous_const
      (fun x => Or.inl (by positivity))
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x => Real.rpow_nonneg (by positivity) _
  have hIoi : IntegrableOn f (Set.Ioi (1 : ℝ)) volume := by
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-r)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hpow.mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
    calc (1 + x ^ 2) ^ (-(r / 2))
        ≤ (x ^ 2) ^ (-(r / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
      _ = x ^ ((2 : ℝ) * -(r / 2)) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
          norm_num
      _ = x ^ (-r) := by congr 1; ring
  have hIio : IntegrableOn f (Set.Iio (-1 : ℝ)) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    have hcomp : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Set.Ioi (1 : ℝ)) volume :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
    rw [hpre] at hcomp
    have hfeq : f ∘ Neg.neg = f := by
      ext x
      simp [f]
    rwa [hfeq] at hcomp
  have hIcc : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume :=
    hf_cont.continuousOn.integrableOn_Icc
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

private lemma integrable_weight_plane {r : ℝ} (hr : 1 < r) :
    Integrable (fun ξ : Plane => (1 + ‖ξ‖ ^ 2) ^ (-r)) volume := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let g : ℝ × ℝ → ℝ := fun p => (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-r)
  have hg_cont : Continuous g :=
    Continuous.rpow
      ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
      continuous_const
      (fun p => Or.inl (by positivity))
  have hg : Integrable g volume := by
    have h1 := integrable_one_add_sq_rpow_real hr
    have hprod : Integrable
        (fun p : ℝ × ℝ => (1 + p.1 ^ 2) ^ (-(r / 2)) * (1 + p.2 ^ 2) ^ (-(r / 2))) volume :=
      h1.mul_prod h1
    refine hprod.mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards with p
    have hg_nn : 0 ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-r) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
    have hbase : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 * p.2)]
    calc (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-r)
        = ((1 + p.1 ^ 2 + p.2 ^ 2) ^ (2 : ℕ)) ^ (-(r / 2)) := by
          rw [← Real.rpow_natCast (1 + p.1 ^ 2 + p.2 ^ 2) 2, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
      _ ≤ ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ^ (-(r / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
      _ = (1 + p.1 ^ 2) ^ (-(r / 2)) * (1 + p.2 ^ 2) ^ (-(r / 2)) :=
          Real.mul_rpow (by positivity) (by positivity)
  have hcomp : Integrable (g ∘ e) volume :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hg
  have heq : (fun ξ : Plane => (1 + ‖ξ‖ ^ 2) ^ (-r)) = g ∘ e := by
    ext ξ
    simp only [Function.comp_apply, g, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.toLp_symm_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_assoc]
  rwa [heq]

/-! ### Section 2: Integrability of the Fourier transform via AM-GM -/

private lemma integrable_fourier_of_sobolev {β : ℝ} (hβ : 3 < β) {w : Plane → ℝ}
    (hw : Integrable w volume)
    (hsob : Integrable (fun ξ : Plane =>
      (1 + ‖ξ‖ ^ 2) ^ (β - 2) * ‖𝓕 (fun x : Plane => (w x : ℂ)) ξ‖ ^ 2) volume) :
    Integrable (𝓕 (fun x : Plane => (w x : ℂ))) volume := by
  let wC : Plane → ℂ := fun x => (w x : ℂ)
  have hwC : Integrable wC volume := Complex.ofRealCLM.integrable_comp hw
  have hcont : Continuous (𝓕 wC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hwC
  have hweight : Integrable (fun ξ : Plane => (1 + ‖ξ‖ ^ 2) ^ (-(β - 2))) volume :=
    integrable_weight_plane (by linarith)
  have hrhs : Integrable (fun ξ : Plane =>
      (1 / 2 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (β - 2) * ‖𝓕 wC ξ‖ ^ 2 +
        (1 + ‖ξ‖ ^ 2) ^ (-(β - 2)))) volume :=
    (hsob.add hweight).const_mul (1 / 2)
  refine hrhs.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with ξ
  set t : ℝ := 1 + ‖ξ‖ ^ 2
  have ht : 0 < t := by positivity
  set s : ℝ := (β - 2) / 2
  set a : ℝ := t ^ s * ‖𝓕 wC ξ‖
  set b : ℝ := t ^ (-s)
  have hab : a * b = ‖𝓕 wC ξ‖ := by
    calc a * b = (t ^ s * t ^ (-s)) * ‖𝓕 wC ξ‖ := by ring
      _ = t ^ (s + -s) * ‖𝓕 wC ξ‖ := by rw [← Real.rpow_add ht]
      _ = ‖𝓕 wC ξ‖ := by simp
  have ha2 : a ^ 2 = t ^ (β - 2) * ‖𝓕 wC ξ‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ s) 2, ← Real.rpow_mul ht.le]
    congr 2
    push_cast
    simp only [s]
    ring
  have hb2 : b ^ 2 = t ^ (-(β - 2)) := by
    rw [← Real.rpow_natCast (t ^ (-s)) 2, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    simp only [s]
    ring
  nlinarith [sq_nonneg (a - b), hab, ha2, hb2]

/-! ### Section 3: Almost-everywhere Fourier inversion and local continuity -/

private lemma innerL_flip_eq : (innerₗ Plane).flip = innerₗ Plane := by
  ext x y
  exact real_inner_comm x y

private lemma neg_innerL_flip_eq : (-innerₗ Plane).flip = -innerₗ Plane := by
  ext x y
  exact neg_inj.mpr (real_inner_comm x y)

private lemma continuous_fourierInv_of_integrable {f : Plane → ℂ} (hf : Integrable f volume) :
    Continuous (𝓕⁻ f) := by
  have heq : 𝓕⁻ f = fun x => 𝓕 f (-x) := by
    ext x
    exact Real.fourierInv_eq_fourier_neg f x
  rw [heq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp continuous_neg

private lemma fourierInv_fourier_ae_eq {f : Plane → ℂ}
    (hf : Integrable f volume) (h'f : Integrable (𝓕 f) volume) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hcont : Continuous (𝓕⁻ (𝓕 f)) := continuous_fourierInv_of_integrable h'f
  refine ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable hf.locallyIntegrable ?_
  intro ψ hψ_diff hψ_supp
  let φ : SchwartzMap Plane ℂ :=
    (hψ_supp.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hψ_diff)
  have hφ_int : Integrable (φ : Plane → ℂ) volume := φ.integrable
  have hφinv_int : Integrable ((𝓕⁻ φ : SchwartzMap Plane ℂ) : Plane → ℂ) volume := (𝓕⁻ φ).integrable
  have hsmul : ∀ (h : Plane → ℂ) (x : Plane), ψ x • h x = h x • φ x := by
    intro h x
    rw [Complex.real_smul, smul_eq_mul, mul_comm]
    rfl
  calc ∫ x, ψ x • 𝓕⁻ (𝓕 f) x
      = ∫ x, (𝓕⁻ (𝓕 f) x) • (φ x) := by
        congr 1; ext x; exact hsmul _ x
    _ = ∫ ξ, (𝓕 f ξ) • (𝓕⁻ (φ : Plane → ℂ) ξ) := by
        have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := -innerₗ Plane) Real.continuous_fourierChar continuous_inner.neg
          h'f hφ_int
        rw [neg_innerL_flip_eq] at hflip
        exact hflip
    _ = ∫ ξ, (𝓕 f ξ) • ((𝓕⁻ φ : SchwartzMap Plane ℂ) ξ) := by
        congr 1; ext ξ; rw [SchwartzMap.fourierInv_coe]
    _ = ∫ x, (f x) • (𝓕 ((𝓕⁻ φ : SchwartzMap Plane ℂ) : Plane → ℂ) x) := by
        have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner
          hf hφinv_int
        rw [innerL_flip_eq] at hflip
        exact hflip
    _ = ∫ x, (f x) • ((𝓕 (𝓕⁻ φ) : SchwartzMap Plane ℂ) x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        rw [SchwartzMap.fourier_coe]
    _ = ∫ x, (f x) • (φ x) := by
        rw [FourierTransform.fourier_fourierInv_eq φ]
    _ = ∫ x, ψ x • f x := by
        congr 1; ext x; exact (hsmul _ x).symm

private lemma exists_continuous_ae_eq_of_sobolev {β : ℝ} (hβ : 3 < β) {w : Plane → ℝ}
    (hw : Integrable w volume)
    (hsob : Integrable (fun ξ : Plane =>
      (1 + ‖ξ‖ ^ 2) ^ (β - 2) * ‖𝓕 (fun x : Plane => (w x : ℂ)) ξ‖ ^ 2) volume) :
    ∃ g : Plane → ℝ, Continuous g ∧ w =ᵐ[volume] g := by
  let wC : Plane → ℂ := fun x => (w x : ℂ)
  have hwC : Integrable wC volume := Complex.ofRealCLM.integrable_comp hw
  have hFwC : Integrable (𝓕 wC) volume := integrable_fourier_of_sobolev hβ hw hsob
  have hinv : 𝓕⁻ (𝓕 wC) =ᵐ[volume] wC := fourierInv_fourier_ae_eq hwC hFwC
  refine ⟨fun x => (𝓕⁻ (𝓕 wC) x).re,
    Complex.continuous_re.comp (continuous_fourierInv_of_integrable hFwC), ?_⟩
  filter_upwards [hinv] with x hx
  have hre := congrArg Complex.re hx
  simpa [wC] using hre.symm

/-! ### Section 4: Open-cover patching on Ω -/

private lemma eqOn_of_ae_eq_restrict_isOpen {U : Set Plane} (hU : IsOpen U)
    {g₁ g₂ : Plane → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hae : g₁ =ᵐ[volume.restrict U] g₂) :
    Set.EqOn g₁ g₂ U := by
  intro x hx
  by_contra hne
  let S : Set Plane := {y | g₁ y ≠ g₂ y}
  have hS_open : IsOpen S := isOpen_ne_fun hg₁ hg₂
  have hV_open : IsOpen (S ∩ U) := hS_open.inter hU
  have hV_pos : 0 < volume (S ∩ U) := hV_open.measure_pos volume ⟨x, hne, hx⟩
  have hnull : volume.restrict U S = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    exact hae
  rw [Measure.restrict_apply hS_open.measurableSet] at hnull
  exact hV_pos.ne' hnull

end

end OMA.Proof_arxiv_2507_05034_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_05034_R1.H1 := by
  classical
  intro Ω δ β f b u _hconn _hbdd _hsmooth _hδ hβ3 _hβ4 _hf _hsol hSob
  have hloc : ∀ x : Ω, ∃ (U : Set Plane) (g : Plane → ℝ),
      IsOpen U ∧ x.1 ∈ U ∧ U ⊆ Ω ∧ Continuous g ∧ u =ᵐ[volume.restrict U] g := by
    intro x
    rcases hSob x.1 x.2 with ⟨U, hU_open, hxU, hUΩ, w, hw_int, huw, hsob⟩
    rcases OMA.Proof_arxiv_2507_05034_R1_H1.exists_continuous_ae_eq_of_sobolev
      hβ3 hw_int hsob with ⟨g, hg_cont, hwg⟩
    exact ⟨U, g, hU_open, hxU, hUΩ, hg_cont, huw.trans (ae_restrict_of_ae hwg)⟩
  let U : Ω → Set Plane := fun x => (hloc x).choose
  let gLoc : Ω → Plane → ℝ := fun x => (hloc x).choose_spec.choose
  have hU_open : ∀ x : Ω, IsOpen (U x) := fun x => (hloc x).choose_spec.choose_spec.1
  have hx_mem : ∀ x : Ω, x.1 ∈ U x := fun x => (hloc x).choose_spec.choose_spec.2.1
  have hU_sub : ∀ x : Ω, U x ⊆ Ω := fun x => (hloc x).choose_spec.choose_spec.2.2.1
  have hg_cont : ∀ x : Ω, Continuous (gLoc x) := fun x => (hloc x).choose_spec.choose_spec.2.2.2.1
  have hu_ae : ∀ x : Ω, u =ᵐ[volume.restrict (U x)] gLoc x :=
    fun x => (hloc x).choose_spec.choose_spec.2.2.2.2
  have hagree : ∀ x y : Ω, Set.EqOn (gLoc x) (gLoc y) (U x ∩ U y) := by
    intro x y
    refine OMA.Proof_arxiv_2507_05034_R1_H1.eqOn_of_ae_eq_restrict_isOpen
      ((hU_open x).inter (hU_open y)) (hg_cont x) (hg_cont y) ?_
    have h1 : u =ᵐ[volume.restrict (U x ∩ U y)] gLoc x :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hu_ae x)
    have h2 : u =ᵐ[volume.restrict (U x ∩ U y)] gLoc y :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hu_ae y)
    exact h1.symm.trans h2
  let g : Plane → ℝ := fun z => if hz : z ∈ Ω then gLoc ⟨z, hz⟩ z else 0
  have hg_eq : ∀ x : Ω, Set.EqOn g (gLoc x) (U x) := by
    intro x z hzU
    have hzΩ : z ∈ Ω := hU_sub x hzU
    simp only [g, dif_pos hzΩ]
    exact hagree ⟨z, hzΩ⟩ x ⟨hx_mem ⟨z, hzΩ⟩, hzU⟩
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    let x : Ω := ⟨z, hz⟩
    have hnhds : U x ∈ nhds z := (hU_open x).mem_nhds (hx_mem x)
    have hev : g =ᶠ[nhds z] gLoc x :=
      Filter.eventuallyEq_of_mem hnhds (hg_eq x)
    exact ((hg_cont x).continuousAt.congr hev.symm).continuousWithinAt
  · have hcover : (⋃ x : Ω, U x) = Ω := by
      ext z
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx⟩
        exact hU_sub x hx
      · intro hz
        exact ⟨⟨z, hz⟩, hx_mem ⟨z, hz⟩⟩
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    have hΩ_eq : Ω = ⋃ x ∈ T, U x := (hT_eq.trans hcover).symm
    rw [hΩ_eq, Filter.EventuallyEq, MeasureTheory.ae_restrict_biUnion_iff U hT_count]
    intro x _hxT
    have hgx : gLoc x =ᵐ[volume.restrict (U x)] g :=
      (ae_restrict_mem (hU_open x).measurableSet).mono fun z hz => (hg_eq x hz).symm
    exact (hu_ae x).trans hgx
