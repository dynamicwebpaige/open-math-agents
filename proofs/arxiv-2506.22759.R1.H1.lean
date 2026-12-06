import OMAReductions.R_arxiv_2506_22759_R1

-- Credit: @dynamicwebpaige

/-!
Proof of the necessity direction `OMA.R_arxiv_2506_22759_R1.H1` of Conjecture 20 of
arXiv 2506.22759: for `m ≥ 2`, `1 ≤ p < 2m / (m - 1)`, and measurable `A : ℕ → Set (Sph m)`,
`IsLpLogvinenkoSeredaEigen m p A → TGCC m A`.

Method:
1. Rotate any 2-dimensional subspace `W ≤ E m` to the standard plane `span {e₀, e₁}` via a
   linear isometry `U : E m ≃ₗᵢ[ℝ] E m`, preserving `vol m` and geodesic tubes.
2. Construct the highest-weight spherical harmonic (Gaussian beam) `f(x) = (⟨u, x⟩ + I ⟨v, x⟩)^k`
   concentrated along the great circle `S^m ∩ W`.
3. Characterize the geodesic tube `tube m W₀ R` via `cos R < √(x₀² + x₁²)`.
4. Evaluate the sphere integrals of `‖f‖^p`, tail integrals, and tube volumes simultaneously
   using a single Gaussian-cone polar identity via `Measure.measurePreserving_homeomorphUnitSphereProd`
   and Cartesian scaling on `ℝ² × ℝ^(m-1)`.
5. Derive uniform lower bounds on the full integral, uniform polynomial decay bounds on the
   tail integral via binomial expansion, and uniform upper bounds on the tube volume to obtain
   TGCC constants `c > 0` and `ρ > 0` independent of `W` and `k`.
-/

namespace OMA.Proof_arxiv_2506_22759_R1_H1

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Pointwise Topology
open OMA.S_arxiv_2506_22759

/-! ### Section 1: Standard 2-plane, orthonormal extension, and sphere isometries -/

private def i0 (m : ℕ) (hm : 2 ≤ m) : Fin (m + 1) := ⟨0, by omega⟩

private def i1 (m : ℕ) (hm : 2 ≤ m) : Fin (m + 1) := ⟨1, by omega⟩

private lemma i0_val (m : ℕ) (hm : 2 ≤ m) : (i0 m hm).val = 0 := rfl

private lemma i1_val (m : ℕ) (hm : 2 ≤ m) : (i1 m hm).val = 1 := rfl

private lemma i0_ne_i1 (m : ℕ) (hm : 2 ≤ m) : i0 m hm ≠ i1 m hm := by
  intro h
  have hval := congrArg Fin.val h
  rw [i0_val, i1_val] at hval
  omega

private noncomputable def stdPlane (m : ℕ) (hm : 2 ≤ m) : Submodule ℝ (E m) :=
  Submodule.span ℝ
    {EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm),
     EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i1 m hm)}

private noncomputable def r0 (m : ℕ) (hm : 2 ≤ m) (x : E m) : ℝ :=
  Real.sqrt ((x (i0 m hm)) ^ 2 + (x (i1 m hm)) ^ 2)

private lemma r0_nonneg (m : ℕ) (hm : 2 ≤ m) (x : E m) : 0 ≤ r0 m hm x :=
  Real.sqrt_nonneg _

private lemma r0_sq (m : ℕ) (hm : 2 ≤ m) (x : E m) :
    (r0 m hm x) ^ 2 = (x (i0 m hm)) ^ 2 + (x (i1 m hm)) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma r0_smul_nonneg (m : ℕ) (hm : 2 ≤ m) {c : ℝ} (hc : 0 ≤ c) (x : E m) :
    r0 m hm (c • x) = c * r0 m hm x := by
  rw [r0, r0]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

private lemma r0_le_norm (m : ℕ) (hm : 2 ≤ m) (x : E m) : r0 m hm x ≤ ‖x‖ := by
  rw [r0]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg x, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hsub : ({i0 m hm, i1 m hm} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg ‖x i‖)
  rw [Finset.sum_pair (i0_ne_i1 m hm)] at hsum
  simpa [Real.norm_eq_abs, sq_abs] using hsum

private lemma r0_le_one_of_sph (m : ℕ) (hm : 2 ≤ m) (x : Sph m) : r0 m hm (x : E m) ≤ 1 := by
  have hx : ‖(x : E m)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  simpa [hx] using r0_le_norm m hm (x : E m)

private lemma continuous_r0 (m : ℕ) (hm : 2 ≤ m) : Continuous (r0 m hm) := by
  unfold r0
  fun_prop

private lemma basisFun_apply_coord {n : ℕ} (j i : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℝ j) i = if i = j then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply 2 ℝ j (1 : ℝ) i

private lemma mem_stdPlane_iff (m : ℕ) (hm : 2 ≤ m) (y : E m) :
    y ∈ stdPlane m hm ↔ ∀ i : Fin (m + 1), i ≠ i0 m hm → i ≠ i1 m hm → y i = 0 := by
  constructor
  · intro hy
    rw [stdPlane, Submodule.mem_span_pair] at hy
    obtain ⟨a, b, rfl⟩ := hy
    intro i hi0 hi1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisFun_apply_coord,
      if_neg hi0, if_neg hi1, mul_zero, add_zero]
  · intro hy
    rw [stdPlane, Submodule.mem_span_pair]
    refine ⟨y (i0 m hm), y (i1 m hm), ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisFun_apply_coord]
    by_cases h0 : i = i0 m hm
    · subst h0
      simp [i0_ne_i1 m hm]
    · by_cases h1 : i = i1 m hm
      · subst h1
        simp [(i0_ne_i1 m hm).symm]
      · simp [h0, h1, hy i h0 h1]

private lemma exists_isometry_stdPlane (m : ℕ) (hm : 2 ≤ m)
    (W : Submodule ℝ (E m)) (hW : Module.finrank ℝ W = 2) :
    ∃ U : E m ≃ₗᵢ[ℝ] E m, ∀ y : E m, y ∈ stdPlane m hm ↔ U y ∈ W := by
  let bW : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let u : E m := (bW 0 : E m)
  let v : E m := (bW 1 : E m)
  have hu_norm : ‖u‖ = 1 := bW.orthonormal.1 0
  have hv_norm : ‖v‖ = 1 := bW.orthonormal.1 1
  have huv_inner : inner ℝ u v = 0 := bW.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  let w : Fin (m + 1) → E m := fun i =>
    if i = i0 m hm then u else if i = i1 m hm then v else 0
  let s : Set (Fin (m + 1)) := {i0 m hm, i1 m hm}
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp only [Set.domRestrict_apply, w, ↓reduceIte, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    · have hne : (⟨i0 m hm, by simp [s]⟩ : s) ≠ ⟨i1 m hm, by simp [s]⟩ := fun h =>
        i0_ne_i1 m hm (congrArg Subtype.val h)
      simp only [Set.domRestrict_apply, w, ↓reduceIte, if_neg (i0_ne_i1 m hm).symm,
        if_neg hne, huv_inner]
    · have hne : (⟨i1 m hm, by simp [s]⟩ : s) ≠ ⟨i0 m hm, by simp [s]⟩ := fun h =>
        (i0_ne_i1 m hm).symm (congrArg Subtype.val h)
      simp only [Set.domRestrict_apply, w, ↓reduceIte, if_neg (i0_ne_i1 m hm).symm, if_neg hne]
      rw [real_inner_comm, huv_inner]
    · simp only [Set.domRestrict_apply, w, ↓reduceIte, if_neg (i0_ne_i1 m hm).symm,
        real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have hcard : Module.finrank ℝ (E m) = Fintype.card (Fin (m + 1)) := by
    simp
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b (i0 m hm) = u := by
    simpa [w] using hb (i0 m hm) (by simp [s])
  have hb1 : b (i1 m hm) = v := by
    simpa [w, (i0_ne_i1 m hm).symm] using hb (i1 m hm) (by simp [s])
  let U : E m ≃ₗᵢ[ℝ] E m := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).equiv b (Equiv.refl _)
  have hU_basis : ∀ j : Fin (m + 1), U (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j) = b j := by
    intro j
    simp [U, OrthonormalBasis.equiv_apply, EuclideanSpace.basisFun_repr]
  have hU0 : U (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm)) = u :=
    (hU_basis (i0 m hm)).trans hb0
  have hU1 : U (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i1 m hm)) = v :=
    (hU_basis (i1 m hm)).trans hb1
  refine ⟨U, fun y => ?_⟩
  have hspanW : Submodule.span ℝ {u, v} = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact (bW 0).2
      · exact (bW 1).2
    · intro z hz
      have hrepr := bW.sum_repr ⟨z, hz⟩
      have hz_eq : z = bW.repr ⟨z, hz⟩ 0 • u + bW.repr ⟨z, hz⟩ 1 • v := by
        have := congrArg Subtype.val hrepr
        simpa [Fin.sum_univ_two, u, v] using this.symm
      rw [hz_eq, Submodule.mem_span_pair]
      exact ⟨bW.repr ⟨z, hz⟩ 0, bW.repr ⟨z, hz⟩ 1, rfl⟩
  constructor
  · intro hy
    rw [stdPlane, Submodule.mem_span_pair] at hy
    obtain ⟨a, c, rfl⟩ := hy
    rw [← hspanW, Submodule.mem_span_pair]
    refine ⟨a, c, ?_⟩
    rw [map_add, map_smul, map_smul, hU0, hU1]
  · intro hUy
    rw [← hspanW, Submodule.mem_span_pair] at hUy
    obtain ⟨a, c, hEq⟩ := hUy
    have hy : y = a • EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm) +
        c • EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i1 m hm) := by
      apply U.injective
      rw [map_add, map_smul, map_smul, hU0, hU1, hEq]
    rw [hy, stdPlane, Submodule.mem_span_pair]
    exact ⟨a, c, rfl⟩

private noncomputable def sphereHomeo {m : ℕ} (U : E m ≃ₗᵢ[ℝ] E m) : Sph m ≃ₜ Sph m where
  toFun x := ⟨U x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩
  invFun x := ⟨U.symm x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma sphereHomeo_coe {m : ℕ} (U : E m ≃ₗᵢ[ℝ] E m) (x : Sph m) :
    (sphereHomeo U x : E m) = U x := rfl

private lemma measurePreserving_sphereHomeo {m : ℕ} (U : E m ≃ₗᵢ[ℝ] E m) :
    MeasurePreserving (sphereHomeo U) (vol m) (vol m) := by
  refine ⟨(sphereHomeo U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereHomeo U).continuous.measurable hs]
  rw [vol, Measure.toSphere_apply' _ ((sphereHomeo U).continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((Subtype.val : Sph m → E m) '' (sphereHomeo U ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : Sph m → E m) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨t, ht, U y.1, ⟨sphereHomeo U y, hy, rfl⟩, ?_⟩
      simp [map_smul]
    · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hEq⟩
      refine ⟨t, ht, U.symm z.1, ⟨(sphereHomeo U).symm z, ?_, rfl⟩, ?_⟩
      · simpa [sphereHomeo] using hz
      · apply U.injective
        simp [map_smul, hEq]
  rw [hpre]
  exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding _

private lemma angle_linearIsometryEquiv {m : ℕ} (U : E m ≃ₗᵢ[ℝ] E m) (x y : E m) :
    InnerProductGeometry.angle (U x) (U y) = InnerProductGeometry.angle x y := by
  simp [InnerProductGeometry.angle]

private lemma preimage_tube_sphereHomeo (m : ℕ) (hm : 2 ≤ m)
    (W : Submodule ℝ (E m)) (U : E m ≃ₗᵢ[ℝ] E m)
    (hUW : ∀ y : E m, y ∈ stdPlane m hm ↔ U y ∈ W) (R : ℝ) :
    sphereHomeo U ⁻¹' tube m W R = tube m (stdPlane m hm) R := by
  ext x
  simp only [Set.mem_preimage, tube, Set.mem_ofPred_eq, sphereHomeo_coe]
  constructor
  · rintro ⟨y, hyW, hang⟩
    refine ⟨(sphereHomeo U).symm y, (hUW _).mpr (by simpa [sphereHomeo] using hyW), ?_⟩
    have hU : U ((sphereHomeo U).symm y : E m) = y := by simp [sphereHomeo]
    rwa [← angle_linearIsometryEquiv U, hU]
  · rintro ⟨y, hy0, hang⟩
    refine ⟨sphereHomeo U y, (hUW _).mp hy0, ?_⟩
    simpa [sphereHomeo_coe, angle_linearIsometryEquiv] using hang

/-! ### Section 2: Highest-weight spherical harmonic (Gaussian beam) -/

private noncomputable def beamLinear (m : ℕ) (u v : E m) : MvPolynomial (Fin (m + 1)) ℂ :=
  ∑ i : Fin (m + 1), MvPolynomial.C ((u i : ℂ) + Complex.I * (v i : ℂ)) * MvPolynomial.X i

private noncomputable def beamPoly (m k : ℕ) (u v : E m) : MvPolynomial (Fin (m + 1)) ℂ :=
  (beamLinear m u v) ^ k

private noncomputable def beamFn (m k : ℕ) (u v : E m) (x : Sph m) : ℂ :=
  (((inner ℝ u (x : E m) : ℝ) : ℂ) + Complex.I * ((inner ℝ v (x : E m) : ℝ) : ℂ)) ^ k

private noncomputable def beamFn0 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (x : Sph m) : ℂ :=
  ((((x : E m) (i0 m hm) : ℝ) : ℂ) + Complex.I * (((x : E m) (i1 m hm) : ℝ) : ℂ)) ^ k

private lemma beamPoly_isHomogeneous (m k : ℕ) (u v : E m) :
    (beamPoly m k u v).IsHomogeneous k := by
  have hlin : (beamLinear m u v).IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    exact MvPolynomial.isHomogeneous_C_mul_X _ i
  simpa [beamPoly] using hlin.pow k

private lemma pderiv_beamLinear (m : ℕ) (u v : E m) (i : Fin (m + 1)) :
    MvPolynomial.pderiv i (beamLinear m u v) =
      MvPolynomial.C ((u i : ℂ) + Complex.I * (v i : ℂ)) := by
  simp only [beamLinear, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma beamPoly_harmonic (m k : ℕ) (u v : E m)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    polyLaplacian m (beamPoly m k u v) = 0 := by
  let L := beamLinear m u v
  let c : Fin (m + 1) → ℂ := fun i => (u i : ℂ) + Complex.I * (v i : ℂ)
  have hp1 : ∀ i : Fin (m + 1),
      MvPolynomial.pderiv i (L ^ k) =
        MvPolynomial.C ((k : ℂ) * c i) * L ^ (k - 1) := by
    intro i
    rw [MvPolynomial.pderiv_pow, pderiv_beamLinear]
    simp only [map_mul, map_natCast, c]
    ring
  have hp2 : ∀ i : Fin (m + 1),
      MvPolynomial.pderiv i (MvPolynomial.pderiv i (L ^ k)) =
        MvPolynomial.C ((k : ℂ) * ((k - 1 : ℕ) : ℂ)) * L ^ (k - 1 - 1) *
          MvPolynomial.C (c i ^ 2) := by
    intro i
    rw [hp1 i, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, pderiv_beamLinear]
    simp only [map_mul, map_natCast, map_pow, c]
    ring
  have hsum_c : ∑ i : Fin (m + 1), c i ^ 2 = 0 := by
    have hsu : ∑ i : Fin (m + 1), (u i) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsv : ∑ i : Fin (m + 1), (v i) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsuv : ∑ i : Fin (m + 1), u i * v i = 0 := by
      rw [PiLp.inner_apply] at huv
      simpa [mul_comm] using huv
    have h2 : ∑ i : Fin (m + 1), 2 * (u i * v i) = 0 := by
      rw [← Finset.mul_sum, hsuv, mul_zero]
    have hterm : ∀ i : Fin (m + 1),
        c i ^ 2 = (((u i) ^ 2 - (v i) ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * (u i * v i) : ℝ) : ℂ) := by
      intro i
      simp only [c, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      linear_combination (v i : ℂ) ^ 2 * Complex.I_sq
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      Finset.sum_sub_distrib, hsu, hsv, h2]
    simp
  rw [polyLaplacian, beamPoly]
  change ∑ i : Fin (m + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i (L ^ k)) = 0
  simp_rw [hp2]
  rw [← Finset.mul_sum, ← map_sum, hsum_c, map_zero, mul_zero]

private lemma beamFn_isEigenfunction (m k : ℕ) (u v : E m)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    IsEigenfunction m k (beamFn m k u v) := by
  refine ⟨beamPoly m k u v, beamPoly_isHomogeneous m k u v, beamPoly_harmonic m k u v hu hv huv,
    fun x => ?_⟩
  simp only [beamFn, beamPoly, beamLinear, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  congr 1
  have hu_in : inner ℝ u (x : E m) = ∑ i : Fin (m + 1), u i * (x : E m) i := by
    rw [PiLp.inner_apply]
    simp [mul_comm]
  have hv_in : inner ℝ v (x : E m) = ∑ i : Fin (m + 1), v i * (x : E m) i := by
    rw [PiLp.inner_apply]
    simp [mul_comm]
  rw [hu_in, hv_in, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma beamFn_comp_sphereHomeo (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (U : E m ≃ₗᵢ[ℝ] E m)
    (z : Sph m) :
    beamFn m k (U (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm)))
      (U (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i1 m hm))) (sphereHomeo U z) =
    beamFn0 m hm k z := by
  simp only [beamFn, beamFn0, sphereHomeo_coe, U.inner_map_map, EuclideanSpace.basisFun_inner]

private lemma norm_beamFn0 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (x : Sph m) :
    ‖beamFn0 m hm k x‖ = (r0 m hm (x : E m)) ^ k := by
  rw [beamFn0, norm_pow]
  congr 1
  rw [Complex.norm_def, r0]
  congr 1
  rw [Complex.normSq_apply]
  simp [sq]

private lemma norm_beamFn0_rpow (m : ℕ) (hm : 2 ≤ m) (p : ℝ) (k : ℕ) (x : Sph m) :
    ‖beamFn0 m hm k x‖ ^ p = (r0 m hm (x : E m)) ^ (p * (k : ℝ)) := by
  rw [norm_beamFn0, ← Real.rpow_natCast, ← Real.rpow_mul (r0_nonneg m hm _), mul_comm]

private lemma norm_beamFn0_le_one (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (x : Sph m) :
    ‖beamFn0 m hm k x‖ ≤ 1 := by
  rw [norm_beamFn0]
  exact pow_le_one₀ (r0_nonneg m hm _) (r0_le_one_of_sph m hm x)

private lemma continuous_beamFn0 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    Continuous (beamFn0 m hm k) := by
  unfold beamFn0
  fun_prop

/-! ### Section 3: Exact geodesic characterization of tubes -/

private lemma tube_stdPlane_eq_univ (m : ℕ) (hm : 2 ≤ m) {R : ℝ} (hR : Real.pi / 2 < R) :
    tube m (stdPlane m hm) R = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, tube, Set.mem_ofPred_eq]
  let e0 : E m := EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm)
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 (i0 m hm)
  have he0_mem : e0 ∈ stdPlane m hm :=
    Submodule.subset_span (by simp [e0])
  have hx_norm : ‖(x : E m)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  by_cases hsign : 0 ≤ inner ℝ (x : E m) e0
  · refine ⟨⟨e0, mem_sphere_zero_iff_norm.mpr he0_norm⟩, he0_mem, ?_⟩
    have hcos : Real.cos (InnerProductGeometry.angle (x : E m) e0) = inner ℝ (x : E m) e0 := by
      rw [InnerProductGeometry.cos_angle, hx_norm, he0_norm, mul_one, div_one]
    have hle : InnerProductGeometry.angle (x : E m) e0 ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hgt
      rw [Real.cos_pi_div_two, hcos] at hlt
      linarith
    linarith
  · push Not at hsign
    refine ⟨⟨-e0, mem_sphere_zero_iff_norm.mpr (by simpa using he0_norm)⟩,
      Submodule.neg_mem _ he0_mem, ?_⟩
    have hcos : Real.cos (InnerProductGeometry.angle (x : E m) (-e0)) = -inner ℝ (x : E m) e0 := by
      rw [InnerProductGeometry.cos_angle, hx_norm, norm_neg, he0_norm, mul_one, div_one,
        inner_neg_right]
    have hle : InnerProductGeometry.angle (x : E m) (-e0) ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hgt
      rw [Real.cos_pi_div_two, hcos] at hlt
      linarith
    linarith

private lemma mem_tube_stdPlane_iff (m : ℕ) (hm : 2 ≤ m) {R : ℝ}
    (hR0 : 0 < R) (hRpi : R ≤ Real.pi / 2) (x : Sph m) :
    x ∈ tube m (stdPlane m hm) R ↔ Real.cos R < r0 m hm (x : E m) := by
  have hx_norm : ‖(x : E m)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hR_mem : R ∈ Set.Icc 0 Real.pi := ⟨hR0.le, by linarith [Real.pi_pos]⟩
  constructor
  · rintro ⟨y, hyW, hang⟩
    have hy_norm : ‖(y : E m)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have hcos_lt : Real.cos R < Real.cos (InnerProductGeometry.angle (x : E m) (y : E m)) :=
      Real.strictAntiOn_cos
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hR_mem hang
    rw [InnerProductGeometry.cos_angle, hx_norm, hy_norm, mul_one, div_one] at hcos_lt
    have hy0 := (mem_stdPlane_iff m hm (y : E m)).mp hyW
    have hinner : inner ℝ (x : E m) (y : E m) =
        (x : E m) (i0 m hm) * (y : E m) (i0 m hm) +
        (x : E m) (i1 m hm) * (y : E m) (i1 m hm) := by
      rw [PiLp.inner_apply]
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          i ∉ ({i0 m hm, i1 m hm} : Finset (Fin (m + 1))) →
          inner ℝ ((x : E m) i) ((y : E m) i) = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hy0 i hi.1 hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) hsub, Finset.sum_pair (i0_ne_i1 m hm)]
      simp [mul_comm]
    have hy_sq : ((y : E m) (i0 m hm)) ^ 2 + ((y : E m) (i1 m hm)) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (y : E m)
      rw [hy_norm, one_pow] at h
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          i ∉ ({i0 m hm, i1 m hm} : Finset (Fin (m + 1))) →
          ‖(y : E m) i‖ ^ 2 = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hy0 i hi.1 hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) hsub, Finset.sum_pair (i0_ne_i1 m hm)] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hcs : inner ℝ (x : E m) (y : E m) ≤ r0 m hm (x : E m) := by
      rw [hinner, r0]
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : 0 ≤ ((x : E m) (i0 m hm) * (y : E m) (i1 m hm) -
          (x : E m) (i1 m hm) * (y : E m) (i0 m hm)) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  · intro hlt
    have hcos_nonneg : 0 ≤ Real.cos R :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hRpi⟩
    have hr_pos : 0 < r0 m hm (x : E m) := lt_of_le_of_lt hcos_nonneg hlt
    let r := r0 m hm (x : E m)
    let e0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm)
    let e1 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i1 m hm)
    let y : E m := ((x : E m) (i0 m hm) / r) • e0 + ((x : E m) (i1 m hm) / r) • e1
    have hyW : y ∈ stdPlane m hm := by
      rw [stdPlane, Submodule.mem_span_pair]
      exact ⟨(x : E m) (i0 m hm) / r, (x : E m) (i1 m hm) / r, rfl⟩
    have hy_coord : ∀ i : Fin (m + 1),
        y i = (if i = i0 m hm then (x : E m) (i0 m hm) / r else 0) +
              (if i = i1 m hm then (x : E m) (i1 m hm) / r else 0) := by
      intro i
      simp only [y, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisFun_apply_coord]
      by_cases h0 : i = i0 m hm
      · simp [h0, i0_ne_i1 m hm]
      · by_cases h1 : i = i1 m hm
        · simp [h1]
        · simp [h0, h1]
    have hy_norm : ‖y‖ = 1 := by
      have hsq : ‖y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
            i ∉ ({i0 m hm, i1 m hm} : Finset (Fin (m + 1))) → ‖y i‖ ^ 2 = 0 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hy_coord i, hi.1, hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ _) hsub, Finset.sum_pair (i0_ne_i1 m hm)]
        simp only [hy_coord, ↓reduceIte, i0_ne_i1 m hm, (i0_ne_i1 m hm).symm, add_zero, zero_add,
          Real.norm_eq_abs, sq_abs, div_pow]
        have hr2 : r ^ 2 = (x : E m) (i0 m hm) ^ 2 + (x : E m) (i1 m hm) ^ 2 := r0_sq m hm (x : E m)
        rw [← add_div, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
      nlinarith [norm_nonneg y]
    have hinner : inner ℝ (x : E m) y = r := by
      simp only [y, inner_add_right, inner_smul_right, e0, e1, EuclideanSpace.inner_basisFun_real]
      have hr2 : r ^ 2 = (x : E m) (i0 m hm) ^ 2 + (x : E m) (i1 m hm) ^ 2 := r0_sq m hm (x : E m)
      have hcalc : (x : E m) (i0 m hm) / r * (x : E m) (i0 m hm) +
          (x : E m) (i1 m hm) / r * (x : E m) (i1 m hm) =
          ((x : E m) (i0 m hm) ^ 2 + (x : E m) (i1 m hm) ^ 2) / r := by ring
      rw [hcalc, ← hr2, sq, mul_div_cancel_right₀ r hr_pos.ne']
    refine ⟨⟨y, mem_sphere_zero_iff_norm.mpr hy_norm⟩, hyW, ?_⟩
    have hcos : Real.cos (InnerProductGeometry.angle (x : E m) y) = r := by
      rw [InnerProductGeometry.cos_angle, hx_norm, hy_norm, mul_one, div_one, hinner]
    by_contra hge
    push Not at hge
    have hle : Real.cos (InnerProductGeometry.angle (x : E m) y) ≤ Real.cos R :=
      Real.strictAntiOn_cos.antitoneOn hR_mem
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hge
    rw [hcos] at hle
    linarith

private lemma measurableSet_tube_stdPlane (m : ℕ) (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R) :
    MeasurableSet (tube m (stdPlane m hm) R) := by
  by_cases hpi : Real.pi / 2 < R
  · rw [tube_stdPlane_eq_univ m hm hpi]
    exact MeasurableSet.univ
  · push Not at hpi
    have heq : tube m (stdPlane m hm) R =
        {x : Sph m | Real.cos R < r0 m hm (x : E m)} := by
      ext x
      exact mem_tube_stdPlane_iff m hm hR hpi x
    rw [heq]
    exact (isOpen_lt continuous_const ((continuous_r0 m hm).comp continuous_subtype_val)).measurableSet

private lemma lintegral_tail_eq_zero_of_ge_pi_div_two (m : ℕ) (hm : 2 ≤ m)
    {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : Real.pi / 2 ≤ R) :
    ∫⁻ x in (tube m (stdPlane m hm) R)ᶜ, ENNReal.ofReal (‖beamFn0 m hm k x‖ ^ p) ∂(vol m) = 0 := by
  have hmeas : Measurable fun x : Sph m => ENNReal.ofReal (‖beamFn0 m hm k x‖ ^ p) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_beamFn0 m hm k).norm.rpow_const (fun _ => Or.inr hp.le))).measurable
  rw [lintegral_eq_zero_iff hmeas]
  filter_upwards [ae_restrict_mem (measurableSet_tube_stdPlane m hm (by linarith [Real.pi_pos])).compl]
    with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
  rcases eq_or_lt_of_le hR with rfl | hlt
  · rw [Set.mem_compl_iff, mem_tube_stdPlane_iff m hm (by positivity) le_rfl,
      Real.cos_pi_div_two, not_lt] at hx
    have hr0 : r0 m hm (x : E m) = 0 := le_antisymm hx (r0_nonneg m hm _)
    rw [norm_beamFn0, hr0, zero_pow (by omega), Real.zero_rpow hp.ne']
  · rw [tube_stdPlane_eq_univ m hm hlt, Set.compl_univ] at hx
    exact False.elim hx

/-! ### Section 4: Splitting `E m ≃ᵐ U₂ × V_d` and Exact Gaussian-Cone Polar Identities -/

private abbrev U2 := EuclideanSpace ℝ (Fin 2)

private abbrev Vd (m : ℕ) := EuclideanSpace ℝ (Fin (m - 1))

private def splitIdx (m : ℕ) (hm : 2 ≤ m) : Fin (m + 1) ≃ Fin 2 ⊕ Fin (m - 1) :=
  (finCongr (by omega : m + 1 = 2 + (m - 1))).trans finSumFinEquiv.symm

private lemma splitIdx_symm_inl_zero (m : ℕ) (hm : 2 ≤ m) :
    (splitIdx m hm).symm (Sum.inl 0) = i0 m hm := by
  apply Fin.ext
  simp [splitIdx, i0]

private lemma splitIdx_symm_inl_one (m : ℕ) (hm : 2 ≤ m) :
    (splitIdx m hm).symm (Sum.inl 1) = i1 m hm := by
  apply Fin.ext
  simp [splitIdx, i1]

private noncomputable def splitIso (m : ℕ) (hm : 2 ≤ m) :
    E m ≃ₗᵢ[ℝ] WithLp 2 (U2 × Vd m) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (splitIdx m hm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin (m - 1) => ℝ))

private noncomputable def splitMeas (m : ℕ) (hm : 2 ≤ m) : E m ≃ᵐ U2 × Vd m :=
  (splitIso m hm).toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (U2 × Vd m)).symm

private lemma measurePreserving_splitMeas (m : ℕ) (hm : 2 ≤ m) :
    MeasurePreserving (splitMeas m hm) volume (volume.prod volume) :=
  (splitIso m hm).measurePreserving.trans
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod U2 (Vd m))

private lemma splitMeas_fst_zero (m : ℕ) (hm : 2 ≤ m) (x : E m) :
    (splitMeas m hm x).1 0 = x (i0 m hm) := by
  change x ((splitIdx m hm).symm (Sum.inl 0)) = x (i0 m hm)
  rw [splitIdx_symm_inl_zero]

private lemma splitMeas_fst_one (m : ℕ) (hm : 2 ≤ m) (x : E m) :
    (splitMeas m hm x).1 1 = x (i1 m hm) := by
  change x ((splitIdx m hm).symm (Sum.inl 1)) = x (i1 m hm)
  rw [splitIdx_symm_inl_one]

private lemma splitMeas_norm_fst (m : ℕ) (hm : 2 ≤ m) (x : E m) :
    ‖(splitMeas m hm x).1‖ = r0 m hm x := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, r0]
  simp only [splitMeas_fst_zero, splitMeas_fst_one, Real.norm_eq_abs, sq_abs]

private lemma splitMeas_norm_sq (m : ℕ) (hm : 2 ≤ m) (x : E m) :
    ‖x‖ ^ 2 = ‖(splitMeas m hm x).1‖ ^ 2 + ‖(splitMeas m hm x).2‖ ^ 2 := by
  have h1 : ‖x‖ = ‖splitIso m hm x‖ := ((splitIso m hm).norm_map x).symm
  rw [h1, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma splitMeas_symm_norm_sq (m : ℕ) (hm : 2 ≤ m) (p : U2 × Vd m) :
    ‖(splitMeas m hm).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa using splitMeas_norm_sq m hm ((splitMeas m hm).symm p)

private lemma splitMeas_symm_r0 (m : ℕ) (hm : 2 ≤ m) (p : U2 × Vd m) :
    r0 m hm ((splitMeas m hm).symm p) = ‖p.1‖ := by
  simpa using (splitMeas_norm_fst m hm ((splitMeas m hm).symm p)).symm

private lemma lintegral_comp_smul_addHaar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (f : F → ℝ≥0∞) :
    ∫⁻ y : F, f y ∂μ = ENNReal.ofReal (r ^ Module.finrank ℝ F) * ∫⁻ x : F, f (r • x) ∂μ := by
  let e : F ≃ᵐ F := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).toMeasurableEquiv
  have hmap : ∫⁻ y : F, f y ∂(μ.map (r • ·)) = ∫⁻ x : F, f (r • x) ∂μ := by
    have h1 := lintegral_map_equiv (μ := μ) f e
    have he : (e : F → F) = (r • ·) := rfl
    simpa [he] using h1
  rw [Measure.map_addHaar_smul μ hr.ne', lintegral_smul_measure, smul_eq_mul] at hmap
  have habs : |(r ^ Module.finrank ℝ F)⁻¹| = (r ^ Module.finrank ℝ F)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))
  rw [habs] at hmap
  rw [← hmap, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one, one_mul]

private noncomputable def radialGauss (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r.1 ^ 2))) ∂(Measure.volumeIoiPow m)

private noncomputable def constU2 (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ w : U2, ENNReal.ofReal (‖w‖ ^ (m - 1) * Real.exp (-(‖w‖ ^ 2))) ∂volume

private noncomputable def coneIntegral (m : ℕ) (α : ℝ) (T : Set (Vd m)) : ℝ≥0∞ :=
  ∫⁻ z in T, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(α + (m : ℝ) + 1) / 2)) ∂volume

private lemma radialGauss_eq_setLIntegral (m : ℕ) :
    radialGauss m = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-(r ^ 2))) ∂volume := by
  rw [radialGauss, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ m) * ENNReal.ofReal (Real.exp (-(r ^ 2))))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.out.le _)]

private lemma radialGauss_pos_ne_top (m : ℕ) : 0 < radialGauss m ∧ radialGauss m ≠ ⊤ := by
  rw [radialGauss_eq_setLIntegral]
  constructor
  · have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx =>
      Set.mem_Ioi.mpr (by linarith [hx.1])
    have hlow : ENNReal.ofReal (Real.exp (-4)) * volume (Ioo (1 : ℝ) 2) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-(r ^ 2))) ∂volume := by
      calc ENNReal.ofReal (Real.exp (-4)) * volume (Ioo (1 : ℝ) 2)
          = ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ m * Real.exp (-(r ^ 2))) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (1 : ℝ) ≤ r ^ m := one_le_pow₀ hr.1.le
            have h2 : Real.exp (-4) ≤ Real.exp (-(r ^ 2)) :=
              Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2])
            nlinarith [Real.exp_pos (-4)]
        _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-(r ^ 2))) ∂volume :=
            lintegral_mono_set hsub
    have hpos : 0 < ENNReal.ofReal (Real.exp (-4)) * volume (Ioo (1 : ℝ) 2) := by
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ?_
      rw [Real.volume_Ioo]
      norm_num
    exact lt_of_lt_of_le hpos hlow
  · have hint : IntegrableOn (fun r : ℝ => r ^ (m : ℝ) * Real.exp (-1 * r ^ 2)) (Ioi 0) volume :=
      integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hfin : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-(r ^ 2))) ∂volume < ⊤ := by
      have h2 := hint.2
      rw [hasFiniteIntegral_iff_ofReal] at h2
      · refine lt_of_eq_of_lt ?_ h2
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [Real.rpow_natCast, neg_one_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (Real.rpow_nonneg hr.out.le _) (Real.exp_pos _).le
    exact hfin.ne

private lemma lintegral_polar_gauss (m : ℕ) {g : Sph m → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E m,
        (if hx : x = 0 then 0 else
          ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2))) *
            g ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩) ∂volume =
      (∫⁻ z : Sph m, g z ∂(vol m)) * radialGauss m := by
  let F : E m → ℝ≥0∞ := fun x =>
    if hx : x = 0 then 0 else
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2))) *
        g ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
  change ∫⁻ x : E m, F x ∂volume = _
  have hcompl : (volume : Measure (E m)).restrict ({0}ᶜ : Set (E m)) = volume :=
    restrict_compl_singleton (0 : E m)
  rw [← hcompl, ← lintegral_subtype_comap (measurableSet_singleton (0 : E m)).compl F]
  have hdim : Module.finrank ℝ (E m) - 1 = m := by simp
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (E m))
      ((volume : Measure (E m)).comap Subtype.val)
      ((vol m).prod (Measure.volumeIoiPow m)) := by
    have h := (volume : Measure (E m)).measurePreserving_homeomorphUnitSphereProd
    rwa [hdim] at h
  let H : Sph m × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => g p.1 * ENNReal.ofReal (Real.exp (-(p.2.1 ^ 2)))
  have hcomp : ∀ x : ({0}ᶜ : Set (E m)), F x.1 = H (homeomorphUnitSphereProd (E m) x) := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := hx
    have hfst : (homeomorphUnitSphereProd (E m) ⟨x, hx⟩).1 =
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩ := by
      ext
      simp [homeomorphUnitSphereProd_apply_fst_coe]
    have hsnd : (homeomorphUnitSphereProd (E m) ⟨x, hx⟩).2.1 = ‖x‖ :=
      homeomorphUnitSphereProd_apply_snd_coe (E m) ⟨x, hx⟩
    simp only [F, H, dif_neg hx0, hfst, hsnd]
    rw [mul_comm]
  simp_rw [hcomp]
  have hmap := hmp.lintegral_map_equiv H (homeomorphUnitSphereProd (E m)).toMeasurableEquiv
  change ∫⁻ p, H p ∂((vol m).prod (Measure.volumeIoiPow m)) =
      ∫⁻ x, H (homeomorphUnitSphereProd (E m) x) ∂((volume : Measure (E m)).comap Subtype.val) at hmap
  rw [← hmap]
  exact lintegral_prod_mul (μ := vol m) (ν := Measure.volumeIoiPow m)
    (f := g) (g := fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.1 ^ 2))))
    hg.aemeasurable (by fun_prop)

private lemma lintegral_cartesian_cone (m : ℕ) (hm : 2 ≤ m) (α : ℝ)
    {T : Set (Vd m)} (hT : MeasurableSet T) :
    ∫⁻ p : U2 × Vd m,
        (if p.1 = 0 then 0 else
          T.indicator
            (fun _ => ENNReal.ofReal (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
              (‖p.1‖ / Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ α))
            (‖p.1‖⁻¹ • p.2)) ∂(volume.prod volume) =
      constU2 m * coneIntegral m α T := by
  let S : Set (U2 × Vd m) := {p | p.1 ≠ 0 ∧ ‖p.1‖⁻¹ • p.2 ∈ T}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : U2 × Vd m | p.1 ≠ 0} :=
      (isClosed_singleton.preimage continuous_fst).isOpen_compl.measurableSet
    have h2 : MeasurableSet {p : U2 × Vd m | ‖p.1‖⁻¹ • p.2 ∈ T} :=
      (measurable_fst.norm.inv.smul measurable_snd) hT
    exact h1.inter h2
  let Φ : U2 × Vd m → ℝ≥0∞ := S.indicator fun p =>
    ENNReal.ofReal (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
      (‖p.1‖ / Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ α)
  have hΦ_eq : ∀ p : U2 × Vd m,
      (if p.1 = 0 then 0 else
        T.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
            (‖p.1‖ / Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ α))
          (‖p.1‖⁻¹ • p.2)) = Φ p := by
    intro p
    by_cases hp1 : p.1 = 0
    · simp [Φ, S, hp1]
    · by_cases hmem : ‖p.1‖⁻¹ • p.2 ∈ T
      · simp [Φ, S, hp1, hmem]
      · simp [Φ, S, hp1, hmem]
  simp_rw [hΦ_eq]
  have hΦ_meas : Measurable Φ := by
    refine Measurable.indicator ?_ hS
    fun_prop
  rw [lintegral_prod Φ hΦ_meas.aemeasurable]
  have hinner : ∀ u : U2,
      ∫⁻ v : Vd m, Φ (u, v) ∂volume =
        ∫⁻ z : Vd m,
          T.indicator
            (fun z => ENNReal.ofReal (‖u‖ ^ (m - 1) * Real.exp (-(‖u‖ ^ 2 * (1 + ‖z‖ ^ 2)))) *
              ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2))) z ∂volume := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have h0 : (0 : ℝ) ^ (m - 1) = 0 := zero_pow (by omega)
      simp [Φ, S, h0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [lintegral_comp_smul_addHaar (volume : Measure (Vd m)) hu_pos (fun v => Φ (u, v))]
      have hdimV : Module.finrank ℝ (Vd m) = m - 1 := by simp [Vd]
      rw [hdimV, ← lintegral_const_mul _ (by
        have : Measurable fun z : Vd m => Φ (u, ‖u‖ • z) :=
          hΦ_meas.comp (measurable_const.prodMk (measurable_const_smul ‖u‖))
        exact this)]
      refine lintegral_congr fun z => ?_
      have hsmul_inv : ‖u‖⁻¹ • (‖u‖ • z) = z := inv_smul_smul₀ hu_pos.ne' z
      have hnorm_sq : ‖u‖ ^ 2 + ‖‖u‖ • z‖ ^ 2 = ‖u‖ ^ 2 * (1 + ‖z‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos]
        ring
      have hratio : ‖u‖ / Real.sqrt (‖u‖ ^ 2 + ‖‖u‖ • z‖ ^ 2) =
          (1 + ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [hnorm_sq, Real.sqrt_mul (sq_nonneg ‖u‖), Real.sqrt_sq hu_pos.le,
          ← div_div, div_self hu_pos.ne', one_div, Real.sqrt_eq_rpow,
          ← Real.rpow_neg (by positivity)]
      have hrpow : (‖u‖ / Real.sqrt (‖u‖ ^ 2 + ‖‖u‖ • z‖ ^ 2)) ^ α =
          (1 + ‖z‖ ^ 2) ^ (-α / 2) := by
        rw [hratio, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      by_cases hz : z ∈ T
      · simp only [Φ, S, Set.indicator_of_mem, Set.mem_ofPred_eq, hu, hsmul_inv, hz,
          ne_eq, not_false_eq_true, and_self]
        rw [hrpow, hnorm_sq, ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hu_pos.le _)]
      · simp [Φ, S, hsmul_inv, hz]
  simp_rw [hinner]
  have hmeas_swap : Measurable fun p : U2 × Vd m =>
      T.indicator
        (fun z => ENNReal.ofReal (‖p.1‖ ^ (m - 1) * Real.exp (-(‖p.1‖ ^ 2 * (1 + ‖z‖ ^ 2)))) *
          ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2))) p.2 := by
    have hprod_eq : (fun p : U2 × Vd m =>
        T.indicator
          (fun z => ENNReal.ofReal (‖p.1‖ ^ (m - 1) * Real.exp (-(‖p.1‖ ^ 2 * (1 + ‖z‖ ^ 2)))) *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2))) p.2) =
        (Set.univ ×ˢ T).indicator (fun p : U2 × Vd m =>
          ENNReal.ofReal (‖p.1‖ ^ (m - 1) * Real.exp (-(‖p.1‖ ^ 2 * (1 + ‖p.2‖ ^ 2)))) *
            ENNReal.ofReal ((1 + ‖p.2‖ ^ 2) ^ (-α / 2))) := by
      ext ⟨u, z⟩
      by_cases hz : z ∈ T <;> simp [hz]
    rw [hprod_eq]
    refine Measurable.indicator ?_ (MeasurableSet.univ.prod hT)
    fun_prop
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  have houter : ∀ z : Vd m,
      ∫⁻ u : U2,
        T.indicator
          (fun z => ENNReal.ofReal (‖u‖ ^ (m - 1) * Real.exp (-(‖u‖ ^ 2 * (1 + ‖z‖ ^ 2)))) *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2))) z ∂volume =
        T.indicator
          (fun z => constU2 m * ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(α + (m : ℝ) + 1) / 2))) z := by
    intro z
    by_cases hz : z ∈ T
    · simp only [Set.indicator_of_mem hz]
      rw [lintegral_mul_const _ (by fun_prop)]
      let s : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : s ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [lintegral_comp_smul_addHaar (volume : Measure U2) (inv_pos.mpr hs_pos)]
      have hdimU : Module.finrank ℝ U2 = 2 := by simp [U2]
      rw [hdimU]
      have hsub_u : ∀ w : U2,
          ENNReal.ofReal (‖s⁻¹ • w‖ ^ (m - 1) * Real.exp (-(‖s⁻¹ • w‖ ^ 2 * (1 + ‖z‖ ^ 2)))) =
            ENNReal.ofReal (s⁻¹ ^ (m - 1)) *
              ENNReal.ofReal (‖w‖ ^ (m - 1) * Real.exp (-(‖w‖ ^ 2))) := by
        intro w
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow,
          ← hs_sq, mul_assoc (s⁻¹ ^ (m - 1)), ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs_pos.le) _)]
        congr 3
        field_simp [hs_pos.ne']
      simp_rw [hsub_u]
      rw [lintegral_const_mul _ (by fun_prop)]
      change ENNReal.ofReal (s⁻¹ ^ 2) * (ENNReal.ofReal (s⁻¹ ^ (m - 1)) * constU2 m) *
          ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2)) =
        constU2 m * ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(α + (m : ℝ) + 1) / 2))
      have hpow_comb :
          ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (s⁻¹ ^ (m - 1)) *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2)) =
          ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(α + (m : ℝ) + 1) / 2)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs_pos.le) _),
          ← pow_add, show 2 + (m - 1) = m + 1 by omega,
          ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs_pos.le) _)]
        congr 1
        rw [inv_pow, ← Real.rpow_natCast s (m + 1), ← Real.rpow_neg hs_pos.le,
          show s = (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
          ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        congr 1
        push_cast
        ring
      calc ENNReal.ofReal (s⁻¹ ^ 2) * (ENNReal.ofReal (s⁻¹ ^ (m - 1)) * constU2 m) *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2))
          = constU2 m * (ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (s⁻¹ ^ (m - 1)) *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-α / 2))) := by ring
        _ = constU2 m * ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(α + (m : ℝ) + 1) / 2)) := by
            rw [hpow_comb]
    · simp [hz]
  simp_rw [houter]
  rw [lintegral_indicator hT, lintegral_const_mul _ (by fun_prop), coneIntegral]

private lemma ae_fst_ne_zero (m : ℕ) :
    ∀ᵐ p : U2 × Vd m ∂(volume.prod volume), p.1 ≠ 0 := by
  rw [ae_iff]
  have hset : {p : U2 × Vd m | ¬ p.1 ≠ 0} = ({0} : Set U2) ×ˢ (Set.univ : Set (Vd m)) := by
    ext ⟨u, v⟩
    simp
  rw [hset, Measure.prod_prod, measure_singleton, zero_mul]

private lemma master_full (m : ℕ) (hm : 2 ≤ m) {α : ℝ} (hα : 0 ≤ α) :
    (∫⁻ z : Sph m, ENNReal.ofReal (r0 m hm (z : E m) ^ α) ∂(vol m)) * radialGauss m =
      constU2 m * coneIntegral m α Set.univ := by
  have hg : Measurable fun z : Sph m => ENNReal.ofReal (r0 m hm (z : E m) ^ α) :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_r0 m hm).comp continuous_subtype_val).rpow_const
        (fun _ => Or.inr hα))).measurable
  rw [← lintegral_polar_gauss m hg]
  rw [((measurePreserving_splitMeas m hm).symm.lintegral_map_equiv _ (splitMeas m hm).symm)]
  rw [← lintegral_cartesian_cone m hm α MeasurableSet.univ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_fst_ne_zero m] with p hp1
  have hx0 : (splitMeas m hm).symm p ≠ 0 := by
    intro h
    have hsq := splitMeas_symm_norm_sq m hm p
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    have : ‖p.1‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    exact hp1 (norm_eq_zero.mp this)
  have hnorm : ‖(splitMeas m hm).symm p‖ = Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), splitMeas_symm_norm_sq]
  simp only [dif_neg hx0, if_neg hp1, Set.indicator_univ]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  · rw [splitMeas_symm_norm_sq]
  · congr 1
    rw [r0_smul_nonneg m hm (inv_nonneg.mpr (norm_nonneg _)), splitMeas_symm_r0, hnorm,
      inv_mul_eq_div]

private lemma master_univ_vol (m : ℕ) (hm : 2 ≤ m) :
    vol m Set.univ * radialGauss m = constU2 m * coneIntegral m 0 Set.univ := by
  have h := master_full m hm (le_refl (0 : ℝ))
  simpa using h

private lemma cone_mem_iff_ball (m : ℕ) (hm : 2 ≤ m) {R : ℝ}
    (hR0 : 0 < R) (hRpi : R < Real.pi / 2) (p : U2 × Vd m) (hp1 : p.1 ≠ 0) :
    (⟨‖(splitMeas m hm).symm p‖⁻¹ • (splitMeas m hm).symm p, by
      have hx0 : (splitMeas m hm).symm p ≠ 0 := by
        intro h
        have hsq := splitMeas_symm_norm_sq m hm p
        rw [h, norm_zero, zero_pow two_ne_zero] at hsq
        exact hp1 (norm_eq_zero.mp (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]))
      simp [norm_smul, hx0]⟩ : Sph m) ∈ tube m (stdPlane m hm) R ↔
      ‖p.1‖⁻¹ • p.2 ∈ Metric.ball (0 : Vd m) (Real.tan R) := by
  rw [mem_tube_stdPlane_iff m hm hR0 hRpi.le]
  have hu_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
  have hcos_pos : 0 < Real.cos R :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi⟩
  have hsin_pos : 0 < Real.sin R :=
    Real.sin_pos_of_pos_of_lt_pi hR0 (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan R := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have hnorm : ‖(splitMeas m hm).symm p‖ = Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), splitMeas_symm_norm_sq]
  have hsqrt_pos : 0 < Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hr0_eq : r0 m hm (‖(splitMeas m hm).symm p‖⁻¹ • (splitMeas m hm).symm p) =
      ‖p.1‖ / Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [r0_smul_nonneg m hm (inv_nonneg.mpr (norm_nonneg _)), splitMeas_symm_r0, hnorm,
      inv_mul_eq_div]
  rw [hr0_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu_pos), inv_mul_lt_iff₀ hu_pos]
  rw [lt_div_iff₀ hsqrt_pos]
  have hsq_iff : Real.cos R * Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < ‖p.1‖ ↔
      (Real.cos R) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < ‖p.1‖ ^ 2 := by
    rw [← sq_lt_sq₀ (by positivity) hu_pos.le, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq_iff]
  have htrig : (Real.cos R) ^ 2 + (Real.sin R) ^ 2 = 1 := Real.cos_sq_add_sin_sq R
  have hstep : (Real.cos R) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < ‖p.1‖ ^ 2 ↔
      (Real.cos R) ^ 2 * ‖p.2‖ ^ 2 < (Real.sin R) ^ 2 * ‖p.1‖ ^ 2 := by
    constructor <;> intro h <;> nlinarith
  rw [hstep, ← sq_lt_sq₀ (norm_nonneg p.2) (by positivity), mul_pow, Real.tan_eq_sin_div_cos,
    div_pow]
  have hcos2 : 0 < (Real.cos R) ^ 2 := sq_pos_of_pos hcos_pos
  rw [mul_div_assoc', lt_div_iff₀ hcos2]
  constructor <;> intro h <;> linarith

private lemma master_tail (m : ℕ) (hm : 2 ≤ m) {α : ℝ} (hα : 0 ≤ α) {R : ℝ}
    (hR0 : 0 < R) (hRpi : R < Real.pi / 2) :
    (∫⁻ z in (tube m (stdPlane m hm) R)ᶜ, ENNReal.ofReal (r0 m hm (z : E m) ^ α) ∂(vol m)) *
        radialGauss m =
      constU2 m * coneIntegral m α (Metric.ball (0 : Vd m) (Real.tan R))ᶜ := by
  let S_sph := (tube m (stdPlane m hm) R)ᶜ
  have hS_sph : MeasurableSet S_sph := (measurableSet_tube_stdPlane m hm hR0).compl
  rw [← lintegral_indicator hS_sph]
  have hg : Measurable (S_sph.indicator fun z : Sph m => ENNReal.ofReal (r0 m hm (z : E m) ^ α)) :=
    Measurable.indicator
      ((ENNReal.continuous_ofReal.comp
        (((continuous_r0 m hm).comp continuous_subtype_val).rpow_const
          (fun _ => Or.inr hα))).measurable)
      hS_sph
  rw [← lintegral_polar_gauss m hg]
  rw [((measurePreserving_splitMeas m hm).symm.lintegral_map_equiv _ (splitMeas m hm).symm)]
  rw [← lintegral_cartesian_cone m hm α measurableSet_ball.compl]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_fst_ne_zero m] with p hp1
  have hx0 : (splitMeas m hm).symm p ≠ 0 := by
    intro h
    have hsq := splitMeas_symm_norm_sq m hm p
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    exact hp1 (norm_eq_zero.mp (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]))
  have hnorm : ‖(splitMeas m hm).symm p‖ = Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), splitMeas_symm_norm_sq]
  have hiff := cone_mem_iff_ball m hm hR0 hRpi p hp1
  simp only [dif_neg hx0, if_neg hp1]
  by_cases hmem : ‖p.1‖⁻¹ • p.2 ∈ Metric.ball (0 : Vd m) (Real.tan R)
  · have htube : (⟨‖(splitMeas m hm).symm p‖⁻¹ • (splitMeas m hm).symm p, by
        simp [norm_smul, hx0]⟩ : Sph m) ∈ tube m (stdPlane m hm) R :=
      hiff.mpr hmem
    simp [S_sph, htube, hmem]
  · have hntube : (⟨‖(splitMeas m hm).symm p‖⁻¹ • (splitMeas m hm).symm p, by
        simp [norm_smul, hx0]⟩ : Sph m) ∉ tube m (stdPlane m hm) R :=
      fun h => hmem (hiff.mp h)
    simp only [S_sph, Set.mem_compl_iff, hntube, not_false_eq_true, Set.indicator_of_mem, hmem]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    · rw [splitMeas_symm_norm_sq]
    · congr 1
      rw [r0_smul_nonneg m hm (inv_nonneg.mpr (norm_nonneg _)), splitMeas_symm_r0, hnorm,
        inv_mul_eq_div]

private lemma master_tube_vol (m : ℕ) (hm : 2 ≤ m) {R : ℝ}
    (hR0 : 0 < R) (hRpi : R < Real.pi / 2) :
    vol m (tube m (stdPlane m hm) R) * radialGauss m =
      constU2 m * coneIntegral m 0 (Metric.ball (0 : Vd m) (Real.tan R)) := by
  let S_sph := tube m (stdPlane m hm) R
  have hS_sph : MeasurableSet S_sph := measurableSet_tube_stdPlane m hm hR0
  have hvol : vol m S_sph = ∫⁻ z : Sph m, S_sph.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(vol m) := by
    rw [lintegral_indicator hS_sph, setLIntegral_one]
  rw [hvol]
  have hg : Measurable (S_sph.indicator fun _ : Sph m => (1 : ℝ≥0∞)) :=
    Measurable.indicator measurable_const hS_sph
  rw [← lintegral_polar_gauss m hg]
  rw [((measurePreserving_splitMeas m hm).symm.lintegral_map_equiv _ (splitMeas m hm).symm)]
  rw [← lintegral_cartesian_cone m hm (0 : ℝ) measurableSet_ball]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_fst_ne_zero m] with p hp1
  have hx0 : (splitMeas m hm).symm p ≠ 0 := by
    intro h
    have hsq := splitMeas_symm_norm_sq m hm p
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    exact hp1 (norm_eq_zero.mp (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]))
  have hiff := cone_mem_iff_ball m hm hR0 hRpi p hp1
  simp only [dif_neg hx0, if_neg hp1]
  by_cases hmem : ‖p.1‖⁻¹ • p.2 ∈ Metric.ball (0 : Vd m) (Real.tan R)
  · have htube : (⟨‖(splitMeas m hm).symm p‖⁻¹ • (splitMeas m hm).symm p, by
        simp [norm_smul, hx0]⟩ : Sph m) ∈ tube m (stdPlane m hm) R :=
      hiff.mpr hmem
    simp only [S_sph, Set.indicator_of_mem htube, Set.indicator_of_mem hmem, Real.rpow_zero,
      mul_one, splitMeas_symm_norm_sq]
  · have hntube : (⟨‖(splitMeas m hm).symm p‖⁻¹ • (splitMeas m hm).symm p, by
        simp [norm_smul, hx0]⟩ : Sph m) ∉ tube m (stdPlane m hm) R :=
      fun h => hmem (hiff.mp h)
    simp [S_sph, hntube, hmem]

private lemma constU2_pos (m : ℕ) : 0 < constU2 m := by
  let S : Set U2 := {w : U2 | 1 < ‖w‖ ∧ ‖w‖ < 2}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hS_nonempty : S.Nonempty := by
    let w : U2 := ((3 / 2 : ℝ)) • EuclideanSpace.basisFun (Fin 2) ℝ 0
    refine ⟨w, ?_⟩
    have hnorm : ‖w‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one]
    simp only [S, Set.mem_ofPred_eq, hnorm]
    norm_num
  have hlow : ENNReal.ofReal (Real.exp (-4)) * volume S ≤ constU2 m := by
    calc ENNReal.ofReal (Real.exp (-4)) * volume S
        = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (-4)) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ w in S, ENNReal.ofReal (‖w‖ ^ (m - 1) * Real.exp (-(‖w‖ ^ 2))) ∂volume := by
          refine setLIntegral_mono' hS_open.measurableSet fun w hw => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 : ℝ) ≤ ‖w‖ ^ (m - 1) := one_le_pow₀ hw.1.le
          have h2 : Real.exp (-4) ≤ Real.exp (-(‖w‖ ^ 2)) :=
            Real.exp_le_exp.mpr (by nlinarith [hw.1, hw.2])
          nlinarith [Real.exp_pos (-4)]
      _ ≤ constU2 m := setLIntegral_le_lintegral S _
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (hS_open.measure_pos volume hS_nonempty).ne')
    hlow

private lemma coneIntegral_zero_univ_pos (m : ℕ) : 0 < coneIntegral m 0 Set.univ := by
  have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) + 1) / 2)) * volume (Metric.ball (0 : Vd m) 1) ≤
      coneIntegral m 0 Set.univ := by
    calc ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) + 1) / 2)) * volume (Metric.ball (0 : Vd m) 1)
        = ∫⁻ _ in Metric.ball (0 : Vd m) 1,
            ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) + 1) / 2)) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.ball (0 : Vd m) 1,
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(0 + (m : ℝ) + 1) / 2)) ∂volume := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Metric.mem_ball, dist_zero_right] at hz
          have hle : 1 + ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
          have hneg : -(0 + (m : ℝ) + 1) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          simpa using Real.rpow_le_rpow_of_nonpos (by positivity) hle hneg
      _ ≤ coneIntegral m 0 Set.univ := lintegral_mono_set (Set.subset_univ _)
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
      (Metric.measure_ball_pos volume (0 : Vd m) one_pos).ne')
    hlow

private lemma constU2_ne_top_and_coneIntegral_zero_ne_top (m : ℕ) (hm : 2 ≤ m) :
    constU2 m ≠ ⊤ ∧ coneIntegral m 0 Set.univ ≠ ⊤ := by
  have hprod : constU2 m * coneIntegral m 0 Set.univ ≠ ⊤ := by
    rw [← master_univ_vol m hm]
    exact ENNReal.mul_ne_top (measure_ne_top (vol m) Set.univ) (radialGauss_pos_ne_top m).2
  constructor
  · intro htop
    rw [htop, ENNReal.top_mul (coneIntegral_zero_univ_pos m).ne'] at hprod
    exact hprod rfl
  · intro htop
    rw [htop, ENNReal.mul_top (constU2_pos m).ne'] at hprod
    exact hprod rfl

/-! ### Section 5: Asymptotic concentration and tube volume bounds -/

private noncomputable def cLow (m : ℕ) : ℝ :=
  Real.exp (-1) * ((2 : ℝ) ^ (m + 1))⁻¹

private lemma cLow_pos (m : ℕ) : 0 < cLow m := by
  unfold cLow
  positivity

private lemma coneIntegral_rescale_univ (m : ℕ) {α : ℝ} (hα : 0 < α) :
    coneIntegral m α Set.univ =
      ENNReal.ofReal (((Real.sqrt α) ^ (m - 1))⁻¹) *
        ∫⁻ t : Vd m, ENNReal.ofReal ((1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2)) ∂volume := by
  rw [coneIntegral, Measure.restrict_univ]
  have hs_pos : 0 < (Real.sqrt α)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hα)
  rw [lintegral_comp_smul_addHaar (volume : Measure (Vd m)) hs_pos]
  have hdimV : Module.finrank ℝ (Vd m) = m - 1 := by simp [Vd]
  rw [hdimV, inv_pow]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, inv_pow,
    Real.sq_sqrt hα.le, inv_mul_eq_div]

private lemma coneIntegral_rescale_compl_ball (m : ℕ) {α s : ℝ} (hα : 0 < α) :
    coneIntegral m α (Metric.ball (0 : Vd m) s)ᶜ =
      ENNReal.ofReal (((Real.sqrt α) ^ (m - 1))⁻¹) *
        ∫⁻ t in (Metric.ball (0 : Vd m) (s * Real.sqrt α))ᶜ,
          ENNReal.ofReal ((1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2)) ∂volume := by
  rw [coneIntegral, ← lintegral_indicator measurableSet_ball.compl]
  have hs_pos : 0 < (Real.sqrt α)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hα)
  rw [lintegral_comp_smul_addHaar (volume : Measure (Vd m)) hs_pos]
  have hdimV : Module.finrank ℝ (Vd m) = m - 1 := by simp [Vd]
  rw [hdimV, inv_pow, ← lintegral_indicator measurableSet_ball.compl]
  congr 1
  refine lintegral_congr fun t => ?_
  have hmem_iff : (Real.sqrt α)⁻¹ • t ∈ (Metric.ball (0 : Vd m) s)ᶜ ↔
      t ∈ (Metric.ball (0 : Vd m) (s * Real.sqrt α))ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos, inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hα), mul_comm (Real.sqrt α) s]
  by_cases ht : t ∈ (Metric.ball (0 : Vd m) (s * Real.sqrt α))ᶜ
  · have ht' : (Real.sqrt α)⁻¹ • t ∈ (Metric.ball (0 : Vd m) s)ᶜ := hmem_iff.mpr ht
    simp only [Set.indicator_of_mem ht', Set.indicator_of_mem ht, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos, inv_mul_eq_div]
    rw [div_pow, Real.sq_sqrt hα.le]
  · have ht' : (Real.sqrt α)⁻¹ • t ∉ (Metric.ball (0 : Vd m) s)ᶜ := fun h => ht (hmem_iff.mp h)
    simp [ht', ht]

private lemma coneIntegral_lower_bound (m : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    ENNReal.ofReal (((Real.sqrt α) ^ (m - 1))⁻¹) *
        (ENNReal.ofReal (cLow m) * volume (Metric.ball (0 : Vd m) 1)) ≤
      coneIntegral m α Set.univ := by
  have hα_pos : 0 < α := by linarith
  rw [coneIntegral_rescale_univ m hα_pos]
  refine mul_le_mul' le_rfl ?_
  calc ENNReal.ofReal (cLow m) * volume (Metric.ball (0 : Vd m) 1)
      = ∫⁻ _ in Metric.ball (0 : Vd m) 1, ENNReal.ofReal (cLow m) ∂volume := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ t in Metric.ball (0 : Vd m) 1,
          ENNReal.ofReal ((1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2)) ∂volume := by
        refine setLIntegral_mono' measurableSet_ball fun t ht => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Metric.mem_ball, dist_zero_right] at ht
        have h1 : 1 + ‖t‖ ^ 2 / α ≤ 1 + 1 / α := by
          have hsq : ‖t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg t]
          have := div_le_div_of_nonneg_right hsq hα_pos.le
          linarith
        have hneg : -(α + (m : ℝ) + 1) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hstep1 : (1 + 1 / α) ^ (-(α + (m : ℝ) + 1) / 2) ≤
            (1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
        have hsplit : -(α + (m : ℝ) + 1) / 2 = -(α / 2) + -(((m : ℝ) + 1) / 2) := by ring
        have hf1 : Real.exp (-1) ≤ (1 + 1 / α) ^ (-(α / 2)) := by
          have hexp1 : 1 + 1 / α ≤ Real.exp (1 / α) := by
            linarith [Real.add_one_le_exp (1 / α)]
          have hpow1 : (1 + 1 / α) ^ (α / 2) ≤ Real.exp 1 := by
            calc (1 + 1 / α) ^ (α / 2)
                ≤ (Real.exp (1 / α)) ^ (α / 2) :=
                  Real.rpow_le_rpow (by positivity) hexp1 (by positivity)
              _ = Real.exp ((1 / α) * (α / 2)) := (Real.exp_mul _ _).symm
              _ = Real.exp (1 / 2) := by
                  congr 1
                  field_simp [hα_pos.ne']
              _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          rw [Real.exp_neg, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow1
        have hf2 : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (1 + 1 / α) ^ (-(((m : ℝ) + 1) / 2)) := by
          have hle2 : 1 + 1 / α ≤ 2 := by
            have : 1 / α ≤ 1 := div_le_one_of_le₀ hα hα_pos.le
            linarith
          have hpow2 : (1 + 1 / α) ^ (((m : ℝ) + 1) / 2) ≤ (2 : ℝ) ^ (m + 1) := by
            calc (1 + 1 / α) ^ (((m : ℝ) + 1) / 2)
                ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / 2) :=
                  Real.rpow_le_rpow (by positivity) hle2 (by positivity)
              _ ≤ (2 : ℝ) ^ ((m : ℝ) + 1) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
              _ = (2 : ℝ) ^ (m + 1) := by
                  rw [← Real.rpow_natCast]
                  push_cast
                  rfl
          rw [Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow2
        calc cLow m
            ≤ (1 + 1 / α) ^ (-(α / 2)) * (1 + 1 / α) ^ (-(((m : ℝ) + 1) / 2)) :=
              mul_le_mul hf1 hf2 (by positivity) (by positivity)
          _ = (1 + 1 / α) ^ (-(α + (m : ℝ) + 1) / 2) := by
              rw [← Real.rpow_add (by positivity), ← hsplit]
          _ ≤ (1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2) := hstep1
    _ ≤ ∫⁻ t : Vd m, ENNReal.ofReal ((1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2)) ∂volume :=
        setLIntegral_le_lintegral _ _

private lemma rpow_binomial_bound (m : ℕ) (hm : 2 ≤ m) {α x : ℝ}
    (hα : 4 * (m : ℝ) ≤ α) (hx : 0 < x) :
    (1 + x / α) ^ (-(α + (m : ℝ) + 1) / 2) ≤
      ((8 : ℝ) ^ m * (m.factorial : ℝ)) * x ^ (-(m : ℝ)) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := by linarith
  let n : ℕ := ⌊α / 2⌋₊
  have hn_ge_2m : 2 * m ≤ n := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hn_le : (n : ℝ) ≤ α / 2 := Nat.floor_le (by positivity)
  have hn_ge_quarter : α / 4 ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (α / 2)
    change α / 2 < (n : ℝ) + 1 at hlt
    linarith
  have hchoose : (n : ℝ) ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * (n.choose m : ℝ) := by
    have hnat : n ^ m ≤ 2 ^ m * (m.factorial * n.choose m) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      calc n ^ m = ∏ _ ∈ Finset.range m, n := by simp
        _ ≤ ∏ j ∈ Finset.range m, (2 * (n - j)) := by
            refine Finset.prod_le_prod' fun j hj => ?_
            rw [Finset.mem_range] at hj
            omega
        _ = 2 ^ m * ∏ j ∈ Finset.range m, (n - j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hcast : ((n ^ m : ℕ) : ℝ) ≤ ((2 ^ m * (m.factorial * n.choose m) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hbinom : (x / α) ^ m * (n.choose m : ℝ) ≤ (1 + x / α) ^ n := by
    have hadd := add_pow (x / α) (1 : ℝ) n
    rw [add_comm (x / α) 1] at hadd
    rw [hadd]
    have hmem : m ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    have hsingle := Finset.single_le_sum (f := fun j => (x / α) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ => by positivity) hmem
    simpa using hsingle
  have hpow_ge : x ^ m / ((8 : ℝ) ^ m * (m.factorial : ℝ)) ≤
      (1 + x / α) ^ ((α + (m : ℝ) + 1) / 2) := by
    have hstep1 : (1 + x / α) ^ n ≤ (1 + x / α) ^ ((α + (m : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hx hα_pos])
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hstep2 : x ^ m / ((8 : ℝ) ^ m * (m.factorial : ℝ)) ≤ (x / α) ^ m * (n.choose m : ℝ) := by
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have h8_pos : (0 : ℝ) < (8 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
      rw [div_le_iff₀ h8_pos]
      have hq : (α / 4) ^ m ≤ (n : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hn_ge_quarter m
      have hprod : (α / 4) ^ m * (x / α) ^ m = x ^ m / (4 : ℝ) ^ m := by
        rw [← mul_pow, ← div_pow]
        congr 1
        field_simp [hα_pos.ne']
      have h8 : (8 : ℝ) ^ m = (4 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [← mul_pow]
        norm_num
      have hmul := mul_le_mul_of_nonneg_left (le_trans hq hchoose) (pow_nonneg (div_nonneg hx.le hα_pos.le) m)
      have hmul' : x ^ m / (4 : ℝ) ^ m ≤ (x / α) ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ) * (n.choose m : ℝ)) := by
        linarith [hprod]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
      rw [div_le_iff₀ h4pos] at hmul'
      rw [h8]
      linarith
    exact le_trans (le_trans hstep2 hbinom) hstep1
  have hden_pos : 0 < x ^ m / ((8 : ℝ) ^ m * (m.factorial : ℝ)) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    positivity
  have hinv := inv_anti₀ hden_pos hpow_ge
  rw [inv_div, ← Real.rpow_neg (by positivity)] at hinv
  have hneg_eq : -((α + (m : ℝ) + 1) / 2) = -(α + (m : ℝ) + 1) / 2 := by ring
  rw [hneg_eq] at hinv
  rw [Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact hinv

private lemma lintegral_norm_neg_two_mul_le (m : ℕ) (hm : 2 ≤ m) {M : ℝ} (hM : 2 ≤ M) :
    ∫⁻ t in (Metric.ball (0 : Vd m) M)ᶜ, ENNReal.ofReal (‖t‖ ^ (-(2 * (m : ℝ)))) ∂volume ≤
      ENNReal.ofReal (2 / M) * (volume : Measure (Vd m)).toSphere Set.univ := by
  have : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Vd m) := by infer_instance
  let U : Set (Vd m) := {t : Vd m | M / 2 < ‖t‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hsub : (Metric.ball (0 : Vd m) M)ᶜ ⊆ U := by
    intro t ht
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at ht
    simp only [U, Set.mem_ofPred_eq]
    linarith
  refine le_trans (lintegral_mono_set hsub) ?_
  rw [← lintegral_indicator hU_open.measurableSet]
  let F : Vd m → ℝ≥0∞ := U.indicator fun t => ENNReal.ofReal (‖t‖ ^ (-(2 * (m : ℝ))))
  change ∫⁻ t : Vd m, F t ∂volume ≤ _
  have hcompl : (volume : Measure (Vd m)).restrict ({0}ᶜ : Set (Vd m)) = volume :=
    restrict_compl_singleton (0 : Vd m)
  conv_lhs => rw [← hcompl, ← lintegral_subtype_comap (measurableSet_singleton (0 : Vd m)).compl F]
  have hdim : Module.finrank ℝ (Vd m) - 1 = m - 2 := by simp [Vd]; omega
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (Vd m))
      ((volume : Measure (Vd m)).comap Subtype.val)
      (((volume : Measure (Vd m)).toSphere).prod (Measure.volumeIoiPow (m - 2))) := by
    have h := (volume : Measure (Vd m)).measurePreserving_homeomorphUnitSphereProd
    rwa [hdim] at h
  let H : Metric.sphere (0 : Vd m) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => (1 : ℝ≥0∞) *
      (Ioi (M / 2)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ (-(2 * (m : ℝ))))) p.2.1
  have hcomp : ∀ t : ({0}ᶜ : Set (Vd m)), F t.1 = H (homeomorphUnitSphereProd (Vd m) t) := by
    rintro ⟨t, ht⟩
    have hsnd : (homeomorphUnitSphereProd (Vd m) ⟨t, ht⟩).2.1 = ‖t‖ :=
      homeomorphUnitSphereProd_apply_snd_coe (Vd m) ⟨t, ht⟩
    simp only [F, H, one_mul, hsnd]
    by_cases hmem : M / 2 < ‖t‖
    · simp [U, hmem]
    · simp [U, hmem]
  simp_rw [hcomp]
  have hmap := hmp.lintegral_map_equiv H (homeomorphUnitSphereProd (Vd m)).toMeasurableEquiv
  change ∫⁻ p, H p ∂(((volume : Measure (Vd m)).toSphere).prod (Measure.volumeIoiPow (m - 2))) =
      ∫⁻ t, H (homeomorphUnitSphereProd (Vd m) t) ∂((volume : Measure (Vd m)).comap Subtype.val) at hmap
  rw [← hmap]
  have hH2_meas : Measurable fun r : Set.Ioi (0 : ℝ) =>
      (Ioi (M / 2)).indicator (fun x : ℝ => ENNReal.ofReal (x ^ (-(2 * (m : ℝ))))) r.1 :=
    (Measurable.indicator (by fun_prop) measurableSet_Ioi).comp measurable_subtype_coe
  rw [lintegral_prod_mul measurable_const.aemeasurable hH2_meas.aemeasurable, lintegral_one]
  rw [mul_comm]
  refine mul_le_mul' ?_ le_rfl
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hH2_meas]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (m - 2)) *
      (Ioi (M / 2)).indicator (fun x : ℝ => ENNReal.ofReal (x ^ (-(2 * (m : ℝ))))) r)]
  have hle_r2 : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (m - 2)) *
        (Ioi (M / 2)).indicator (fun x : ℝ => ENNReal.ofReal (x ^ (-(2 * (m : ℝ))))) r ∂volume ≤
      ∫⁻ r in Ioi (M / 2), ENNReal.ofReal (r ^ (-2 : ℝ)) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun r => ?_
    by_cases hrm : M / 2 < r
    · have hr0 : 0 < r := by linarith
      have hr1 : 1 ≤ r := by linarith
      simp only [Set.mem_Ioi, hr0, hrm, Set.indicator_of_mem]
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_natCast r (m - 2), ← Real.rpow_add hr0]
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      rw [Nat.cast_sub hm]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · simp [hrm]
  refine le_trans hle_r2 ?_
  have hM2_pos : 0 < M / 2 := by linarith
  have hint : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi (M / 2)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hM2_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM2_pos]
    have hval : -((M / 2) ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) = 2 / M := by
      have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, inv_div]
      ring
    rw [hval]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (lt_trans hM2_pos hr).le _

private lemma coneIntegral_tail_upper_bound (m : ℕ) (hm : 2 ≤ m) {α s M : ℝ}
    (hα : 4 * (m : ℝ) ≤ α) (hM : 2 ≤ M) (hMs : M ≤ s * Real.sqrt α) :
    coneIntegral m α (Metric.ball (0 : Vd m) s)ᶜ ≤
      ENNReal.ofReal (((Real.sqrt α) ^ (m - 1))⁻¹) *
        (ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ) * (2 / M)) *
          (volume : Measure (Vd m)).toSphere Set.univ) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := by linarith
  rw [coneIntegral_rescale_compl_ball m hα_pos]
  refine mul_le_mul' le_rfl ?_
  have hsub : (Metric.ball (0 : Vd m) (s * Real.sqrt α))ᶜ ⊆ (Metric.ball (0 : Vd m) M)ᶜ := by
    intro t ht
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at ht ⊢
    linarith
  have hstep1 : ∫⁻ t in (Metric.ball (0 : Vd m) (s * Real.sqrt α))ᶜ,
        ENNReal.ofReal ((1 + ‖t‖ ^ 2 / α) ^ (-(α + (m : ℝ) + 1) / 2)) ∂volume ≤
      ∫⁻ t in (Metric.ball (0 : Vd m) M)ᶜ,
        ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ)) *
          ENNReal.ofReal (‖t‖ ^ (-(2 * (m : ℝ)))) ∂volume := by
    refine le_trans (lintegral_mono_set hsub) ?_
    refine setLIntegral_mono' measurableSet_ball.compl fun t ht => ?_
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at ht
    have ht_pos : 0 < ‖t‖ := by linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := rpow_binomial_bound m hm hα (sq_pos_of_pos ht_pos)
    have hpow : (‖t‖ ^ 2) ^ (-(m : ℝ)) = ‖t‖ ^ (-(2 * (m : ℝ))) := by
      rw [← Real.rpow_natCast ‖t‖ 2, ← Real.rpow_mul ht_pos.le]
      congr 1
      push_cast
      ring
    rwa [hpow] at hbd
  refine le_trans hstep1 ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  calc ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ)) *
        ∫⁻ t in (Metric.ball (0 : Vd m) M)ᶜ, ENNReal.ofReal (‖t‖ ^ (-(2 * (m : ℝ)))) ∂volume
      ≤ ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ)) *
          (ENNReal.ofReal (2 / M) * (volume : Measure (Vd m)).toSphere Set.univ) :=
        mul_le_mul' le_rfl (lintegral_norm_neg_two_mul_le m hm hM)
    _ = ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ) * (2 / M)) *
          (volume : Measure (Vd m)).toSphere Set.univ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma coneIntegral_zero_ball_le (m : ℕ) {s : ℝ} (hs : 0 < s) :
    coneIntegral m 0 (Metric.ball (0 : Vd m) s) ≤
      ENNReal.ofReal (s ^ (m - 1)) * volume (Metric.ball (0 : Vd m) 1) := by
  have h1 : coneIntegral m 0 (Metric.ball (0 : Vd m) s) ≤ volume (Metric.ball (0 : Vd m) s) := by
    rw [coneIntegral, ← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_ball fun z _ => ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hneg : -(0 + (m : ℝ) + 1) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖z‖]) hneg
  refine le_trans h1 ?_
  rw [Measure.addHaar_ball_of_pos (volume : Measure (Vd m)) (0 : Vd m) hs]
  have hdimV : Module.finrank ℝ (Vd m) = m - 1 := by simp [Vd]
  rw [hdimV]

private lemma tan_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x < Real.pi / 4) :
    Real.tan x ≤ 2 * x := by
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos x := by
    have h1 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      linarith
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos x :=
      Real.strictAntiOn_cos.antitoneOn ⟨hx0, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hxpi.le
    linarith
  have hsin_ub : Real.sin x ≤ x := Real.sin_le hx0
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  nlinarith

private lemma k_le_lam (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ lam m k := by
  rw [lam, Real.le_sqrt (Nat.cast_nonneg k) (by
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith)]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

private lemma lam_le_m_mul_k (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    lam m k ≤ (m : ℝ) * (k : ℝ) := by
  rw [lam, Real.sqrt_le_iff]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  have hmk1 : (k : ℝ) ≤ (m : ℝ) * (k : ℝ) := by nlinarith
  have hmk2 : (m : ℝ) ≤ (m : ℝ) * (k : ℝ) := by nlinarith
  have hm2 : 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h1 : (k : ℝ) + (m : ℝ) - 1 ≤ (m : ℝ) ^ 2 * (k : ℝ) := by
    have : 2 * ((m : ℝ) * (k : ℝ)) ≤ (m : ℝ) ^ 2 * (k : ℝ) := by nlinarith
    linarith
  nlinarith

private lemma lam_le_five_mul_m (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hkm : k < 4 * m) :
    lam m k ≤ 5 * (m : ℝ) := by
  rw [lam, Real.sqrt_le_iff]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hkm.le
  refine ⟨by positivity, ?_⟩
  nlinarith

private lemma lam_pos (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) : 0 < lam m k := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [k_le_lam m hm hk]

private lemma rpow_neg_half (x : ℝ) (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

/-! ### Section 6: Assembly of TGCC from Logvinenko-Sereda -/

private lemma cancel_pos_ne_top_right {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hstrict : c * b < c * a := ENNReal.mul_lt_mul_right hc0 hctop hlt
  rw [mul_comm c b, mul_comm c a] at hstrict
  exact (not_le_of_gt hstrict) h

private lemma main_proof (m : ℕ) (hm : 2 ≤ m) (p : ℝ) (hp1 : 1 ≤ p)
    (A : ℕ → Set (Sph m))
    (hLS : IsLpLogvinenkoSeredaEigen m p A) : TGCC m A := by
  obtain ⟨C, hC, hLS_ineq⟩ := hLS
  have hp_pos : 0 < p := by linarith
  have : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Vd m) := by infer_instance
  let Lm : ℝ≥0∞ := ENNReal.ofReal (cLow m) * volume (Metric.ball (0 : Vd m) 1)
  have hLm_pos : 0 < Lm :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (cLow_pos m)).ne'
      (Metric.measure_ball_pos volume (0 : Vd m) one_pos).ne'
  have hLm_ne_top : Lm ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)
  let Sd : ℝ≥0∞ := (volume : Measure (Vd m)).toSphere Set.univ
  have hSd_ne_top : Sd ≠ ⊤ := measure_ne_top _ Set.univ
  have hLm_toReal_pos : 0 < Lm.toReal := ENNReal.toReal_pos hLm_pos.ne' hLm_ne_top
  let M0 : ℝ := max 2
    (((8 : ℝ) ^ m * (m.factorial : ℝ) * 2 * Sd.toReal) / ((C / 2) * Lm.toReal) + 1)
  have hM0_ge2 : 2 ≤ M0 := le_max_left _ _
  have hM0_pos : 0 < M0 := by linarith
  have hM0_bound :
      ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ) * (2 / M0)) * Sd ≤
        ENNReal.ofReal (C / 2) * Lm := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hden_pos : 0 < (C / 2) * Lm.toReal := by positivity
    have hM0_ge : ((8 : ℝ) ^ m * (m.factorial : ℝ) * 2 * Sd.toReal) / ((C / 2) * Lm.toReal) ≤ M0 := by
      have h1 : ((8 : ℝ) ^ m * (m.factorial : ℝ) * 2 * Sd.toReal) / ((C / 2) * Lm.toReal) + 1 ≤ M0 :=
        le_max_right _ _
      linarith
    have hreal : (8 : ℝ) ^ m * (m.factorial : ℝ) * (2 / M0) * Sd.toReal ≤ (C / 2) * Lm.toReal := by
      rw [div_le_iff₀ hden_pos] at hM0_ge
      have h1 : (8 : ℝ) ^ m * (m.factorial : ℝ) * 2 * Sd.toReal / M0 ≤ (C / 2) * Lm.toReal := by
        rw [div_le_iff₀ hM0_pos]
        linarith
      linarith [show (8 : ℝ) ^ m * (m.factorial : ℝ) * (2 / M0) * Sd.toReal =
        (8 : ℝ) ^ m * (m.factorial : ℝ) * 2 * Sd.toReal / M0 by ring]
    rw [← ENNReal.ofReal_toReal hSd_ne_top, ← ENNReal.ofReal_toReal hLm_ne_top,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  let c : ℝ := max (Real.pi * Real.sqrt (5 * (m : ℝ))) (M0 * Real.sqrt (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let Kmax : ℝ := (4 * c / Real.pi) ^ 2 + 1
  have hKmax_pos : 0 < Kmax := by positivity
  let J0 : ℝ≥0∞ := coneIntegral m 0 Set.univ
  have hJ0_pos : 0 < J0 := coneIntegral_zero_univ_pos m
  have hJ0_ne_top : J0 ≠ ⊤ := (constU2_ne_top_and_coneIntegral_zero_ne_top m hm).2
  have hJ0_toReal_pos : 0 < J0.toReal := ENNReal.toReal_pos hJ0_pos.ne' hJ0_ne_top
  let rho1 : ℝ := Lm.toReal / (((Real.sqrt (p * Kmax)) ^ (m - 1)) * J0.toReal)
  have hrho1_pos : 0 < rho1 := by
    have : 0 < Real.sqrt (p * Kmax) := Real.sqrt_pos.mpr (by positivity)
    positivity
  let rho2 : ℝ := cLow m / ((2 * c * Real.sqrt p) ^ (m - 1))
  have hrho2_pos : 0 < rho2 := by
    have : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have : 0 < cLow m := cLow_pos m
    positivity
  let rho0 : ℝ := min rho1 rho2
  have hrho0_pos : 0 < rho0 := lt_min hrho1_pos hrho2_pos
  let rho : ℝ := (C / 2) * rho0
  have hrho_pos : 0 < rho := by positivity
  refine ⟨c, hc_pos, rho, hrho_pos, fun W hW k hk => ?_⟩
  obtain ⟨U, hUW⟩ := exists_isometry_stdPlane m hm W hW
  let R : ℝ := c * lam m k ^ (-(1 / 2 : ℝ))
  have hlam_pos : 0 < lam m k := lam_pos m hm hk
  have hR_eq : R = c / Real.sqrt (lam m k) := by
    rw [show R = c * lam m k ^ (-(1 / 2 : ℝ)) from rfl, rpow_neg_half _ hlam_pos.le,
      div_eq_mul_inv]
  have hR_pos : 0 < R := by
    rw [hR_eq]
    exact div_pos hc_pos (Real.sqrt_pos.mpr hlam_pos)
  let I_full : ℝ≥0∞ := ∫⁻ z : Sph m, ENNReal.ofReal (‖beamFn0 m hm k z‖ ^ p) ∂(vol m)
  let I_tail : ℝ≥0∞ :=
    ∫⁻ z in (tube m (stdPlane m hm) R)ᶜ, ENNReal.ofReal (‖beamFn0 m hm k z‖ ^ p) ∂(vol m)
  have hI_full_eq : I_full = ∫⁻ z : Sph m, ENNReal.ofReal (r0 m hm (z : E m) ^ (p * (k : ℝ))) ∂(vol m) := by
    refine lintegral_congr fun z => ?_
    rw [norm_beamFn0_rpow]
  have hI_tail_eq : I_tail =
      ∫⁻ z in (tube m (stdPlane m hm) R)ᶜ, ENNReal.ofReal (r0 m hm (z : E m) ^ (p * (k : ℝ))) ∂(vol m) := by
    refine setLIntegral_congr_fun (measurableSet_tube_stdPlane m hm hR_pos).compl fun z _ => ?_
    rw [norm_beamFn0_rpow]
  have hα_ge1 : 1 ≤ p * (k : ℝ) := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hα_nonneg : 0 ≤ p * (k : ℝ) := by linarith
  have hRad_ne0 : radialGauss m ≠ 0 := (radialGauss_pos_ne_top m).1.ne'
  have hRad_ne_top : radialGauss m ≠ ⊤ := (radialGauss_pos_ne_top m).2
  -- Step A: Tail bound I_tail ≤ ofReal (C / 2) * I_full
  have htail_bound : I_tail ≤ ENNReal.ofReal (C / 2) * I_full := by
    by_cases hRpi : Real.pi / 2 ≤ R
    · have h0 := lintegral_tail_eq_zero_of_ge_pi_div_two m hm hp_pos hk hRpi
      change I_tail = 0 at h0
      rw [h0]
      exact bot_le
    · push Not at hRpi
      have hk_ge_4m : 4 * m ≤ k := by
        by_contra hlt
        push Not at hlt
        have hlam_ub : lam m k ≤ 5 * (m : ℝ) := lam_le_five_mul_m m hm hk hlt
        have hsqrt_ub : Real.sqrt (lam m k) ≤ Real.sqrt (5 * (m : ℝ)) :=
          Real.sqrt_le_sqrt hlam_ub
        have hc_ge : Real.pi * Real.sqrt (5 * (m : ℝ)) ≤ c := le_max_left _ _
        have hR_ge : Real.pi ≤ R := by
          rw [hR_eq, le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
          exact le_trans (mul_le_mul_of_nonneg_left hsqrt_ub Real.pi_pos.le) hc_ge
        linarith [Real.pi_pos]
      have hα_ge_4m : 4 * (m : ℝ) ≤ p * (k : ℝ) := by
        have hk' : 4 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_4m
        nlinarith
      have hMs : M0 ≤ Real.tan R * Real.sqrt (p * (k : ℝ)) := by
        have htan_ge : R ≤ Real.tan R := Real.le_tan hR_pos.le hRpi
        have hlam_ub : lam m k ≤ (m : ℝ) * (k : ℝ) := lam_le_m_mul_k m hm hk
        have hsqrt_lam : Real.sqrt (lam m k) ≤ Real.sqrt (m : ℝ) * Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_mul hm_pos.le]
          exact Real.sqrt_le_sqrt hlam_ub
        have hsqrt_pk : Real.sqrt (k : ℝ) ≤ Real.sqrt (p * (k : ℝ)) := by
          apply Real.sqrt_le_sqrt
          have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hc_ge : M0 * Real.sqrt (m : ℝ) ≤ c := le_max_right _ _
        have hM0_le_R : M0 ≤ R * Real.sqrt (p * (k : ℝ)) := by
          rw [hR_eq, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
          calc M0 * Real.sqrt (lam m k)
              ≤ M0 * (Real.sqrt (m : ℝ) * Real.sqrt (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hsqrt_lam hM0_pos.le
            _ = (M0 * Real.sqrt (m : ℝ)) * Real.sqrt (k : ℝ) := by ring
            _ ≤ c * Real.sqrt (p * (k : ℝ)) :=
                mul_le_mul hc_ge hsqrt_pk (Real.sqrt_nonneg _) hc_pos.le
        exact le_trans hM0_le_R (mul_le_mul_of_nonneg_right htan_ge (Real.sqrt_nonneg _))
      refine cancel_pos_ne_top_right hRad_ne0 hRad_ne_top ?_
      rw [hI_tail_eq, master_tail m hm hα_nonneg hR_pos hRpi,
        mul_assoc, hI_full_eq, master_full m hm hα_nonneg,
        mul_left_comm (ENNReal.ofReal (C / 2)) (constU2 m)]
      refine mul_le_mul' le_rfl ?_
      calc coneIntegral m (p * (k : ℝ)) (Metric.ball (0 : Vd m) (Real.tan R))ᶜ
          ≤ ENNReal.ofReal (((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹) *
              (ENNReal.ofReal ((8 : ℝ) ^ m * (m.factorial : ℝ) * (2 / M0)) * Sd) :=
            coneIntegral_tail_upper_bound m hm hα_ge_4m hM0_ge2 hMs
        _ ≤ ENNReal.ofReal (((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹) *
              (ENNReal.ofReal (C / 2) * Lm) :=
            mul_le_mul' le_rfl hM0_bound
        _ = ENNReal.ofReal (C / 2) *
              (ENNReal.ofReal (((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹) * Lm) := by ring
        _ ≤ ENNReal.ofReal (C / 2) * coneIntegral m (p * (k : ℝ)) Set.univ :=
            mul_le_mul' le_rfl (coneIntegral_lower_bound m hα_ge1)
  -- Step B: Volume comparison ofReal rho0 * vol m (tube m (stdPlane m hm) R) ≤ I_full
  have hvol_bound : ENNReal.ofReal rho0 * vol m (tube m (stdPlane m hm) R) ≤ I_full := by
    by_cases hR4 : Real.pi / 4 ≤ R
    · have hk_le_Kmax : (k : ℝ) ≤ Kmax := by
        have hk_le_lam := k_le_lam m hm hk
        have hsqrt_k : Real.sqrt (k : ℝ) ≤ Real.sqrt (lam m k) := Real.sqrt_le_sqrt hk_le_lam
        have hpi4_le : Real.pi / 4 * Real.sqrt (k : ℝ) ≤ c := by
          have h1 : Real.pi / 4 * Real.sqrt (lam m k) ≤ c := by
            rw [hR_eq, le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos)] at hR4
            exact hR4
          exact le_trans (mul_le_mul_of_nonneg_left hsqrt_k (by positivity)) h1
        have hsqrt_le : Real.sqrt (k : ℝ) ≤ 4 * c / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]
          linarith
        have hsq : (k : ℝ) ≤ (4 * c / Real.pi) ^ 2 := by
          rw [← Real.sq_sqrt (Nat.cast_nonneg k)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        linarith [show Kmax = (4 * c / Real.pi) ^ 2 + 1 from rfl]
      refine cancel_pos_ne_top_right hRad_ne0 hRad_ne_top ?_
      rw [mul_assoc, hI_full_eq, master_full m hm hα_nonneg]
      have htube_le_univ : vol m (tube m (stdPlane m hm) R) * radialGauss m ≤ constU2 m * J0 := by
        rw [← master_univ_vol m hm]
        exact mul_le_mul' (measure_mono (Set.subset_univ _)) le_rfl
      refine le_trans (mul_le_mul' le_rfl htube_le_univ) ?_
      rw [mul_left_comm (ENNReal.ofReal rho0) (constU2 m)]
      refine mul_le_mul' le_rfl ?_
      have hrho0_le1 : ENNReal.ofReal rho0 ≤ ENNReal.ofReal rho1 :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      refine le_trans (mul_le_mul' hrho0_le1 le_rfl) ?_
      have hpow_le : (Real.sqrt (p * (k : ℝ))) ^ (m - 1) ≤ (Real.sqrt (p * Kmax)) ^ (m - 1) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk_le_Kmax hp_pos.le)) _
      have hinv_ge : ((Real.sqrt (p * Kmax)) ^ (m - 1))⁻¹ ≤
          ((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹ :=
        inv_anti₀ (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) hpow_le
      have hstep : ENNReal.ofReal rho1 * J0 =
          ENNReal.ofReal (((Real.sqrt (p * Kmax)) ^ (m - 1))⁻¹) * Lm := by
        rw [← ENNReal.ofReal_toReal hJ0_ne_top, ← ENNReal.ofReal_toReal hLm_ne_top,
          ← ENNReal.ofReal_mul hrho1_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hs : 0 < (Real.sqrt (p * Kmax)) ^ (m - 1) :=
          pow_pos (Real.sqrt_pos.mpr (by positivity)) _
        simp only [rho1]
        field_simp [hs.ne', hJ0_toReal_pos.ne']
      rw [hstep]
      exact le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv_ge) le_rfl)
        (coneIntegral_lower_bound m hα_ge1)
    · push Not at hR4
      have hRpi : R < Real.pi / 2 := by linarith [Real.pi_pos]
      have htan_pos : 0 < Real.tan R := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hR_pos (by linarith [Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi⟩)
      have htan_ub : Real.tan R ≤ 2 * c / Real.sqrt (k : ℝ) := by
        have h1 : Real.tan R ≤ 2 * R := tan_le_two_mul hR_pos.le hR4
        have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
        have h2 : R ≤ c / Real.sqrt (k : ℝ) := by
          rw [hR_eq]
          exact div_le_div_of_nonneg_left hc_pos.le hsqrt_k_pos (Real.sqrt_le_sqrt (k_le_lam m hm hk))
        calc Real.tan R ≤ 2 * R := h1
          _ ≤ 2 * (c / Real.sqrt (k : ℝ)) := by linarith
          _ = 2 * c / Real.sqrt (k : ℝ) := by ring
      refine cancel_pos_ne_top_right hRad_ne0 hRad_ne_top ?_
      rw [mul_assoc, master_tube_vol m hm hR_pos hRpi, hI_full_eq, master_full m hm hα_nonneg,
        mul_left_comm (ENNReal.ofReal rho0) (constU2 m)]
      refine mul_le_mul' le_rfl ?_
      have hrho0_le2 : ENNReal.ofReal rho0 ≤ ENNReal.ofReal rho2 :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      refine le_trans (mul_le_mul' hrho0_le2 (coneIntegral_zero_ball_le m htan_pos)) ?_
      have htan_pow : (Real.tan R) ^ (m - 1) ≤ (2 * c / Real.sqrt (k : ℝ)) ^ (m - 1) :=
        pow_le_pow_left₀ htan_pos.le htan_ub _
      have hprod_le : ENNReal.ofReal rho2 *
            (ENNReal.ofReal ((Real.tan R) ^ (m - 1)) * volume (Metric.ball (0 : Vd m) 1)) ≤
          ENNReal.ofReal (((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹) * Lm := by
        have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
        have hsqrt_p_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
        have hcalc : rho2 * (2 * c / Real.sqrt (k : ℝ)) ^ (m - 1) =
            ((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹ * cLow m := by
          rw [Real.sqrt_mul hp_pos.le, mul_pow, div_pow, mul_inv]
          simp only [rho2]
          have h1 : (2 * c * Real.sqrt p) ^ (m - 1) = (2 * c) ^ (m - 1) * (Real.sqrt p) ^ (m - 1) :=
            mul_pow _ _ _
          rw [h1]
          have h2c : (2 * c) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by positivity)
          have hsp : (Real.sqrt p) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsqrt_p_pos.ne'
          have hsk : (Real.sqrt (k : ℝ)) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsqrt_k_pos.ne'
          field_simp [h2c, hsp, hsk]
        calc ENNReal.ofReal rho2 *
              (ENNReal.ofReal ((Real.tan R) ^ (m - 1)) * volume (Metric.ball (0 : Vd m) 1))
            ≤ ENNReal.ofReal rho2 *
              (ENNReal.ofReal ((2 * c / Real.sqrt (k : ℝ)) ^ (m - 1)) * volume (Metric.ball (0 : Vd m) 1)) :=
              mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal htan_pow) le_rfl)
          _ = ENNReal.ofReal (rho2 * (2 * c / Real.sqrt (k : ℝ)) ^ (m - 1)) *
              volume (Metric.ball (0 : Vd m) 1) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hrho2_pos.le]
          _ = ENNReal.ofReal (((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹ * cLow m) *
              volume (Metric.ball (0 : Vd m) 1) := by rw [hcalc]
          _ = ENNReal.ofReal (((Real.sqrt (p * (k : ℝ))) ^ (m - 1))⁻¹) * Lm := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact le_trans hprod_le (coneIntegral_lower_bound m hα_ge1)
  -- Step C: Apply IsLpLogvinenkoSeredaEigen to the rotated Gaussian beam for W
  let e0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i0 m hm)
  let e1 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ (i1 m hm)
  let u := U e0
  let v := U e1
  have hu : ‖u‖ = 1 := by
    rw [U.norm_map]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 (i0 m hm)
  have hv : ‖v‖ = 1 := by
    rw [U.norm_map]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 (i1 m hm)
  have huv : inner ℝ u v = 0 := by
    rw [U.inner_map_map]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.2 (i0_ne_i1 m hm)
  let f := beamFn m k u v
  have hf_eig : IsEigenfunction m k f := beamFn_isEigenfunction m k u v hu hv huv
  have hf_comp : ∀ z : Sph m, f (sphereHomeo U z) = beamFn0 m hm k z :=
    beamFn_comp_sphereHomeo m hm k U
  have hf_eq : ∀ x : Sph m, f x = beamFn0 m hm k ((sphereHomeo U).symm x) := by
    intro x
    simpa using hf_comp ((sphereHomeo U).symm x)
  have hf_cont : Continuous f := by
    have : f = beamFn0 m hm k ∘ (sphereHomeo U).symm := funext hf_eq
    rw [this]
    exact (continuous_beamFn0 m hm k).comp (sphereHomeo U).symm.continuous
  have hf_norm_le : ∀ x : Sph m, ‖f x‖ ^ p ≤ 1 := by
    intro x
    rw [hf_eq x]
    exact Real.rpow_le_one (norm_nonneg _) (norm_beamFn0_le_one m hm k _) hp_pos.le
  have hf_int : Integrable (fun x : Sph m => ‖f x‖ ^ p) (vol m) := by
    refine Integrable.of_bound (hf_cont.norm.rpow_const (fun _ => Or.inr hp_pos.le)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hf_norm_le x
  have hLS_k := hLS_ineq k hk f hf_eig
  have hmpU := measurePreserving_sphereHomeo U
  have hI_full_rot : ENNReal.ofReal (∫ x : Sph m, ‖f x‖ ^ p ∂(vol m)) = I_full := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 := hmpU.lintegral_map_equiv (fun x : Sph m => ENNReal.ofReal (‖f x‖ ^ p))
      (sphereHomeo U).toMeasurableEquiv
    rw [h1]
    refine lintegral_congr fun z => ?_
    change ENNReal.ofReal (‖f (sphereHomeo U z)‖ ^ p) = ENNReal.ofReal (‖beamFn0 m hm k z‖ ^ p)
    rw [hf_comp z]
  have hI_tail_rot :
      ∫⁻ x in (tube m W R)ᶜ, ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m) = I_tail := by
    have hpre : sphereHomeo U ⁻¹' (tube m W R)ᶜ = (tube m (stdPlane m hm) R)ᶜ := by
      rw [Set.preimage_compl, preimage_tube_sphereHomeo m hm W U hUW R]
    have hmeasT : MeasurableSet (tube m W R)ᶜ := by
      have h1 : (tube m W R)ᶜ = (sphereHomeo U).symm ⁻¹' (tube m (stdPlane m hm) R)ᶜ := by
        ext x
        have := Set.ext_iff.mp hpre ((sphereHomeo U).symm x)
        simpa using this
      rw [h1]
      exact (sphereHomeo U).symm.continuous.measurable (measurableSet_tube_stdPlane m hm hR_pos).compl
    dsimp only [I_tail]
    rw [← lintegral_indicator hmeasT,
      hmpU.lintegral_map_equiv _ (sphereHomeo U).toMeasurableEquiv,
      ← lintegral_indicator (measurableSet_tube_stdPlane m hm hR_pos).compl]
    refine lintegral_congr fun z => ?_
    change (tube m W R)ᶜ.indicator (fun x => ENNReal.ofReal (‖f x‖ ^ p)) (sphereHomeo U z) =
      (tube m (stdPlane m hm) R)ᶜ.indicator (fun z => ENNReal.ofReal (‖beamFn0 m hm k z‖ ^ p)) z
    have hz_iff : sphereHomeo U z ∈ (tube m W R)ᶜ ↔ z ∈ (tube m (stdPlane m hm) R)ᶜ := by
      have := Set.ext_iff.mp hpre z
      simpa using this
    by_cases hz : z ∈ (tube m (stdPlane m hm) R)ᶜ
    · simp only [Set.indicator_of_mem (hz_iff.mpr hz), Set.indicator_of_mem hz, hf_comp z]
    · simp [hz, show sphereHomeo U z ∉ (tube m W R)ᶜ from fun h => hz (hz_iff.mp h)]
  have hvol_rot : vol m (tube m W R) = vol m (tube m (stdPlane m hm) R) := by
    rw [← preimage_tube_sphereHomeo m hm W U hUW R]
    exact (hmpU.measure_preimage_emb (sphereHomeo U).measurableEmbedding _).symm
  have hI_full_ne_top : I_full ≠ ⊤ := by
    rw [← hI_full_rot]
    exact ENNReal.ofReal_ne_top
  have hLS_enn : ENNReal.ofReal C * I_full ≤
      ∫⁻ x in A k, ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m) := by
    rw [← hI_full_rot, ← ENNReal.ofReal_mul hC.le,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hLS_k
  have hsplit_A : ∫⁻ x in A k, ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m) ≤
      vol m (A k ∩ tube m W R) + I_tail := by
    have hsubA : A k ⊆ (A k ∩ tube m W R) ∪ (tube m W R)ᶜ := by
      intro x hx
      by_cases hT : x ∈ tube m W R
      · exact Or.inl ⟨hx, hT⟩
      · exact Or.inr hT
    calc ∫⁻ x in A k, ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m)
        ≤ ∫⁻ x in (A k ∩ tube m W R) ∪ (tube m W R)ᶜ,
            ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m) := lintegral_mono_set hsubA
      _ ≤ (∫⁻ x in A k ∩ tube m W R, ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m)) +
            (∫⁻ x in (tube m W R)ᶜ, ENNReal.ofReal (‖f x‖ ^ p) ∂(vol m)) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ _ in A k ∩ tube m W R, (1 : ℝ≥0∞) ∂(vol m)) + I_tail := by
          rw [hI_tail_rot]
          refine add_le_add_left ?_ _
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hf_norm_le x)
      _ = vol m (A k ∩ tube m W R) + I_tail := by rw [setLIntegral_one]
  have hhalf_le : ENNReal.ofReal (C / 2) * I_full ≤ vol m (A k ∩ tube m W R) := by
    have hC_split : ENNReal.ofReal C * I_full =
        ENNReal.ofReal (C / 2) * I_full + ENNReal.ofReal (C / 2) * I_full := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hcomb : ENNReal.ofReal (C / 2) * I_full + ENNReal.ofReal (C / 2) * I_full ≤
        vol m (A k ∩ tube m W R) + ENNReal.ofReal (C / 2) * I_full :=
      calc ENNReal.ofReal (C / 2) * I_full + ENNReal.ofReal (C / 2) * I_full
          = ENNReal.ofReal C * I_full := hC_split.symm
        _ ≤ vol m (A k ∩ tube m W R) + I_tail := le_trans hLS_enn hsplit_A
        _ ≤ vol m (A k ∩ tube m W R) + ENNReal.ofReal (C / 2) * I_full :=
            add_le_add_right htail_bound _
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_full_ne_top)).mp hcomb
  calc ENNReal.ofReal rho * vol m (tube m W R)
      = ENNReal.ofReal (C / 2) * (ENNReal.ofReal rho0 * vol m (tube m (stdPlane m hm) R)) := by
        rw [hvol_rot, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C / 2) * I_full := mul_le_mul' le_rfl hvol_bound
    _ ≤ vol m (A k ∩ tube m W R) := hhalf_le

end OMA.Proof_arxiv_2506_22759_R1_H1

theorem OMA.solution : OMA.R_arxiv_2506_22759_R1.H1 :=
  fun m hm p hp1 _ A _ hLS =>
    OMA.Proof_arxiv_2506_22759_R1_H1.main_proof m hm p hp1 A hLS
