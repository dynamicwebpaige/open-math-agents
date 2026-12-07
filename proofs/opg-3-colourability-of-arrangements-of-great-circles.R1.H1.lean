import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `opg-3-colourability-of-arrangements-of-great-circles.R1`

Proves proper 3-colourability for every arrangement in
`OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1.H1`:

1. **`GL₃(ℝ)` invariance**: Any invertible linear map `L : ℝ³ ≃ₗ[ℝ] ℝ³`, together with any
   permutation of circles and nonzero rescaling of normals, induces an isomorphism of the
   arrangement graph (`OnCircle`, `IsVertex`, `IsArc`) via the normalized adjoint map
   `x ↦ ‖(L⁻¹)* x‖⁻¹ • (L⁻¹)* x`.
2. **All projective conic / moment-curve arrangements for every `k ≥ 3`**:
   For canonical normals `m i = (1, t i, (t i)²)` with `StrictMono t`, every intersection vertex
   of circles `i, j` is uniquely `± ‖v i j‖⁻¹ • v i j` where `v i j = (t i * t j, -(t i + t j), 1)`,
   and `⟪m l, v i j⟫ = (t l - t i) * (t l - t j)`. Pure linear-algebraic convex combinations
   characterize all arcs (`IsArc`) without trigonometry: same-hemisphere arcs connect consecutive
   indices in `Fin k \ {i}`, and opposite-hemisphere arcs connect `{min_i, max_i}`. Explicit
   closed-form 3-colourings by `k mod 3` (`0`, `1` antipodal; `2` hemispheric) properly 3-colour
   every such arrangement for all `k ≥ 3`.
3. **All general-position arrangements with `3 ≤ k ≤ 5`**:
   Every triple, quadruple, or quintuple of normals in general position in `ℝ³` lies on a
   nondegenerate quadratic cone and is explicitly mapped into a moment-curve arrangement by a
   `GL₃(ℝ)` equivalence constructed via Lagrange interpolation, reducing immediately to (1) + (2).
-/

namespace OMAProof.GreatCircles

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Basic `EuclideanSpace ℝ (Fin 3)` utilities -/

private lemma ext_E {x y : E}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) (h2 : x.ofLp 2 = y.ofLp 2) :
    x = y := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma inner_eq_sum (x y : E) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma isArc_symm {k : ℕ} {n : Fin k → E} {p q : E} (h : IsArc n p q) :
    IsArc n q p := by
  rcases h with ⟨hpq, hanti, i, hp, hq, hno⟩
  refine ⟨hpq.symm, fun h' => hanti (by rw [h', neg_neg]), i, hq, hp, ?_⟩
  rintro r hrv hrc ⟨a, b, ha, hb, hr⟩
  exact hno r hrv hrc ⟨b, a, hb, ha, by rw [hr, add_comm]⟩

/-! ### Section 2: `GL₃(ℝ)` transport of 3-colourings -/

private lemma adjoint_left_inv (L : E ≃ₗ[ℝ] E) (y : E) :
    LinearMap.adjoint L.symm.toLinearMap (LinearMap.adjoint L.toLinearMap y) = y := by
  set d := LinearMap.adjoint L.symm.toLinearMap (LinearMap.adjoint L.toLinearMap y) - y
  have hd : inner ℝ d d = 0 := by
    rw [inner_sub_right, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    simp [sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)

private lemma adjoint_right_inv (L : E ≃ₗ[ℝ] E) (x : E) :
    LinearMap.adjoint L.toLinearMap (LinearMap.adjoint L.symm.toLinearMap x) = x := by
  simpa using adjoint_left_inv L.symm x

private lemma colorable_of_linearEquiv {k : ℕ} {n m : Fin k → E}
    (L : E ≃ₗ[ℝ] E) (e : Equiv.Perm (Fin k))
    (hscale : ∀ i : Fin k, ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • m i)
    (hm : ∃ c : E → Fin 3, ∀ p q, IsVertex m p → IsVertex m q → IsArc m p q → c p ≠ c q) :
    ∃ c : E → Fin 3, ∀ p q, IsVertex n p → IsVertex n q → IsArc n p q → c p ≠ c q := by
  rcases hm with ⟨c, hc⟩
  let T : E →ₗ[ℝ] E := LinearMap.adjoint L.symm.toLinearMap
  let S : E →ₗ[ℝ] E := LinearMap.adjoint L.toLinearMap
  have hTS : ∀ y, T (S y) = y := adjoint_left_inv L
  have hST : ∀ x, S (T x) = x := adjoint_right_inv L
  have hT_ne : ∀ {x : E}, x ≠ 0 → T x ≠ 0 := fun {x} hx h0 => hx (by rw [← hST x, h0, map_zero])
  have hS_ne : ∀ {y : E}, y ≠ 0 → S y ≠ 0 := fun {y} hy h0 => hy (by rw [← hTS y, h0, map_zero])
  let Φ : E → E := fun x => (‖T x‖)⁻¹ • T x
  let Ψ : E → E := fun y => (‖S y‖)⁻¹ • S y
  have hnormΦ : ∀ {x : E}, x ≠ 0 → ‖Φ x‖ = 1 := by
    intro x hx
    have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr (hT_ne hx)
    simp only [Φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hnormΨ : ∀ {y : E}, y ≠ 0 → ‖Ψ y‖ = 1 := by
    intro y hy
    have hpos : 0 < ‖S y‖ := norm_pos_iff.mpr (hS_ne hy)
    simp only [Ψ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hΦ_neg : ∀ x, Φ (-x) = -Φ x := by
    intro x
    simp [Φ, map_neg, norm_neg, smul_neg]
  have hΨΦ : ∀ {x : E}, ‖x‖ = 1 → Ψ (Φ x) = x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
    have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr (hT_ne hx0)
    have hSΦ : S (Φ x) = (‖T x‖)⁻¹ • x := by
      simp only [Φ, map_smul, hST]
    have hnSΦ : ‖S (Φ x)‖ = (‖T x‖)⁻¹ := by
      rw [hSΦ, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    rw [show Ψ (Φ x) = (‖S (Φ x)‖)⁻¹ • S (Φ x) from rfl, hnSΦ, hSΦ, inv_inv, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
  have hΦΨ : ∀ {y : E}, ‖y‖ = 1 → Φ (Ψ y) = y := by
    intro y hy
    have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
    have hpos : 0 < ‖S y‖ := norm_pos_iff.mpr (hS_ne hy0)
    have hTΨ : T (Ψ y) = (‖S y‖)⁻¹ • y := by
      simp only [Ψ, map_smul, hTS]
    have hnTΨ : ‖T (Ψ y)‖ = (‖S y‖)⁻¹ := by
      rw [hTΨ, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    rw [show Φ (Ψ y) = (‖T (Ψ y)‖)⁻¹ • T (Ψ y) from rfl, hnTΨ, hTΨ, inv_inv, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
  have honCircle_iff : ∀ {x : E}, ‖x‖ = 1 → ∀ i : Fin k,
      OnCircle (m i) (Φ x) ↔ OnCircle (n (e i)) x := by
    intro x hx i
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
    have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr (hT_ne hx0)
    rcases hscale i with ⟨α, hα, hLeq⟩
    have hneq : n (e i) = α • L.symm (m i) := by
      have h1 := congrArg L.symm hLeq
      simpa using h1
    have hinner1 : inner ℝ (n (e i)) x = α * inner ℝ (m i) (T x) := by
      rw [hneq, inner_smul_left]
      simp only [conj_trivial, T, LinearMap.adjoint_inner_right, LinearEquiv.coe_coe]
    have hinner2 : inner ℝ (m i) (Φ x) = (‖T x‖)⁻¹ * inner ℝ (m i) (T x) := by
      simp only [Φ, inner_smul_right]
    constructor
    · rintro ⟨_, h0⟩
      refine ⟨hx, ?_⟩
      rw [hinner1]
      rw [hinner2, mul_eq_zero] at h0
      rcases h0 with hinv | htx
      · exfalso
        exact ne_of_gt (inv_pos.mpr hpos) hinv
      · rw [htx, mul_zero]
    · rintro ⟨_, h0⟩
      refine ⟨hnormΦ hx0, ?_⟩
      rw [hinner2]
      rw [hinner1, mul_eq_zero] at h0
      rcases h0 with hα0 | htx
      · exact absurd hα0 hα
      · rw [htx, mul_zero]
  have hisVertexΦ : ∀ {x : E}, IsVertex n x → IsVertex m (Φ x) := by
    rintro x ⟨i, j, hij, hi, hj⟩
    refine ⟨e.symm i, e.symm j, fun h => hij (e.symm.injective h), ?_, ?_⟩
    · exact (honCircle_iff hi.1 (e.symm i)).mpr (by simpa using hi)
    · exact (honCircle_iff hj.1 (e.symm j)).mpr (by simpa using hj)
  have hisVertexΨ : ∀ {y : E}, IsVertex m y → IsVertex n (Ψ y) := by
    rintro y ⟨i, j, hij, hi, hj⟩
    have hy0 : y ≠ 0 := fun h0 => by have h1 := hi.1; simp [h0] at h1
    have hnΨ : ‖Ψ y‖ = 1 := hnormΨ hy0
    refine ⟨e i, e j, fun h => hij (e.injective h), ?_, ?_⟩
    · exact (honCircle_iff hnΨ i).mp (by rw [hΦΨ hi.1]; exact hi)
    · exact (honCircle_iff hnΨ j).mp (by rw [hΦΨ hj.1]; exact hj)
  have hisArcΦ : ∀ {p q : E}, IsArc n p q → IsArc m (Φ p) (Φ q) := by
    rintro p q ⟨hpq, hanti, i₀, hp, hq, hno⟩
    have hp0 : p ≠ 0 := fun h0 => by have h1 := hp.1; simp [h0] at h1
    have hq0 : q ≠ 0 := fun h0 => by have h1 := hq.1; simp [h0] at h1
    refine ⟨?_, ?_, e.symm i₀,
      (honCircle_iff hp.1 (e.symm i₀)).mpr (by simpa using hp),
      (honCircle_iff hq.1 (e.symm i₀)).mpr (by simpa using hq), ?_⟩
    · intro heq
      apply hpq
      rw [← hΨΦ hp.1, ← hΨΦ hq.1, heq]
    · intro heq
      apply hanti
      have hnp : ‖-p‖ = 1 := by rw [norm_neg, hp.1]
      rw [← hΨΦ hq.1, ← hΨΦ hnp, hΦ_neg, heq]
    · rintro r' hr'v hr'c ⟨a, b, ha, hb, hr'eq⟩
      have hr'0 : r' ≠ 0 := fun h0 => by have h1 := hr'c.1; simp [h0] at h1
      have hSr'pos : 0 < ‖S r'‖ := norm_pos_iff.mpr (hS_ne hr'0)
      have hTppos : 0 < ‖T p‖ := norm_pos_iff.mpr (hT_ne hp0)
      have hTqpos : 0 < ‖T q‖ := norm_pos_iff.mpr (hT_ne hq0)
      have hr_v : IsVertex n (Ψ r') := hisVertexΨ hr'v
      have hr_c : OnCircle (n i₀) (Ψ r') := by
        have h1 := (honCircle_iff (hnormΨ hr'0) (e.symm i₀)).mp (by rw [hΦΨ hr'c.1]; exact hr'c)
        simpa using h1
      have hSr'_eq : S r' = (a * (‖T p‖)⁻¹) • p + (b * (‖T q‖)⁻¹) • q := by
        rw [hr'eq, map_add, map_smul, map_smul]
        simp only [Φ, map_smul, hST, smul_smul]
      have hr_eq : Ψ r' =
          ((‖S r'‖)⁻¹ * (a * (‖T p‖)⁻¹)) • p + ((‖S r'‖)⁻¹ * (b * (‖T q‖)⁻¹)) • q := by
        simp only [Ψ, hSr'_eq, smul_add, smul_smul]
      exact hno (Ψ r') hr_v hr_c
        ⟨(‖S r'‖)⁻¹ * (a * (‖T p‖)⁻¹), (‖S r'‖)⁻¹ * (b * (‖T q‖)⁻¹),
          mul_pos (inv_pos.mpr hSr'pos) (mul_pos ha (inv_pos.mpr hTppos)),
          mul_pos (inv_pos.mpr hSr'pos) (mul_pos hb (inv_pos.mpr hTqpos)), hr_eq⟩
  exact ⟨fun x => c (Φ x), fun p q hp hq harc => hc (Φ p) (Φ q) (hisVertexΦ hp) (hisVertexΦ hq)
    (hisArcΦ harc)⟩

/-! ### Section 3: Canonical moment-curve arrangement geometry -/

private def mom {k : ℕ} (t : Fin k → ℝ) (i : Fin k) : E :=
  WithLp.toLp 2 ![1, t i, (t i) ^ 2]

private def crossVec {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) : E :=
  WithLp.toLp 2 ![t i * t j, -(t i + t j), 1]

private lemma crossVec_comm {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    crossVec t i j = crossVec t j i := by
  apply ext_E <;> simp [crossVec] <;> ring

private lemma crossVec_ne_zero {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    crossVec t i j ≠ 0 := by
  intro h
  have h2 : (crossVec t i j).ofLp 2 = (0 : E).ofLp 2 := congrArg (fun v : E => v.ofLp 2) h
  simp [crossVec] at h2

private lemma norm_crossVec_pos {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    0 < ‖crossVec t i j‖ :=
  norm_pos_iff.mpr (crossVec_ne_zero t i j)

private lemma inner_mom_crossVec {k : ℕ} (t : Fin k → ℝ) (l i j : Fin k) :
    inner ℝ (mom t l) (crossVec t i j) = (t l - t i) * (t l - t j) := by
  rw [inner_eq_sum]
  simp [mom, crossVec]
  ring

private noncomputable def unitPt {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) : E :=
  (‖crossVec t i j‖)⁻¹ • crossVec t i j

private lemma unitPt_comm {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    unitPt t i j = unitPt t j i := by
  simp [unitPt, crossVec_comm]

private lemma norm_unitPt {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    ‖unitPt t i j‖ = 1 := by
  have hpos := norm_crossVec_pos t i j
  simp only [unitPt, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private noncomputable def signedPt {k : ℕ} (t : Fin k → ℝ) (pos : Bool) (i j : Fin k) : E :=
  if pos then unitPt t i j else -unitPt t i j

private lemma signedPt_comm {k : ℕ} (t : Fin k → ℝ) (pos : Bool) (i j : Fin k) :
    signedPt t pos i j = signedPt t pos j i := by
  cases pos <;> simp [signedPt, unitPt_comm]

private lemma norm_signedPt {k : ℕ} (t : Fin k → ℝ) (pos : Bool) (i j : Fin k) :
    ‖signedPt t pos i j‖ = 1 := by
  cases pos <;> simp [signedPt, norm_unitPt]

private lemma signedPt_ofLp_two_pos {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    0 < (signedPt t true i j).ofLp 2 := by
  have hpos := norm_crossVec_pos t i j
  change 0 < (‖crossVec t i j‖)⁻¹ * 1
  rw [mul_one]
  exact inv_pos.mpr hpos

private lemma signedPt_ofLp_two_neg {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    (signedPt t false i j).ofLp 2 < 0 := by
  have hpos := norm_crossVec_pos t i j
  change -((‖crossVec t i j‖)⁻¹ * 1) < 0
  rw [mul_one]
  linarith [inv_pos.mpr hpos]

private lemma onCircle_signedPt_iff {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (pos : Bool) (l i j : Fin k) :
    OnCircle (mom t l) (signedPt t pos i j) ↔ l = i ∨ l = j := by
  have hpos := norm_crossVec_pos t i j
  have hinv_ne : (‖crossVec t i j‖)⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr hpos)
  constructor
  · rintro ⟨_, h0⟩
    have hprod : (t l - t i) * (t l - t j) = 0 := by
      cases pos
      · simp only [signedPt, Bool.false_eq_true, ↓reduceIte, inner_neg_right, neg_eq_zero,
          unitPt, inner_smul_right, inner_mom_crossVec] at h0
        exact (mul_eq_zero.mp h0).resolve_left hinv_ne
      · simp only [signedPt, ↓reduceIte, unitPt, inner_smul_right, inner_mom_crossVec] at h0
        exact (mul_eq_zero.mp h0).resolve_left hinv_ne
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (ht.injective (sub_eq_zero.mp h1))
    · exact Or.inr (ht.injective (sub_eq_zero.mp h2))
  · intro h
    refine ⟨norm_signedPt t pos i j, ?_⟩
    have hprod : (t l - t i) * (t l - t j) = 0 := by
      rcases h with rfl | rfl <;> ring
    cases pos
    · simp [signedPt, unitPt, inner_smul_right, inner_mom_crossVec, hprod]
    · simp [signedPt, unitPt, inner_smul_right, inner_mom_crossVec, hprod]

private lemma isVertex_signedPt {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (pos : Bool) {i j : Fin k} (hne : i ≠ j) :
    IsVertex (mom t) (signedPt t pos i j) :=
  ⟨i, j, hne, (onCircle_signedPt_iff ht pos i i j).mpr (Or.inl rfl),
    (onCircle_signedPt_iff ht pos j i j).mpr (Or.inr rfl)⟩

private lemma vertex_eq_signedPt {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    {i j : Fin k} (hne : i ≠ j) {x : E}
    (hi : OnCircle (mom t i) x) (hj : OnCircle (mom t j) x) :
    ∃ pos : Bool, x = signedPt t pos i j := by
  have hi0 : x.ofLp 0 + t i * x.ofLp 1 + (t i) ^ 2 * x.ofLp 2 = 0 := by
    have h := hi.2
    rw [inner_eq_sum] at h
    simp only [mom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have hj0 : x.ofLp 0 + t j * x.ofLp 1 + (t j) ^ 2 * x.ofLp 2 = 0 := by
    have h := hj.2
    rw [inner_eq_sum] at h
    simp only [mom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have htdiff : t i - t j ≠ 0 := sub_ne_zero.mpr (fun h => hne (ht.injective h))
  have h1 : x.ofLp 1 = -(t i + t j) * x.ofLp 2 := by
    have hmul : (t i - t j) * (x.ofLp 1 + (t i + t j) * x.ofLp 2) = 0 := by
      linear_combination hi0 - hj0
    have hsum : x.ofLp 1 + (t i + t j) * x.ofLp 2 = 0 := (mul_eq_zero.mp hmul).resolve_left htdiff
    linarith
  have h0 : x.ofLp 0 = (t i * t j) * x.ofLp 2 := by
    linear_combination hi0 - t i * h1
  have hxeq : x = (x.ofLp 2) • crossVec t i j := by
    apply ext_E
    · change x.ofLp 0 = x.ofLp 2 * (t i * t j)
      linarith
    · change x.ofLp 1 = x.ofLp 2 * -(t i + t j)
      linarith
    · change x.ofLp 2 = x.ofLp 2 * 1
      ring
  have habs : |x.ofLp 2| = (‖crossVec t i j‖)⁻¹ := by
    have hn : ‖x‖ = |x.ofLp 2| * ‖crossVec t i j‖ := by
      calc ‖x‖ = ‖(x.ofLp 2) • crossVec t i j‖ := congrArg norm hxeq
        _ = |x.ofLp 2| * ‖crossVec t i j‖ := by rw [norm_smul, Real.norm_eq_abs]
    rw [hi.1] at hn
    exact eq_inv_of_mul_eq_one_left hn.symm
  rcases eq_or_eq_neg_of_abs_eq habs with h2 | h2
  · refine ⟨true, ?_⟩
    rw [hxeq, h2]
    rfl
  · refine ⟨false, ?_⟩
    rw [hxeq, h2, neg_smul]
    rfl

private lemma signedPt_injective {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    {pos₁ pos₂ : Bool} {lo₁ hi₁ lo₂ hi₂ : Fin k}
    (hlt₁ : lo₁ < hi₁) (hlt₂ : lo₂ < hi₂)
    (heq : signedPt t pos₁ lo₁ hi₁ = signedPt t pos₂ lo₂ hi₂) :
    pos₁ = pos₂ ∧ lo₁ = lo₂ ∧ hi₁ = hi₂ := by
  have hpos : pos₁ = pos₂ := by
    cases pos₁ <;> cases pos₂
    · rfl
    · exfalso
      have h1 := signedPt_ofLp_two_neg t lo₁ hi₁
      have h2 := signedPt_ofLp_two_pos t lo₂ hi₂
      rw [heq] at h1
      linarith
    · exfalso
      have h1 := signedPt_ofLp_two_pos t lo₁ hi₁
      have h2 := signedPt_ofLp_two_neg t lo₂ hi₂
      rw [heq] at h1
      linarith
    · rfl
  have hlo : lo₁ = lo₂ ∨ lo₁ = hi₂ := by
    have h1 : OnCircle (mom t lo₁) (signedPt t pos₁ lo₁ hi₁) :=
      (onCircle_signedPt_iff ht pos₁ lo₁ lo₁ hi₁).mpr (Or.inl rfl)
    rw [heq] at h1
    exact (onCircle_signedPt_iff ht pos₂ lo₁ lo₂ hi₂).mp h1
  have hhi : hi₁ = lo₂ ∨ hi₁ = hi₂ := by
    have h1 : OnCircle (mom t hi₁) (signedPt t pos₁ lo₁ hi₁) :=
      (onCircle_signedPt_iff ht pos₁ hi₁ lo₁ hi₁).mpr (Or.inr rfl)
    rw [heq] at h1
    exact (onCircle_signedPt_iff ht pos₂ hi₁ lo₂ hi₂).mp h1
  refine ⟨hpos, ?_, ?_⟩ <;>
    rcases hlo with rfl | rfl <;> rcases hhi with h | h <;>
    simp only [Fin.ext_iff] at h ⊢ <;>
    have h1 := hlt₁ <;> have h2 := hlt₂ <;>
    simp only [Fin.lt_def] at h1 h2 <;> omega

/-! ### Section 4: Pure linear-algebraic `IsArc` characterization on `mom t` -/

private lemma crossVec_between {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (i : Fin k) {j₁ j₂ j₃ : Fin k} (h13 : j₁ < j₃) (h32 : j₃ < j₂) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      crossVec t i j₃ = a • crossVec t i j₁ + b • crossVec t i j₂ := by
  have h12 : j₁ < j₂ := lt_trans h13 h32
  have ht13 : t j₁ < t j₃ := ht h13
  have ht32 : t j₃ < t j₂ := ht h32
  have ht12 : t j₁ < t j₂ := ht h12
  have hden : t j₂ - t j₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht12)
  refine ⟨(t j₂ - t j₃) / (t j₂ - t j₁), (t j₃ - t j₁) / (t j₂ - t j₁),
    div_pos (sub_pos.mpr ht32) (sub_pos.mpr ht12),
    div_pos (sub_pos.mpr ht13) (sub_pos.mpr ht12), ?_⟩
  apply ext_E
  · change t i * t j₃ =
      (t j₂ - t j₃) / (t j₂ - t j₁) * (t i * t j₁) +
      (t j₃ - t j₁) / (t j₂ - t j₁) * (t i * t j₂)
    field_simp [hden]; ring
  · change -(t i + t j₃) =
      (t j₂ - t j₃) / (t j₂ - t j₁) * -(t i + t j₁) +
      (t j₃ - t j₁) / (t j₂ - t j₁) * -(t i + t j₂)
    field_simp [hden]; ring
  · change (1 : ℝ) =
      (t j₂ - t j₃) / (t j₂ - t j₁) * 1 +
      (t j₃ - t j₁) / (t j₂ - t j₁) * 1
    field_simp [hden]; ring

private lemma crossVec_above_opp {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (i : Fin k) {j₁ j₂ j₃ : Fin k} (h21 : j₂ < j₁) (h13 : j₁ < j₃) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      crossVec t i j₃ = a • crossVec t i j₁ + b • (-crossVec t i j₂) := by
  have ht21 : t j₂ < t j₁ := ht h21
  have ht13 : t j₁ < t j₃ := ht h13
  have ht23 : t j₂ < t j₃ := lt_trans ht21 ht13
  have hden : t j₁ - t j₂ ≠ 0 := ne_of_gt (sub_pos.mpr ht21)
  refine ⟨(t j₃ - t j₂) / (t j₁ - t j₂), (t j₃ - t j₁) / (t j₁ - t j₂),
    div_pos (sub_pos.mpr ht23) (sub_pos.mpr ht21),
    div_pos (sub_pos.mpr ht13) (sub_pos.mpr ht21), ?_⟩
  apply ext_E
  · change t i * t j₃ =
      (t j₃ - t j₂) / (t j₁ - t j₂) * (t i * t j₁) +
      (t j₃ - t j₁) / (t j₁ - t j₂) * -(t i * t j₂)
    field_simp [hden]; ring
  · change -(t i + t j₃) =
      (t j₃ - t j₂) / (t j₁ - t j₂) * -(t i + t j₁) +
      (t j₃ - t j₁) / (t j₁ - t j₂) * -(-(t i + t j₂))
    field_simp [hden]; ring
  · change (1 : ℝ) =
      (t j₃ - t j₂) / (t j₁ - t j₂) * 1 +
      (t j₃ - t j₁) / (t j₁ - t j₂) * -(1 : ℝ)
    field_simp [hden]; ring

private lemma neg_crossVec_below_opp {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (i : Fin k) {j₁ j₂ j₃ : Fin k} (h32 : j₃ < j₂) (h21 : j₂ < j₁) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      -crossVec t i j₃ = a • crossVec t i j₁ + b • (-crossVec t i j₂) := by
  have ht32 : t j₃ < t j₂ := ht h32
  have ht21 : t j₂ < t j₁ := ht h21
  have ht31 : t j₃ < t j₁ := lt_trans ht32 ht21
  have hden : t j₁ - t j₂ ≠ 0 := ne_of_gt (sub_pos.mpr ht21)
  refine ⟨(t j₂ - t j₃) / (t j₁ - t j₂), (t j₁ - t j₃) / (t j₁ - t j₂),
    div_pos (sub_pos.mpr ht32) (sub_pos.mpr ht21),
    div_pos (sub_pos.mpr ht31) (sub_pos.mpr ht21), ?_⟩
  apply ext_E
  · change -(t i * t j₃) =
      (t j₂ - t j₃) / (t j₁ - t j₂) * (t i * t j₁) +
      (t j₁ - t j₃) / (t j₁ - t j₂) * -(t i * t j₂)
    field_simp [hden]; ring
  · change -(-(t i + t j₃)) =
      (t j₂ - t j₃) / (t j₁ - t j₂) * -(t i + t j₁) +
      (t j₁ - t j₃) / (t j₁ - t j₂) * -(-(t i + t j₂))
    field_simp [hden]; ring
  · change -(1 : ℝ) =
      (t j₂ - t j₃) / (t j₁ - t j₂) * 1 +
      (t j₁ - t j₃) / (t j₁ - t j₂) * -(1 : ℝ)
    field_simp [hden]; ring

private lemma crossVec_below_opp2 {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (i : Fin k) {j₁ j₂ j₃ : Fin k} (h31 : j₃ < j₁) (h12 : j₁ < j₂) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      crossVec t i j₃ = a • crossVec t i j₁ + b • (-crossVec t i j₂) := by
  have ht31 : t j₃ < t j₁ := ht h31
  have ht12 : t j₁ < t j₂ := ht h12
  have ht32 : t j₃ < t j₂ := lt_trans ht31 ht12
  have hden : t j₂ - t j₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht12)
  refine ⟨(t j₂ - t j₃) / (t j₂ - t j₁), (t j₁ - t j₃) / (t j₂ - t j₁),
    div_pos (sub_pos.mpr ht32) (sub_pos.mpr ht12),
    div_pos (sub_pos.mpr ht31) (sub_pos.mpr ht12), ?_⟩
  apply ext_E
  · change t i * t j₃ =
      (t j₂ - t j₃) / (t j₂ - t j₁) * (t i * t j₁) +
      (t j₁ - t j₃) / (t j₂ - t j₁) * -(t i * t j₂)
    field_simp [hden]; ring
  · change -(t i + t j₃) =
      (t j₂ - t j₃) / (t j₂ - t j₁) * -(t i + t j₁) +
      (t j₁ - t j₃) / (t j₂ - t j₁) * -(-(t i + t j₂))
    field_simp [hden]; ring
  · change (1 : ℝ) =
      (t j₂ - t j₃) / (t j₂ - t j₁) * 1 +
      (t j₁ - t j₃) / (t j₂ - t j₁) * -(1 : ℝ)
    field_simp [hden]; ring

private lemma neg_crossVec_above_opp2 {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (i : Fin k) {j₁ j₂ j₃ : Fin k} (h12 : j₁ < j₂) (h23 : j₂ < j₃) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      -crossVec t i j₃ = a • crossVec t i j₁ + b • (-crossVec t i j₂) := by
  have ht12 : t j₁ < t j₂ := ht h12
  have ht23 : t j₂ < t j₃ := ht h23
  have ht13 : t j₁ < t j₃ := lt_trans ht12 ht23
  have hden : t j₂ - t j₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht12)
  refine ⟨(t j₃ - t j₂) / (t j₂ - t j₁), (t j₃ - t j₁) / (t j₂ - t j₁),
    div_pos (sub_pos.mpr ht23) (sub_pos.mpr ht12),
    div_pos (sub_pos.mpr ht13) (sub_pos.mpr ht12), ?_⟩
  apply ext_E
  · change -(t i * t j₃) =
      (t j₃ - t j₂) / (t j₂ - t j₁) * (t i * t j₁) +
      (t j₃ - t j₁) / (t j₂ - t j₁) * -(t i * t j₂)
    field_simp [hden]; ring
  · change -(-(t i + t j₃)) =
      (t j₃ - t j₂) / (t j₂ - t j₁) * -(t i + t j₁) +
      (t j₃ - t j₁) / (t j₂ - t j₁) * -(-(t i + t j₂))
    field_simp [hden]; ring
  · change -(1 : ℝ) =
      (t j₃ - t j₂) / (t j₂ - t j₁) * 1 +
      (t j₃ - t j₁) / (t j₂ - t j₁) * -(1 : ℝ)
    field_simp [hden]; ring

private lemma pos_comb_signedPt_of_crossVec {k : ℕ} (t : Fin k → ℝ)
    (s₃ s₁ s₂ : Bool) (i j₁ j₂ j₃ : Fin k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : (if s₃ then crossVec t i j₃ else -crossVec t i j₃) =
      a • (if s₁ then crossVec t i j₁ else -crossVec t i j₁) +
      b • (if s₂ then crossVec t i j₂ else -crossVec t i j₂)) :
    ∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧
      signedPt t s₃ i j₃ = a' • signedPt t s₁ i j₁ + b' • signedPt t s₂ i j₂ := by
  have hn1 := norm_crossVec_pos t i j₁
  have hn2 := norm_crossVec_pos t i j₂
  have hn3 := norm_crossVec_pos t i j₃
  refine ⟨(‖crossVec t i j₃‖)⁻¹ * a * ‖crossVec t i j₁‖,
    (‖crossVec t i j₃‖)⁻¹ * b * ‖crossVec t i j₂‖,
    mul_pos (mul_pos (inv_pos.mpr hn3) ha) hn1,
    mul_pos (mul_pos (inv_pos.mpr hn3) hb) hn2, ?_⟩
  have hscale : ∀ (s : Bool) (j : Fin k),
      signedPt t s i j = (‖crossVec t i j‖)⁻¹ • (if s then crossVec t i j else -crossVec t i j) := by
    intro s j
    cases s <;> simp [signedPt, unitPt, smul_neg]
  rw [hscale s₃ j₃, hscale s₁ j₁, hscale s₂ j₂, heq, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  congr 1
  · congr 1
    field_simp [ne_of_gt hn1, ne_of_gt hn3]
  · congr 1
    field_simp [ne_of_gt hn2, ne_of_gt hn3]

private lemma arc_same_hemi_adj {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    {i j₁ j₂ : Fin k} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (h12 : j₁ ≠ j₂) (pos : Bool)
    (hno : ∀ r, IsVertex (mom t) r → OnCircle (mom t i) r →
      ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        r = a • signedPt t pos i j₁ + b • signedPt t pos i j₂) :
    j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val ∨
      (j₁.val + 1 = i.val ∧ i.val + 1 = j₂.val) ∨
      (j₂.val + 1 = i.val ∧ i.val + 1 = j₁.val) := by
  have hno_between : ∀ j₃ : Fin k, j₃ ≠ i →
      ¬ (j₁ < j₃ ∧ j₃ < j₂) ∧ ¬ (j₂ < j₃ ∧ j₃ < j₁) := by
    intro j₃ hj₃
    constructor
    · rintro ⟨h13, h32⟩
      rcases crossVec_between ht i h13 h32 with ⟨a, b, ha, hb, heq⟩
      have heq' : (if pos then crossVec t i j₃ else -crossVec t i j₃) =
          a • (if pos then crossVec t i j₁ else -crossVec t i j₁) +
          b • (if pos then crossVec t i j₂ else -crossVec t i j₂) := by
        cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte, heq, neg_add, smul_neg]
        · simpa using heq
      rcases pos_comb_signedPt_of_crossVec t pos pos pos i j₁ j₂ j₃ ha hb heq' with
        ⟨a', b', ha', hb', hr⟩
      exact hno (signedPt t pos i j₃) (isVertex_signedPt ht pos hj₃.symm)
        ((onCircle_signedPt_iff ht pos i i j₃).mpr (Or.inl rfl)) ⟨a', b', ha', hb', hr⟩
    · rintro ⟨h23, h31⟩
      rcases crossVec_between ht i h23 h31 with ⟨a, b, ha, hb, heq⟩
      have heq' : (if pos then crossVec t i j₃ else -crossVec t i j₃) =
          b • (if pos then crossVec t i j₁ else -crossVec t i j₁) +
          a • (if pos then crossVec t i j₂ else -crossVec t i j₂) := by
        cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte, heq, neg_add, smul_neg, add_comm]
        · simpa [add_comm] using heq
      rcases pos_comb_signedPt_of_crossVec t pos pos pos i j₁ j₂ j₃ hb ha heq' with
        ⟨a', b', ha', hb', hr⟩
      exact hno (signedPt t pos i j₃) (isVertex_signedPt ht pos hj₃.symm)
        ((onCircle_signedPt_iff ht pos i i j₃).mpr (Or.inl rfl)) ⟨a', b', ha', hb', hr⟩
  by_contra hnot
  have hne1 : j₁.val ≠ i.val := fun h => hj₁ (Fin.ext h)
  have hne2 : j₂.val ≠ i.val := fun h => hj₂ (Fin.ext h)
  have hne12 : j₁.val ≠ j₂.val := fun h => h12 (Fin.ext h)
  by_cases hlt : j₁.val < j₂.val
  · by_cases h1 : j₁.val + 1 = i.val
    · have hlt2 : j₁.val + 2 < j₂.val := by omega
      let j₃ : Fin k := ⟨j₁.val + 2, by omega⟩
      have hj₃ : j₃ ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j₃] at this; omega
      exact (hno_between j₃ hj₃).1 ⟨by simp [Fin.lt_def, j₃], by simp [Fin.lt_def, j₃]; omega⟩
    · have hlt1 : j₁.val + 1 < j₂.val := by omega
      let j₃ : Fin k := ⟨j₁.val + 1, by omega⟩
      have hj₃ : j₃ ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j₃] at this; omega
      exact (hno_between j₃ hj₃).1 ⟨by simp [Fin.lt_def, j₃], by simp [Fin.lt_def, j₃]; omega⟩
  · by_cases h1 : j₂.val + 1 = i.val
    · have hlt2 : j₂.val + 2 < j₁.val := by omega
      let j₃ : Fin k := ⟨j₂.val + 2, by omega⟩
      have hj₃ : j₃ ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j₃] at this; omega
      exact (hno_between j₃ hj₃).2 ⟨by simp [Fin.lt_def, j₃], by simp [Fin.lt_def, j₃]; omega⟩
    · have hlt1 : j₂.val + 1 < j₁.val := by omega
      let j₃ : Fin k := ⟨j₂.val + 1, by omega⟩
      have hj₃ : j₃ ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j₃] at this; omega
      exact (hno_between j₃ hj₃).2 ⟨by simp [Fin.lt_def, j₃], by simp [Fin.lt_def, j₃]; omega⟩

private lemma arc_opp_hemi_seam {k : ℕ} (hk : 3 ≤ k) {t : Fin k → ℝ} (ht : StrictMono t)
    {i j₁ j₂ : Fin k} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (h12 : j₁ ≠ j₂)
    (hno : ∀ r, IsVertex (mom t) r → OnCircle (mom t i) r →
      ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        r = a • signedPt t true i j₁ + b • signedPt t false i j₂) :
    (j₁.val = (if i.val = k - 1 then k - 2 else k - 1) ∧
        j₂.val = (if i.val = 0 then 1 else 0)) ∨
    (j₁.val = (if i.val = 0 then 1 else 0) ∧
        j₂.val = (if i.val = k - 1 then k - 2 else k - 1)) := by
  have hne1 : j₁.val ≠ i.val := fun h => hj₁ (Fin.ext h)
  have hne2 : j₂.val ≠ i.val := fun h => hj₂ (Fin.ext h)
  rcases lt_or_gt_of_ne h12 with hlt | hgt
  · right
    constructor
    · by_contra hne_min
      let m : Fin k := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hm_ne : m ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp [m] at this; split_ifs at this <;> omega
      have hm_lt : m < j₁ := by
        simp only [Fin.lt_def, m]
        split_ifs at hne_min ⊢ <;> omega
      rcases crossVec_below_opp2 ht i hm_lt hlt with ⟨a, b, ha, hb, heq⟩
      rcases pos_comb_signedPt_of_crossVec t true true false i j₁ j₂ m ha hb heq with
        ⟨a', b', ha', hb', hr⟩
      exact hno (signedPt t true i m) (isVertex_signedPt ht true hm_ne.symm)
        ((onCircle_signedPt_iff ht true i i m).mpr (Or.inl rfl)) ⟨a', b', ha', hb', hr⟩
    · by_contra hne_max
      let M : Fin k := ⟨if i.val = k - 1 then k - 2 else k - 1, by split_ifs <;> omega⟩
      have hM_ne : M ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp [M] at this; split_ifs at this <;> omega
      have hM_gt : j₂ < M := by
        simp only [Fin.lt_def, M]
        split_ifs at hne_max ⊢ <;> omega
      rcases neg_crossVec_above_opp2 ht i hlt hM_gt with ⟨a, b, ha, hb, heq⟩
      rcases pos_comb_signedPt_of_crossVec t false true false i j₁ j₂ M ha hb heq with
        ⟨a', b', ha', hb', hr⟩
      exact hno (signedPt t false i M) (isVertex_signedPt ht false hM_ne.symm)
        ((onCircle_signedPt_iff ht false i i M).mpr (Or.inl rfl)) ⟨a', b', ha', hb', hr⟩
  · left
    constructor
    · by_contra hne_max
      let M : Fin k := ⟨if i.val = k - 1 then k - 2 else k - 1, by split_ifs <;> omega⟩
      have hM_ne : M ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp [M] at this; split_ifs at this <;> omega
      have hM_gt : j₁ < M := by
        simp only [Fin.lt_def, M]
        split_ifs at hne_max ⊢ <;> omega
      rcases crossVec_above_opp ht i hgt hM_gt with ⟨a, b, ha, hb, heq⟩
      rcases pos_comb_signedPt_of_crossVec t true true false i j₁ j₂ M ha hb heq with
        ⟨a', b', ha', hb', hr⟩
      exact hno (signedPt t true i M) (isVertex_signedPt ht true hM_ne.symm)
        ((onCircle_signedPt_iff ht true i i M).mpr (Or.inl rfl)) ⟨a', b', ha', hb', hr⟩
    · by_contra hne_min
      let m : Fin k := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hm_ne : m ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp [m] at this; split_ifs at this <;> omega
      have hm_lt : m < j₂ := by
        simp only [Fin.lt_def, m]
        split_ifs at hne_min ⊢ <;> omega
      rcases neg_crossVec_below_opp ht i hm_lt hgt with ⟨a, b, ha, hb, heq⟩
      rcases pos_comb_signedPt_of_crossVec t false true false i j₁ j₂ m ha hb heq with
        ⟨a', b', ha', hb', hr⟩
      exact hno (signedPt t false i m) (isVertex_signedPt ht false hm_ne.symm)
        ((onCircle_signedPt_iff ht false i i m).mpr (Or.inl rfl)) ⟨a', b', ha', hb', hr⟩

/-! ### Section 5: Explicit 3-colouring of every moment-curve arrangement (`k ≥ 3`) -/

private def colVal (k : ℕ) (pos : Bool) (lo hi : ℕ) : Fin 3 :=
  if k % 3 = 0 then
    ⟨(lo + hi) % 3, by omega⟩
  else if k % 3 = 1 then
    if 1 ≤ lo then ⟨(lo + hi) % 3, by omega⟩
    else if hi = 1 then ⟨2, by omega⟩
    else if hi = k - 1 then ⟨0, by omega⟩
    else ⟨(hi + 2) % 3, by omega⟩
  else
    if pos then ⟨(lo + hi) % 3, by omega⟩
    else if 1 ≤ lo then ⟨(lo + hi + 1) % 3, by omega⟩
    else if hi = 1 then ⟨0, by omega⟩
    else if hi = k - 1 then ⟨2, by omega⟩
    else ⟨hi % 3, by omega⟩

private lemma colVal_ne_same {k : ℕ} (hk : 3 ≤ k) (pos : Bool) {i j₁ j₂ : ℕ}
    (hi : i < k) (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (h1i : j₁ ≠ i) (h2i : j₂ ≠ i)
    (hadj : j₁ + 1 = j₂ ∨ j₂ + 1 = j₁ ∨ (j₁ + 1 = i ∧ i + 1 = j₂) ∨ (j₂ + 1 = i ∧ i + 1 = j₁)) :
    colVal k pos (min i j₁) (max i j₁) ≠ colVal k pos (min i j₂) (max i j₂) := by
  simp only [colVal]
  cases pos <;> split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

private lemma colVal_ne_opp {k : ℕ} (hk : 3 ≤ k) {i j₁ j₂ : ℕ}
    (hi : i < k)
    (hseam :
      (j₁ = (if i = k - 1 then k - 2 else k - 1) ∧ j₂ = (if i = 0 then 1 else 0)) ∨
      (j₁ = (if i = 0 then 1 else 0) ∧ j₂ = (if i = k - 1 then k - 2 else k - 1))) :
    colVal k true (min i j₁) (max i j₁) ≠ colVal k false (min i j₂) (max i j₂) := by
  by_cases h0 : i = 0
  · subst h0
    have h0ne : (0 : ℕ) ≠ k - 1 := by omega
    simp only [↓reduceIte, h0ne] at hseam
    rcases hseam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [colVal, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  · by_cases hlast : i = k - 1
    · subst hlast
      simp only [↓reduceIte, h0] at hseam
      rcases hseam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [colVal, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    · simp only [h0, hlast, ↓reduceIte] at hseam
      rcases hseam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [colVal, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

private noncomputable def momColor {k : ℕ} (t : Fin k → ℝ) (x : E) : Fin 3 :=
  if h : ∃ (pos : Bool) (lo hi : Fin k), lo < hi ∧ x = signedPt t pos lo hi then
    colVal k h.choose h.choose_spec.choose.val h.choose_spec.choose_spec.choose.val
  else 0

private lemma momColor_signedPt {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (pos : Bool) {lo hi : Fin k} (hlt : lo < hi) :
    momColor t (signedPt t pos lo hi) = colVal k pos lo.val hi.val := by
  have hex : ∃ (pos' : Bool) (lo' hi' : Fin k), lo' < hi' ∧
      signedPt t pos lo hi = signedPt t pos' lo' hi' :=
    ⟨pos, lo, hi, hlt, rfl⟩
  simp only [momColor, dif_pos hex]
  have hspec := hex.choose_spec.choose_spec.choose_spec
  rcases signedPt_injective ht hlt hspec.1 hspec.2 with ⟨hp, hlo, hhi⟩
  congr 1
  · exact hp.symm
  · exact congrArg Fin.val hlo.symm
  · exact congrArg Fin.val hhi.symm

private lemma momColor_signedPt_unord {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (pos : Bool) {i j : Fin k} (hne : i ≠ j) :
    momColor t (signedPt t pos i j) = colVal k pos (min i.val j.val) (max i.val j.val) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [momColor_signedPt ht pos hlt]
    have h1 : i.val ≤ j.val := le_of_lt hlt
    rw [min_eq_left h1, max_eq_right h1]
  · rw [signedPt_comm, momColor_signedPt ht pos hgt]
    have h1 : j.val ≤ i.val := le_of_lt hgt
    rw [min_eq_right h1, max_eq_left h1]

private lemma colorable_mom {k : ℕ} (hk : 3 ≤ k) {t : Fin k → ℝ} (ht : StrictMono t) :
    ∃ c : E → Fin 3, ∀ p q, IsVertex (mom t) p → IsVertex (mom t) q →
      IsArc (mom t) p q → c p ≠ c q := by
  refine ⟨momColor t, ?_⟩
  intro p q hpv hqv harc
  rcases harc with ⟨hpq, hanti, i, hpi, hqi, hno⟩
  have extract_other : ∀ {x : E}, IsVertex (mom t) x → OnCircle (mom t i) x →
      ∃ j : Fin k, j ≠ i ∧ OnCircle (mom t j) x := by
    rintro x ⟨a, b, hab, ha, hb⟩ _
    by_cases hai : a = i
    · exact ⟨b, by rw [← hai]; exact hab.symm, hb⟩
    · exact ⟨a, hai, ha⟩
  rcases extract_other hpv hpi with ⟨j₁, hj₁, hpj₁⟩
  rcases extract_other hqv hqi with ⟨j₂, hj₂, hqj₂⟩
  rcases vertex_eq_signedPt ht hj₁.symm hpi hpj₁ with ⟨pos₁, rfl⟩
  rcases vertex_eq_signedPt ht hj₂.symm hqi hqj₂ with ⟨pos₂, rfl⟩
  have h12 : j₁ ≠ j₂ := by
    intro h
    subst h
    cases pos₁ <;> cases pos₂
    · exact hpq rfl
    · exact hanti (by simp [signedPt])
    · exact hanti (by simp [signedPt])
    · exact hpq rfl
  rw [momColor_signedPt_unord ht pos₁ hj₁.symm, momColor_signedPt_unord ht pos₂ hj₂.symm]
  cases pos₁ <;> cases pos₂
  · exact colVal_ne_same hk false i.isLt j₁.isLt j₂.isLt
      (fun h => hj₁ (Fin.ext h)) (fun h => hj₂ (Fin.ext h))
      (arc_same_hemi_adj ht hj₁ hj₂ h12 false hno)
  · have hno_swap : ∀ r, IsVertex (mom t) r → OnCircle (mom t i) r →
        ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
          r = a • signedPt t true i j₂ + b • signedPt t false i j₁ := by
      rintro r hrv hrc ⟨a, b, ha, hb, hr⟩
      exact hno r hrv hrc ⟨b, a, hb, ha, by rw [hr, add_comm]⟩
    exact (colVal_ne_opp hk i.isLt (arc_opp_hemi_seam hk ht hj₂ hj₁ h12.symm hno_swap)).symm
  · exact colVal_ne_opp hk i.isLt (arc_opp_hemi_seam hk ht hj₁ hj₂ h12 hno)
  · exact colVal_ne_same hk true i.isLt j₁.isLt j₂.isLt
      (fun h => hj₁ (Fin.ext h)) (fun h => hj₂ (Fin.ext h))
      (arc_same_hemi_adj ht hj₁ hj₂ h12 true hno)

/-! ### Section 6: Every general-position arrangement with `3 ≤ k ≤ 5` is `GL₃(ℝ)`-moment-curve -/

private def mom3 (x : ℝ) : E :=
  WithLp.toLp 2 ![1, x, x ^ 2]

private lemma linearIndependent_scaled_mom3 {τ w : Fin 3 → ℝ}
    (hτ : Function.Injective τ) (hw : ∀ i, w i ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 3 => w i • mom3 (τ i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ c : Fin 3,
      g 0 * w 0 * (mom3 (τ 0)).ofLp c +
      g 1 * w 1 * (mom3 (τ 1)).ofLp c +
      g 2 * w 2 * (mom3 (τ 2)).ofLp c = 0 := by
    intro c
    have hc := congrArg (fun v : E => v.ofLp c) hg
    rw [Fin.sum_univ_three] at hc
    simpa [mul_assoc] using hc
  have e0 : g 0 * w 0 + g 1 * w 1 + g 2 * w 2 = 0 := by
    simpa [mom3] using hcoord 0
  have e1 : g 0 * w 0 * τ 0 + g 1 * w 1 * τ 1 + g 2 * w 2 * τ 2 = 0 := by
    simpa [mom3] using hcoord 1
  have e2 : g 0 * w 0 * (τ 0) ^ 2 + g 1 * w 1 * (τ 1) ^ 2 + g 2 * w 2 * (τ 2) ^ 2 = 0 := by
    simpa [mom3] using hcoord 2
  have h01 : τ 0 - τ 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hτ h; simp at this)
  have h02 : τ 0 - τ 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hτ h; simp at this)
  have h12 : τ 1 - τ 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hτ h; simp at this)
  intro i
  fin_cases i
  · have hmul : (τ 0 - τ 1) * (τ 0 - τ 2) * (g 0 * w 0) = 0 := by
      linear_combination τ 1 * τ 2 * e0 - (τ 1 + τ 2) * e1 + e2
    have hgw : g 0 * w 0 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h01 h02)
    exact (mul_eq_zero.mp hgw).resolve_right (hw 0)
  · have hmul : (τ 1 - τ 0) * (τ 1 - τ 2) * (g 1 * w 1) = 0 := by
      linear_combination τ 0 * τ 2 * e0 - (τ 0 + τ 2) * e1 + e2
    have h10 : τ 1 - τ 0 ≠ 0 := fun h => h01 (by linarith)
    have hgw : g 1 * w 1 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h10 h12)
    exact (mul_eq_zero.mp hgw).resolve_right (hw 1)
  · have hmul : (τ 2 - τ 0) * (τ 2 - τ 1) * (g 2 * w 2) = 0 := by
      linear_combination τ 0 * τ 1 * e0 - (τ 0 + τ 1) * e1 + e2
    have h20 : τ 2 - τ 0 ≠ 0 := fun h => h02 (by linarith)
    have h21 : τ 2 - τ 1 ≠ 0 := fun h => h12 (by linarith)
    have hgw : g 2 * w 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h20 h21)
    exact (mul_eq_zero.mp hgw).resolve_right (hw 2)

private lemma coeff_ne_zero_of_li {k : ℕ} {n : Fin k → E}
    (hli : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    {i₀ i₁ i₂ i₃ : Fin k}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a₀ a₁ a₂ : ℝ} (hsum : n i₃ = a₀ • n i₀ + a₁ • n i₁ + a₂ • n i₂) :
    a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha0
    have hdep : ∑ x : Fin 3, (![a₁, a₂, (-1 : ℝ)] x) • (![n i₁, n i₂, n i₃] x) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum, ha0, zero_smul,
        zero_add, neg_smul, one_smul]
      abel
    have hz := Fintype.linearIndependent_iff.mp (hli i₁ i₂ i₃ h12 h13 h23)
      ![a₁, a₂, -1] hdep 2
    simp at hz
  · intro ha1
    have hdep : ∑ x : Fin 3, (![a₀, a₂, (-1 : ℝ)] x) • (![n i₀, n i₂, n i₃] x) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum, ha1, zero_smul,
        add_zero, neg_smul, one_smul]
      abel
    have hz := Fintype.linearIndependent_iff.mp (hli i₀ i₂ i₃ h02 h03 h23)
      ![a₀, a₂, -1] hdep 2
    simp at hz
  · intro ha2
    have hdep : ∑ x : Fin 3, (![a₀, a₁, (-1 : ℝ)] x) • (![n i₀, n i₁, n i₃] x) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum, ha2, zero_smul,
        add_zero, neg_smul, one_smul]
      abel
    have hz := Fintype.linearIndependent_iff.mp (hli i₀ i₁ i₃ h01 h03 h13)
      ![a₀, a₁, -1] hdep 2
    simp at hz

private lemma exists_linearEquiv_moment_three (n : Fin 3 → E)
    (hli : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    ∃ (L : E ≃ₗ[ℝ] E) (e : Equiv.Perm (Fin 3)) (t : Fin 3 → ℝ),
      StrictMono t ∧ ∀ i : Fin 3, ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • mom t i := by
  let t : Fin 3 → ℝ := ![0, 1, 2]
  have ht : StrictMono t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢
  have hli_n : LinearIndependent ℝ ![n 0, n 1, n 2] :=
    hli 0 1 2 (by decide) (by decide) (by decide)
  have hli_m : LinearIndependent ℝ (fun i : Fin 3 => (1 : ℝ) • mom3 (t i)) :=
    linearIndependent_scaled_mom3 ht.injective (fun _ => one_ne_zero)
  let bn := basisOfLinearIndependentOfCardEqFinrank hli_n (by simp)
  let bm := basisOfLinearIndependentOfCardEqFinrank hli_m (by simp)
  refine ⟨bn.equiv bm (Equiv.refl _), Equiv.refl _, t, ht, ?_⟩
  intro i
  refine ⟨1, one_ne_zero, ?_⟩
  have h1 : bn i = n i := by
    fin_cases i <;> simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  have h2 : bm i = (1 : ℝ) • mom t i := by
    simp [bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3]
  rw [Equiv.refl_apply, ← h1, Module.Basis.equiv_apply, Equiv.refl_apply, h2]

private lemma exists_linearEquiv_moment_four (n : Fin 4 → E)
    (hli : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    ∃ (L : E ≃ₗ[ℝ] E) (e : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ),
      StrictMono t ∧ ∀ i : Fin 4, ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • mom t i := by
  let t : Fin 4 → ℝ := ![0, 1, 2, 3]
  have ht : StrictMono t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢
    norm_num
  have hli_n : LinearIndependent ℝ ![n 0, n 1, n 2] :=
    hli 0 1 2 (by decide) (by decide) (by decide)
  let bn := basisOfLinearIndependentOfCardEqFinrank hli_n (by simp)
  have hbn0 : bn 0 = n 0 := by simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  have hbn1 : bn 1 = n 1 := by simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  have hbn2 : bn 2 = n 2 := by simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  let a : Fin 3 → ℝ := fun i => bn.repr (n 3) i
  have hn3 : n 3 = a 0 • n 0 + a 1 • n 1 + a 2 • n 2 := by
    have hs := (bn.sum_repr (n 3)).symm
    rw [Fin.sum_univ_three, hbn0, hbn1, hbn2] at hs
    exact hs
  rcases coeff_ne_zero_of_li hli
    (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) hn3 with ⟨ha0, ha1, ha2⟩
  let τ : Fin 3 → ℝ := ![0, 1, 2]
  have hτ : Function.Injective τ := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [τ] at h ⊢
  let γ : Fin 3 → ℝ := ![1, -3, 3]
  let w : Fin 3 → ℝ := fun i => γ i / a i
  have hw : ∀ i : Fin 3, w i ≠ 0 := by
    intro i
    fin_cases i
    · simp only [w, γ]; exact div_ne_zero (by norm_num) ha0
    · simp only [w, γ]; exact div_ne_zero (by norm_num) ha1
    · simp only [w, γ]; exact div_ne_zero (by norm_num) ha2
  have hli_m : LinearIndependent ℝ (fun i : Fin 3 => w i • mom3 (τ i)) :=
    linearIndependent_scaled_mom3 hτ hw
  let bm := basisOfLinearIndependentOfCardEqFinrank hli_m (by simp)
  let L : E ≃ₗ[ℝ] E := bn.equiv bm (Equiv.refl _)
  have hL0 : L (n 0) = w 0 • mom t 0 := by
    rw [← hbn0]; simp [L, bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3, t, τ]
  have hL1 : L (n 1) = w 1 • mom t 1 := by
    rw [← hbn1]; simp [L, bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3, t, τ]
  have hL2 : L (n 2) = w 2 • mom t 2 := by
    rw [← hbn2]; simp [L, bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3, t, τ]
  have hL3 : L (n 3) = (1 : ℝ) • mom t 3 := by
    rw [hn3, map_add, map_add, map_smul, map_smul, map_smul, hL0, hL1, hL2]
    apply ext_E
    · change a 0 * (w 0 * 1) + a 1 * (w 1 * 1) + a 2 * (w 2 * 1) = 1 * 1
      simp only [w, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2]; ring
    · change a 0 * (w 0 * 0) + a 1 * (w 1 * 1) + a 2 * (w 2 * 2) = 1 * 3
      simp only [w, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2]; ring
    · change a 0 * (w 0 * 0 ^ 2) + a 1 * (w 1 * 1 ^ 2) + a 2 * (w 2 * 2 ^ 2) = 1 * 3 ^ 2
      simp only [w, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2]; ring
  refine ⟨L, Equiv.refl _, t, ht, ?_⟩
  intro i
  fin_cases i
  · exact ⟨w 0, hw 0, hL0⟩
  · exact ⟨w 1, hw 1, hL1⟩
  · exact ⟨w 2, hw 2, hL2⟩
  · exact ⟨1, one_ne_zero, hL3⟩

private lemma exists_linearEquiv_moment_five (n : Fin 5 → E)
    (hli : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    ∃ (L : E ≃ₗ[ℝ] E) (e : Equiv.Perm (Fin 5)) (t : Fin 5 → ℝ),
      StrictMono t ∧ ∀ i : Fin 5, ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • mom t i := by
  have hli_n : LinearIndependent ℝ ![n 0, n 1, n 2] :=
    hli 0 1 2 (by decide) (by decide) (by decide)
  let bn := basisOfLinearIndependentOfCardEqFinrank hli_n (by simp)
  have hbn0 : bn 0 = n 0 := by simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  have hbn1 : bn 1 = n 1 := by simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  have hbn2 : bn 2 = n 2 := by simp [bn, basisOfLinearIndependentOfCardEqFinrank]
  let a : Fin 3 → ℝ := fun i => bn.repr (n 3) i
  let c : Fin 3 → ℝ := fun i => bn.repr (n 4) i
  have hn3 : n 3 = a 0 • n 0 + a 1 • n 1 + a 2 • n 2 := by
    have hs := (bn.sum_repr (n 3)).symm
    rw [Fin.sum_univ_three, hbn0, hbn1, hbn2] at hs
    exact hs
  have hn4 : n 4 = c 0 • n 0 + c 1 • n 1 + c 2 • n 2 := by
    have hs := (bn.sum_repr (n 4)).symm
    rw [Fin.sum_univ_three, hbn0, hbn1, hbn2] at hs
    exact hs
  rcases coeff_ne_zero_of_li hli
    (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) hn3 with ⟨ha0, ha1, ha2⟩
  rcases coeff_ne_zero_of_li hli
    (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) hn4 with ⟨hc0, hc1, hc2⟩
  let r : Fin 3 → ℝ := fun i => c i / a i
  have hr_ne0 : ∀ i : Fin 3, r i ≠ 0 := by
    intro i; fin_cases i
    · exact div_ne_zero hc0 ha0
    · exact div_ne_zero hc1 ha1
    · exact div_ne_zero hc2 ha2
  have hr01 : r 0 ≠ r 1 := by
    intro heq
    have hmul : c 0 * a 1 = c 1 * a 0 := (div_eq_div_iff ha0 ha1).mp heq
    have hdep : ∑ x : Fin 3,
        (![a 0 * c 2 - c 0 * a 2, c 0, -a 0] x) • (![n 2, n 3, n 4] x) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn3, hn4]
      apply ext_E <;>
        change (a 0 * c 2 - c 0 * a 2) * (n 2).ofLp _ +
          c 0 * (a 0 * (n 0).ofLp _ + a 1 * (n 1).ofLp _ + a 2 * (n 2).ofLp _) +
          -a 0 * (c 0 * (n 0).ofLp _ + c 1 * (n 1).ofLp _ + c 2 * (n 2).ofLp _) = 0 <;>
        linear_combination (n 1).ofLp _ * hmul
    have hz := Fintype.linearIndependent_iff.mp
      (hli 2 3 4 (by decide) (by decide) (by decide))
      ![a 0 * c 2 - c 0 * a 2, c 0, -a 0] hdep 2
    simp only [Matrix.cons_val, neg_eq_zero] at hz
    exact ha0 hz
  have hr02 : r 0 ≠ r 2 := by
    intro heq
    have hmul : c 0 * a 2 = c 2 * a 0 := (div_eq_div_iff ha0 ha2).mp heq
    have hdep : ∑ x : Fin 3,
        (![a 0 * c 1 - c 0 * a 1, c 0, -a 0] x) • (![n 1, n 3, n 4] x) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn3, hn4]
      apply ext_E <;>
        change (a 0 * c 1 - c 0 * a 1) * (n 1).ofLp _ +
          c 0 * (a 0 * (n 0).ofLp _ + a 1 * (n 1).ofLp _ + a 2 * (n 2).ofLp _) +
          -a 0 * (c 0 * (n 0).ofLp _ + c 1 * (n 1).ofLp _ + c 2 * (n 2).ofLp _) = 0 <;>
        linear_combination (n 2).ofLp _ * hmul
    have hz := Fintype.linearIndependent_iff.mp
      (hli 1 3 4 (by decide) (by decide) (by decide))
      ![a 0 * c 1 - c 0 * a 1, c 0, -a 0] hdep 2
    simp only [Matrix.cons_val, neg_eq_zero] at hz
    exact ha0 hz
  have hr12 : r 1 ≠ r 2 := by
    intro heq
    have hmul : c 1 * a 2 = c 2 * a 1 := (div_eq_div_iff ha1 ha2).mp heq
    have hdep : ∑ x : Fin 3,
        (![a 1 * c 0 - c 1 * a 0, c 1, -a 1] x) • (![n 0, n 3, n 4] x) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn3, hn4]
      apply ext_E <;>
        change (a 1 * c 0 - c 1 * a 0) * (n 0).ofLp _ +
          c 1 * (a 0 * (n 0).ofLp _ + a 1 * (n 1).ofLp _ + a 2 * (n 2).ofLp _) +
          -a 1 * (c 0 * (n 0).ofLp _ + c 1 * (n 1).ofLp _ + c 2 * (n 2).ofLp _) = 0 <;>
        linear_combination (n 2).ofLp _ * hmul
    have hz := Fintype.linearIndependent_iff.mp
      (hli 0 3 4 (by decide) (by decide) (by decide))
      ![a 1 * c 0 - c 1 * a 0, c 1, -a 1] hdep 2
    simp only [Matrix.cons_val, neg_eq_zero] at hz
    exact ha1 hz
  let s : ℝ := |r 0| + |r 1| + |r 2| + 1
  have hs_pos : 0 < s := by
    have h0 := abs_nonneg (r 0)
    have h1 := abs_nonneg (r 1)
    have h2 := abs_nonneg (r 2)
    linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let q : Fin 3 → ℝ := fun i => r i / s
  have hq_lt1 : ∀ i : Fin 3, q i < 1 := by
    intro i
    rw [div_lt_one hs_pos]
    have h0 := abs_nonneg (r 0)
    have h1 := abs_nonneg (r 1)
    have h2 := abs_nonneg (r 2)
    fin_cases i
    · change r 0 < s; linarith [le_abs_self (r 0)]
    · change r 1 < s; linarith [le_abs_self (r 1)]
    · change r 2 < s; linarith [le_abs_self (r 2)]
  have hq_ne1 : ∀ i : Fin 3, q i - 1 ≠ 0 := fun i => ne_of_lt (sub_neg.mpr (hq_lt1 i))
  have hq_ne0 : ∀ i : Fin 3, q i ≠ 0 := fun i => div_ne_zero (hr_ne0 i) hs_ne
  have hq01 : q 0 ≠ q 1 := fun h => hr01 ((div_left_inj' hs_ne).mp h)
  have hq02 : q 0 ≠ q 2 := fun h => hr02 ((div_left_inj' hs_ne).mp h)
  have hq12 : q 1 ≠ q 2 := fun h => hr12 ((div_left_inj' hs_ne).mp h)
  let τ : Fin 5 → ℝ := ![q 0 / (q 0 - 1), q 1 / (q 1 - 1), q 2 / (q 2 - 1), 0, 1]
  have hτ_frac_inj : ∀ i j : Fin 3, q i / (q i - 1) = q j / (q j - 1) → q i = q j := by
    intro i j heq
    have h1 := (div_eq_div_iff (hq_ne1 i) (hq_ne1 j)).mp heq
    linarith
  have hτ_ne0 : ∀ i : Fin 3, q i / (q i - 1) ≠ 0 := fun i => div_ne_zero (hq_ne0 i) (hq_ne1 i)
  have hτ_ne1 : ∀ i : Fin 3, q i / (q i - 1) ≠ 1 := by
    intro i h
    have h1 := (div_eq_one_iff_eq (hq_ne1 i)).mp h
    linarith
  have hτ_inj : Function.Injective τ := by
    intro x y heq
    fin_cases x <;> fin_cases y <;> simp only [τ] at heq ⊢
    · exfalso; exact hq01 (hτ_frac_inj 0 1 heq)
    · exfalso; exact hq02 (hτ_frac_inj 0 2 heq)
    · exfalso; exact hτ_ne0 0 heq
    · exfalso; exact hτ_ne1 0 heq
    · exfalso; exact hq01 (hτ_frac_inj 0 1 heq.symm)
    · exfalso; exact hq12 (hτ_frac_inj 1 2 heq)
    · exfalso; exact hτ_ne0 1 heq
    · exfalso; exact hτ_ne1 1 heq
    · exfalso; exact hq02 (hτ_frac_inj 0 2 heq.symm)
    · exfalso; exact hq12 (hτ_frac_inj 1 2 heq.symm)
    · exfalso; exact hτ_ne0 2 heq
    · exfalso; exact hτ_ne1 2 heq
    · exfalso; exact hτ_ne0 0 heq.symm
    · exfalso; exact hτ_ne0 1 heq.symm
    · exfalso; exact hτ_ne0 2 heq.symm
    · exfalso; norm_num at heq
    · exfalso; exact hτ_ne1 0 heq.symm
    · exfalso; exact hτ_ne1 1 heq.symm
    · exfalso; exact hτ_ne1 2 heq.symm
    · exfalso; norm_num at heq
  let τ3 : Fin 3 → ℝ := fun i => τ ⟨i.val, by omega⟩
  have hτ3_inj : Function.Injective τ3 := fun x y h => by
    have h5 := hτ_inj h
    have hv : x.val = y.val := congrArg (fun z : Fin 5 => z.val) h5
    exact Fin.ext hv
  have hτ01 : τ 0 - τ 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hτ_inj h; simp at this)
  have hτ02 : τ 0 - τ 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hτ_inj h; simp at this)
  have hτ12 : τ 1 - τ 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hτ_inj h; simp at this)
  have hτ10 : τ 1 - τ 0 ≠ 0 := fun h => hτ01 (by linarith)
  have hτ20 : τ 2 - τ 0 ≠ 0 := fun h => hτ02 (by linarith)
  have hτ21 : τ 2 - τ 1 ≠ 0 := fun h => hτ12 (by linarith)
  have hτ0_ne0 : τ 0 ≠ 0 := hτ_ne0 0
  have hτ1_ne0 : τ 1 ≠ 0 := hτ_ne0 1
  have hτ2_ne0 : τ 2 ≠ 0 := hτ_ne0 2
  have h1τ0 : 1 - τ 0 ≠ 0 := sub_ne_zero.mpr (hτ_ne1 0).symm
  have h1τ1 : 1 - τ 1 ≠ 0 := sub_ne_zero.mpr (hτ_ne1 1).symm
  have h1τ2 : 1 - τ 2 ≠ 0 := sub_ne_zero.mpr (hτ_ne1 2).symm
  have hq_eq_τ : ∀ i : Fin 3, q i = τ ⟨i.val, by omega⟩ / (τ ⟨i.val, by omega⟩ - 1) := by
    intro i
    fin_cases i
    · change q 0 = (q 0 / (q 0 - 1)) / (q 0 / (q 0 - 1) - 1)
      have h1 := hq_ne1 0; field_simp [h1]; ring
    · change q 1 = (q 1 / (q 1 - 1)) / (q 1 / (q 1 - 1) - 1)
      have h1 := hq_ne1 1; field_simp [h1]; ring
    · change q 2 = (q 2 / (q 2 - 1)) / (q 2 / (q 2 - 1) - 1)
      have h1 := hq_ne1 2; field_simp [h1]; ring
  let γ0 : ℝ := (τ 1 * τ 2) / ((τ 0 - τ 1) * (τ 0 - τ 2))
  let γ1 : ℝ := (τ 0 * τ 2) / ((τ 1 - τ 0) * (τ 1 - τ 2))
  let γ2 : ℝ := (τ 0 * τ 1) / ((τ 2 - τ 0) * (τ 2 - τ 1))
  let γ : Fin 3 → ℝ := ![γ0, γ1, γ2]
  have hγ0 : γ0 ≠ 0 := div_ne_zero (mul_ne_zero hτ1_ne0 hτ2_ne0) (mul_ne_zero hτ01 hτ02)
  have hγ1 : γ1 ≠ 0 := div_ne_zero (mul_ne_zero hτ0_ne0 hτ2_ne0) (mul_ne_zero hτ10 hτ12)
  have hγ2 : γ2 ≠ 0 := div_ne_zero (mul_ne_zero hτ0_ne0 hτ1_ne0) (mul_ne_zero hτ20 hτ21)
  let w : Fin 3 → ℝ := fun i => γ i / a i
  have hw : ∀ i : Fin 3, w i ≠ 0 := by
    intro i; fin_cases i
    · exact div_ne_zero hγ0 ha0
    · exact div_ne_zero hγ1 ha1
    · exact div_ne_zero hγ2 ha2
  have hli_m : LinearIndependent ℝ (fun i : Fin 3 => w i • mom3 (τ3 i)) :=
    linearIndependent_scaled_mom3 hτ3_inj hw
  let bm := basisOfLinearIndependentOfCardEqFinrank hli_m (by simp)
  let L : E ≃ₗ[ℝ] E := bn.equiv bm (Equiv.refl _)
  have hL0 : L (n 0) = w 0 • mom τ 0 := by
    rw [← hbn0]; simp [L, bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3, τ3]
  have hL1 : L (n 1) = w 1 • mom τ 1 := by
    rw [← hbn1]; simp [L, bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3, τ3]
  have hL2 : L (n 2) = w 2 • mom τ 2 := by
    rw [← hbn2]; simp [L, bm, basisOfLinearIndependentOfCardEqFinrank, mom, mom3, τ3]
  have hL3 : L (n 3) = (1 : ℝ) • mom τ 3 := by
    rw [hn3, map_add, map_add, map_smul, map_smul, map_smul, hL0, hL1, hL2]
    apply ext_E
    · change a 0 * (w 0 * 1) + a 1 * (w 1 * 1) + a 2 * (w 2 * 1) = 1 * 1
      simp only [w, γ, γ0, γ1, γ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2, hτ01, hτ02, hτ12, hτ10, hτ20, hτ21]; ring
    · change a 0 * (w 0 * τ 0) + a 1 * (w 1 * τ 1) + a 2 * (w 2 * τ 2) = 1 * τ 3
      have hτ3v : τ 3 = 0 := rfl
      rw [hτ3v]
      simp only [w, γ, γ0, γ1, γ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2, hτ01, hτ02, hτ12, hτ10, hτ20, hτ21]; ring
    · change a 0 * (w 0 * (τ 0) ^ 2) + a 1 * (w 1 * (τ 1) ^ 2) + a 2 * (w 2 * (τ 2) ^ 2) =
        1 * (τ 3) ^ 2
      have hτ3v : τ 3 = 0 := rfl
      rw [hτ3v]
      simp only [w, γ, γ0, γ1, γ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2, hτ01, hτ02, hτ12, hτ10, hτ20, hτ21]; ring
  let lam : ℝ := -(τ 0 * τ 1 * τ 2) / ((1 - τ 0) * (1 - τ 1) * (1 - τ 2))
  have hlam : lam ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hτ0_ne0 hτ1_ne0) hτ2_ne0))
    (mul_ne_zero (mul_ne_zero h1τ0 h1τ1) h1τ2)
  have hc_eq : ∀ i : Fin 3, c i = s * q i * a i := by
    intro i
    simp only [q, r]
    have hai : a i ≠ 0 := by fin_cases i <;> assumption
    field_simp [hs_ne, hai]
  have hL4 : L (n 4) = (s * lam) • mom τ 4 := by
    rw [hn4, map_add, map_add, map_smul, map_smul, map_smul, hL0, hL1, hL2]
    have hq0τ : q 0 = τ 0 / (τ 0 - 1) := hq_eq_τ 0
    have hq1τ : q 1 = τ 1 / (τ 1 - 1) := hq_eq_τ 1
    have hq2τ : q 2 = τ 2 / (τ 2 - 1) := hq_eq_τ 2
    have hτ0m1 : τ 0 - 1 ≠ 0 := fun h => h1τ0 (by linarith)
    have hτ1m1 : τ 1 - 1 ≠ 0 := fun h => h1τ1 (by linarith)
    have hτ2m1 : τ 2 - 1 ≠ 0 := fun h => h1τ2 (by linarith)
    have hτ4v : τ 4 = 1 := rfl
    apply ext_E
    · change c 0 * (w 0 * 1) + c 1 * (w 1 * 1) + c 2 * (w 2 * 1) = (s * lam) * 1
      rw [hc_eq 0, hc_eq 1, hc_eq 2, hq0τ, hq1τ, hq2τ]
      simp only [w, γ, γ0, γ1, γ2, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2, hτ01, hτ02, hτ12, hτ10, hτ20, hτ21,
        h1τ0, h1τ1, h1τ2, hτ0m1, hτ1m1, hτ2m1]
      ring
    · change c 0 * (w 0 * τ 0) + c 1 * (w 1 * τ 1) + c 2 * (w 2 * τ 2) = (s * lam) * τ 4
      rw [hτ4v, hc_eq 0, hc_eq 1, hc_eq 2, hq0τ, hq1τ, hq2τ]
      simp only [w, γ, γ0, γ1, γ2, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2, hτ01, hτ02, hτ12, hτ10, hτ20, hτ21,
        h1τ0, h1τ1, h1τ2, hτ0m1, hτ1m1, hτ2m1]
      ring
    · change c 0 * (w 0 * (τ 0) ^ 2) + c 1 * (w 1 * (τ 1) ^ 2) + c 2 * (w 2 * (τ 2) ^ 2) =
        (s * lam) * (τ 4) ^ 2
      rw [hτ4v, hc_eq 0, hc_eq 1, hc_eq 2, hq0τ, hq1τ, hq2τ]
      simp only [w, γ, γ0, γ1, γ2, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha0, ha1, ha2, hτ01, hτ02, hτ12, hτ10, hτ20, hτ21,
        h1τ0, h1τ1, h1τ2, hτ0m1, hτ1m1, hτ2m1]
      ring
  have hLall : ∀ j : Fin 5, ∃ α : ℝ, α ≠ 0 ∧ L (n j) = α • mom τ j := by
    intro j
    fin_cases j
    · exact ⟨w 0, hw 0, hL0⟩
    · exact ⟨w 1, hw 1, hL1⟩
    · exact ⟨w 2, hw 2, hL2⟩
    · exact ⟨1, one_ne_zero, hL3⟩
    · exact ⟨s * lam, mul_ne_zero hs_ne hlam, hL4⟩
  let e : Equiv.Perm (Fin 5) := Tuple.sort τ
  have hmono : Monotone (τ ∘ e) := Tuple.monotone_sort τ
  have hstrict : StrictMono (τ ∘ e) :=
    hmono.strictMono_of_injective (hτ_inj.comp e.injective)
  refine ⟨L, e, τ ∘ e, hstrict, ?_⟩
  intro i
  rcases hLall (e i) with ⟨α, hα, heq⟩
  exact ⟨α, hα, heq⟩

private lemma exists_linearEquiv_moment_of_le_five {k : ℕ} (n : Fin k → E)
    (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    (hli : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    ∃ (L : E ≃ₗ[ℝ] E) (e : Equiv.Perm (Fin k)) (t : Fin k → ℝ),
      StrictMono t ∧ ∀ i : Fin k, ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • mom t i := by
  interval_cases k
  · exact exists_linearEquiv_moment_three n hli
  · exact exists_linearEquiv_moment_four n hli
  · exact exists_linearEquiv_moment_five n hli

end OMAProof.GreatCircles

/-! ### Main theorem: proof of `H1` -/

theorem OMA.solution :
    OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1.H1 := by
  intro k n hk hli hcase
  rcases hcase with hk5 | ⟨L, e, t, ht, hscale⟩
  · rcases OMAProof.GreatCircles.exists_linearEquiv_moment_of_le_five n hk hk5 hli with
      ⟨L, e, t, ht, hscale⟩
    exact OMAProof.GreatCircles.colorable_of_linearEquiv L e hscale
      (OMAProof.GreatCircles.colorable_mom hk ht)
  · exact OMAProof.GreatCircles.colorable_of_linearEquiv L e hscale
      (OMAProof.GreatCircles.colorable_mom hk ht)
