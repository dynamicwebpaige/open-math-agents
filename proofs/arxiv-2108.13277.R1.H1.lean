import OMAReductions.R_arxiv_2108_13277_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Hadwiger's Covering Conjecture (`arxiv-2108.13277.R1.H1`)

We prove Levi's 1955 theorem: every planar convex body `K ⊆ ℝ²` (compact, convex, with nonempty
interior) is covered by at most `4` translates of its interior.

Proof outline:
1. **Diameter normalization**: attain the maximum distance `D > 0` on `K ×ˢ K` at `p₁, p₂ ∈ K`,
   and apply an explicit similarity `x ↦ e x + c` mapping `p₁ ↦ (-1, 0)`, `p₂ ↦ (1, 0)` and
   scaling all distances by `2 / D`, so `(-1, 0), (1, 0) ∈ K'` and `diam K' ≤ 2`.
2. **Strict horizontal containment**: for every `p ∈ K'`, `-1 ≤ p 0 ≤ 1`, with equality only at
   `(-1, 0)` and `(1, 0)`. By convexity, the segment `[-1, 1] × {0}` lies in `K'`.
3. **Case split on the sign of `p 1` on `K'`**:
   - **Case B** (`∀ p ∈ K', 0 ≤ p 1`, and symmetrically `∀ p ∈ K', p 1 ≤ 0` after reflecting
     across the x-axis): pick `q ∈ interior K'`. For every `x ∈ (-1, 1)`, convex accessibility
     places `(x, y) ∈ interior K'` for all sufficiently small `y > 0`. Then `K'` is illuminated by
     the 4 directions `{q - (-1, 0), q - (1, 0), (0, 1), (0, -1)}`.
   - **Case A** (`∃ pT ∈ K', 0 < pT 1` and `∃ pB ∈ K', pB 1 < 0`): every point `(x, 0)` with
     `-1 < x < 1` lies in `interior K'`, so `K'` is illuminated by the 4 cardinal directions
     `{(1, 0), (-1, 0), (0, -1), (0, 1)}`.
4. **Conclusion**: Boltyanski's illumination-to-covering theorem and affine invariance from `R1`
   yield a cover of `K` by at most `4` translates of `interior K`.
-/

namespace OMA.Proof_arxiv_2108_13277_R1_H1

open OMA.R_arxiv_2108_13277_R1

private abbrev P := EuclideanSpace ℝ (Fin 2)

private noncomputable def pt (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma P_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dist_sq_eq (p q : P) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma card_four_le [DecidableEq P] (a b c d : P) :
    ({a, b, c, d} : Finset P).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset P)
  have h2 := Finset.card_insert_le b ({c, d} : Finset P)
  have h3 := Finset.card_insert_le c ({d} : Finset P)
  have h4 : ({d} : Finset P).card = 1 := Finset.card_singleton d
  omega

/-! ### Step 1: Explicit 2D similarities, reflection, and diameter attainment -/

private noncomputable def simEquiv (D u v : ℝ) (hD : 0 < D) (huv : u ^ 2 + v ^ 2 = 1) :
    P ≃L[ℝ] P :=
  let e : P ≃ₗ[ℝ] P :=
    { toFun := fun p => pt ((2 / D) * (u * p 0 + v * p 1)) ((2 / D) * (-v * p 0 + u * p 1))
      map_add' := fun p q => by
        apply P_ext
        · simp only [PiLp.add_apply, pt_zero]
          ring
        · simp only [PiLp.add_apply, pt_one]
          ring
      map_smul' := fun a p => by
        apply P_ext
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, pt_zero]
          ring
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, pt_one]
          ring
      invFun := fun q => pt ((D / 2) * (u * q 0 - v * q 1)) ((D / 2) * (v * q 0 + u * q 1))
      left_inv := fun p => by
        apply P_ext
        · simp only [pt_zero, pt_one]
          have h : (D / 2) * (u * ((2 / D) * (u * p 0 + v * p 1)) -
              v * ((2 / D) * (-v * p 0 + u * p 1))) = (u ^ 2 + v ^ 2) * p 0 := by
            field_simp [hD.ne']
            ring
          rw [h, huv, one_mul]
        · simp only [pt_zero, pt_one]
          have h : (D / 2) * (v * ((2 / D) * (u * p 0 + v * p 1)) +
              u * ((2 / D) * (-v * p 0 + u * p 1))) = (u ^ 2 + v ^ 2) * p 1 := by
            field_simp [hD.ne']
            ring
          rw [h, huv, one_mul]
      right_inv := fun q => by
        apply P_ext
        · simp only [pt_zero, pt_one]
          have h : (2 / D) * (u * ((D / 2) * (u * q 0 - v * q 1)) +
              v * ((D / 2) * (v * q 0 + u * q 1))) = (u ^ 2 + v ^ 2) * q 0 := by
            field_simp [hD.ne']
            ring
          rw [h, huv, one_mul]
        · simp only [pt_zero, pt_one]
          have h : (2 / D) * (-v * ((D / 2) * (u * q 0 - v * q 1)) +
              u * ((D / 2) * (v * q 0 + u * q 1))) = (u ^ 2 + v ^ 2) * q 1 := by
            field_simp [hD.ne']
            ring
          rw [h, huv, one_mul] }
  { toLinearEquiv := e
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma simEquiv_apply (D u v : ℝ) (hD : 0 < D) (huv : u ^ 2 + v ^ 2 = 1) (p : P) :
    simEquiv D u v hD huv p =
      pt ((2 / D) * (u * p 0 + v * p 1)) ((2 / D) * (-v * p 0 + u * p 1)) := rfl

private lemma dist_simEquiv (D u v : ℝ) (hD : 0 < D) (huv : u ^ 2 + v ^ 2 = 1) (c x y : P) :
    dist (simEquiv D u v hD huv x + c) (simEquiv D u v hD huv y + c) = (2 / D) * dist x y := by
  have hsq : dist (simEquiv D u v hD huv x + c) (simEquiv D u v hD huv y + c) ^ 2 =
      ((2 / D) * dist x y) ^ 2 := by
    rw [dist_add_right, dist_sq_eq, mul_pow, dist_sq_eq]
    simp only [simEquiv_apply, pt_zero, pt_one]
    have hid :
        ((2 / D) * (u * x 0 + v * x 1) - (2 / D) * (u * y 0 + v * y 1)) ^ 2 +
          ((2 / D) * (-v * x 0 + u * x 1) - (2 / D) * (-v * y 0 + u * y 1)) ^ 2 =
        (2 / D) ^ 2 * (u ^ 2 + v ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    rw [hid, huv, mul_one]
  have h1 : 0 ≤ dist (simEquiv D u v hD huv x + c) (simEquiv D u v hD huv y + c) := dist_nonneg
  have h2 : 0 ≤ (2 / D) * dist x y := mul_nonneg (by positivity) dist_nonneg
  nlinarith

private noncomputable def reflEquiv : P ≃L[ℝ] P :=
  let e : P ≃ₗ[ℝ] P :=
    { toFun := fun p => pt (p 0) (-p 1)
      map_add' := fun p q => by
        apply P_ext
        · simp only [PiLp.add_apply, pt_zero]
        · simp only [PiLp.add_apply, pt_one]
          ring
      map_smul' := fun a p => by
        apply P_ext
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, pt_zero]
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, pt_one]
          ring
      invFun := fun p => pt (p 0) (-p 1)
      left_inv := fun p => by
        apply P_ext
        · simp only [pt_zero]
        · simp only [pt_one, neg_neg]
      right_inv := fun p => by
        apply P_ext
        · simp only [pt_zero]
        · simp only [pt_one, neg_neg] }
  { toLinearEquiv := e
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma reflEquiv_apply (p : P) : reflEquiv p = pt (p 0) (-p 1) := rfl

private lemma dist_reflEquiv (x y : P) : dist (reflEquiv x) (reflEquiv y) = dist x y := by
  have hsq : dist (reflEquiv x) (reflEquiv y) ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [reflEquiv_apply, pt_zero, pt_one]
    ring
  nlinarith [dist_nonneg (x := reflEquiv x) (y := reflEquiv y), dist_nonneg (x := x) (y := y)]

private lemma exists_max_dist {α : Type*} [PseudoMetricSpace α] {S : Set α}
    (hcomp : IsCompact S) (hne : S.Nonempty) :
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist p₁ p₂ := by
  have hprod : IsCompact (S ×ˢ S) := hcomp.prod hcomp
  obtain ⟨a, ha⟩ := hne
  have hne' : (S ×ˢ S).Nonempty := ⟨(a, a), ha, ha⟩
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmax⟩ :=
    hprod.exists_isMaxOn hne' (continuous_dist (α := α)).continuousOn
  exact ⟨p₁, hp₁, p₂, hp₂, fun x hx y hy => hmax (Set.mk_mem_prod hx hy)⟩

private lemma exists_diameter_pair {K : Set P} (hcomp : IsCompact K) (hne : (interior K).Nonempty) :
    ∃ p₁ ∈ K, ∃ p₂ ∈ K, 0 < dist p₁ p₂ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ dist p₁ p₂ := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
  have hoK : o ∈ K := interior_subset ho
  let o' : P := pt (o 0 + r / 2) (o 1)
  have ho'_dist : dist o' o = r / 2 := by
    have hsq : dist o' o ^ 2 = (r / 2) ^ 2 := by
      rw [dist_sq_eq]
      simp only [o', pt_zero, pt_one]
      ring
    nlinarith [dist_nonneg (x := o') (y := o)]
  have ho'K : o' ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, ho'_dist]
    linarith
  obtain ⟨p₁, hp₁, p₂, hp₂, hle⟩ := exists_max_dist hcomp ⟨o, hoK⟩
  have hpos : 0 < dist p₁ p₂ := by
    have h := hle o' ho'K o hoK
    linarith
  exact ⟨p₁, hp₁, p₂, hp₂, hpos, hle⟩

/-! ### Step 2: Geometry of diameter-normalized planar convex bodies -/

private lemma x_bounds_of_normalized {K : Set P}
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2) {p : P} (hp : p ∈ K) :
    -1 ≤ p 0 ∧ p 0 ≤ 1 := by
  have h1 : dist p (pt 1 0) ≤ 2 := hdiam p hp (pt 1 0) hR
  have h2 : dist p (pt (-1) 0) ≤ 2 := hdiam p hp (pt (-1) 0) hL
  have h1sq : (p 0 - 1) ^ 2 + (p 1) ^ 2 ≤ 4 := by
    have h := dist_sq_eq p (pt 1 0)
    simp only [pt_zero, pt_one, sub_zero] at h
    nlinarith [dist_nonneg (x := p) (y := pt 1 0)]
  have h2sq : (p 0 + 1) ^ 2 + (p 1) ^ 2 ≤ 4 := by
    have h := dist_sq_eq p (pt (-1) 0)
    simp only [pt_zero, pt_one, sub_neg_eq_add, sub_zero] at h
    nlinarith [dist_nonneg (x := p) (y := pt (-1) 0)]
  constructor <;> nlinarith [sq_nonneg (p 1)]

private lemma x_strict_of_normalized {K : Set P}
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2) {p : P} (hp : p ∈ K)
    (hneL : p ≠ pt (-1) 0) (hneR : p ≠ pt 1 0) :
    -1 < p 0 ∧ p 0 < 1 := by
  obtain ⟨hge, hle⟩ := x_bounds_of_normalized hL hR hdiam hp
  constructor
  · by_contra hnot
    have hx : p 0 = -1 := by linarith
    have h1 : dist p (pt 1 0) ≤ 2 := hdiam p hp (pt 1 0) hR
    have h1sq : (p 0 - 1) ^ 2 + (p 1) ^ 2 ≤ 4 := by
      have h := dist_sq_eq p (pt 1 0)
      simp only [pt_zero, pt_one, sub_zero] at h
      nlinarith [dist_nonneg (x := p) (y := pt 1 0)]
    have hy : p 1 = 0 := by nlinarith
    exact hneL (P_ext hx hy)
  · by_contra hnot
    have hx : p 0 = 1 := by linarith
    have h2 : dist p (pt (-1) 0) ≤ 2 := hdiam p hp (pt (-1) 0) hL
    have h2sq : (p 0 + 1) ^ 2 + (p 1) ^ 2 ≤ 4 := by
      have h := dist_sq_eq p (pt (-1) 0)
      simp only [pt_zero, pt_one, sub_neg_eq_add, sub_zero] at h
      nlinarith [dist_nonneg (x := p) (y := pt (-1) 0)]
    have hy : p 1 = 0 := by nlinarith
    exact hneR (P_ext hx hy)

private lemma seg_mem_of_normalized {K : Set P} (hK : Convex ℝ K)
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    pt x 0 ∈ K := by
  let t : ℝ := (1 + x) / 2
  have hcomb := hK hR hL (a := t) (b := 1 - t) (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    (by ring)
  have heq : t • pt 1 0 + (1 - t) • pt (-1) 0 = pt x 0 := by
    apply P_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, t]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, mul_zero, add_zero]
  rwa [heq] at hcomb

/-! ### Step 3: Case A (points exist strictly above and strictly below the diameter) -/

private lemma axis_mem_interior_caseA {K : Set P} (hK : Convex ℝ K)
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2)
    {pT pB : P} (hpT : pT ∈ K) (hpT_pos : 0 < pT 1)
    (hpB : pB ∈ K) (hpB_neg : pB 1 < 0)
    {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    pt x 0 ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  obtain ⟨hT1, hT2⟩ := x_bounds_of_normalized hL hR hdiam hpT
  obtain ⟨hB1, hB2⟩ := x_bounds_of_normalized hL hR hdiam hpB
  let d : ℝ := min (1 - x) (1 + x)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd_le1 : d ≤ 1 - x := min_le_left _ _
  have hd_le2 : d ≤ 1 + x := min_le_right _ _
  let b : ℝ := -pB 1
  have hb : 0 < b := by linarith
  let r : ℝ := min (d / 2) (min (min (pT 1 / 2) (d * pT 1 / 4)) (min (b / 2) (d * b / 4)))
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by linarith)
      (lt_min (lt_min (by linarith) (by positivity)) (lt_min (by linarith) (by positivity)))
  have hr_d : r ≤ d / 2 := min_le_left _ _
  have hr_T1 : r ≤ pT 1 / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_T2 : r ≤ d * pT 1 / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_B1 : r ≤ b / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_B2 : r ≤ d * b / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball] at hz
  have hsq : (z 0 - x) ^ 2 + (z 1) ^ 2 < r ^ 2 := by
    have h := dist_sq_eq z (pt x 0)
    simp only [pt_zero, pt_one, sub_zero] at h
    nlinarith [dist_nonneg (x := z) (y := pt x 0)]
  have hzx : |z 0 - x| < r := by
    have h : (z 0 - x) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (z 1)]
    rw [abs_lt]
    constructor <;> nlinarith
  have hzy : |z 1| < r := by
    have h : (z 1) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (z 0 - x)]
    rw [abs_lt]
    constructor <;> nlinarith
  obtain ⟨hzx_lo, hzx_hi⟩ := abs_lt.mp hzx
  obtain ⟨hzy_lo, hzy_hi⟩ := abs_lt.mp hzy
  by_cases hy0 : 0 ≤ z 1
  · let s : ℝ := z 1 / pT 1
    have hs0 : 0 ≤ s := div_nonneg hy0 hpT_pos.le
    have hs_lt : s < 1 / 2 := by
      dsimp only [s]
      rw [div_lt_iff₀ hpT_pos]
      linarith
    have h1ms : 0 < 1 - s := by linarith
    have hs2 : 2 * s < d / 2 := by
      dsimp only [s]
      have h : 2 * z 1 < (d / 2) * pT 1 := by linarith
      calc 2 * (z 1 / pT 1) = (2 * z 1) / pT 1 := by ring
        _ < ((d / 2) * pT 1) / pT 1 := div_lt_div_of_pos_right h hpT_pos
        _ = d / 2 := mul_div_cancel_right₀ (d / 2) hpT_pos.ne'
    let u : ℝ := (z 0 - s * pT 0) / (1 - s)
    have hu1 : -1 ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ h1ms]
      nlinarith
    have hu2 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_iff₀ h1ms]
      nlinarith
    have huK : pt u 0 ∈ K := seg_mem_of_normalized hK hL hR hu1 hu2
    have hz_eq : z = s • pT + (1 - s) • pt u 0 := by
      apply P_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
        dsimp only [u]
        field_simp [h1ms.ne']
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, mul_zero, add_zero]
        dsimp only [s]
        exact (div_mul_cancel₀ (z 1) hpT_pos.ne').symm
    rw [hz_eq]
    exact hK hpT huK hs0 h1ms.le (by ring)
  · push Not at hy0
    let s : ℝ := (-z 1) / b
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hb.le
    have hs_lt : s < 1 / 2 := by
      dsimp only [s]
      rw [div_lt_iff₀ hb]
      linarith
    have h1ms : 0 < 1 - s := by linarith
    have hs2 : 2 * s < d / 2 := by
      dsimp only [s]
      have h : 2 * (-z 1) < (d / 2) * b := by linarith
      calc 2 * ((-z 1) / b) = (2 * (-z 1)) / b := by ring
        _ < ((d / 2) * b) / b := div_lt_div_of_pos_right h hb
        _ = d / 2 := mul_div_cancel_right₀ (d / 2) hb.ne'
    let u : ℝ := (z 0 - s * pB 0) / (1 - s)
    have hu1 : -1 ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ h1ms]
      nlinarith
    have hu2 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_iff₀ h1ms]
      nlinarith
    have huK : pt u 0 ∈ K := seg_mem_of_normalized hK hL hR hu1 hu2
    have hz_eq : z = s • pB + (1 - s) • pt u 0 := by
      apply P_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
        dsimp only [u]
        field_simp [h1ms.ne']
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, mul_zero, add_zero]
        dsimp only [s, b]
        have hpB_ne : pB 1 ≠ 0 := hpB_neg.ne
        field_simp [hpB_ne]
    rw [hz_eq]
    exact hK hpB huK hs0 h1ms.le (by ring)

private lemma caseA_covering {K : Set P} (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2)
    {pT pB : P} (hpT : pT ∈ K) (hpT_pos : 0 < pT 1)
    (hpB : pB ∈ K) (hpB_neg : pB 1 < 0) :
    ∃ T : Finset P, T.card ≤ 4 ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  let D : Finset P := {pt 1 0, pt (-1) 0, pt 0 (-1), pt 0 1}
  have hD_card : D.card ≤ 4 := card_four_le (pt 1 0) (pt (-1) 0) (pt 0 (-1)) (pt 0 1)
  have h0_int : pt 0 0 ∈ interior K :=
    axis_mem_interior_caseA hK hL hR hdiam hpT hpT_pos hpB hpB_neg (by norm_num) (by norm_num)
  have hillum : ∀ p ∈ K, ∃ v ∈ D, ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ interior K := by
    intro p hp
    by_cases hpL : p = pt (-1) 0
    · refine ⟨pt 1 0, by simp [D], 1, by norm_num, ?_⟩
      have heq : p + (1 : ℝ) • pt 1 0 = pt 0 0 := by
        rw [hpL]
        apply P_ext <;> simp [pt]
      rwa [heq]
    · by_cases hpR : p = pt 1 0
      · refine ⟨pt (-1) 0, by simp [D], 1, by norm_num, ?_⟩
        have heq : p + (1 : ℝ) • pt (-1) 0 = pt 0 0 := by
          rw [hpR]
          apply P_ext <;> simp [pt]
        rwa [heq]
      · obtain ⟨hx1, hx2⟩ := x_strict_of_normalized hL hR hdiam hp hpL hpR
        have hpx0_int : pt (p 0) 0 ∈ interior K :=
          axis_mem_interior_caseA hK hL hR hdiam hpT hpT_pos hpB hpB_neg hx1 hx2
        rcases lt_trichotomy (p 1) 0 with hy_neg | hy_zero | hy_pos
        · refine ⟨pt 0 1, by simp [D], -p 1, by linarith, ?_⟩
          have heq : p + (-p 1) • pt 0 1 = pt (p 0) 0 := by
            apply P_ext <;> simp [pt]
          rwa [heq]
        · have hp_int : p ∈ interior K := by
            have heq : p = pt (p 0) 0 := P_ext rfl hy_zero
            rwa [heq]
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
          refine ⟨pt 1 0, by simp [D], ρ / 2, half_pos hρ, hball ?_⟩
          rw [Metric.mem_ball]
          have hdist : dist (p + (ρ / 2) • pt 1 0) p = ρ / 2 := by
            have hsq : dist (p + (ρ / 2) • pt 1 0) p ^ 2 = (ρ / 2) ^ 2 := by
              rw [dist_sq_eq]
              simp [pt]
            nlinarith [dist_nonneg (x := p + (ρ / 2) • pt 1 0) (y := p)]
          linarith
        · refine ⟨pt 0 (-1), by simp [D], p 1, hy_pos, ?_⟩
          have heq : p + (p 1) • pt 0 (-1) = pt (p 0) 0 := by
            apply P_ext <;> simp [pt]
          rwa [heq]
  obtain ⟨T, hTcard, hTcov⟩ := covering_of_illumination hK hcomp D hillum
  exact ⟨T, hTcard.trans hD_card, hTcov⟩

/-! ### Step 4: Case B (all points lie in the upper half-plane `p 1 ≥ 0`) -/

private lemma above_axis_mem_interior_caseB {K : Set P} (hK : Convex ℝ K)
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2)
    {q : P} (hq : q ∈ interior K) (hq_pos : 0 < q 1)
    {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 0 < y → y < δ → pt x y ∈ interior K := by
  obtain ⟨hq1, hq2⟩ := x_bounds_of_normalized hL hR hdiam (interior_subset hq)
  let d : ℝ := min (1 - x) (1 + x)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd_le1 : d ≤ 1 - x := min_le_left _ _
  have hd_le2 : d ≤ 1 + x := min_le_right _ _
  let δ : ℝ := min (q 1 / 2) (d * q 1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
  have hy_q : y < q 1 / 2 := lt_of_lt_of_le hyδ (min_le_left _ _)
  have hy_dq : y < d * q 1 / 2 := lt_of_lt_of_le hyδ (min_le_right _ _)
  let t : ℝ := y / q 1
  have ht0 : 0 < t := div_pos hy0 hq_pos
  have ht_half : t < 1 / 2 := by
    dsimp only [t]
    rw [div_lt_iff₀ hq_pos]
    linarith
  have ht1 : t ≤ 1 := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have ht2 : 2 * t < d := by
    dsimp only [t]
    have h : 2 * y < d * q 1 := by linarith
    calc 2 * (y / q 1) = (2 * y) / q 1 := by ring
      _ < (d * q 1) / q 1 := div_lt_div_of_pos_right h hq_pos
      _ = d := mul_div_cancel_right₀ d hq_pos.ne'
  let u : ℝ := (x - t * q 0) / (1 - t)
  have hu1 : -1 ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ h1mt]
    nlinarith
  have hu2 : u ≤ 1 := by
    dsimp only [u]
    rw [div_le_iff₀ h1mt]
    nlinarith
  have huK : pt u 0 ∈ K := seg_mem_of_normalized hK hL hR hu1 hu2
  have hcomb := convex_combo_mem_interior hK hq huK ht0 ht1
  have heq : t • q + (1 - t) • pt u 0 = pt x y := by
    apply P_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
      dsimp only [u]
      field_simp [h1mt.ne']
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, mul_zero, add_zero]
      dsimp only [t]
      exact div_mul_cancel₀ y hq_pos.ne'
  rwa [heq] at hcomb

private lemma caseB_covering {K : Set P} (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hne : (interior K).Nonempty)
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2)
    (hupper : ∀ p ∈ K, 0 ≤ p 1) :
    ∃ T : Finset P, T.card ≤ 4 ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  obtain ⟨q, hq⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have hq_pos : 0 < q 1 := by
    let q' : P := pt (q 0) (q 1 - ρ / 2)
    have hdist : dist q' q = ρ / 2 := by
      have hsq : dist q' q ^ 2 = (ρ / 2) ^ 2 := by
        rw [dist_sq_eq]
        simp only [q', pt_zero, pt_one]
        ring
      nlinarith [dist_nonneg (x := q') (y := q)]
    have hq'K : q' ∈ K := interior_subset (hball (by rw [Metric.mem_ball, hdist]; linarith))
    have h0 := hupper q' hq'K
    simp only [q', pt_one] at h0
    linarith
  let D : Finset P := {q - pt (-1) 0, q - pt 1 0, pt 0 1, pt 0 (-1)}
  have hD_card : D.card ≤ 4 :=
    card_four_le (q - pt (-1) 0) (q - pt 1 0) (pt 0 1) (pt 0 (-1))
  have hillum : ∀ p ∈ K, ∃ v ∈ D, ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ interior K := by
    intro p hp
    by_cases hpL : p = pt (-1) 0
    · refine ⟨q - pt (-1) 0, by simp [D], 1, by norm_num, ?_⟩
      rw [hpL, one_smul, add_sub_cancel]
      exact hq
    · by_cases hpR : p = pt 1 0
      · refine ⟨q - pt 1 0, by simp [D], 1, by norm_num, ?_⟩
        rw [hpR, one_smul, add_sub_cancel]
        exact hq
      · obtain ⟨hx1, hx2⟩ := x_strict_of_normalized hL hR hdiam hp hpL hpR
        obtain ⟨δ, hδ, hδ_int⟩ :=
          above_axis_mem_interior_caseB hK hL hR hdiam hq hq_pos hx1 hx2
        have hp1_nonneg : 0 ≤ p 1 := hupper p hp
        rcases eq_or_lt_of_le hp1_nonneg with hy_zero | hy_pos
        · refine ⟨pt 0 1, by simp [D], δ / 2, half_pos hδ, ?_⟩
          have heq : p + (δ / 2) • pt 0 1 = pt (p 0) (δ / 2) := by
            apply P_ext
            · simp [pt]
            · simp [pt, ← hy_zero]
          rw [heq]
          exact hδ_int (δ / 2) (half_pos hδ) (by linarith)
        · let y' : ℝ := min (p 1 / 2) (δ / 2)
          have hy'_pos : 0 < y' := lt_min (half_pos hy_pos) (half_pos hδ)
          have hy'_lt_δ : y' < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          have hy'_lt_p1 : y' < p 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          refine ⟨pt 0 (-1), by simp [D], p 1 - y', sub_pos.mpr hy'_lt_p1, ?_⟩
          have heq : p + (p 1 - y') • pt 0 (-1) = pt (p 0) y' := by
            apply P_ext <;> simp [pt]
          rw [heq]
          exact hδ_int y' hy'_pos hy'_lt_δ
  obtain ⟨T, hTcard, hTcov⟩ := covering_of_illumination hK hcomp D hillum
  exact ⟨T, hTcard.trans hD_card, hTcov⟩

/-! ### Step 5: Combine normalized cases and general planar bodies -/

private lemma normalized_covering {K : Set P} (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hne : (interior K).Nonempty)
    (hL : pt (-1) 0 ∈ K) (hR : pt 1 0 ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2) :
    ∃ T : Finset P, T.card ≤ 4 ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  by_cases hupper : ∀ p ∈ K, 0 ≤ p 1
  · exact caseB_covering hK hcomp hne hL hR hdiam hupper
  · push Not at hupper
    obtain ⟨pB, hpB, hpB_neg⟩ := hupper
    by_cases htop : ∃ pT ∈ K, 0 < pT 1
    · obtain ⟨pT, hpT, hpT_pos⟩ := htop
      exact caseA_covering hK hcomp hL hR hdiam hpT hpT_pos hpB hpB_neg
    · push Not at htop
      let K' : Set P := (fun x => reflEquiv x + (0 : P)) '' K
      have hK' : Convex ℝ K' := convex_affine_image reflEquiv 0 hK
      have hcomp' : IsCompact K' := isCompact_affine_image reflEquiv 0 hcomp
      have hne' : (interior K').Nonempty := interior_nonempty_affine_image reflEquiv 0 hne
      have hL' : pt (-1) 0 ∈ K' := by
        refine ⟨pt (-1) 0, hL, ?_⟩
        dsimp only
        apply P_ext <;> simp [reflEquiv_apply, pt]
      have hR' : pt 1 0 ∈ K' := by
        refine ⟨pt 1 0, hR, ?_⟩
        dsimp only
        apply P_ext <;> simp [reflEquiv_apply, pt]
      have hdiam' : ∀ x ∈ K', ∀ y ∈ K', dist x y ≤ 2 := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        dsimp only
        rw [add_zero, add_zero, dist_reflEquiv]
        exact hdiam x hx y hy
      have hupper' : ∀ p ∈ K', 0 ≤ p 1 := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [add_zero, reflEquiv_apply, pt_one, Left.nonneg_neg_iff]
        exact htop x hx
      have hcov' := caseB_covering hK' hcomp' hne' hL' hR' hdiam' hupper'
      exact (covering_iff_affine_image reflEquiv 0 K 4).mpr hcov'

private lemma levi_planar_covering (K : Set P)
    (hK : Convex ℝ K) (hcomp : IsCompact K) (hne : (interior K).Nonempty) :
    ∃ T : Finset P, T.card ≤ 4 ∧ K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hD, hmax⟩ := exists_diameter_pair hcomp hne
  let D : ℝ := dist p₁ p₂
  let u : ℝ := (p₂ 0 - p₁ 0) / D
  let v : ℝ := (p₂ 1 - p₁ 1) / D
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v, D]
    have hsq : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 = dist p₁ p₂ ^ 2 := by
      rw [dist_comm, dist_sq_eq]
    have hDne : dist p₁ p₂ ≠ 0 := hD.ne'
    calc ((p₂ 0 - p₁ 0) / dist p₁ p₂) ^ 2 + ((p₂ 1 - p₁ 1) / dist p₁ p₂) ^ 2
        = ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2) / dist p₁ p₂ ^ 2 := by ring
      _ = dist p₁ p₂ ^ 2 / dist p₁ p₂ ^ 2 := by rw [hsq]
      _ = 1 := div_self (pow_ne_zero 2 hDne)
  let e : P ≃L[ℝ] P := simEquiv D u v hD huv
  let m : P := ((1 : ℝ) / 2) • (p₁ + p₂)
  let c : P := -(e m)
  let K' : Set P := (fun x => e x + c) '' K
  have hK' : Convex ℝ K' := convex_affine_image e c hK
  have hcomp' : IsCompact K' := isCompact_affine_image e c hcomp
  have hne' : (interior K').Nonempty := interior_nonempty_affine_image e c hne
  have hL' : pt (-1) 0 ∈ K' := by
    refine ⟨p₁, hp₁, ?_⟩
    have hmap : e p₁ + c = e (p₁ - m) := by
      dsimp only [c]
      rw [map_sub, sub_eq_add_neg]
    dsimp only
    rw [hmap]
    apply P_ext
    · simp only [e, simEquiv_apply, pt_zero, m, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      have h : (2 / D) * (u * (p₁ 0 - 1 / 2 * (p₁ 0 + p₂ 0)) +
          v * (p₁ 1 - 1 / 2 * (p₁ 1 + p₂ 1))) = -(u ^ 2 + v ^ 2) := by
        dsimp only [u, v]
        field_simp [hD.ne']
        ring
      rw [h, huv]
    · simp only [e, simEquiv_apply, pt_one, m, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      dsimp only [u, v]
      field_simp [hD.ne']
      ring
  have hR' : pt 1 0 ∈ K' := by
    refine ⟨p₂, hp₂, ?_⟩
    have hmap : e p₂ + c = e (p₂ - m) := by
      dsimp only [c]
      rw [map_sub, sub_eq_add_neg]
    dsimp only
    rw [hmap]
    apply P_ext
    · simp only [e, simEquiv_apply, pt_zero, m, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      have h : (2 / D) * (u * (p₂ 0 - 1 / 2 * (p₁ 0 + p₂ 0)) +
          v * (p₂ 1 - 1 / 2 * (p₁ 1 + p₂ 1))) = u ^ 2 + v ^ 2 := by
        dsimp only [u, v]
        field_simp [hD.ne']
        ring
      rw [h, huv]
    · simp only [e, simEquiv_apply, pt_one, m, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      dsimp only [u, v]
      field_simp [hD.ne']
      ring
  have hdiam' : ∀ x ∈ K', ∀ y ∈ K', dist x y ≤ 2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    dsimp only
    rw [dist_simEquiv D u v hD huv c x y]
    have hle : dist x y ≤ D := hmax x hx y hy
    calc (2 / D) * dist x y ≤ (2 / D) * D :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 := div_mul_cancel₀ 2 hD.ne'
  have hcov' := normalized_covering hK' hcomp' hne' hL' hR' hdiam'
  exact (covering_iff_affine_image e c K 4).mpr hcov'

end OMA.Proof_arxiv_2108_13277_R1_H1

theorem OMA.solution : OMA.R_arxiv_2108_13277_R1.H1 :=
  OMA.Proof_arxiv_2108_13277_R1_H1.levi_planar_covering
