-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2306_02959_R1

namespace OMA.P_arxiv_2306_02959_R1_H1

open MeasureTheory
open scoped BigOperators Pointwise
open OMA.S_arxiv_2306_02959

/-! ### Section 1: Inner product, hyperboloid geometry, and Klein ball model -/

private lemma dot_comm {d : ℕ} (x y : Point d) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private lemma dot_self_nonneg {d : ℕ} (x : Point d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dot_self_eq_zero {d : ℕ} {x : Point d} : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h0 : x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h0
  · rintro rfl
    simp [dot]

private lemma dot_self_pos {d : ℕ} {x : Point d} (hx : x ≠ 0) : 0 < dot x x :=
  lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm (mt dot_self_eq_zero.mp hx))

private lemma dot_zero_left {d : ℕ} (x : Point d) : dot 0 x = 0 := by
  simp [dot]

private lemma dot_zero_right {d : ℕ} (x : Point d) : dot x 0 = 0 := by
  simp [dot]

private lemma dot_add_left {d : ℕ} (x y z : Point d) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right {d : ℕ} (x y z : Point d) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_left {d : ℕ} (x y z : Point d) :
    dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right {d : ℕ} (x y z : Point d) :
    dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_left {d : ℕ} (c : ℝ) (x y : Point d) :
    dot (c • x) y = c * dot x y := by
  simp [dot, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right {d : ℕ} (c : ℝ) (x y : Point d) :
    dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_cauchy_schwarz_sq {d : ℕ} (x y : Point d) :
    (dot x y) ^ 2 ≤ dot x x * dot y y := by
  simpa only [dot, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x y

private lemma dot_abs_le {d : ℕ} (x y : Point d) :
    |dot x y| ≤ Real.sqrt (dot x x) * Real.sqrt (dot y y) := by
  rw [← Real.sqrt_mul (dot_self_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (dot_cauchy_schwarz_sq x y)

private lemma timeCoord_sq {d : ℕ} (x : Point d) :
    (timeCoord x) ^ 2 = 1 + dot x x := by
  unfold timeCoord
  exact Real.sq_sqrt (by linarith [dot_self_nonneg x])

private lemma one_le_timeCoord {d : ℕ} (x : Point d) : 1 ≤ timeCoord x := by
  unfold timeCoord
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + dot x x) := Real.sqrt_le_sqrt (by linarith [dot_self_nonneg x])

private lemma timeCoord_pos {d : ℕ} (x : Point d) : 0 < timeCoord x :=
  lt_of_lt_of_le zero_lt_one (one_le_timeCoord x)

private lemma timeCoord_zero {d : ℕ} : timeCoord (0 : Point d) = 1 := by
  simp [timeCoord, dot]

private lemma lorentz_sq_identity {d : ℕ} (x y : Point d) :
    (timeCoord x * timeCoord y) ^ 2 - (1 + dot x y) ^ 2 =
      dot (x - y) (x - y) + (dot x x * dot y y - (dot x y) ^ 2) := by
  have hx : (timeCoord x) ^ 2 = 1 + dot x x := timeCoord_sq x
  have hy : (timeCoord y) ^ 2 = 1 + dot y y := timeCoord_sq y
  have hxy : dot (x - y) (x - y) = dot x x - 2 * dot x y + dot y y := by
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm y x]
    ring
  calc
    (timeCoord x * timeCoord y) ^ 2 - (1 + dot x y) ^ 2
        = (timeCoord x) ^ 2 * (timeCoord y) ^ 2 - (1 + dot x y) ^ 2 := by ring
    _ = (1 + dot x x) * (1 + dot y y) - (1 + dot x y) ^ 2 := by rw [hx, hy]
    _ = (dot x x - 2 * dot x y + dot y y) + (dot x x * dot y y - (dot x y) ^ 2) := by ring
    _ = dot (x - y) (x - y) + (dot x x * dot y y - (dot x y) ^ 2) := by rw [hxy]

private lemma one_le_lorentz {d : ℕ} (x y : Point d) :
    1 ≤ timeCoord x * timeCoord y - dot x y := by
  have hsq : (1 + dot x y) ^ 2 ≤ (timeCoord x * timeCoord y) ^ 2 := by
    have hdiff := lorentz_sq_identity x y
    have h1 := dot_self_nonneg (x - y)
    have h2 : 0 ≤ dot x x * dot y y - (dot x y) ^ 2 := sub_nonneg.mpr (dot_cauchy_schwarz_sq x y)
    linarith
  have hnonneg : 0 ≤ timeCoord x * timeCoord y :=
    mul_nonneg (timeCoord_pos x).le (timeCoord_pos y).le
  have habs : |1 + dot x y| ≤ |timeCoord x * timeCoord y| := sq_le_sq.mp hsq
  rw [abs_of_nonneg hnonneg] at habs
  linarith [le_abs_self (1 + dot x y)]

private lemma lorentz_eq_one_iff {d : ℕ} (x y : Point d) :
    timeCoord x * timeCoord y - dot x y = 1 ↔ x = y := by
  constructor
  · intro h
    have heq : timeCoord x * timeCoord y = 1 + dot x y := by linarith
    have hzero : dot (x - y) (x - y) + (dot x x * dot y y - (dot x y) ^ 2) = 0 := by
      rw [← lorentz_sq_identity, heq, sub_self]
    have h1 := dot_self_nonneg (x - y)
    have h2 : 0 ≤ dot x x * dot y y - (dot x y) ^ 2 := sub_nonneg.mpr (dot_cauchy_schwarz_sq x y)
    have hsub : dot (x - y) (x - y) = 0 := by linarith
    exact sub_eq_zero.mp (dot_self_eq_zero.mp hsub)
  · rintro rfl
    have hsq := timeCoord_sq x
    nlinarith

private lemma hyperDist_nonneg {d : ℕ} (x y : Point d) : 0 ≤ hyperDist x y :=
  Real.arcosh_nonneg (one_le_lorentz x y)

private lemma hyperDist_eq_zero_iff {d : ℕ} (x y : Point d) :
    hyperDist x y = 0 ↔ x = y := by
  unfold hyperDist
  rw [Real.arcosh_eq_zero_iff (one_le_lorentz x y), lorentz_eq_one_iff]

private lemma hyperDist_pos_iff {d : ℕ} (x y : Point d) :
    0 < hyperDist x y ↔ x ≠ y := by
  constructor
  · intro h hxy
    exact h.ne' ((hyperDist_eq_zero_iff x y).mpr hxy)
  · intro hxy
    exact lt_of_le_of_ne (hyperDist_nonneg x y) (Ne.symm (mt (hyperDist_eq_zero_iff x y).mp hxy))

private lemma cosh_hyperDist {d : ℕ} (x y : Point d) :
    Real.cosh (hyperDist x y) = timeCoord x * timeCoord y - dot x y :=
  Real.cosh_arcosh (one_le_lorentz x y)

private lemma hyperDist_comm {d : ℕ} (x y : Point d) :
    hyperDist x y = hyperDist y x := by
  simp only [hyperDist, mul_comm (timeCoord x), dot_comm x y]

private lemma hyperDist_zero_le_iff_timeCoord {d : ℕ} {r : ℝ} (hr : 0 < r) (x : Point d) :
    hyperDist 0 x ≤ r ↔ timeCoord x ≤ Real.cosh r := by
  have h1 : hyperDist 0 x = Real.arcosh (timeCoord x) := by
    simp [hyperDist, timeCoord_zero, dot_zero_left]
  rw [h1]
  have hcosh : Real.arcosh (Real.cosh r) = r := Real.arcosh_cosh hr.le
  conv_lhs => rw [← hcosh]
  exact Real.arcosh_le_arcosh (timeCoord_pos x) (Real.cosh_pos r)

private lemma hyperDist_le_two_mul {d : ℕ} {r : ℝ} (hr : 0 < r) {x y : Point d}
    (hx : hyperDist 0 x ≤ r) (hy : hyperDist 0 y ≤ r) :
    hyperDist x y ≤ 2 * r := by
  have htx : timeCoord x ≤ Real.cosh r := (hyperDist_zero_le_iff_timeCoord hr x).mp hx
  have hty : timeCoord y ≤ Real.cosh r := (hyperDist_zero_le_iff_timeCoord hr y).mp hy
  have hdx : Real.sqrt (dot x x) ≤ Real.sinh r := by
    have hsinh_nn : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr.le
    rw [← Real.sqrt_sq hsinh_nn]
    apply Real.sqrt_le_sqrt
    have hsq := timeCoord_sq x
    have hch : (Real.cosh r) ^ 2 - (Real.sinh r) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    have htx2 : (timeCoord x) ^ 2 ≤ (Real.cosh r) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (timeCoord_pos x), abs_of_pos (Real.cosh_pos r)]; exact htx)
    linarith
  have hdy : Real.sqrt (dot y y) ≤ Real.sinh r := by
    have hsinh_nn : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr.le
    rw [← Real.sqrt_sq hsinh_nn]
    apply Real.sqrt_le_sqrt
    have hsq := timeCoord_sq y
    have hch : (Real.cosh r) ^ 2 - (Real.sinh r) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    have hty2 : (timeCoord y) ^ 2 ≤ (Real.cosh r) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (timeCoord_pos y), abs_of_pos (Real.cosh_pos r)]; exact hty)
    linarith
  have hlor : timeCoord x * timeCoord y - dot x y ≤ Real.cosh (2 * r) := by
    have hneg : -dot x y ≤ Real.sqrt (dot x x) * Real.sqrt (dot y y) :=
      (neg_le_abs (dot x y)).trans (dot_abs_le x y)
    have h1 : timeCoord x * timeCoord y ≤ Real.cosh r * Real.cosh r :=
      mul_le_mul htx hty (timeCoord_pos y).le (Real.cosh_pos r).le
    have h2 : Real.sqrt (dot x x) * Real.sqrt (dot y y) ≤ Real.sinh r * Real.sinh r :=
      mul_le_mul hdx hdy (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.mpr hr.le)
    have h2r : Real.cosh (2 * r) = Real.cosh r * Real.cosh r + Real.sinh r * Real.sinh r := by
      rw [two_mul, Real.cosh_add]
    linarith
  have hpos1 : 0 < timeCoord x * timeCoord y - dot x y := lt_of_lt_of_le zero_lt_one (one_le_lorentz x y)
  have h2r_nn : 0 ≤ 2 * r := by linarith
  calc
    hyperDist x y = Real.arcosh (timeCoord x * timeCoord y - dot x y) := rfl
    _ ≤ Real.arcosh (Real.cosh (2 * r)) :=
      (Real.arcosh_le_arcosh hpos1 (Real.cosh_pos (2 * r))).mpr hlor
    _ = 2 * r := Real.arcosh_cosh h2r_nn

private noncomputable def klein {d : ℕ} (x : Point d) : Point d :=
  (timeCoord x)⁻¹ • x

private noncomputable def hyper {d : ℕ} (u : Point d) : Point d :=
  (Real.sqrt (1 - dot u u))⁻¹ • u

private lemma dot_klein_self {d : ℕ} (x : Point d) :
    dot (klein x) (klein x) = dot x x / (1 + dot x x) := by
  unfold klein
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, timeCoord_sq]
  ring

private lemma dot_klein_lt_one {d : ℕ} (x : Point d) :
    dot (klein x) (klein x) < 1 := by
  rw [dot_klein_self, div_lt_one (by linarith [dot_self_nonneg x])]
  linarith

private lemma hyper_klein {d : ℕ} (x : Point d) : hyper (klein x) = x := by
  unfold hyper
  have h1 : 1 - dot (klein x) (klein x) = ((timeCoord x)⁻¹) ^ 2 := by
    rw [dot_klein_self, inv_pow, timeCoord_sq]
    have hpos : (1 : ℝ) + dot x x ≠ 0 := by linarith [dot_self_nonneg x]
    field_simp [hpos]
    ring
  rw [h1, Real.sqrt_sq (inv_nonneg.mpr (timeCoord_pos x).le), inv_inv]
  unfold klein
  rw [smul_smul, mul_inv_cancel₀ (timeCoord_pos x).ne', one_smul]

private lemma timeCoord_hyper {d : ℕ} {u : Point d} (hu : dot u u < 1) :
    timeCoord (hyper u) = (Real.sqrt (1 - dot u u))⁻¹ := by
  have hpos : 0 < 1 - dot u u := sub_pos.mpr hu
  have hsq : 1 + dot (hyper u) (hyper u) = ((Real.sqrt (1 - dot u u))⁻¹) ^ 2 := by
    unfold hyper
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le]
    have hne : 1 - dot u u ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  unfold timeCoord
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private lemma klein_hyper {d : ℕ} {u : Point d} (hu : dot u u < 1) :
    klein (hyper u) = u := by
  have hpos : 0 < Real.sqrt (1 - dot u u) := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  unfold klein
  rw [timeCoord_hyper hu, inv_inv]
  unfold hyper
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma tanh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos r)

private lemma tanh_lt_one (r : ℝ) : Real.tanh r < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos r)]
  have hexp : 0 < Real.exp (-r) := Real.exp_pos (-r)
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith

private lemma tanh_lt_self {r : ℝ} (hr : 0 < r) : Real.tanh r < r := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos r)]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t * Real.cosh t) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 : HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t)
        (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
      h1.sub (Real.hasDerivAt_sinh x)
    have heq : 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x := by ring
    rwa [heq] at h2
  have hstrict : StrictMonoOn (fun t => t * Real.cosh t - Real.sinh t) (Set.Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      exact mul_pos hx.1 (Real.sinh_pos_iff.mpr hx.1)
  have hlt := hstrict ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr
  simp only [zero_mul, Real.sinh_zero, sub_self] at hlt
  linarith

private lemma curvatureFactor_gt_one {r : ℝ} (hr : 0 < r) : 1 < curvatureFactor r := by
  unfold curvatureFactor
  rw [one_lt_div (tanh_pos_of_pos hr)]
  exact tanh_lt_self hr

private lemma curvatureFactor_gt_self {r : ℝ} (hr : 0 < r) : r < curvatureFactor r := by
  unfold curvatureFactor
  rw [lt_div_iff₀ (tanh_pos_of_pos hr)]
  nlinarith [tanh_lt_one r]

private def kleinBall (d : ℕ) (r : ℝ) : Set (Point d) :=
  {u | dot u u ≤ (Real.tanh r) ^ 2}

private lemma mem_kleinBall_iff {d : ℕ} {r : ℝ} (hr : 0 < r) (x : Point d) :
    klein x ∈ kleinBall d r ↔ hyperDist 0 x ≤ r := by
  change dot (klein x) (klein x) ≤ (Real.tanh r) ^ 2 ↔ hyperDist 0 x ≤ r
  rw [dot_klein_self, hyperDist_zero_le_iff_timeCoord hr]
  have h1 : 0 < 1 + dot x x := by linarith [dot_self_nonneg x]
  have hcosh_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hcosh_sq : (Real.cosh r) ^ 2 = 1 + (Real.sinh r) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have htanh : (Real.tanh r) ^ 2 = (Real.sinh r) ^ 2 / (1 + (Real.sinh r) ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, hcosh_sq]
  rw [htanh, div_le_div_iff₀ h1 (by linarith [sq_nonneg (Real.sinh r)])]
  constructor
  · intro h
    have hdx : dot x x ≤ (Real.sinh r) ^ 2 := by nlinarith
    have hsq : (timeCoord x) ^ 2 ≤ (Real.cosh r) ^ 2 := by
      rw [timeCoord_sq, hcosh_sq]
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos (timeCoord_pos x), abs_of_pos hcosh_pos] at habs
  · intro h
    have hsq : (timeCoord x) ^ 2 ≤ (Real.cosh r) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (timeCoord_pos x), abs_of_pos hcosh_pos]; exact h)
    rw [timeCoord_sq, hcosh_sq] at hsq
    nlinarith

private lemma dot_lt_one_of_mem_kleinBall {d : ℕ} {r : ℝ} (hr : 0 < r) {u : Point d}
    (hu : u ∈ kleinBall d r) : dot u u < 1 := by
  have ht1 : Real.tanh r < 1 := tanh_lt_one r
  have ht0 : 0 < Real.tanh r := tanh_pos_of_pos hr
  have hsq : (Real.tanh r) ^ 2 < 1 := by nlinarith
  exact lt_of_le_of_lt hu hsq

private lemma hyperDist_zero_hyper_le {d : ℕ} {r : ℝ} (hr : 0 < r) {u : Point d}
    (hu : u ∈ kleinBall d r) : hyperDist 0 (hyper u) ≤ r := by
  rw [← mem_kleinBall_iff hr, klein_hyper (dot_lt_one_of_mem_kleinBall hr hu)]
  exact hu

private lemma convex_kleinBall (d : ℕ) (r : ℝ) : Convex ℝ (kleinBall d r) := by
  intro x hx y hy a b ha hb hab
  change dot (a • x + b • y) (a • x + b • y) ≤ (Real.tanh r) ^ 2
  have hexp : dot (a • x + b • y) (a • x + b • y) =
      a ^ 2 * dot x x + 2 * a * b * dot x y + b ^ 2 * dot y y := by
    rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, dot_smul_left,
      dot_smul_right, dot_comm y x]
    ring
  have hcs : 2 * dot x y ≤ dot x x + dot y y := by
    have h := dot_self_nonneg (x - y)
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm y x] at h
    linarith
  have h1 : dot (a • x + b • y) (a • x + b • y) ≤ a * dot x x + b * dot y y := by
    rw [hexp]
    have hba : 0 ≤ a * b := mul_nonneg ha hb
    have hdiff : a * dot x x + b * dot y y -
        (a ^ 2 * dot x x + 2 * a * b * dot x y + b ^ 2 * dot y y) =
        a * b * (dot x x + dot y y - 2 * dot x y) := by
      have ha' : a - a ^ 2 = a * b := by nlinarith [hab]
      have hb' : b - b ^ 2 = a * b := by nlinarith [hab]
      linarith [congrArg (· * dot x x) ha', congrArg (· * dot y y) hb']
    have hnn : 0 ≤ a * b * (dot x x + dot y y - 2 * dot x y) :=
      mul_nonneg hba (by linarith)
    linarith
  have hx' : dot x x ≤ (Real.tanh r) ^ 2 := hx
  have hy' : dot y y ≤ (Real.tanh r) ^ 2 := hy
  nlinarith

private lemma isCompact_kleinBall (d : ℕ) (r : ℝ) : IsCompact (kleinBall d r) := by
  have hclosed : IsClosed (kleinBall d r) := by
    have hcont : Continuous (fun u : Point d => dot u u) := by
      unfold dot
      fun_prop
    exact isClosed_le hcont continuous_const
  have hsub : kleinBall d r ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (-|Real.tanh r|) |Real.tanh r|) := by
    intro u hu i _
    have hterm : (u i) ^ 2 ≤ dot u u := by
      have := Finset.single_le_sum (f := fun j : Fin d => u j * u j)
        (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      simpa [dot, sq] using this
    have hsq : (u i) ^ 2 ≤ (Real.tanh r) ^ 2 := hterm.trans hu
    exact abs_le.mp (sq_le_sq.mp hsq)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma volume_kleinBall_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume (kleinBall d r) := by
  set δ : ℝ := Real.tanh r / Real.sqrt ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos (tanh_pos_of_pos hr) (Real.sqrt_pos.mpr (by positivity))
  set box : Set (Point d) := Set.univ.pi (fun _ : Fin d => Set.Ioo (-δ) δ)
  have hsub : box ⊆ kleinBall d r := by
    intro u hu
    change dot u u ≤ (Real.tanh r) ^ 2
    have hterm : ∀ i : Fin d, u i * u i ≤ δ ^ 2 := by
      intro i
      have hi := hu i (Set.mem_univ i)
      have habs : |u i| < δ := abs_lt.mpr hi
      have hsq : (u i) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_abs (u i), abs_nonneg (u i)]
      simpa [sq] using hsq
    calc
      dot u u = ∑ i : Fin d, u i * u i := rfl
      _ ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * δ ^ 2 := by simp
      _ = (d : ℝ) * ((Real.tanh r) ^ 2 / ((d : ℝ) + 1)) := by
        simp only [δ, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
      _ = ((d : ℝ) / ((d : ℝ) + 1)) * (Real.tanh r) ^ 2 := by ring
      _ ≤ 1 * (Real.tanh r) ^ 2 := by
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hle : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one hd1).mpr (by linarith)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (Real.tanh r) ^ 2 := one_mul _
  have hbox_pos : 0 < volume box := by
    rw [Real.volume_pi_Ioo, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact lt_of_lt_of_le hbox_pos (measure_mono hsub)

/-! ### Section 2: Subgradient cutting planes and Klein homothety progress -/

private lemma subgradient_klein_cut {d : ℕ} {f : Point d → ℝ} {x g : Point d}
    (hg : IsSubgradient f x g) (y : Point d)
    (hdot : dot g (klein x) ≤ dot g (klein y)) :
    f x ≤ f y := by
  by_cases hxy : x = y
  · rw [hxy]
  · have hstep := hg y
    have hdist : 0 < hyperDist x y := (hyperDist_pos_iff x y).mpr hxy
    have hsinh : 0 < Real.sinh (hyperDist x y) := Real.sinh_pos_iff.mpr hdist
    have hfac : 0 < hyperDist x y / Real.sinh (hyperDist x y) := div_pos hdist hsinh
    have hty : 0 < timeCoord y := timeCoord_pos y
    have hlin : dot g y - (dot x g / timeCoord x) * timeCoord y =
        timeCoord y * (dot g (klein y) - dot g (klein x)) := by
      unfold klein
      rw [dot_smul_right, dot_smul_right, dot_comm x g]
      have htyne : timeCoord y ≠ 0 := hty.ne'
      field_simp [htyne]
    have hpair : 0 ≤ logPairing x g y := by
      unfold logPairing
      rw [hlin]
      exact mul_nonneg hfac.le (mul_nonneg hty.le (sub_nonneg.mpr hdot))
    linarith

private lemma subgradient_zero_minimizer {d : ℕ} {f : Point d → ℝ} {x : Point d}
    (h0 : IsSubgradient f x 0) (y : Point d) : f x ≤ f y :=
  subgradient_klein_cut h0 y (by simp [dot_zero_left])

private lemma sinh_le_mul_exp (x : ℝ) : Real.sinh x ≤ x * Real.exp x := by
  rw [Real.sinh_eq]
  have h1 : 1 - 2 * x ≤ Real.exp (-2 * x) := by
    have := Real.add_one_le_exp (-2 * x)
    linarith
  have h2 : Real.exp x * (1 - Real.exp (-2 * x)) = Real.exp x - Real.exp (-x) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp x := Real.exp_pos x
  nlinarith

private lemma sinh_sq_add_identity (a b : ℝ) :
    (Real.sinh a) ^ 2 + (Real.sinh b) ^ 2 + 2 * Real.sinh a * Real.sinh b * Real.cosh (a + b) =
      (Real.sinh (a + b)) ^ 2 := by
  rw [Real.sinh_add, Real.cosh_add]
  have ha := Real.cosh_sq_sub_sinh_sq a
  have hb := Real.cosh_sq_sub_sinh_sq b
  nlinarith

private lemma timeCoord_geodesic {d : ℕ} (x z : Point d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hxz : x ≠ z) :
    timeCoord (geodesic x z t) =
      (Real.sinh ((1 - t) * hyperDist x z) / Real.sinh (hyperDist x z)) * timeCoord x +
      (Real.sinh (t * hyperDist x z) / Real.sinh (hyperDist x z)) * timeCoord z := by
  set D : ℝ := hyperDist x z
  have hD : 0 < D := (hyperDist_pos_iff x z).mpr hxz
  have hDne : D ≠ 0 := hD.ne'
  have hsinhD : 0 < Real.sinh D := Real.sinh_pos_iff.mpr hD
  set A : ℝ := Real.sinh ((1 - t) * D) / Real.sinh D
  set B : ℝ := Real.sinh (t * D) / Real.sinh D
  have hgeo : geodesic x z t = A • x + B • z := by
    unfold geodesic
    simp only [hDne, ↓reduceIte, D, A, B]
  have hA : 0 ≤ A := div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hD.le)) hsinhD.le
  have hB : 0 ≤ B := div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hD.le)) hsinhD.le
  have hsum_nn : 0 ≤ A * timeCoord x + B * timeCoord z :=
    add_nonneg (mul_nonneg hA (timeCoord_pos x).le) (mul_nonneg hB (timeCoord_pos z).le)
  have hsq : 1 + dot (A • x + B • z) (A • x + B • z) = (A * timeCoord x + B * timeCoord z) ^ 2 := by
    have hdot : dot (A • x + B • z) (A • x + B • z) =
        A ^ 2 * dot x x + 2 * A * B * dot x z + B ^ 2 * dot z z := by
      rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_right,
        dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, dot_smul_left,
        dot_smul_right, dot_comm z x]
      ring
    have hAB : A ^ 2 + B ^ 2 + 2 * A * B * Real.cosh D = 1 := by
      have hid := sinh_sq_add_identity ((1 - t) * D) (t * D)
      have hadd : (1 - t) * D + t * D = D := by ring
      rw [hadd] at hid
      simp only [A, B]
      have hne : Real.sinh D ≠ 0 := hsinhD.ne'
      field_simp [hne]
      linarith
    have hcosh : Real.cosh D = timeCoord x * timeCoord z - dot x z := cosh_hyperDist x z
    have hx := timeCoord_sq x
    have hz := timeCoord_sq z
    rw [hcosh] at hAB
    calc
      1 + dot (A • x + B • z) (A • x + B • z)
          = (A ^ 2 + B ^ 2 + 2 * A * B * (timeCoord x * timeCoord z - dot x z)) +
            (A ^ 2 * dot x x + 2 * A * B * dot x z + B ^ 2 * dot z z) := by rw [hAB, hdot]
      _ = A ^ 2 * (1 + dot x x) + 2 * A * B * (timeCoord x * timeCoord z) + B ^ 2 * (1 + dot z z) := by ring
      _ = A ^ 2 * (timeCoord x) ^ 2 + 2 * A * B * (timeCoord x * timeCoord z) + B ^ 2 * (timeCoord z) ^ 2 := by
        rw [← hx, ← hz]
      _ = (A * timeCoord x + B * timeCoord z) ^ 2 := by ring
  rw [hgeo]
  change Real.sqrt (1 + dot (A • x + B • z) (A • x + B • z)) = A * timeCoord x + B * timeCoord z
  rw [hsq, Real.sqrt_sq hsum_nn]

private lemma klein_homothety_progress {d : ℕ} {r ε : ℝ} (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {f : Point d → ℝ} {minimizer : Point d}
    (hf : IsObjective r f minimizer) {v : Point d} (hv : v ∈ kleinBall d r) :
    let α := (ε / 4) * Real.exp (-3 * r)
    let w := (1 - α) • klein minimizer + α • v
    dot w w < 1 ∧ f (hyper w) - f minimizer ≤ ε * r := by
  intro α w
  have hexp_lt : Real.exp (-3 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-3 * r) := Real.exp_pos (-3 * r)
  have hα_pos : 0 < α := mul_pos (by linarith) hexp_pos
  have hα_lt : α < 1 / 2 := by
    show (ε / 4) * Real.exp (-3 * r) < 1 / 2
    nlinarith
  have hu_mem : klein minimizer ∈ kleinBall d r := (mem_kleinBall_iff hr minimizer).mpr hf.1
  have hw_mem : w ∈ kleinBall d r :=
    convex_kleinBall d r hu_mem hv (by linarith) hα_pos.le (by ring)
  have hw_lt : dot w w < 1 := dot_lt_one_of_mem_kleinBall hr hw_mem
  refine ⟨hw_lt, ?_⟩
  set z : Point d := hyper v
  have hz_klein : klein z = v := klein_hyper (dot_lt_one_of_mem_kleinBall hr hv)
  have hz_dist : hyperDist 0 z ≤ r := hyperDist_zero_hyper_le hr hv
  by_cases hxz : minimizer = z
  · have hw_eq : w = klein minimizer := by
      have hv_eq : v = klein minimizer := by rw [← hz_klein, ← hxz]
      simp only [w, hv_eq, ← add_smul, sub_add_cancel, one_smul]
    rw [hw_eq, hyper_klein, sub_self]
    exact mul_nonneg hε0.le hr.le
  · set D : ℝ := hyperDist minimizer z
    have hD_pos : 0 < D := (hyperDist_pos_iff minimizer z).mpr hxz
    have hD_le : D ≤ 2 * r := hyperDist_le_two_mul hr hf.1 hz_dist
    have hsinhD : 0 < Real.sinh D := Real.sinh_pos_iff.mpr hD_pos
    set denom : ℝ → ℝ := fun t =>
      Real.sinh ((1 - t) * D) * timeCoord minimizer + Real.sinh (t * D) * timeCoord z
    set lam : ℝ → ℝ := fun t => (Real.sinh (t * D) * timeCoord z) / denom t
    have hdenom_pos : ∀ t ∈ Set.Icc (0 : ℝ) (ε / 2), 0 < denom t := by
      intro t ht
      have ht1 : t < 1 := by linarith [ht.2]
      have h1 : 0 < Real.sinh ((1 - t) * D) * timeCoord minimizer :=
        mul_pos (Real.sinh_pos_iff.mpr (mul_pos (by linarith) hD_pos)) (timeCoord_pos minimizer)
      have h2 : 0 ≤ Real.sinh (t * D) * timeCoord z :=
        mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hD_pos.le)) (timeCoord_pos z).le
      linarith
    have hlam_cont : ContinuousOn lam (Set.Icc 0 (ε / 2)) := by
      refine ContinuousOn.div ?_ ?_ fun t ht => (hdenom_pos t ht).ne'
      · exact ((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).mul
          continuous_const).continuousOn
      · exact (((Real.continuous_sinh.comp ((continuous_const.sub continuous_id).mul
          continuous_const)).mul continuous_const).add
          ((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).mul
          continuous_const)).continuousOn
    have hlam0 : lam 0 = 0 := by simp [lam]
    have hlam_hi : α ≤ lam (ε / 2) := by
      have hε2_mem : ε / 2 ∈ Set.Icc (0 : ℝ) (ε / 2) := ⟨by linarith, le_rfl⟩
      have hdpos : 0 < denom (ε / 2) := hdenom_pos (ε / 2) hε2_mem
      rw [show lam (ε / 2) = (Real.sinh (ε / 2 * D) * timeCoord z) / denom (ε / 2) from rfl,
        le_div_iff₀ hdpos]
      have htm : timeCoord minimizer ≤ Real.exp r := by
        have h1 : timeCoord minimizer ≤ Real.cosh r :=
          (hyperDist_zero_le_iff_timeCoord hr minimizer).mp hf.1
        have h2 : Real.cosh r ≤ Real.exp r := by
          rw [Real.cosh_eq]
          have : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
          linarith
        exact h1.trans h2
      have htz : 1 ≤ timeCoord z := one_le_timeCoord z
      have hsinh_lo : (ε / 2) * D ≤ Real.sinh ((ε / 2) * D) :=
        Real.self_le_sinh_iff.mpr (by positivity)
      have hsinh_hi : Real.sinh ((1 - ε / 2) * D) ≤ D * Real.exp (2 * r) := by
        have h1 : Real.sinh ((1 - ε / 2) * D) ≤ Real.sinh D :=
          Real.sinh_le_sinh.mpr (by nlinarith)
        have h2 : Real.sinh D ≤ D * Real.exp D := sinh_le_mul_exp D
        have h3 : D * Real.exp D ≤ D * Real.exp (2 * r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD_le) hD_pos.le
        exact h1.trans (h2.trans h3)
      have hprod_lhs : α * (Real.sinh ((1 - ε / 2) * D) * timeCoord minimizer) ≤ (ε / 4) * D := by
        have h1 : Real.sinh ((1 - ε / 2) * D) * timeCoord minimizer ≤
            (D * Real.exp (2 * r)) * Real.exp r :=
          mul_le_mul hsinh_hi htm (timeCoord_pos minimizer).le (by positivity)
        have h2 : α * ((D * Real.exp (2 * r)) * Real.exp r) = (ε / 4) * D := by
          have hexp3 : Real.exp (-3 * r) * (Real.exp (2 * r) * Real.exp r) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
            have hz0 : -3 * r + (2 * r + r) = 0 := by ring
            rw [hz0, Real.exp_zero]
          calc
            α * ((D * Real.exp (2 * r)) * Real.exp r)
                = (ε / 4) * D * (Real.exp (-3 * r) * (Real.exp (2 * r) * Real.exp r)) := by
              simp only [α]; ring
            _ = (ε / 4) * D := by rw [hexp3, mul_one]
        calc
          α * (Real.sinh ((1 - ε / 2) * D) * timeCoord minimizer)
              ≤ α * ((D * Real.exp (2 * r)) * Real.exp r) :=
            mul_le_mul_of_nonneg_left h1 hα_pos.le
          _ = (ε / 4) * D := h2
      have hprod_rhs : (ε / 4) * D ≤ (1 - α) * (Real.sinh ((ε / 2) * D) * timeCoord z) := by
        have h1 : (ε / 2) * D ≤ Real.sinh ((ε / 2) * D) * timeCoord z := by
          nlinarith [hsinh_lo, htz, mul_pos hε0 hD_pos]
        have h2 : (1 / 2 : ℝ) * ((ε / 2) * D) ≤ (1 - α) * (Real.sinh ((ε / 2) * D) * timeCoord z) :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
        linarith
      change α * (Real.sinh ((1 - ε / 2) * D) * timeCoord minimizer +
          Real.sinh ((ε / 2) * D) * timeCoord z) ≤ Real.sinh ((ε / 2) * D) * timeCoord z
      linarith
    have hα_mem : α ∈ Set.Icc (lam 0) (lam (ε / 2)) := ⟨by linarith [hlam0, hα_pos], hlam_hi⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ ε / 2) hlam_cont hα_mem
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_mem.1, by linarith [ht_mem.2, hε1]⟩
    have hklein_geo : klein (geodesic minimizer z t) = w := by
      have htc := timeCoord_geodesic minimizer z ht01 hxz
      have hDne : D ≠ 0 := hD_pos.ne'
      have hgeo : geodesic minimizer z t =
          (Real.sinh ((1 - t) * D) / Real.sinh D) • minimizer +
          (Real.sinh (t * D) / Real.sinh D) • z := by
        unfold geodesic
        simp only [hDne, ↓reduceIte, D]
      have htc_eq : timeCoord (geodesic minimizer z t) = denom t / Real.sinh D := by
        rw [htc]
        simp only [denom, D]
        ring
      have hdpos : 0 < denom t := hdenom_pos t ht_mem
      have h1_sub : 1 - α = (Real.sinh ((1 - t) * D) * timeCoord minimizer) / denom t := by
        rw [← ht_eq]
        have hdne : denom t ≠ 0 := hdpos.ne'
        have hsum : Real.sinh ((1 - t) * D) * timeCoord minimizer + Real.sinh (t * D) * timeCoord z = denom t := rfl
        have hlam_def : lam t = (Real.sinh (t * D) * timeCoord z) / denom t := rfl
        rw [hlam_def]
        field_simp [hdne]
        rw [mul_comm D (1 - t)]
        linarith
      funext i
      have hvi : v i = (timeCoord z)⁻¹ * z i := by
        have := congrFun hz_klein i
        simpa [klein, Pi.smul_apply, smul_eq_mul] using this.symm
      change (timeCoord (geodesic minimizer z t))⁻¹ * (geodesic minimizer z t) i =
        (1 - α) * ((timeCoord minimizer)⁻¹ * minimizer i) + α * v i
      rw [htc_eq, hgeo, h1_sub, ← ht_eq, hvi]
      simp only [lam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsdne : Real.sinh D ≠ 0 := hsinhD.ne'
      have hdne : denom t ≠ 0 := hdpos.ne'
      have htmne : timeCoord minimizer ≠ 0 := (timeCoord_pos minimizer).ne'
      have htzne : timeCoord z ≠ 0 := (timeCoord_pos z).ne'
      field_simp [hsdne, hdne, htmne, htzne]
    have hhy_eq : hyper w = geodesic minimizer z t := by
      rw [← hklein_geo, hyper_klein]
    rw [hhy_eq]
    have hconv := hf.2.2.2 minimizer z t ht01
    have hlip := hf.2.2.1 z minimizer
    have hmin := hf.2.1 z
    have hfz : f z - f minimizer ≤ D := by
      have h1 : f z - f minimizer ≤ |f z - f minimizer| := le_abs_self _
      have h2 : |f z - f minimizer| ≤ hyperDist z minimizer := hlip
      rw [hyperDist_comm] at h2
      exact h1.trans h2
    calc
      f (geodesic minimizer z t) - f minimizer
          ≤ ((1 - t) * f minimizer + t * f z) - f minimizer := by linarith
      _ = t * (f z - f minimizer) := by ring
      _ ≤ (ε / 2) * (2 * r) := by
        have hfz_nn : 0 ≤ f z - f minimizer := sub_nonneg.mpr hmin
        exact mul_le_mul ht_mem.2 (hfz.trans hD_le) hfz_nn (by linarith)
      _ = ε * r := by ring


/-! ### Section 3: Hadwiger-Ohmann proof of Brunn-Minkowski in Fin m -> R -/

private structure Box (m : ℕ) where
  lo : Fin m → ℝ
  hi : Fin m → ℝ
  lt : ∀ i, lo i < hi i

private def Box.toSet {m : ℕ} (b : Box m) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (b.lo i) (b.hi i)

private def Box.vol {m : ℕ} (b : Box m) : ℝ :=
  ∏ i : Fin m, (b.hi i - b.lo i)

private lemma Box.vol_pos {m : ℕ} (b : Box m) : 0 < b.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (b.lt i)

private lemma Box.isOpen_toSet {m : ℕ} (b : Box m) : IsOpen b.toSet :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

private lemma Box.measurableSet_toSet {m : ℕ} (b : Box m) : MeasurableSet b.toSet :=
  b.isOpen_toSet.measurableSet

private lemma Box.volume_toSet {m : ℕ} (b : Box m) :
    volume b.toSet = ENNReal.ofReal b.vol := by
  unfold Box.toSet Box.vol
  rw [Real.volume_pi_Ioo, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (b.lt i).le]

private def Box.add {m : ℕ} (b₁ b₂ : Box m) : Box m where
  lo := fun i => b₁.lo i + b₂.lo i
  hi := fun i => b₁.hi i + b₂.hi i
  lt := fun i => add_lt_add (b₁.lt i) (b₂.lt i)

private lemma Box.toSet_add {m : ℕ} (b₁ b₂ : Box m) :
    b₁.toSet + b₂.toSet = (b₁.add b₂).toSet := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ i _
    exact ⟨add_lt_add (hy i (Set.mem_univ i)).1 (hz i (Set.mem_univ i)).1,
      add_lt_add (hy i (Set.mem_univ i)).2 (hz i (Set.mem_univ i)).2⟩
  · intro hx
    let t : Fin m → ℝ := fun i =>
      (x i - (b₁.lo i + b₂.lo i)) / ((b₁.hi i - b₁.lo i) + (b₂.hi i - b₂.lo i))
    have ht : ∀ i, 0 < t i ∧ t i < 1 := by
      intro i
      have h1 : 0 < b₁.hi i - b₁.lo i := sub_pos.mpr (b₁.lt i)
      have h2 : 0 < b₂.hi i - b₂.lo i := sub_pos.mpr (b₂.lt i)
      have hxi := hx i (Set.mem_univ i)
      simp only [Box.add] at hxi
      constructor
      · exact div_pos (by linarith [hxi.1]) (by linarith)
      · rw [div_lt_one (by linarith)]
        linarith [hxi.2]
    refine ⟨fun i => b₁.lo i + t i * (b₁.hi i - b₁.lo i), ?_,
      fun i => b₂.lo i + t i * (b₂.hi i - b₂.lo i), ?_, ?_⟩
    · intro i _
      have h1 : 0 < b₁.hi i - b₁.lo i := sub_pos.mpr (b₁.lt i)
      exact ⟨by nlinarith [(ht i).1, h1], by nlinarith [(ht i).2, h1]⟩
    · intro i _
      have h2 : 0 < b₂.hi i - b₂.lo i := sub_pos.mpr (b₂.lt i)
      exact ⟨by nlinarith [(ht i).1, h2], by nlinarith [(ht i).2, h2]⟩
    · funext i
      have hden : (b₁.hi i - b₁.lo i) + (b₂.hi i - b₂.lo i) ≠ 0 := by
        linarith [b₁.lt i, b₂.lt i]
      simp only [Pi.add_apply, t]
      field_simp [hden]
      ring

private lemma Box.brunn_minkowski_single {m : ℕ} (hm : 0 < m) (b₁ b₂ : Box m) :
    (b₁.vol) ^ (1 / (m : ℝ)) + (b₂.vol) ^ (1 / (m : ℝ)) ≤
      (b₁.add b₂).vol ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  set a : Fin m → ℝ := fun i => b₁.hi i - b₁.lo i
  set c : Fin m → ℝ := fun i => b₂.hi i - b₂.lo i
  have ha : ∀ i, 0 < a i := fun i => sub_pos.mpr (b₁.lt i)
  have hc : ∀ i, 0 < c i := fun i => sub_pos.mpr (b₂.lt i)
  have hac : ∀ i, 0 < a i + c i := fun i => add_pos (ha i) (hc i)
  have hsum_w : ∑ _i : Fin m, (1 : ℝ) / (m : ℝ) = 1 := by
    simp [hm_ne]
  have ham1 : ∏ i : Fin m, (a i / (a i + c i)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      ∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (a i / (a i + c i)) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (m : ℝ))
      (fun i => a i / (a i + c i)) (fun _ _ => by positivity) hsum_w
      (fun i _ => div_nonneg (ha i).le (hac i).le)
  have ham2 : ∏ i : Fin m, (c i / (a i + c i)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      ∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (c i / (a i + c i)) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (m : ℝ))
      (fun i => c i / (a i + c i)) (fun _ _ => by positivity) hsum_w
      (fun i _ => div_nonneg (hc i).le (hac i).le)
  have hvol_add : (b₁.add b₂).vol = ∏ i : Fin m, (a i + c i) := by
    unfold Box.vol Box.add
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [a, c]
    ring
  have hV_pos : 0 < (b₁.add b₂).vol := (b₁.add b₂).vol_pos
  have hprod1 : ∏ i : Fin m, (a i / (a i + c i)) ^ ((1 : ℝ) / (m : ℝ)) =
      (b₁.vol) ^ (1 / (m : ℝ)) / (b₁.add b₂).vol ^ (1 / (m : ℝ)) := by
    rw [Real.finsetProd_rpow Finset.univ (fun i => a i / (a i + c i))
        (fun i _ => div_nonneg (ha i).le (hac i).le),
      Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun i _ => (ha i).le)
        (Finset.prod_nonneg fun i _ => (hac i).le), ← hvol_add]
    rfl
  have hprod2 : ∏ i : Fin m, (c i / (a i + c i)) ^ ((1 : ℝ) / (m : ℝ)) =
      (b₂.vol) ^ (1 / (m : ℝ)) / (b₁.add b₂).vol ^ (1 / (m : ℝ)) := by
    rw [Real.finsetProd_rpow Finset.univ (fun i => c i / (a i + c i))
        (fun i _ => div_nonneg (hc i).le (hac i).le),
      Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun i _ => (hc i).le)
        (Finset.prod_nonneg fun i _ => (hac i).le), ← hvol_add]
    rfl
  have hsum_add : (∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (a i / (a i + c i))) +
      (∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (c i / (a i + c i))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin m, (((1 : ℝ) / (m : ℝ)) * (a i / (a i + c i)) +
          ((1 : ℝ) / (m : ℝ)) * (c i / (a i + c i)))
          = ∑ _i : Fin m, ((1 : ℝ) / (m : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : a i + c i ≠ 0 := (hac i).ne'
        field_simp [hne]
      _ = 1 := hsum_w
  have hdiv : (b₁.vol) ^ (1 / (m : ℝ)) / (b₁.add b₂).vol ^ (1 / (m : ℝ)) +
      (b₂.vol) ^ (1 / (m : ℝ)) / (b₁.add b₂).vol ^ (1 / (m : ℝ)) ≤ 1 := by
    linarith [ham1, ham2, hprod1, hprod2, hsum_add]
  have hV_rpow : 0 < (b₁.add b₂).vol ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hV_pos _
  rw [← add_div, div_le_one hV_rpow] at hdiv
  exact hdiv

private def boxUnion {m : ℕ} (L : List (Box m)) : Set (Fin m → ℝ) :=
  ⋃ b ∈ L, b.toSet

private def boxDisjoint {m : ℕ} (L : List (Box m)) : Prop :=
  L.Pairwise fun b₁ b₂ => Disjoint b₁.toSet b₂.toSet

private def boxVol {m : ℕ} (L : List (Box m)) : ℝ :=
  (L.map Box.vol).sum

private lemma boxVol_nonneg {m : ℕ} (L : List (Box m)) : 0 ≤ boxVol L := by
  induction L with
  | nil => simp [boxVol]
  | cons b L ih =>
    simp only [boxVol, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg b.vol_pos.le ih

private lemma boxVol_pos {m : ℕ} {L : List (Box m)} (hL : L ≠ []) : 0 < boxVol L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b L' =>
    have hnn : 0 ≤ (L'.map Box.vol).sum := boxVol_nonneg L'
    simp only [boxVol, List.map_cons, List.sum_cons]
    linarith [b.vol_pos, hnn]

private lemma isOpen_boxUnion {m : ℕ} (L : List (Box m)) : IsOpen (boxUnion L) :=
  isOpen_biUnion fun b _ => b.isOpen_toSet

private lemma measurableSet_boxUnion {m : ℕ} (L : List (Box m)) : MeasurableSet (boxUnion L) :=
  (isOpen_boxUnion L).measurableSet

private lemma isOpen_boxUnion_add {m : ℕ} (L M : List (Box m)) :
    IsOpen (boxUnion L + boxUnion M) := by
  have heq : boxUnion L + boxUnion M = ⋃ b₁ ∈ L, ⋃ b₂ ∈ M, (b₁.add b₂).toSet := by
    ext x
    simp only [Set.mem_add, boxUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, ⟨b₁, hb₁, hy⟩, z, ⟨b₂, hb₂, hz⟩, rfl⟩
      refine ⟨b₁, hb₁, b₂, hb₂, ?_⟩
      rw [← Box.toSet_add]
      exact ⟨y, hy, z, hz, rfl⟩
    · rintro ⟨b₁, hb₁, b₂, hb₂, hx⟩
      rw [← Box.toSet_add] at hx
      rcases hx with ⟨y, hy, z, hz, rfl⟩
      exact ⟨y, ⟨b₁, hb₁, hy⟩, z, ⟨b₂, hb₂, hz⟩, rfl⟩
  rw [heq]
  exact isOpen_biUnion fun b₁ _ => isOpen_biUnion fun b₂ _ => (b₁.add b₂).isOpen_toSet

private lemma volume_boxUnion {m : ℕ} {L : List (Box m)} (hL : boxDisjoint L) :
    volume (boxUnion L) = ENNReal.ofReal (boxVol L) := by
  induction L with
  | nil => simp [boxUnion, boxVol]
  | cons b L' ih =>
    rw [boxDisjoint, List.pairwise_cons] at hL
    have hdisj : Disjoint b.toSet (boxUnion L') := by
      simp only [boxUnion, Set.disjoint_iUnion_right]
      intro b' hb'
      exact hL.1 b' hb'
    have hunion : boxUnion (b :: L') = b.toSet ∪ boxUnion L' := by
      ext x
      simp [boxUnion]
    rw [hunion, measure_union hdisj (measurableSet_boxUnion L'), b.volume_toSet, ih hL.2,
      ← ENNReal.ofReal_add b.vol_pos.le (boxVol_nonneg L')]
    simp [boxVol]

private def Box.restrictLeft {m : ℕ} (b : Box m) (k : Fin m) (c : ℝ) (hc : b.lo k < c) :
    Box m where
  lo := b.lo
  hi := Function.update b.hi k (min (b.hi k) c)
  lt := fun i => by
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self]
      exact lt_min (b.lt i) hc
    · simp only [Function.update_of_ne hik]
      exact b.lt i

private def Box.restrictRight {m : ℕ} (b : Box m) (k : Fin m) (c : ℝ) (hc : c < b.hi k) :
    Box m where
  lo := Function.update b.lo k (max (b.lo k) c)
  hi := b.hi
  lt := fun i => by
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self]
      exact max_lt (b.lt i) hc
    · simp only [Function.update_of_ne hik]
      exact b.lt i

private lemma Box.toSet_restrictLeft {m : ℕ} (b : Box m) (k : Fin m) (c : ℝ) (hc : b.lo k < c) :
    (b.restrictLeft k c hc).toSet = b.toSet ∩ {x | x k < c} := by
  ext x
  simp only [Box.toSet, Box.restrictLeft, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik
        have hk := h i
        simp only [Function.update_self, lt_min_iff] at hk
        exact ⟨hk.1, hk.2.1⟩
      · have hi := h i
        simp only [Function.update_of_ne hik] at hi
        exact hi
    · have hk := h k
      simp only [Function.update_self, lt_min_iff] at hk
      exact hk.2.2
  · rintro ⟨hb, hxc⟩ i
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self, lt_min_iff]
      exact ⟨(hb i).1, (hb i).2, hxc⟩
    · simp only [Function.update_of_ne hik]
      exact hb i

private lemma Box.toSet_restrictRight {m : ℕ} (b : Box m) (k : Fin m) (c : ℝ) (hc : c < b.hi k) :
    (b.restrictRight k c hc).toSet = b.toSet ∩ {x | c < x k} := by
  ext x
  simp only [Box.toSet, Box.restrictRight, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik
        have hk := h i
        simp only [Function.update_self, max_lt_iff] at hk
        exact ⟨hk.1.1, hk.2⟩
      · have hi := h i
        simp only [Function.update_of_ne hik] at hi
        exact hi
    · have hk := h k
      simp only [Function.update_self, max_lt_iff] at hk
      exact hk.1.2
  · rintro ⟨hb, hxc⟩ i
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self, max_lt_iff]
      exact ⟨⟨(hb i).1, hxc⟩, (hb i).2⟩
    · simp only [Function.update_of_ne hik]
      exact hb i

private lemma Box.vol_restrictLeft {m : ℕ} (b : Box m) (k : Fin m) (c : ℝ) (hc : b.lo k < c) :
    (b.restrictLeft k c hc).vol =
      (min (b.hi k) c - b.lo k) * ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i) := by
  unfold Box.vol Box.restrictLeft
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma Box.vol_restrictRight {m : ℕ} (b : Box m) (k : Fin m) (c : ℝ) (hc : c < b.hi k) :
    (b.restrictRight k c hc).vol =
      (b.hi k - max (b.lo k) c) * ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i) := by
  unfold Box.vol Box.restrictRight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private noncomputable def splitLeft {m : ℕ} (k : Fin m) (c : ℝ) : List (Box m) → List (Box m)
  | [] => []
  | b :: L =>
    if h : b.lo k < c then b.restrictLeft k c h :: splitLeft k c L else splitLeft k c L

private noncomputable def splitRight {m : ℕ} (k : Fin m) (c : ℝ) : List (Box m) → List (Box m)
  | [] => []
  | b :: L =>
    if h : c < b.hi k then b.restrictRight k c h :: splitRight k c L else splitRight k c L

private lemma boxUnion_splitLeft {m : ℕ} (k : Fin m) (c : ℝ) (L : List (Box m)) :
    boxUnion (splitLeft k c L) = boxUnion L ∩ {x | x k < c} := by
  induction L with
  | nil => simp [splitLeft, boxUnion]
  | cons b L' ih =>
    simp only [splitLeft]
    split_ifs with h
    · ext x
      simp only [boxUnion, List.mem_cons, Set.mem_iUnion, exists_prop, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b', rfl | hb', hx⟩
        · rw [b.toSet_restrictLeft k c h] at hx
          exact ⟨⟨b, Or.inl rfl, hx.1⟩, hx.2⟩
        · have hx' : x ∈ boxUnion (splitLeft k c L') :=
            Set.mem_iUnion₂.mpr ⟨b', hb', hx⟩
          rw [ih] at hx'
          rcases Set.mem_iUnion₂.mp hx'.1 with ⟨b'', hb'', hx''⟩
          exact ⟨⟨b'', Or.inr hb'', hx''⟩, hx'.2⟩
      · rintro ⟨⟨b', rfl | hb', hx⟩, hxc⟩
        · refine ⟨b'.restrictLeft k c h, Or.inl rfl, ?_⟩
          rw [b'.toSet_restrictLeft k c h]
          exact ⟨hx, hxc⟩
        · have hx' : x ∈ boxUnion L' ∩ {x | x k < c} :=
            ⟨Set.mem_iUnion₂.mpr ⟨b', hb', hx⟩, hxc⟩
          rw [← ih] at hx'
          rcases Set.mem_iUnion₂.mp hx' with ⟨b'', hb'', hx''⟩
          exact ⟨b'', Or.inr hb'', hx''⟩
    · ext x
      have hsub : b.toSet ∩ {x | x k < c} = ∅ := by
        ext y
        simp only [Box.toSet, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hyc
        linarith [(hy k).1]
      have hunion : boxUnion (b :: L') ∩ {x | x k < c} = boxUnion L' ∩ {x | x k < c} := by
        have h1 : boxUnion (b :: L') = b.toSet ∪ boxUnion L' := by ext y; simp [boxUnion]
        rw [h1, Set.union_inter_distrib_right, hsub, Set.empty_union]
      rw [hunion, ← ih]

private lemma boxUnion_splitRight {m : ℕ} (k : Fin m) (c : ℝ) (L : List (Box m)) :
    boxUnion (splitRight k c L) = boxUnion L ∩ {x | c < x k} := by
  induction L with
  | nil => simp [splitRight, boxUnion]
  | cons b L' ih =>
    simp only [splitRight]
    split_ifs with h
    · ext x
      simp only [boxUnion, List.mem_cons, Set.mem_iUnion, exists_prop, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b', rfl | hb', hx⟩
        · rw [b.toSet_restrictRight k c h] at hx
          exact ⟨⟨b, Or.inl rfl, hx.1⟩, hx.2⟩
        · have hx' : x ∈ boxUnion (splitRight k c L') :=
            Set.mem_iUnion₂.mpr ⟨b', hb', hx⟩
          rw [ih] at hx'
          rcases Set.mem_iUnion₂.mp hx'.1 with ⟨b'', hb'', hx''⟩
          exact ⟨⟨b'', Or.inr hb'', hx''⟩, hx'.2⟩
      · rintro ⟨⟨b', rfl | hb', hx⟩, hxc⟩
        · refine ⟨b'.restrictRight k c h, Or.inl rfl, ?_⟩
          rw [b'.toSet_restrictRight k c h]
          exact ⟨hx, hxc⟩
        · have hx' : x ∈ boxUnion L' ∩ {x | c < x k} :=
            ⟨Set.mem_iUnion₂.mpr ⟨b', hb', hx⟩, hxc⟩
          rw [← ih] at hx'
          rcases Set.mem_iUnion₂.mp hx' with ⟨b'', hb'', hx''⟩
          exact ⟨b'', Or.inr hb'', hx''⟩
    · ext x
      have hsub : b.toSet ∩ {x | c < x k} = ∅ := by
        ext y
        simp only [Box.toSet, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hyc
        linarith [(hy k).2]
      have hunion : boxUnion (b :: L') ∩ {x | c < x k} = boxUnion L' ∩ {x | c < x k} := by
        have h1 : boxUnion (b :: L') = b.toSet ∪ boxUnion L' := by ext y; simp [boxUnion]
        rw [h1, Set.union_inter_distrib_right, hsub, Set.empty_union]
      rw [hunion, ← ih]

private lemma mem_splitLeft_subset {m : ℕ} {k : Fin m} {c : ℝ} {L : List (Box m)}
    {b' : Box m} (hb' : b' ∈ splitLeft k c L) : ∃ b ∈ L, b'.toSet ⊆ b.toSet := by
  induction L with
  | nil => simp [splitLeft] at hb'
  | cons b L' ih =>
    simp only [splitLeft] at hb'
    split_ifs at hb' with h
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · refine ⟨b, List.mem_cons_self, ?_⟩
        rw [b.toSet_restrictLeft k c h]
        exact Set.inter_subset_left
      · rcases ih hb'' with ⟨b₀, hb₀, hsub⟩
        exact ⟨b₀, List.mem_cons_of_mem b hb₀, hsub⟩
    · rcases ih hb' with ⟨b₀, hb₀, hsub⟩
      exact ⟨b₀, List.mem_cons_of_mem b hb₀, hsub⟩

private lemma mem_splitRight_subset {m : ℕ} {k : Fin m} {c : ℝ} {L : List (Box m)}
    {b' : Box m} (hb' : b' ∈ splitRight k c L) : ∃ b ∈ L, b'.toSet ⊆ b.toSet := by
  induction L with
  | nil => simp [splitRight] at hb'
  | cons b L' ih =>
    simp only [splitRight] at hb'
    split_ifs at hb' with h
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · refine ⟨b, List.mem_cons_self, ?_⟩
        rw [b.toSet_restrictRight k c h]
        exact Set.inter_subset_left
      · rcases ih hb'' with ⟨b₀, hb₀, hsub⟩
        exact ⟨b₀, List.mem_cons_of_mem b hb₀, hsub⟩
    · rcases ih hb' with ⟨b₀, hb₀, hsub⟩
      exact ⟨b₀, List.mem_cons_of_mem b hb₀, hsub⟩

private lemma boxDisjoint_splitLeft {m : ℕ} (k : Fin m) (c : ℝ) {L : List (Box m)}
    (hL : boxDisjoint L) : boxDisjoint (splitLeft k c L) := by
  induction L with
  | nil => simp [splitLeft, boxDisjoint]
  | cons b L' ih =>
    rw [boxDisjoint, List.pairwise_cons] at hL
    simp only [splitLeft]
    split_ifs with h
    · rw [boxDisjoint, List.pairwise_cons]
      refine ⟨fun b' hb' => ?_, ih hL.2⟩
      rcases mem_splitLeft_subset hb' with ⟨b₀, hb₀, hsub⟩
      refine Disjoint.mono ?_ hsub (hL.1 b₀ hb₀)
      rw [b.toSet_restrictLeft k c h]
      exact Set.inter_subset_left
    · exact ih hL.2

private lemma boxDisjoint_splitRight {m : ℕ} (k : Fin m) (c : ℝ) {L : List (Box m)}
    (hL : boxDisjoint L) : boxDisjoint (splitRight k c L) := by
  induction L with
  | nil => simp [splitRight, boxDisjoint]
  | cons b L' ih =>
    rw [boxDisjoint, List.pairwise_cons] at hL
    simp only [splitRight]
    split_ifs with h
    · rw [boxDisjoint, List.pairwise_cons]
      refine ⟨fun b' hb' => ?_, ih hL.2⟩
      rcases mem_splitRight_subset hb' with ⟨b₀, hb₀, hsub⟩
      refine Disjoint.mono ?_ hsub (hL.1 b₀ hb₀)
      rw [b.toSet_restrictRight k c h]
      exact Set.inter_subset_left
    · exact ih hL.2

private lemma length_splitLeft_le {m : ℕ} (k : Fin m) (c : ℝ) (L : List (Box m)) :
    (splitLeft k c L).length ≤ L.length := by
  induction L with
  | nil => simp [splitLeft]
  | cons b L' ih =>
    simp only [splitLeft]
    split_ifs <;> simp <;> omega

private lemma length_splitRight_le {m : ℕ} (k : Fin m) (c : ℝ) (L : List (Box m)) :
    (splitRight k c L).length ≤ L.length := by
  induction L with
  | nil => simp [splitRight]
  | cons b L' ih =>
    simp only [splitRight]
    split_ifs <;> simp <;> omega

private lemma length_splitLeft_lt {m : ℕ} (k : Fin m) (c : ℝ) {L : List (Box m)}
    (h : ∃ b ∈ L, c ≤ b.lo k) : (splitLeft k c L).length < L.length := by
  induction L with
  | nil => rcases h with ⟨_, hb, _⟩; simp at hb
  | cons b L' ih =>
    rcases h with ⟨b₀, hb₀, hlo⟩
    simp only [splitLeft]
    rcases List.mem_cons.mp hb₀ with rfl | hb'
    · have hnot : ¬ b₀.lo k < c := not_lt.mpr hlo
      rw [dif_neg hnot]
      have := length_splitLeft_le k c L'
      simp only [List.length_cons]
      omega
    · split_ifs
      · simp only [List.length_cons]
        have := ih ⟨b₀, hb', hlo⟩
        omega
      · simp only [List.length_cons]
        have := length_splitLeft_le k c L'
        omega

private lemma length_splitRight_lt {m : ℕ} (k : Fin m) (c : ℝ) {L : List (Box m)}
    (h : ∃ b ∈ L, b.hi k ≤ c) : (splitRight k c L).length < L.length := by
  induction L with
  | nil => rcases h with ⟨_, hb, _⟩; simp at hb
  | cons b L' ih =>
    rcases h with ⟨b₀, hb₀, hhi⟩
    simp only [splitRight]
    rcases List.mem_cons.mp hb₀ with rfl | hb'
    · have hnot : ¬ c < b₀.hi k := not_lt.mpr hhi
      rw [dif_neg hnot]
      have := length_splitRight_le k c L'
      simp only [List.length_cons]
      omega
    · split_ifs
      · simp only [List.length_cons]
        have := ih ⟨b₀, hb', hhi⟩
        omega
      · simp only [List.length_cons]
        have := length_splitRight_le k c L'
        omega

private lemma splitLeft_ne_nil {m : ℕ} (k : Fin m) (c : ℝ) {L : List (Box m)}
    (h : ∃ b ∈ L, b.lo k < c) : splitLeft k c L ≠ [] := by
  induction L with
  | nil => rcases h with ⟨_, hb, _⟩; simp at hb
  | cons b L' ih =>
    rcases h with ⟨b₀, hb₀, hlo⟩
    simp only [splitLeft]
    rcases List.mem_cons.mp hb₀ with rfl | hb'
    · rw [dif_pos hlo]
      simp
    · split_ifs
      · simp
      · exact ih ⟨b₀, hb', hlo⟩

private lemma splitRight_ne_nil {m : ℕ} (k : Fin m) (c : ℝ) {L : List (Box m)}
    (h : ∃ b ∈ L, c < b.hi k) : splitRight k c L ≠ [] := by
  induction L with
  | nil => rcases h with ⟨_, hb, _⟩; simp at hb
  | cons b L' ih =>
    rcases h with ⟨b₀, hb₀, hhi⟩
    simp only [splitRight]
    rcases List.mem_cons.mp hb₀ with rfl | hb'
    · rw [dif_pos hhi]
      simp
    · split_ifs
      · simp
      · exact ih ⟨b₀, hb', hhi⟩

private lemma boxVol_splitLeft_eq_sum {m : ℕ} (k : Fin m) (c : ℝ) (L : List (Box m)) :
    boxVol (splitLeft k c L) =
      (L.map fun b => max 0 (min (b.hi k) c - b.lo k) *
        ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i)).sum := by
  induction L with
  | nil => simp [splitLeft, boxVol]
  | cons b L' ih =>
    simp only [splitLeft, List.map_cons, List.sum_cons]
    split_ifs with h
    · simp only [boxVol, List.map_cons, List.sum_cons] at ih ⊢
      rw [b.vol_restrictLeft k c h, ih]
      have hpos : 0 ≤ min (b.hi k) c - b.lo k := sub_nonneg.mpr (le_min (b.lt k).le h.le)
      rw [max_eq_right hpos]
    · rw [ih]
      have hle : min (b.hi k) c - b.lo k ≤ 0 := by
        have : min (b.hi k) c ≤ c := min_le_right _ _
        linarith [not_lt.mp h]
      rw [max_eq_left hle, zero_mul, zero_add]

private lemma continuous_boxVol_splitLeft {m : ℕ} (k : Fin m) (L : List (Box m)) :
    Continuous fun c : ℝ => boxVol (splitLeft k c L) := by
  have hcont : ∀ Ls : List (Box m), Continuous fun c : ℝ =>
      (Ls.map fun b => max 0 (min (b.hi k) c - b.lo k) *
        ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i)).sum := by
    intro Ls
    induction Ls with
    | nil => simp [continuous_const]
    | cons b L' ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Continuous.add ?_ ih
      fun_prop
  have heq : (fun c : ℝ => boxVol (splitLeft k c L)) =
      fun c : ℝ => (L.map fun b => max 0 (min (b.hi k) c - b.lo k) *
        ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i)).sum :=
    funext fun c => boxVol_splitLeft_eq_sum k c L
  rw [heq]
  exact hcont L

private lemma boxVol_splitLeft_add_splitRight {m : ℕ} (k : Fin m) (c : ℝ) (L : List (Box m)) :
    boxVol (splitLeft k c L) + boxVol (splitRight k c L) = boxVol L := by
  induction L with
  | nil => simp [splitLeft, splitRight, boxVol]
  | cons b L' ih =>
    have hbvol : b.vol = (b.hi k - b.lo k) * ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i) := by
      unfold Box.vol
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [splitLeft, splitRight]
    by_cases h1 : b.lo k < c <;> by_cases h2 : c < b.hi k
    · rw [dif_pos h1, dif_pos h2]
      simp only [boxVol, List.map_cons, List.sum_cons] at ih ⊢
      rw [b.vol_restrictLeft k c h1, b.vol_restrictRight k c h2, hbvol,
        min_eq_right h2.le, max_eq_right h1.le]
      linarith
    · rw [dif_pos h1, dif_neg h2]
      simp only [boxVol, List.map_cons, List.sum_cons] at ih ⊢
      rw [b.vol_restrictLeft k c h1, hbvol, min_eq_left (not_lt.mp h2)]
      linarith
    · rw [dif_neg h1, dif_pos h2]
      simp only [boxVol, List.map_cons, List.sum_cons] at ih ⊢
      rw [b.vol_restrictRight k c h2, hbvol, max_eq_left (not_lt.mp h1)]
      linarith
    · exfalso
      linarith [b.lt k, not_lt.mp h1, not_lt.mp h2]

private lemma exists_separating_coord {m : ℕ} {b₁ b₂ : Box m}
    (hdisj : Disjoint b₁.toSet b₂.toSet) :
    ∃ k : Fin m, b₁.hi k ≤ b₂.lo k ∨ b₂.hi k ≤ b₁.lo k := by
  by_contra h
  push Not at h
  let x : Fin m → ℝ := fun i => (max (b₁.lo i) (b₂.lo i) + min (b₁.hi i) (b₂.hi i)) / 2
  have hx1 : x ∈ b₁.toSet := by
    intro i _
    have hlt : max (b₁.lo i) (b₂.lo i) < min (b₁.hi i) (b₂.hi i) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨b₁.lt i, (h i).2⟩, ⟨(h i).1, b₂.lt i⟩⟩
    dsimp only [x]
    exact ⟨by linarith [le_max_left (b₁.lo i) (b₂.lo i)],
      by linarith [min_le_left (b₁.hi i) (b₂.hi i)]⟩
  have hx2 : x ∈ b₂.toSet := by
    intro i _
    have hlt : max (b₁.lo i) (b₂.lo i) < min (b₁.hi i) (b₂.hi i) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨b₁.lt i, (h i).2⟩, ⟨(h i).1, b₂.lt i⟩⟩
    dsimp only [x]
    exact ⟨by linarith [le_max_right (b₁.lo i) (b₂.lo i)],
      by linarith [min_le_right (b₁.hi i) (b₂.hi i)]⟩
  exact Set.disjoint_left.mp hdisj hx1 hx2

private lemma exists_split_of_two_boxes {m : ℕ} {L : List (Box m)}
    (hdisj : boxDisjoint L) (hlen : 2 ≤ L.length) :
    ∃ (k : Fin m) (c : ℝ),
      splitLeft k c L ≠ [] ∧ splitRight k c L ≠ [] ∧
      (splitLeft k c L).length < L.length ∧ (splitRight k c L).length < L.length := by
  match L with
  | b₁ :: b₂ :: rest =>
    rw [boxDisjoint, List.pairwise_cons] at hdisj
    have hd12 : Disjoint b₁.toSet b₂.toSet := hdisj.1 b₂ List.mem_cons_self
    obtain ⟨k, hsep⟩ := exists_separating_coord hd12
    rcases hsep with h12 | h21
    · refine ⟨k, b₁.hi k,
        splitLeft_ne_nil k (b₁.hi k) ⟨b₁, List.mem_cons_self, b₁.lt k⟩,
        splitRight_ne_nil k (b₁.hi k) ⟨b₂, List.mem_cons_of_mem b₁ List.mem_cons_self,
          lt_of_le_of_lt h12 (b₂.lt k)⟩,
        length_splitLeft_lt k (b₁.hi k) ⟨b₂, List.mem_cons_of_mem b₁ List.mem_cons_self, h12⟩,
        length_splitRight_lt k (b₁.hi k) ⟨b₁, List.mem_cons_self, le_rfl⟩⟩
    · refine ⟨k, b₂.hi k,
        splitLeft_ne_nil k (b₂.hi k) ⟨b₂, List.mem_cons_of_mem b₁ List.mem_cons_self, b₂.lt k⟩,
        splitRight_ne_nil k (b₂.hi k) ⟨b₁, List.mem_cons_self, lt_of_le_of_lt h21 (b₁.lt k)⟩,
        length_splitLeft_lt k (b₂.hi k) ⟨b₁, List.mem_cons_self, h21⟩,
        length_splitRight_lt k (b₂.hi k) ⟨b₂, List.mem_cons_of_mem b₁ List.mem_cons_self, le_rfl⟩⟩

private lemma exists_balanced_split {m : ℕ} (k : Fin m) {M : List (Box m)}
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < boxVol M) :
    ∃ s : ℝ, boxVol (splitLeft k s M) = θ := by
  have hMne : M ≠ [] := by
    rintro rfl
    simp [boxVol] at hθ1
    linarith
  have hlo_all : ∀ Ls : List (Box m), ∃ lo : ℝ, ∀ b ∈ Ls, lo ≤ b.lo k := by
    intro Ls
    induction Ls with
    | nil => exact ⟨0, by simp⟩
    | cons b M' ih =>
      rcases ih with ⟨lo', hlo'⟩
      refine ⟨min (b.lo k) lo', fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb''
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hlo' b' hb'')
  have hhi_all : ∀ Ls : List (Box m), ∃ hi : ℝ, ∀ b ∈ Ls, b.hi k ≤ hi := by
    intro Ls
    induction Ls with
    | nil => exact ⟨0, by simp⟩
    | cons b M' ih =>
      rcases ih with ⟨hi', hhi'⟩
      refine ⟨max (b.hi k) hi', fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb''
      · exact le_max_left _ _
      · exact (hhi' b' hb'').trans (le_max_right _ _)
  rcases hlo_all M with ⟨lo, hlo⟩
  rcases hhi_all M with ⟨hi, hhi⟩
  have hlohi : lo ≤ hi := by
    cases M with
    | nil => exact absurd rfl hMne
    | cons b M' =>
      exact (hlo b List.mem_cons_self).trans ((b.lt k).le.trans (hhi b List.mem_cons_self))
  have hval_lo : boxVol (splitLeft k lo M) = 0 := by
    rw [boxVol_splitLeft_eq_sum]
    have hall : ∀ b ∈ M, max 0 (min (b.hi k) lo - b.lo k) *
        ∏ i ∈ Finset.univ.erase k, (b.hi i - b.lo i) = 0 := by
      intro b hb
      have : min (b.hi k) lo - b.lo k ≤ 0 := by linarith [min_le_right (b.hi k) lo, hlo b hb]
      rw [max_eq_left this, zero_mul]
    exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hall b hb
  have hval_hi : boxVol (splitLeft k hi M) = boxVol M := by
    have hr0 : boxVol (splitRight k hi M) = 0 := by
      have hnil_all : ∀ Ls : List (Box m), (∀ b ∈ Ls, b.hi k ≤ hi) → splitRight k hi Ls = [] := by
        intro Ls
        induction Ls with
        | nil => intro _; rfl
        | cons b M' ih =>
          intro hhi'
          simp only [splitRight]
          have hnot : ¬ hi < b.hi k := not_lt.mpr (hhi' b List.mem_cons_self)
          rw [dif_neg hnot]
          exact ih (fun b' hb' => hhi' b' (List.mem_cons_of_mem b hb'))
      rw [hnil_all M hhi]; simp [boxVol]
    linarith [boxVol_splitLeft_add_splitRight k hi M]
  have hmem : θ ∈ Set.Icc (boxVol (splitLeft k lo M)) (boxVol (splitLeft k hi M)) := by
    rw [hval_lo, hval_hi]
    exact ⟨hθ0.le, hθ1.le⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hlohi (continuous_boxVol_splitLeft k M).continuousOn hmem
  exact ⟨s, hs⟩

private lemma brunn_minkowski_boxes {m : ℕ} (hm : 0 < m) :
    ∀ n : ℕ, ∀ (L M : List (Box m)),
      L.length + M.length ≤ n → L ≠ [] → M ≠ [] →
      boxDisjoint L → boxDisjoint M →
      ENNReal.ofReal ((boxVol L ^ (1 / (m : ℝ)) + boxVol M ^ (1 / (m : ℝ))) ^ m) ≤
        volume (boxUnion L + boxUnion M) := by
  intro n
  induction n with
  | zero =>
    intro L M hlen hL
    cases L with
    | nil => exact absurd rfl hL
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L M hlen hLne hMne hLdisj hMdisj
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hL2 : 2 ≤ L.length
    · obtain ⟨k, c, hL1ne, hL2ne, hL1lt, hL2lt⟩ := exists_split_of_two_boxes hLdisj hL2
      set L₁ := splitLeft k c L
      set L₂ := splitRight k c L
      have hA_pos : 0 < boxVol L := boxVol_pos hLne
      have hA1_pos : 0 < boxVol L₁ := boxVol_pos hL1ne
      have hA2_pos : 0 < boxVol L₂ := boxVol_pos hL2ne
      have hAsum : boxVol L₁ + boxVol L₂ = boxVol L := boxVol_splitLeft_add_splitRight k c L
      have hB_pos : 0 < boxVol M := boxVol_pos hMne
      set t : ℝ := boxVol L₁ / boxVol L
      have ht0 : 0 < t := div_pos hA1_pos hA_pos
      have ht1 : t < 1 := (div_lt_one hA_pos).mpr (by linarith)
      obtain ⟨s, hs⟩ := exists_balanced_split k (mul_pos ht0 hB_pos) (by nlinarith)
      set M₁ := splitLeft k s M
      set M₂ := splitRight k s M
      have hB1_eq : boxVol M₁ = t * boxVol M := hs
      have hBsum : boxVol M₁ + boxVol M₂ = boxVol M := boxVol_splitLeft_add_splitRight k s M
      have hB2_eq : boxVol M₂ = (1 - t) * boxVol M := by linarith
      have hA1_eq : boxVol L₁ = t * boxVol L := by
        simp only [t]; exact (div_mul_cancel₀ _ hA_pos.ne').symm
      have hA2_eq : boxVol L₂ = (1 - t) * boxVol L := by linarith
      have hM1ne : M₁ ≠ [] := by
        intro hnil
        have : boxVol M₁ = 0 := by rw [hnil]; simp [boxVol]
        linarith [mul_pos ht0 hB_pos]
      have hM2ne : M₂ ≠ [] := by
        intro hnil
        have : boxVol M₂ = 0 := by rw [hnil]; simp [boxVol]
        have : 0 < (1 - t) * boxVol M := mul_pos (by linarith) hB_pos
        linarith
      have h1_len : L₁.length + M₁.length ≤ n := by
        have hM1le : M₁.length ≤ M.length := length_splitLeft_le k s M
        omega
      have h2_len : L₂.length + M₂.length ≤ n := by
        have hM2le : M₂.length ≤ M.length := length_splitRight_le k s M
        omega
      have hih1 := ih L₁ M₁ h1_len hL1ne hM1ne (boxDisjoint_splitLeft k c hLdisj)
        (boxDisjoint_splitLeft k s hMdisj)
      have hih2 := ih L₂ M₂ h2_len hL2ne hM2ne (boxDisjoint_splitRight k c hLdisj)
        (boxDisjoint_splitRight k s hMdisj)
      have hsub1 : boxUnion L₁ + boxUnion M₁ ⊆ boxUnion L + boxUnion M := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [boxUnion_splitLeft] at hx hy
        exact ⟨x, hx.1, y, hy.1, rfl⟩
      have hsub2 : boxUnion L₂ + boxUnion M₂ ⊆ boxUnion L + boxUnion M := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [boxUnion_splitRight] at hx hy
        exact ⟨x, hx.1, y, hy.1, rfl⟩
      have hdisj12 : Disjoint (boxUnion L₁ + boxUnion M₁) (boxUnion L₂ + boxUnion M₂) := by
        rw [Set.disjoint_left]
        rintro z ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, hzeq⟩
        rw [boxUnion_splitLeft] at hx₁ hy₁
        rw [boxUnion_splitRight] at hx₂ hy₂
        have hlt : (x₁ + y₁) k < c + s := add_lt_add hx₁.2 hy₁.2
        have hgt : c + s < (x₂ + y₂) k := add_lt_add hx₂.2 hy₂.2
        have hk : (x₂ + y₂) k = (x₁ + y₁) k := congrFun hzeq k
        linarith
      set R : ℝ := (boxVol L ^ (1 / (m : ℝ)) + boxVol M ^ (1 / (m : ℝ))) ^ m
      have hR_nn : 0 ≤ R := by positivity
      have hscale1 : (boxVol L₁ ^ (1 / (m : ℝ)) + boxVol M₁ ^ (1 / (m : ℝ))) ^ m = t * R := by
        rw [hA1_eq, hB1_eq, Real.mul_rpow ht0.le hA_pos.le, Real.mul_rpow ht0.le hB_pos.le,
          ← mul_add, mul_pow, ← Real.rpow_natCast (t ^ (1 / (m : ℝ))) m,
          ← Real.rpow_mul ht0.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hscale2 : (boxVol L₂ ^ (1 / (m : ℝ)) + boxVol M₂ ^ (1 / (m : ℝ))) ^ m = (1 - t) * R := by
        have h1t : 0 ≤ 1 - t := by linarith
        rw [hA2_eq, hB2_eq, Real.mul_rpow h1t hA_pos.le, Real.mul_rpow h1t hB_pos.le,
          ← mul_add, mul_pow, ← Real.rpow_natCast ((1 - t) ^ (1 / (m : ℝ))) m,
          ← Real.rpow_mul h1t, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      rw [hscale1] at hih1
      rw [hscale2] at hih2
      calc
        ENNReal.ofReal R = ENNReal.ofReal (t * R + (1 - t) * R) := by congr 1; ring
        _ = ENNReal.ofReal (t * R) + ENNReal.ofReal ((1 - t) * R) :=
          ENNReal.ofReal_add (mul_nonneg ht0.le hR_nn) (mul_nonneg (by linarith) hR_nn)
        _ ≤ volume (boxUnion L₁ + boxUnion M₁) + volume (boxUnion L₂ + boxUnion M₂) :=
          add_le_add hih1 hih2
        _ = volume ((boxUnion L₁ + boxUnion M₁) ∪ (boxUnion L₂ + boxUnion M₂)) :=
          (measure_union hdisj12 (isOpen_boxUnion_add L₂ M₂).measurableSet).symm
        _ ≤ volume (boxUnion L + boxUnion M) := measure_mono (Set.union_subset hsub1 hsub2)
    · by_cases hM2 : 2 ≤ M.length
      · have hcomm : boxUnion L + boxUnion M = boxUnion M + boxUnion L := add_comm _ _
        rw [hcomm, add_comm (boxVol L ^ (1 / (m : ℝ)))]
        -- Symmetric case: split M instead of L
        obtain ⟨k, c, hM1ne, hM2ne, hM1lt, hM2lt⟩ := exists_split_of_two_boxes hMdisj hM2
        set M₁ := splitLeft k c M
        set M₂ := splitRight k c M
        have hB_pos : 0 < boxVol M := boxVol_pos hMne
        have hB1_pos : 0 < boxVol M₁ := boxVol_pos hM1ne
        have hB2_pos : 0 < boxVol M₂ := boxVol_pos hM2ne
        have hBsum : boxVol M₁ + boxVol M₂ = boxVol M := boxVol_splitLeft_add_splitRight k c M
        have hA_pos : 0 < boxVol L := boxVol_pos hLne
        set t : ℝ := boxVol M₁ / boxVol M
        have ht0 : 0 < t := div_pos hB1_pos hB_pos
        have ht1 : t < 1 := (div_lt_one hB_pos).mpr (by linarith)
        obtain ⟨s, hs⟩ := exists_balanced_split k (mul_pos ht0 hA_pos) (by nlinarith)
        set L₁ := splitLeft k s L
        set L₂ := splitRight k s L
        have hA1_eq : boxVol L₁ = t * boxVol L := hs
        have hAsum : boxVol L₁ + boxVol L₂ = boxVol L := boxVol_splitLeft_add_splitRight k s L
        have hA2_eq : boxVol L₂ = (1 - t) * boxVol L := by linarith
        have hB1_eq : boxVol M₁ = t * boxVol M := by
          simp only [t]; exact (div_mul_cancel₀ _ hB_pos.ne').symm
        have hB2_eq : boxVol M₂ = (1 - t) * boxVol M := by linarith
        have hL1ne : L₁ ≠ [] := by
          intro hnil
          have : boxVol L₁ = 0 := by rw [hnil]; simp [boxVol]
          linarith [mul_pos ht0 hA_pos]
        have hL2ne : L₂ ≠ [] := by
          intro hnil
          have : boxVol L₂ = 0 := by rw [hnil]; simp [boxVol]
          have : 0 < (1 - t) * boxVol L := mul_pos (by linarith) hA_pos
          linarith
        have h1_len : M₁.length + L₁.length ≤ n := by
          have hL1le : L₁.length ≤ L.length := length_splitLeft_le k s L
          omega
        have h2_len : M₂.length + L₂.length ≤ n := by
          have hL2le : L₂.length ≤ L.length := length_splitRight_le k s L
          omega
        have hih1 := ih M₁ L₁ h1_len hM1ne hL1ne (boxDisjoint_splitLeft k c hMdisj)
          (boxDisjoint_splitLeft k s hLdisj)
        have hih2 := ih M₂ L₂ h2_len hM2ne hL2ne (boxDisjoint_splitRight k c hMdisj)
          (boxDisjoint_splitRight k s hLdisj)
        have hsub1 : boxUnion M₁ + boxUnion L₁ ⊆ boxUnion M + boxUnion L := by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [boxUnion_splitLeft] at hx hy
          exact ⟨x, hx.1, y, hy.1, rfl⟩
        have hsub2 : boxUnion M₂ + boxUnion L₂ ⊆ boxUnion M + boxUnion L := by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [boxUnion_splitRight] at hx hy
          exact ⟨x, hx.1, y, hy.1, rfl⟩
        have hdisj12 : Disjoint (boxUnion M₁ + boxUnion L₁) (boxUnion M₂ + boxUnion L₂) := by
          rw [Set.disjoint_left]
          rintro z ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, hzeq⟩
          rw [boxUnion_splitLeft] at hx₁ hy₁
          rw [boxUnion_splitRight] at hx₂ hy₂
          have hlt : (x₁ + y₁) k < c + s := add_lt_add hx₁.2 hy₁.2
          have hgt : c + s < (x₂ + y₂) k := add_lt_add hx₂.2 hy₂.2
          have hk : (x₂ + y₂) k = (x₁ + y₁) k := congrFun hzeq k
          linarith
        set R : ℝ := (boxVol M ^ (1 / (m : ℝ)) + boxVol L ^ (1 / (m : ℝ))) ^ m
        have hR_nn : 0 ≤ R := by positivity
        have hscale1 : (boxVol M₁ ^ (1 / (m : ℝ)) + boxVol L₁ ^ (1 / (m : ℝ))) ^ m = t * R := by
          rw [hB1_eq, hA1_eq, Real.mul_rpow ht0.le hB_pos.le, Real.mul_rpow ht0.le hA_pos.le,
            ← mul_add, mul_pow, ← Real.rpow_natCast (t ^ (1 / (m : ℝ))) m,
            ← Real.rpow_mul ht0.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        have hscale2 : (boxVol M₂ ^ (1 / (m : ℝ)) + boxVol L₂ ^ (1 / (m : ℝ))) ^ m = (1 - t) * R := by
          have h1t : 0 ≤ 1 - t := by linarith
          rw [hB2_eq, hA2_eq, Real.mul_rpow h1t hB_pos.le, Real.mul_rpow h1t hA_pos.le,
            ← mul_add, mul_pow, ← Real.rpow_natCast ((1 - t) ^ (1 / (m : ℝ))) m,
            ← Real.rpow_mul h1t, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        rw [hscale1] at hih1
        rw [hscale2] at hih2
        calc
          ENNReal.ofReal R = ENNReal.ofReal (t * R + (1 - t) * R) := by congr 1; ring
          _ = ENNReal.ofReal (t * R) + ENNReal.ofReal ((1 - t) * R) :=
            ENNReal.ofReal_add (mul_nonneg ht0.le hR_nn) (mul_nonneg (by linarith) hR_nn)
          _ ≤ volume (boxUnion M₁ + boxUnion L₁) + volume (boxUnion M₂ + boxUnion L₂) :=
            add_le_add hih1 hih2
          _ = volume ((boxUnion M₁ + boxUnion L₁) ∪ (boxUnion M₂ + boxUnion L₂)) :=
            (measure_union hdisj12 (isOpen_boxUnion_add M₂ L₂).measurableSet).symm
          _ ≤ volume (boxUnion M + boxUnion L) := measure_mono (Set.union_subset hsub1 hsub2)
      · match L, M with
        | [b₁], [b₂] =>
          have hu1 : boxUnion [b₁] = b₁.toSet := by ext x; simp [boxUnion]
          have hu2 : boxUnion [b₂] = b₂.toSet := by ext x; simp [boxUnion]
          have hv1 : boxVol [b₁] = b₁.vol := by simp [boxVol]
          have hv2 : boxVol [b₂] = b₂.vol := by simp [boxVol]
          rw [hu1, hu2, hv1, hv2, Box.toSet_add, Box.volume_toSet]
          apply ENNReal.ofReal_le_ofReal
          have hbm := Box.brunn_minkowski_single hm b₁ b₂
          have hpow : ((b₁.vol) ^ (1 / (m : ℝ)) + (b₂.vol) ^ (1 / (m : ℝ))) ^ m ≤
              ((b₁.add b₂).vol ^ (1 / (m : ℝ))) ^ m :=
            pow_le_pow_left₀
              (add_nonneg (Real.rpow_nonneg b₁.vol_pos.le _) (Real.rpow_nonneg b₂.vol_pos.le _))
              hbm m
          have hsimp : ((b₁.add b₂).vol ^ (1 / (m : ℝ))) ^ m = (b₁.add b₂).vol := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (b₁.add b₂).vol_pos.le,
              one_div_mul_cancel hm_pos.ne', Real.rpow_one]
          rwa [hsimp] at hpow
        | [], _ => exact absurd rfl hLne
        | _, [] => exact absurd rfl hMne
        | _ :: _ :: _, _ => simp at hL2
        | _, _ :: _ :: _ => simp at hM2

private noncomputable def dyadicBox {m : ℕ} (j : ℕ) (k : Fin m → ℤ) : Box m where
  lo := fun i => (k i : ℝ) / (2 : ℝ) ^ j
  hi := fun i => ((k i : ℝ) + 1) / (2 : ℝ) ^ j
  lt := fun i => by
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith

private def dyadicClosed {m : ℕ} (j : ℕ) (k : Fin m → ℤ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Icc ((k i : ℝ) / (2 : ℝ) ^ j) (((k i : ℝ) + 1) / (2 : ℝ) ^ j)

private lemma volume_dyadicClosed {m : ℕ} (j : ℕ) (k : Fin m → ℤ) :
    volume (dyadicClosed j k) = volume (dyadicBox j k).toSet := by
  unfold dyadicClosed Box.toSet dyadicBox
  rw [MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Real.volume_Ioo]

private lemma brunn_minkowski_compact {m : ℕ} (hm : 0 < m) {K L : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) (hKne : K.Nonempty) (hLne : L.Nonempty) :
    (volume K).toReal ^ (1 / (m : ℝ)) + (volume L).toReal ^ (1 / (m : ℝ)) ≤
      (volume (K + L)).toReal ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hL_fin : volume L ≠ ⊤ := hL.measure_lt_top.ne
  have hKL_comp : IsCompact (K + L) := hK.add hL
  -- Obtain coordinate bounds for K and L
  obtain ⟨RK, hRK⟩ : ∃ R : ℕ, ∀ x ∈ K, ∀ i : Fin m, |x i| ≤ (R : ℝ) := by
    obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : Fin m → ℝ)
    refine ⟨Nat.ceil (max C 0), fun x hx i => ?_⟩
    have h1 : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact h2.trans (h1.trans ((le_max_left C 0).trans (Nat.le_ceil _)))
  obtain ⟨RL, hRL⟩ : ∃ R : ℕ, ∀ x ∈ L, ∀ i : Fin m, |x i| ≤ (R : ℝ) := by
    obtain ⟨C, hC⟩ := hL.isBounded.subset_closedBall (0 : Fin m → ℝ)
    refine ⟨Nat.ceil (max C 0), fun x hx i => ?_⟩
    have h1 : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact h2.trans (h1.trans ((le_max_left C 0).trans (Nat.le_ceil _)))
  let cube : ℝ → Set (Fin m → ℝ) := fun δ => Set.univ.pi fun _ => Set.Icc (-δ) δ
  let thick : ℕ → Set (Fin m → ℝ) := fun j => (K + L) + cube (2 / (2 : ℝ) ^ j)
  have hthick_comp : ∀ j, IsCompact (thick j) := fun j =>
    hKL_comp.add (isCompact_univ_pi fun _ => isCompact_Icc)
  have hthick_anti : Antitone thick := by
    intro j₁ j₂ hj
    refine Set.add_subset_add_left fun x hx i _ => ?_
    have hpow : (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) hj
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ j₂ ≤ 2 / (2 : ℝ) ^ j₁ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    have hxi := hx i (Set.mem_univ i)
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hthick_inter : (⋂ j : ℕ, thick j) = K + L := by
    ext z
    constructor
    · intro hz
      have hseq : ∀ j : ℕ, ∃ w ∈ K + L, ∀ i : Fin m, |z i - w i| ≤ 2 / (2 : ℝ) ^ j := by
        intro j
        rcases Set.mem_iInter.mp hz j with ⟨w, hw, u, hu, hwu⟩
        refine ⟨w, hw, fun i => ?_⟩
        have hdiff : z i - w i = u i := by
          have := congrFun hwu i
          simp only [Pi.add_apply] at this
          linarith
        rw [hdiff]
        exact abs_le.mpr (hu i (Set.mem_univ i))
      choose w hw hdist using hseq
      have htend : Filter.Tendsto w Filter.atTop (nhds z) := by
        rw [tendsto_pi_nhds]
        intro i
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith)
          (show ((1 : ℝ) / 2) < 1 by norm_num)
        refine ⟨N, fun j hj => ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
        have h1 : 2 / (2 : ℝ) ^ j ≤ 2 / (2 : ℝ) ^ N :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
        have h2 : (2 : ℝ) / (2 : ℝ) ^ N = 2 * ((1 : ℝ) / 2) ^ N := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        linarith [hdist j i, h1, h2, hN]
      exact hKL_comp.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hw)
    · intro hz
      refine Set.mem_iInter.mpr fun j => ⟨z, hz, 0, ?_, add_zero z⟩
      intro i _
      have hpos : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ j := by positivity
      simp only [Pi.zero_apply, Set.mem_Icc]
      exact ⟨by linarith, hpos⟩
  have hbound : ∀ j : ℕ,
      ENNReal.ofReal (((volume K).toReal ^ (1 / (m : ℝ)) + (volume L).toReal ^ (1 / (m : ℝ))) ^ m) ≤
        volume (thick j) := by
    intro j
    classical
    let step : ℝ := (2 : ℝ) ^ j
    have hstep : 0 < step := by positivity
    let MK : ℤ := (2 ^ j : ℕ) * RK + 2
    let ML : ℤ := (2 ^ j : ℕ) * RL + 2
    let gridK : Finset (Fin m → ℤ) :=
      (Fintype.piFinset fun _ : Fin m => Finset.Icc (-MK) MK).filter
        fun k => (K ∩ dyadicClosed j k).Nonempty
    let gridL : Finset (Fin m → ℤ) :=
      (Fintype.piFinset fun _ : Fin m => Finset.Icc (-ML) ML).filter
        fun k => (L ∩ dyadicClosed j k).Nonempty
    have hcovK : K ⊆ ⋃ k ∈ gridK, dyadicClosed j k := by
      intro x hx
      let k : Fin m → ℤ := fun i => ⌊x i * step⌋
      have hxk : x ∈ dyadicClosed j k := by
        intro i _
        have h1 : (k i : ℝ) ≤ x i * step := Int.floor_le _
        have h2 : x i * step < (k i : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨(div_le_iff₀ hstep).mpr h1, (le_div_iff₀ hstep).mpr h2.le⟩
      have hk_mem : k ∈ gridK := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => Finset.mem_Icc.mpr ?_, ⟨x, hx, hxk⟩⟩
        have habs := abs_le.mp (hRK x hx i)
        have h1 : (-MK : ℝ) ≤ (k i : ℝ) := by
          have hfloor : x i * step - 1 < (k i : ℝ) := Int.sub_one_lt_floor _
          have hcast : (MK : ℝ) = step * (RK : ℝ) + 2 := by
            simp only [MK, step]
            push_cast
            ring
          nlinarith [habs.1]
        have h2 : (k i : ℝ) ≤ (MK : ℝ) := by
          have hfloor : (k i : ℝ) ≤ x i * step := Int.floor_le _
          have hcast : (MK : ℝ) = step * (RK : ℝ) + 2 := by
            simp only [MK, step]
            push_cast
            ring
          nlinarith [habs.2]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact Set.mem_iUnion₂.mpr ⟨k, hk_mem, hxk⟩
    have hcovL : L ⊆ ⋃ k ∈ gridL, dyadicClosed j k := by
      intro x hx
      let k : Fin m → ℤ := fun i => ⌊x i * step⌋
      have hxk : x ∈ dyadicClosed j k := by
        intro i _
        have h1 : (k i : ℝ) ≤ x i * step := Int.floor_le _
        have h2 : x i * step < (k i : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨(div_le_iff₀ hstep).mpr h1, (le_div_iff₀ hstep).mpr h2.le⟩
      have hk_mem : k ∈ gridL := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => Finset.mem_Icc.mpr ?_, ⟨x, hx, hxk⟩⟩
        have habs := abs_le.mp (hRL x hx i)
        have h1 : (-ML : ℝ) ≤ (k i : ℝ) := by
          have hfloor : x i * step - 1 < (k i : ℝ) := Int.sub_one_lt_floor _
          have hcast : (ML : ℝ) = step * (RL : ℝ) + 2 := by
            simp only [ML, step]
            push_cast
            ring
          nlinarith [habs.1]
        have h2 : (k i : ℝ) ≤ (ML : ℝ) := by
          have hfloor : (k i : ℝ) ≤ x i * step := Int.floor_le _
          have hcast : (ML : ℝ) = step * (RL : ℝ) + 2 := by
            simp only [ML, step]
            push_cast
            ring
          nlinarith [habs.2]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact Set.mem_iUnion₂.mpr ⟨k, hk_mem, hxk⟩
    let LK : List (Box m) := gridK.toList.map (dyadicBox j)
    let LL : List (Box m) := gridL.toList.map (dyadicBox j)
    have hgridK_ne : gridK.Nonempty := by
      rcases hKne with ⟨x, hx⟩
      rcases Set.mem_iUnion₂.mp (hcovK hx) with ⟨k, hk, _⟩
      exact ⟨k, hk⟩
    have hgridL_ne : gridL.Nonempty := by
      rcases hLne with ⟨x, hx⟩
      rcases Set.mem_iUnion₂.mp (hcovL hx) with ⟨k, hk, _⟩
      exact ⟨k, hk⟩
    have hLK_ne : LK ≠ [] := by
      simp [LK, Finset.toList_eq_nil, hgridK_ne.ne_empty]
    have hLL_ne : LL ≠ [] := by
      simp [LL, Finset.toList_eq_nil, hgridL_ne.ne_empty]
    have hdyadic_disj : ∀ {k₁ k₂ : Fin m → ℤ}, k₁ ≠ k₂ →
        Disjoint (dyadicBox j k₁).toSet (dyadicBox j k₂).toSet := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hne_i : ∃ i, k₁ i ≠ k₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hne_i with ⟨i, hi⟩
      have h1 := hx1 i (Set.mem_univ i)
      have h2 := hx2 i (Set.mem_univ i)
      simp only [dyadicBox] at h1 h2
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have hdiv : ((k₁ i : ℝ) + 1) / step ≤ (k₂ i : ℝ) / step :=
          div_le_div_of_nonneg_right hle hstep.le
        linarith [h1.2, h2.1]
      · have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have hdiv : ((k₂ i : ℝ) + 1) / step ≤ (k₁ i : ℝ) / step :=
          div_le_div_of_nonneg_right hle hstep.le
        linarith [h2.2, h1.1]
    have hLK_disj : boxDisjoint LK := by
      unfold boxDisjoint LK
      rw [List.pairwise_map]
      exact (Finset.nodup_toList gridK).imp fun hne => hdyadic_disj hne
    have hLL_disj : boxDisjoint LL := by
      unfold boxDisjoint LL
      rw [List.pairwise_map]
      exact (Finset.nodup_toList gridL).imp fun hne => hdyadic_disj hne
    have hvolK_le : (volume K).toReal ≤ boxVol LK := by
      have h1 : volume K ≤ volume (boxUnion LK) := by
        calc
          volume K ≤ volume (⋃ k ∈ gridK, dyadicClosed j k) := measure_mono hcovK
          _ ≤ ∑ k ∈ gridK, volume (dyadicClosed j k) := measure_biUnion_finset_le _ _
          _ = ∑ k ∈ gridK, volume (dyadicBox j k).toSet :=
            Finset.sum_congr rfl fun k _ => volume_dyadicClosed j k
          _ = ∑ k ∈ gridK, ENNReal.ofReal (dyadicBox j k).vol :=
            Finset.sum_congr rfl fun k _ => (dyadicBox j k).volume_toSet
          _ = ENNReal.ofReal (∑ k ∈ gridK, (dyadicBox j k).vol) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ => (dyadicBox j k).vol_pos.le).symm
          _ = ENNReal.ofReal (boxVol LK) := by
            congr 1
            simp only [boxVol, LK, List.map_map]
            rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList gridK]
            simp
          _ = volume (boxUnion LK) := (volume_boxUnion hLK_disj).symm
      rw [volume_boxUnion hLK_disj] at h1
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (boxVol_nonneg LK)] at this
    have hvolL_le : (volume L).toReal ≤ boxVol LL := by
      have h1 : volume L ≤ volume (boxUnion LL) := by
        calc
          volume L ≤ volume (⋃ k ∈ gridL, dyadicClosed j k) := measure_mono hcovL
          _ ≤ ∑ k ∈ gridL, volume (dyadicClosed j k) := measure_biUnion_finset_le _ _
          _ = ∑ k ∈ gridL, volume (dyadicBox j k).toSet :=
            Finset.sum_congr rfl fun k _ => volume_dyadicClosed j k
          _ = ∑ k ∈ gridL, ENNReal.ofReal (dyadicBox j k).vol :=
            Finset.sum_congr rfl fun k _ => (dyadicBox j k).volume_toSet
          _ = ENNReal.ofReal (∑ k ∈ gridL, (dyadicBox j k).vol) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ => (dyadicBox j k).vol_pos.le).symm
          _ = ENNReal.ofReal (boxVol LL) := by
            congr 1
            simp only [boxVol, LL, List.map_map]
            rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList gridL]
            simp
          _ = volume (boxUnion LL) := (volume_boxUnion hLL_disj).symm
      rw [volume_boxUnion hLL_disj] at h1
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (boxVol_nonneg LL)] at this
    have hsub_thick : boxUnion LK + boxUnion LL ⊆ thick j := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨b₁, hb₁, hxb₁⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨b₂, hb₂, hyb₂⟩
      rcases List.mem_map.mp hb₁ with ⟨k₁, hk₁_list, rfl⟩
      rcases List.mem_map.mp hb₂ with ⟨k₂, hk₂_list, rfl⟩
      have hk₁ : k₁ ∈ gridK := Finset.mem_toList.mp hk₁_list
      have hk₂ : k₂ ∈ gridL := Finset.mem_toList.mp hk₂_list
      rcases (Finset.mem_filter.mp hk₁).2 with ⟨x₀, hx₀K, hx₀c⟩
      rcases (Finset.mem_filter.mp hk₂).2 with ⟨y₀, hy₀L, hy₀c⟩
      refine ⟨x₀ + y₀, Set.add_mem_add hx₀K hy₀L, (x - x₀) + (y - y₀), ?_, ?_⟩
      · intro i _
        have hxi := hxb₁ i (Set.mem_univ i)
        have hx0i := hx₀c i (Set.mem_univ i)
        have hyi := hyb₂ i (Set.mem_univ i)
        have hy0i := hy₀c i (Set.mem_univ i)
        simp only [dyadicBox, Set.mem_Ioo, Set.mem_Icc] at hxi hx0i hyi hy0i
        have hdx : -(1 / (2 : ℝ) ^ j) ≤ x i - x₀ i ∧ x i - x₀ i ≤ 1 / (2 : ℝ) ^ j := by
          have hwidth : ((k₁ i : ℝ) + 1) / (2 : ℝ) ^ j - (k₁ i : ℝ) / (2 : ℝ) ^ j =
              1 / (2 : ℝ) ^ j := by ring
          exact ⟨by linarith, by linarith⟩
        have hdy : -(1 / (2 : ℝ) ^ j) ≤ y i - y₀ i ∧ y i - y₀ i ≤ 1 / (2 : ℝ) ^ j := by
          have hwidth : ((k₂ i : ℝ) + 1) / (2 : ℝ) ^ j - (k₂ i : ℝ) / (2 : ℝ) ^ j =
              1 / (2 : ℝ) ^ j := by ring
          exact ⟨by linarith, by linarith⟩
        have htwo : 1 / (2 : ℝ) ^ j + 1 / (2 : ℝ) ^ j = 2 / (2 : ℝ) ^ j := by ring
        simp only [Pi.add_apply, Pi.sub_apply, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · ext i
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
    have hpow_le : ((volume K).toReal ^ (1 / (m : ℝ)) + (volume L).toReal ^ (1 / (m : ℝ))) ^ m ≤
        (boxVol LK ^ (1 / (m : ℝ)) + boxVol LL ^ (1 / (m : ℝ))) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      exact add_le_add
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hvolK_le (by positivity))
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hvolL_le (by positivity))
    calc
      ENNReal.ofReal (((volume K).toReal ^ (1 / (m : ℝ)) + (volume L).toReal ^ (1 / (m : ℝ))) ^ m)
          ≤ ENNReal.ofReal ((boxVol LK ^ (1 / (m : ℝ)) + boxVol LL ^ (1 / (m : ℝ))) ^ m) :=
        ENNReal.ofReal_le_ofReal hpow_le
      _ ≤ volume (boxUnion LK + boxUnion LL) :=
        brunn_minkowski_boxes hm (LK.length + LL.length) LK LL le_rfl hLK_ne hLL_ne hLK_disj hLL_disj
      _ ≤ volume (thick j) := measure_mono hsub_thick
  have htend : Filter.Tendsto (fun j => volume (thick j)) Filter.atTop (nhds (volume (K + L))) := by
    rw [← hthick_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun j => (hthick_comp j).measurableSet.nullMeasurableSet) hthick_anti
      ⟨0, (hthick_comp 0).measure_lt_top.ne⟩
  have hle_enn : ENNReal.ofReal (((volume K).toReal ^ (1 / (m : ℝ)) +
      (volume L).toReal ^ (1 / (m : ℝ))) ^ m) ≤ volume (K + L) :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  have hle_real : ((volume K).toReal ^ (1 / (m : ℝ)) + (volume L).toReal ^ (1 / (m : ℝ))) ^ m ≤
      (volume (K + L)).toReal := by
    have := ENNReal.toReal_mono hKL_comp.measure_lt_top.ne hle_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hfinal := Real.rpow_le_rpow (by positivity) hle_real (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hfinal
  exact hfinal


/-! ### Section 4A: 1D Cone Comparison Lemma -/

private lemma integral_cone_pow (m : ℕ) (r₀ b₀ u v : ℝ) (hb₀ : b₀ ≠ 0) :
    ∫ t in u..v, (r₀ * (1 - t / b₀)) ^ m =
      (b₀ / ((m + 1 : ℕ) : ℝ)) * r₀ ^ m * ((1 - u / b₀) ^ (m + 1) - (1 - v / b₀) ^ (m + 1)) := by
  set d : ℕ := m + 1
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  let F : ℝ → ℝ := fun t => -(b₀ / (d : ℝ)) * r₀ ^ m * (1 - t / b₀) ^ d
  have hderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt F ((r₀ * (1 - t / b₀)) ^ m) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => 1 - s / b₀) (-(1 / b₀)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s / b₀) (1 / b₀) t := (hasDerivAt_id t).div_const b₀
      exact h1.const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ d)
        ((d : ℝ) * (1 - t / b₀) ^ m * (-(1 / b₀))) t := by
      have hp := (hasDerivAt_pow d (1 - t / b₀)).comp t hlin
      change HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ d)
        ((d : ℝ) * (1 - t / b₀) ^ (d - 1) * (-(1 / b₀))) t at hp
      simpa [d] using hp
    have hF : HasDerivAt F (-(b₀ / (d : ℝ)) * r₀ ^ m * ((d : ℝ) * (1 - t / b₀) ^ m * (-(1 / b₀)))) t :=
      hpow.const_mul (-(b₀ / (d : ℝ)) * r₀ ^ m)
    have hval : -(b₀ / (d : ℝ)) * r₀ ^ m * ((d : ℝ) * (1 - t / b₀) ^ m * (-(1 / b₀))) =
        (r₀ * (1 - t / b₀)) ^ m := by
      rw [mul_pow]
      field_simp [hb₀, hd_ne]
    rwa [hval] at hF
  have hcont : Continuous fun t : ℝ => (r₀ * (1 - t / b₀)) ^ m :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const b₀))).pow m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  simp only [F, d]
  ring

private lemma integral_cone_moment (m : ℕ) (r₀ b₀ u v : ℝ) (hb₀ : b₀ ≠ 0) :
    ∫ t in u..v, t * (r₀ * (1 - t / b₀)) ^ m =
      b₀ ^ 2 * r₀ ^ m *
        (((1 - u / b₀) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) -
          (1 - u / b₀) ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) -
         ((1 - v / b₀) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) -
          (1 - v / b₀) ^ (m + 2) / ((m + 2 : ℕ) : ℝ))) := by
  set d : ℕ := m + 1
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  let G : ℝ → ℝ := fun t =>
    b₀ ^ 2 * r₀ ^ m * (-(1 - t / b₀) ^ d / (d : ℝ) + (1 - t / b₀) ^ (d + 1) / ((d + 1 : ℕ) : ℝ))
  have hderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt G (t * (r₀ * (1 - t / b₀)) ^ m) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => 1 - s / b₀) (-(1 / b₀)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s / b₀) (1 / b₀) t := (hasDerivAt_id t).div_const b₀
      exact h1.const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ => -(1 - s / b₀) ^ d / (d : ℝ))
        (-((d : ℝ) * (1 - t / b₀) ^ m * (-(1 / b₀))) / (d : ℝ)) t := by
      have hp0 := (hasDerivAt_pow d (1 - t / b₀)).comp t hlin
      change HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ d)
        ((d : ℝ) * (1 - t / b₀) ^ (d - 1) * (-(1 / b₀))) t at hp0
      have hp : HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ d)
          ((d : ℝ) * (1 - t / b₀) ^ m * (-(1 / b₀))) t := by simpa [d] using hp0
      exact hp.neg.div_const (d : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ (d + 1) / ((d + 1 : ℕ) : ℝ))
        ((((d + 1 : ℕ) : ℝ) * (1 - t / b₀) ^ d * (-(1 / b₀))) / ((d + 1 : ℕ) : ℝ)) t := by
      have hp0 := (hasDerivAt_pow (d + 1) (1 - t / b₀)).comp t hlin
      change HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (1 - t / b₀) ^ (d + 1 - 1) * (-(1 / b₀))) t at hp0
      have hp : HasDerivAt (fun s : ℝ => (1 - s / b₀) ^ (d + 1))
          ((((d + 1 : ℕ) : ℝ) * (1 - t / b₀) ^ d) * (-(1 / b₀))) t := by simpa using hp0
      exact hp.div_const ((d + 1 : ℕ) : ℝ)
    have hG := (h1.add h2).const_mul (b₀ ^ 2 * r₀ ^ m)
    have hval : b₀ ^ 2 * r₀ ^ m *
        (-((d : ℝ) * (1 - t / b₀) ^ m * (-(1 / b₀))) / (d : ℝ) +
          (((d + 1 : ℕ) : ℝ) * (1 - t / b₀) ^ d * (-(1 / b₀))) / ((d + 1 : ℕ) : ℝ)) =
        t * (r₀ * (1 - t / b₀)) ^ m := by
      rw [mul_pow]
      have hpow : (1 - t / b₀) ^ d = (1 - t / b₀) ^ m * (1 - t / b₀) := pow_succ (1 - t / b₀) m
      rw [hpow]
      field_simp [hb₀, hd_ne, hd1_ne]
      ring
    rwa [hval] at hG
  have hcont : Continuous fun t : ℝ => t * (r₀ * (1 - t / b₀)) ^ m :=
    continuous_id.mul ((continuous_const.mul (continuous_const.sub (continuous_id.div_const b₀))).pow m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  simp only [G, d]
  ring

private lemma grunbaum_1d {m : ℕ} (hm : 0 < m) {A : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA_meas : Measurable A)
    (hA_nn : ∀ t, 0 ≤ A t)
    (hA_supp : ∀ t, M < |t| → A t = 0)
    (hA_bdd : ∃ C : ℝ, ∀ t, A t ≤ C)
    (hA_conc : ConcaveOn ℝ {t | 0 < A t} (fun t => (A t) ^ (1 / (m : ℝ))))
    (hV_pos : 0 < ∫ t, A t)
    (h_mom : ∫ t, t * A t = 0) :
    ∫ t in Set.Iic (0 : ℝ), A t ≤ (1 - (Real.exp 1)⁻¹) * ∫ t, A t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rcases hA_bdd with ⟨C, hC⟩
  have hC_nn : 0 ≤ C := (hA_nn 0).trans (hC 0)
  let r : ℝ → ℝ := fun t => (A t) ^ (1 / (m : ℝ))
  let S : Set ℝ := {t | 0 < A t}
  have hr_nn : ∀ t, 0 ≤ r t := fun t => Real.rpow_nonneg (hA_nn t) _
  have hA_eq : ∀ t, A t = (r t) ^ m := by
    intro t
    change A t = ((A t) ^ (1 / (m : ℝ))) ^ m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hA_nn t), one_div_mul_cancel hm_ne, Real.rpow_one]
  -- Integrability of A and t * A t
  have hA_int : Integrable A := by
    have hdom : Integrable ((Set.Icc (-M) M).indicator fun _ => C) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
        measurableSet_Icc
    refine hdom.mono' hA_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_nn t)]
    by_cases ht : t ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem ht]; exact hC t
    · rw [Set.indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2
      rw [hA_supp t hgt]
  have htA_int : Integrable (fun t => t * A t) := by
    have hdom : Integrable ((Set.Icc (-M) M).indicator fun _ => M * C) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
        measurableSet_Icc
    refine hdom.mono' (continuous_id.measurable.mul hA_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA_nn t)]
    by_cases ht : t ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem ht]
      have habs : |t| ≤ M := abs_le.mpr ht
      exact mul_le_mul habs (hC t) (hA_nn t) hM
    · rw [Set.indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2
      rw [hA_supp t hgt, mul_zero]
  -- Support interval S = {t | 0 < A t}
  have hS_sub : S ⊆ Set.Icc (-M) M := by
    intro t ht
    by_contra hnot
    have hgt : M < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h2
    have h0 : A t = 0 := hA_supp t hgt
    have ht' : 0 < A t := ht
    rw [h0] at ht'
    exact lt_irrefl 0 ht'
  have hS_bddBelow : BddBelow S := ⟨-M, fun t ht => (hS_sub ht).1⟩
  have hS_bddAbove : BddAbove S := ⟨M, fun t ht => (hS_sub ht).2⟩
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hA0 : ∀ t, A t = 0 := fun t => by
      by_contra hne
      have hmem : t ∈ S := lt_of_le_of_ne (hA_nn t) (Ne.symm hne)
      rw [hemp] at hmem
      exact hmem
    have : ∫ t, A t = 0 := by simp [hA0]
    linarith
  set a : ℝ := sInf S
  set b : ℝ := sSup S
  have hS_Icc : S ⊆ Set.Icc a b := fun t ht => ⟨csInf_le hS_bddBelow ht, le_csSup hS_bddAbove ht⟩
  have hIoo_S : Set.Ioo a b ⊆ S := by
    intro t ht
    obtain ⟨t₀, ht₀S, ht₀lt⟩ := (csInf_lt_iff hS_bddBelow hS_ne).mp ht.1
    obtain ⟨t₁, ht₁S, htt₁⟩ := (lt_csSup_iff hS_bddAbove hS_ne).mp ht.2
    exact hA_conc.1.ordConnected.out ht₀S ht₁S ⟨ht₀lt.le, htt₁.le⟩
  have hab : a < b := by
    by_contra hle
    push Not at hle
    have hA_ae : A =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with t ht
      change t ≠ a at ht
      by_contra hne
      have hmem : t ∈ S := lt_of_le_of_ne (hA_nn t) (Ne.symm hne)
      have hcc := hS_Icc hmem
      exact ht (le_antisymm (hcc.2.trans hle) hcc.1)
    have hzero : ∫ t, A t = 0 := by
      rw [integral_congr_ae hA_ae, integral_zero]
    linarith
  -- Show a < 0 and 0 < b using ∫ t * A t = 0
  have ha_neg : a < 0 := by
    by_contra ha0
    push Not at ha0
    have hnn_all : ∀ t, 0 ≤ t * A t := by
      intro t
      by_cases h0 : A t = 0
      · simp [h0]
      · have htS : t ∈ S := lt_of_le_of_ne (hA_nn t) (Ne.symm h0)
        exact mul_nonneg (ha0.trans (hS_Icc htS).1) (hA_nn t)
    have hsupp_sub : Set.Ioo a b ⊆ Function.support (fun t => t * A t) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt ha0 ht.1
      have hAt_pos : 0 < A t := hIoo_S ht
      exact (mul_pos ht_pos hAt_pos).ne'
    have hpos : 0 < ∫ t, t * A t := by
      rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn_all) htA_int]
      have hIoo_pos : 0 < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
      exact lt_of_lt_of_le hIoo_pos (measure_mono hsupp_sub)
    linarith
  have hb_pos : 0 < b := by
    by_contra hb0
    push Not at hb0
    have hnn_all : ∀ t, 0 ≤ -(t * A t) := by
      intro t
      by_cases h0 : A t = 0
      · simp [h0]
      · have htS : t ∈ S := lt_of_le_of_ne (hA_nn t) (Ne.symm h0)
        have htle : t ≤ 0 := (hS_Icc htS).2.trans hb0
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg htle (hA_nn t))
    have hsupp_sub : Set.Ioo a b ⊆ Function.support (fun t => -(t * A t)) := by
      intro t ht
      have ht_neg : t < 0 := lt_of_lt_of_le ht.2 hb0
      have hAt_pos : 0 < A t := hIoo_S ht
      exact (neg_pos.mpr (mul_neg_of_neg_of_pos ht_neg hAt_pos)).ne'
    have hpos : 0 < ∫ t, -(t * A t) := by
      rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn_all) htA_int.neg]
      have hIoo_pos : 0 < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
      exact lt_of_lt_of_le hIoo_pos (measure_mono hsupp_sub)
    rw [integral_neg] at hpos
    linarith
  have h0_mem : (0 : ℝ) ∈ S := hIoo_S ⟨ha_neg, hb_pos⟩
  set r₀ : ℝ := r 0
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos h0_mem _
  -- Decompose integrals on (a, 0) and (0, b)
  set V : ℝ := ∫ t, A t
  set V_neg : ℝ := ∫ t in Set.Ioo a 0, A t
  set V_pos : ℝ := ∫ t in Set.Ioo 0 b, A t
  have hA_zero_outside : ∀ t, t ∉ Set.Icc a b → A t = 0 := by
    intro t ht
    by_contra hne
    exact ht (hS_Icc (lt_of_le_of_ne (hA_nn t) (Ne.symm hne)))
  have hV_neg_eq : ∫ t in Set.Iic (0 : ℝ), A t = V_neg := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hsub : Set.Ioo a 0 ⊆ Set.Iio (0 : ℝ) := fun t ht => ht.2
    have hdiff : ∀ t ∈ Set.Iio (0 : ℝ), t ∉ Set.Ioo a 0 → t ≠ a → A t = 0 := by
      intro t ht hnot hnea
      apply hA_zero_outside t
      intro hcc
      exact hnot ⟨lt_of_le_of_ne hcc.1 (Ne.symm hnea), ht⟩
    have hae : (Set.Iio (0 : ℝ)).indicator A =ᵐ[volume] (Set.Ioo a 0).indicator A := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with t hnea
      change t ≠ a at hnea
      by_cases h1 : t ∈ Set.Ioo a 0
      · rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : t ∈ Set.Iio (0 : ℝ)
        · rw [Set.indicator_of_mem h2]; exact hdiff t h2 h1 hnea
        · rw [Set.indicator_of_notMem h2]
    change ∫ t in Set.Iio (0 : ℝ), A t = ∫ t in Set.Ioo a 0, A t
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae hae
  have hV_pos_eq : ∫ t in Set.Ioi (0 : ℝ), A t = V_pos := by
    have hsub : Set.Ioo 0 b ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
    have hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), t ∉ Set.Ioo 0 b → t ≠ b → A t = 0 := by
      intro t ht hnot hneb
      apply hA_zero_outside t
      intro hcc
      exact hnot ⟨ht, lt_of_le_of_ne hcc.2 hneb⟩
    have hae : (Set.Ioi (0 : ℝ)).indicator A =ᵐ[volume] (Set.Ioo 0 b).indicator A := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t hneb
      change t ≠ b at hneb
      by_cases h1 : t ∈ Set.Ioo 0 b
      · rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : t ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h2]; exact hdiff t h2 h1 hneb
        · rw [Set.indicator_of_notMem h2]
    change ∫ t in Set.Ioi (0 : ℝ), A t = ∫ t in Set.Ioo 0 b, A t
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae hae
  have hV_sum : V_neg + V_pos = V := by
    rw [← hV_neg_eq, ← hV_pos_eq]
    have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hA_int.integrableOn
      hA_int.integrableOn, hu, setIntegral_univ]
  have hmom_sum : (∫ t in Set.Ioo a 0, t * A t) + (∫ t in Set.Ioo 0 b, t * A t) = 0 := by
    have h1 : ∫ t in Set.Iic (0 : ℝ), t * A t = ∫ t in Set.Ioo a 0, t * A t := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have hae : (Set.Iio (0 : ℝ)).indicator (fun t => t * A t) =ᵐ[volume]
          (Set.Ioo a 0).indicator (fun t => t * A t) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with t hnea
        change t ≠ a at hnea
        by_cases h1 : t ∈ Set.Ioo a 0
        · rw [Set.indicator_of_mem (show t ∈ Set.Iio (0 : ℝ) from h1.2), Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : t ∈ Set.Iio (0 : ℝ)
          · rw [Set.indicator_of_mem h2]
            have h0 : A t = 0 := hA_zero_outside t fun hcc =>
              h1 ⟨lt_of_le_of_ne hcc.1 (Ne.symm hnea), h2⟩
            simp [h0]
          · rw [Set.indicator_of_notMem h2]
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae hae
    have h2 : ∫ t in Set.Ioi (0 : ℝ), t * A t = ∫ t in Set.Ioo 0 b, t * A t := by
      have hae : (Set.Ioi (0 : ℝ)).indicator (fun t => t * A t) =ᵐ[volume]
          (Set.Ioo 0 b).indicator (fun t => t * A t) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t hneb
        change t ≠ b at hneb
        by_cases h1 : t ∈ Set.Ioo 0 b
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from h1.1), Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : t ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h2]
            have h0 : A t = 0 := hA_zero_outside t fun hcc =>
              h1 ⟨h2, lt_of_le_of_ne hcc.2 hneb⟩
            simp [h0]
          · rw [Set.indicator_of_notMem h2]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae hae
    rw [← h1, ← h2, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      htA_int.integrableOn htA_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    exact h_mom
  have hV_neg_pos : 0 < V_neg := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hA_nn) hA_int.integrableOn]
    have hsub : Set.Ioo a 0 ⊆ Function.support A ∩ Set.Ioo a 0 := fun t ht =>
      ⟨(hIoo_S ⟨ht.1, ht.2.trans hb_pos⟩).ne', ht⟩
    have hpos : 0 < volume (Set.Ioo a 0) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  have hV_pos_pos : 0 < V_pos := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hA_nn) hA_int.integrableOn]
    have hsub : Set.Ioo 0 b ⊆ Function.support A ∩ Set.Ioo 0 b := fun t ht =>
      ⟨(hIoo_S ⟨ha_neg.trans ht.1, ht.2⟩).ne', ht⟩
    have hpos : 0 < volume (Set.Ioo 0 b) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  -- Cone construction
  set d : ℕ := m + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  set b₀ : ℝ := (d : ℝ) * V_pos / r₀ ^ m
  have hb₀_pos : 0 < b₀ := div_pos (mul_pos hd_pos hV_pos_pos) (pow_pos hr₀_pos m)
  let ℓ : ℝ → ℝ := fun t => r₀ * (1 - t / b₀)
  have hℓ_cont : Continuous ℓ :=
    continuous_const.mul (continuous_const.sub (continuous_id.div_const b₀))
  have hℓm_cont : Continuous fun t => (ℓ t) ^ m := hℓ_cont.pow m
  have htℓm_cont : Continuous fun t => t * (ℓ t) ^ m := continuous_id.mul hℓm_cont
  have hℓm_ioo : ∀ u v : ℝ, IntegrableOn (fun t => (ℓ t) ^ m) (Set.Ioo u v) :=
    fun u v => hℓm_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hℓm_ico : ∀ u v : ℝ, IntegrableOn (fun t => (ℓ t) ^ m) (Set.Ico u v) :=
    fun u v => hℓm_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have htℓm_ioo : ∀ u v : ℝ, IntegrableOn (fun t => t * (ℓ t) ^ m) (Set.Ioo u v) :=
    fun u v => htℓm_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  let g : ℝ → ℝ := fun t => r t - ℓ t
  have hg_conc : ConcaveOn ℝ (Set.Ioo a b) g := by
    refine ⟨convex_Ioo a b, fun x hx y hy p q hp hq hpq => ?_⟩
    have hr_c := hA_conc.2 (hIoo_S hx) (hIoo_S hy) hp hq hpq
    simp only [smul_eq_mul] at hr_c
    change p * r x + q * r y ≤ r (p * x + q * y) at hr_c
    change p * (r x - ℓ x) + q * (r y - ℓ y) ≤ r (p * x + q * y) - ℓ (p * x + q * y)
    have hℓ_aff : ℓ (p * x + q * y) = p * ℓ x + q * ℓ y := by
      simp only [ℓ]
      have h1 : 1 - (p * x + q * y) / b₀ = p * (1 - x / b₀) + q * (1 - y / b₀) := by
        calc
          1 - (p * x + q * y) / b₀ = (p + q) - (p * x + q * y) / b₀ := by rw [hpq]
          _ = p * (1 - x / b₀) + q * (1 - y / b₀) := by ring
      rw [h1]; ring
    linarith only [hr_c, hℓ_aff]
  have hg0 : g 0 = 0 := by simp [g, ℓ, r₀]
  have hcone_pos_vol : ∫ t in Set.Ioo 0 b₀, (ℓ t) ^ m = V_pos := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb₀_pos.le]
    rw [integral_cone_pow m r₀ b₀ 0 b₀ hb₀_pos.ne']
    have hbne : b₀ ≠ 0 := hb₀_pos.ne'
    have hrne : r₀ ^ m ≠ 0 := (pow_pos hr₀_pos m).ne'
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    simp only [zero_div, sub_zero, one_pow, div_self hbne, sub_self, zero_pow (Nat.succ_ne_zero m)]
    change (b₀ / (d : ℝ)) * r₀ ^ m * 1 = V_pos
    simp only [mul_one, b₀]
    field_simp [hdne, hrne]
  -- Prove b ≤ b₀
  have hb_le_b₀ : b ≤ b₀ := by
    by_contra hlt
    push Not at hlt
    have hb₀_mem : b₀ ∈ Set.Ioo a b := ⟨ha_neg.trans hb₀_pos, hlt⟩
    have hgb₀ : 0 < g b₀ := by
      have hℓb₀ : ℓ b₀ = 0 := by simp [ℓ, div_self hb₀_pos.ne']
      have hrb₀ : 0 < r b₀ := Real.rpow_pos_of_pos (hIoo_S hb₀_mem) _
      simp only [g, hℓb₀, sub_zero]
      exact hrb₀
    have hgt_on : ∀ t ∈ Set.Ioo 0 b₀, (ℓ t) ^ m < A t := by
      intro t ht
      have hcomb : (1 - t / b₀) * 0 + (t / b₀) * b₀ = t := by
        field_simp [hb₀_pos.ne']
        ring
      have h1 := hg_conc.2 ⟨ha_neg, hb_pos⟩ hb₀_mem
        (sub_nonneg.mpr ((div_le_one hb₀_pos).mpr ht.2.le))
        (div_nonneg ht.1.le hb₀_pos.le) (by ring)
      simp only [smul_eq_mul] at h1
      rw [hcomb] at h1
      have hgt : 0 < g t := by
        rw [hg0, mul_zero, zero_add] at h1
        exact lt_of_lt_of_le (mul_pos (div_pos ht.1 hb₀_pos) hgb₀) h1
      have hℓ_nn : 0 ≤ ℓ t := by
        simp only [ℓ]
        exact mul_nonneg hr₀_pos.le (sub_nonneg.mpr ((div_le_one hb₀_pos).mpr ht.2.le))
      have hlt_r : ℓ t < r t := by linarith only [hgt]
      rw [hA_eq t]
      exact pow_lt_pow_left₀ hlt_r hℓ_nn hm.ne'
    have hdiff_int : IntegrableOn (fun t => A t - (ℓ t) ^ m) (Set.Ioo 0 b₀) :=
      hA_int.integrableOn.sub (hℓm_ioo 0 b₀)
    have hdiff_pos : 0 < ∫ t in Set.Ioo 0 b₀, (A t - (ℓ t) ^ m) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff_int]
      · have hsub : Set.Ioo 0 b₀ ⊆ Function.support (fun t => A t - (ℓ t) ^ m) ∩ Set.Ioo 0 b₀ :=
          fun t ht => ⟨(sub_pos.mpr (hgt_on t ht)).ne', ht⟩
        have hpos : 0 < volume (Set.Ioo 0 b₀) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith only [hb₀_pos]
        exact lt_of_lt_of_le hpos (measure_mono hsub)
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun t ht => sub_nonneg.mpr (hgt_on t ht).le
    rw [integral_sub hA_int.integrableOn (hℓm_ioo 0 b₀),
      hcone_pos_vol] at hdiff_pos
    have hle_V : ∫ t in Set.Ioo 0 b₀, A t ≤ V_pos :=
      setIntegral_mono_set hA_int.integrableOn (Filter.Eventually.of_forall hA_nn)
        (Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hlt⟩)
    linarith only [hdiff_pos, hle_V]
  -- Show ∃ t₁ ∈ (0, b), 0 ≤ g t₁
  have hex_nonneg : ∃ t₁ ∈ Set.Ioo 0 b, 0 ≤ g t₁ := by
    by_contra hall
    push Not at hall
    have hlt_on : ∀ t ∈ Set.Ioo 0 b, A t < (ℓ t) ^ m := by
      intro t ht
      have hrt : r t < ℓ t := by linarith only [hall t ht]
      rw [hA_eq t]
      exact pow_lt_pow_left₀ hrt (hr_nn t) hm.ne'
    have hdiff_int : IntegrableOn (fun t => (ℓ t) ^ m - A t) (Set.Ioo 0 b) :=
      (hℓm_ioo 0 b).sub hA_int.integrableOn
    have hdiff_pos : 0 < ∫ t in Set.Ioo 0 b, ((ℓ t) ^ m - A t) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff_int]
      · have hsub : Set.Ioo 0 b ⊆ Function.support (fun t => (ℓ t) ^ m - A t) ∩ Set.Ioo 0 b :=
          fun t ht => ⟨(sub_pos.mpr (hlt_on t ht)).ne', ht⟩
        have hpos : 0 < volume (Set.Ioo 0 b) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith only [hb_pos]
        exact lt_of_lt_of_le hpos (measure_mono hsub)
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun t ht => sub_nonneg.mpr (hlt_on t ht).le
    rw [integral_sub (hℓm_ioo 0 b) hA_int.integrableOn] at hdiff_pos
    have hℓ_le : ∫ t in Set.Ioo 0 b, (ℓ t) ^ m ≤ V_pos := by
      rw [← hcone_pos_vol]
      refine setIntegral_mono_set (hℓm_ioo 0 b₀) ?_
        (Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans_le hb_le_b₀⟩)
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun t ht => pow_nonneg
        (mul_nonneg hr₀_pos.le (sub_nonneg.mpr ((div_le_one hb₀_pos).mpr ht.2.le))) m
    linarith only [hdiff_pos, hℓ_le]
  -- Deduce A t ≤ (ℓ t)^m on (a, 0)
  have hneg_le_cone : ∀ t ∈ Set.Ioo a 0, A t ≤ (ℓ t) ^ m := by
    rcases hex_nonneg with ⟨t₁, ht₁, hgt₁⟩
    intro t ht
    have hden_pos : 0 < t₁ - t := by linarith only [ht.2, ht₁.1]
    set p : ℝ := t₁ / (t₁ - t)
    set q : ℝ := (-t) / (t₁ - t)
    have hp_pos : 0 < p := div_pos ht₁.1 hden_pos
    have hq_nn : 0 ≤ q := div_nonneg (by linarith only [ht.2]) hden_pos.le
    have hpq : p + q = 1 := by
      simp only [p, q]
      field_simp [hden_pos.ne']
      ring
    have hcomb : p * t + q * t₁ = 0 := by
      simp only [p, q]
      field_simp [hden_pos.ne']
      ring
    have h1 := hg_conc.2 ⟨ht.1, ht.2.trans hb_pos⟩ ⟨ha_neg.trans ht₁.1, ht₁.2⟩ hp_pos.le hq_nn hpq
    simp only [smul_eq_mul] at h1
    rw [hcomb, hg0] at h1
    have hgt_le : g t ≤ 0 := by
      have hnn2 : 0 ≤ q * g t₁ := mul_nonneg hq_nn hgt₁
      have hprod : p * g t ≤ 0 := by linarith only [h1, hnn2]
      exact nonpos_of_mul_nonpos_right hprod hp_pos
    have hrt_le : r t ≤ ℓ t := by linarith only [hgt_le]
    rw [hA_eq t]
    exact pow_le_pow_left₀ (hr_nn t) hrt_le m
  -- Positive half moment inequality using crossing point t_*
  let Q : Set ℝ := {t ∈ Set.Ioo 0 b | 0 ≤ g t}
  have hQ_ne : Q.Nonempty := hex_nonneg
  have hQ_bdd : BddAbove Q := ⟨b, fun t ht => ht.1.2.le⟩
  set tstar : ℝ := sSup Q
  have htstar_pos : 0 < tstar := by
    rcases hex_nonneg with ⟨t₁, ht₁, hgt₁⟩
    exact lt_of_lt_of_le ht₁.1 (le_csSup hQ_bdd ⟨ht₁, hgt₁⟩)
  have htstar_le_b : tstar ≤ b := csSup_le hQ_ne fun t ht => ht.1.2.le
  have hpos_mom_le : ∫ t in Set.Ioo 0 b, t * A t ≤ ∫ t in (0 : ℝ)..b₀, t * (ℓ t) ^ m := by
    have hA_Ioo_b₀ : ∫ t in Set.Ioo 0 b₀, A t = V_pos := by
      have hae : (Set.Ioo 0 b₀).indicator A =ᵐ[volume] (Set.Ioo 0 b).indicator A := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t hneb
        change t ≠ b at hneb
        by_cases h1 : t ∈ Set.Ioo 0 b
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioo 0 b₀ from ⟨h1.1, h1.2.trans_le hb_le_b₀⟩),
            Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : t ∈ Set.Ioo 0 b₀
          · rw [Set.indicator_of_mem h2]
            exact hA_zero_outside t fun hcc => h1 ⟨h2.1, lt_of_le_of_ne hcc.2 hneb⟩
          · rw [Set.indicator_of_notMem h2]
      change ∫ t in Set.Ioo 0 b₀, A t = ∫ t in Set.Ioo 0 b, A t
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae hae
    have htA_Ioo_b₀ : ∫ t in Set.Ioo 0 b₀, t * A t = ∫ t in Set.Ioo 0 b, t * A t := by
      have hae : (Set.Ioo 0 b₀).indicator (fun t => t * A t) =ᵐ[volume]
          (Set.Ioo 0 b).indicator (fun t => t * A t) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t hneb
        change t ≠ b at hneb
        by_cases h1 : t ∈ Set.Ioo 0 b
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioo 0 b₀ from ⟨h1.1, h1.2.trans_le hb_le_b₀⟩),
            Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : t ∈ Set.Ioo 0 b₀
          · rw [Set.indicator_of_mem h2]
            have h0 := hA_zero_outside t fun hcc => h1 ⟨h2.1, lt_of_le_of_ne hcc.2 hneb⟩
            simp [h0]
          · rw [Set.indicator_of_notMem h2]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae hae
    have hsign : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 b₀), (t - tstar) * (A t - (ℓ t) ^ m) ≤ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t hneb ht
      change t ≠ b at hneb
      have hℓ_nn : 0 ≤ ℓ t :=
        mul_nonneg hr₀_pos.le (sub_nonneg.mpr ((div_le_one hb₀_pos).mpr ht.2.le))
      rcases lt_trichotomy t tstar with hlt | rfl | hgt
      · obtain ⟨t₁, ht₁Q, htt₁⟩ := (lt_csSup_iff hQ_bdd hQ_ne).mp hlt
        have hcomb : (1 - t / t₁) * 0 + (t / t₁) * t₁ = t := by
          field_simp [ht₁Q.1.1.ne']
          ring
        have hc := hg_conc.2 ⟨ha_neg, hb_pos⟩ ⟨ha_neg.trans ht₁Q.1.1, ht₁Q.1.2⟩
          (sub_nonneg.mpr ((div_le_one ht₁Q.1.1).mpr htt₁.le))
          (div_nonneg ht.1.le ht₁Q.1.1.le) (by ring)
        simp only [smul_eq_mul] at hc
        rw [hcomb, hg0, mul_zero, zero_add] at hc
        have hgt_nn : 0 ≤ g t :=
          le_trans (mul_nonneg (div_nonneg ht.1.le ht₁Q.1.1.le) ht₁Q.2) hc
        have hAt_ge : (ℓ t) ^ m ≤ A t := by
          rw [hA_eq t]
          exact pow_le_pow_left₀ hℓ_nn (by linarith only [hgt_nn]) m
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) (sub_nonneg.mpr hAt_ge)
      · simp
      · have hAt_le : A t ≤ (ℓ t) ^ m := by
          by_cases htb : t < b
          · have hnotQ : t ∉ Q := fun hmem => not_le_of_gt hgt (le_csSup hQ_bdd hmem)
            have hlt_g : g t < 0 := by
              by_contra hge
              push Not at hge
              exact hnotQ ⟨⟨ht.1, htb⟩, hge⟩
            rw [hA_eq t]
            exact pow_le_pow_left₀ (hr_nn t) (by linarith only [hlt_g]) m
          · have h0 : A t = 0 := hA_zero_outside t fun hcc => htb (lt_of_le_of_ne hcc.2 hneb)
            rw [h0]
            exact pow_nonneg hℓ_nn m
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hgt]) (sub_nonpos.mpr hAt_le)
    have hnonpos : ∫ t in Set.Ioo 0 b₀, (t - tstar) * (A t - (ℓ t) ^ m) ≤ 0 :=
      integral_nonpos_of_ae hsign
    have hexpand : ∫ t in Set.Ioo 0 b₀, (t - tstar) * (A t - (ℓ t) ^ m) =
        (∫ t in Set.Ioo 0 b₀, t * A t) - (∫ t in Set.Ioo 0 b₀, t * (ℓ t) ^ m) -
        tstar * ((∫ t in Set.Ioo 0 b₀, A t) - (∫ t in Set.Ioo 0 b₀, (ℓ t) ^ m)) := by
      have heq : (fun t => (t - tstar) * (A t - (ℓ t) ^ m)) =
          fun t => (t * A t - t * (ℓ t) ^ m) - (tstar * A t - tstar * (ℓ t) ^ m) := by
        funext t; ring
      have h1 : IntegrableOn (fun t => t * A t - t * (ℓ t) ^ m) (Set.Ioo 0 b₀) :=
        htA_int.integrableOn.sub (htℓm_ioo 0 b₀)
      have h2 : IntegrableOn (fun t => tstar * A t - tstar * (ℓ t) ^ m) (Set.Ioo 0 b₀) :=
        (hA_int.integrableOn.const_mul tstar).sub ((hℓm_ioo 0 b₀).const_mul tstar)
      rw [heq, integral_sub h1 h2,
        integral_sub htA_int.integrableOn (htℓm_ioo 0 b₀),
        integral_sub (hA_int.integrableOn.const_mul tstar) ((hℓm_ioo 0 b₀).const_mul tstar),
        integral_const_mul, integral_const_mul]
      ring
    rw [hexpand, hA_Ioo_b₀, hcone_pos_vol, sub_self, mul_zero, sub_zero, htA_Ioo_b₀] at hnonpos
    rw [intervalIntegral.integral_of_le hb₀_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    linarith only [hnonpos]
  -- Negative half: explicit a₀ and moment inequality
  set lam : ℝ := (V / V_pos) ^ (1 / (d : ℝ))
  have hV_gt : 1 < V / V_pos := (one_lt_div hV_pos_pos).mpr (by linarith only [hV_sum, hV_neg_pos])
  have hlam_gt : 1 < lam := Real.one_lt_rpow hV_gt (by positivity)
  have hlam_pow : lam ^ d = V / V_pos := by
    simp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  set a₀ : ℝ := b₀ * (1 - lam)
  have ha₀_neg : a₀ < 0 := mul_neg_of_pos_of_neg hb₀_pos (by linarith only [hlam_gt])
  have h1_sub_a₀ : 1 - a₀ / b₀ = lam := by
    simp only [a₀]
    field_simp [hb₀_pos.ne']
    ring
  have hcone_neg_vol : ∫ t in Set.Ioo a₀ 0, (ℓ t) ^ m = V_neg := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha₀_neg.le,
      integral_cone_pow m r₀ b₀ a₀ 0 hb₀_pos.ne', h1_sub_a₀, hlam_pow]
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hrne : r₀ ^ m ≠ 0 := (pow_pos hr₀_pos m).ne'
    have hVne : V_pos ≠ 0 := hV_pos_pos.ne'
    simp only [zero_div, sub_zero, one_pow]
    change (b₀ / (d : ℝ)) * r₀ ^ m * (V / V_pos - 1) = V_neg
    simp only [b₀]
    have hcalc : ((d : ℝ) * V_pos / r₀ ^ m / (d : ℝ)) * r₀ ^ m * (V / V_pos - 1) = V - V_pos := by
      field_simp [hdne, hrne, hVne]
    linarith only [hcalc, hV_sum]
  have ha_le_a₀ : a ≤ a₀ := by
    by_contra hlt
    push Not at hlt
    have hle1 : V_neg ≤ ∫ t in Set.Ioo a 0, (ℓ t) ^ m := by
      refine setIntegral_mono_on hA_int.integrableOn (hℓm_ioo a 0)
        measurableSet_Ioo fun t ht => hneg_le_cone t ht
    have hstrict : ∫ t in Set.Ioo a 0, (ℓ t) ^ m < ∫ t in Set.Ioo a₀ 0, (ℓ t) ^ m := by
      have hunion : Set.Ioo a₀ a ∪ Set.Ico a 0 = Set.Ioo a₀ 0 := Set.Ioo_union_Ico_eq_Ioo hlt ha_neg.le
      have hdisj : Disjoint (Set.Ioo a₀ a) (Set.Ico a 0) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_le_of_gt h1.2 h2.1
      have hsplit : ∫ t in Set.Ioo a₀ 0, (ℓ t) ^ m =
          (∫ t in Set.Ioo a₀ a, (ℓ t) ^ m) + (∫ t in Set.Ioo a 0, (ℓ t) ^ m) := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico (hℓm_ioo a₀ a) (hℓm_ico a 0),
          ← setIntegral_congr_set Ioo_ae_eq_Ico]
      have hpos_gap : 0 < ∫ t in Set.Ioo a₀ a, (ℓ t) ^ m := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae _ (hℓm_ioo a₀ a)]
        · have hsub : Set.Ioo a₀ a ⊆ Function.support (fun t => (ℓ t) ^ m) ∩ Set.Ioo a₀ a := by
            intro t ht
            have ht0 : t < 0 := ht.2.trans ha_neg
            have hℓpos : 0 < ℓ t := by
              simp only [ℓ]
              have hdiv : t / b₀ < 0 := div_neg_of_neg_of_pos ht0 hb₀_pos
              exact mul_pos hr₀_pos (by linarith only [hdiv])
            exact ⟨(pow_pos hℓpos m).ne', ht⟩
          have hpos : 0 < volume (Set.Ioo a₀ a) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hlt
          exact lt_of_lt_of_le hpos (measure_mono hsub)
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
          exact Filter.Eventually.of_forall fun t ht => by
            have hdiv : t / b₀ < 0 := div_neg_of_neg_of_pos (ht.2.trans ha_neg) hb₀_pos
            exact pow_nonneg (mul_nonneg hr₀_pos.le (by linarith only [hdiv])) m
      linarith only [hsplit, hpos_gap]
    linarith only [hle1, hstrict, hcone_neg_vol]
  have hneg_mom_le : ∫ t in Set.Ioo a 0, t * A t ≤ ∫ t in a₀..(0 : ℝ), t * (ℓ t) ^ m := by
    let cneg : ℝ → ℝ := (Set.Ioo a₀ 0).indicator fun t => (ℓ t) ^ m
    have hcneg_int : IntegrableOn cneg (Set.Ioo a 0) :=
      ((hℓm_ioo a₀ 0).integrable_indicator measurableSet_Ioo).integrableOn
    have htcneg_int : IntegrableOn (fun t => t * cneg t) (Set.Ioo a 0) := by
      have heq : (fun t => t * cneg t) = (Set.Ioo a₀ 0).indicator fun t => t * (ℓ t) ^ m := by
        funext t; simp [cneg, Set.indicator_apply]
      rw [heq]
      exact ((htℓm_ioo a₀ 0).integrable_indicator measurableSet_Ioo).integrableOn
    have hsub_ioo : Set.Ioo a₀ 0 ⊆ Set.Ioo a 0 := fun t ht => ⟨ha_le_a₀.trans_lt ht.1, ht.2⟩
    have hcneg_vol : ∫ t in Set.Ioo a 0, cneg t = V_neg := by
      rw [← hcone_neg_vol]
      simp only [cneg]
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_ioo]
    have htcneg_mom : ∫ t in Set.Ioo a 0, t * cneg t = ∫ t in Set.Ioo a₀ 0, t * (ℓ t) ^ m := by
      have heq : (fun t => t * cneg t) = (Set.Ioo a₀ 0).indicator fun t => t * (ℓ t) ^ m := by
        funext t; simp [cneg, Set.indicator_apply]
      rw [heq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_ioo]
    have hsign : ∀ t ∈ Set.Ioo a 0, (t - a₀) * (A t - cneg t) ≤ 0 := by
      intro t ht
      rcases lt_trichotomy t a₀ with hlt | rfl | hgt
      · have hnot : t ∉ Set.Ioo a₀ 0 := fun h => not_lt_of_gt hlt h.1
        simp only [cneg, Set.indicator_of_notMem hnot, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) (hA_nn t)
      · simp
      · have hmem : t ∈ Set.Ioo a₀ 0 := ⟨hgt, ht.2⟩
        simp only [cneg, Set.indicator_of_mem hmem]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hgt])
          (sub_nonpos.mpr (hneg_le_cone t ht))
    have hnonpos : ∫ t in Set.Ioo a 0, (t - a₀) * (A t - cneg t) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall hsign
    have hexpand : ∫ t in Set.Ioo a 0, (t - a₀) * (A t - cneg t) =
        (∫ t in Set.Ioo a 0, t * A t) - (∫ t in Set.Ioo a 0, t * cneg t) -
        a₀ * ((∫ t in Set.Ioo a 0, A t) - (∫ t in Set.Ioo a 0, cneg t)) := by
      have heq : (fun t => (t - a₀) * (A t - cneg t)) =
          fun t => (t * A t - t * cneg t) - (a₀ * A t - a₀ * cneg t) := by
        funext t; ring
      have h1 : IntegrableOn (fun t => t * A t - t * cneg t) (Set.Ioo a 0) :=
        htA_int.integrableOn.sub htcneg_int
      have h2 : IntegrableOn (fun t => a₀ * A t - a₀ * cneg t) (Set.Ioo a 0) :=
        (hA_int.integrableOn.const_mul a₀).sub (hcneg_int.const_mul a₀)
      rw [heq, integral_sub h1 h2,
        integral_sub htA_int.integrableOn htcneg_int,
        integral_sub (hA_int.integrableOn.const_mul a₀) (hcneg_int.const_mul a₀),
        integral_const_mul, integral_const_mul]
      ring
    rw [hexpand, hcneg_vol, sub_self, mul_zero, sub_zero, htcneg_mom] at hnonpos
    rw [intervalIntegral.integral_of_le ha₀_neg.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    linarith only [hnonpos]
  -- Combine both halves and evaluate the exact cone moment
  have htotal_nn : 0 ≤ ∫ t in a₀..b₀, t * (ℓ t) ^ m := by
    have hcomb := intervalIntegral.integral_add_adjacent_intervals
      (htℓm_cont.intervalIntegrable (μ := volume) a₀ 0)
      (htℓm_cont.intervalIntegrable (μ := volume) 0 b₀)
    linarith only [hmom_sum, hneg_mom_le, hpos_mom_le, hcomb]
  rw [integral_cone_moment m r₀ b₀ a₀ b₀ hb₀_pos.ne', h1_sub_a₀] at htotal_nn
  simp only [div_self hb₀_pos.ne', sub_self, zero_pow (Nat.succ_ne_zero m),
    zero_pow (Nat.succ_ne_zero (m + 1)), zero_div, sub_zero] at htotal_nn
  have hfac_pos : 0 < b₀ ^ 2 * r₀ ^ m * lam ^ d :=
    mul_pos (mul_pos (pow_pos hb₀_pos 2) (pow_pos hr₀_pos m)) (pow_pos (by linarith) d)
  have hbracket : 0 ≤ 1 / (d : ℝ) - lam / ((d : ℝ) + 1) := by
    have hrew : b₀ ^ 2 * r₀ ^ m * (lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) -
        lam ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) =
        (b₀ ^ 2 * r₀ ^ m * lam ^ d) * (1 / (d : ℝ) - lam / ((d : ℝ) + 1)) := by
      have hcast : ((m + 2 : ℕ) : ℝ) = (d : ℝ) + 1 := by simp [d]; ring
      have hpow1 : lam ^ (m + 2) = lam ^ d * lam := pow_succ lam d
      rw [hcast, hpow1]
      change b₀ ^ 2 * r₀ ^ m * (lam ^ d / (d : ℝ) - lam ^ d * lam / ((d : ℝ) + 1)) = _
      ring
    rw [hrew] at htotal_nn
    exact nonneg_of_mul_nonneg_right htotal_nn hfac_pos
  have hlam_le : lam ≤ 1 + 1 / (d : ℝ) := by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have h1 : lam / ((d : ℝ) + 1) ≤ 1 / (d : ℝ) := by linarith
    rw [div_le_iff₀ hd1] at h1
    have h2 : 1 / (d : ℝ) * ((d : ℝ) + 1) = 1 + 1 / (d : ℝ) := by
      field_simp [hd_pos.ne']
    linarith only [h1, h2]
  have hlam_exp : lam ≤ Real.exp (1 / (d : ℝ)) :=
    hlam_le.trans (by linarith [Real.add_one_le_exp (1 / (d : ℝ))])
  have hratio : V / V_pos ≤ Real.exp 1 := by
    calc
      V / V_pos = lam ^ d := hlam_pow.symm
      _ ≤ (Real.exp (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by linarith) hlam_exp d
      _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hd_pos.ne']
  have hVpos_ge : (Real.exp 1)⁻¹ * V ≤ V_pos := by
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_iff₀ hV_pos_pos] at hratio
    have h1 := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hexp_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul] at h1
    exact h1
  rw [hV_neg_eq]
  change V_neg ≤ (1 - (Real.exp 1)⁻¹) * V
  linarith [hV_sum, hVpos_ge]

/-! ### Section 4B: Householder reflection in Point (m + 1) -/

private noncomputable def householder {m : ℕ} (u : Point (m + 1)) :
    Point (m + 1) ≃ₗ[ℝ] Point (m + 1) := by
  classical
  let e0 : Point (m + 1) := Pi.single (0 : Fin (m + 1)) (1 : ℝ)
  exact if h : u = e0 then LinearEquiv.refl ℝ (Point (m + 1))
  else
    let v : Point (m + 1) := u - e0
    let f : Point (m + 1) →ₗ[ℝ] Point (m + 1) :=
      { toFun := fun x => x - (2 * dot v x / dot v v) • v
        map_add' := fun x y => by
          rw [dot_add_right]
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun c x => by
          rw [dot_smul_right]
          ext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hinv : ∀ x, f (f x) = x := fun x => by
      have hv_pos : 0 < dot v v := dot_self_pos (sub_ne_zero.mpr h)
      have hv_ne : dot v v ≠ 0 := hv_pos.ne'
      have hdot : dot v (f x) = -dot v x := by
        change dot v (x - (2 * dot v x / dot v v) • v) = -dot v x
        rw [dot_sub_right, dot_smul_right]
        field_simp [hv_ne]
        ring
      change (x - (2 * dot v x / dot v v) • v) - (2 * dot v (f x) / dot v v) • v = x
      rw [hdot]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    { toLinearMap := f
      invFun := f
      left_inv := hinv
      right_inv := hinv }

private lemma householder_apply {m : ℕ} (u : Point (m + 1)) (x : Point (m + 1)) :
    householder u x =
      if u = Pi.single (0 : Fin (m + 1)) (1 : ℝ) then x
      else
        let v := u - Pi.single (0 : Fin (m + 1)) (1 : ℝ)
        x - (2 * dot v x / dot v v) • v := by
  classical
  dsimp only [householder]
  split_ifs with h <;> rfl

private lemma householder_involution {m : ℕ} (u : Point (m + 1)) (x : Point (m + 1)) :
    householder u (householder u x) = x := by
  rw [householder_apply, householder_apply]
  split_ifs with h
  · rfl
  · dsimp only
    set e0 : Point (m + 1) := Pi.single (0 : Fin (m + 1)) (1 : ℝ)
    set v : Point (m + 1) := u - e0
    have hv_ne : dot v v ≠ 0 := (dot_self_pos (sub_ne_zero.mpr h)).ne'
    have hdot : dot v (x - (2 * dot v x / dot v v) • v) = -dot v x := by
      rw [dot_sub_right, dot_smul_right]
      field_simp [hv_ne]
      ring
    rw [hdot]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma householder_det_abs {m : ℕ} (u : Point (m + 1)) :
    |LinearMap.det (householder u).toLinearMap| = 1 := by
  have hcomp : (householder u).toLinearMap.comp (householder u).toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => householder_involution u x
  have hsq : (LinearMap.det (householder u).toLinearMap) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_one] at habs
  exact habs

private lemma householder_measurePreserving {m : ℕ} (u : Point (m + 1)) :
    MeasurePreserving (householder u) volume volume := by
  set T : Point (m + 1) →ₗ[ℝ] Point (m + 1) := (householder u).toLinearMap
  have hdet_abs : |LinearMap.det T| = 1 := householder_det_abs u
  have hdet_ne : LinearMap.det T ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map T volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]

private lemma householder_apply_zero {m : ℕ} (u : Point (m + 1)) (hu : dot u u = 1)
    (x : Point (m + 1)) :
    householder u x 0 = dot u x := by
  let e0 : Point (m + 1) := Pi.single (0 : Fin (m + 1)) (1 : ℝ)
  have he0_dot : ∀ y : Point (m + 1), dot e0 y = y 0 := by
    intro y
    unfold dot e0
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have he0_self : dot e0 e0 = 1 := by
    rw [he0_dot]
    simp [e0]
  rw [householder_apply]
  split_ifs with h
  · subst h
    exact (he0_dot x).symm
  · dsimp only
    set v : Point (m + 1) := u - e0
    have hv_ne : dot v v ≠ 0 := (dot_self_pos (sub_ne_zero.mpr h)).ne'
    have hvv : dot v v = 2 * (1 - u 0) := by
      have : dot v v = dot u u - 2 * dot e0 u + dot e0 e0 := by
        simp only [v]
        rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm u e0]
        ring
      rw [this, hu, he0_self, he0_dot]
      ring
    have hselfadj : dot e0 (x - (2 * dot v x / dot v v) • v) =
        dot (e0 - (2 * dot v e0 / dot v v) • v) x := by
      calc
        dot e0 (x - (2 * dot v x / dot v v) • v)
            = dot e0 x - (2 * dot v x / dot v v) * dot e0 v := by
          rw [dot_sub_right, dot_smul_right]
        _ = dot e0 x - (2 * dot v e0 / dot v v) * dot v x := by
          rw [dot_comm e0 v]; ring
        _ = dot (e0 - (2 * dot v e0 / dot v v) • v) x := by
          rw [dot_sub_left e0 ((2 * dot v e0 / dot v v) • v) x, dot_smul_left]
    have hTe0 : e0 - (2 * dot v e0 / dot v v) • v = u := by
      have hve0 : 2 * dot v e0 = -dot v v := by
        have : dot v e0 = dot u e0 - dot e0 e0 := by
          simp only [v]
          rw [dot_sub_left]
        rw [this, dot_comm u e0, he0_dot, he0_self, hvv]
        ring
      rw [hve0, neg_div, div_self hv_ne, neg_smul, one_smul, sub_neg_eq_add]
      ext i
      simp only [v, Pi.add_apply, Pi.sub_apply]
      ring
    rw [← he0_dot (x - (2 * dot v x / dot v v) • v), hselfadj, hTe0]

/-! ### Section 4C: Centroid, Fubini slicing, and Grunbaum's Theorem -/

private noncomputable def centroid {d : ℕ} (K : Set (Point d)) : Point d :=
  ((volume K).toReal)⁻¹ • ∫ x in K, x

private noncomputable def dotCLM {d : ℕ} (u : Point d) : Point d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => dot u x
      map_add' := fun x y => dot_add_right u x y
      map_smul' := fun c x => by simp [dot_smul_right] }

private lemma dot_centroid {d : ℕ} {K : Set (Point d)} (hK : IsCompact K)
    (hpos : 0 < volume K) (u : Point d) :
    (volume K).toReal * dot u (centroid K) = ∫ x in K, dot u x := by
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hvol_pos : 0 < (volume K).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have hint : IntegrableOn (fun x : Point d => x) K volume :=
    continuous_id.continuousOn.integrableOn_compact hK
  unfold centroid
  rw [dot_smul_right, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
  exact ((dotCLM u).integral_comp_comm hint).symm

private lemma grunbaum_of_bm {m : ℕ} (hm : 0 < m)
    (hBM : ∀ {A B : Set (Fin m → ℝ)}, IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
      (volume A).toReal ^ (1 / (m : ℝ)) + (volume B).toReal ^ (1 / (m : ℝ)) ≤
        (volume (A + B)).toReal ^ (1 / (m : ℝ)))
    {K : Set (Point (m + 1))} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hpos : 0 < volume K) {g : Point (m + 1)} (hg : g ≠ 0) :
    (volume (K ∩ {x | dot g x ≤ dot g (centroid K)})).toReal ≤
      (1 - (Real.exp 1)⁻¹) * (volume K).toReal := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfin : volume K ≠ ⊤ := hcomp.measure_lt_top.ne
  have hvol_pos : 0 < (volume K).toReal := ENNReal.toReal_pos hpos.ne' hfin
  -- Normalize direction g to unit vector u
  have hgg : 0 < dot g g := dot_self_pos hg
  set nrm : ℝ := Real.sqrt (dot g g)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hgg
  set u : Point (m + 1) := nrm⁻¹ • g
  have hu : dot u u = 1 := by
    simp only [u, dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow,
      nrm, Real.sq_sqrt hgg.le]
    exact inv_mul_cancel₀ hgg.ne'
  set c : Point (m + 1) := centroid K
  set T : Point (m + 1) ≃ₗ[ℝ] Point (m + 1) := householder u
  let φ_homeo : Homeomorph (Point (m + 1)) (Point (m + 1)) :=
    (Homeomorph.addLeft (-c)).trans T.toContinuousLinearEquiv.toHomeomorph
  let φ : Point (m + 1) → Point (m + 1) := fun x => T (-c + x)
  have hφ_eq : (φ_homeo : Point (m + 1) → Point (m + 1)) = φ := by
    funext x
    rfl
  have hφ_mp : MeasurePreserving φ volume volume :=
    (householder_measurePreserving u).comp (measurePreserving_add_left volume (-c))
  set K' : Set (Point (m + 1)) := φ '' K
  have hK'_comp : IsCompact K' := hcomp.image (hφ_eq ▸ φ_homeo.continuous)
  have hK'_conv : Convex ℝ K' := by
    have htr : Convex ℝ ((fun x => -c + x) '' K) := hconv.translate (-c)
    have himg : K' = T.toLinearMap '' ((fun x => -c + x) '' K) := by
      ext y
      simp only [K', φ, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-c + x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg]
    exact htr.linear_image T.toLinearMap
  have hφ_vol : ∀ S : Set (Point (m + 1)), volume (φ '' S) = volume S := by
    intro S
    have heq : φ '' S = T.toLinearMap '' ((fun x => -c + x) '' S) := by
      ext y
      simp only [φ, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-c + x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [heq, Measure.addHaar_image_linearMap, householder_det_abs u,
      ENNReal.ofReal_one, one_mul, Set.image_add_left, measure_preimage_add]
  have hK'_vol : volume K' = volume K := hφ_vol K
  have hhalf_img : φ '' (K ∩ {x | dot g x ≤ dot g c}) = K' ∩ {y | y 0 ≤ 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxK, hxdot⟩, rfl⟩
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      change T (-c + x) 0 ≤ 0
      rw [householder_apply_zero u hu, neg_add_eq_sub, dot_sub_right]
      simp only [u, dot_smul_left]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hxdot (inv_nonneg.mpr hnrm_pos.le))
    · rintro ⟨⟨x, hxK, rfl⟩, hy0⟩
      refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
      change T (-c + x) 0 ≤ 0 at hy0
      rw [householder_apply_zero u hu, neg_add_eq_sub, dot_sub_right] at hy0
      simp only [u, dot_smul_left] at hy0
      have h1 : nrm⁻¹ * dot g x ≤ nrm⁻¹ * dot g c := sub_nonpos.mp hy0
      exact le_of_mul_le_mul_left h1 (inv_pos.mpr hnrm_pos)
  have hhalf_vol : volume (K ∩ {x | dot g x ≤ dot g c}) = volume (K' ∩ {y | y 0 ≤ 0}) := by
    rw [← hhalf_img, hφ_vol]
  -- Show ∫ y in K', y 0 = 0
  have hK'_mom : ∫ y in K', y 0 = 0 := by
    have h1 : ∫ y in K', y 0 = ∫ x in K, (φ x) 0 := by
      have hemb : MeasurableEmbedding φ := hφ_eq ▸ φ_homeo.measurableEmbedding
      exact hφ_mp.setIntegral_image_emb hemb (fun y => y 0) K
    rw [h1]
    have h2 : ∀ x, (φ x) 0 = dot u x - dot u c := fun x => by
      change T (-c + x) 0 = dot u x - dot u c
      rw [householder_apply_zero u hu, neg_add_eq_sub, dot_sub_right]
    simp_rw [h2]
    have hint_u : IntegrableOn (fun x => dot u x) K volume :=
      (dotCLM u).continuous.continuousOn.integrableOn_compact hcomp
    have hint_c : IntegrableOn (fun _ : Point (m + 1) => dot u c) K volume :=
      integrableOn_const hcomp.measure_lt_top.ne
    rw [integral_sub hint_u hint_c, setIntegral_const, smul_eq_mul,
      Measure.real, dot_centroid hcomp hpos u, sub_self]
  -- Fubini slicing via piFinSuccAbove 0
  let e : (Point (m + 1)) ≃ᵐ (ℝ × (Fin m → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
  have he_img_vol : ∀ S : Set (Point (m + 1)), MeasurableSet S →
      (volume.prod volume) (e '' S) = volume S := by
    intro S hS
    have hpre := he_mp.measure_preimage (e.measurableEmbedding.measurableSet_image.mpr hS).nullMeasurableSet
    rw [Set.preimage_image_eq _ e.injective] at hpre
    exact hpre.symm
  have he_cont : Continuous e := by
    change Continuous fun x : Point (m + 1) => (x 0, fun j : Fin m => x j.succ)
    exact (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)
  set E : Set (ℝ × (Fin m → ℝ)) := e '' K'
  have hE_comp : IsCompact E := hK'_comp.image he_cont
  have hE_meas : MeasurableSet E := hE_comp.measurableSet
  let slice : ℝ → Set (Fin m → ℝ) := fun t => Prod.mk t ⁻¹' E
  let A : ℝ → ℝ := fun t => (volume (slice t)).toReal
  have hslice_eq : ∀ t, slice t = {y : Fin m → ℝ | e.symm (t, y) ∈ K'} := by
    intro t
    ext y
    change (t, y) ∈ e '' K' ↔ e.symm (t, y) ∈ K'
    constructor
    · rintro ⟨x, hx, hxy⟩
      have : e.symm (t, y) = x := by rw [← hxy, e.symm_apply_apply]
      rwa [this]
    · intro h
      exact ⟨e.symm (t, y), h, e.apply_symm_apply (t, y)⟩
  have hslice_comp : ∀ t, IsCompact (slice t) := by
    intro t
    have hclosed : IsClosed (slice t) :=
      hE_comp.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : slice t ⊆ Prod.snd '' E := fun y hy => ⟨(t, y), hy, rfl⟩
    exact (hE_comp.image continuous_snd).of_isClosed_subset hclosed hsub
  have hA_meas : Measurable A :=
    (measurable_measure_prodMk_left hE_meas).ennreal_toReal
  -- Coordinate bound M for K'
  obtain ⟨M, hM_nn, hM_bdd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K', ∀ i : Fin (m + 1), |x i| ≤ M := by
    obtain ⟨C, hC⟩ := hK'_comp.isBounded.subset_closedBall (0 : Point (m + 1))
    refine ⟨max C 0, le_max_right C 0, fun x hx i => ?_⟩
    have h1 : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact h2.trans (h1.trans (le_max_left C 0))
  have hA_supp : ∀ t, M < |t| → A t = 0 := by
    intro t ht
    have hemp : slice t = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      rw [hslice_eq t] at hy
      have h0 : |(e.symm (t, y)) 0| ≤ M := hM_bdd (e.symm (t, y)) hy 0
      have heval : (e.symm (t, y)) 0 = t := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [heval] at h0
      linarith
    simp [A, hemp]
  have hA_bdd : ∃ C : ℝ, ∀ t, A t ≤ C := by
    refine ⟨(2 * M) ^ m, fun t => ?_⟩
    have hsub : slice t ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-M) M := by
      intro y hy j _
      rw [hslice_eq t] at hy
      have hj : |(e.symm (t, y)) j.succ| ≤ M := hM_bdd (e.symm (t, y)) hy j.succ
      have heval : (e.symm (t, y)) j.succ = y j := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [heval] at hj
      exact abs_le.mp hj
    have hvol_box : volume (Set.univ.pi fun _ : Fin m => Set.Icc (-M) M) =
        ENNReal.ofReal ((2 * M) ^ m) := by
      rw [MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by linarith)]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans_eq hvol_box)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  -- Fubini identities via integral_prod
  have hE_vol_eq : ∫ t, A t = (volume K').toReal := by
    have hint : Integrable (E.indicator fun _ : ℝ × (Fin m → ℝ) => (1 : ℝ)) (volume.prod volume) :=
      (integrableOn_const hE_comp.measure_lt_top.ne).integrable_indicator hE_meas
    have hfub := MeasureTheory.integral_prod (E.indicator fun _ : ℝ × (Fin m → ℝ) => (1 : ℝ)) hint
    have hlhs : ∫ p, E.indicator (fun _ => (1 : ℝ)) p ∂(volume.prod volume) = (volume K').toReal := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one, Measure.real]
      congr 1
      exact he_img_vol K' hK'_comp.measurableSet
    have hrhs : ∫ t, ∫ y, E.indicator (fun _ => (1 : ℝ)) (t, y) = ∫ t, A t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hind : (fun y => E.indicator (fun _ => (1 : ℝ)) (t, y)) =
          (slice t).indicator (fun _ => (1 : ℝ)) := by
        funext y
        by_cases hty : (t, y) ∈ E
        · rw [Set.indicator_of_mem hty, Set.indicator_of_mem (show y ∈ slice t from hty)]
        · rw [Set.indicator_of_notMem hty, Set.indicator_of_notMem (show y ∉ slice t from hty)]
      rw [hind, integral_indicator_const _ (hslice_comp t).measurableSet, smul_eq_mul, mul_one,
        Measure.real]
    linarith
  have hE_half_eq : ∫ t in Set.Iic (0 : ℝ), A t = (volume (K' ∩ {y | y 0 ≤ 0})).toReal := by
    set E_neg : Set (ℝ × (Fin m → ℝ)) := E ∩ {p | p.1 ≤ 0}
    have hE_neg_img : e '' (K' ∩ {y | y 0 ≤ 0}) = E_neg := by
      ext ⟨t, y⟩
      constructor
      · rintro ⟨x, ⟨hxK, hx0⟩, hxy⟩
        have ht : t = x 0 := (Prod.mk.inj hxy).1.symm
        exact ⟨⟨x, hxK, hxy⟩, show t ≤ 0 by rw [ht]; exact hx0⟩
      · rintro ⟨⟨x, hxK, hxy⟩, ht0⟩
        have ht : x 0 = t := (Prod.mk.inj hxy).1
        exact ⟨x, ⟨hxK, show x 0 ≤ 0 by rw [ht]; exact ht0⟩, hxy⟩
    have hK'_neg_meas : MeasurableSet (K' ∩ {y | y 0 ≤ 0}) :=
      hK'_comp.measurableSet.inter (isClosed_le (continuous_apply 0) continuous_const).measurableSet
    have hE_neg_meas : MeasurableSet E_neg :=
      hE_meas.inter (isClosed_le continuous_fst continuous_const).measurableSet
    have hE_neg_fin : (volume.prod volume) E_neg < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left) hE_comp.measure_lt_top
    have hint : Integrable (E_neg.indicator fun _ : ℝ × (Fin m → ℝ) => (1 : ℝ)) (volume.prod volume) :=
      (integrableOn_const hE_neg_fin.ne).integrable_indicator hE_neg_meas
    have hfub := MeasureTheory.integral_prod (E_neg.indicator fun _ : ℝ × (Fin m → ℝ) => (1 : ℝ)) hint
    have hlhs : ∫ p, E_neg.indicator (fun _ => (1 : ℝ)) p ∂(volume.prod volume) =
        (volume (K' ∩ {y | y 0 ≤ 0})).toReal := by
      rw [integral_indicator_const _ hE_neg_meas, smul_eq_mul, mul_one, Measure.real, ← hE_neg_img]
      congr 1
      exact he_img_vol (K' ∩ {y | y 0 ≤ 0}) hK'_neg_meas
    have hrhs : ∫ t, ∫ y, E_neg.indicator (fun _ => (1 : ℝ)) (t, y) =
        ∫ t in Set.Iic (0 : ℝ), A t := by
      rw [← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ≤ 0
      · rw [Set.indicator_of_mem (show t ∈ Set.Iic (0 : ℝ) from ht)]
        have hind : (fun y => E_neg.indicator (fun _ => (1 : ℝ)) (t, y)) =
            (slice t).indicator (fun _ => (1 : ℝ)) := by
          funext y
          by_cases hty : (t, y) ∈ E
          · rw [Set.indicator_of_mem (show (t, y) ∈ E_neg from ⟨hty, ht⟩),
              Set.indicator_of_mem (show y ∈ slice t from hty)]
          · rw [Set.indicator_of_notMem (show (t, y) ∉ E_neg from fun h => hty h.1),
              Set.indicator_of_notMem (show y ∉ slice t from hty)]
        rw [hind, integral_indicator_const _ (hslice_comp t).measurableSet, smul_eq_mul, mul_one,
          Measure.real]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Iic (0 : ℝ) from ht)]
        have hind : (fun y => E_neg.indicator (fun _ => (1 : ℝ)) (t, y)) = fun _ => 0 := by
          funext y
          rw [Set.indicator_of_notMem (show (t, y) ∉ E_neg from fun h => ht h.2)]
        rw [hind, integral_zero]
    linarith
  have hE_mom_eq : ∫ t, t * A t = 0 := by
    have hint : Integrable (E.indicator fun p : ℝ × (Fin m → ℝ) => p.1) (volume.prod volume) :=
      (continuous_fst.continuousOn.integrableOn_compact hE_comp).integrable_indicator hE_meas
    have hfub := MeasureTheory.integral_prod (E.indicator fun p : ℝ × (Fin m → ℝ) => p.1) hint
    have hlhs : ∫ p, E.indicator (fun p : ℝ × (Fin m → ℝ) => p.1) p ∂(volume.prod volume) =
        ∫ y in K', y 0 := by
      rw [integral_indicator hE_meas]
      exact he_mp.setIntegral_image_emb e.measurableEmbedding (fun p : ℝ × (Fin m → ℝ) => p.1) K'
    have hrhs : ∫ t, ∫ y, E.indicator (fun p : ℝ × (Fin m → ℝ) => p.1) (t, y) = ∫ t, t * A t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hind : (fun y => E.indicator (fun p : ℝ × (Fin m → ℝ) => p.1) (t, y)) =
          (slice t).indicator (fun _ => t) := by
        funext y
        by_cases hty : (t, y) ∈ E
        · rw [Set.indicator_of_mem hty, Set.indicator_of_mem (show y ∈ slice t from hty)]
        · rw [Set.indicator_of_notMem hty, Set.indicator_of_notMem (show y ∉ slice t from hty)]
      rw [hind, integral_indicator_const _ (hslice_comp t).measurableSet, smul_eq_mul,
        Measure.real, mul_comm]
    linarith [hK'_mom]
  -- Brunn-Minkowski concavity of t ↦ (A t)^(1/m) on {t | 0 < A t}
  have hA_conc : ConcaveOn ℝ {t | 0 < A t} (fun t => (A t) ^ (1 / (m : ℝ))) := by
    have hstep : ∀ t₀ t₁ : ℝ, 0 < A t₀ → 0 < A t₁ →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a * (A t₀) ^ (1 / (m : ℝ)) + b * (A t₁) ^ (1 / (m : ℝ)) ≤
            (A (a * t₀ + b * t₁)) ^ (1 / (m : ℝ)) := by
      intro t₀ t₁ h0 h1 a b ha hb hab
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simp
      · by_cases hb0 : b = 0
        · subst hb0
          have ha1 : a = 1 := by linarith
          subst ha1
          simp
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hne0 : (slice t₀).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            simp [A, hemp] at h0
          have hne1 : (slice t₁).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            simp [A, hemp] at h1
          have hsub : a • slice t₀ + b • slice t₁ ⊆ slice (a * t₀ + b * t₁) := by
            rintro z ⟨_, ⟨y₀, hy₀, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, rfl⟩
            rw [hslice_eq] at hy₀ hy₁ ⊢
            change e.symm (a * t₀ + b * t₁, a • y₀ + b • y₁) ∈ K'
            have hlin : e.symm (a * t₀ + b * t₁, a • y₀ + b • y₁) =
                a • e.symm (t₀, y₀) + b • e.symm (t₁, y₁) := by
              funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [hlin]
            exact hK'_conv hy₀ hy₁ ha hb hab
          have hbm := hBM ((hslice_comp t₀).smul a) ((hslice_comp t₁).smul b)
            (hne0.smul_set) (hne1.smul_set)
          have hvol_smul : ∀ (c : ℝ) (hc : 0 < c) (S : Set (Fin m → ℝ)),
              (volume (c • S)).toReal ^ (1 / (m : ℝ)) = c * (volume S).toReal ^ (1 / (m : ℝ)) := by
            intro c hc S
            rw [Measure.addHaar_smul_of_nonneg volume hc.le S, Module.finrank_fin_fun,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
              Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
              ← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_one_div_cancel hm_pos.ne',
              Real.rpow_one]
          rw [hvol_smul a ha_pos, hvol_smul b hb_pos] at hbm
          have hmono : (volume (a • slice t₀ + b • slice t₁)).toReal ^ (1 / (m : ℝ)) ≤
              (A (a * t₀ + b * t₁)) ^ (1 / (m : ℝ)) := by
            apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ (by positivity)
            exact ENNReal.toReal_mono (hslice_comp _).measure_lt_top.ne (measure_mono hsub)
          exact hbm.trans hmono
    refine ⟨?_, fun t₀ ht₀ t₁ ht₁ a b ha hb hab => hstep t₀ t₁ ht₀ ht₁ a b ha hb hab⟩
    intro t₀ ht₀ t₁ ht₁ a b ha hb hab
    have hle := hstep t₀ t₁ ht₀ ht₁ a b ha hb hab
    have hlhs_pos : 0 < a * (A t₀) ^ (1 / (m : ℝ)) + b * (A t₁) ^ (1 / (m : ℝ)) := by
      have hp0 : 0 < (A t₀) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos ht₀ _
      have hp1 : 0 < (A t₁) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos ht₁ _
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [mul_pos ha_pos hp0, mul_nonneg hb hp1.le]
    have hrhs_pos : 0 < (A (a * t₀ + b * t₁)) ^ (1 / (m : ℝ)) := lt_of_lt_of_le hlhs_pos hle
    by_contra hnot
    have h0 : A (a * t₀ + b * t₁) = 0 :=
      le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
    rw [h0, Real.zero_rpow (one_div_ne_zero hm_pos.ne')] at hrhs_pos
    exact lt_irrefl 0 hrhs_pos
  -- Apply 1D Grunbaum theorem
  have h1d := grunbaum_1d hm hM_nn hA_meas (fun _ => ENNReal.toReal_nonneg) hA_supp hA_bdd
    hA_conc (by rw [hE_vol_eq, hK'_vol]; exact hvol_pos) hE_mom_eq
  rw [hE_half_eq, hE_vol_eq, ← hhalf_vol, hK'_vol] at h1d
  exact h1d


/-! ### Section 5: Center-of-Gravity Algorithm in the Klein Ball and Proof of H1 -/

private lemma grunbaum {d : ℕ} (hd : 2 ≤ d) {K : Set (Point d)}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hpos : 0 < volume K)
    {g : Point d} (hg : g ≠ 0) :
    (volume (K ∩ {x | dot g x ≤ dot g (centroid K)})).toReal ≤
      (1 - (Real.exp 1)⁻¹) * (volume K).toReal := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 0 < m := by omega
  exact grunbaum_of_bm hm (brunn_minkowski_compact hm) hconv hcomp hpos hg

private lemma centroid_dot_lt_one {d : ℕ} {r : ℝ} (hr : 0 < r) {K : Set (Point d)}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ kleinBall d r) (hK_pos : 0 < volume K) :
    dot (centroid K) (centroid K) < 1 := by
  set c : Point d := centroid K
  have hfin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hvol_pos : 0 < (volume K).toReal := ENNReal.toReal_pos hK_pos.ne' hfin
  have htanh_pos : 0 < Real.tanh r := tanh_pos_of_pos hr
  have htanh_lt : Real.tanh r < 1 := tanh_lt_one r
  have hle_on : ∀ x ∈ K, dot c x ≤ Real.sqrt (dot c c) * Real.tanh r := by
    intro x hx
    have hxball : dot x x ≤ (Real.tanh r) ^ 2 := hK_sub hx
    have hsqrt_x : Real.sqrt (dot x x) ≤ Real.tanh r := by
      rw [← Real.sqrt_sq htanh_pos.le]
      exact Real.sqrt_le_sqrt hxball
    calc
      dot c x ≤ |dot c x| := le_abs_self _
      _ ≤ Real.sqrt (dot c c) * Real.sqrt (dot x x) := dot_abs_le c x
      _ ≤ Real.sqrt (dot c c) * Real.tanh r :=
        mul_le_mul_of_nonneg_left hsqrt_x (Real.sqrt_nonneg _)
  have hint_l : IntegrableOn (fun x => dot c x) K volume :=
    (dotCLM c).continuous.continuousOn.integrableOn_compact hK_comp
  have hint_r : IntegrableOn (fun _ : Point d => Real.sqrt (dot c c) * Real.tanh r) K volume :=
    integrableOn_const hK_comp.measure_lt_top.ne
  have hint_le : ∫ x in K, dot c x ≤ ∫ _ in K, Real.sqrt (dot c c) * Real.tanh r :=
    setIntegral_mono_on hint_l hint_r hK_comp.measurableSet hle_on
  rw [← dot_centroid hK_comp hK_pos c, setIntegral_const, smul_eq_mul, Measure.real] at hint_le
  have hdot_le : dot c c ≤ Real.sqrt (dot c c) * Real.tanh r :=
    le_of_mul_le_mul_left hint_le hvol_pos
  have hsqrt_le : Real.sqrt (dot c c) ≤ Real.tanh r := by
    by_cases h0 : Real.sqrt (dot c c) = 0
    · linarith
    · have hpos : 0 < Real.sqrt (dot c c) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq : Real.sqrt (dot c c) * Real.sqrt (dot c c) ≤ Real.sqrt (dot c c) * Real.tanh r := by
        rwa [Real.mul_self_sqrt (dot_self_nonneg c)]
      exact le_of_mul_le_mul_left hsq hpos
  have hcc_le : dot c c ≤ (Real.tanh r) ^ 2 := by
    have hsq : (Real.sqrt (dot c c)) ^ 2 ≤ (Real.tanh r) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (dot_self_nonneg c)] at hsq
  have htanh_sq : (Real.tanh r) ^ 2 < 1 := by nlinarith
  exact lt_of_le_of_lt hcc_le htanh_sq

private def feasibleSet (d : ℕ) (r : ℝ) (hist : List (Reply d)) : Set (Point d) :=
  {u | u ∈ kleinBall d r ∧ ∀ rep ∈ hist, dot rep.2.2 u ≤ dot rep.2.2 (klein rep.1)}

private lemma feasibleSet_nil (d : ℕ) (r : ℝ) : feasibleSet d r [] = kleinBall d r := by
  ext u; simp [feasibleSet]

private lemma feasibleSet_append_singleton (d : ℕ) (r : ℝ) (hist : List (Reply d))
    (x : Point d) (val : ℝ) (g : Point d) :
    feasibleSet d r (hist ++ [(x, val, g)]) =
      feasibleSet d r hist ∩ {u | dot g u ≤ dot g (klein x)} := by
  ext u
  simp only [feasibleSet, List.mem_append, List.mem_singleton, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hall⟩
    exact ⟨⟨hu, fun rep hrep => hall rep (Or.inl hrep)⟩, hall (x, val, g) (Or.inr rfl)⟩
  · rintro ⟨⟨hu, hall⟩, hlast⟩
    refine ⟨hu, fun rep hrep => ?_⟩
    rcases hrep with h1 | rfl
    · exact hall rep h1
    · exact hlast

private lemma feasibleSet_subset_kleinBall (d : ℕ) (r : ℝ) (hist : List (Reply d)) :
    feasibleSet d r hist ⊆ kleinBall d r :=
  fun _ hu => hu.1

private lemma convex_feasibleSet (d : ℕ) (r : ℝ) (hist : List (Reply d)) :
    Convex ℝ (feasibleSet d r hist) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_kleinBall d r hu.1 hv.1 ha hb hab, fun rep hrep => ?_⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right]
  have h1 := hu.2 rep hrep
  have h2 := hv.2 rep hrep
  have hm1 : a * dot rep.2.2 u ≤ a * dot rep.2.2 (klein rep.1) := mul_le_mul_of_nonneg_left h1 ha
  have hm2 : b * dot rep.2.2 v ≤ b * dot rep.2.2 (klein rep.1) := mul_le_mul_of_nonneg_left h2 hb
  calc
    a * dot rep.2.2 u + b * dot rep.2.2 v
        ≤ a * dot rep.2.2 (klein rep.1) + b * dot rep.2.2 (klein rep.1) := add_le_add hm1 hm2
    _ = (a + b) * dot rep.2.2 (klein rep.1) := by ring
    _ = dot rep.2.2 (klein rep.1) := by rw [hab, one_mul]

private lemma isCompact_feasibleSet (d : ℕ) (r : ℝ) (hist : List (Reply d)) :
    IsCompact (feasibleSet d r hist) := by
  have hclosed_half :
      IsClosed {u : Point d | ∀ rep ∈ hist, dot rep.2.2 u ≤ dot rep.2.2 (klein rep.1)} := by
    have heq : {u : Point d | ∀ rep ∈ hist, dot rep.2.2 u ≤ dot rep.2.2 (klein rep.1)} =
        ⋂ rep ∈ hist, {u : Point d | dot rep.2.2 u ≤ dot rep.2.2 (klein rep.1)} := by
      ext u; simp
    rw [heq]
    exact isClosed_biInter fun rep _ =>
      isClosed_le (dotCLM rep.2.2).continuous continuous_const
  have heq : feasibleSet d r hist =
      kleinBall d r ∩ {u : Point d | ∀ rep ∈ hist, dot rep.2.2 u ≤ dot rep.2.2 (klein rep.1)} := by
    ext u; rfl
  rw [heq]
  exact (isCompact_kleinBall d r).inter_right hclosed_half

private noncomputable def cogAlgorithm (d : ℕ) (r : ℝ) (hist : List (Reply d)) : Point d :=
  if 0 < volume (feasibleSet d r hist) then
    hyper (centroid (feasibleSet d r hist))
  else
    0

private lemma query_budget_bounds {d : ℕ} {r ε : ℝ} (hd : 2 ≤ d) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let factor := curvatureFactor r * (d : ℝ)
    let N := Nat.ceil (23 * factor * Real.log (1 / ε))
    let α := (ε / 4) * Real.exp (-3 * r)
    (N : ℝ) ≤ 25 * factor * Real.log (1 / ε) ∧
      (1 - (Real.exp 1)⁻¹) ^ N < α ^ d := by
  intro factor N α
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h2_le : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h2_le
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (by linarith) hlog_ge
  have hcf1 : 1 < curvatureFactor r := curvatureFactor_gt_one hr
  have hcfr : r < curvatureFactor r := curvatureFactor_gt_self hr
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac_gt : (2 : ℝ) < factor := by
    show 2 < curvatureFactor r * (d : ℝ)
    nlinarith
  have hfl_gt : (1 : ℝ) < factor * Real.log (1 / ε) := by
    have h1 : (2 : ℝ) * 0.693 < factor * Real.log (1 / ε) := by
      have : (0.693 : ℝ) < Real.log (1 / ε) := lt_of_lt_of_le hlog2 hlog_ge
      nlinarith
    linarith
  have hfl_pos : 0 < factor * Real.log (1 / ε) := by linarith
  have hN_le : (N : ℝ) ≤ 25 * factor * Real.log (1 / ε) := by
    have hceil : (N : ℝ) < 23 * factor * Real.log (1 / ε) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨hN_le, ?_⟩
  have hN_ge : 23 * factor * Real.log (1 / ε) ≤ (N : ℝ) := Nat.le_ceil _
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1_sub_nn : 0 ≤ 1 - (Real.exp 1)⁻¹ := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have h1_sub_exp : 1 - (Real.exp 1)⁻¹ ≤ Real.exp (-(Real.exp 1)⁻¹) := by
    have := Real.add_one_le_exp (-(Real.exp 1)⁻¹)
    linarith
  have hpow_le : (1 - (Real.exp 1)⁻¹) ^ N ≤ Real.exp (-(N : ℝ) * (Real.exp 1)⁻¹) := by
    calc
      (1 - (Real.exp 1)⁻¹) ^ N ≤ (Real.exp (-(Real.exp 1)⁻¹)) ^ N :=
        pow_le_pow_left₀ h1_sub_nn h1_sub_exp N
      _ = Real.exp ((N : ℝ) * -(Real.exp 1)⁻¹) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-(N : ℝ) * (Real.exp 1)⁻¹) := by ring_nf
  have hα_pos : 0 < α := mul_pos (by linarith) (Real.exp_pos (-3 * r))
  have hα_pow : α ^ d = Real.exp ((d : ℝ) * Real.log α) := by
    rw [Real.exp_nat_mul, Real.exp_log hα_pos]
  have hlog_α : -Real.log α = Real.log (1 / ε) + 2 * Real.log 2 + 3 * r := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      ring
    have h1eps : Real.log (1 / ε) = -Real.log ε := by
      rw [Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
    have hcalc : Real.log α = Real.log ε - Real.log 4 - 3 * r := by
      simp only [α]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_div hε0.ne' (by norm_num), Real.log_exp]
      ring
    linarith [h4, h1eps, hcalc]
  have hneg_log_le : -Real.log α ≤ 8 * curvatureFactor r * Real.log (1 / ε) := by
    have hpart1 : Real.log (1 / ε) + 2 * Real.log 2 ≤ 3 * curvatureFactor r * Real.log (1 / ε) := by
      have : Real.log (1 / ε) + 2 * Real.log 2 ≤ 3 * Real.log (1 / ε) := by linarith
      nlinarith
    have hpart2 : 3 * r ≤ 5 * curvatureFactor r * Real.log (1 / ε) := by
      have h0693 : (0.693 : ℝ) < Real.log (1 / ε) := lt_of_lt_of_le hlog2 hlog_ge
      have h3le : (3 : ℝ) ≤ 5 * Real.log (1 / ε) := by linarith
      have hmul : 3 * curvatureFactor r ≤ (5 * Real.log (1 / ε)) * curvatureFactor r :=
        mul_le_mul_of_nonneg_right h3le (by linarith)
      linarith
    linarith [hlog_α, hpart1, hpart2]
  have hstrict_exp : -(N : ℝ) * (Real.exp 1)⁻¹ < (d : ℝ) * Real.log α := by
    have h1 : (d : ℝ) * (-Real.log α) ≤ 8 * factor * Real.log (1 / ε) := by
      have := mul_le_mul_of_nonneg_left hneg_log_le (by positivity : (0 : ℝ) ≤ (d : ℝ))
      have heq : (d : ℝ) * (8 * curvatureFactor r * Real.log (1 / ε)) =
          8 * factor * Real.log (1 / ε) := by simp only [factor]; ring
      linarith
    have h2 : (8 * factor * Real.log (1 / ε)) * Real.exp 1 < (N : ℝ) := by
      have hmul : (8 * factor * Real.log (1 / ε)) * Real.exp 1 <
          (8 * factor * Real.log (1 / ε)) * 2.72 :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
      linarith [hmul, hN_ge, hfl_pos]
    have h3 : 8 * factor * Real.log (1 / ε) < (N : ℝ) * (Real.exp 1)⁻¹ := by
      have := (lt_div_iff₀ hexp_pos).mpr h2
      rwa [div_eq_mul_inv] at this
    linarith
  calc
    (1 - (Real.exp 1)⁻¹) ^ N ≤ Real.exp (-(N : ℝ) * (Real.exp 1)⁻¹) := hpow_le
    _ < Real.exp ((d : ℝ) * Real.log α) := Real.exp_lt_exp.mpr hstrict_exp
    _ = α ^ d := hα_pow.symm

private lemma solvesWithin_cog {d : ℕ} {r ε : ℝ} (hd : 2 ≤ d) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let factor := curvatureFactor r * (d : ℝ)
    let N := Nat.ceil (23 * factor * Real.log (1 / ε))
    (N : ℝ) ≤ 25 * factor * Real.log (1 / ε) ∧ SolvesWithin d r ε N := by
  intro factor N
  obtain ⟨hN_le, hpow_lt⟩ := query_budget_bounds hd hr hε0 hε1
  refine ⟨hN_le, cogAlgorithm d r, ?_⟩
  intro f minimizer oracle hf horacle
  by_contra hfail
  push Not at hfail
  set α : ℝ := (ε / 4) * Real.exp (-3 * r)
  have hα_pos : 0 < α := mul_pos (by linarith) (Real.exp_pos (-3 * r))
  have hα_lt : α < 1 / 2 := by
    have : Real.exp (-3 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    show (ε / 4) * Real.exp (-3 * r) < 1 / 2
    nlinarith
  set ustar : Point d := klein minimizer
  have hustar_mem : ustar ∈ kleinBall d r := (mem_kleinBall_iff hr minimizer).mpr hf.1
  let Sα : Set (Point d) := (fun v : Point d => (1 - α) • ustar + α • v) '' kleinBall d r
  have hSα_vol : volume Sα = ENNReal.ofReal (α ^ d) * volume (kleinBall d r) := by
    have heq : Sα = (fun w : Point d => (1 - α) • ustar + w) '' (α • kleinBall d r) := by
      ext z
      simp only [Sα, Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨α • v, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [heq, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hα_pos.le (kleinBall d r), Module.finrank_fin_fun]
  have hB0_pos : 0 < volume (kleinBall d r) := volume_kleinBall_pos hr
  have hB0_fin : volume (kleinBall d r) ≠ ⊤ := (isCompact_kleinBall d r).measure_lt_top.ne
  have hSα_pos : 0 < volume Sα := by
    rw [hSα_vol]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hα_pos d)).ne' hB0_pos.ne'
  let hist : ℕ → List (Reply d) := history (cogAlgorithm d r) f oracle
  let K : ℕ → Set (Point d) := fun k => feasibleSet d r (hist k)
  let x : ℕ → Point d := fun k => cogAlgorithm d r (hist k)
  let g : ℕ → Point d := fun k => oracle (x k)
  have hK_succ : ∀ k, K (k + 1) = K k ∩ {u | dot (g k) u ≤ dot (g k) (klein (x k))} := fun k => by
    change feasibleSet d r (hist k ++ [(x k, f (x k), g k)]) = _
    exact feasibleSet_append_singleton d r (hist k) (x k) (f (x k)) (g k)
  -- Show Sα ⊆ K k for all k ≤ N
  have hSα_sub : ∀ k ≤ N, Sα ⊆ K k := by
    intro k
    induction k with
    | zero =>
      intro _
      change Sα ⊆ feasibleSet d r []
      rw [feasibleSet_nil]
      rintro _ ⟨v, hv, rfl⟩
      exact convex_kleinBall d r hustar_mem hv (by linarith) hα_pos.le (by ring)
    | succ k ih =>
      intro hkN
      have hk : k ≤ N := Nat.le_of_succ_le hkN
      rw [hK_succ k]
      refine Set.subset_inter (ih hk) ?_
      rintro w ⟨v, hv, rfl⟩
      have hprog := klein_homothety_progress hr hε0 hε1 hf hv
      have hw_lt : dot ((1 - α) • ustar + α • v) ((1 - α) • ustar + α • v) < 1 := hprog.1
      have hfw : f (hyper ((1 - α) • ustar + α • v)) - f minimizer ≤ ε * r := hprog.2
      have hfx : ε * r < f (x k) - f minimizer := hfail k hk
      change dot (g k) ((1 - α) • ustar + α • v) ≤ dot (g k) (klein (x k))
      by_contra hgt
      push Not at hgt
      have hcut := subgradient_klein_cut (horacle (x k)) (hyper ((1 - α) • ustar + α • v))
        (by rw [klein_hyper hw_lt]; exact hgt.le)
      linarith
  -- Show volume decay by induction for all k ≤ N
  have hvol_decay : ∀ k ≤ N,
      (volume (K k)).toReal ≤ (1 - (Real.exp 1)⁻¹) ^ k * (volume (kleinBall d r)).toReal := by
    intro k
    induction k with
    | zero =>
      intro _
      change (volume (feasibleSet d r [])).toReal ≤ _
      rw [feasibleSet_nil, pow_zero, one_mul]
    | succ k ih =>
      intro hkN
      have hk : k ≤ N := Nat.le_of_succ_le hkN
      have hKk_pos : 0 < volume (K k) := lt_of_lt_of_le hSα_pos (measure_mono (hSα_sub k hk))
      have hgk_ne : g k ≠ 0 := by
        intro h0
        have hsub0 : IsSubgradient f (x k) 0 := by
          have hgdef : oracle (x k) = 0 := h0
          rw [← hgdef]
          exact horacle (x k)
        have hmin := subgradient_zero_minimizer hsub0 minimizer
        have hfx : ε * r < f (x k) - f minimizer := hfail k hk
        have hεr : 0 < ε * r := mul_pos hε0 hr
        linarith
      have hxk_eq : x k = hyper (centroid (K k)) := by
        change cogAlgorithm d r (hist k) = _
        unfold cogAlgorithm
        rw [if_pos hKk_pos]
      have hklein_xk : klein (x k) = centroid (K k) := by
        rw [hxk_eq]
        exact klein_hyper (centroid_dot_lt_one hr (isCompact_feasibleSet d r (hist k))
          (feasibleSet_subset_kleinBall d r (hist k)) hKk_pos)
      have hgrun : (volume (K (k + 1))).toReal ≤ (1 - (Real.exp 1)⁻¹) * (volume (K k)).toReal := by
        rw [hK_succ k, hklein_xk]
        exact grunbaum hd (convex_feasibleSet d r (hist k)) (isCompact_feasibleSet d r (hist k))
          hKk_pos hgk_ne
      have h1_sub_nn : 0 ≤ 1 - (Real.exp 1)⁻¹ := by
        have h1 : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
        linarith
      calc
        (volume (K (k + 1))).toReal ≤ (1 - (Real.exp 1)⁻¹) * (volume (K k)).toReal := hgrun
        _ ≤ (1 - (Real.exp 1)⁻¹) * ((1 - (Real.exp 1)⁻¹) ^ k * (volume (kleinBall d r)).toReal) :=
          mul_le_mul_of_nonneg_left (ih hk) h1_sub_nn
        _ = (1 - (Real.exp 1)⁻¹) ^ (k + 1) * (volume (kleinBall d r)).toReal := by
          rw [pow_succ']; ring
  -- Derive volume contradiction at k = N
  have hSα_le_KN : (volume Sα).toReal ≤ (volume (K N)).toReal :=
    ENNReal.toReal_mono (isCompact_feasibleSet d r (hist N)).measure_lt_top.ne
      (measure_mono (hSα_sub N le_rfl))
  have hSα_real : (volume Sα).toReal = α ^ d * (volume (kleinBall d r)).toReal := by
    rw [hSα_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hB0_real_pos : 0 < (volume (kleinBall d r)).toReal := ENNReal.toReal_pos hB0_pos.ne' hB0_fin
  have hineq : α ^ d * (volume (kleinBall d r)).toReal ≤
      (1 - (Real.exp 1)⁻¹) ^ N * (volume (kleinBall d r)).toReal :=
    (hSα_real ▸ hSα_le_KN).trans (hvol_decay N le_rfl)
  have hα_le : α ^ d ≤ (1 - (Real.exp 1)⁻¹) ^ N := le_of_mul_le_mul_right hineq hB0_real_pos
  linarith

end OMA.P_arxiv_2306_02959_R1_H1

theorem OMA.solution : OMA.R_arxiv_2306_02959_R1.H1 := by
  refine ⟨25, by norm_num, fun d r hd hr ε hε0 hε1 => ?_⟩
  exact ⟨Nat.ceil (23 * (OMA.S_arxiv_2306_02959.curvatureFactor r * (d : ℝ)) * Real.log (1 / ε)),
    OMA.P_arxiv_2306_02959_R1_H1.solvesWithin_cog hd hr hε0 hε1⟩
