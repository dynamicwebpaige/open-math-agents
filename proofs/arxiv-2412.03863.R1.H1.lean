import OMAReductions.R_arxiv_2412_03863_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of Hypothesis H1 (Nagel's conjecture for all `k ≥ 3`)

We prove `OMA.R_arxiv_2412_03863_R1.H1`: for every `k ≥ 3` and every union-closed
family `F` containing `∅` with `|F| > 2^(k-1) + 1` and ground set of size at least `k`,
there exist `k` elements each appearing in at least `|F| / (2^(k-1) + 1)` sets of `F`.

The proof combines:
1. A two-variable binary entropy inequality `h(xy) ≥ (7/10) (x h(y) + y h(x))` on `[0, 1]`,
   proved via concavity of `u ↦ e^u h(e^{-u})` and monotonicity of `u ↦ F(2u) - (7/5) F(u)`.
2. Gilmer's entropic expansion on the projection family `G = {A \ B : A ∈ F}` weighted by
   fiber sizes (`1 ≤ f_S ≤ 2^(k-1)`), proved by elementary induction on the residual ground set
   `R = U \ B`.
3. Knill's minimal hitting-set argument on `F \ {A : A ⊆ B}`, yielding `|G| ≥ 2^(2^(k-1) + 1)`.
4. A chord bound on `x log x` over `[1, 2^(k-1)]` showing `log |G| - H(Y) ≤ c₀ - 1 - log c₀`,
   which contradicts the entropic expansion for every `k ≥ 3`.
-/

namespace NagelH1

open OMA.R_arxiv_2412_03863_R1

/-! ### Section 1: Binary entropy and the two-variable product inequality -/

noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

lemma binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x := by
  unfold binEnt
  exact add_nonneg (Real.negMulLog_nonneg hx0 hx1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma concaveOn_binEnt : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := Real.concaveOn_negMulLog.2 (show (0 : ℝ) ≤ x from hx.1) (show (0 : ℝ) ≤ y from hy.1)
    ha hb hab
  have h2 := Real.concaveOn_negMulLog.2 (show (0 : ℝ) ≤ 1 - x by linarith [hx.2])
    (show (0 : ℝ) ≤ 1 - y by linarith [hy.2]) ha hb hab
  have hlin : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc
      a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  simp only [smul_eq_mul, binEnt] at h1 h2 ⊢
  rw [hlin] at h2
  linarith

lemma negMulLog_add_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a + b) + (a + b) * binEnt (a / (a + b)) := by
  by_cases hs : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, binEnt]
  · have h1 : (a + b) * (a / (a + b)) = a := by field_simp [hs]
    have h2 : (a + b) * (1 - a / (a + b)) = b := by field_simp [hs]; ring
    calc
      Real.negMulLog a + Real.negMulLog b
          = Real.negMulLog ((a + b) * (a / (a + b))) +
              Real.negMulLog ((a + b) * (1 - a / (a + b))) := by rw [h1, h2]
      _ = (a / (a + b)) * Real.negMulLog (a + b) + (a + b) * Real.negMulLog (a / (a + b)) +
            ((1 - a / (a + b)) * Real.negMulLog (a + b) +
              (a + b) * Real.negMulLog (1 - a / (a + b))) := by
            rw [Real.negMulLog_mul, Real.negMulLog_mul]
      _ = Real.negMulLog (a + b) + (a + b) * binEnt (a / (a + b)) := by
            unfold binEnt
            ring

noncomputable def F_aux (u : ℝ) : ℝ :=
  Real.exp u * binEnt (Real.exp (-u))

lemma F_aux_zero : F_aux 0 = 0 := by
  simp [F_aux, binEnt_one]

lemma continuous_F_aux : Continuous F_aux := by
  unfold F_aux binEnt
  fun_prop

lemma hasDerivAt_F_aux {u : ℝ} (hu : 0 < u) :
    HasDerivAt F_aux (-Real.exp u * Real.log (1 - Real.exp (-u))) u := by
  have he_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have he_lt : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1e_pos : 0 < 1 - Real.exp (-u) := by linarith
  have h_neg_exp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-u)) u :=
    ((hasDerivAt_neg u).exp).congr_deriv (by ring)
  have h_sub_exp : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-u)) u :=
    (h_neg_exp.const_sub 1).congr_deriv (by ring)
  have h_t1 : HasDerivAt (fun t => Real.negMulLog (Real.exp (-t)))
      ((-Real.log (Real.exp (-u)) - 1) * (-Real.exp (-u))) u := by
    refine ((h_neg_exp.fun_neg).fun_mul (h_neg_exp.log he_pos.ne')).congr_deriv ?_
    field_simp [he_pos.ne']
    ring
  have h_t2 : HasDerivAt (fun t => Real.negMulLog (1 - Real.exp (-t)))
      ((-Real.log (1 - Real.exp (-u)) - 1) * Real.exp (-u)) u := by
    refine ((h_sub_exp.fun_neg).fun_mul (h_sub_exp.log h1e_pos.ne')).congr_deriv ?_
    field_simp [h1e_pos.ne']
    ring
  have h_bin : HasDerivAt (fun t => binEnt (Real.exp (-t)))
      ((-Real.log (Real.exp (-u)) - 1) * (-Real.exp (-u)) +
        (-Real.log (1 - Real.exp (-u)) - 1) * Real.exp (-u)) u :=
    h_t1.fun_add h_t2
  have h_prod : HasDerivAt F_aux
      (Real.exp u * binEnt (Real.exp (-u)) +
        Real.exp u * ((-Real.log (Real.exp (-u)) - 1) * (-Real.exp (-u)) +
          (-Real.log (1 - Real.exp (-u)) - 1) * Real.exp (-u))) u :=
    (Real.hasDerivAt_exp u).fun_mul h_bin
  refine h_prod.congr_deriv ?_
  unfold binEnt Real.negMulLog
  rw [Real.log_exp]
  ring

lemma hasDerivAt_F_aux_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t => -Real.exp t * Real.log (1 - Real.exp (-t)))
      (-Real.exp u * (Real.log (1 - Real.exp (-u)) + Real.exp (-u) / (1 - Real.exp (-u)))) u := by
  have he_lt : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1e_pos : 0 < 1 - Real.exp (-u) := by linarith
  have h_neg_exp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-u)) u :=
    ((hasDerivAt_neg u).exp).congr_deriv (by ring)
  have h_sub_exp : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-u)) u :=
    (h_neg_exp.const_sub 1).congr_deriv (by ring)
  have h_log : HasDerivAt (fun t => Real.log (1 - Real.exp (-t)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    h_sub_exp.log h1e_pos.ne'
  have h_prod := (Real.hasDerivAt_exp u).fun_neg.fun_mul h_log
  refine h_prod.congr_deriv ?_
  ring

lemma concaveOn_F_aux : ConcaveOn ℝ (Set.Ici (0 : ℝ)) F_aux := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) continuous_F_aux.continuousOn
    (f' := fun t => -Real.exp t * Real.log (1 - Real.exp (-t)))
    (f'' := fun t => -Real.exp t * (Real.log (1 - Real.exp (-t)) +
      Real.exp (-t) / (1 - Real.exp (-t)))) ?_ ?_ ?_
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    exact (hasDerivAt_F_aux hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    exact (hasDerivAt_F_aux_deriv hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    have he_lt : Real.exp (-u) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have h1e_pos : 0 < 1 - Real.exp (-u) := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e_pos)
    rw [Real.log_inv] at hlog
    have hinv : (1 - Real.exp (-u))⁻¹ - 1 = Real.exp (-u) / (1 - Real.exp (-u)) := by
      field_simp [h1e_pos.ne']
      ring
    rw [hinv] at hlog
    have hsum : 0 ≤ Real.log (1 - Real.exp (-u)) + Real.exp (-u) / (1 - Real.exp (-u)) := by
      linarith
    have hexp : 0 < Real.exp u := Real.exp_pos u
    nlinarith

lemma p_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ -2 * Real.log (1 + x) - (2 - 7 / 5 * x) * Real.log (1 - x) := by
  let q : ℝ → ℝ := fun t => 7 / 5 - 2 / (1 + t) + (3 / 5) / (1 - t) + 7 / 5 * Real.log (1 - t)
  let p : ℝ → ℝ := fun t => -2 * Real.log (1 + t) - (2 - 7 / 5 * t) * Real.log (1 - t)
  have hq_cont : ContinuousOn q (Set.Icc 0 x) := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    refine (((continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.add continuousAt_id) ht1)).add
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) ht2)).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log ht2))).continuousWithinAt
  have hq_mono : MonotoneOn q (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hq_cont
      (f' := fun t => 2 / (1 + t) ^ 2 + (3 / 5) / (1 - t) ^ 2 - (7 / 5) / (1 - t)) ?_ ?_
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => 1 + s) 1 t :=
        ((hasDerivAt_id t).const_add (1 : ℝ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s => 1 - s) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      have ha : HasDerivAt (fun s => 2 / (1 + s)) (-2 / (1 + t) ^ 2) t :=
        ((hasDerivAt_const t (2 : ℝ)).fun_div hd1 ht1).congr_deriv (by ring)
      have hb : HasDerivAt (fun s => (3 / 5 : ℝ) / (1 - s)) ((3 / 5) / (1 - t) ^ 2) t :=
        ((hasDerivAt_const t (3 / 5 : ℝ)).fun_div hd2 ht2).congr_deriv (by ring)
      have hc : HasDerivAt (fun s => 7 / 5 * Real.log (1 - s)) (-(7 / 5) / (1 - t)) t :=
        ((hd2.log ht2).const_mul (7 / 5 : ℝ)).congr_deriv (by ring)
      have htot := (((hasDerivAt_const t (7 / 5 : ℝ)).fun_sub ha).fun_add hb).fun_add hc
      refine (htot.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have ht2 : 0 < 1 - t := by linarith [ht.2]
      have hden : 0 < 5 * (1 + t) ^ 2 * (1 - t) ^ 2 := by positivity
      have hnum : 0 ≤ 6 - 21 * t + 20 * t ^ 2 + 7 * t ^ 3 := by
        have hsq : 0 ≤ (t - 21 / 40) ^ 2 := sq_nonneg _
        have hcube : 0 ≤ t ^ 3 := by positivity
        nlinarith
      have heq : 2 / (1 + t) ^ 2 + (3 / 5) / (1 - t) ^ 2 - (7 / 5) / (1 - t) =
          (6 - 21 * t + 20 * t ^ 2 + 7 * t ^ 3) / (5 * (1 + t) ^ 2 * (1 - t) ^ 2) := by
        field_simp [ht1.ne', ht2.ne']
        ring
      rw [heq]
      exact div_nonneg hnum hden.le
  have hq_nonneg : ∀ t ∈ Set.Icc 0 x, 0 ≤ q t := by
    intro t ht
    have h0 : q 0 = 0 := by simp [q]; ring
    have := hq_mono (Set.left_mem_Icc.mpr hx0) ht ht.1
    linarith
  have hp_cont : ContinuousOn p (Set.Icc 0 x) := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    refine ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log ht1)).sub
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
        ((continuousAt_const.sub continuousAt_id).log ht2))).continuousWithinAt
  have hp_mono : MonotoneOn p (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hp_cont (f' := q) ?_ ?_
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => 1 + s) 1 t :=
        ((hasDerivAt_id t).const_add (1 : ℝ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s => 1 - s) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      have ha : HasDerivAt (fun s => -2 * Real.log (1 + s)) (-2 / (1 + t)) t :=
        ((hd1.log ht1).const_mul (-2 : ℝ)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s => 2 - 7 / 5 * s) (-(7 / 5)) t :=
        (((hasDerivAt_id t).const_mul (7 / 5 : ℝ)).const_sub (2 : ℝ)).congr_deriv (by ring)
      have hb := hlin.fun_mul (hd2.log ht2)
      have htot := ha.fun_sub hb
      refine (htot.congr_deriv ?_).hasDerivWithinAt
      simp only [q]
      field_simp [ht1, ht2]
      ring
    · intro t ht
      exact hq_nonneg t (interior_subset ht)
  have hp0 : p 0 = 0 := by simp [p]
  have hpx := hp_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  change 0 ≤ p x
  linarith

lemma F_aux_two_mul_ge {u : ℝ} (hu : 0 ≤ u) : 7 / 5 * F_aux u ≤ F_aux (2 * u) := by
  let g : ℝ → ℝ := fun t => F_aux (2 * t) - 7 / 5 * F_aux t
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hc : Continuous g := by
      unfold g
      exact (continuous_F_aux.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul continuous_F_aux)
    exact hc.continuousOn
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
      (f' := fun t => 2 * (-Real.exp (2 * t) * Real.log (1 - Real.exp (-(2 * t)))) -
        7 / 5 * (-Real.exp t * Real.log (1 - Real.exp (-t)))) ?_ ?_
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have h2t : 0 < 2 * t := by linarith
      have hd1 : HasDerivAt (fun s => F_aux (2 * s))
          ((-Real.exp (2 * t) * Real.log (1 - Real.exp (-(2 * t)))) * 2) t := by
        have hlin : HasDerivAt (fun s => 2 * s) 2 t :=
          ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
        exact (hasDerivAt_F_aux h2t).comp t hlin
      have hd2 : HasDerivAt (fun s => 7 / 5 * F_aux s)
          (7 / 5 * (-Real.exp t * Real.log (1 - Real.exp (-t)))) t :=
        (hasDerivAt_F_aux ht).const_mul (7 / 5 : ℝ)
      refine ((hd1.fun_sub hd2).congr_deriv ?_).hasDerivWithinAt
      ring
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      set x := Real.exp (-t) with hx_def
      have hx0 : 0 < x := Real.exp_pos (-t)
      have hx1 : x < 1 := by
        rw [hx_def, Real.exp_lt_one_iff]
        linarith
      have hexp2 : Real.exp (-(2 * t)) = x * x := by
        rw [hx_def, ← Real.exp_add]
        congr 1
        ring
      have hfac : 1 - x * x = (1 + x) * (1 - x) := by ring
      have h1x : 0 < 1 + x := by linarith
      have hmx : 0 < 1 - x := by linarith
      have hlog2 : Real.log (1 - Real.exp (-(2 * t))) = Real.log (1 + x) + Real.log (1 - x) := by
        rw [hexp2, hfac, Real.log_mul h1x.ne' hmx.ne']
      have hexp_split : Real.exp t = Real.exp (2 * t) * x := by
        rw [hx_def, ← Real.exp_add]
        congr 1
        ring
      have hp := p_nonneg hx0.le hx1
      have hrew : 2 * (-Real.exp (2 * t) * Real.log (1 - Real.exp (-(2 * t)))) -
          7 / 5 * (-Real.exp t * Real.log (1 - Real.exp (-t))) =
          Real.exp (2 * t) * (-2 * Real.log (1 + x) - (2 - 7 / 5 * x) * Real.log (1 - x)) := by
        rw [hlog2, hexp_split]
        ring
      rw [hrew]
      exact mul_nonneg (Real.exp_pos _).le hp
  have hg0 : g 0 = 0 := by simp [g, F_aux_zero]
  have hgu := hg_mono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hg0] at hgu
  dsimp only [g] at hgu
  linarith

lemma binEnt_mul_ge {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    7 / 10 * (x * binEnt y + y * binEnt x) ≤ binEnt (x * y) := by
  by_cases hx : x = 0
  · simp [hx, binEnt_zero]
  by_cases hy : y = 0
  · simp [hy, binEnt_zero]
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
  set u := -Real.log x with hu_def
  set v := -Real.log y with hv_def
  have hu0 : 0 ≤ u := by
    rw [hu_def, neg_nonneg]
    exact Real.log_nonpos hx0 hx1
  have hv0 : 0 ≤ v := by
    rw [hv_def, neg_nonneg]
    exact Real.log_nonpos hy0 hy1
  have hconc := concaveOn_F_aux.2 hu0 hv0 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hhalf : (0 : ℝ) ≤ (u + v) / 2 := by linarith
  have htwo := F_aux_two_mul_ge hhalf
  have h2eq : 2 * ((u + v) / 2) = u + v := by ring
  rw [h2eq] at htwo
  have hF : 7 / 10 * (F_aux u + F_aux v) ≤ F_aux (u + v) := by
    have hmid : 1 / 2 * F_aux u + 1 / 2 * F_aux v ≤ F_aux ((u + v) / 2) := by
      rwa [show (1 / 2 : ℝ) * u + 1 / 2 * v = (u + v) / 2 by ring] at hconc
    linarith
  have heu : Real.exp (-u) = x := by
    rw [hu_def, neg_neg, Real.exp_log hxpos]
  have hev : Real.exp (-v) = y := by
    rw [hv_def, neg_neg, Real.exp_log hypos]
  have heuv : Real.exp (-(u + v)) = x * y := by
    rw [neg_add, Real.exp_add, heu, hev]
  have hFu : x * F_aux u = binEnt x := by
    unfold F_aux
    rw [heu, ← mul_assoc]
    have hmul : x * Real.exp u = 1 := by
      rw [← heu, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hmul, one_mul]
  have hFv : y * F_aux v = binEnt y := by
    unfold F_aux
    rw [hev, ← mul_assoc]
    have hmul : y * Real.exp v = 1 := by
      rw [← hev, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hmul, one_mul]
  have hFuv : (x * y) * F_aux (u + v) = binEnt (x * y) := by
    unfold F_aux
    rw [heuv, ← mul_assoc]
    have hmul : (x * y) * Real.exp (u + v) = 1 := by
      rw [← heuv, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hmul, one_mul]
  have hmul := mul_le_mul_of_nonneg_left hF (mul_pos hxpos hypos).le
  calc
    7 / 10 * (x * binEnt y + y * binEnt x)
        = (x * y) * (7 / 10 * (F_aux u + F_aux v)) := by
          rw [← hFu, ← hFv]
          ring
    _ ≤ (x * y) * F_aux (u + v) := hmul
    _ = binEnt (x * y) := hFuv

/-! ### Section 2: Discrete Shannon entropy on `R.powerset` and Gilmer induction -/

noncomputable def ent (R : Finset ℕ) (w : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ R.powerset, Real.negMulLog (w S)

noncomputable def unionDist (R : Finset ℕ) (w : Finset ℕ → ℝ) (C : Finset ℕ) : ℝ :=
  ∑ S₁ ∈ R.powerset, ∑ S₂ ∈ R.powerset, if S₁ ∪ S₂ = C then w S₁ * w S₂ else 0

lemma powerset_insert_sum {x : ℕ} {R : Finset ℕ} (hx : x ∉ R) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (insert x R).powerset, f S = ∑ A ∈ R.powerset, (f A + f (insert x A)) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint R.powerset (R.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    rw [Finset.mem_powerset] at hA
    rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
    exact hx (hA (Finset.mem_insert_self x B))
  rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_image]
  intro A hA B hB hAB
  rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
  have hxA : x ∉ A := fun h => hx (hA h)
  have hxB : x ∉ B := fun h => hx (hB h)
  have h := congrArg (fun S => S.erase x) hAB
  simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h

lemma unionDist_insert_not_mem {x : ℕ} {R : Finset ℕ} (hx : x ∉ R)
    (w : Finset ℕ → ℝ) {C : Finset ℕ} (hC : C ∈ R.powerset) :
    unionDist (insert x R) w C =
      ∑ A ∈ R.powerset, ∑ B ∈ R.powerset, if A ∪ B = C then w A * w B else 0 := by
  have hxC : x ∉ C := fun h => hx (Finset.mem_powerset.mp hC h)
  unfold unionDist
  rw [powerset_insert_sum hx]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [powerset_insert_sum hx, powerset_insert_sum hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  have h1 : A ∪ insert x B ≠ C := by
    intro heq
    exact hxC (heq ▸ Finset.mem_union_right A (Finset.mem_insert_self x B))
  have h2 : insert x A ∪ B ≠ C := by
    intro heq
    exact hxC (heq ▸ Finset.mem_union_left B (Finset.mem_insert_self x A))
  have h3 : insert x A ∪ insert x B ≠ C := by
    intro heq
    exact hxC (heq ▸ Finset.mem_union_left _ (Finset.mem_insert_self x A))
  simp only [h1, h2, h3, ↓reduceIte, add_zero]

lemma unionDist_insert_marginal {x : ℕ} {R : Finset ℕ} (hx : x ∉ R)
    (w : Finset ℕ → ℝ) {C : Finset ℕ} (hC : C ∈ R.powerset) :
    unionDist (insert x R) w C + unionDist (insert x R) w (insert x C) =
      unionDist R (fun A => w A + w (insert x A)) C := by
  have hxC : x ∉ C := fun h => hx (Finset.mem_powerset.mp hC h)
  unfold unionDist
  rw [powerset_insert_sum hx, powerset_insert_sum hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
  rw [powerset_insert_sum hx, powerset_insert_sum hx, powerset_insert_sum hx, powerset_insert_sum hx]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
  have hxAB : x ∉ A ∪ B := by
    simp [hxA, hxB]
  have h_no_C1 : A ∪ insert x B ≠ C := fun h =>
    hxC (h ▸ Finset.mem_union_right A (Finset.mem_insert_self x B))
  have h_no_C2 : insert x A ∪ B ≠ C := fun h =>
    hxC (h ▸ Finset.mem_union_left B (Finset.mem_insert_self x A))
  have h_no_C3 : insert x A ∪ insert x B ≠ C := fun h =>
    hxC (h ▸ Finset.mem_union_left _ (Finset.mem_insert_self x A))
  have h_no_xC : A ∪ B ≠ insert x C := fun h =>
    hxAB (h.symm ▸ Finset.mem_insert_self x C)
  have h_iff1 : (A ∪ insert x B = insert x C) ↔ (A ∪ B = C) := by
    rw [Finset.union_insert]
    constructor
    · intro h
      have := congrArg (fun S => S.erase x) h
      simpa [Finset.erase_insert hxAB, Finset.erase_insert hxC] using this
    · intro h; rw [h]
  have h_iff2 : (insert x A ∪ B = insert x C) ↔ (A ∪ B = C) := by
    rw [Finset.insert_union]
    constructor
    · intro h
      have := congrArg (fun S => S.erase x) h
      simpa [Finset.erase_insert hxAB, Finset.erase_insert hxC] using this
    · intro h; rw [h]
  have h_iff3 : (insert x A ∪ insert x B = insert x C) ↔ (A ∪ B = C) := by
    rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
    constructor
    · intro h
      have := congrArg (fun S => S.erase x) h
      simpa [Finset.erase_insert hxAB, Finset.erase_insert hxC] using this
    · intro h; rw [h]
  simp only [h_no_C1, h_no_C2, h_no_C3, h_no_xC, h_iff1, h_iff2, h_iff3, ↓reduceIte]
  split_ifs <;> ring

lemma unionDist_nonneg (R : Finset ℕ) (w : Finset ℕ → ℝ)
    (hw : ∀ S ∈ R.powerset, 0 ≤ w S) (C : Finset ℕ) :
    0 ≤ unionDist R w C := by
  unfold unionDist
  refine Finset.sum_nonneg fun S₁ hS₁ => Finset.sum_nonneg fun S₂ hS₂ => ?_
  split_ifs
  · exact mul_nonneg (hw S₁ hS₁) (hw S₂ hS₂)
  · exact le_rfl

lemma ent_unionDist_ge (R : Finset ℕ) :
    ∀ (w : Finset ℕ → ℝ) (p : ℝ),
      (∀ S ∈ R.powerset, 0 ≤ w S) →
      (∑ S ∈ R.powerset, w S = 1) →
      0 ≤ p → p ≤ 1 →
      (∀ x ∈ R, ∑ S ∈ R.powerset.filter (fun S => x ∈ S), w S ≤ p) →
      7 / 5 * (1 - p) * ent R w ≤ ent R (unionDist R w) := by
  induction R using Finset.induction_on with
  | empty =>
    intro w p _ hsum _ _ _
    have hw0 : w ∅ = 1 := by simpa using hsum
    have hu0 : unionDist ∅ w ∅ = 1 := by simp [unionDist, hw0]
    simp [ent, hw0, hu0]
  | @insert x R' hx ih =>
    intro w p hw hsum hp0 hp1 hfreq
    let w' : Finset ℕ → ℝ := fun A => w A + w (insert x A)
    have hw'_nonneg : ∀ A ∈ R'.powerset, 0 ≤ w' A := by
      intro A hA
      have hA1 : A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans (Finset.subset_insert x R'))
      have hA2 : insert x A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hA))
      exact add_nonneg (hw A hA1) (hw (insert x A) hA2)
    have hw'_sum : ∑ A ∈ R'.powerset, w' A = 1 := by
      have := powerset_insert_sum hx w
      linarith
    have hw'_freq : ∀ y ∈ R', ∑ A ∈ R'.powerset.filter (fun A => y ∈ A), w' A ≤ p := by
      intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      have hfilter : ∑ S ∈ (insert x R').powerset.filter (fun S => y ∈ S), w S =
          ∑ A ∈ R'.powerset.filter (fun A => y ∈ A), w' A := by
        rw [Finset.sum_filter, Finset.sum_filter, powerset_insert_sum hx]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hy_ins : (y ∈ insert x A) ↔ (y ∈ A) := by
          simp [hyx]
        simp only [hy_ins, w']
        split_ifs <;> ring
      rw [← hfilter]
      exact hfreq y (Finset.mem_insert_of_mem hy)
    have hIH := ih w' p hw'_nonneg hw'_sum hp0 hp1 hw'_freq
    -- Decompose `ent (insert x R') w`
    have hent_w : ent (insert x R') w =
        ent R' w' + ∑ A ∈ R'.powerset, w' A * binEnt (w A / w' A) := by
      unfold ent
      rw [powerset_insert_sum hx, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA1 : A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans (Finset.subset_insert x R'))
      have hA2 : insert x A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hA))
      exact negMulLog_add_eq (hw A hA1) (hw (insert x A) hA2)
    -- Decompose `ent (insert x R') (unionDist (insert x R') w)`
    have hent_u : ent (insert x R') (unionDist (insert x R') w) =
        ent R' (unionDist R' w') +
          ∑ C ∈ R'.powerset,
            unionDist R' w' C * binEnt (unionDist (insert x R') w C / unionDist R' w' C) := by
      unfold ent
      rw [powerset_insert_sum hx, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C hC => ?_
      have h1 := unionDist_nonneg (insert x R') w hw C
      have h2 := unionDist_nonneg (insert x R') w hw (insert x C)
      have hm := unionDist_insert_marginal hx w hC
      rw [negMulLog_add_eq h1 h2, hm]
    -- Concavity of `binEnt` at each `C ∈ R'.powerset`
    let q : Finset ℕ → ℝ := fun A => w A / w' A
    have hq_mem : ∀ A ∈ R'.powerset, q A ∈ Set.Icc (0 : ℝ) 1 := by
      intro A hA
      have hA1 : A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans (Finset.subset_insert x R'))
      have hA2 : insert x A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hA))
      have ha : 0 ≤ w A := hw A hA1
      have hb : 0 ≤ w (insert x A) := hw (insert x A) hA2
      refine ⟨div_nonneg ha (add_nonneg ha hb), ?_⟩
      by_cases hz : w' A = 0
      · simp [q, hz]
      · exact (div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz))).mpr (by linarith)
    have h_wq : ∀ A ∈ R'.powerset, w' A * q A = w A := by
      intro A hA
      have hA1 : A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans (Finset.subset_insert x R'))
      have hA2 : insert x A ∈ (insert x R').powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hA))
      by_cases hz : w' A = 0
      · have ha0 : w A = 0 := by linarith [hw A hA1, hw (insert x A) hA2]
        simp [q, hz, ha0]
      · exact mul_div_cancel₀ (w A) hz
    have hC_step : ∀ C ∈ R'.powerset,
        (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
          if A ∪ B = C then w' A * w' B * binEnt (q A * q B) else 0) ≤
          unionDist R' w' C * binEnt (unionDist (insert x R') w C / unionDist R' w' C) := by
      intro C hC
      set sC := unionDist R' w' C with hsC_def
      set uC := unionDist (insert x R') w C with huC_def
      have hsC_nonneg : 0 ≤ sC := unionDist_nonneg R' w' hw'_nonneg C
      by_cases hsC0 : sC = 0
      · have hzero : ∀ A ∈ R'.powerset, ∀ B ∈ R'.powerset,
            A ∪ B = C → w' A * w' B = 0 := by
          intro A hA B hB hAB
          have hsum_zero : ∑ S₁ ∈ R'.powerset, ∑ S₂ ∈ R'.powerset,
              (if S₁ ∪ S₂ = C then w' S₁ * w' S₂ else 0) = 0 := hsC0
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun S₁ hS₁ =>
            Finset.sum_nonneg fun S₂ hS₂ => by
              split_ifs
              · exact mul_nonneg (hw'_nonneg S₁ hS₁) (hw'_nonneg S₂ hS₂)
              · exact le_rfl)).mp hsum_zero A hA
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun S₂ hS₂ => by
            split_ifs
            · exact mul_nonneg (hw'_nonneg A hA) (hw'_nonneg S₂ hS₂)
            · exact le_rfl)).mp h1 B hB
          simpa [hAB] using h2
        have hLHS : (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
            if A ∪ B = C then w' A * w' B * binEnt (q A * q B) else 0) = 0 := by
          refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => ?_
          split_ifs with hAB
          · rw [hzero A hA B hB hAB, zero_mul]
          · rfl
        rw [hLHS, hsC0, zero_mul]
      · have hsC_pos : 0 < sC := lt_of_le_of_ne hsC_nonneg (Ne.symm hsC0)
        let P := (R'.powerset ×ˢ R'.powerset).filter (fun ab => ab.1 ∪ ab.2 = C)
        have hP_wt : ∀ ab ∈ P, 0 ≤ w' ab.1 * w' ab.2 / sC := by
          intro ab hab
          have hab' := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
          exact div_nonneg (mul_nonneg (hw'_nonneg ab.1 hab'.1) (hw'_nonneg ab.2 hab'.2))
            hsC_pos.le
        have hP_sum : ∑ ab ∈ P, w' ab.1 * w' ab.2 / sC = 1 := by
          rw [← Finset.sum_div]
          have hnum : ∑ ab ∈ P, w' ab.1 * w' ab.2 = sC := by
            rw [hsC_def, unionDist, Finset.sum_filter, Finset.sum_product]
          rw [hnum, div_self hsC_pos.ne']
        have hP_mem : ∀ ab ∈ P, q ab.1 * q ab.2 ∈ Set.Icc (0 : ℝ) 1 := by
          intro ab hab
          have hab' := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
          have h1 := hq_mem ab.1 hab'.1
          have h2 := hq_mem ab.2 hab'.2
          exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
        have hjensen := concaveOn_binEnt.le_map_sum hP_wt hP_sum hP_mem
        simp only [smul_eq_mul] at hjensen
        have havg : ∑ ab ∈ P, (w' ab.1 * w' ab.2 / sC) * (q ab.1 * q ab.2) = uC / sC := by
          have hterm : ∀ ab ∈ P,
              (w' ab.1 * w' ab.2 / sC) * (q ab.1 * q ab.2) = (w ab.1 * w ab.2) / sC := by
            intro ab hab
            have hab' := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
            have h1 := h_wq ab.1 hab'.1
            have h2 := h_wq ab.2 hab'.2
            calc
              (w' ab.1 * w' ab.2 / sC) * (q ab.1 * q ab.2)
                  = ((w' ab.1 * q ab.1) * (w' ab.2 * q ab.2)) / sC := by ring
              _ = (w ab.1 * w ab.2) / sC := by rw [h1, h2]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
          congr 1
          rw [huC_def, unionDist_insert_not_mem hx w hC, Finset.sum_filter, Finset.sum_product]
        rw [havg] at hjensen
        have hmul := mul_le_mul_of_nonneg_left hjensen hsC_pos.le
        have hLHS : sC * ∑ ab ∈ P, (w' ab.1 * w' ab.2 / sC) * binEnt (q ab.1 * q ab.2) =
            ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
              if A ∪ B = C then w' A * w' B * binEnt (q A * q B) else 0 := by
          rw [Finset.mul_sum]
          have hterm : ∀ ab ∈ P,
              sC * ((w' ab.1 * w' ab.2 / sC) * binEnt (q ab.1 * q ab.2)) =
                w' ab.1 * w' ab.2 * binEnt (q ab.1 * q ab.2) := by
            intro ab _
            field_simp [hsC_pos.ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_filter, Finset.sum_product]
        rwa [hLHS] at hmul
    -- Sum `hC_step` over `C ∈ R'.powerset`
    have hsum_C := Finset.sum_le_sum hC_step
    have hpart : (∑ C ∈ R'.powerset, ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
        if A ∪ B = C then w' A * w' B * binEnt (q A * q B) else 0) =
        ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset, w' A * w' B * binEnt (q A * q B) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hAB : A ∪ B ∈ R'.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA)
          (Finset.mem_powerset.mp hB))
      rw [Finset.sum_ite_eq R'.powerset (A ∪ B)]
      simp [hAB]
    rw [hpart] at hsum_C
    -- Apply `binEnt_mul_ge` pointwise
    have hpoint : (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
        7 / 10 * (w' A * w' B * (q A * binEnt (q B) + q B * binEnt (q A)))) ≤
        ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset, w' A * w' B * binEnt (q A * q B) := by
      refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun B hB => ?_
      have h1 := hq_mem A hA
      have h2 := hq_mem B hB
      have hbe := binEnt_mul_ge h1.1 h1.2 h2.1 h2.2
      have hwAB : 0 ≤ w' A * w' B := mul_nonneg (hw'_nonneg A hA) (hw'_nonneg B hB)
      nlinarith
    have hfactor : (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
        7 / 10 * (w' A * w' B * (q A * binEnt (q B) + q B * binEnt (q A)))) =
        7 / 5 * (∑ A ∈ R'.powerset, w A) * (∑ B ∈ R'.powerset, w' B * binEnt (q B)) := by
      have hterm : ∀ A ∈ R'.powerset, ∀ B ∈ R'.powerset,
          7 / 10 * (w' A * w' B * (q A * binEnt (q B) + q B * binEnt (q A))) =
            7 / 10 * (w A * (w' B * binEnt (q B))) + 7 / 10 * ((w' A * binEnt (q A)) * w B) := by
        intro A hA B hB
        have h1 := h_wq A hA
        have h2 := h_wq B hB
        calc
          7 / 10 * (w' A * w' B * (q A * binEnt (q B) + q B * binEnt (q A)))
              = 7 / 10 * ((w' A * q A) * (w' B * binEnt (q B))) +
                  7 / 10 * ((w' A * binEnt (q A)) * (w' B * q B)) := by ring
          _ = 7 / 10 * (w A * (w' B * binEnt (q B))) +
                7 / 10 * ((w' A * binEnt (q A)) * w B) := by rw [h1, h2]
      calc
        (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
            7 / 10 * (w' A * w' B * (q A * binEnt (q B) + q B * binEnt (q A))))
            = ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
                (7 / 10 * (w A * (w' B * binEnt (q B))) +
                  7 / 10 * ((w' A * binEnt (q A)) * w B)) :=
              Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => hterm A hA B hB
        _ = (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset, 7 / 10 * (w A * (w' B * binEnt (q B)))) +
            (∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset, 7 / 10 * ((w' A * binEnt (q A)) * w B)) := by
              simp only [Finset.sum_add_distrib]
        _ = 7 / 10 * ((∑ A ∈ R'.powerset, w A) * (∑ B ∈ R'.powerset, w' B * binEnt (q B))) +
            7 / 10 * ((∑ A ∈ R'.powerset, w' A * binEnt (q A)) * (∑ B ∈ R'.powerset, w B)) := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 7 / 5 * (∑ A ∈ R'.powerset, w A) * (∑ B ∈ R'.powerset, w' B * binEnt (q B)) := by
              ring
    -- Lower bound `∑ A ∈ R'.powerset, w A ≥ 1 - p`
    have hnotx : 1 - p ≤ ∑ A ∈ R'.powerset, w A := by
      have hfreqx := hfreq x (Finset.mem_insert_self x R')
      have hfilter_x : ∑ S ∈ (insert x R').powerset.filter (fun S => x ∈ S), w S =
          ∑ A ∈ R'.powerset, w (insert x A) := by
        rw [Finset.sum_filter, powerset_insert_sum hx]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
        simp [hxA]
      rw [hfilter_x] at hfreqx
      have hsplit : ∑ A ∈ R'.powerset, w A + ∑ A ∈ R'.powerset, w (insert x A) = 1 := by
        rw [← Finset.sum_add_distrib]
        exact hw'_sum
      linarith
    have hcond_nonneg : 0 ≤ ∑ B ∈ R'.powerset, w' B * binEnt (q B) := by
      refine Finset.sum_nonneg fun B hB => ?_
      have hqB := hq_mem B hB
      exact mul_nonneg (hw'_nonneg B hB) (binEnt_nonneg hqB.1 hqB.2)
    have hcond_step : 7 / 5 * (1 - p) * (∑ B ∈ R'.powerset, w' B * binEnt (q B)) ≤
        ∑ C ∈ R'.powerset,
          unionDist R' w' C * binEnt (unionDist (insert x R') w C / unionDist R' w' C) := by
      calc
        7 / 5 * (1 - p) * (∑ B ∈ R'.powerset, w' B * binEnt (q B))
            ≤ 7 / 5 * (∑ A ∈ R'.powerset, w A) * (∑ B ∈ R'.powerset, w' B * binEnt (q B)) := by
              nlinarith
        _ = ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset,
              7 / 10 * (w' A * w' B * (q A * binEnt (q B) + q B * binEnt (q A))) := hfactor.symm
        _ ≤ ∑ A ∈ R'.powerset, ∑ B ∈ R'.powerset, w' A * w' B * binEnt (q A * q B) := hpoint
        _ ≤ ∑ C ∈ R'.powerset,
              unionDist R' w' C * binEnt (unionDist (insert x R') w C / unionDist R' w' C) := hsum_C
    rw [hent_w, hent_u]
    linarith

/-! ### Section 3: Max-entropy upper bound and fiber-size lower bound -/

lemma ent_le_log_card {R : Finset ℕ} {G : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hG : G ⊆ R.powerset) (hne : G.Nonempty)
    (hw_nonneg : ∀ S ∈ G, 0 ≤ w S)
    (hw_zero : ∀ S ∈ R.powerset, S ∉ G → w S = 0)
    (hw_sum : ∑ S ∈ G, w S = 1) :
    ent R w ≤ Real.log G.card := by
  have hGpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hne.card_pos
  have hent_eq : ent R w = ∑ S ∈ G, Real.negMulLog (w S) := by
    unfold ent
    rw [← Finset.sum_subset hG]
    intro S hS hSG
    rw [hw_zero S hS hSG, Real.negMulLog_zero]
  rw [hent_eq]
  have hterm : ∀ S ∈ G,
      Real.negMulLog (w S) - w S * Real.log G.card ≤ 1 / (G.card : ℝ) - w S := by
    intro S hS
    by_cases h0 : w S = 0
    · simp only [h0, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hpos : 0 < w S := lt_of_le_of_ne (hw_nonneg S hS) (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hGpos hpos))
      rw [Real.log_div one_ne_zero (mul_pos hGpos hpos).ne', Real.log_one, zero_sub,
        Real.log_mul hGpos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hsimp : w S * (1 / ((G.card : ℝ) * w S) - 1) = 1 / (G.card : ℝ) - w S := by
        field_simp [hGpos.ne', hpos.ne']
      rw [hsimp] at hmul
      unfold Real.negMulLog
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, hw_sum] at hsum
  have hcancel : (G.card : ℝ) * (1 / (G.card : ℝ)) = 1 := by
    field_simp [hGpos.ne']
  rw [hcancel] at hsum
  linarith

lemma mul_log_le_chord {N x : ℝ} (hN : 1 < N) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    x * Real.log x ≤ (N * Real.log N / (N - 1)) * (x - 1) := by
  have hN1 : 0 < N - 1 := by linarith
  have ha : 0 ≤ (N - x) / (N - 1) := div_nonneg (by linarith) hN1.le
  have hb : 0 ≤ (x - 1) / (N - 1) := div_nonneg (by linarith) hN1.le
  have hab : (N - x) / (N - 1) + (x - 1) / (N - 1) = 1 := by
    field_simp [hN1.ne']
    ring
  have hconv := Real.convexOn_mul_log.2 (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ N by linarith) ha hb hab
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv
  have hxcomb : (N - x) / (N - 1) * 1 + (x - 1) / (N - 1) * N = x := by
    field_simp [hN1.ne']
    ring
  rw [hxcomb] at hconv
  calc
    x * Real.log x ≤ (x - 1) / (N - 1) * (N * Real.log N) := hconv
    _ = (N * Real.log N / (N - 1)) * (x - 1) := by ring

lemma log_card_sub_ent_le {R : Finset ℕ} {G : Finset (Finset ℕ)} {f : Finset ℕ → ℝ} {N : ℝ}
    (hG : G ⊆ R.powerset) (hne : G.Nonempty) (hN : 1 < N)
    (hf : ∀ S ∈ G, 1 ≤ f S ∧ f S ≤ N) :
    let m : ℝ := ∑ S ∈ G, f S
    let w : Finset ℕ → ℝ := fun S => if S ∈ G then f S / m else 0
    let c₀ : ℝ := N * Real.log N / (N - 1)
    Real.log G.card - ent R w ≤ c₀ - 1 - Real.log c₀ := by
  intro m w c₀
  have hGpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hne.card_pos
  have hm_ge : (G.card : ℝ) ≤ m := by
    calc
      (G.card : ℝ) = ∑ _S ∈ G, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ G, f S := Finset.sum_le_sum fun S hS => (hf S hS).1
  have hm_pos : 0 < m := lt_of_lt_of_le hGpos hm_ge
  have hc0_pos : 0 < c₀ := by
    exact div_pos (mul_pos (by linarith) (Real.log_pos hN)) (by linarith)
  have hent_eq : ent R w = Real.log m - (∑ S ∈ G, f S * Real.log (f S)) / m := by
    have hsub : ent R w = ∑ S ∈ G, Real.negMulLog (f S / m) := by
      unfold ent
      rw [← Finset.sum_subset hG]
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp [w, hS]
      · intro S _ hSG
        simp [w, hSG]
    rw [hsub]
    have hterm : ∀ S ∈ G,
        Real.negMulLog (f S / m) = f S / m * Real.log m - f S * Real.log (f S) / m := by
      intro S hS
      have hfpos : 0 < f S := lt_of_lt_of_le zero_lt_one (hf S hS).1
      unfold Real.negMulLog
      rw [Real.log_div hfpos.ne' hm_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_div]
    have hmm : m / m = 1 := div_self hm_pos.ne'
    change m / m * Real.log m - (∑ S ∈ G, f S * Real.log (f S)) / m = _
    rw [hmm, one_mul]
  have hchord_sum : ∑ S ∈ G, f S * Real.log (f S) ≤ c₀ * (m - G.card) := by
    calc
      ∑ S ∈ G, f S * Real.log (f S)
          ≤ ∑ S ∈ G, c₀ * (f S - 1) :=
            Finset.sum_le_sum fun S hS => mul_log_le_chord hN (hf S hS).1 (hf S hS).2
      _ = c₀ * ∑ S ∈ G, (f S - 1) := (Finset.mul_sum G _ c₀).symm
      _ = c₀ * (m - G.card) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiv : (∑ S ∈ G, f S * Real.log (f S)) / m ≤ c₀ - c₀ * (G.card : ℝ) / m := by
    have h1 := div_le_div_of_nonneg_right hchord_sum hm_pos.le
    have h2 : c₀ * (m - G.card) / m = c₀ - c₀ * (G.card : ℝ) / m := by
      field_simp [hm_pos.ne']
    rwa [h2] at h1
  have hlog_ineq : Real.log G.card - Real.log m ≤ c₀ * (G.card : ℝ) / m - 1 - Real.log c₀ := by
    have hpos : 0 < c₀ * (G.card : ℝ) / m := div_pos (mul_pos hc0_pos hGpos) hm_pos
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (mul_pos hc0_pos hGpos).ne' hm_pos.ne',
      Real.log_mul hc0_pos.ne' hGpos.ne'] at h1
    linarith
  rw [hent_eq]
  linarith

/-! ### Section 4: Numerical inequality for all `k ≥ 3` -/

lemma linear_lt_two_pow (k : ℕ) (hk : 4 ≤ k) : 8 * k - 26 < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel]
        ring
    have h8 : 8 ≤ 2 ^ (m - 1) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.add_sub_cancel]
    omega

lemma numeric_bound (k : ℕ) (hk : 3 ≤ k) :
    let N : ℝ := ((2 ^ (k - 1) : ℕ) : ℝ)
    let c₀ : ℝ := N * Real.log N / (N - 1)
    c₀ - 1 - Real.log c₀ < (2 * N - 5) / (7 * N) * (N + 1) * Real.log 2 := by
  intro N c₀
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hlogN : Real.log N = ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  by_cases hk3 : k = 3
  · subst hk3
    have hN4 : N = 4 := by norm_num [N]
    have hc0 : c₀ = 8 / 3 * Real.log 2 := by
      change N * Real.log N / (N - 1) = 8 / 3 * Real.log 2
      rw [hlogN, hN4]
      norm_num
      ring
    have hc0_gt : ((27 / 20 : ℝ) ^ 2) < c₀ := by
      rw [hc0]
      nlinarith
    have hlog_c0 : (14 / 27 : ℝ) ≤ Real.log c₀ := by
      have h1 : Real.log ((27 / 20 : ℝ) ^ 2) ≤ Real.log c₀ :=
        Real.log_le_log (by positivity) hc0_gt.le
      have h2 : Real.log ((27 / 20 : ℝ) ^ 2) = 2 * Real.log (27 / 20) := by
        rw [Real.log_pow]
        norm_num
      have h3 : (7 / 27 : ℝ) ≤ Real.log (27 / 20) := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 27 by norm_num)
        have hinv : Real.log (20 / 27 : ℝ) = -Real.log (27 / 20) := by
          rw [← Real.log_inv]
          norm_num
        linarith
      linarith
    rw [hN4]
    rw [hc0] at hlog_c0 ⊢
    nlinarith
  · have hk4 : 4 ≤ k := by omega
    have hN_nat : 8 ≤ 2 ^ (k - 1) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hN8 : (8 : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast hN_nat
    have hN_pos : 0 < N := by linarith
    have hN1_pos : 0 < N - 1 := by linarith
    have hk_real : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have : 3 ≤ k - 1 := by omega
      exact_mod_cast this
    have hc0_ge2 : (2 : ℝ) ≤ c₀ := by
      have hfrac : (1 : ℝ) ≤ N / (N - 1) := (one_le_div hN1_pos).mpr (by linarith)
      have hmul : c₀ = (N / (N - 1)) * (((k - 1 : ℕ) : ℝ) * Real.log 2) := by
        simp only [c₀, hlogN]
        ring
      have hprod : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
      rw [hmul]
      nlinarith
    have hlog_c0 : Real.log 2 ≤ Real.log c₀ :=
      Real.log_le_log (by norm_num) hc0_ge2
    have hfrac_le : N / (N - 1) ≤ 8 / 7 := by
      rw [div_le_div_iff₀ hN1_pos (by norm_num : (0 : ℝ) < 7)]
      linarith
    have hc0_le : c₀ ≤ (8 / 7) * (((k - 1 : ℕ) : ℝ) * Real.log 2) := by
      have hmul : c₀ = (N / (N - 1)) * (((k - 1 : ℕ) : ℝ) * Real.log 2) := by
        simp only [c₀, hlogN]
        ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hfrac_le (by positivity)
    have hlin_nat := linear_lt_two_pow k hk4
    have hlin_real : 8 * ((k - 1 : ℕ) : ℝ) - 18 < N := by
      have h1 : 8 * k - 26 + 1 ≤ 2 ^ (k - 1) := hlin_nat
      have h2 : 8 * (k - 1) < 2 ^ (k - 1) + 18 := by omega
      have h3 : ((8 * (k - 1) : ℕ) : ℝ) < ((2 ^ (k - 1) + 18 : ℕ) : ℝ) := by
        exact_mod_cast h2
      have hN_eq : N = ((2 ^ (k - 1) : ℕ) : ℝ) := rfl
      push_cast at h3 hN_eq
      linarith
    have hrhs_ge : (N + 1) / 7 ≤ (2 * N - 5) / (7 * N) * (N + 1) := by
      have hratio : 1 / 7 ≤ (2 * N - 5) / (7 * N) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) (by positivity)]
        linarith
      nlinarith
    have h1_gt : 10 / 7 * Real.log 2 < 1 := by linarith
    have hcomb : (8 / 7) * ((k - 1 : ℕ) : ℝ) - 17 / 7 < (N + 1) / 7 := by linarith
    have hmul_log2 := mul_lt_mul_of_pos_right hcomb (by linarith : (0 : ℝ) < Real.log 2)
    have hrhs_mul := mul_le_mul_of_nonneg_right hrhs_ge (by linarith : (0 : ℝ) ≤ Real.log 2)
    linarith

/-! ### Section 5: Knill's minimal hitting-set lower bound -/

lemma two_pow_gt_mul_pred (r : ℕ) (hr : 4 ≤ r) : r * (r - 1) < 2 ^ r - 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2 : 4 ≤ m := hm
    have h3 : (m + 1) * m ≤ 2 * (m * (m - 1)) := by
      cases m with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    have h4 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    simp only [Nat.add_sub_cancel]
    omega

lemma knill_hitting_set_bound {k : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hk : 3 ≤ k)
    (huc : ∀ A ∈ F, ∀ B' ∈ F, A ∪ B' ∈ F)
    (hempty : (∅ : Finset ℕ) ∈ F)
    (hBcard : B.card ≤ k - 1)
    (hRne : (F.biUnion id \ B).Nonempty)
    (hRfreq : ∀ x ∈ F.biUnion id \ B,
      (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card < F.card) :
    2 ^ (2 ^ (k - 1) + 1) ≤ (F.image (fun A => A \ B)).card := by
  set N := 2 ^ (k - 1) with hN_def
  set U := F.biUnion id with hU_def
  set R := U \ B with hR_def
  set F_sub := F.filter (fun A => A ⊆ B) with hFsub_def
  set F_rem := F.filter (fun A => ¬ A ⊆ B) with hFrem_def
  set G := F.image (fun A => A \ B) with hG_def
  have hN4 : 4 ≤ N := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpart : F_sub.card + F_rem.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => A ⊆ B)
  have hFsub_le : F_sub.card ≤ N := by
    have hsub : F_sub ⊆ B.powerset := by
      intro A hA
      rw [Finset.mem_powerset]
      exact (Finset.mem_filter.mp hA).2
    calc
      F_sub.card ≤ B.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ B.card := Finset.card_powerset B
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hBcard
  have hFrem_uc : ∀ A ∈ F_rem, ∀ A' ∈ F_rem, A ∪ A' ∈ F_rem := by
    intro A hA A' hA'
    rw [Finset.mem_filter] at hA hA' ⊢
    refine ⟨huc A hA.1 A' hA'.1, fun hsub => hA.2 (Finset.subset_union_left.trans hsub)⟩
  have hFrem_hit_R : ∀ A ∈ F_rem, (A ∩ R).Nonempty := by
    intro A hA
    rw [Finset.mem_filter] at hA
    obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hA.2
    refine ⟨x, Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨?_, hxB⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨A, hA.1, hxA⟩
  have hFrem_ne : F_rem.Nonempty := by
    obtain ⟨x, hxR⟩ := hRne
    rw [Finset.mem_sdiff] at hxR
    obtain ⟨A, hAF, hxA⟩ := Finset.mem_biUnion.mp hxR.1
    exact ⟨A, Finset.mem_filter.mpr ⟨hAF, fun hsub => hxR.2 (hsub hxA)⟩⟩
  let H_sets := R.powerset.filter (fun T => ∀ A ∈ F_rem, (A ∩ T).Nonempty)
  have hR_mem_H : R ∈ H_sets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl R), hFrem_hit_R⟩
  obtain ⟨T, hTH, hTmin⟩ := Finset.exists_min_image H_sets Finset.card ⟨R, hR_mem_H⟩
  have hTR : T ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hTH).1
  have hThit : ∀ A ∈ F_rem, (A ∩ T).Nonempty := (Finset.mem_filter.mp hTH).2
  have hTne : T.Nonempty := by
    obtain ⟨A, hA⟩ := hFrem_ne
    obtain ⟨x, hx⟩ := hThit A hA
    exact ⟨x, (Finset.mem_inter.mp hx).2⟩
  set r := T.card with hr_def
  have hr_pos : 1 ≤ r := hTne.card_pos
  -- Minimality gives private witnesses `pick x ∈ F_rem` with `pick x ∩ T = {x}`
  have hpriv : ∀ x ∈ T, ∃ A ∈ F_rem, A ∩ T = {x} := by
    intro x hxT
    have hnot : T.erase x ∉ H_sets := by
      intro hmem
      have hle := hTmin (T.erase x) hmem
      have hlt : (T.erase x).card < T.card := Finset.card_erase_lt_of_mem hxT
      omega
    have hsubR : T.erase x ∈ R.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset x T).trans hTR)
    have hfail : ¬ ∀ A ∈ F_rem, (A ∩ T.erase x).Nonempty := by
      intro hall
      exact hnot (Finset.mem_filter.mpr ⟨hsubR, hall⟩)
    push Not at hfail
    obtain ⟨A, hA, hem⟩ := hfail
    refine ⟨A, hA, ?_⟩
    obtain ⟨y, hy⟩ := hThit A hA
    rw [Finset.mem_inter] at hy
    ext z
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzA, hzT⟩
      by_contra hzx
      have : z ∈ A ∩ T.erase x :=
        Finset.mem_inter.mpr ⟨hzA, Finset.mem_erase.mpr ⟨hzx, hzT⟩⟩
      rw [hem] at this
      exact Finset.notMem_empty z this
    · intro hzx
      rw [hzx]
      by_contra hnotx
      have hyx : y ≠ x := fun h => hnotx ⟨h ▸ hy.1, hxT⟩
      have : y ∈ A ∩ T.erase x :=
        Finset.mem_inter.mpr ⟨hy.1, Finset.mem_erase.mpr ⟨hyx, hy.2⟩⟩
      rw [hem] at this
      exact Finset.notMem_empty y this
  classical
  let pick : ℕ → Finset ℕ := fun x =>
    if hx : x ∈ T then Classical.choose (hpriv x hx) else ∅
  have hpick_mem : ∀ x ∈ T, pick x ∈ F_rem := by
    intro x hx
    simp only [pick, dif_pos hx]
    exact (Classical.choose_spec (hpriv x hx)).1
  have hpick_inter : ∀ x ∈ T, pick x ∩ T = {x} := by
    intro x hx
    simp only [pick, dif_pos hx]
    exact (Classical.choose_spec (hpriv x hx)).2
  have hdisj_TB : Disjoint T B := by
    rw [Finset.disjoint_left]
    intro x hxT hxB
    exact (Finset.mem_sdiff.mp (hTR hxT)).2 hxB
  have hphi_mem : ∀ S ∈ T.powerset.erase ∅, S.biUnion pick ∈ F_rem := by
    intro S hS
    rw [Finset.mem_erase, Finset.mem_powerset] at hS
    exact biUnion_mem_of_unionClosed hFrem_uc (Finset.nonempty_iff_ne_empty.mpr hS.1)
      (fun x hx => hpick_mem x (hS.2 hx))
  have hphi_inter : ∀ S ∈ T.powerset.erase ∅, (S.biUnion pick) ∩ T = S := by
    intro S hS
    rw [Finset.mem_erase, Finset.mem_powerset] at hS
    ext z
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨x, hxS, hzpx⟩, hzT⟩
      have : z ∈ pick x ∩ T := Finset.mem_inter.mpr ⟨hzpx, hzT⟩
      rw [hpick_inter x (hS.2 hxS), Finset.mem_singleton] at this
      rwa [this]
    · intro hzS
      have hzp : z ∈ pick z ∩ T := by
        rw [hpick_inter z (hS.2 hzS)]
        exact Finset.mem_singleton_self z
      exact ⟨⟨z, hzS, (Finset.mem_inter.mp hzp).1⟩, hS.2 hzS⟩
  have hpow_erase_card : (T.powerset.erase ∅).card = 2 ^ r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset T), Finset.card_powerset]
  -- Injection `S ↦ S.biUnion pick` into `F_rem` gives `2^r - 1 ≤ F_rem.card`
  have hFrem_lb : 2 ^ r - 1 ≤ F_rem.card := by
    rw [← hpow_erase_card]
    refine Finset.card_le_card_of_injOn (fun S => S.biUnion pick) ?_ ?_
    · intro S hS
      exact hphi_mem S hS
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have h1 := hphi_inter S₁ hS₁
      have h2 := hphi_inter S₂ hS₂
      rw [← h1, ← h2, heq]
  -- Injection `S ↦ (S.biUnion pick) \ B` into `G.erase ∅` gives `2^r ≤ G.card`
  have hG_lb : 2 ^ r ≤ G.card := by
    have h0G : (∅ : Finset ℕ) ∈ G :=
      Finset.mem_image.mpr ⟨∅, hempty, Finset.empty_sdiff B⟩
    have hinjG : (T.powerset.erase ∅).card ≤ (G.erase ∅).card := by
      refine Finset.card_le_card_of_injOn (fun S => S.biUnion pick \ B) ?_ ?_
      · intro S hS
        rw [Finset.mem_coe, Finset.mem_erase]
        have hmem := hphi_mem S hS
        refine ⟨?_, Finset.mem_image.mpr ⟨S.biUnion pick, (Finset.mem_filter.mp hmem).1, rfl⟩⟩
        dsimp only
        rw [ne_eq, Finset.sdiff_eq_empty_iff_subset]
        exact (Finset.mem_filter.mp hmem).2
      · intro S₁ hS₁ S₂ hS₂ heq
        have hsdiff_inter : ∀ A : Finset ℕ, (A \ B) ∩ T = A ∩ T := by
          intro A
          ext z
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hzA, _⟩, hzT⟩; exact ⟨hzA, hzT⟩
          · rintro ⟨hzA, hzT⟩
            exact ⟨⟨hzA, Finset.disjoint_left.mp hdisj_TB hzT⟩, hzT⟩
        have h1 := hphi_inter S₁ hS₁
        have h2 := hphi_inter S₂ hS₂
        have h3 := congrArg (fun X => X ∩ T) heq
        rw [hsdiff_inter, hsdiff_inter, h1, h2] at h3
        exact h3
    rw [hpow_erase_card, Finset.card_erase_of_mem h0G] at hinjG
    have hGpos : 1 ≤ G.card := Finset.card_pos.mpr ⟨∅, h0G⟩
    omega
  -- Double counting on `T` gives `(N + 1) * F_rem.card ≤ r * (F.card - 1)`
  have hFrem_ub : (N + 1) * F_rem.card ≤ r * (F.card - 1) := by
    have hcover : F_rem ⊆ T.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
      intro A hA
      obtain ⟨x, hx⟩ := hThit A hA
      rw [Finset.mem_inter] at hx
      exact Finset.mem_biUnion.mpr ⟨x, hx.2,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, hx.1⟩⟩
    have hcard_sum : F_rem.card ≤ ∑ x ∈ T, (F.filter (fun A => x ∈ A)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc
      (N + 1) * F_rem.card
          ≤ (N + 1) * ∑ x ∈ T, (F.filter (fun A => x ∈ A)).card := Nat.mul_le_mul_left _ hcard_sum
      _ = ∑ x ∈ T, (N + 1) * (F.filter (fun A => x ∈ A)).card := Finset.mul_sum T _ (N + 1)
      _ ≤ ∑ _x ∈ T, (F.card - 1) := by
            refine Finset.sum_le_sum fun x hxT => ?_
            have hlt := hRfreq x (hTR hxT)
            omega
      _ = r * (F.card - 1) := by simp [hr_def]
  -- Deduce `N + 1 ≤ r`
  have hr_ge : N + 1 ≤ r := by
    by_contra hlt
    have hr_le : r ≤ N := by omega
    have hr_le' : r ≤ N + 1 := by omega
    have hN1 : 1 ≤ N := by omega
    have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨∅, hempty⟩
    have hkey : (N + 1 - r) * (2 ^ r - 1) ≤ r * (N - 1) := by
      have h1 : (N + 1 - r) * F_rem.card ≤ r * (N - 1) := by
        zify [hr_le', hN1, hF_pos] at hFrem_ub hpart hFsub_le ⊢
        nlinarith
      exact (Nat.mul_le_mul_left _ hFrem_lb).trans h1
    by_cases hr1 : r = 1
    · rw [hr1] at hkey; norm_num at hkey; omega
    by_cases hr2 : r = 2
    · rw [hr2] at hkey; norm_num at hkey; omega
    by_cases hr3 : r = 3
    · rw [hr3] at hkey; norm_num at hkey; omega
    have hr4 : 4 ≤ r := by omega
    have hpow_gt := two_pow_gt_mul_pred r hr4
    have hpow_gt_r : r < 2 ^ r - 1 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right r (by omega)) hpow_gt
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have hr_le_z : (r : ℤ) ≤ (N : ℤ) := by exact_mod_cast hr_le
    zify [hr_le', hN1, hr_pos, hpow_pos] at hkey hpow_gt hpow_gt_r
    nlinarith
  exact (Nat.pow_le_pow_right (by norm_num) hr_ge).trans hG_lb

end NagelH1

theorem OMA.solution : OMA.R_arxiv_2412_03863_R1.H1 := by
  intro k F hk huc hempty _ hU
  set N := 2 ^ (k - 1) with hN_def
  set U := F.biUnion id with hU_def
  set B := U.filter (fun x => F.card ≤ (N + 1) * (F.filter (fun A => x ∈ A)).card) with hB_def
  by_cases hBk : k ≤ B.card
  · obtain ⟨S, hSB, hSk⟩ := Finset.exists_subset_card_eq hBk
    refine ⟨S, hSB.trans (Finset.filter_subset _ U), hSk, fun x hxS => ?_⟩
    exact (Finset.mem_filter.mp (hSB hxS)).2
  · exfalso
    have hBcard : B.card ≤ k - 1 := by omega
    set R := U \ B with hR_def
    have hBU : B ⊆ U := Finset.filter_subset _ U
    have hRcard : 1 ≤ R.card := by
      have h := Finset.card_sdiff_add_card_eq_card hBU
      rw [← hR_def] at h
      omega
    have hRne : R.Nonempty := Finset.card_pos.mp hRcard
    have hRfreq : ∀ x ∈ R, (N + 1) * (F.filter (fun A => x ∈ A)).card < F.card := by
      intro x hxR
      rw [Finset.mem_sdiff] at hxR
      by_contra hge
      push Not at hge
      exact hxR.2 (Finset.mem_filter.mpr ⟨hxR.1, hge⟩)
    set G := F.image (fun A => A \ B) with hG_def
    have hG_sub : G ⊆ R.powerset := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨A, hAF, rfl⟩
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_biUnion.mpr ⟨A, hAF, hx.1⟩, hx.2⟩
    have hG_uc : ∀ X ∈ G, ∀ Y ∈ G, X ∪ Y ∈ G :=
      OMA.R_arxiv_2412_03863_R1.image_sdiff_unionClosed huc B
    have hG_ne : G.Nonempty := ⟨∅, Finset.mem_image.mpr ⟨∅, hempty, Finset.empty_sdiff B⟩⟩
    have hG_lb : 2 ^ (N + 1) ≤ G.card :=
      NagelH1.knill_hitting_set_bound hk huc hempty hBcard hRne hRfreq
    -- Fiber sizes `f S = |{A ∈ F : A \ B = S}|` lie in `[1, N]` and sum to `F.card`
    let f : Finset ℕ → ℝ := fun S => ((F.filter (fun A => A \ B = S)).card : ℝ)
    have hf_bounds : ∀ S ∈ G, 1 ≤ f S ∧ f S ≤ (N : ℝ) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨A₀, hA₀F, rfl⟩
      have hge1 : 1 ≤ (F.filter (fun A => A \ B = A₀ \ B)).card :=
        Finset.card_pos.mpr ⟨A₀, Finset.mem_filter.mpr ⟨hA₀F, rfl⟩⟩
      have hleN : (F.filter (fun A => A \ B = A₀ \ B)).card ≤ N := by
        have hinj : (F.filter (fun A => A \ B = A₀ \ B)).card ≤ B.powerset.card := by
          refine Finset.card_le_card_of_injOn (fun A => A ∩ B) ?_ ?_
          · intro A _
            rw [Finset.mem_coe, Finset.mem_powerset]
            exact Finset.inter_subset_right
          · intro A₁ hA₁ A₂ hA₂ heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
            have hrec : ∀ A : Finset ℕ, (A \ B) ∪ (A ∩ B) = A := fun A => Finset.sdiff_union_inter A B
            rw [← hrec A₁, ← hrec A₂, hA₁.2, hA₂.2, heq]
        calc
          (F.filter (fun A => A \ B = A₀ \ B)).card ≤ B.powerset.card := hinj
          _ = 2 ^ B.card := Finset.card_powerset B
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hBcard
      dsimp only [f]
      exact ⟨by exact_mod_cast hge1, by exact_mod_cast hleN⟩
    have hf_sum_nat : ∑ S ∈ G, (F.filter (fun A => A \ B = S)).card = F.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun A => A \ B) (s := F) (t := G)
        (fun A hA => Finset.mem_image.mpr ⟨A, hA, rfl⟩)
      exact h.symm
    have hf_sum : ∑ S ∈ G, f S = (F.card : ℝ) := by
      dsimp only [f]
      exact_mod_cast hf_sum_nat
    have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, hempty⟩)
    let w : Finset ℕ → ℝ := fun S => if S ∈ G then f S / (F.card : ℝ) else 0
    have hw_nonneg : ∀ S ∈ R.powerset, 0 ≤ w S := by
      intro S _
      dsimp only [w]
      split_ifs with hS
      · exact div_nonneg (le_trans zero_le_one (hf_bounds S hS).1) hFpos.le
      · exact le_rfl
    have hw_sum : ∑ S ∈ R.powerset, w S = 1 := by
      rw [← Finset.sum_subset hG_sub]
      · have heq : ∑ S ∈ G, w S = (∑ S ∈ G, f S) / (F.card : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp [w, hS]
        rw [heq, hf_sum, div_self hFpos.ne']
      · intro S _ hSG
        simp [w, hSG]
    -- Marginal frequency bound `∑_{S ∋ x} w S ≤ 1 / (N + 1)` for every `x ∈ R`
    set p : ℝ := 1 / ((N : ℝ) + 1) with hp_def
    have hN4 : 4 ≤ N := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hN_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp_def, div_le_one (by linarith)]
      linarith
    have hw_freq : ∀ x ∈ R, ∑ S ∈ R.powerset.filter (fun S => x ∈ S), w S ≤ p := by
      intro x hxR
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hxR).2
      have hsub : G.filter (fun S => x ∈ S) ⊆ R.powerset.filter (fun S => x ∈ S) :=
        Finset.filter_subset_filter _ hG_sub
      have hsum_eq : ∑ S ∈ R.powerset.filter (fun S => x ∈ S), w S =
          (∑ S ∈ G.filter (fun S => x ∈ S), f S) / (F.card : ℝ) := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp [w, (Finset.mem_filter.mp hS).1]
        · intro S hS hSG
          rw [Finset.mem_filter] at hS hSG
          have hnotG : S ∉ G := fun h => hSG ⟨h, hS.2⟩
          simp [w, hnotG]
      have hfib_nat : ∑ S ∈ G.filter (fun S => x ∈ S), (F.filter (fun A => A \ B = S)).card =
          (F.filter (fun A => x ∈ A)).card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := fun A => A \ B)
          (s := F.filter (fun A => x ∈ A)) (t := G.filter (fun S => x ∈ S))
          (fun A hA => by
            rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
            exact ⟨Finset.mem_image.mpr ⟨A, hA.1, rfl⟩, Finset.mem_sdiff.mpr ⟨hA.2, hxB⟩⟩)
        rw [h]
        refine Finset.sum_congr rfl fun S hS => ?_
        congr 1
        ext A
        rw [Finset.mem_filter] at hS
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hAF, hAB⟩
          refine ⟨⟨hAF, ?_⟩, hAB⟩
          have : x ∈ A \ B := hAB.symm ▸ hS.2
          exact (Finset.mem_sdiff.mp this).1
        · rintro ⟨⟨hAF, _⟩, hAB⟩
          exact ⟨hAF, hAB⟩
      have hfib_real : ∑ S ∈ G.filter (fun S => x ∈ S), f S =
          ((F.filter (fun A => x ∈ A)).card : ℝ) := by
        dsimp only [f]
        exact_mod_cast hfib_nat
      rw [hsum_eq, hfib_real, hp_def, div_le_div_iff₀ hFpos (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
      have hlt : ((N + 1) * (F.filter (fun A => x ∈ A)).card : ℝ) < (F.card : ℝ) := by
        exact_mod_cast hRfreq x hxR
      linarith
    -- Entropy expansion: `(7/5)(1 - p) * ent R w ≤ ent R (unionDist R w)`
    have hexp := NagelH1.ent_unionDist_ge R w p hw_nonneg hw_sum hp0 hp1 hw_freq
    -- Upper bound: `ent R (unionDist R w) ≤ log |G|`
    have hu_zero : ∀ S ∈ R.powerset, S ∉ G → NagelH1.unionDist R w S = 0 := by
      intro S _ hSG
      unfold NagelH1.unionDist
      refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
      split_ifs with h12
      · by_cases h1 : S₁ ∈ G
        · by_cases h2 : S₂ ∈ G
          · exact absurd (h12 ▸ hG_uc S₁ h1 S₂ h2) hSG
          · simp [w, h2]
        · simp [w, h1]
      · rfl
    have hu_sum : ∑ S ∈ G, NagelH1.unionDist R w S = 1 := by
      have hall : ∑ S ∈ R.powerset, NagelH1.unionDist R w S = 1 := by
        unfold NagelH1.unionDist
        rw [Finset.sum_comm]
        have hstep : ∀ S₁ ∈ R.powerset,
            (∑ S ∈ R.powerset, ∑ S₂ ∈ R.powerset, if S₁ ∪ S₂ = S then w S₁ * w S₂ else 0) =
              w S₁ * ∑ S₂ ∈ R.powerset, w S₂ := by
          intro S₁ hS₁
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
          have h12 : S₁ ∪ S₂ ∈ R.powerset :=
            Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hS₁)
              (Finset.mem_powerset.mp hS₂))
          rw [Finset.sum_ite_eq R.powerset (S₁ ∪ S₂)]
          simp [h12]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hw_sum, mul_one]
      rw [← Finset.sum_subset hG_sub hu_zero] at hall
      exact hall
    have hu_le : NagelH1.ent R (NagelH1.unionDist R w) ≤ Real.log G.card :=
      NagelH1.ent_le_log_card hG_sub hG_ne
        (fun S _ => NagelH1.unionDist_nonneg R w hw_nonneg S) hu_zero hu_sum
    -- Lower bound on `ent R w` via the chord inequality on `[1, N]`
    have hlow := NagelH1.log_card_sub_ent_le hG_sub hG_ne (by linarith : (1 : ℝ) < (N : ℝ)) hf_bounds
    simp only [hf_sum] at hlow
    -- Combine expansion, upper bound, and lower bound
    set c₀ : ℝ := (N : ℝ) * Real.log (N : ℝ) / ((N : ℝ) - 1)
    have h1mp : 7 / 5 * (1 - p) = 7 * (N : ℝ) / (5 * ((N : ℝ) + 1)) := by
      rw [hp_def]
      field_simp [show (N : ℝ) + 1 ≠ 0 by linarith]
      ring
    rw [h1mp] at hexp
    have hcomb : (2 * (N : ℝ) - 5) / (7 * (N : ℝ)) * Real.log G.card ≤ c₀ - 1 - Real.log c₀ := by
      have hc_pos : 0 < 7 * (N : ℝ) / (5 * ((N : ℝ) + 1)) := by positivity
      have h1 : 7 * (N : ℝ) / (5 * ((N : ℝ) + 1)) * (Real.log G.card - (c₀ - 1 - Real.log c₀)) ≤
          Real.log G.card := by
        calc
          7 * (N : ℝ) / (5 * ((N : ℝ) + 1)) * (Real.log G.card - (c₀ - 1 - Real.log c₀))
              ≤ 7 * (N : ℝ) / (5 * ((N : ℝ) + 1)) * NagelH1.ent R w := by
                nlinarith
          _ ≤ NagelH1.ent R (NagelH1.unionDist R w) := hexp
          _ ≤ Real.log G.card := hu_le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
      have hinv : (7 * (N : ℝ) / (5 * ((N : ℝ) + 1)))⁻¹ *
          (7 * (N : ℝ) / (5 * ((N : ℝ) + 1))) = 1 := inv_mul_cancel₀ hc_pos.ne'
      have hsub : 1 - (7 * (N : ℝ) / (5 * ((N : ℝ) + 1)))⁻¹ =
          (2 * (N : ℝ) - 5) / (7 * (N : ℝ)) := by
        field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) + 1 ≠ 0 by linarith]
        ring
      have h3 : Real.log G.card - (c₀ - 1 - Real.log c₀) ≤
          (7 * (N : ℝ) / (5 * ((N : ℝ) + 1)))⁻¹ * Real.log G.card := by
        rwa [← mul_assoc, hinv, one_mul] at h2
      have h4 : (1 - (7 * (N : ℝ) / (5 * ((N : ℝ) + 1)))⁻¹) * Real.log G.card ≤
          c₀ - 1 - Real.log c₀ := by
        linarith
      rwa [hsub] at h4
    -- Plug in `log |G| ≥ (N + 1) * log 2` and contradict `numeric_bound`
    have hlogG : ((N : ℝ) + 1) * Real.log 2 ≤ Real.log G.card := by
      have hcast : ((2 ^ (N + 1) : ℕ) : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hG_lb
      have h1 := Real.log_le_log (by positivity) hcast
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hcoeff_pos : 0 < (2 * (N : ℝ) - 5) / (7 * (N : ℝ)) := by
      exact div_pos (by linarith) (by linarith)
    have hcontra : (2 * (N : ℝ) - 5) / (7 * (N : ℝ)) * ((N : ℝ) + 1) * Real.log 2 ≤
        c₀ - 1 - Real.log c₀ := by
      have hmul := mul_le_mul_of_nonneg_left hlogG hcoeff_pos.le
      linarith
    have hnum := NagelH1.numeric_bound k hk
    linarith
