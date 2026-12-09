import OMAStatements.S_mo_375536
import Mathlib

-- Credit: @dynamicwebpaige

open Set Filter Topology

namespace MO375536

noncomputable section

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl

private lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

private lemma inner_eq_sum (x y : E2) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_sum (x : E2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def unitVec (θ : ℝ) : E2 := mkE2 (Real.cos θ) (Real.sin θ)

private lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum, unitVec, mkE2_zero, mkE2_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec θ)]

private def rot (θ : ℝ) (w : E2) : E2 :=
  mkE2 (Real.cos θ * w 0 - Real.sin θ * w 1) (Real.sin θ * w 0 + Real.cos θ * w 1)

private lemma norm_rot (θ : ℝ) (w : E2) : ‖rot θ w‖ = ‖w‖ := by
  have hsq : ‖rot θ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum, rot, mkE2_zero, mkE2_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  nlinarith [norm_nonneg (rot θ w), norm_nonneg w]

private lemma rot_unitVec (θ α : ℝ) : rot θ (unitVec α) = unitVec (θ + α) := by
  apply e2_ext
  · simp [rot, unitVec, mkE2_zero, mkE2_one, Real.cos_add]
  · simp [rot, unitVec, mkE2_zero, mkE2_one, Real.sin_add]

private lemma rot_sub (θ : ℝ) (u v : E2) : rot θ (u - v) = rot θ u - rot θ v := by
  apply e2_ext <;> simp [rot, mkE2_zero, mkE2_one] <;> ring

private lemma rot_smul (θ c : ℝ) (w : E2) : rot θ (c • w) = c • rot θ w := by
  apply e2_ext <;> simp [rot, mkE2_zero, mkE2_one] <;> ring

private lemma rot_injOn {w : E2} (hw : w ≠ 0) :
    Set.InjOn (fun θ => rot θ w) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hw01 : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h
    apply hw
    apply e2_ext
    · simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    · simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h0 : Real.cos θ₁ * w 0 - Real.sin θ₁ * w 1 = Real.cos θ₂ * w 0 - Real.sin θ₂ * w 1 :=
    congrArg (fun z : E2 => z 0) heq
  have h1 : Real.sin θ₁ * w 0 + Real.cos θ₁ * w 1 = Real.sin θ₂ * w 0 + Real.cos θ₂ * w 1 :=
    congrArg (fun z : E2 => z 1) heq
  have hcos : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub]
    have hsc1 := Real.sin_sq_add_cos_sq θ₁
    have hsc2 := Real.sin_sq_add_cos_sq θ₂
    have hdiff : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 = 0 := by
      have hm : ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) *
          (w 0 ^ 2 + w 1 ^ 2) = 0 := by
        have e0 : (Real.cos θ₁ - Real.cos θ₂) * w 0 - (Real.sin θ₁ - Real.sin θ₂) * w 1 = 0 := by
          linarith
        have e1 : (Real.sin θ₁ - Real.sin θ₂) * w 0 + (Real.cos θ₁ - Real.cos θ₂) * w 1 = 0 := by
          linarith
        nlinarith [sq_nonneg ((Real.cos θ₁ - Real.cos θ₂) * w 0 - (Real.sin θ₁ - Real.sin θ₂) * w 1),
          sq_nonneg ((Real.sin θ₁ - Real.sin θ₂) * w 0 + (Real.cos θ₁ - Real.cos θ₂) * w 1)]
      exact (mul_eq_zero.mp hm).resolve_right hw01
    nlinarith
  have hsin : Real.sin (θ₁ - θ₂) = 0 := by
    have hsc := Real.sin_sq_add_cos_sq (θ₁ - θ₂)
    rw [hcos] at hsc
    nlinarith [sq_nonneg (Real.sin (θ₁ - θ₂))]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 2 := by
    have : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith [h₁.2, h₂.1]
    exact lt_of_mul_lt_mul_right this hpi.le
  have hk_gt : (-2 : ℝ) < (k : ℝ) := by
    have : (-2 : ℝ) * Real.pi < (k : ℝ) * Real.pi := by linarith [h₁.1, h₂.2]
    exact lt_of_mul_lt_mul_right this hpi.le
  have hk1 : k < 2 := by exact_mod_cast hk_lt
  have hk2 : -2 < k := by exact_mod_cast hk_gt
  have hk0 : k = 0 := by
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
      rw [← hk, Real.cos_neg, Real.cos_pi] at hcos
      norm_num at hcos
    · rfl
    · simp only [Int.cast_one, one_mul] at hk
      rw [← hk, Real.cos_pi] at hcos
      norm_num at hcos
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

private lemma unit_orth_eq_or_neg {u₁ u₂ d : E2}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hd : d ≠ 0)
    (h₁ : inner ℝ u₁ d = 0) (h₂ : inner ℝ u₂ d = 0) : u₁ = u₂ ∨ u₁ = -u₂ := by
  rw [inner_eq_sum] at h₁ h₂
  have hsq₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by rw [← norm_sq_eq_sum, hu₁]; norm_num
  have hsq₂ : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by rw [← norm_sq_eq_sum, hu₂]; norm_num
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
    have hd01 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (e2_ext (by simpa using h.1) (by simpa using h.2))
    rcases hd01 with hd0 | hd1
    · have : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * d 0 = 0 := by
        calc (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * d 0
            = u₂ 1 * (u₁ 0 * d 0 + u₁ 1 * d 1) - u₁ 1 * (u₂ 0 * d 0 + u₂ 1 * d 1) := by ring
          _ = 0 := by rw [h₁, h₂]; ring
      exact (mul_eq_zero.mp this).resolve_right hd0
    · have : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * d 1 = 0 := by
        calc (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * d 1
            = u₁ 0 * (u₂ 0 * d 0 + u₂ 1 * d 1) - u₂ 0 * (u₁ 0 * d 0 + u₁ 1 * d 1) := by ring
          _ = 0 := by rw [h₁, h₂]; ring
      exact (mul_eq_zero.mp this).resolve_right hd1
  have hdot_sq : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1) ^ 2 = 1 := by
    have : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1) ^ 2 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) ^ 2 =
        (u₁ 0 ^ 2 + u₁ 1 ^ 2) * (u₂ 0 ^ 2 + u₂ 1 ^ 2) := by ring
    nlinarith
  have hdot : u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 = 1 ∨ u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 = -1 := by
    have : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 - 1) * (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hdot with hpos | hneg
  · left
    apply e2_ext <;> nlinarith [sq_nonneg (u₁ 0 - u₂ 0), sq_nonneg (u₁ 1 - u₂ 1)]
  · right
    apply e2_ext <;> simp only [PiLp.neg_apply] <;>
      nlinarith [sq_nonneg (u₁ 0 + u₂ 0), sq_nonneg (u₁ 1 + u₂ 1)]

private lemma circle_no_three_collinear {c x₀ x₁ x₂ v : E2} {ρ : ℝ}
    (h₀ : ‖x₀ - c‖ = ρ) (h₁ : ‖x₁ - c‖ = ρ) (h₂ : ‖x₂ - c‖ = ρ)
    (hv : v ≠ 0) (h₀₁ : x₁ ≠ x₀) (h₀₂ : x₂ ≠ x₀)
    (ho₁ : inner ℝ (x₁ - x₀) v = 0) (ho₂ : inner ℝ (x₂ - x₀) v = 0) : x₁ = x₂ := by
  let y₀ := x₀ - c
  let y₁ := x₁ - c
  let y₂ := x₂ - c
  have hy₀₁ : y₁ - y₀ = x₁ - x₀ := by simp [y₀, y₁]
  have hy₀₂ : y₂ - y₀ = x₂ - x₀ := by simp [y₀, y₂]
  have hvsq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    apply hv
    apply e2_ext <;> simp only [PiLp.zero_apply] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  let d : E2 := mkE2 (-v 1) (v 0)
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [d, mkE2_zero, mkE2_one]; ring
  have hd_pos : 0 < ‖d‖ ^ 2 := by
    rw [norm_sq_eq_sum, hd_sq]
    have : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
    exact lt_of_le_of_ne this (Ne.symm hvsq)
  have param : ∀ y : E2, ‖y‖ = ρ → y ≠ y₀ → inner ℝ (y - y₀) v = 0 →
      y - y₀ = (-(2 * inner ℝ y₀ d) / ‖d‖ ^ 2) • d := by
    intro y hy hyne hoy
    rw [inner_eq_sum] at hoy
    set s := inner ℝ (y - y₀) d / ‖d‖ ^ 2
    have hdiff : y - y₀ = s • d := by
      apply e2_ext
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s, inner_eq_sum, norm_sq_eq_sum,
          d, mkE2_zero, mkE2_one, PiLp.sub_apply]
        have hnum : (y 0 - y₀ 0) * (v 0 ^ 2 + v 1 ^ 2) =
            ((y 0 - y₀ 0) * -v 1 + (y 1 - y₀ 1) * v 0) * -v 1 := by
          simp only [PiLp.sub_apply] at hoy
          calc (y 0 - y₀ 0) * (v 0 ^ 2 + v 1 ^ 2)
              = ((y 0 - y₀ 0) * -v 1 + (y 1 - y₀ 1) * v 0) * -v 1 +
                  v 0 * ((y 0 - y₀ 0) * v 0 + (y 1 - y₀ 1) * v 1) := by ring
            _ = ((y 0 - y₀ 0) * -v 1 + (y 1 - y₀ 1) * v 0) * -v 1 := by rw [hoy]; ring
        have hden : (-v 1) ^ 2 + v 0 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by ring
        rw [hden]
        field_simp [hvsq]
        linarith
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s, inner_eq_sum, norm_sq_eq_sum,
          d, mkE2_zero, mkE2_one, PiLp.sub_apply]
        have hnum : (y 1 - y₀ 1) * (v 0 ^ 2 + v 1 ^ 2) =
            ((y 0 - y₀ 0) * -v 1 + (y 1 - y₀ 1) * v 0) * v 0 := by
          simp only [PiLp.sub_apply] at hoy
          calc (y 1 - y₀ 1) * (v 0 ^ 2 + v 1 ^ 2)
              = ((y 0 - y₀ 0) * -v 1 + (y 1 - y₀ 1) * v 0) * v 0 +
                  v 1 * ((y 0 - y₀ 0) * v 0 + (y 1 - y₀ 1) * v 1) := by ring
            _ = ((y 0 - y₀ 0) * -v 1 + (y 1 - y₀ 1) * v 0) * v 0 := by rw [hoy]; ring
        have hden : (-v 1) ^ 2 + v 0 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by ring
        rw [hden]
        field_simp [hvsq]
        linarith
    have hsne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, sub_eq_zero] at hdiff
      exact hyne hdiff
    have hy_eq : y = y₀ + s • d := by rw [← hdiff]; abel
    have hnorm : ‖y₀ + s • d‖ ^ 2 = ‖y₀‖ ^ 2 := by
      rw [← hy_eq, hy, h₀]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hnorm
    have hquad : s * (2 * inner ℝ y₀ d + s * ‖d‖ ^ 2) = 0 := by linarith
    have hlin : 2 * inner ℝ y₀ d + s * ‖d‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hquad).resolve_left hsne
    have hs_val : s = -(2 * inner ℝ y₀ d) / ‖d‖ ^ 2 := by
      have hdne : ‖d‖ ^ 2 ≠ 0 := ne_of_gt hd_pos
      exact (eq_div_iff hdne).mpr (by linarith)
    rw [hdiff, hs_val]
  have hy₁_ne : y₁ ≠ y₀ := fun h => h₀₁ (by simpa [y₀, y₁] using h)
  have hy₂_ne : y₂ ≠ y₀ := fun h => h₀₂ (by simpa [y₀, y₂] using h)
  have p1 := param y₁ h₁ hy₁_ne (by rwa [hy₀₁])
  have p2 := param y₂ h₂ hy₂_ne (by rwa [hy₀₂])
  have : y₁ = y₂ := by
    have h := p1.trans p2.symm
    exact sub_left_inj.mp h
  simpa [y₁, y₂] using this

/-! ### Countability of bad supporting directions and choice of generic sites -/

private def BadDir (K : Set E2) : Set E2 :=
  {u | ‖u‖ = 1 ∧ ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
    (∀ z ∈ K, inner ℝ u z ≤ inner ℝ u a) ∧ inner ℝ u a = inner ℝ u b}

private lemma inner_lt_support_of_mem_interior {C : Set E2} {u x₀ a : E2}
    (hu : ‖u‖ = 1) (hx₀ : x₀ ∈ interior C) (hsup : ∀ z ∈ closure C, inner ℝ u z ≤ inner ℝ u a) :
    inner ℝ u x₀ < inner ℝ u a := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hmem : x₀ + (r / 2) • u ∈ closure C := by
    apply subset_closure
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu,
      mul_one, abs_of_pos (by linarith)]
    linarith
  have hle := hsup _ hmem
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hle
  linarith

private lemma BadDir_countable {C : Set E2} (hconv : Convex ℝ C) (hint : (interior C).Nonempty) :
    (BadDir (closure C)).Countable := by
  classical
  set K := closure C
  obtain ⟨x₀, hx₀⟩ := hint
  have hcone_data : ∀ u : E2, u ∈ BadDir K →
      ∃ a b : E2, a ∈ K ∧ b ∈ K ∧ a ≠ b ∧
        (∀ z ∈ K, inner ℝ u z ≤ inner ℝ u a) ∧ inner ℝ u a = inner ℝ u b := by
    intro u hu
    rcases hu.2 with ⟨a, ha, b, hb, hab, hsup, heq⟩
    exact ⟨a, b, ha, hb, hab, hsup, heq⟩
  choose a b ha hb hab hsup heq using hcone_data
  let cone : E2 → Set E2 := fun u =>
    if hu : u ∈ BadDir K then
      let v₁ := a u hu - x₀
      let v₂ := b u hu - x₀
      let det := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
      {z : E2 | 0 < ((z 0 - x₀ 0) * v₂ 1 - (z 1 - x₀ 1) * v₂ 0) / det ∧
                0 < (v₁ 0 * (z 1 - x₀ 1) - v₁ 1 * (z 0 - x₀ 0)) / det}
    else ∅
  have hdet_ne : ∀ u (hu : u ∈ BadDir K),
      (a u hu - x₀) 0 * (b u hu - x₀) 1 - (a u hu - x₀) 1 * (b u hu - x₀) 0 ≠ 0 := by
    intro u hu hdet
    set v₁ := a u hu - x₀
    set v₂ := b u hu - x₀
    have hlt : inner ℝ u x₀ < inner ℝ u (a u hu) :=
      inner_lt_support_of_mem_interior hu.1 hx₀ (hsup u hu)
    have hΔ : 0 < inner ℝ u v₁ := by
      rw [inner_sub_right]; linarith
    have hΔ2 : inner ℝ u v₂ = inner ℝ u v₁ := by
      rw [inner_sub_right, inner_sub_right, heq u hu]
    rw [inner_eq_sum] at hΔ
    rw [inner_eq_sum, inner_eq_sum] at hΔ2
    have h0 : inner ℝ u v₁ * (v₁ 0 - v₂ 0) = 0 := by
      rw [inner_eq_sum]
      calc (u 0 * v₁ 0 + u 1 * v₁ 1) * (v₁ 0 - v₂ 0)
          = v₁ 0 * ((u 0 * v₁ 0 + u 1 * v₁ 1) - (u 0 * v₂ 0 + u 1 * v₂ 1)) +
              u 1 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by ring
        _ = 0 := by rw [hΔ2, hdet]; ring
    have h1 : inner ℝ u v₁ * (v₁ 1 - v₂ 1) = 0 := by
      rw [inner_eq_sum]
      calc (u 0 * v₁ 0 + u 1 * v₁ 1) * (v₁ 1 - v₂ 1)
          = v₁ 1 * ((u 0 * v₁ 0 + u 1 * v₁ 1) - (u 0 * v₂ 0 + u 1 * v₂ 1)) -
              u 0 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by ring
        _ = 0 := by rw [hΔ2, hdet]; ring
    have hv12 : v₁ = v₂ := by
      apply e2_ext
      · have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt (by rw [inner_eq_sum]; exact hΔ))
        linarith
      · have := (mul_eq_zero.mp h1).resolve_left (ne_of_gt (by rw [inner_eq_sum]; exact hΔ))
        linarith
    exact hab u hu (sub_left_inj.mp hv12)
  have hopen : ∀ u ∈ BadDir K, IsOpen (cone u) := by
    intro u hu
    simp only [cone, dif_pos hu]
    have hc0 : Continuous (fun z : E2 => z 0) := EuclideanSpace.proj 0 |>.continuous
    have hc1 : Continuous (fun z : E2 => z 1) := EuclideanSpace.proj 1 |>.continuous
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const
        ((((hc0.sub continuous_const).mul continuous_const).sub
          ((hc1.sub continuous_const).mul continuous_const)).div_const _)
    · exact isOpen_lt continuous_const
        (((continuous_const.mul (hc1.sub continuous_const)).sub
          (continuous_const.mul (hc0.sub continuous_const))).div_const _)
  have hne : ∀ u ∈ BadDir K, (cone u).Nonempty := by
    intro u hu
    simp only [cone, dif_pos hu]
    set v₁ := a u hu - x₀
    set v₂ := b u hu - x₀
    have hd : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet_ne u hu
    refine ⟨x₀ + v₁ + v₂, ?_, ?_⟩
    · simp only [PiLp.add_apply]
      have : ((x₀ 0 + v₁ 0 + v₂ 0 - x₀ 0) * v₂ 1 - (x₀ 1 + v₁ 1 + v₂ 1 - x₀ 1) * v₂ 0) /
          (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 1 := by
        rw [div_eq_iff hd]; ring
      linarith
    · simp only [PiLp.add_apply]
      have : (v₁ 0 * (x₀ 1 + v₁ 1 + v₂ 1 - x₀ 1) - v₁ 1 * (x₀ 0 + v₁ 0 + v₂ 0 - x₀ 0)) /
          (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 1 := by
        rw [div_eq_iff hd]; ring
      linarith
  have hmem_cone : ∀ u (hu : u ∈ BadDir K) {z : E2}, z ∈ cone u →
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z - x₀ = s • (a u hu - x₀) + t • (b u hu - x₀) := by
    intro u hu z hz
    simp only [cone, dif_pos hu, mem_ofPred_eq] at hz
    set v₁ := a u hu - x₀
    set v₂ := b u hu - x₀
    set det := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
    have hd : det ≠ 0 := hdet_ne u hu
    refine ⟨((z 0 - x₀ 0) * v₂ 1 - (z 1 - x₀ 1) * v₂ 0) / det,
      (v₁ 0 * (z 1 - x₀ 1) - v₁ 1 * (z 0 - x₀ 0)) / det, hz.1, hz.2, ?_⟩
    apply e2_ext
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd]; ring
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd]; ring
  have hdisj : (BadDir K).PairwiseDisjoint cone := by
    intro u₁ hu₁ u₂ hu₂ hne_u
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨s₁, t₁, hs₁, ht₁, hrep₁⟩ := hmem_cone u₁ hu₁ hz₁
    obtain ⟨s₂, t₂, hs₂, ht₂, hrep₂⟩ := hmem_cone u₂ hu₂ hz₂
    set l₁ := (s₁ + t₁)⁻¹
    set l₂ := (s₂ + t₂)⁻¹
    have hl₁ : 0 < l₁ := inv_pos.mpr (by linarith)
    have hl₂ : 0 < l₂ := inv_pos.mpr (by linarith)
    set q₁ := (s₁ * l₁) • a u₁ hu₁ + (t₁ * l₁) • b u₁ hu₁
    set q₂ := (s₂ * l₂) • a u₂ hu₂ + (t₂ * l₂) • b u₂ hu₂
    have hst₁ : s₁ * l₁ + t₁ * l₁ = 1 := by
      rw [← add_mul]; exact mul_inv_cancel₀ (by linarith)
    have hst₂ : s₂ * l₂ + t₂ * l₂ = 1 := by
      rw [← add_mul]; exact mul_inv_cancel₀ (by linarith)
    have hq₁_K : q₁ ∈ K := hconv.closure (ha u₁ hu₁) (hb u₁ hu₁) (by positivity) (by positivity) hst₁
    have hq₂_K : q₂ ∈ K := hconv.closure (ha u₂ hu₂) (hb u₂ hu₂) (by positivity) (by positivity) hst₂
    have hq₁_ray : q₁ - x₀ = l₁ • (z - x₀) := by
      rw [hrep₁, smul_add, smul_smul, smul_smul]
      simp only [q₁, smul_sub]
      rw [mul_comm l₁ s₁, mul_comm l₁ t₁]
      have : (s₁ * l₁) • x₀ + (t₁ * l₁) • x₀ = x₀ := by
        rw [← add_smul, hst₁, one_smul]
      calc (s₁ * l₁) • a u₁ hu₁ + (t₁ * l₁) • b u₁ hu₁ - x₀
          = (s₁ * l₁) • a u₁ hu₁ + (t₁ * l₁) • b u₁ hu₁ -
              ((s₁ * l₁) • x₀ + (t₁ * l₁) • x₀) := by rw [this]
        _ = (s₁ * l₁) • a u₁ hu₁ - (s₁ * l₁) • x₀ +
              ((t₁ * l₁) • b u₁ hu₁ - (t₁ * l₁) • x₀) := by abel
    have hq₂_ray : q₂ - x₀ = l₂ • (z - x₀) := by
      rw [hrep₂, smul_add, smul_smul, smul_smul]
      simp only [q₂, smul_sub]
      rw [mul_comm l₂ s₂, mul_comm l₂ t₂]
      have : (s₂ * l₂) • x₀ + (t₂ * l₂) • x₀ = x₀ := by
        rw [← add_smul, hst₂, one_smul]
      calc (s₂ * l₂) • a u₂ hu₂ + (t₂ * l₂) • b u₂ hu₂ - x₀
          = (s₂ * l₂) • a u₂ hu₂ + (t₂ * l₂) • b u₂ hu₂ -
              ((s₂ * l₂) • x₀ + (t₂ * l₂) • x₀) := by rw [this]
        _ = (s₂ * l₂) • a u₂ hu₂ - (s₂ * l₂) • x₀ +
              ((t₂ * l₂) • b u₂ hu₂ - (t₂ * l₂) • x₀) := by abel
    have hq₁_sup : inner ℝ u₁ q₁ = inner ℝ u₁ (a u₁ hu₁) := by
      simp only [q₁, inner_add_right, real_inner_smul_right, ← heq u₁ hu₁]
      rw [← add_mul, hst₁, one_mul]
    have hq₂_sup : inner ℝ u₂ q₂ = inner ℝ u₂ (a u₂ hu₂) := by
      simp only [q₂, inner_add_right, real_inner_smul_right, ← heq u₂ hu₂]
      rw [← add_mul, hst₂, one_mul]
    have hnot_lt : ∀ (u₁' u₂' : E2) (hu₁' : u₁' ∈ BadDir K) (q₁' q₂' : E2) (r₁ r₂ : ℝ),
        0 < r₁ → 0 < r₂ → r₁ < r₂ → q₂' ∈ K →
        q₁' - x₀ = r₁ • (z - x₀) → q₂' - x₀ = r₂ • (z - x₀) →
        inner ℝ u₁' q₁' = inner ℝ u₁' (a u₁' hu₁') → False := by
      intro u₁' _ hu₁' q₁' q₂' r₁ r₂ hr₁ hr₂ hlt hq₂' hray₁ hray₂ hsup'
      have hq₁'_combo : q₁' = (1 - r₁ / r₂) • x₀ + (r₁ / r₂) • q₂' := by
        have hr₂ne : r₂ ≠ 0 := ne_of_gt hr₂
        have h1 : q₁' = x₀ + r₁ • (z - x₀) := by rw [← hray₁]; abel
        have h2 : q₂' = x₀ + r₂ • (z - x₀) := by rw [← hray₂]; abel
        rw [h1, h2, smul_add, smul_smul, div_mul_cancel₀ _ hr₂ne]
        rw [sub_smul, one_smul]
        abel
      have hq₁'_int : q₁' ∈ interior C := by
        rw [hq₁'_combo]
        exact hconv.combo_interior_closure_mem_interior hx₀ hq₂'
          (sub_pos.mpr ((div_lt_one hr₂).mpr hlt))
          (le_of_lt (div_pos hr₁ hr₂)) (sub_add_cancel _ _)
      have hlt' := inner_lt_support_of_mem_interior hu₁'.1 hq₁'_int (hsup u₁' hu₁')
      linarith
    have hl_eq : l₁ = l₂ := by
      rcases lt_trichotomy l₁ l₂ with hlt | heq_l | hgt
      · exact False.elim (hnot_lt u₁ u₂ hu₁ q₁ q₂ l₁ l₂ hl₁ hl₂ hlt hq₂_K hq₁_ray hq₂_ray hq₁_sup)
      · exact heq_l
      · exact False.elim (hnot_lt u₂ u₁ hu₂ q₂ q₁ l₂ l₁ hl₂ hl₁ hgt hq₁_K hq₂_ray hq₁_ray hq₂_sup)
    have hq_eq : q₁ = q₂ := by
      have : q₁ - x₀ = q₂ - x₀ := by rw [hq₁_ray, hq₂_ray, hl_eq]
      exact sub_left_inj.mp this
    have hu₁_q₂ : inner ℝ u₁ q₂ = inner ℝ u₁ (a u₁ hu₁) := by rw [← hq_eq, hq₁_sup]
    have ha₂_le : inner ℝ u₁ (a u₂ hu₂) ≤ inner ℝ u₁ (a u₁ hu₁) := hsup u₁ hu₁ _ (ha u₂ hu₂)
    have hb₂_le : inner ℝ u₁ (b u₂ hu₂) ≤ inner ℝ u₁ (a u₁ hu₁) := hsup u₁ hu₁ _ (hb u₂ hu₂)
    have hcomb : (s₂ * l₂) * inner ℝ u₁ (a u₂ hu₂) + (t₂ * l₂) * inner ℝ u₁ (b u₂ hu₂) =
        inner ℝ u₁ (a u₁ hu₁) := by
      simpa only [q₂, inner_add_right, real_inner_smul_right] using hu₁_q₂
    have hcomb' : (s₂ * l₂) * inner ℝ u₁ (a u₂ hu₂) + (t₂ * l₂) * inner ℝ u₁ (b u₂ hu₂) =
        (s₂ * l₂) * inner ℝ u₁ (a u₁ hu₁) + (t₂ * l₂) * inner ℝ u₁ (a u₁ hu₁) := by
      rw [← add_mul, hst₂, one_mul]; exact hcomb
    have ha₂_eq : inner ℝ u₁ (a u₂ hu₂) = inner ℝ u₁ (a u₁ hu₁) := by
      have hs₂' : 0 < s₂ * l₂ := mul_pos hs₂ hl₂
      have ht₂' : 0 < t₂ * l₂ := mul_pos ht₂ hl₂
      nlinarith
    have hb₂_eq : inner ℝ u₁ (b u₂ hu₂) = inner ℝ u₁ (a u₁ hu₁) := by
      have hs₂' : 0 < s₂ * l₂ := mul_pos hs₂ hl₂
      have ht₂' : 0 < t₂ * l₂ := mul_pos ht₂ hl₂
      nlinarith
    have horth₁ : inner ℝ u₁ (b u₂ hu₂ - a u₂ hu₂) = 0 := by
      rw [inner_sub_right, hb₂_eq, ha₂_eq, sub_self]
    have horth₂ : inner ℝ u₂ (b u₂ hu₂ - a u₂ hu₂) = 0 := by
      rw [inner_sub_right, heq u₂ hu₂, sub_self]
    have hdne : b u₂ hu₂ - a u₂ hu₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hab u₂ hu₂))
    rcases unit_orth_eq_or_neg hu₁.1 hu₂.1 hdne horth₁ horth₂ with rfl | hneg
    · exact hne_u rfl
    · have hlt₁ : inner ℝ u₁ x₀ < inner ℝ u₁ q₁ := by
        rw [hq₁_sup]
        exact inner_lt_support_of_mem_interior hu₁.1 hx₀ (hsup u₁ hu₁)
      have hlt₂ : inner ℝ u₂ x₀ < inner ℝ u₂ q₁ := by
        rw [hq_eq, hq₂_sup]
        exact inner_lt_support_of_mem_interior hu₂.1 hx₀ (hsup u₂ hu₂)
      rw [hneg, inner_neg_left, inner_neg_left] at hlt₁
      linarith
  exact hdisj.countable_of_isOpen hopen hne

private lemma exists_good_sites {C : Set E2} (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : Fin n → E2,
      (∀ i, p i ∈ interior C) ∧
      Function.Injective p ∧
      (∀ i j₁ j₂, j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ →
        ∀ v : E2, v ≠ 0 → inner ℝ (p j₁ - p i) v = 0 → inner ℝ (p j₂ - p i) v = 0 → False) ∧
      (∀ i j, i ≠ j → (‖p i - p j‖⁻¹ • (p i - p j)) ∉ BadDir (closure C)) := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  set ρ := r / 2
  have hρ : 0 < ρ := by positivity
  let p0 : Fin n → E2 := fun i => unitVec (2 * Real.pi * (i : ℝ) / n)
  let pOf : ℝ → Fin n → E2 := fun θ i => c + ρ • unitVec (θ + 2 * Real.pi * (i : ℝ) / n)
  have hp0_inj : Function.Injective p0 := by
    intro i j hij
    have hi : 2 * Real.pi * (i : ℝ) / n ∈ Set.Ico 0 (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hn']
      have : (i : ℝ) < n := Nat.cast_lt.mpr i.2
      nlinarith [Real.pi_pos]
    have hj : 2 * Real.pi * (j : ℝ) / n ∈ Set.Ico 0 (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hn']
      have : (j : ℝ) < n := Nat.cast_lt.mpr j.2
      nlinarith [Real.pi_pos]
    have hunit_inj : Set.InjOn unitVec (Set.Ico 0 (2 * Real.pi)) := by
      intro a ha b hb hab
      have hrot : rot a (unitVec 0) = rot b (unitVec 0) := by
        rw [rot_unitVec, rot_unitVec, add_zero, add_zero]; exact hab
      have hu0 : unitVec 0 ≠ 0 := by
        intro h0
        have := norm_unitVec 0
        rw [h0, norm_zero] at this
        norm_num at this
      exact rot_injOn hu0 ha hb hrot
    have heq := hunit_inj hi hj hij
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn'] at heq
    exact Fin.ext (Nat.cast_injective heq)
  have hpOf_diff : ∀ θ i j, pOf θ i - pOf θ j = ρ • rot θ (p0 i - p0 j) := by
    intro θ i j
    simp only [pOf, p0]
    rw [add_sub_add_left_eq_sub, ← smul_sub, rot_sub, rot_unitVec, rot_unitVec]
  have hpOf_unit : ∀ θ i j, i ≠ j →
      ‖pOf θ i - pOf θ j‖⁻¹ • (pOf θ i - pOf θ j) =
        rot θ (‖p0 i - p0 j‖⁻¹ • (p0 i - p0 j)) := by
    intro θ i j hij
    rw [hpOf_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, norm_rot, mul_inv,
      smul_smul, rot_smul]
    congr 1
    field_simp [ne_of_gt hρ]
  have hBadCount : (BadDir (closure C)).Countable := BadDir_countable hconv ⟨c, hc⟩
  let forbidden : Set ℝ :=
    ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j),
      {θ ∈ Set.Ico 0 (2 * Real.pi) |
        rot θ (‖p0 i - p0 j‖⁻¹ • (p0 i - p0 j)) ∈ BadDir (closure C)}
  have hforb_count : forbidden.Countable := by
    refine Set.countable_iUnion fun i => Set.countable_iUnion fun j => Set.countable_iUnion fun hij => ?_
    set w := ‖p0 i - p0 j‖⁻¹ • (p0 i - p0 j)
    have hwne : w ≠ 0 := by
      have hne0 : p0 i - p0 j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hp0_inj h))
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne0)) hne0
    have : Countable (BadDir (closure C)) := hBadCount.to_subtype
    refine Set.countable_coe_iff.mp (Function.Injective.countable
      (f := fun x : {θ ∈ Set.Ico 0 (2 * Real.pi) | rot θ w ∈ BadDir (closure C)} =>
        (⟨rot x.1 w, x.2.2⟩ : BadDir (closure C))) ?_)
    intro x y hxy
    exact Subtype.ext (rot_injOn hwne x.2.1 y.2.1 (congrArg Subtype.val hxy))
  have hIco_uncount : ¬ (Set.Ico (0 : ℝ) (2 * Real.pi)).Countable := by
    rw [Cardinal.Real.Ico_countable_iff]
    push Not
    linarith [Real.pi_pos]
  have hex : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), θ ∉ forbidden := by
    by_contra h
    push Not at h
    exact hIco_uncount (hforb_count.mono h)
  obtain ⟨θ, hθ_mem, hθ_good⟩ := hex
  refine ⟨pOf θ, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [pOf, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      norm_unitVec, mul_one]
    dsimp only [ρ]
    linarith
  · intro i j hij
    by_contra hne
    have h0 : pOf θ i - pOf θ j = 0 := sub_eq_zero.mpr hij
    rw [hpOf_diff] at h0
    have hrot0 : rot θ (p0 i - p0 j) = 0 := (smul_eq_zero.mp h0).resolve_left (ne_of_gt hρ)
    have hnorm0 : ‖p0 i - p0 j‖ = 0 := by rw [← norm_rot θ, hrot0, norm_zero]
    exact hne (hp0_inj (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)))
  · intro i j₁ j₂ hj₁i hj₂i hj₁₂ v hv ho₁ ho₂
    have hnorm : ∀ k : Fin n, ‖pOf θ k - c‖ = ρ := fun k => by
      simp only [pOf, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
        norm_unitVec, mul_one]
    have hp_inj : ∀ a b : Fin n, a ≠ b → pOf θ a ≠ pOf θ b := fun a b hab h => by
      have h0 : pOf θ a - pOf θ b = 0 := sub_eq_zero.mpr h
      rw [hpOf_diff] at h0
      have hrot0 : rot θ (p0 a - p0 b) = 0 := (smul_eq_zero.mp h0).resolve_left (ne_of_gt hρ)
      have hnorm0 : ‖p0 a - p0 b‖ = 0 := by rw [← norm_rot θ, hrot0, norm_zero]
      exact hab (hp0_inj (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)))
    have heq12 := circle_no_three_collinear (hnorm i) (hnorm j₁) (hnorm j₂) hv
      (hp_inj j₁ i hj₁i) (hp_inj j₂ i hj₂i) ho₁ ho₂
    exact hj₁₂ (by by_contra hne; exact hp_inj j₁ j₂ hne heq12)
  · intro i j hij hbad
    rw [hpOf_unit θ i j hij] at hbad
    apply hθ_good
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hθ_mem, hbad⟩⟩⟩

/-! ### Power diagrams and their geometric properties -/

private def powerCell {n : ℕ} (S : Set E2) (p : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    Set E2 :=
  {x ∈ S | ∀ j : Fin n, ‖x - p i‖ ^ 2 - w i ≤ ‖x - p j‖ ^ 2 - w j}

private def halfBound {n : ℕ} (p : Fin n → E2) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (‖p j‖ ^ 2 - ‖p i‖ ^ 2 + w i - w j) / 2

private lemma power_ineq_iff {n : ℕ} (p : Fin n → E2) (w : Fin n → ℝ) (i j : Fin n) (x : E2) :
    ‖x - p i‖ ^ 2 - w i ≤ ‖x - p j‖ ^ 2 - w j ↔
      inner ℝ (p j - p i) x ≤ halfBound p w i j := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_comm (p j) x,
    real_inner_comm (p i) x, halfBound]
  constructor <;> intro h <;> linarith

private lemma power_strict_ineq_iff {n : ℕ} (p : Fin n → E2) (w : Fin n → ℝ) (i j : Fin n)
    (x : E2) :
    ‖x - p i‖ ^ 2 - w i < ‖x - p j‖ ^ 2 - w j ↔
      inner ℝ (p j - p i) x < halfBound p w i j := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_comm (p j) x,
    real_inner_comm (p i) x, halfBound]
  constructor <;> intro h <;> linarith

private lemma powerCell_convex {n : ℕ} {S : Set E2} (hS : Convex ℝ S)
    (p : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    Convex ℝ (powerCell S p w i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hS hx.1 hy.1 ha hb hab, fun j => ?_⟩
  rw [power_ineq_iff]
  have hxj := (power_ineq_iff p w i j x).mp (hx.2 j)
  have hyj := (power_ineq_iff p w i j y).mp (hy.2 j)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * inner ℝ (p j - p i) x + b * inner ℝ (p j - p i) y
      ≤ a * halfBound p w i j + b * halfBound p w i j := by gcongr
    _ = (a + b) * halfBound p w i j := by ring
    _ = halfBound p w i j := by rw [hab, one_mul]

private lemma powerCell_iUnion {n : ℕ} (hn : 1 ≤ n) (S : Set E2)
    (p : Fin n → E2) (w : Fin n → ℝ) :
    (⋃ i, powerCell S p w i) = S := by
  ext x
  simp only [mem_iUnion, powerCell, mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx, _⟩; exact hx
  · intro hx
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => ‖x - p j‖ ^ 2 - w j) hne
    exact ⟨i, hx, fun j => hi j (Finset.mem_univ j)⟩

private lemma powerCell_isClosed {n : ℕ} {S : Set E2} (hS : IsClosed S)
    (p : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    IsClosed (powerCell S p w i) := by
  have heq : powerCell S p w i =
      S ∩ ⋂ j : Fin n, {x : E2 | ‖x - p i‖ ^ 2 - w i ≤ ‖x - p j‖ ^ 2 - w j} := by
    ext x; simp [powerCell]
  rw [heq]
  refine hS.inter (isClosed_iInter fun j => ?_)
  exact isClosed_le (((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const)
    (((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const)

private lemma powerCell_interior_eq {n : ℕ} {C : Set E2} (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) {p : Fin n → E2} (hp : Function.Injective p)
    (w : Fin n → ℝ) (i : Fin n) :
    interior (powerCell C p w i) =
      interior C ∩ {x : E2 | ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) x < halfBound p w i j} ∧
    interior (powerCell (closure C) p w i) = interior (powerCell C p w i) := by
  let U := interior C ∩ {x : E2 | ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) x < halfBound p w i j}
  have hU_open : IsOpen U := by
    have heq : {x : E2 | ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) x < halfBound p w i j} =
        ⋂ (j : Fin n) (_ : j ≠ i), {x : E2 | inner ℝ (p j - p i) x < halfBound p w i j} := by
      ext x; simp
    rw [show U = interior C ∩ _ from rfl, heq]
    refine isOpen_interior.inter (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_)
    exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hU_sub_C : U ⊆ powerCell C p w i := by
    intro x ⟨hxC, hx⟩
    refine ⟨interior_subset hxC, fun j => ?_⟩
    rw [power_ineq_iff]
    by_cases hji : j = i
    · subst hji; simp [halfBound]
    · exact le_of_lt (hx j hji)
  have hK_sub_U : interior (powerCell (closure C) p w i) ⊆ U := by
    intro x hx
    have hxK : x ∈ interior (closure C) :=
      interior_mono (fun _ hy => hy.1) hx
    rw [hconv.interior_closure_eq_interior_of_nonempty_interior hint] at hxK
    refine ⟨hxK, fun j hji => ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    set u := p j - p i
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (fun h => hji (hp h))
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set y := x + (r / (2 * ‖u‖)) • u
    have hy_mem : y ∈ powerCell (closure C) p w i := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hdiv : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [ne_of_gt hu_pos]
      rw [hdiv]
      linarith
    have hle := (power_ineq_iff p w i j y).mp (hy_mem.2 j)
    rw [show y = x + (r / (2 * ‖u‖)) • u from rfl, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
    linarith
  have hC_sub_K : interior (powerCell C p w i) ⊆ interior (powerCell (closure C) p w i) :=
    interior_mono (fun _ hy => ⟨subset_closure hy.1, hy.2⟩)
  have hU_sub_intC : U ⊆ interior (powerCell C p w i) :=
    interior_maximal hU_sub_C hU_open
  exact ⟨subset_antisymm (hC_sub_K.trans hK_sub_U) hU_sub_intC,
    subset_antisymm (hK_sub_U.trans hU_sub_intC) hC_sub_K⟩

private lemma powerCell_pairwise_disjoint_interior {n : ℕ} {C : Set E2} (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) {p : Fin n → E2} (hp : Function.Injective p) (w : Fin n → ℝ) :
    Pairwise (fun i j => Disjoint (interior (powerCell C p w i)) (interior (powerCell C p w j))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi := ((powerCell_interior_eq hconv hint hp w i).1 ▸ hxi).2 j hij.symm
  have hj := ((powerCell_interior_eq hconv hint hp w j).1 ▸ hxj).2 i hij
  rw [← power_strict_ineq_iff] at hi hj
  linarith

private lemma powerCell_closure_eq {n : ℕ} {C : Set E2} (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) {p : Fin n → E2} (hp : Function.Injective p)
    (w : Fin n → ℝ) (i : Fin n) (hne : (interior (powerCell C p w i)).Nonempty) :
    closure (powerCell C p w i) = powerCell (closure C) p w i := by
  apply subset_antisymm
  · exact closure_minimal (fun _ hx => ⟨subset_closure hx.1, hx.2⟩)
      (powerCell_isClosed isClosed_closure p w i)
  · intro y hy
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_intC : x₀ ∈ interior C := ((powerCell_interior_eq hconv hint hp w i).1 ▸ hx₀).1
    have hx₀_cell : x₀ ∈ powerCell C p w i := interior_subset hx₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    let R := dist y x₀ + 1
    have hR : 0 < R := by positivity
    set t := min (1 : ℝ) (ε / (2 * R))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    set z := t • x₀ + (1 - t) • y
    refine ⟨z, ?_, ?_⟩
    · refine ⟨interior_subset (hconv.combo_interior_closure_mem_interior hx₀_intC hy.1 ht_pos
        (sub_nonneg.mpr ht_le1) (add_sub_cancel _ _)), fun j => ?_⟩
      rw [power_ineq_iff]
      have hx0j := (power_ineq_iff p w i j x₀).mp (hx₀_cell.2 j)
      have hyj := (power_ineq_iff p w i j y).mp (hy.2 j)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith
    · rw [dist_eq_norm]
      have hsub : y - z = t • (y - x₀) := by
        simp only [z, sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
      have ht_le : t ≤ ε / (2 * R) := min_le_right _ _
      have h1 : t * dist y x₀ ≤ (ε / (2 * R)) * dist y x₀ :=
        mul_le_mul_of_nonneg_right ht_le dist_nonneg
      have h2 : (ε / (2 * R)) * dist y x₀ < ε := by
        have hlt : dist y x₀ < 2 * R := by linarith [dist_nonneg (x := y) (y := x₀)]
        have : (ε / (2 * R)) * dist y x₀ < (ε / (2 * R)) * (2 * R) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      linarith

private lemma powerCell_subsingleton_of_interior_empty {n : ℕ} {C : Set E2}
    (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    {p : Fin n → E2} (hp_inj : Function.Injective p)
    (hp_col : ∀ i j₁ j₂, j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ →
      ∀ v : E2, v ≠ 0 → inner ℝ (p j₁ - p i) v = 0 → inner ℝ (p j₂ - p i) v = 0 → False)
    (hp_bad : ∀ i j, i ≠ j → (‖p i - p j‖⁻¹ • (p i - p j)) ∉ BadDir (closure C))
    (w : Fin n → ℝ) (i : Fin n)
    (hempty : interior (powerCell (closure C) p w i) = ∅) :
    (powerCell (closure C) p w i).Subsingleton := by
  intro a ha b hb
  by_contra hab
  set K := closure C
  set m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm : m ∈ powerCell K p w i :=
    powerCell_convex hconv.closure p w i ha hb (by norm_num) (by norm_num) (by norm_num)
  have hactive_orth : ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) m = halfBound p w i j →
      inner ℝ (p j - p i) a = halfBound p w i j ∧
      inner ℝ (p j - p i) b = halfBound p w i j ∧
      inner ℝ (p j - p i) (b - a) = 0 := by
    intro j _ hjm
    have hja := (power_ineq_iff p w i j a).mp (ha.2 j)
    have hjb := (power_ineq_iff p w i j b).mp (hb.2 j)
    have havg : (1 / 2 : ℝ) * inner ℝ (p j - p i) a + (1 / 2 : ℝ) * inner ℝ (p j - p i) b =
        halfBound p w i j := by
      simpa only [m, inner_add_right, real_inner_smul_right] using hjm
    have heqa : inner ℝ (p j - p i) a = halfBound p w i j := by linarith
    have heqb : inner ℝ (p j - p i) b = halfBound p w i j := by linarith
    exact ⟨heqa, heqb, by rw [inner_sub_right, heqb, heqa, sub_self]⟩
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hint_eq := (powerCell_interior_eq hconv hint hp_inj w i)
  have hno_pt : ∀ x ∈ interior C, ¬ ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) x < halfBound p w i j := by
    intro x hxC hx
    have : x ∈ interior (powerCell K p w i) := by
      rw [hint_eq.2, hint_eq.1]
      exact ⟨hxC, hx⟩
    rw [hempty] at this
    exact this
  by_cases hexJ : ∃ j₀ : Fin n, j₀ ≠ i ∧ inner ℝ (p j₀ - p i) m = halfBound p w i j₀
  · obtain ⟨j₀, hj₀i, hj₀m⟩ := hexJ
    have hstrict_other : ∀ j : Fin n, j ≠ i → j ≠ j₀ →
        inner ℝ (p j - p i) m < halfBound p w i j := by
      intro j hji hjj₀
      have hle := (power_ineq_iff p w i j m).mp (hm.2 j)
      refine lt_of_le_of_ne hle fun heq_j => ?_
      have h1 := (hactive_orth j₀ hj₀i hj₀m).2.2
      have h2 := (hactive_orth j hji heq_j).2.2
      exact hp_col i j₀ j hj₀i hji hjj₀.symm (b - a) hba_ne h1 h2
    by_cases hex_z : ∃ z ∈ interior C, inner ℝ (p j₀ - p i) z < halfBound p w i j₀
    · obtain ⟨z, hz_int, hz_lt⟩ := hex_z
      let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ j ≠ j₀)
      have hcont : Continuous (fun t : ℝ => t • z + (1 - t) • m) := by fun_prop
      have hev : ∀ j ∈ S, ∀ᶠ t in 𝓝 (0 : ℝ),
          inner ℝ (p j - p i) (t • z + (1 - t) • m) < halfBound p w i j := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hval : inner ℝ (p j - p i) ((0 : ℝ) • z + (1 - (0 : ℝ)) • m) < halfBound p w i j := by
          simpa using hstrict_other j hj.1 hj.2
        have hc : Continuous (fun t : ℝ => inner ℝ (p j - p i) (t • z + (1 - t) • m)) :=
          continuous_const.inner hcont
        exact (isOpen_Iio.preimage hc).mem_nhds hval
      have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ S,
          inner ℝ (p j - p i) (t • z + (1 - t) • m) < halfBound p w i j :=
        Filter.eventually_all_finset S |>.mpr hev
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
      set t := min (1 : ℝ) (δ / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      set x := t • z + (1 - t) • m
      have hx_int : x ∈ interior C :=
        hconv.combo_interior_closure_mem_interior hz_int hm.1 ht_pos (sub_nonneg.mpr ht_le1)
          (add_sub_cancel _ _)
      refine hno_pt x hx_int fun j hji => ?_
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        simp only [x, inner_add_right, real_inner_smul_right, hj₀m]
        nlinarith
      · exact hδ ht_dist j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hjj₀⟩)
    · push Not at hex_z
      have hall_K : ∀ z ∈ K, halfBound p w i j₀ ≤ inner ℝ (p j₀ - p i) z := by
        intro z hz
        dsimp only [K] at hz
        rw [← hconv.closure_interior_eq_closure_of_nonempty_interior hint] at hz
        have hcl : IsClosed {y : E2 | halfBound p w i j₀ ≤ inner ℝ (p j₀ - p i) y} :=
          isClosed_le continuous_const (continuous_const.inner continuous_id)
        exact closure_minimal hex_z hcl hz
      have hne_p : p i - p j₀ ≠ 0 := sub_ne_zero.mpr (fun h => hj₀i (hp_inj h).symm)
      have hnorm_pos : 0 < ‖p i - p j₀‖ := norm_pos_iff.mpr hne_p
      set u := ‖p i - p j₀‖⁻¹ • (p i - p j₀)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have h_eqa := (hactive_orth j₀ hj₀i hj₀m).1
      have h_eqb := (hactive_orth j₀ hj₀i hj₀m).2.1
      have hu_inner : ∀ y : E2, inner ℝ u y = -‖p i - p j₀‖⁻¹ * inner ℝ (p j₀ - p i) y := by
        intro y
        have hneg : p i - p j₀ = -(p j₀ - p i) := by abel
        rw [show u = ‖p i - p j₀‖⁻¹ • (p i - p j₀) from rfl, hneg, real_inner_smul_left,
          inner_neg_left]
        ring
      have hbad : u ∈ BadDir K := by
        refine ⟨hu_norm, a, ha.1, b, hb.1, hab, fun z hz => ?_, ?_⟩
        · rw [hu_inner, hu_inner, h_eqa]
          have h1 := hall_K z hz
          have hinv : 0 < ‖p i - p j₀‖⁻¹ := inv_pos.mpr hnorm_pos
          nlinarith
        · rw [hu_inner, hu_inner, h_eqa, h_eqb]
      exact hp_bad i j₀ hj₀i.symm hbad
  · push Not at hexJ
    have hm_strict : ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) m < halfBound p w i j :=
      fun j hji => lt_of_le_of_ne ((power_ineq_iff p w i j m).mp (hm.2 j)) (hexJ j hji)
    let V := {x : E2 | ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) x < halfBound p w i j}
    have hV_open : IsOpen V := by
      have heq : V = ⋂ (j : Fin n) (_ : j ≠ i),
          {x : E2 | inner ℝ (p j - p i) x < halfBound p w i j} := by
        ext x; simp [V]
      rw [heq]
      exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hm_cl : m ∈ closure (interior C) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact hm.1
    obtain ⟨x, hxV, hxC⟩ := mem_closure_iff.mp hm_cl V hV_open hm_strict
    exact hno_pt x hxC hxV

private lemma powerCell_zero_nonempty_interior {n : ℕ} {C : Set E2} (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) {p : Fin n → E2} (hp_int : ∀ i, p i ∈ interior C)
    (hp_inj : Function.Injective p) (i : Fin n) :
    (interior (powerCell (closure C) p 0 i)).Nonempty := by
  refine ⟨p i, ?_⟩
  rw [(powerCell_interior_eq hconv hint hp_inj 0 i).2,
    (powerCell_interior_eq hconv hint hp_inj 0 i).1]
  refine ⟨hp_int i, fun j hji => ?_⟩
  rw [← power_strict_ineq_iff]
  simp only [Pi.zero_apply, sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hji (hp_inj h).symm)))

private lemma powerCell_shift {n : ℕ} (S : Set E2) (p : Fin n → E2) (w : Fin n → ℝ)
    (c : ℝ) (i : Fin n) :
    powerCell S p (fun j => w j - c) i = powerCell S p w i := by
  ext x
  simp only [powerCell, mem_ofPred_eq]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun j => by linarith [h j]⟩

private lemma powerCell_mono {n : ℕ} (S : Set E2) (p : Fin n → E2) {w w' : Fin n → ℝ} {i : Fin n}
    (h : ∀ j : Fin n, w' j - w' i ≤ w j - w i) :
    powerCell S p w i ⊆ powerCell S p w' i := by
  intro x ⟨hx, hcell⟩
  refine ⟨hx, fun j => by linarith [hcell j, h j]⟩

/-! ### Continuity of functionals on power cells -/

private lemma diam_powerCell_tendsto_zero_of_subsingleton {n : ℕ} {K : Set E2}
    (hK : IsCompact K) (p : Fin n → E2) (w : Fin n → ℝ) (i : Fin n)
    (hsub : (powerCell K p w i).Subsingleton) :
    Tendsto (fun w' => Metric.diam (powerCell K p w' i)) (𝓝 w) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hex : ∀ k : ℕ, ∃ w' : Fin n → ℝ, dist w' w < ((k : ℝ) + 1)⁻¹ ∧
      ε ≤ Metric.diam (powerCell K p w' i) := by
    intro k
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    by_contra hno
    push Not at hno
    apply hnot
    exact Metric.eventually_nhds_iff.mpr ⟨((k : ℝ) + 1)⁻¹, hpos, fun w' hw' => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
      exact hno w' hw'⟩
  choose ws hws_dist hws_diam using hex
  have hex_pts : ∀ k : ℕ, ∃ a ∈ powerCell K p (ws k) i, ∃ b ∈ powerCell K p (ws k) i,
      ε / 2 ≤ dist a b := by
    intro k
    by_contra hno
    push Not at hno
    have hle : Metric.diam (powerCell K p (ws k) i) ≤ ε / 2 :=
      Metric.diam_le_of_forall_dist_le (by linarith) (fun a ha b hb => le_of_lt (hno a ha b hb))
    linarith [hws_diam k]
  choose as has bs hbs hdist_ab using hex_pts
  have hKK : IsCompact (K ×ˢ K) := hK.prod hK
  have hmem : ∀ k : ℕ, (as k, bs k) ∈ K ×ˢ K := fun k => ⟨(has k).1, (hbs k).1⟩
  obtain ⟨⟨a, b⟩, ⟨haK, hbK⟩, φ, hφ_mono, hφ_lim⟩ := hKK.tendsto_subseq hmem
  have ha_lim : Tendsto (fun k => as (φ k)) atTop (𝓝 a) :=
    (continuous_fst.tendsto (a, b)).comp hφ_lim
  have hb_lim : Tendsto (fun k => bs (φ k)) atTop (𝓝 b) :=
    (continuous_snd.tendsto (a, b)).comp hφ_lim
  have hws_coord : ∀ j : Fin n, Tendsto (fun k => ws (φ k) j) atTop (𝓝 (w j)) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => ?_⟩
    have h0 : dist (ws (φ k) j) (w j) ≤ dist (ws (φ k)) w := dist_le_pi_dist (ws (φ k)) w j
    have h1 := hws_dist (φ k)
    have h2 : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (le_trans hk (hφ_mono.id_le k))
    have h3 : ((φ k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    rw [one_div] at hN
    linarith
  have hlim_cell : ∀ (xs : ℕ → E2) (x : E2), x ∈ K →
      (∀ k, xs k ∈ powerCell K p (ws k) i) →
      Tendsto (fun k => xs (φ k)) atTop (𝓝 x) → x ∈ powerCell K p w i := by
    intro xs x hxK hxs hx_lim
    refine ⟨hxK, fun j => ?_⟩
    have hc_norm : ∀ q : E2, Continuous (fun z : E2 => ‖z - q‖ ^ 2) := fun q =>
      ((continuous_id.sub continuous_const).norm).pow 2
    have hl : Tendsto (fun k => ‖xs (φ k) - p i‖ ^ 2 - ws (φ k) i) atTop (𝓝 (‖x - p i‖ ^ 2 - w i)) :=
      (((hc_norm (p i)).tendsto x).comp hx_lim).sub (hws_coord i)
    have hr : Tendsto (fun k => ‖xs (φ k) - p j‖ ^ 2 - ws (φ k) j) atTop (𝓝 (‖x - p j‖ ^ 2 - w j)) :=
      (((hc_norm (p j)).tendsto x).comp hx_lim).sub (hws_coord j)
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun k => (hxs (φ k)).2 j)
  have ha_cell : a ∈ powerCell K p w i := hlim_cell as a haK has ha_lim
  have hb_cell : b ∈ powerCell K p w i := hlim_cell bs b hbK hbs hb_lim
  have hdist_lim : Tendsto (fun k => dist (as (φ k)) (bs (φ k))) atTop (𝓝 (dist a b)) :=
    ha_lim.dist hb_lim
  have hab_dist : ε / 2 ≤ dist a b :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun k => hdist_ab (φ k))
  have hab_eq : a = b := hsub ha_cell hb_cell
  rw [hab_eq, dist_self] at hab_dist
  linarith

private lemma continuous_mu_powerCell {n : ℕ} (hn : 2 ≤ n) {C : Set E2}
    (hconv : Convex ℝ C) (hbdd : Bornology.IsBounded C) (hint : (interior C).Nonempty)
    {p : Fin n → E2} (hp_inj : Function.Injective p)
    (hp_col : ∀ i j₁ j₂, j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ →
      ∀ v : E2, v ≠ 0 → inner ℝ (p j₁ - p i) v = 0 → inner ℝ (p j₂ - p i) v = 0 → False)
    (hp_bad : ∀ i j, i ≠ j → (‖p i - p j‖⁻¹ • (p i - p j)) ∉ BadDir (closure C))
    (μ : Set E2 → ℝ)
    (hzero : ∀ S, S.Subsingleton → μ S = 0)
    (hhaus : ∀ A B : Set E2, ∀ ε : ℝ, A.Nonempty → B.Nonempty →
      Bornology.IsBounded A → Bornology.IsBounded B → 0 ≤ ε →
      (∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ ε) → μ A ≤ μ B + 2 * ε)
    (hbound : ∀ S, Bornology.IsBounded S → 0 ≤ μ S ∧ μ S ≤ Metric.diam S)
    (i : Fin n) :
    Continuous (fun w : Fin n → ℝ => μ (powerCell (closure C) p w i)) := by
  set K := closure C
  have hK_bdd : Bornology.IsBounded K := hbdd.closure
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hK_bdd
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hne_int : (interior (powerCell K p w i)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne_int
    have hx₀_spec := (powerCell_interior_eq hconv hint hp_inj w i)
    have hx₀_U : x₀ ∈ interior C ∧
        ∀ j : Fin n, j ≠ i → inner ℝ (p j - p i) x₀ < halfBound p w i j := by
      rwa [hx₀_spec.2, hx₀_spec.1] at hx₀
    have hS_ne : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
      have : 1 < Fintype.card (Fin n) := by simp; omega
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card this i
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
    let δ := (Finset.univ.erase i).inf' hS_ne
      (fun j => halfBound p w i j - inner ℝ (p j - p i) x₀)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      linarith [hx₀_U.2 j hji]
    have hδ_le : ∀ j : Fin n, j ≠ i → δ ≤ halfBound p w i j - inner ℝ (p j - p i) x₀ :=
      fun j hji => Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    set R := Metric.diam K + 1
    have hR_pos : 0 < R := by linarith [Metric.diam_nonneg (s := K)]
    have hnorm_le_R : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R := fun x hx y hy => by
      rw [← dist_eq_norm]
      linarith [Metric.dist_le_diam_of_mem hK_bdd hx hy]
    rw [Metric.continuousAt_iff]
    intro ε hε
    set η := min (δ / 2) (ε * δ / (8 * R))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη_pos, fun w' hw' => ?_⟩
    have hdw : ∀ j : Fin n, |halfBound p w' i j - halfBound p w i j| ≤ dist w' w := by
      intro j
      have hsub : halfBound p w' i j - halfBound p w i j =
          ((w' i - w i) - (w' j - w j)) / 2 := by simp [halfBound]; ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |w' i - w i| ≤ dist w' w := by
        simpa [Real.dist_eq] using dist_le_pi_dist w' w i
      have h2 : |w' j - w j| ≤ dist w' w := by
        simpa [Real.dist_eq] using dist_le_pi_dist w' w j
      have h3 : |(w' i - w i) - (w' j - w j)| ≤ |w' i - w i| + |w' j - w j| := abs_sub _ _
      linarith
    have hd_lt : dist w' w < δ / 2 := lt_of_lt_of_le hw' (min_le_left _ _)
    have hx₀_K : x₀ ∈ K := subset_closure (interior_subset hx₀_U.1)
    have hx₀_w : x₀ ∈ powerCell K p w i := interior_subset hx₀
    have hx₀_w' : x₀ ∈ powerCell K p w' i := by
      refine ⟨hx₀_K, fun j => ?_⟩
      rw [power_ineq_iff]
      by_cases hji : j = i
      · subst hji; simp [halfBound]
      · have h1 := hδ_le j hji
        have h2 := (abs_le.mp (hdw j)).1
        linarith
    have hcell_bdd : ∀ u : Fin n → ℝ, Bornology.IsBounded (powerCell K p u i) :=
      fun u => hK_bdd.subset (fun _ hx => hx.1)
    set t₁ := dist w' w / δ
    have ht₁_nn : 0 ≤ t₁ := div_nonneg dist_nonneg (le_of_lt hδ_pos)
    have ht₁_le1 : t₁ ≤ 1 := by
      rw [div_le_one hδ_pos]; linarith
    have h_ww' : ∀ a ∈ powerCell K p w i, ∃ b ∈ powerCell K p w' i, ‖a - b‖ ≤ t₁ * R := by
      intro a ha
      set b := (1 - t₁) • a + t₁ • x₀
      refine ⟨b, ?_, ?_⟩
      · refine ⟨hconv.closure ha.1 hx₀_K (sub_nonneg.mpr ht₁_le1) ht₁_nn (sub_add_cancel _ _), fun j => ?_⟩
        rw [power_ineq_iff]
        by_cases hji : j = i
        · subst hji; simp [halfBound]
        · have haj := (power_ineq_iff p w i j a).mp (ha.2 j)
          have h1 := hδ_le j hji
          have h2 := (abs_le.mp (hdw j)).1
          have htδ : t₁ * δ = dist w' w := div_mul_cancel₀ _ (ne_of_gt hδ_pos)
          rw [show b = (1 - t₁) • a + t₁ • x₀ from rfl, inner_add_right,
            real_inner_smul_right, real_inner_smul_right]
          nlinarith
      · have hsub : a - b = t₁ • (a - x₀) := by
          simp only [b, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁_nn]
        exact mul_le_mul_of_nonneg_left (hnorm_le_R a ha.1 x₀ hx₀_K) ht₁_nn
    set t₂ := 2 * dist w' w / δ
    have ht₂_nn : 0 ≤ t₂ := by positivity
    have ht₂_le1 : t₂ ≤ 1 := by
      rw [div_le_one hδ_pos]; linarith
    have h_w'w : ∀ a ∈ powerCell K p w' i, ∃ b ∈ powerCell K p w i, ‖a - b‖ ≤ t₂ * R := by
      intro a ha
      set b := (1 - t₂) • a + t₂ • x₀
      refine ⟨b, ?_, ?_⟩
      · refine ⟨hconv.closure ha.1 hx₀_K (sub_nonneg.mpr ht₂_le1) ht₂_nn (sub_add_cancel _ _), fun j => ?_⟩
        rw [power_ineq_iff]
        by_cases hji : j = i
        · subst hji; simp [halfBound]
        · have haj := (power_ineq_iff p w' i j a).mp (ha.2 j)
          have h1 := hδ_le j hji
          have h2 := (abs_le.mp (hdw j)).1
          have h3 := (abs_le.mp (hdw j)).2
          have htδ : t₂ * (δ / 2) = dist w' w := by
            simp only [t₂]; field_simp [ne_of_gt hδ_pos]
          rw [show b = (1 - t₂) • a + t₂ • x₀ from rfl, inner_add_right,
            real_inner_smul_right, real_inner_smul_right]
          nlinarith
      · have hsub : a - b = t₂ • (a - x₀) := by
          simp only [b, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₂_nn]
        exact mul_le_mul_of_nonneg_left (hnorm_le_R a ha.1 x₀ hx₀_K) ht₂_nn
    have hle1 := hhaus _ _ (t₁ * R) ⟨x₀, hx₀_w⟩ ⟨x₀, hx₀_w'⟩ (hcell_bdd w) (hcell_bdd w')
      (by positivity) h_ww'
    have hle2 := hhaus _ _ (t₂ * R) ⟨x₀, hx₀_w'⟩ ⟨x₀, hx₀_w⟩ (hcell_bdd w') (hcell_bdd w)
      (by positivity) h_w'w
    rw [Real.dist_eq, abs_lt]
    have hbound_eps : 2 * (t₂ * R) < ε := by
      have hw'_lt : dist w' w < ε * δ / (8 * R) := lt_of_lt_of_le hw' (min_le_right _ _)
      have h1 : 2 * (t₂ * R) = 4 * R / δ * dist w' w := by
        simp only [t₂]; ring
      rw [h1]
      have h2 : 4 * R / δ * dist w' w < 4 * R / δ * (ε * δ / (8 * R)) :=
        mul_lt_mul_of_pos_left hw'_lt (by positivity)
      have h3 : 4 * R / δ * (ε * δ / (8 * R)) = ε / 2 := by
        field_simp [ne_of_gt hδ_pos, ne_of_gt hR_pos]; ring
      linarith
    have h12 : t₁ * R ≤ t₂ * R := by
      have : t₁ ≤ t₂ := by
        simp only [t₁, t₂]
        exact div_le_div_of_nonneg_right (by linarith [dist_nonneg (x := w') (y := w)]) (le_of_lt hδ_pos)
      exact mul_le_mul_of_nonneg_right this (le_of_lt hR_pos)
    constructor <;> linarith
  · rw [not_nonempty_iff_eq_empty] at hne_int
    have hsub : (powerCell K p w i).Subsingleton :=
      powerCell_subsingleton_of_interior_empty hconv hint hp_inj hp_col hp_bad w i hne_int
    have hval : μ (powerCell K p w i) = 0 := hzero _ hsub
    rw [ContinuousAt, hval]
    have hdiam0 := diam_powerCell_tendsto_zero_of_subsingleton hK_comp p w i hsub
    exact squeeze_zero (fun w' => (hbound _ (hK_bdd.subset (fun _ hx => hx.1))).1)
      (fun w' => (hbound _ (hK_bdd.subset (fun _ hx => hx.1))).2) hdiam0

/-! ### General equal-functional division theorem via perturbed max-min -/

private lemma exists_equal_functional_division {n : ℕ} (hn : 1 ≤ n)
    {C : Set E2} (hconv : Convex ℝ C) (hbdd : Bornology.IsBounded C) (hint : (interior C).Nonempty)
    (μ : Set E2 → ℝ)
    (hmono : ∀ A B : Set E2, Bornology.IsBounded B → A ⊆ B → μ A ≤ μ B)
    (hzero : ∀ S, S.Subsingleton → μ S = 0)
    (hpos : ∀ S, Bornology.IsBounded S → (interior S).Nonempty → 0 < μ S)
    (hhaus : ∀ A B : Set E2, ∀ ε : ℝ, A.Nonempty → B.Nonempty →
      Bornology.IsBounded A → Bornology.IsBounded B → 0 ≤ ε →
      (∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ ε) → μ A ≤ μ B + 2 * ε)
    (hbound : ∀ S, Bornology.IsBounded S → 0 ≤ μ S ∧ μ S ≤ Metric.diam S)
    (hclos : ∀ S, S.Nonempty → Bornology.IsBounded S → μ (closure S) = μ S) :
    ∃ P : Fin n → Set E2,
      (∀ i, Convex ℝ (P i)) ∧ (∀ i, (interior (P i)).Nonempty) ∧
      (⋃ i, P i) = C ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      ∃ v : ℝ, ∀ i, μ (P i) = v := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨fun _ => C, fun _ => hconv, fun _ => hint, ?_, ?_, μ C, fun _ => rfl⟩
    · exact Set.iUnion_const C
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp_int, hp_inj, hp_col, hp_bad⟩ := exists_good_sites hconv hint n hn
  set K := closure C
  have hK_bdd : Bornology.IsBounded K := hbdd.closure
  let f : (Fin n → ℝ) → Fin n → ℝ := fun w i => μ (powerCell K p w i)
  have hf_cont : ∀ i : Fin n, Continuous (fun w => f w i) := fun i =>
    continuous_mu_powerCell hn2 hconv hbdd hint hp_inj hp_col hp_bad μ hzero hhaus hbound i
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hf0_pos : ∀ i : Fin n, 0 < f 0 i := fun i =>
    hpos _ (hK_bdd.subset (fun _ hx => hx.1)) (powerCell_zero_nonempty_interior hconv hint hp_int hp_inj i)
  let c₀ : ℝ := Finset.univ.inf' huniv_ne (fun i => f 0 i)
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ => hf0_pos i
  obtain ⟨B, hB⟩ := hK_bdd.subset_closedBall (0 : E2)
  have hB_K : ∀ x ∈ K, ‖x‖ ≤ max B 0 := fun x hx => by
    have := Metric.mem_closedBall.mp (hB hx)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left _ _)
  set B' := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right _ _
  have hB_p : ∀ i : Fin n, ‖p i‖ ≤ B' := fun i => hB_K (p i) (subset_closure (interior_subset (hp_int i)))
  set M : ℝ := 4 * B' ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ x ∈ K, ∀ i j : Fin n, ‖x - p i‖ ^ 2 - ‖x - p j‖ ^ 2 < M := by
    intro x hx i j
    have h1 : ‖x - p i‖ ≤ 2 * B' := by
      calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
        _ ≤ B' + B' := add_le_add (hB_K x hx) (hB_p i)
        _ = 2 * B' := by ring
    have h2 : ‖x - p i‖ ^ 2 ≤ 4 * B' ^ 2 := by nlinarith [norm_nonneg (x - p i)]
    nlinarith [sq_nonneg ‖x - p j‖]
  let F : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun ε w i =>
    f w i + ε * (w i - (∑ j : Fin n, w j) / (n : ℝ))
  let m : ℝ → (Fin n → ℝ) → ℝ := fun ε w =>
    Finset.univ.inf' huniv_ne (fun i => F ε w i)
  have hF_cont : ∀ ε i, Continuous (fun w => F ε w i) := fun ε i => by
    have h1 := hf_cont i
    have h2 : Continuous (fun w : Fin n → ℝ => w i - (∑ j : Fin n, w j) / (n : ℝ)) := by
      refine (continuous_apply i).sub ?_
      exact (continuous_finsetSum Finset.univ fun j _ => continuous_apply j).div_const _
    exact h1.add (continuous_const.mul h2)
  have hm_cont_aux : ∀ (ε : ℝ) (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun w => s.inf' hs (fun i => F ε w i)) := by
    intro ε s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
    | cons a t ha ih =>
      intro hne
      by_cases ht : t.Nonempty
      · have heq : (fun w => (Finset.cons a t ha).inf' hne (fun i => F ε w i)) =
            (fun w => min (F ε w a) (t.inf' ht (fun i => F ε w i))) := by
          ext w
          exact Finset.inf'_cons (f := fun i => F ε w i) ht
        rw [heq]
        exact (hF_cont ε a).min (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        simpa using hF_cont ε a
  have hm_cont : ∀ ε, Continuous (m ε) := fun ε => hm_cont_aux ε Finset.univ huniv_ne
  have hF_shift : ∀ ε w c i, F ε (fun j => w j - c) i = F ε w i := by
    intro ε w c i
    simp only [F, f, powerCell_shift]
    have hsum : ∑ j : Fin n, (w j - c) = (∑ j : Fin n, w j) - (n : ℝ) * c := by
      simp [Finset.sum_sub_distrib]
    rw [hsum]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 2
    field_simp [hn_ne]
    ring
  have hm_shift : ∀ ε w c, m ε (fun j => w j - c) = m ε w := by
    intro ε w c
    simp only [m, hF_shift]
  have hm_zero : ∀ ε, m ε 0 = c₀ := by
    intro ε
    simp [m, F, c₀]
  let Q : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) M)
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_Q : (0 : Fin n → ℝ) ∈ Q := fun _ _ => ⟨le_refl 0, le_of_lt hM_pos⟩
  have hQ_ne : Q.Nonempty := ⟨0, h0_Q⟩
  have hex_eps : ∀ ε : ℝ, 0 < ε → ∃ wε ∈ Q,
      (∀ i j : Fin n, F ε wε i = F ε wε j) ∧ (∀ i : Fin n, c₀ ≤ F ε wε i) := by
    intro ε hε
    obtain ⟨wε, hwε_Q, hwε_max⟩ := hQ_comp.exists_isMaxOn hQ_ne (hm_cont ε).continuousOn
    have hwε_ge0 : c₀ ≤ m ε wε := by
      rw [← hm_zero ε]
      exact hwε_max h0_Q
    have hwε_global : ∀ w : Fin n → ℝ, m ε w ≤ m ε wε := by
      intro w
      let w_min := Finset.univ.inf' huniv_ne w
      let w' : Fin n → ℝ := fun j => w j - w_min
      rw [← hm_shift ε w w_min]
      have hw'_nn : ∀ j, 0 ≤ w' j := fun j =>
        sub_nonneg.mpr (Finset.inf'_le w (Finset.mem_univ j))
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' huniv_ne w
      have hw'_i0 : w' i₀ = 0 := sub_eq_zero.mpr hi₀.symm
      by_cases hleM : ∀ j, w' j ≤ M
      · exact hwε_max (fun j _ => ⟨hw'_nn j, hleM j⟩)
      · push Not at hleM
        obtain ⟨j₀, hj₀⟩ := hleM
        have hempty_i0 : powerCell K p w' i₀ = ∅ := by
          ext x
          simp only [powerCell, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_forall]
          intro hx
          refine ⟨j₀, ?_⟩
          push Not
          have hgap := hM_bound x hx j₀ i₀
          linarith
        have hf_i0 : f w' i₀ = 0 := by
          simp only [f, hempty_i0]
          exact hzero ∅ Set.subsingleton_empty
        have hsum_pos : 0 < ∑ j : Fin n, w' j := by
          have h1 : w' j₀ ≤ ∑ j : Fin n, w' j :=
            Finset.single_le_sum (fun j _ => hw'_nn j) (Finset.mem_univ j₀)
          linarith
        have hF_neg : F ε w' i₀ < 0 := by
          simp only [F, hf_i0, hw'_i0, zero_add, zero_sub]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have : 0 < ε * ((∑ j : Fin n, w' j) / (n : ℝ)) := by positivity
          linarith
        have hm_le : m ε w' ≤ F ε w' i₀ :=
          Finset.inf'_le (fun i => F ε w' i) (Finset.mem_univ i₀)
        linarith
    have hall_eq : ∀ i : Fin n, F ε wε i = m ε wε := by
      set v := m ε wε
      let I : Finset (Fin n) := Finset.univ.filter (fun i => F ε wε i = v)
      have hI_ne : I.Nonempty := by
        obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' huniv_ne (fun i => F ε wε i)
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
      by_contra hnot_all
      push Not at hnot_all
      obtain ⟨k₀, hk₀⟩ := hnot_all
      let wδ : ℝ → Fin n → ℝ := fun δ i => if i ∈ I then wε i + δ else wε i
      have hwδ_cont : Continuous wδ := continuous_pi fun i => by
        by_cases hi : i ∈ I
        · simp only [wδ, if_pos hi]; exact continuous_const.add continuous_id
        · simp only [wδ, if_neg hi]; exact continuous_const
      have hev_Ic : ∀ k ∈ Iᶜ, ∀ᶠ δ in 𝓝 (0 : ℝ), v < F ε (wδ δ) k := by
        intro k hk
        have hk_notI : k ∉ I := Finset.mem_compl.mp hk
        have hk_gt : v < F ε wε k := by
          have hle : v ≤ F ε wε k := Finset.inf'_le (fun i => F ε wε i) (Finset.mem_univ k)
          have hne : F ε wε k ≠ v := fun h => hk_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
          exact lt_of_le_of_ne hle hne.symm
        have hval : v < F ε (wδ 0) k := by
          have hw0 : wδ 0 = wε := by ext i; by_cases hi : i ∈ I <;> simp [wδ, hi]
          rwa [hw0]
        have hc : Continuous (fun δ => F ε (wδ δ) k) := (hF_cont ε k).comp hwδ_cont
        exact (isOpen_Ioi.preimage hc).mem_nhds hval
      have hall_Ic := (Filter.eventually_all_finset Iᶜ).mpr hev_Ic
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hall_Ic
      set δ := r / 2
      have hδ_pos : 0 < δ := by positivity
      have hδ_dist : dist δ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        dsimp only [δ]
        linarith
      have hgt_all : ∀ j : Fin n, v < F ε (wδ δ) j := by
        intro j
        by_cases hjI : j ∈ I
        · have hj_eq : F ε wε j = v := (Finset.mem_filter.mp hjI).2
          have hsub_cell : powerCell K p wε j ⊆ powerCell K p (wδ δ) j := by
            apply powerCell_mono
            intro l
            by_cases hlI : l ∈ I
            · simp [wδ, hjI, hlI]
            · simp only [wδ, if_pos hjI, if_neg hlI]; linarith
          have hf_le : f wε j ≤ f (wδ δ) j :=
            hmono _ _ (hK_bdd.subset (fun _ hx => hx.1)) hsub_cell
          have hsum_δ : ∑ l : Fin n, wδ δ l = (∑ l : Fin n, wε l) + (I.card : ℝ) * δ := by
            have h1 : (fun l : Fin n => wδ δ l) =
                (fun l : Fin n => wε l + if l ∈ I then δ else 0) := by
              ext l; by_cases hl : l ∈ I <;> simp [wδ, hl]
            rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          have hcard_lt : (I.card : ℝ) < (n : ℝ) := by
            have hlt : I.card < Fintype.card (Fin n) := by
              have hne_univ : I ≠ Finset.univ := fun h => by
                have hkI : k₀ ∈ I := h ▸ Finset.mem_univ k₀
                exact hk₀ (Finset.mem_filter.mp hkI).2
              exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
            simpa using (Nat.cast_lt (α := ℝ)).mpr hlt
          have hpert_lt : wε j - (∑ l : Fin n, wε l) / (n : ℝ) <
              wδ δ j - (∑ l : Fin n, wδ δ l) / (n : ℝ) := by
            simp only [wδ, if_pos hjI, hsum_δ]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have : (I.card : ℝ) * δ / (n : ℝ) < δ := by
              rw [div_lt_iff₀ hn_pos]
              nlinarith
            rw [add_div]
            linarith
          have : F ε wε j < F ε (wδ δ) j := by
            simp only [F]
            nlinarith
          linarith
        · exact hr hδ_dist j (Finset.mem_compl.mpr hjI)
      have hm_gt : v < m ε (wδ δ) := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ => hgt_all j
      linarith [hwε_global (wδ δ)]
    refine ⟨wε, hwε_Q, fun i j => by rw [hall_eq i, hall_eq j], fun i => by
      rw [hall_eq i]; exact hwε_ge0⟩
  choose ws hws_Q hws_eq hws_ge using fun k : ℕ =>
    hex_eps (((k : ℝ) + 1)⁻¹) (by positivity)
  obtain ⟨w_star, -, φ, hφ_mono, hφ_lim⟩ := hQ_comp.tendsto_subseq hws_Q
  have hF_lim : ∀ i : Fin n,
      Tendsto (fun k => F (((φ k : ℝ) + 1)⁻¹) (ws (φ k)) i) atTop (𝓝 (f w_star i)) := by
    intro i
    have h1 : Tendsto (fun k => f (ws (φ k)) i) atTop (𝓝 (f w_star i)) :=
      (hf_cont i).tendsto w_star |>.comp hφ_lim
    have h2 : Tendsto (fun k => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have hnat : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hnat.comp hφ_mono.tendsto_atTop
    have h3 : Tendsto (fun k => ws (φ k) i - (∑ j : Fin n, ws (φ k) j) / (n : ℝ)) atTop
        (𝓝 (w_star i - (∑ j : Fin n, w_star j) / (n : ℝ))) := by
      have hc : Continuous (fun w : Fin n → ℝ => w i - (∑ j : Fin n, w j) / (n : ℝ)) :=
        (continuous_apply i).sub
          ((continuous_finsetSum Finset.univ fun j _ => continuous_apply j).div_const _)
      exact (hc.tendsto w_star).comp hφ_lim
    simpa [F] using h1.add (h2.mul h3)
  have hstar_eq : ∀ i j : Fin n, f w_star i = f w_star j := by
    intro i j
    have heq_fun : (fun k => F (((φ k : ℝ) + 1)⁻¹) (ws (φ k)) i) =
        (fun k => F (((φ k : ℝ) + 1)⁻¹) (ws (φ k)) j) :=
      funext fun k => hws_eq (φ k) i j
    exact tendsto_nhds_unique (hF_lim i) (heq_fun ▸ hF_lim j)
  have hstar_pos : ∀ i : Fin n, 0 < f w_star i := fun i =>
    lt_of_lt_of_le hc₀_pos (ge_of_tendsto (hF_lim i) (Eventually.of_forall fun k => hws_ge (φ k) i))
  have hint_P : ∀ i : Fin n, (interior (powerCell C p w_star i)).Nonempty := by
    intro i
    rw [← (powerCell_interior_eq hconv hint hp_inj w_star i).2]
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsub := powerCell_subsingleton_of_interior_empty hconv hint hp_inj hp_col hp_bad w_star i hempty
    have hf0 : f w_star i = 0 := hzero _ hsub
    linarith [hstar_pos i]
  refine ⟨fun i => powerCell C p w_star i,
    fun i => powerCell_convex hconv p w_star i,
    hint_P,
    powerCell_iUnion hn C p w_star,
    powerCell_pairwise_disjoint_interior hconv hint hp_inj w_star,
    f w_star ⟨0, by omega⟩, fun i => ?_⟩
  have hcl : closure (powerCell C p w_star i) = powerCell K p w_star i :=
    powerCell_closure_eq hconv hint hp_inj w_star i (hint_P i)
  have hne_i : (powerCell C p w_star i).Nonempty := (hint_P i).mono interior_subset
  have hbdd_i : Bornology.IsBounded (powerCell C p w_star i) := hbdd.subset (fun _ hx => hx.1)
  rw [← hclos _ hne_i hbdd_i, hcl]
  exact hstar_eq i ⟨0, by omega⟩

/-! ### Verification of functional properties for Metric.diam and leastWidth -/

private lemma diam_pos_of_nonempty_interior {S : Set E2} (hbdd : Bornology.IsBounded S)
    (hint : (interior S).Nonempty) : 0 < Metric.diam S := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let e : E2 := unitVec 0
  have he : ‖e‖ = 1 := norm_unitVec 0
  have hx0_S : x₀ ∈ S := interior_subset hx₀
  have hx1_S : x₀ + (r / 2) • e ∈ S := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), he, mul_one]
    linarith
  have hd : dist x₀ (x₀ + (r / 2) • e) ≤ Metric.diam S :=
    Metric.dist_le_diam_of_mem hbdd hx0_S hx1_S
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), he, mul_one] at hd
  linarith

private lemma diam_hausdorff {A B : Set E2} {ε : ℝ}
    (_hA_ne : A.Nonempty) (_hB_ne : B.Nonempty)
    (_hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hε : 0 ≤ ε) (happrox : ∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ ε) :
    Metric.diam A ≤ Metric.diam B + 2 * ε := by
  refine Metric.diam_le_of_forall_dist_le (by linarith [Metric.diam_nonneg (s := B)]) ?_
  intro a₁ ha₁ a₂ ha₂
  obtain ⟨b₁, hb₁, h1⟩ := happrox a₁ ha₁
  obtain ⟨b₂, hb₂, h2⟩ := happrox a₂ ha₂
  calc dist a₁ a₂ ≤ dist a₁ b₁ + dist b₁ b₂ + dist b₂ a₂ := dist_triangle4 a₁ b₁ b₂ a₂
    _ ≤ ε + Metric.diam B + ε := by
      rw [dist_eq_norm a₁ b₁, dist_comm b₂ a₂, dist_eq_norm a₂ b₂]
      gcongr
      exact Metric.dist_le_diam_of_mem hB_bdd hb₁ hb₂
    _ = Metric.diam B + 2 * ε := by ring

private lemma unitSphere_nonempty : ({u : E2 | ‖u‖ = 1}).Nonempty :=
  ⟨unitVec 0, norm_unitVec 0⟩

private lemma bddAbove_inner_image {S : Set E2} (hS : Bornology.IsBounded S) (u : E2) :
    BddAbove ((fun x => inner ℝ u x) '' S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : E2)
  refine ⟨‖u‖ * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := by
    have := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left _ _)
  calc inner ℝ u x ≤ |inner ℝ u x| := le_abs_self _
    _ ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    _ ≤ ‖u‖ * max R 0 := mul_le_mul_of_nonneg_left hxR (norm_nonneg u)

private lemma bddBelow_inner_image {S : Set E2} (hS : Bornology.IsBounded S) (u : E2) :
    BddBelow ((fun x => inner ℝ u x) '' S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : E2)
  refine ⟨-(‖u‖ * max R 0), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := by
    have := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left _ _)
  have habs : |inner ℝ u x| ≤ ‖u‖ * max R 0 :=
    le_trans (abs_real_inner_le_norm u x) (mul_le_mul_of_nonneg_left hxR (norm_nonneg u))
  linarith [(abs_le.mp habs).1]

private lemma width_nonneg {S : Set E2} (hS : Bornology.IsBounded S) (u : E2) :
    0 ≤ sSup ((fun x => inner ℝ u x) '' S) - sInf ((fun x => inner ℝ u x) '' S) := by
  by_cases hne : S.Nonempty
  · exact sub_nonneg.mpr (csInf_le_csSup (hne.image _) (bddBelow_inner_image hS u)
      (bddAbove_inner_image hS u))
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma leastWidth_nonneg {S : Set E2} (hS : Bornology.IsBounded S) :
    0 ≤ OMA.S_mo_375536.leastWidth S := by
  unfold OMA.S_mo_375536.leastWidth
  refine le_csInf (unitSphere_nonempty.image _) ?_
  rintro _ ⟨u, -, rfl⟩
  exact width_nonneg hS u

private lemma leastWidth_le_diam {S : Set E2} (hS : Bornology.IsBounded S) :
    OMA.S_mo_375536.leastWidth S ≤ Metric.diam S := by
  unfold OMA.S_mo_375536.leastWidth
  have hb : BddBelow ((fun u : E2 =>
      sSup ((fun x => inner ℝ u x) '' S) - sInf ((fun x => inner ℝ u x) '' S)) ''
      {u | ‖u‖ = 1}) := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact width_nonneg hS u⟩
  refine le_trans (csInf_le hb ⟨unitVec 0, norm_unitVec 0, rfl⟩) ?_
  by_cases hne : S.Nonempty
  · set u := unitVec 0
    have hu : ‖u‖ = 1 := norm_unitVec 0
    have hle : ∀ x ∈ S, ∀ y ∈ S, inner ℝ u x - inner ℝ u y ≤ Metric.diam S := fun x hx y hy => by
      rw [← inner_sub_right]
      calc inner ℝ u (x - y) ≤ |inner ℝ u (x - y)| := le_abs_self _
        _ ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
        _ = dist x y := by rw [hu, one_mul, dist_eq_norm]
        _ ≤ Metric.diam S := Metric.dist_le_diam_of_mem hS hx hy
    have hsup : ∀ y ∈ S, sSup ((fun x => inner ℝ u x) '' S) - Metric.diam S ≤ inner ℝ u y := by
      intro y hy
      have : sSup ((fun x => inner ℝ u x) '' S) ≤ inner ℝ u y + Metric.diam S := by
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        linarith [hle x hx y hy]
      linarith
    have hinf : sSup ((fun x => inner ℝ u x) '' S) - Metric.diam S ≤
        sInf ((fun x => inner ℝ u x) '' S) := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hsup y hy
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma leastWidth_subsingleton {S : Set E2} (hsub : S.Subsingleton) :
    OMA.S_mo_375536.leastWidth S = 0 := by
  have hbdd : Bornology.IsBounded S := hsub.finite.isBounded
  have h1 := leastWidth_nonneg hbdd
  have h2 := leastWidth_le_diam hbdd
  rw [Metric.diam_subsingleton hsub] at h2
  linarith

private lemma leastWidth_mono {A B : Set E2} (hB : Bornology.IsBounded B) (hAB : A ⊆ B) :
    OMA.S_mo_375536.leastWidth A ≤ OMA.S_mo_375536.leastWidth B := by
  by_cases hAne : A.Nonempty
  · unfold OMA.S_mo_375536.leastWidth
    have hbA : BddBelow ((fun u : E2 =>
        sSup ((fun x => inner ℝ u x) '' A) - sInf ((fun x => inner ℝ u x) '' A)) ''
        {u | ‖u‖ = 1}) := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact width_nonneg (hB.subset hAB) u⟩
    refine le_csInf (unitSphere_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_trans (csInf_le hbA ⟨u, hu, rfl⟩) ?_
    have hsup : sSup ((fun x => inner ℝ u x) '' A) ≤ sSup ((fun x => inner ℝ u x) '' B) :=
      csSup_le_csSup (bddAbove_inner_image hB u) (hAne.image _) (Set.image_mono hAB)
    have hinf : sInf ((fun x => inner ℝ u x) '' B) ≤ sInf ((fun x => inner ℝ u x) '' A) :=
      csInf_le_csInf (bddBelow_inner_image hB u) (hAne.image _) (Set.image_mono hAB)
    linarith
  · rw [not_nonempty_iff_eq_empty] at hAne
    subst hAne
    rw [leastWidth_subsingleton Set.subsingleton_empty]
    exact leastWidth_nonneg hB

private lemma leastWidth_pos_of_nonempty_interior {S : Set E2} (hbdd : Bornology.IsBounded S)
    (hint : (interior S).Nonempty) : 0 < OMA.S_mo_375536.leastWidth S := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hge : r ≤ OMA.S_mo_375536.leastWidth S := by
    unfold OMA.S_mo_375536.leastWidth
    refine le_csInf (unitSphere_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ = 1 := hu
    have hp_mem : x₀ + (r / 2) • u ∈ S := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hu', mul_one]; linarith
    have hm_mem : x₀ - (r / 2) • u ∈ S := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity), hu', mul_one]; linarith
    have hsup : inner ℝ u (x₀ + (r / 2) • u) ≤ sSup ((fun x => inner ℝ u x) '' S) :=
      le_csSup (bddAbove_inner_image hbdd u) ⟨_, hp_mem, rfl⟩
    have hinf : sInf ((fun x => inner ℝ u x) '' S) ≤ inner ℝ u (x₀ - (r / 2) • u) :=
      csInf_le (bddBelow_inner_image hbdd u) ⟨_, hm_mem, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu'] at hsup
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu'] at hinf
    linarith
  linarith

private lemma leastWidth_hausdorff {A B : Set E2} {ε : ℝ}
    (hA_ne : A.Nonempty) (_hB_ne : B.Nonempty)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (_hε : 0 ≤ ε) (happrox : ∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ ε) :
    OMA.S_mo_375536.leastWidth A ≤ OMA.S_mo_375536.leastWidth B + 2 * ε := by
  have hle : OMA.S_mo_375536.leastWidth A - 2 * ε ≤ OMA.S_mo_375536.leastWidth B := by
    unfold OMA.S_mo_375536.leastWidth
    have hbA : BddBelow ((fun u : E2 =>
        sSup ((fun x => inner ℝ u x) '' A) - sInf ((fun x => inner ℝ u x) '' A)) ''
        {u | ‖u‖ = 1}) := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact width_nonneg hA_bdd u⟩
    refine le_csInf (unitSphere_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ = 1 := hu
    have hinfA := csInf_le hbA ⟨u, hu, rfl⟩
    have hsup_le : sSup ((fun x => inner ℝ u x) '' A) ≤ sSup ((fun x => inner ℝ u x) '' B) + ε := by
      refine csSup_le (hA_ne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := happrox a ha
      have h1 : inner ℝ u (a - b) ≤ ε := by
        calc inner ℝ u (a - b) ≤ |inner ℝ u (a - b)| := le_abs_self _
          _ ≤ ‖u‖ * ‖a - b‖ := abs_real_inner_le_norm u (a - b)
          _ = ‖a - b‖ := by rw [hu', one_mul]
          _ ≤ ε := hab
      rw [inner_sub_right] at h1
      have h2 : inner ℝ u b ≤ sSup ((fun x => inner ℝ u x) '' B) :=
        le_csSup (bddAbove_inner_image hB_bdd u) ⟨b, hb, rfl⟩
      linarith
    have hinf_le : sInf ((fun x => inner ℝ u x) '' B) - ε ≤ sInf ((fun x => inner ℝ u x) '' A) := by
      refine le_csInf (hA_ne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := happrox a ha
      have h1 : inner ℝ u (b - a) ≤ ε := by
        calc inner ℝ u (b - a) ≤ |inner ℝ u (b - a)| := le_abs_self _
          _ ≤ ‖u‖ * ‖b - a‖ := abs_real_inner_le_norm u (b - a)
          _ = ‖a - b‖ := by rw [hu', one_mul, norm_sub_rev]
          _ ≤ ε := hab
      rw [inner_sub_right] at h1
      have h2 : sInf ((fun x => inner ℝ u x) '' B) ≤ inner ℝ u b :=
        csInf_le (bddBelow_inner_image hB_bdd u) ⟨b, hb, rfl⟩
      linarith
    linarith
  linarith

private lemma leastWidth_closure {S : Set E2} (hne : S.Nonempty) (hS : Bornology.IsBounded S) :
    OMA.S_mo_375536.leastWidth (closure S) = OMA.S_mo_375536.leastWidth S := by
  unfold OMA.S_mo_375536.leastWidth
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq]
  constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
  · have hsup : sSup ((fun x => inner ℝ u x) '' closure S) = sSup ((fun x => inner ℝ u x) '' S) := by
      apply le_antisymm
      · refine csSup_le ((hne.mono subset_closure).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hcl : IsClosed {z : E2 | inner ℝ u z ≤ sSup ((fun y => inner ℝ u y) '' S)} :=
          isClosed_le (continuous_const.inner continuous_id) continuous_const
        have hsub : S ⊆ {z : E2 | inner ℝ u z ≤ sSup ((fun y => inner ℝ u y) '' S)} :=
          fun z hz => le_csSup (bddAbove_inner_image hS u) ⟨z, hz, rfl⟩
        exact closure_minimal hsub hcl hx
      · exact csSup_le_csSup (bddAbove_inner_image hS.closure u) (hne.image _)
          (Set.image_mono subset_closure)
    have hinf : sInf ((fun x => inner ℝ u x) '' closure S) = sInf ((fun x => inner ℝ u x) '' S) := by
      apply le_antisymm
      · exact csInf_le_csInf (bddBelow_inner_image hS.closure u) (hne.image _)
          (Set.image_mono subset_closure)
      · refine le_csInf ((hne.mono subset_closure).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hcl : IsClosed {z : E2 | sInf ((fun y => inner ℝ u y) '' S) ≤ inner ℝ u z} :=
          isClosed_le continuous_const (continuous_const.inner continuous_id)
        have hsub : S ⊆ {z : E2 | sInf ((fun y => inner ℝ u y) '' S) ≤ inner ℝ u z} :=
          fun z hz => csInf_le (bddBelow_inner_image hS u) ⟨z, hz, rfl⟩
        exact closure_minimal hsub hcl hx
    rw [hsup, hinf]
  · have hsup : sSup ((fun x => inner ℝ u x) '' closure S) = sSup ((fun x => inner ℝ u x) '' S) := by
      apply le_antisymm
      · refine csSup_le ((hne.mono subset_closure).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hcl : IsClosed {z : E2 | inner ℝ u z ≤ sSup ((fun y => inner ℝ u y) '' S)} :=
          isClosed_le (continuous_const.inner continuous_id) continuous_const
        have hsub : S ⊆ {z : E2 | inner ℝ u z ≤ sSup ((fun y => inner ℝ u y) '' S)} :=
          fun z hz => le_csSup (bddAbove_inner_image hS u) ⟨z, hz, rfl⟩
        exact closure_minimal hsub hcl hx
      · exact csSup_le_csSup (bddAbove_inner_image hS.closure u) (hne.image _)
          (Set.image_mono subset_closure)
    have hinf : sInf ((fun x => inner ℝ u x) '' closure S) = sInf ((fun x => inner ℝ u x) '' S) := by
      apply le_antisymm
      · exact csInf_le_csInf (bddBelow_inner_image hS.closure u) (hne.image _)
          (Set.image_mono subset_closure)
      · refine le_csInf ((hne.mono subset_closure).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hcl : IsClosed {z : E2 | sInf ((fun y => inner ℝ u y) '' S) ≤ inner ℝ u z} :=
          isClosed_le continuous_const (continuous_const.inner continuous_id)
        have hsub : S ⊆ {z : E2 | sInf ((fun y => inner ℝ u y) '' S) ≤ inner ℝ u z} :=
          fun z hz => csInf_le (bddBelow_inner_image hS u) ⟨z, hz, rfl⟩
        exact closure_minimal hsub hcl hx
    rw [hsup, hinf]

end

end MO375536

theorem OMA.solution : type_of% @OMA.S_mo_375536.main := by
  intro n hn C hconv hbdd hint
  refine ⟨?_, ?_⟩
  · exact MO375536.exists_equal_functional_division hn hconv hbdd hint Metric.diam
      (fun _ _ hB hAB => Metric.diam_mono hAB hB)
      (fun _ hsub => Metric.diam_subsingleton hsub)
      (fun _ hB hi => MO375536.diam_pos_of_nonempty_interior hB hi)
      (fun _ _ _ hA hB hAb hBb hε ha => MO375536.diam_hausdorff hA hB hAb hBb hε ha)
      (fun _ _ => ⟨Metric.diam_nonneg, le_refl _⟩)
      (fun S _ _ => Metric.diam_closure S)
  · exact MO375536.exists_equal_functional_division hn hconv hbdd hint OMA.S_mo_375536.leastWidth
      (fun _ _ hB hAB => MO375536.leastWidth_mono hB hAB)
      (fun _ hsub => MO375536.leastWidth_subsingleton hsub)
      (fun _ hB hi => MO375536.leastWidth_pos_of_nonempty_interior hB hi)
      (fun _ _ _ hA hB hAb hBb hε ha => MO375536.leastWidth_hausdorff hA hB hAb hBb hε ha)
      (fun _ hB => ⟨MO375536.leastWidth_nonneg hB, MO375536.leastWidth_le_diam hB⟩)
      (fun _ hne hB => MO375536.leastWidth_closure hne hB)
