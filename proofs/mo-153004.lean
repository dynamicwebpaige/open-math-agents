-- Credit: @dynamicwebpaige

import OMAStatements.S_mo_153004
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  refine ⟨?_, ?_⟩
  · intro x y hy
    have hxy : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y + t) ^ 2))
        ((2 : ℕ) * (y + 0) ^ (2 - 1) * 1 / (x ^ 2 + (y + 0) ^ 2)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2)
          ((2 : ℕ) * (y + 0) ^ (2 - 1) * 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x ^ 2)
      exact ha.log (by simpa using hxy)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y - t) ^ 2))
        ((2 : ℕ) * (y - 0) ^ (2 - 1) * (-1) / (x ^ 2 + (y - 0) ^ 2)) 0 := by
      have hb : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2)
          ((2 : ℕ) * (y - 0) ^ (2 - 1) * (-1)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_sub y).pow 2).const_add (x ^ 2)
      exact hb.log (by simpa using hxy)
    refine ((h1.sub h2).div_const (4 * Real.pi)).congr_deriv ?_
    simp only [Nat.cast_ofNat, add_zero, sub_zero, Nat.reduceSub, pow_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  · set f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))
    have hf : Measurable f := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_fst.div
        (measurable_const.mul ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2)))
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hf.aemeasurable]
    refine eq_top_iff.mpr ?_
    set c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi))
    have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    calc
      (∞ : ℝ≥0∞) = c * volume (Ioi (0 : ℝ)) := by
        rw [Real.volume_Ioi, ENNReal.mul_top hc]
      _ = ∫⁻ _ in Ioi (0 : ℝ), c := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in (univ : Set ℝ), f (y, x) := by
        refine setLIntegral_mono' measurableSet_Ioi ?_
        intro y hy
        have hy' : (0 : ℝ) < y := hy
        calc
          c = ENNReal.ofReal (1 / (2 * Real.pi * y)) * volume (Icc (0 : ℝ) y) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            dsimp only [c]
            congr 1
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hy0 : y ≠ 0 := ne_of_gt hy'
            field_simp
            ring
          _ = ∫⁻ _ in Icc (0 : ℝ) y, ENNReal.ofReal (1 / (2 * Real.pi * y)) := by
            rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Icc (0 : ℝ) y, f (y, x) := by
            refine setLIntegral_mono' measurableSet_Icc ?_
            intro x hx
            dsimp only [f]
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hxy2 : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hx.2]
            nlinarith [Real.pi_pos, hxy2]
          _ ≤ ∫⁻ x in (univ : Set ℝ), f (y, x) :=
            lintegral_mono_set (subset_univ _)
