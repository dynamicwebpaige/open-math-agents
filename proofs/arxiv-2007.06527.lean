import OMAStatements.S_arxiv_2007_06527
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Credit: @dynamicwebpaige

/-!
# Proof of Condition (BI) for the generalized Clifford tori

We prove both parts of the condition (BI) characterization for the generalized Clifford torus
with integer dimensions `1 ≤ m₁ < m₂` and `m = m₁ + m₂`:

1. Both `scal m₁ m₂` and `fsq m₁ m₂` are strictly positive for `1 ≤ m₁ < m₂`, so the sign of
   `bi m₁ m₂` matches the sign of `m * (m + 8) * fsq m₁ m₂ - 4 * (m - 1)`. Using the algebraic
   identity
   `m * (m + 8) * fsq m₁ m₂ - 4 * (m - 1) = 4 * (m + 8) / m * ((m / 2 - m₁)^2 - m * (m - 1) / (m + 8))`
   and `m / 2 - m₁ = (m₂ - m₁) / 2 > 0`, taking square roots yields the equivalence
   `0 ≤ bi m₁ m₂ ↔ m₁ ≤ m / 2 - √(m * (m - 1) / (m + 8))`.
2. When `2 * m₁ + 2 ≤ m₂`, writing `k = m₂ - 2 * m₁ - 2 ≥ 0` gives the exact identity
   `m * (m + 8) * fsq m₁ m₂ - 4 * (m - 1) = (3 * (m₁ - 1) * (m₁ - 2)^2 + (m₁ - 4)^2 + 28 + (7 * m₁^2 + 12 * m₁ + 32) * k + (5 * m₁ + 10) * k^2 + k^3) / m`,
   whose numerator is strictly positive for all `m₁ ≥ 1` and `k ≥ 0`, implying `0 ≤ bi m₁ m₂`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06527.main := by
  intro m₁ m₂ hm₁ hlt
  set x : ℝ := (m₁ : ℝ)
  set y : ℝ := (m₂ : ℝ)
  set m : ℝ := x + y
  have hx1 : (1 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hm₁
  have hxy : x + 1 ≤ y := by
    have hlt' : m₁ + 1 ≤ m₂ := hlt
    dsimp only [x, y]
    exact_mod_cast hlt'
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hm_cast : ((m₁ + m₂ : ℕ) : ℝ) = m := by push_cast; rfl
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm8_pos : (0 : ℝ) < m + 8 := by linarith
  have hscal_pos : 0 < OMA.S_arxiv_2007_06527.scal m₁ m₂ := by
    unfold OMA.S_arxiv_2007_06527.scal
    change 0 < 2 * x * (x - 1) + 2 * y * (y - 1)
    nlinarith
  have hfsq_pos : 0 < OMA.S_arxiv_2007_06527.fsq m₁ m₂ := by
    unfold OMA.S_arxiv_2007_06527.fsq
    change 0 < ((x - y) / m) ^ 2
    exact sq_pos_of_ne_zero (div_ne_zero (by linarith) hm_pos.ne')
  have hfac_pos : 0 < OMA.S_arxiv_2007_06527.scal m₁ m₂ * OMA.S_arxiv_2007_06527.fsq m₁ m₂ :=
    mul_pos hscal_pos hfsq_pos
  have hbi_eq : OMA.S_arxiv_2007_06527.bi m₁ m₂ =
      (m * (m + 8) * OMA.S_arxiv_2007_06527.fsq m₁ m₂ - 4 * (m - 1)) *
        (OMA.S_arxiv_2007_06527.scal m₁ m₂ * OMA.S_arxiv_2007_06527.fsq m₁ m₂) := by
    unfold OMA.S_arxiv_2007_06527.bi
    rw [hm_cast]
    ring
  have hbi_iff_main : 0 ≤ OMA.S_arxiv_2007_06527.bi m₁ m₂ ↔
      0 ≤ m * (m + 8) * OMA.S_arxiv_2007_06527.fsq m₁ m₂ - 4 * (m - 1) := by
    rw [hbi_eq, mul_nonneg_iff_of_pos_right hfac_pos]
  have hmain_id : m * (m + 8) * OMA.S_arxiv_2007_06527.fsq m₁ m₂ - 4 * (m - 1) =
      4 * (m + 8) / m * ((m / 2 - x) ^ 2 - m * (m - 1) / (m + 8)) := by
    unfold OMA.S_arxiv_2007_06527.fsq
    change m * (m + 8) * ((x - y) / m) ^ 2 - 4 * (m - 1) = _
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hm8_ne : m + 8 ≠ 0 := hm8_pos.ne'
    field_simp
    dsimp only [m]
    ring
  have hcoeff_pos : 0 < 4 * (m + 8) / m := by positivity
  have hbi_iff_sq : 0 ≤ OMA.S_arxiv_2007_06527.bi m₁ m₂ ↔
      m * (m - 1) / (m + 8) ≤ (m / 2 - x) ^ 2 := by
    rw [hbi_iff_main, hmain_id, mul_nonneg_iff_of_pos_left hcoeff_pos, sub_nonneg]
  constructor
  · rw [hm_cast, hbi_iff_sq]
    have hdiff_nonneg : 0 ≤ m / 2 - x := by linarith
    constructor
    · intro h
      have hsqrt : Real.sqrt (m * (m - 1) / (m + 8)) ≤ m / 2 - x :=
        Real.sqrt_le_iff.mpr ⟨hdiff_nonneg, h⟩
      linarith
    · intro h
      have hsqrt : Real.sqrt (m * (m - 1) / (m + 8)) ≤ m / 2 - x := by linarith
      exact (Real.sqrt_le_iff.mp hsqrt).2
  · intro h2
    rw [hbi_iff_main]
    have h2r : 2 * x + 2 ≤ y := by dsimp only [x, y]; exact_mod_cast h2
    set k : ℝ := y - 2 * x - 2
    have hk : 0 ≤ k := by linarith
    have hpoly_id : m * (m + 8) * OMA.S_arxiv_2007_06527.fsq m₁ m₂ - 4 * (m - 1) =
        (3 * (x - 1) * (x - 2) ^ 2 + (x - 4) ^ 2 + 28 +
          (7 * x ^ 2 + 12 * x + 32) * k + (5 * x + 10) * k ^ 2 + k ^ 3) / m := by
      unfold OMA.S_arxiv_2007_06527.fsq
      change m * (m + 8) * ((x - y) / m) ^ 2 - 4 * (m - 1) = _
      have hm_ne : m ≠ 0 := hm_pos.ne'
      field_simp
      dsimp only [m, k]
      ring
    rw [hpoly_id]
    have hnum_nonneg : 0 ≤ 3 * (x - 1) * (x - 2) ^ 2 + (x - 4) ^ 2 + 28 +
        (7 * x ^ 2 + 12 * x + 32) * k + (5 * x + 10) * k ^ 2 + k ^ 3 := by
      have h1 : 0 ≤ x - 1 := by linarith
      positivity
    exact div_nonneg hnum_nonneg hm_pos.le
