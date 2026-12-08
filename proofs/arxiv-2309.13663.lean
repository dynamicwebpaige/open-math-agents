import OMAStatements.S_arxiv_2309_13663
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Disproof of `arxiv-2309.13663`

We refute the asserted formula for the supremum of the expected exit time in Example 2 of
arXiv:2309.13663 by specializing to `δ = 1` and `T = 2`.

With `δ = 1` and `T = 2`, the objective function on `(1, 2)` is
`f(z) = (1 / 3) * (7 - 6 / z - z ^ 2)` and the claimed supremum is
`7 / 3 - (1 / 3) * 3 ^ (2 / 3)`. Letting `c = 3 ^ (1 / 3) > 0` (so `c ^ 3 = 3` and
`c ^ 2 = 3 ^ (2 / 3)`), for every `z ∈ (1, 2)` we have the algebraic identity
`(7 / 3 - c ^ 2) - f(z) = (z - c) ^ 2 * (z + 2 * c) / (3 * z) ≥ 0`,
so `f(z) ≤ 7 / 3 - c ^ 2`. Since `(1, 2)` is nonempty, `csSup_le` yields
`sSup (f '' Set.Ioo 1 2) ≤ 7 / 3 - c ^ 2 < 7 / 3 - (1 / 3) * c ^ 2`, contradicting the claim.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_13663.main) := by
  intro hmain
  have h12 := hmain 1 2 (by norm_num) (by norm_num)
  set c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _
  have hc3 : c ^ 3 = 3 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hc2 : c ^ 2 = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hne : ((fun z : ℝ =>
      (1 / 3) * (2 ^ 2 + 2 * 1 + 1 ^ 2 - 1 * 2 * (1 + 2) / z - z ^ 2)) ''
      Set.Ioo (1 : ℝ) 2).Nonempty := by
    refine ⟨_, (3 / 2 : ℝ), ?_, rfl⟩
    constructor <;> norm_num
  have hub : sSup ((fun z : ℝ =>
      (1 / 3) * (2 ^ 2 + 2 * 1 + 1 ^ 2 - 1 * 2 * (1 + 2) / z - z ^ 2)) ''
      Set.Ioo (1 : ℝ) 2) ≤ 7 / 3 - c ^ 2 := by
    apply csSup_le hne
    rintro _ ⟨z, hz, rfl⟩
    have hz_pos : 0 < z := by linarith [hz.1]
    have hpoly : z ^ 3 - 3 * c ^ 2 * z + 6 = (z - c) ^ 2 * (z + 2 * c) := by
      linear_combination -2 * hc3
    have hdiff :
        (7 / 3 - c ^ 2) - (1 / 3) * (2 ^ 2 + 2 * 1 + 1 ^ 2 - 1 * 2 * (1 + 2) / z - z ^ 2) =
          (z - c) ^ 2 * (z + 2 * c) / (3 * z) := by
      have hz_ne : z ≠ 0 := hz_pos.ne'
      rw [← hpoly]
      field_simp
      ring
    have hnonneg : 0 ≤ (z - c) ^ 2 * (z + 2 * c) / (3 * z) := by
      positivity
    linarith
  have heq : sSup ((fun z : ℝ =>
      (1 / 3) * (2 ^ 2 + 2 * 1 + 1 ^ 2 - 1 * 2 * (1 + 2) / z - z ^ 2)) ''
      Set.Ioo (1 : ℝ) 2) = 7 / 3 - (1 / 3) * c ^ 2 := by
    rw [h12, hc2]
    norm_num
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  linarith
