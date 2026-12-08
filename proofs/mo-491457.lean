import OMAStatements.S_mo_491457
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

-- Credit: @dynamicwebpaige

/-!
# Disproof of mo-491457

For `p = 5` (prime with `5 % 4 = 1`), both `π₁ = -1 + 2i` and `π₂ = -1 - 2i` in `GaussianInt`
satisfy `π.norm = 5` and `2 * (1 + i) ∣ π - 1` (with quotients `i` and `-1`, respectively),
while `π₁ ≠ π₂`. Because `2 * (1 - i) = (-i) * (2 * (1 + i))`, the ideal `(2 * (1 + i))` is
preserved by complex conjugation, so the congruence `π ≡ 1 (mod 2(1+i))` together with
`N(π) = p` never distinguishes a primary Gaussian prime from its complex conjugate.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491457.main) := by
  intro h
  have hp : Nat.Prime 5 := by decide
  obtain ⟨π, _, huniq⟩ := h 5 hp rfl
  let π₁ : GaussianInt := ⟨-1, 2⟩
  let π₂ : GaussianInt := ⟨-1, -2⟩
  have h1 : π₁.norm = (5 : ℕ) ∧ (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ π₁ - 1 := by
    refine ⟨by decide, Zsqrtd.sqrtd, ?_⟩
    decide
  have h2 : π₂.norm = (5 : ℕ) ∧ (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ π₂ - 1 := by
    refine ⟨by decide, -1, ?_⟩
    decide
  have heq : π₁ = π₂ := (huniq π₁ h1).trans (huniq π₂ h2).symm
  have him : π₁.im = π₂.im := congrArg Zsqrtd.im heq
  exact absurd him (by decide)
