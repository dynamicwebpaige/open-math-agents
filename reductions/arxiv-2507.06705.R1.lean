-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2507_06705
import Mathlib

/-!
# Reduction R1 for arxiv-2507.06705 (Carmona et al. 2003 Conjecture)

Splits the Carmona et al. (2003) conjecture on limit cycles of
x' = a x + (b - a) sat(x) + mu sin t (for a * b < 0) into:
- H1: Both asymptotic forcing regimes:
  (1) Sharp small-forcing trapping regime 0 < mu < |b|, where there are
      exact 3 limit cycles (one in each linear zone (-inf, -1), (-1, 1), (1, inf)).
  (2) Large-forcing regime (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) < mu,
      where there is at most 1 limit cycle (uniqueness of periodic solutions).
- H2: The remaining compact intermediate forcing window
  |b| <= mu <= (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|)
  for the upper bound <= 5, together with existence of an open interval
  where exactly 5 limit cycles occur.
-/

namespace OMA.R_arxiv_2507_06705_R1

def H1 : Prop :=
  ∀ a b : ℝ, a * b < 0 →
    (∀ μ : ℝ, 0 < μ → μ < |b| →
      (OMA.S_arxiv_2507_06705.limitCycleInits a b μ).encard = 3) ∧
    (∀ μ : ℝ, (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) < μ →
      (OMA.S_arxiv_2507_06705.limitCycleInits a b μ).encard ≤ 1)

def H2 : Prop :=
  ∀ a b : ℝ, a * b < 0 →
    (∀ μ : ℝ, |b| ≤ μ → μ ≤ (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) →
      (OMA.S_arxiv_2507_06705.limitCycleInits a b μ).encard ≤ 5) ∧
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < μ₂ ∧
      ∀ μ ∈ Set.Ioo μ₁ μ₂, (OMA.S_arxiv_2507_06705.limitCycleInits a b μ).encard = 5

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_06705.main := by
  intro h1 h2 a b hab
  refine ⟨fun μ hμ => ?_, (h2 a b hab).2⟩
  by_cases hsmall : μ < |b|
  · rw [(h1 a b hab).1 μ hμ hsmall]
    norm_num
  · by_cases hlarge : (|a| + 1) * (|b - a| / |a| + 1) * (|b - a| / |a|) < μ
    · exact le_trans ((h1 a b hab).2 μ hlarge) (by norm_num)
    · exact (h2 a b hab).1 μ (not_lt.mp hsmall) (not_lt.mp hlarge)

end OMA.R_arxiv_2507_06705_R1
