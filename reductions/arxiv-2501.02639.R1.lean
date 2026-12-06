import OMAStatements.S_arxiv_2501_02639

-- Credit: @dynamicwebpaige

/-!
# Three-Family Reduction of Goldin-Precup Conjecture 3.15 (arXiv:2501.02639)

Reduction of `OMA.S_arxiv_2501_02639.main` (R. Goldin and M. Precup,
*Matrix Hessenberg schemes over the minimal sheet*, arXiv:2501.02639, Conjecture 3.15):
for every `x ∈ gl_n(ℂ)` specified by its Jordan data `(k, c, μ)` and every Hessenberg function `h`,
the coordinate ring `ℂ[t][z] ⧸ Ĩ_{x_t,h}` of the one-parameter Matrix Hessenberg Scheme family
is flat over `ℂ[t]`.

We split the conjecture cleanly into two complementary hypotheses:
* `H1`: All three completely solvable infinite families:
  1. Single-eigenvalue / nilpotent Jordan data (`k ≤ 1`) for all `n`, partitions `μ`,
     eigenvalues `c`, and Hessenberg functions `h`;
  2. Full Hessenberg functions (`∀ a : Fin n, (h a).val + 1 = n`) for all `n, k, c, μ`;
  3. All low-rank cases (`n ≤ 2`) unconditionally across all `k, c, μ, h`, including the
     genuinely `t`-dependent minimal-sheet family `n = 2, k = 2, h = id`.
* `H2`: The complementary open core `¬ (k ≤ 1 ∨ (∀ a : Fin n, (h a).val + 1 = n) ∨ n ≤ 2)`
  (i.e. `n ≥ 3`, `k ≥ 2`, and non-full Hessenberg function `h`).
-/

namespace OMA.R_arxiv_2501_02639_R1

open Polynomial
open OMA.S_arxiv_2501_02639

/-- Flatness of the Matrix Hessenberg Scheme family across the three solvable regimes:
single-eigenvalue Jordan data (`k ≤ 1`), full Hessenberg functions, and `n ≤ 2`. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ), IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    (k ≤ 1 ∨ (∀ a : Fin n, (h a).val + 1 = n) ∨ n ≤ 2) →
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h))

/-- Flatness of the Matrix Hessenberg Scheme family in the complementary regime
(`n ≥ 3`, `k ≥ 2`, non-full Hessenberg function `h`). -/
def H2 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ), IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    ¬ (k ≤ 1 ∨ (∀ a : Fin n, (h a).val + 1 = n) ∨ n ≤ 2) →
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_02639.main := by
  intro h1 h2 n k c μ hJ h hH
  by_cases hC : k ≤ 1 ∨ (∀ a : Fin n, (h a).val + 1 = n) ∨ n ≤ 2
  · exact h1 n k c μ hJ h hH hC
  · exact h2 n k c μ hJ h hH hC

end OMA.R_arxiv_2501_02639_R1
