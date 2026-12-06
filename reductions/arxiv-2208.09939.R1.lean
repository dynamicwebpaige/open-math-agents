-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2208_09939

/-!
Reduction of Sadykov-Trunov Conjecture 1 on cylindrical ball neighborhoods of isolated
critical points (arXiv:2208.09939):
- `H1`: establishes existence of a cylindrical ball neighborhood `H` across three
  geometric classes of isolated critical points of smooth functions on open `U ⊆ ℝ^n`:
  1. low dimensions `n ≤ 1` (covering all smooth 0D and 1D isolated critical points,
     including arbitrarily degenerate local extrema and inflection points),
  2. radially monotone local extrema in arbitrary dimension `n` (positive or negative
     radial directional derivative `fderiv ℝ f x (x - x₀)` on a closed ball around `x₀`,
     covering degenerate higher-order local extrema),
  3. all nondegenerate Morse critical points in arbitrary dimension `n` and arbitrary
     Morse index (`B.det ≠ 0` for the Hessian matrix `B` at `x₀`, covering all Morse
     local minima, local maxima, and saddles).
- `H2`: the exact logical complement (degenerate non-radial-extremum isolated critical
  points in dimension `n ≥ 2`).
-/

open Set
open scoped BigOperators ContDiff

namespace OMA.R_arxiv_2208_09939_R1

def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (OMA.S_arxiv_2208_09939.Coordinates n))
    (f : OMA.S_arxiv_2208_09939.Coordinates n → ℝ)
    (x₀ : OMA.S_arxiv_2208_09939.Coordinates n),
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
    (n ≤ 1 ∨
      (∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x₀ δ ⊆ U ∧
        ((∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → 0 < fderiv ℝ f x (x - x₀)) ∨
          (∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → fderiv ℝ f x (x - x₀) < 0))) ∨
      (∃ B : Matrix (Fin n) (Fin n) ℝ,
        B.det ≠ 0 ∧
        ∀ v w : OMA.S_arxiv_2208_09939.Coordinates n,
          fderiv ℝ (fderiv ℝ f) x₀ v w = ∑ i, ∑ j, v i * B i j * w j)) →
    ∃ H : Set (OMA.S_arxiv_2208_09939.Coordinates n),
      OMA.S_arxiv_2208_09939.IsCylindricalBall U f x₀ H

def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (OMA.S_arxiv_2208_09939.Coordinates n))
    (f : OMA.S_arxiv_2208_09939.Coordinates n → ℝ)
    (x₀ : OMA.S_arxiv_2208_09939.Coordinates n),
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
    ¬ (n ≤ 1 ∨
      (∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x₀ δ ⊆ U ∧
        ((∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → 0 < fderiv ℝ f x (x - x₀)) ∨
          (∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → fderiv ℝ f x (x - x₀) < 0))) ∨
      (∃ B : Matrix (Fin n) (Fin n) ℝ,
        B.det ≠ 0 ∧
        ∀ v w : OMA.S_arxiv_2208_09939.Coordinates n,
          fderiv ℝ (fderiv ℝ f) x₀ v w = ∑ i, ∑ j, v i * B i j * w j)) →
    ∃ H : Set (OMA.S_arxiv_2208_09939.Coordinates n),
      OMA.S_arxiv_2208_09939.IsCylindricalBall U f x₀ H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_09939.main := by
  intro h1 h2 n U f x₀ hU hx₀ hf hcrit hisol
  by_cases hcond :
    n ≤ 1 ∨
      (∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x₀ δ ⊆ U ∧
        ((∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → 0 < fderiv ℝ f x (x - x₀)) ∨
          (∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → fderiv ℝ f x (x - x₀) < 0))) ∨
      (∃ B : Matrix (Fin n) (Fin n) ℝ,
        B.det ≠ 0 ∧
        ∀ v w : OMA.S_arxiv_2208_09939.Coordinates n,
          fderiv ℝ (fderiv ℝ f) x₀ v w = ∑ i, ∑ j, v i * B i j * w j)
  · exact h1 n U f x₀ hU hx₀ hf hcrit hisol hcond
  · exact h2 n U f x₀ hU hx₀ hf hcrit hisol hcond

end OMA.R_arxiv_2208_09939_R1
