-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1802_07309
import Mathlib

namespace OMA.R_arxiv_1802_07309_R1

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309

def H1 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        (∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
              ∂(nullLaw N (M N))) atTop
            (𝓝 (∫ x, f x ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
              (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))))))) →
        ∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
              ∂(spikedLaw Pu Pv β N (M N))) atTop
            (𝓝 (∫ x, f x ∂(gaussianReal (-(1 / 4) * Real.log (1 - α * β ^ 2))
              (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))))))

def H2 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        ∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
              ∂(nullLaw N (M N))) atTop
            (𝓝 (∫ x, f x ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
              (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))))))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_07309.main := by
  intro h1 h2 Pu Pv hPu hPv α β hαβ M hM f
  exact ⟨h2 Pu Pv hPu hPv α β hαβ M hM f,
    h1 Pu Pv hPu hPv α β hαβ M hM (h2 Pu Pv hPu hPv α β hαβ M hM) f⟩

end OMA.R_arxiv_1802_07309_R1
