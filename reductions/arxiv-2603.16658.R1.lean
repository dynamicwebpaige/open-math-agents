import OMAStatements.S_arxiv_2603_16658

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2603_16658_R1

open MeasureTheory

def H1 : Prop :=
  ∀ (r : ℝ), 0 < r →
    ∀ (gravity velocity : OMA.S_arxiv_2603_16658.Space → OMA.S_arxiv_2603_16658.Space)
      (temperature pressure : OMA.S_arxiv_2603_16658.Space → ℝ),
      ((∀ᵐ x ∂MeasureTheory.volume, velocity x = 0) ∨
        ((∀ i : Fin 3, MeasureTheory.MemLp (fun x => velocity x i) 3 MeasureTheory.volume) ∧
          MeasureTheory.MemLp pressure ((3 : ENNReal) / 2) MeasureTheory.volume)) →
      OMA.S_arxiv_2603_16658.GevreyGravity r gravity →
      (∀ i : Fin 3, OMA.S_arxiv_2603_16658.FiniteEnergy (fun x => velocity x i)) →
      OMA.S_arxiv_2603_16658.FiniteEnergy temperature →
      OMA.S_arxiv_2603_16658.WeakSolution gravity velocity temperature pressure →
      ∀ᵐ x ∂MeasureTheory.volume, velocity x = 0 ∧ temperature x = 0

def H2 : Prop :=
  ∀ (r : ℝ), 0 < r →
    ∀ (gravity velocity : OMA.S_arxiv_2603_16658.Space → OMA.S_arxiv_2603_16658.Space)
      (temperature pressure : OMA.S_arxiv_2603_16658.Space → ℝ),
      ¬ ((∀ᵐ x ∂MeasureTheory.volume, velocity x = 0) ∨
        ((∀ i : Fin 3, MeasureTheory.MemLp (fun x => velocity x i) 3 MeasureTheory.volume) ∧
          MeasureTheory.MemLp pressure ((3 : ENNReal) / 2) MeasureTheory.volume)) →
      OMA.S_arxiv_2603_16658.GevreyGravity r gravity →
      (∀ i : Fin 3, OMA.S_arxiv_2603_16658.FiniteEnergy (fun x => velocity x i)) →
      OMA.S_arxiv_2603_16658.FiniteEnergy temperature →
      OMA.S_arxiv_2603_16658.WeakSolution gravity velocity temperature pressure →
      ∀ᵐ x ∂MeasureTheory.volume, velocity x = 0 ∧ temperature x = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_16658.main := by
  intro h1 h2 r hr gravity velocity temperature pressure hg hu hT hw
  by_cases h : (∀ᵐ x ∂MeasureTheory.volume, velocity x = 0) ∨
      ((∀ i : Fin 3, MeasureTheory.MemLp (fun x => velocity x i) 3 MeasureTheory.volume) ∧
        MeasureTheory.MemLp pressure ((3 : ENNReal) / 2) MeasureTheory.volume)
  · exact h1 r hr gravity velocity temperature pressure h hg hu hT hw
  · exact h2 r hr gravity velocity temperature pressure h hg hu hT hw

end OMA.R_arxiv_2603_16658_R1
