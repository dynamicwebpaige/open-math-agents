-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2610_34320

namespace OMA.R_arxiv_2610_34320_R1

/-- Equality of the second Robin variational level with the origin-centered disk of radius `R`
in two infinite families:
(A) every nonnegative Robin parameter `0 ≤ α` and every smooth bounded domain `Ω`;
(B) every translated disk `Ω = Metric.ball c R` for all `α : ℝ`. -/
def H1 : Prop :=
  ∀ Ω : Set OMA.S_arxiv_2610_34320.Plane, OMA.S_arxiv_2610_34320.SmoothDomain Ω →
    ∀ α R : ℝ, 0 < R →
      (0 ≤ α ∨ ∃ c : OMA.S_arxiv_2610_34320.Plane, Ω = Metric.ball c R) →
      OMA.S_arxiv_2610_34320.secondLevel α Ω =
        OMA.S_arxiv_2610_34320.secondLevel α (Metric.ball (0 : OMA.S_arxiv_2610_34320.Plane) R)

/-- Remaining open core: Krejčiřík-Lotoreichik exterior Robin conjecture for negative
Robin parameter `α < 0` on smooth domains other than translated disks of radius `R`. -/
def H2 : Prop :=
  ∀ Ω : Set OMA.S_arxiv_2610_34320.Plane, OMA.S_arxiv_2610_34320.SmoothDomain Ω →
    ∀ α R : ℝ, 0 < R → α < 0 →
      (¬ ∃ c : OMA.S_arxiv_2610_34320.Plane, Ω = Metric.ball c R) →
      let disk := Metric.ball (0 : OMA.S_arxiv_2610_34320.Plane) R
      (MeasureTheory.volume Ω = MeasureTheory.volume disk →
        OMA.S_arxiv_2610_34320.secondLevel α Ω ≤ OMA.S_arxiv_2610_34320.secondLevel α disk) ∧
      (OMA.S_arxiv_2610_34320.perimeter Ω = OMA.S_arxiv_2610_34320.perimeter disk →
        OMA.S_arxiv_2610_34320.secondLevel α Ω ≤ OMA.S_arxiv_2610_34320.secondLevel α disk)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_34320.main := by
  intro h1 h2 Ω hΩ α R hR
  by_cases hα : 0 ≤ α
  · have heq := h1 Ω hΩ α R hR (Or.inl hα)
    exact ⟨fun _ => heq.le, fun _ => heq.le⟩
  · by_cases hball : ∃ c : OMA.S_arxiv_2610_34320.Plane, Ω = Metric.ball c R
    · have heq := h1 Ω hΩ α R hR (Or.inr hball)
      exact ⟨fun _ => heq.le, fun _ => heq.le⟩
    · exact h2 Ω hΩ α R hR (not_le.mp hα) hball

end OMA.R_arxiv_2610_34320_R1
