-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2507_05034

/-!
Reduction of Conjecture 1 of Mustapha, Alali, and Albin (arXiv:2507.05034, Section 4.3) on interior
continuity of variational solutions to the 2D nonlocal Poisson problem for `3 < β < 4` and
`f ∈ L²(Ω)`:
- `H1`: establishes interior continuity (`∃ g : Plane → ℝ, ContinuousOn g Ω ∧ u =ᵐ[volume.restrict Ω] g`)
  whenever `u` satisfies the local fractional Sobolev condition `H^{β - 2}_{loc}(Ω)` (every point of
  `Ω` has an open neighborhood `U ⊆ Ω` on which `u` agrees a.e. with an integrable function `w` on
  `Plane` satisfying `∫ (1 + ‖ξ‖^2)^(β - 2) * ‖ℱ w ξ‖^2 < ∞`), capturing the sharp 2D Sobolev
  embedding threshold `β - 2 > 1 = dim / 2` (`3 < β`).
- `H2`: the complementary open PDE regularity regime where `u` fails to lie in `H^{β - 2}_{loc}(Ω)`.
-/

open MeasureTheory OMA.S_arxiv_2507_05034

namespace OMA.R_arxiv_2507_05034_R1

def H1 : Prop :=
  ∀ (Ω : Set Plane) (δ β : ℝ) (f b u : Plane → ℝ),
    IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
    0 < δ → 3 < β → β < 4 →
    MemLp f 2 (volume.restrict Ω) →
    IsSolution Ω δ β f b u →
    (∀ x₀ ∈ Ω, ∃ U : Set Plane, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ∃ w : Plane → ℝ,
        Integrable w volume ∧
        u =ᵐ[volume.restrict U] w ∧
        Integrable (fun ξ : Plane =>
          (1 + ‖ξ‖ ^ 2) ^ (β - 2) *
            ‖FourierTransform.fourier (fun x : Plane => (w x : ℂ)) ξ‖ ^ 2) volume) →
    ∃ g : Plane → ℝ, ContinuousOn g Ω ∧ u =ᵐ[volume.restrict Ω] g

def H2 : Prop :=
  ∀ (Ω : Set Plane) (δ β : ℝ) (f b u : Plane → ℝ),
    IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
    0 < δ → 3 < β → β < 4 →
    MemLp f 2 (volume.restrict Ω) →
    IsSolution Ω δ β f b u →
    ¬ (∀ x₀ ∈ Ω, ∃ U : Set Plane, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
        ∃ w : Plane → ℝ,
          Integrable w volume ∧
          u =ᵐ[volume.restrict U] w ∧
          Integrable (fun ξ : Plane =>
            (1 + ‖ξ‖ ^ 2) ^ (β - 2) *
              ‖FourierTransform.fourier (fun x : Plane => (w x : ℂ)) ξ‖ ^ 2) volume) →
    ∃ g : Plane → ℝ, ContinuousOn g Ω ∧ u =ᵐ[volume.restrict Ω] g

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_05034.main := by
  intro h1 h2 Ω δ β f b u hconn hbdd hsmooth hδ hβ3 hβ4 hf hsol
  by_cases hSob :
    ∀ x₀ ∈ Ω, ∃ U : Set Plane, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ∃ w : Plane → ℝ,
        Integrable w volume ∧
        u =ᵐ[volume.restrict U] w ∧
        Integrable (fun ξ : Plane =>
          (1 + ‖ξ‖ ^ 2) ^ (β - 2) *
            ‖FourierTransform.fourier (fun x : Plane => (w x : ℂ)) ξ‖ ^ 2) volume
  · exact h1 Ω δ β f b u hconn hbdd hsmooth hδ hβ3 hβ4 hf hsol hSob
  · exact h2 Ω δ β f b u hconn hbdd hsmooth hδ hβ3 hβ4 hf hsol hSob

end OMA.R_arxiv_2507_05034_R1
