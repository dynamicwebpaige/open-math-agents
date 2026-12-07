-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2301_12484
import Mathlib

namespace OMA.R_arxiv_2301_12484_R1

def H1 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → (∑ i, k i) = 1 →
    ∃ b : ℕ → ℤ, Function.Periodic b (2 * ℓ + 2 * ∑ i, k i) ∧
      ∀ N : ℕ,
        (OMA.S_arxiv_2301_12484.generatingSection k N *
          OMA.S_arxiv_2301_12484.factors N (fun d => (b d).toNat)).coeff N =
          (OMA.S_arxiv_2301_12484.factors N (fun d => (-(b d)).toNat)).coeff N

def H2 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → 2 ≤ ∑ i, k i →
    ∃ b : ℕ → ℤ, Function.Periodic b (2 * ℓ + 2 * ∑ i, k i) ∧
      ∀ N : ℕ,
        (OMA.S_arxiv_2301_12484.generatingSection k N *
          OMA.S_arxiv_2301_12484.factors N (fun d => (b d).toNat)).coeff N =
          (OMA.S_arxiv_2301_12484.factors N (fun d => (-(b d)).toNat)).coeff N

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_12484.main := by
  intro h1 h2 ℓ k hℓ hk
  by_cases hsum : (∑ i, k i) = 1
  · exact h1 ℓ k hℓ hsum
  · exact h2 ℓ k hℓ (by omega)

end OMA.R_arxiv_2301_12484_R1
