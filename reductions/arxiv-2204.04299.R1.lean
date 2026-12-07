-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2204_04299

namespace OMA.R_arxiv_2204_04299_R1

open OMA.S_arxiv_2204_04299

def H1 : Prop :=
  (∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → ∀ k : ℕ,
    (∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k) →
      (∀ i, k ≤ d i) ∧ IsGraphic (fun i => d i - k)) ∧
  (∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → ∀ k : ℕ,
    (k ≤ 1 ∨ ∃ r : ℕ, ∀ i, d i = r) →
    (∀ i, k ≤ d i) → IsGraphic (fun i => d i - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k)

def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → ∀ k : ℕ,
    2 ≤ k → ¬ (∃ r : ℕ, ∀ i, d i = r) →
    (∀ i, k ≤ d i) → IsGraphic (fun i => d i - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_04299.main := by
  intro h1 h2 n hn d hd k
  constructor
  · exact h1.1 n hn d hd k
  · rintro ⟨hk, hsub⟩
    by_cases hk1 : k ≤ 1
    · exact h1.2 n hn d hd k (Or.inl hk1) hk hsub
    · by_cases hreg : ∃ r : ℕ, ∀ i, d i = r
      · exact h1.2 n hn d hd k (Or.inr hreg) hk hsub
      · exact h2 n hn d hd k (by omega) hreg hk hsub

end OMA.R_arxiv_2204_04299_R1
