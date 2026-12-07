import OMAStatements.S_arxiv_2512_23204

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2512_23204_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n →
    (2 : ℝ) ∈ upperBounds {e : ℝ | OMA.S_arxiv_2512_23204.AdmissibleExponent n e}

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (2 : ℝ) ∈ lowerBounds (upperBounds {e : ℝ | OMA.S_arxiv_2512_23204.AdmissibleExponent n e})

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_23204.main := by
  intro h1 h2
  rcases h2 with ⟨N, hN⟩
  refine ⟨max N 2, fun n hn heven => ?_⟩
  exact ⟨h1 n (le_of_max_le_right hn) heven, hN n (le_of_max_le_left hn) heven⟩

end OMA.R_arxiv_2512_23204_R1
