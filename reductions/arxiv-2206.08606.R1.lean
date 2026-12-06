import OMAStatements.S_arxiv_2206_08606

-- Credit: @dynamicwebpaige
-- Reduction arxiv-2206.08606.R1 of Sodomaco and Teixeira Turatti, Section 2 and Conjecture 6.5
-- (span of singular tuples of a tensor beyond the boundary format).
--
-- Splits Conjecture 6.5 (generic membership T in singularSpan T across all orders k >= 1 and
-- positive formats n : Fin k -> N) along the number of nontrivial factors #{i | 2 <= n i}:
--   H1: generic membership for all formats with at most two nontrivial factors (covering all
--       scalars, all vectors of every dimension, all m x r rectangular complex matrices across
--       every m, r >= 1, and all higher-order tensors with at most two dimensions >= 2);
--   H2: the stabilization conjecture SpanStabilizesBeyondBoundary together with generic
--       membership for genuinely higher-order formats having at least three factors of size >= 2.

namespace OMA.R_arxiv_2206_08606_R1

def H1 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
    (Finset.univ.filter (fun i : Fin k => 2 ≤ n i)).card ≤ 2 →
    OMA.S_arxiv_2206_08606.HoldsGenerically
      (fun T : OMA.S_arxiv_2206_08606.Tensor n => T ∈ OMA.S_arxiv_2206_08606.singularSpan T)

def H2 : Prop :=
  OMA.S_arxiv_2206_08606.SpanStabilizesBeyondBoundary ∧
    (∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
      3 ≤ (Finset.univ.filter (fun i : Fin k => 2 ≤ n i)).card →
      OMA.S_arxiv_2206_08606.HoldsGenerically
        (fun T : OMA.S_arxiv_2206_08606.Tensor n => T ∈ OMA.S_arxiv_2206_08606.singularSpan T))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_08606.main := by
  intro h1 h2
  refine ⟨h2.1, ?_⟩
  intro k hk n hn
  by_cases hcard : (Finset.univ.filter (fun i : Fin k => 2 ≤ n i)).card ≤ 2
  · exact h1 k hk n hn hcard
  · exact h2.2 k hk n hn (by omega)

end OMA.R_arxiv_2206_08606_R1
