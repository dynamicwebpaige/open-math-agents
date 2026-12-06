-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2306_02959

namespace OMA.R_arxiv_2306_02959_R1

/-- Upper bound half of Criscitiello-Boumal Problem P1 (arXiv:2306.02959, Section 7):
there exists a universal constant C > 0 such that for all dimensions d >= 2,
radii r > 0, and accuracies 0 < eps <= 1/2, geodesically convex 1-Lipschitz
optimization over the hyperbolic ball of radius r in H^d can be solved within
C * (r / tanh r) * d * log (1 / eps) first-order oracle queries. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (r : ℝ), 2 ≤ d → 0 < r →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ N : ℕ,
          (N : ℝ) ≤ C * (OMA.S_arxiv_2306_02959.curvatureFactor r * d) * Real.log (1 / ε) ∧
          OMA.S_arxiv_2306_02959.SolvesWithin d r ε N

/-- Lower bound half of Criscitiello-Boumal Problem P1 (arXiv:2306.02959, Section 7):
there exists a universal constant c > 0 such that for all dimensions d >= 2 and
radii r > 0, there exists 0 < eps <= 1/2 for which no deterministic first-order
algorithm solves the problem in fewer than c * (r / tanh r) * d * log (1 / eps)
queries. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (r : ℝ), 2 ≤ d → 0 < r →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
        ∀ N : ℕ,
          (N : ℝ) < c * (OMA.S_arxiv_2306_02959.curvatureFactor r * d) * Real.log (1 / ε) →
          ¬ OMA.S_arxiv_2306_02959.SolvesWithin d r ε N

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_02959.main := by
  rintro ⟨C, hC, h1⟩ ⟨c, hc, h2⟩
  exact ⟨c, C, hc, hC, fun d r hd hr => ⟨h1 d r hd hr, h2 d r hd hr⟩⟩

end OMA.R_arxiv_2306_02959_R1
