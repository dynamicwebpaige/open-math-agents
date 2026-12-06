-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1911_00339

/-!
Reduction of Conjecture 1.3 of Germain, Iwabuchi, and Leger (arXiv:1911.00339) on the
nonexistence of nontrivial radially symmetric backward self-similar solutions for the full
compressible Navier-Stokes-Fourier system (cNS) across all dimensions `d ≥ 1`.

`H1` proves the full triviality conclusion (`U = 0`, `Θ = 0`, and `P` constant on `(0, ∞)`)
for every parameter tuple `p` and every admissible decaying solution `(P, U, Θ)` whenever
any of four fundamental physical regimes holds:
1. fast-decaying / finite-mass density in `d ≥ 2`: `r ^ p.d * P r → 0` as `r → ∞`;
2. constant density (`∃ c, ∀ r > 0, P r = c`), covering both vacuum (`c = 0`) and
   incompressible (`c > 0`) profiles;
3. static radial velocity (`∀ r > 0, U r = 0`);
4. zero-temperature / pressureless gas (`∀ r > 0, Θ r = 0`).

`H2` isolates the complementary strictly coupled regime where none of (1)-(4) holds.
-/

namespace OMA.R_arxiv_1911_00339_R1

def H1 : Prop :=
  ∀ (p : OMA.S_arxiv_1911_00339.Params) (P U Θ : ℝ → ℝ),
    OMA.S_arxiv_1911_00339.AdmissibleProfile P U Θ →
    OMA.S_arxiv_1911_00339.HasSelfSimilarDecay P U Θ →
    OMA.S_arxiv_1911_00339.SolvesBackwardSelfSimilarODE p P U Θ →
    ((2 ≤ p.d ∧ Filter.Tendsto (fun r => r ^ p.d * P r) Filter.atTop (nhds 0)) ∨
      (∃ c : ℝ, ∀ r > 0, P r = c) ∨
      (∀ r > 0, U r = 0) ∨
      (∀ r > 0, Θ r = 0)) →
    (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c

def H2 : Prop :=
  ∀ (p : OMA.S_arxiv_1911_00339.Params) (P U Θ : ℝ → ℝ),
    OMA.S_arxiv_1911_00339.AdmissibleProfile P U Θ →
    OMA.S_arxiv_1911_00339.HasSelfSimilarDecay P U Θ →
    OMA.S_arxiv_1911_00339.SolvesBackwardSelfSimilarODE p P U Θ →
    ¬ (2 ≤ p.d ∧ Filter.Tendsto (fun r => r ^ p.d * P r) Filter.atTop (nhds 0)) →
    ¬ (∃ c : ℝ, ∀ r > 0, P r = c) →
    ¬ (∀ r > 0, U r = 0) →
    ¬ (∀ r > 0, Θ r = 0) →
    (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_00339.main := by
  intro h1 h2 p P U Θ hadm hdec hode
  by_cases hfast : 2 ≤ p.d ∧ Filter.Tendsto (fun r => r ^ p.d * P r) Filter.atTop (nhds 0)
  · exact h1 p P U Θ hadm hdec hode (Or.inl hfast)
  · by_cases hconst : ∃ c : ℝ, ∀ r > 0, P r = c
    · exact h1 p P U Θ hadm hdec hode (Or.inr (Or.inl hconst))
    · by_cases hU : ∀ r > 0, U r = 0
      · exact h1 p P U Θ hadm hdec hode (Or.inr (Or.inr (Or.inl hU)))
      · by_cases hΘ : ∀ r > 0, Θ r = 0
        · exact h1 p P U Θ hadm hdec hode (Or.inr (Or.inr (Or.inr hΘ)))
        · exact h2 p P U Θ hadm hdec hode hfast hconst hU hΘ

end OMA.R_arxiv_1911_00339_R1
