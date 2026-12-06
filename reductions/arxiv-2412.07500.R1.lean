import OMAStatements.S_arxiv_2412_07500
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Conjecture 26 of Formánková Levá, Holubová, and Nečesal

Conjecture 26 asserts that for every `q > 1`, the supremum `β*(q)` of `betaStarSet q`
(the admissible parameters for nontrivial `H²(ℝ)` functions with `J(qβ, β, v) = 0`) equals
the supremum `β̂(q)` of `betaHatSet q` (the admissible parameters from periodic Fučík
eigenfunctions over all periods `T > 0`).

This reduction splits Conjecture 26 unconditionally for all `q > 1` into two hypotheses:

* `H1`: nonemptiness of `betaStarSet q`, the upper bound `1` on both `betaStarSet q` and
  `betaHatSet q`, and the approximation inequality `β̂(q) ≤ β*(q)`.
* `H2`: the reverse approximation inequality `β*(q) ≤ β̂(q)`, namely that every element of
  `betaStarSet q` can be approximated from below up to arbitrary `ε > 0` by an element of
  `betaHatSet q`.
-/

namespace OMA.R_arxiv_2412_07500_R1

open OMA.S_arxiv_2412_07500

/-- Hypothesis H1: for every `q > 1`, `betaStarSet q` is nonempty, both `betaStarSet q` and
`betaHatSet q` are bounded above by `1`, and every element of `betaHatSet q` is approximated
within any `ε > 0` by an element of `betaStarSet q` (giving `β̂(q) ≤ β*(q) ≤ 1`). -/
def H1 : Prop :=
  ∀ q : ℝ, 1 < q →
    (betaStarSet q).Nonempty ∧
    (∀ β ∈ betaStarSet q, β ≤ 1) ∧
    (∀ β ∈ betaHatSet q, β ≤ 1) ∧
    (∀ β ∈ betaHatSet q, ∀ ε : ℝ, 0 < ε → ∃ β' ∈ betaStarSet q, β - ε ≤ β')

/-- Hypothesis H2: for every `q > 1`, every element of `betaStarSet q` is approximated within
any `ε > 0` by an element of `betaHatSet q` (giving `β*(q) ≤ β̂(q)`). -/
def H2 : Prop :=
  ∀ q : ℝ, 1 < q →
    ∀ β ∈ betaStarSet q, ∀ ε : ℝ, 0 < ε → ∃ β' ∈ betaHatSet q, β - ε ≤ β'

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_07500.main := by
  intro h1 h2 q hq
  obtain ⟨hStarNE, hStarBdd, hHatBdd, hHatLeStar⟩ := h1 q hq
  have hStarBddAbove : BddAbove (betaStarSet q) := ⟨1, hStarBdd⟩
  have hHatBddAbove : BddAbove (betaHatSet q) := ⟨1, hHatBdd⟩
  have ⟨β₀, hβ₀⟩ := hStarNE
  obtain ⟨β₁, hβ₁, _⟩ := h2 q hq β₀ hβ₀ 1 zero_lt_one
  have hHatNE : (betaHatSet q).Nonempty := ⟨β₁, hβ₁⟩
  set bStar : ℝ := sSup (betaStarSet q)
  set bHat : ℝ := sSup (betaHatSet q)
  have hLUBStar : IsLUB (betaStarSet q) bStar := isLUB_csSup hStarNE hStarBddAbove
  have hLUBHat : IsLUB (betaHatSet q) bHat := isLUB_csSup hHatNE hHatBddAbove
  have hHatLe : bHat ≤ bStar := by
    refine csSup_le hHatNE ?_
    intro β hβ
    by_contra hlt
    have hlt' : bStar < β := lt_of_not_ge hlt
    obtain ⟨β', hβ', happrox⟩ := hHatLeStar β hβ ((β - bStar) / 2) (by linarith)
    have hle : β' ≤ bStar := le_csSup hStarBddAbove hβ'
    linarith
  have hStarLe : bStar ≤ bHat := by
    refine csSup_le hStarNE ?_
    intro β hβ
    by_contra hlt
    have hlt' : bHat < β := lt_of_not_ge hlt
    obtain ⟨β', hβ', happrox⟩ := h2 q hq β hβ ((β - bHat) / 2) (by linarith)
    have hle : β' ≤ bHat := le_csSup hHatBddAbove hβ'
    linarith
  have hEq : bHat = bStar := le_antisymm hHatLe hStarLe
  exact ⟨bStar, hLUBStar, hEq ▸ hLUBHat⟩

end OMA.R_arxiv_2412_07500_R1
