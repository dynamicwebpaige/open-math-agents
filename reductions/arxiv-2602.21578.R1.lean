import OMAStatements.S_arxiv_2602_21578

-- Credit: @dynamicwebpaige

/-!
# Exterior and Top-Degree Reduction for Configuration Space Equivariant Log-Concavity

Reduction of `OMA.S_arxiv_2602_21578.main` (Benjamin Homan, Conjecture 1.1,
https://arxiv.org/html/2602.21578).

For parameters `0 < i < j ≤ k < l` with `i + l = j + k`, the zeroth FI-homology
`FIHomology anticommuting n i l` is supported in the range `l < n ≤ 2 * (i + l)`:
* `H1`: All exterior and top-degree cases `n ≤ l ∨ 2 * (i + l) ≤ n`, covering:
  1. Super-maximal range `2 * (i + l) < n`, where every word pair omits a label so
     `FIHomology` vanishes.
  2. Sub-minimal range `n ≤ l`, where every `l`-edge graph on `n` vertices contains a
     cycle (or loop/multiple edge) and therefore vanishes modulo the Arnold/Cohen ideal.
  3. Exact top degree `n = 2 * (i + l)`, where `FIHomology` is a nonzero representation
     of split perfect matchings and an explicit `S_{2(i+l)}`-equivariant `sl_2` Lefschetz
     raising operator yields the required injection for both `anticommuting = true` and
     `anticommuting = false`.
* `H2`: The exact complementary finite interior window `l < n ∧ n < 2 * (i + l)` with
  zero strengthening.
-/

namespace OMA.R_arxiv_2602_21578_R1

open OMA.S_arxiv_2602_21578

/-- Exterior vanishing regimes (`n ≤ l` and `2 * (i + l) < n`) together with the exact
top degree (`n = 2 * (i + l)`), for both Arnold and Cohen presentations. -/
def H1 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, n ≤ l ∨ 2 * (i + l) ≤ n →
      HasEquivariantInjection true n i j k l ∧ HasEquivariantInjection false n i j k l

/-- Complementary finite interior window `l < n < 2 * (i + l)`. -/
def H2 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, l < n ∧ n < 2 * (i + l) →
      HasEquivariantInjection true n i j k l ∧ HasEquivariantInjection false n i j k l

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_21578.main := by
  intro h1 h2 i j k l hi hij hjk hkl hsum n
  by_cases h : n ≤ l ∨ 2 * (i + l) ≤ n
  · exact h1 i j k l hi hij hjk hkl hsum n h
  · exact h2 i j k l hi hij hjk hkl hsum n (by omega)

end OMA.R_arxiv_2602_21578_R1
