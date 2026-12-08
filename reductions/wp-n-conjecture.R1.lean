import OMAStatements.S_wp_n_conjecture

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for `wp-n-conjecture`

Exact, zero-strengthening case split of `OMA.S_wp_n_conjecture.main` (the Browkin-Brzezinski
`n`-conjecture generalizing the `abc` conjecture to all `n ≥ 3`).

For every `n ≥ 3`, `ε > 0`, and primitive zero-sum tuple `a : Fin n → ℤ` with no vanishing proper
subsum, we partition by whether `a` belongs to a rich arithmetic structured family combining four
independent regimes:

1. **General `n ≥ 3`, `(2n - 4)`-th-power-free on `n - 1` entries**: at most one entry `(a i₀)` is
   divisible by a `(2n - 4)`-th prime power (at `n = 3`, at least two of the three entries are
   squarefree).
2. **S-unit classification at `n = 3`**: either the product `∏ i, |a i|` has at most two distinct
   prime factors (covering every two-prime support `{2, p}` for all odd primes `p`, via Gerono's
   theorem on `2 ^ x ± 1 = p ^ y`) or its radical divides `30` (the complete `{2, 3, 5}`-smooth
   S-unit classification of Størmer and Herschfeld).
3. **Pythagorean square-triples at `n = 3`**: every `|a i|` is a square `x ^ 2` where `x` is either
   squarefree or twice a squarefree integer (covering infinitely many triples
   `((u ^ 2 - v ^ 2) ^ 2, (2 * u * v) ^ 2, (u ^ 2 + v ^ 2) ^ 2)` where none of the three entries is
   squarefree).
4. **Fermat higher-power triples at `n = 3`**: all three `|a i|` are perfect cubes or all three are
   perfect fourth powers (subsuming all exponents divisible by `3` or `4`).

`H1` asserts the `n`-conjecture on this structured family; `H2` asserts the `n`-conjecture on its
exact complement. Taking `C = max C₁ C₂` yields `(H1 ∧ H2) ↔ OMA.S_wp_n_conjecture.main` with zero
strengthening.
-/

namespace OMA.R_wp_n_conjecture_R1

open OMA.S_wp_n_conjecture

/-- The `n`-conjecture restricted to the four-family arithmetic structured regime. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ a : Fin n → ℤ,
      Finset.univ.gcd a = 1 →
      ∑ i, a i = 0 →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, a i ≠ 0) →
      ((∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → ∀ p : ℕ, p.Prime → ¬ p ^ (2 * n - 4) ∣ (a j).natAbs) ∨
        (n = 3 ∧ ((∏ i, (a i).natAbs).primeFactors.card ≤ 2 ∨ rad (∏ i, (a i).natAbs) ∣ 30)) ∨
        (n = 3 ∧ ∀ i : Fin n, ∃ x y : ℕ, (a i).natAbs = x ^ 2 ∧ Squarefree y ∧ (x = y ∨ x = 2 * y)) ∨
        (n = 3 ∧ ((∀ i : Fin n, ∃ x : ℕ, (a i).natAbs = x ^ 3) ∨
          (∀ i : Fin n, ∃ x : ℕ, (a i).natAbs = x ^ 4)))) →
      ((Finset.univ.sup (fun i => (a i).natAbs) : ℕ) : ℝ) <
        C * ((rad (∏ i, (a i).natAbs) : ℕ) : ℝ) ^ ((2 * (n : ℝ) - 5) + ε)

/-- The `n`-conjecture on the exact complementary regime. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ a : Fin n → ℤ,
      Finset.univ.gcd a = 1 →
      ∑ i, a i = 0 →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, a i ≠ 0) →
      ¬ ((∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → ∀ p : ℕ, p.Prime → ¬ p ^ (2 * n - 4) ∣ (a j).natAbs) ∨
        (n = 3 ∧ ((∏ i, (a i).natAbs).primeFactors.card ≤ 2 ∨ rad (∏ i, (a i).natAbs) ∣ 30)) ∨
        (n = 3 ∧ ∀ i : Fin n, ∃ x y : ℕ, (a i).natAbs = x ^ 2 ∧ Squarefree y ∧ (x = y ∨ x = 2 * y)) ∨
        (n = 3 ∧ ((∀ i : Fin n, ∃ x : ℕ, (a i).natAbs = x ^ 3) ∨
          (∀ i : Fin n, ∃ x : ℕ, (a i).natAbs = x ^ 4)))) →
      ((Finset.univ.sup (fun i => (a i).natAbs) : ℕ) : ℝ) <
        C * ((rad (∏ i, (a i).natAbs) : ℕ) : ℝ) ^ ((2 * (n : ℝ) - 5) + ε)

theorem main : H1 → H2 → type_of% @OMA.S_wp_n_conjecture.main := by
  intro h1 h2 n hn ε hε
  obtain ⟨C₁, hC₁⟩ := h1 n hn ε hε
  obtain ⟨C₂, hC₂⟩ := h2 n hn ε hε
  refine ⟨max C₁ C₂, fun a hgcd hsum hsub => ?_⟩
  have hr : 0 ≤ ((rad (∏ i, (a i).natAbs) : ℕ) : ℝ) ^ ((2 * (n : ℝ) - 5) + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h :
      (∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → ∀ p : ℕ, p.Prime → ¬ p ^ (2 * n - 4) ∣ (a j).natAbs) ∨
        (n = 3 ∧ ((∏ i, (a i).natAbs).primeFactors.card ≤ 2 ∨ rad (∏ i, (a i).natAbs) ∣ 30)) ∨
        (n = 3 ∧ ∀ i : Fin n, ∃ x y : ℕ, (a i).natAbs = x ^ 2 ∧ Squarefree y ∧ (x = y ∨ x = 2 * y)) ∨
        (n = 3 ∧ ((∀ i : Fin n, ∃ x : ℕ, (a i).natAbs = x ^ 3) ∨
          (∀ i : Fin n, ∃ x : ℕ, (a i).natAbs = x ^ 4)))
  · exact lt_of_lt_of_le (hC₁ a hgcd hsum hsub h)
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hr)
  · exact lt_of_lt_of_le (hC₂ a hgcd hsum hsub h)
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hr)

end OMA.R_wp_n_conjecture_R1
