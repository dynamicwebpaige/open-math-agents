import OMAStatements.S_wp_feit_thompson_conjecture

-- Credit: @dynamicwebpaige

namespace OMA.R_wp_feit_thompson_conjecture_R1

/-- Structural necessity conditions for any counterexample to the Feit-Thompson conjecture:
if distinct primes `p` and `q` satisfy `(p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)`, then
`3 ≤ q < p`, `q ∤ p - 1`, `¬ (p % 4 = 1 ∧ q % 4 = 3)` (Le 1995), every prime divisor `r` of
`(p ^ q - 1) / (p - 1)` satisfies `2 * p * q ∣ r - 1`, and if `q = 3` then
`(p ^ 3 - 1) / (p - 1)` is prime. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1) →
    3 ≤ q ∧ q < p ∧ ¬ (q ∣ p - 1) ∧ ¬ (p % 4 = 1 ∧ q % 4 = 3) ∧
      (∀ r : ℕ, r.Prime → r ∣ (p ^ q - 1) / (p - 1) → 2 * p * q ∣ r - 1) ∧
      (q = 3 → ((p ^ 3 - 1) / (p - 1)).Prime)

/-- Remaining Feit-Thompson conjecture restricted to prime pairs satisfying all five structural
necessity obstructions from `H1`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    3 ≤ q → q < p → ¬ (q ∣ p - 1) → ¬ (p % 4 = 1 ∧ q % 4 = 3) →
    (∀ r : ℕ, r.Prime → r ∣ (p ^ q - 1) / (p - 1) → 2 * p * q ∣ r - 1) →
    (q = 3 → ((p ^ 3 - 1) / (p - 1)).Prime) →
    ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

theorem main : H1 → H2 → type_of% @OMA.S_wp_feit_thompson_conjecture.main := by
  intro h1 h2 p q hp hq hne hdvd
  obtain ⟨h3q, hqp, hndvd, hmod4, hfac, hq3⟩ := h1 p q hp hq hne hdvd
  exact h2 p q hp hq h3q hqp hndvd hmod4 hfac hq3 hdvd

end OMA.R_wp_feit_thompson_conjecture_R1
