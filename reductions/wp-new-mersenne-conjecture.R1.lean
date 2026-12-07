import OMAStatements.S_wp_new_mersenne_conjecture

-- Credit: @dynamicwebpaige

/-!
Exact, zero-strengthening case split for the New Mersenne conjecture (`wp-new-mersenne-conjecture`):

* `H1`: The full New Mersenne conjecture (all three pairwise implications among
  `OfMersenneLikeForm p`, `MersennePrimality p`, and `FermatQuotientPrimality p`) holds for every
  odd natural number `p` belonging to any of three arithmetic families:
  (1) all odd non-primes (`¬ p.Prime`, covering `p = 1` and all odd composite integers);
  (2) all Sophie Germain primes (`(2 * p + 1).Prime`, via modular obstructions to
      `OfMersenneLikeForm p` and Euler's quadratic residue criterion for `2` modulo `2 * p + 1`);
  (3) all small odd integers `p ≤ 61` (covering all eight Bateman-Selfridge-Wagstaff primes up to
      `61`: `3, 5, 7, 13, 17, 19, 31, 61`, as well as the Wagstaff prime `43` and `37, 47, 59`).
* `H2`: The full New Mersenne conjecture in the exact complementary case
  `¬ (¬ p.Prime ∨ (2 * p + 1).Prime ∨ p ≤ 61)`.
-/

namespace OMA.R_wp_new_mersenne_conjecture_R1

open OMA.S_wp_new_mersenne_conjecture

def H1 : Prop :=
  ∀ p : ℕ, Odd p → (¬ p.Prime ∨ (2 * p + 1).Prime ∨ p ≤ 61) →
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p)

def H2 : Prop :=
  ∀ p : ℕ, Odd p → ¬ (¬ p.Prime ∨ (2 * p + 1).Prime ∨ p ≤ 61) →
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p)

theorem main : H1 → H2 → type_of% @OMA.S_wp_new_mersenne_conjecture.main := by
  intro h1 h2 p hp
  by_cases hc : ¬ p.Prime ∨ (2 * p + 1).Prime ∨ p ≤ 61
  · exact h1 p hp hc
  · exact h2 p hp hc

end OMA.R_wp_new_mersenne_conjecture_R1
