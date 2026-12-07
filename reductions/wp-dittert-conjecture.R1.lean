-- Credit: @dynamicwebpaige
import OMAStatements.S_wp_dittert_conjecture

/-!
Reduction R1 for the Dittert conjecture (`wp-dittert-conjecture`).

We perform an exact, zero-strengthening case split on `(n, A)` into two subgoals:
* `H1`: Dittert's inequality and strict uniqueness hold for five concrete matrix families:
  (1) small orders `n ≤ 2`;
  (2) nonnegative rank-1 matrices `A i j = u i * v j`;
  (3) matrices containing an all-zero row or an all-zero column;
  (4) generalized permutation (monomial) matrices supported on a single permutation `σ`;
  (5) nonnegative combinations of the all-ones matrix and a permutation matrix
      `A i j = a + if j = π i then b else 0` (which automatically satisfy `n * a + b = 1`).
* `H2`: Dittert's inequality and strict uniqueness hold in the exact complementary case.
-/

namespace OMA.R_wp_dittert_conjecture_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ A i j) → ∑ i, ∑ j, A i j = (n : ℝ) →
    (n ≤ 2 ∨
      (∃ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ ∀ i j, A i j = u i * v j) ∨
      ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ i j, j ≠ σ i → A i j = 0) ∨
      (∃ (π : Equiv.Perm (Fin n)) (a b : ℝ),
        0 ≤ a ∧ 0 ≤ b ∧ ∀ i j, A i j = a + if j = π i then b else 0)) →
    OMA.S_wp_dittert_conjecture.dittertPhi A ≤
      OMA.S_wp_dittert_conjecture.dittertPhi (OMA.S_wp_dittert_conjecture.uniformMatrix n) ∧
      (OMA.S_wp_dittert_conjecture.dittertPhi A =
        OMA.S_wp_dittert_conjecture.dittertPhi (OMA.S_wp_dittert_conjecture.uniformMatrix n) →
        A = OMA.S_wp_dittert_conjecture.uniformMatrix n)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ A i j) → ∑ i, ∑ j, A i j = (n : ℝ) →
    ¬ (n ≤ 2 ∨
      (∃ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ ∀ i j, A i j = u i * v j) ∨
      ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ i j, j ≠ σ i → A i j = 0) ∨
      (∃ (π : Equiv.Perm (Fin n)) (a b : ℝ),
        0 ≤ a ∧ 0 ≤ b ∧ ∀ i j, A i j = a + if j = π i then b else 0)) →
    OMA.S_wp_dittert_conjecture.dittertPhi A ≤
      OMA.S_wp_dittert_conjecture.dittertPhi (OMA.S_wp_dittert_conjecture.uniformMatrix n) ∧
      (OMA.S_wp_dittert_conjecture.dittertPhi A =
        OMA.S_wp_dittert_conjecture.dittertPhi (OMA.S_wp_dittert_conjecture.uniformMatrix n) →
        A = OMA.S_wp_dittert_conjecture.uniformMatrix n)

theorem main : H1 → H2 → type_of% @OMA.S_wp_dittert_conjecture.main := by
  intro h1 h2 n hn A hA hsum
  by_cases hc :
      n ≤ 2 ∨
        (∃ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ ∀ i j, A i j = u i * v j) ∨
        ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) ∨
        (∃ σ : Equiv.Perm (Fin n), ∀ i j, j ≠ σ i → A i j = 0) ∨
        (∃ (π : Equiv.Perm (Fin n)) (a b : ℝ),
          0 ≤ a ∧ 0 ≤ b ∧ ∀ i j, A i j = a + if j = π i then b else 0)
  · exact h1 n hn A hA hsum hc
  · exact h2 n hn A hA hsum hc

end OMA.R_wp_dittert_conjecture_R1
