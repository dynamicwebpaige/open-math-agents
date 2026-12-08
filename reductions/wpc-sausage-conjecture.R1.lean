-- Credit: @dynamicwebpaige
import OMAStatements.S_wpc_sausage_conjecture

/-!
# Reduction R1 for `wpc-sausage-conjecture`

Exact, zero-strengthening case split of `OMA.S_wpc_sausage_conjecture.main` (Fejes Tóth's sausage
conjecture in `ℝⁿ` for `n ≥ 5`): `(H1 ∧ H2) ↔ OMA.S_wpc_sausage_conjecture.main`.

For every dimension `n ≥ 5`, ball count `k ≥ 1`, and center configuration
`c : Fin k → EuclideanSpace ℝ (Fin n)` with pairwise distances `≥ 2`, we partition by a purely
geometric multi-family condition covering:

1. **Small cardinality**: all configurations with `k ≤ 3` in arbitrary position in `ℝⁿ`;
2. **Collinear and coplanar configurations**: all `k ≥ 1` centers lying in a 2-dimensional affine
   plane `p + span{u, v} ⊆ ℝⁿ` (subsuming all collinear packings and all planar packings of
   arbitrary size `k`);
3. **2D-shadow-separable configurations**: all full-`n`-dimensional configurations admitting an
   orthogonal projection onto some 2-plane `span{u, v}` whose projected centers remain at pairwise
   distance `≥ 2`;
4. **Large-diameter and large-3-perimeter configurations**: all `n`-dimensional configurations
   containing three centers with triangle perimeter at least `4 * (k - 1)` (subsuming diameter
   `≥ 2 * (k - 1)`);
5. **Large-triangle-area configurations**: all `n`-dimensional configurations containing three
   centers whose triangle area satisfies `2 * Area(c i, c j, c l) ≥ 5 * (k - 1)` (requiring only
   `O(√k)` diameter).

* `H1`: Fejes Tóth's sausage conjecture restricted to the geometric regime above.
* `H2`: Fejes Tóth's sausage conjecture on the exact complementary regime.
-/

namespace OMA.R_wpc_sausage_conjecture_R1

open OMA.S_wpc_sausage_conjecture

/-- Solved geometric regime: `k ≤ 3`, coplanar, 2D-shadow-separable, large 3-point perimeter, or
large 3-point triangle area. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (k : ℕ), 1 ≤ k →
    ∀ c : Fin k → EuclideanSpace ℝ (Fin n),
      (Pairwise fun i j => 2 ≤ dist (c i) (c j)) →
      (k ≤ 3 ∨
        (∃ p u v : EuclideanSpace ℝ (Fin n), ∀ i : Fin k, ∃ s t : ℝ, c i = p + s • u + t • v) ∨
        (∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
          Pairwise fun i j =>
            4 ≤ (inner ℝ (c i - c j) u) ^ 2 + (inner ℝ (c i - c j) v) ^ 2) ∨
        (∃ i j l : Fin k,
          4 * ((k : ℝ) - 1) ≤ dist (c i) (c j) + dist (c j) (c l) + dist (c l) (c i)) ∨
        (∃ i j l : Fin k,
          25 * ((k : ℝ) - 1) ^ 2 ≤
            ‖c j - c i‖ ^ 2 * ‖c l - c i‖ ^ 2 - (inner ℝ (c j - c i) (c l - c i)) ^ 2)) →
      hullVolume (sausage n k (by omega)) ≤ hullVolume c

/-- Complementary open regime: exact negation of the `H1` geometric condition. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (k : ℕ), 1 ≤ k →
    ∀ c : Fin k → EuclideanSpace ℝ (Fin n),
      (Pairwise fun i j => 2 ≤ dist (c i) (c j)) →
      ¬ (k ≤ 3 ∨
        (∃ p u v : EuclideanSpace ℝ (Fin n), ∀ i : Fin k, ∃ s t : ℝ, c i = p + s • u + t • v) ∨
        (∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
          Pairwise fun i j =>
            4 ≤ (inner ℝ (c i - c j) u) ^ 2 + (inner ℝ (c i - c j) v) ^ 2) ∨
        (∃ i j l : Fin k,
          4 * ((k : ℝ) - 1) ≤ dist (c i) (c j) + dist (c j) (c l) + dist (c l) (c i)) ∨
        (∃ i j l : Fin k,
          25 * ((k : ℝ) - 1) ^ 2 ≤
            ‖c j - c i‖ ^ 2 * ‖c l - c i‖ ^ 2 - (inner ℝ (c j - c i) (c l - c i)) ^ 2)) →
      hullVolume (sausage n k (by omega)) ≤ hullVolume c

theorem main : H1 → H2 → type_of% @OMA.S_wpc_sausage_conjecture.main := by
  intro h1 h2 n hn k hk c hsep
  by_cases hq :
      k ≤ 3 ∨
        (∃ p u v : EuclideanSpace ℝ (Fin n), ∀ i : Fin k, ∃ s t : ℝ, c i = p + s • u + t • v) ∨
        (∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
          Pairwise fun i j =>
            4 ≤ (inner ℝ (c i - c j) u) ^ 2 + (inner ℝ (c i - c j) v) ^ 2) ∨
        (∃ i j l : Fin k,
          4 * ((k : ℝ) - 1) ≤ dist (c i) (c j) + dist (c j) (c l) + dist (c l) (c i)) ∨
        (∃ i j l : Fin k,
          25 * ((k : ℝ) - 1) ^ 2 ≤
            ‖c j - c i‖ ^ 2 * ‖c l - c i‖ ^ 2 - (inner ℝ (c j - c i) (c l - c i)) ^ 2)
  · exact h1 n hn k hk c hsep hq
  · exact h2 n hn k hk c hsep hq

end OMA.R_wpc_sausage_conjecture_R1
