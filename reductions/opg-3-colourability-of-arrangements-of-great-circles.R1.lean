import OMAStatements.S_opg_3_colourability_of_arrangements_of_great_circles

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for `opg-3-colourability-of-arrangements-of-great-circles`

Splits `OMA.S_opg_3_colourability_of_arrangements_of_great_circles.main` by exact case analysis
(`by_cases`, with zero strengthening of hypotheses) into two complementary regimes:

* `H1`: All general-position arrangements of `k ≤ 5` great circles (arbitrary normals in `ℝ³`)
  and all projective conic / moment-curve arrangements for every `k ≥ 3` (normals equivalent
  under `GL₃(ℝ)`, permutation, and nonzero scaling to `(1, t i, (t i)²)` with `StrictMono t`).
* `H2`: The exact complementary regime (`k ≥ 6` and normals not `GL₃(ℝ)`-equivalent up to
  permutation and nonzero scaling to a moment-curve arrangement).
-/

namespace OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles

/-- Solved regime: all general-position arrangements with `k ≤ 5` circles, and all projective
conic (moment-curve) arrangements for arbitrary `k ≥ 3`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 3 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    (k ≤ 5 ∨ ∃ (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (e : Equiv.Perm (Fin k)) (t : Fin k → ℝ),
      StrictMono t ∧ ∀ i : Fin k,
        ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • WithLp.toLp 2 ![1, t i, (t i) ^ 2]) →
    ∃ c : EuclideanSpace ℝ (Fin 3) → Fin 3, ∀ p q, IsVertex n p → IsVertex n q →
      IsArc n p q → c p ≠ c q

/-- Remaining open regime: exact negation of the `H1` case condition (`k ≥ 6` and non-conic). -/
def H2 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 3 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    ¬ (k ≤ 5 ∨ ∃ (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (e : Equiv.Perm (Fin k)) (t : Fin k → ℝ),
      StrictMono t ∧ ∀ i : Fin k,
        ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • WithLp.toLp 2 ![1, t i, (t i) ^ 2]) →
    ∃ c : EuclideanSpace ℝ (Fin 3) → Fin 3, ∀ p q, IsVertex n p → IsVertex n q →
      IsArc n p q → c p ≠ c q

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_colourability_of_arrangements_of_great_circles.main := by
  intro h1 h2 k n hk hli
  by_cases hcase :
      k ≤ 5 ∨ ∃ (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        (e : Equiv.Perm (Fin k)) (t : Fin k → ℝ),
        StrictMono t ∧ ∀ i : Fin k,
          ∃ α : ℝ, α ≠ 0 ∧ L (n (e i)) = α • WithLp.toLp 2 ![1, t i, (t i) ^ 2]
  · exact h1 k n hk hli hcase
  · exact h2 k n hk hli hcase

end OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1
