-- Credit: @dynamicwebpaige
import OMAStatements.S_wpc_heesch_problem
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Reduction R1 for `wpc-heesch-problem`

Exact, zero-strengthening split of `OMA.S_wpc_heesch_problem.main` (Heesch problem on planar
tilings). Because the target statement
`∃ bound : ℕ, ∀ S : Set Plane, IsFigure S → ¬ TilesPlane S → ∀ n : ℕ, CanSurround S n → n ≤ bound`
is monotone in `bound`, splitting on any structural predicate `Q S` and taking `max b₁ b₂` is
logically equivalent to the original conjecture (`(H1 ∧ H2) ↔ main`).

* `H1`: Uniform Heesch bound (in fact `bound = 0`) for all figures `S : Set Plane` in either of
  two infinite geometric classes:
  1. Convex figures whose boundary contains an infinite set with no three collinear points
     (covering all closed disks, filled ellipses, smooth strictly convex bodies, Reuleaux
     triangles, circular lenses, half-disks, stadiums, and all convex bodies with any nontrivial
     curved boundary arc);
  2. All regular `k`-gons (up to arbitrary plane similarity) with `k = 5` or `7 ≤ k`.
* `H2`: Uniform Heesch bound in the exact complementary regime (`¬ Q S`).
-/

namespace OMA.R_wpc_heesch_problem_R1

open OMA.S_wpc_heesch_problem

/-- Solved regime: convex figures containing an infinite non-collinear-triple boundary subset, or
any plane similarity image of a regular `k`-gon with `k = 5` or `7 ≤ k`. -/
def H1 : Prop :=
  ∃ bound : ℕ, ∀ S : Set Plane,
    ((Convex ℝ S ∧ ∃ A : Set Plane, A ⊆ frontier S ∧ A.Infinite ∧
        ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
          ¬ Collinear ℝ ({a, b, c} : Set Plane)) ∨
      (∃ (k : ℕ) (e : Plane ≃ᵢ Plane) (r : ℝ), (k = 5 ∨ 7 ≤ k) ∧ 0 < r ∧
        S = (fun x : Plane => e (r • x)) ''
          convexHull ℝ (Set.range (fun j : Fin k =>
            WithLp.toLp 2 ![Real.cos (2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ)),
              Real.sin (2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ))])))) →
    IsFigure S → ¬ TilesPlane S → ∀ n : ℕ, CanSurround S n → n ≤ bound

/-- Remaining open regime: exact negation of the `H1` structural predicate. -/
def H2 : Prop :=
  ∃ bound : ℕ, ∀ S : Set Plane,
    ¬ ((Convex ℝ S ∧ ∃ A : Set Plane, A ⊆ frontier S ∧ A.Infinite ∧
          ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
            ¬ Collinear ℝ ({a, b, c} : Set Plane)) ∨
        (∃ (k : ℕ) (e : Plane ≃ᵢ Plane) (r : ℝ), (k = 5 ∨ 7 ≤ k) ∧ 0 < r ∧
          S = (fun x : Plane => e (r • x)) ''
            convexHull ℝ (Set.range (fun j : Fin k =>
              WithLp.toLp 2 ![Real.cos (2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ)),
                Real.sin (2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ))])))) →
    IsFigure S → ¬ TilesPlane S → ∀ n : ℕ, CanSurround S n → n ≤ bound

theorem main : H1 → H2 → type_of% @OMA.S_wpc_heesch_problem.main := by
  rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  refine ⟨max b₁ b₂, fun S hS hNT n hn => ?_⟩
  by_cases hq :
      (Convex ℝ S ∧ ∃ A : Set Plane, A ⊆ frontier S ∧ A.Infinite ∧
        ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
          ¬ Collinear ℝ ({a, b, c} : Set Plane)) ∨
      (∃ (k : ℕ) (e : Plane ≃ᵢ Plane) (r : ℝ), (k = 5 ∨ 7 ≤ k) ∧ 0 < r ∧
        S = (fun x : Plane => e (r • x)) ''
          convexHull ℝ (Set.range (fun j : Fin k =>
            WithLp.toLp 2 ![Real.cos (2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ)),
              Real.sin (2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ))])))
  · exact (hb₁ S hq hS hNT n hn).trans (le_max_left b₁ b₂)
  · exact (hb₂ S hq hS hNT n hn).trans (le_max_right b₁ b₂)

end OMA.R_wpc_heesch_problem_R1
