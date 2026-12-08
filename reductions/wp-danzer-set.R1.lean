-- Credit: @dynamicwebpaige
import OMAStatements.S_wp_danzer_set

/-!
# Reduction R1 for `wp-danzer-set`

Exact, zero-strengthening split of `OMA.S_wp_danzer_set.main` (Danzer's bounded-density hitting
set problem for unit-volume convex bodies in `ℝ^d`, `d ≥ 2`). Because the union `S₁ ∪ S₂` of two
bounded-density hitting sets has bounded density with constant `C₁ + C₂` and hits every convex
body covered by either set, splitting on any geometric predicate `Good d K` yields an exact
logical equivalence `(H1 ∧ H2) ↔ main` with zero strengthening.

* `H1`: Existence of a bounded-density hitting set in every dimension `d ≥ 2` for all unit-volume
  compact convex bodies `K ⊆ ℝ^d` in any of three classical geometric regimes:
  1. Axis-aligned box containment (Bambah-Woods / Skriganov / Solomon-Weiss algebraic number-field
     lattice regime, arbitrary unbounded aspect ratio): `K` contains an axis-aligned box
     `∏ i, [a i, b i]` of volume at least `(1 / d)^d` (covering all unit-volume axis-aligned
     boxes, ellipsoids, and `L_p` balls of arbitrary aspect ratio);
  2. Uniformly bounded inradius: `K` contains a Euclidean ball of radius `1 / (2 d)`;
  3. Bounded diameter (arbitrary orientation): `Metric.diam K ≤ d ^ 2`.
* `H2`: Existence of a bounded-density hitting set in every dimension `d ≥ 2` for the exact
  complementary regime (`¬ Good d K`): long, thin, obliquely oriented unit-volume convex bodies.
-/

namespace OMA.R_wp_danzer_set_R1

open MeasureTheory

/-- Solved geometric regime: unit-volume convex bodies containing an axis-aligned box of volume at
least `(1 / d)^d`, containing a Euclidean ball of radius `1 / (2 d)`, or having diameter at most
`d ^ 2`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
      ((∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ (1 / (d : ℝ)) ^ d ≤ ∏ i, (b i - a i) ∧
          {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} ⊆ K) ∨
       (∃ x : EuclideanSpace ℝ (Fin d), Metric.ball x (1 / (2 * (d : ℝ))) ⊆ K) ∨
       Metric.diam K ≤ (d : ℝ) ^ 2) →
      (S ∩ K).Nonempty) ∧
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

/-- Complementary open regime: exact negation of the `H1` geometric predicate on `K`. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
      ¬ ((∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ (1 / (d : ℝ)) ^ d ≤ ∏ i, (b i - a i) ∧
            {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} ⊆ K) ∨
         (∃ x : EuclideanSpace ℝ (Fin d), Metric.ball x (1 / (2 * (d : ℝ))) ⊆ K) ∨
         Metric.diam K ≤ (d : ℝ) ^ 2) →
      (S ∩ K).Nonempty) ∧
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

theorem main : H1 → H2 → type_of% @OMA.S_wp_danzer_set.main := by
  intro h1 h2 d hd
  obtain ⟨S₁, hhit₁, C₁, hbd₁⟩ := h1 d hd
  obtain ⟨S₂, hhit₂, C₂, hbd₂⟩ := h2 d hd
  refine ⟨S₁ ∪ S₂, ?_, C₁ + C₂, ?_⟩
  · intro K hconv hcomp hvol
    by_cases hq :
        (∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ (1 / (d : ℝ)) ^ d ≤ ∏ i, (b i - a i) ∧
          {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} ⊆ K) ∨
        (∃ x : EuclideanSpace ℝ (Fin d), Metric.ball x (1 / (2 * (d : ℝ))) ⊆ K) ∨
        Metric.diam K ≤ (d : ℝ) ^ 2
    · obtain ⟨x, hx₁, hxK⟩ := hhit₁ K hconv hcomp hvol hq
      exact ⟨x, Or.inl hx₁, hxK⟩
    · obtain ⟨x, hx₂, hxK⟩ := hhit₂ K hconv hcomp hvol hq
      exact ⟨x, Or.inr hx₂, hxK⟩
  · intro r hr
    obtain ⟨hfin₁, hle₁⟩ := hbd₁ r hr
    obtain ⟨hfin₂, hle₂⟩ := hbd₂ r hr
    have hunion : (S₁ ∪ S₂) ∩ Metric.ball 0 r =
        (S₁ ∩ Metric.ball 0 r) ∪ (S₂ ∩ Metric.ball 0 r) :=
      Set.union_inter_distrib_right S₁ S₂ (Metric.ball 0 r)
    rw [hunion]
    refine ⟨hfin₁.union hfin₂, ?_⟩
    have hcard :
        (((S₁ ∩ Metric.ball 0 r) ∪ (S₂ ∩ Metric.ball 0 r)).ncard : ℝ) ≤
        ((S₁ ∩ Metric.ball 0 r).ncard : ℝ) + ((S₂ ∩ Metric.ball 0 r).ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le (S₁ ∩ Metric.ball 0 r) (S₂ ∩ Metric.ball 0 r)
    linarith

end OMA.R_wp_danzer_set_R1
