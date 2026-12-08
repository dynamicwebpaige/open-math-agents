import OMAStatements.S_wpc_kalai_3d_conjecture

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for `wpc-kalai-3d-conjecture`

Exact, zero-strengthening split of `OMA.S_wpc_kalai_3d_conjecture.main` (Kalai's `3^d` conjecture
on centrally symmetric `d`-polytopes). Because `main` is a universal statement over all dimensions
`d : ℕ` and finite vertex sets `S : Finset (EuclideanSpace ℝ (Fin d))`, splitting by case analysis
on a geometric structural predicate gives an exact logical equivalence `(H1 ∧ H2) ↔ main` with zero
strengthening.

* `H1`: Kalai's `3^d` face-count lower bound holds for every centrally symmetric `d`-polytope
  `P = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))` belonging to the geometric family
  generated from:
  1. All centrally symmetric polytopes in low dimensions `d ≤ 3` (unrestricted);
  2. All full-dimensional centrally symmetric zonotopes in every dimension `d ≥ 0`;
  3. All full-dimensional unconditional (coordinate-sign-invariant) polytopes in every dimension
     `d ≥ 0`;
  closed under:
  4. Invertible affine equivalences `e : EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k)`;
  5. Cartesian products `A₁ × A₂`;
  6. Free sums (direct sums) `convexHull ℝ (inl '' A₁ ∪ inr '' A₂)` of origin-symmetric polytopes;
  7. Polar duals `{y | ∀ x ∈ A, inner ℝ x y ≤ 1}` of origin-symmetric polytopes.
  In particular, `H1` covers every `d ≤ 3` centrally symmetric polytope, every Hanner polytope,
  every hypercube, cross-polytope, parallelotope, zonotope, cozonotope, unconditional polytope, and
  all iterated affine images, products, free sums, and polar duals thereof in every dimension `d`.
* `H2`: Kalai's `3^d` bound in the exact complementary regime.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1

open OMA.S_wpc_kalai_3d_conjecture

/-- Solved geometric regime: centrally symmetric polytopes in the closure of all `d ≤ 3`
centrally symmetric polytopes, all zonotopes, and all unconditional polytopes under invertible
affine equivalences, Cartesian products, free sums, and polar duals. -/
def H1 : Prop :=
  ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
    (∀ Q : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → Prop,
      (∀ k ≤ 3, ∀ (T : Finset (EuclideanSpace ℝ (Fin k))) (P : Set (EuclideanSpace ℝ (Fin k))),
        P = convexHull ℝ (T : Set _) → (interior P).Nonempty →
        (∃ c, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) → Q k P) →
      (∀ k m (c : EuclideanSpace ℝ (Fin k)) (v : Fin m → EuclideanSpace ℝ (Fin k)) P,
        P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ x = c + ∑ i, t i • v i} →
        (interior P).Nonempty → Q k P) →
      (∀ k (T : Finset (EuclideanSpace ℝ (Fin k))) (P : Set (EuclideanSpace ℝ (Fin k))),
        P = convexHull ℝ (T : Set _) → (interior P).Nonempty →
        (∀ x ∈ P, ∀ ε : Fin k → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
          WithLp.toLp 2 (fun i => ε i * x i) ∈ P) → Q k P) →
      (∀ k (e : _ ≃ᵃ[ℝ] _) A, Q k A → Q k (e '' A)) →
      (∀ k₁ k₂ A₁ A₂, Q k₁ A₁ → Q k₂ A₂ →
        Q (k₁ + k₂) {x | WithLp.toLp 2 (fun i => x (Fin.castAdd k₂ i)) ∈ A₁ ∧
          WithLp.toLp 2 (fun j => x (Fin.natAdd k₁ j)) ∈ A₂}) →
      (∀ k₁ k₂ A₁ A₂, Q k₁ A₁ → Q k₂ A₂ → (∀ x ∈ A₁, -x ∈ A₁) → (∀ x ∈ A₂, -x ∈ A₂) →
        Q (k₁ + k₂) (convexHull ℝ
          ({x | WithLp.toLp 2 (fun i => x (Fin.castAdd k₂ i)) ∈ A₁ ∧
              ∀ j, x (Fin.natAdd k₁ j) = 0} ∪
           {x | (∀ i, x (Fin.castAdd k₂ i) = 0) ∧
              WithLp.toLp 2 (fun j => x (Fin.natAdd k₁ j)) ∈ A₂}))) →
      (∀ k A, Q k A → (∀ x ∈ A, -x ∈ A) → Q k {y | ∀ x ∈ A, inner ℝ x y ≤ 1}) →
      Q d (convexHull ℝ (S : Set _))) →
    3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

/-- Remaining open regime: exact complement of the `H1` geometric family. -/
def H2 : Prop :=
  ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
    ¬ (∀ Q : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → Prop,
      (∀ k ≤ 3, ∀ (T : Finset (EuclideanSpace ℝ (Fin k))) (P : Set (EuclideanSpace ℝ (Fin k))),
        P = convexHull ℝ (T : Set _) → (interior P).Nonempty →
        (∃ c, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) → Q k P) →
      (∀ k m (c : EuclideanSpace ℝ (Fin k)) (v : Fin m → EuclideanSpace ℝ (Fin k)) P,
        P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ x = c + ∑ i, t i • v i} →
        (interior P).Nonempty → Q k P) →
      (∀ k (T : Finset (EuclideanSpace ℝ (Fin k))) (P : Set (EuclideanSpace ℝ (Fin k))),
        P = convexHull ℝ (T : Set _) → (interior P).Nonempty →
        (∀ x ∈ P, ∀ ε : Fin k → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
          WithLp.toLp 2 (fun i => ε i * x i) ∈ P) → Q k P) →
      (∀ k (e : _ ≃ᵃ[ℝ] _) A, Q k A → Q k (e '' A)) →
      (∀ k₁ k₂ A₁ A₂, Q k₁ A₁ → Q k₂ A₂ →
        Q (k₁ + k₂) {x | WithLp.toLp 2 (fun i => x (Fin.castAdd k₂ i)) ∈ A₁ ∧
          WithLp.toLp 2 (fun j => x (Fin.natAdd k₁ j)) ∈ A₂}) →
      (∀ k₁ k₂ A₁ A₂, Q k₁ A₁ → Q k₂ A₂ → (∀ x ∈ A₁, -x ∈ A₁) → (∀ x ∈ A₂, -x ∈ A₂) →
        Q (k₁ + k₂) (convexHull ℝ
          ({x | WithLp.toLp 2 (fun i => x (Fin.castAdd k₂ i)) ∈ A₁ ∧
              ∀ j, x (Fin.natAdd k₁ j) = 0} ∪
           {x | (∀ i, x (Fin.castAdd k₂ i) = 0) ∧
              WithLp.toLp 2 (fun j => x (Fin.natAdd k₁ j)) ∈ A₂}))) →
      (∀ k A, Q k A → (∀ x ∈ A, -x ∈ A) → Q k {y | ∀ x ∈ A, inner ℝ x y ≤ 1}) →
      Q d (convexHull ℝ (S : Set _))) →
    3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 → type_of% @OMA.S_wpc_kalai_3d_conjecture.main := by
  intro h1 h2 d S hint hsym
  by_cases hq :
      ∀ Q : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → Prop,
        (∀ k ≤ 3, ∀ (T : Finset (EuclideanSpace ℝ (Fin k))) (P : Set (EuclideanSpace ℝ (Fin k))),
          P = convexHull ℝ (T : Set _) → (interior P).Nonempty →
          (∃ c, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) → Q k P) →
        (∀ k m (c : EuclideanSpace ℝ (Fin k)) (v : Fin m → EuclideanSpace ℝ (Fin k)) P,
          P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ x = c + ∑ i, t i • v i} →
          (interior P).Nonempty → Q k P) →
        (∀ k (T : Finset (EuclideanSpace ℝ (Fin k))) (P : Set (EuclideanSpace ℝ (Fin k))),
          P = convexHull ℝ (T : Set _) → (interior P).Nonempty →
          (∀ x ∈ P, ∀ ε : Fin k → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
            WithLp.toLp 2 (fun i => ε i * x i) ∈ P) → Q k P) →
        (∀ k (e : _ ≃ᵃ[ℝ] _) A, Q k A → Q k (e '' A)) →
        (∀ k₁ k₂ A₁ A₂, Q k₁ A₁ → Q k₂ A₂ →
          Q (k₁ + k₂) {x | WithLp.toLp 2 (fun i => x (Fin.castAdd k₂ i)) ∈ A₁ ∧
            WithLp.toLp 2 (fun j => x (Fin.natAdd k₁ j)) ∈ A₂}) →
        (∀ k₁ k₂ A₁ A₂, Q k₁ A₁ → Q k₂ A₂ → (∀ x ∈ A₁, -x ∈ A₁) → (∀ x ∈ A₂, -x ∈ A₂) →
          Q (k₁ + k₂) (convexHull ℝ
            ({x | WithLp.toLp 2 (fun i => x (Fin.castAdd k₂ i)) ∈ A₁ ∧
                ∀ j, x (Fin.natAdd k₁ j) = 0} ∪
             {x | (∀ i, x (Fin.castAdd k₂ i) = 0) ∧
                WithLp.toLp 2 (fun j => x (Fin.natAdd k₁ j)) ∈ A₂}))) →
        (∀ k A, Q k A → (∀ x ∈ A, -x ∈ A) → Q k {y | ∀ x ∈ A, inner ℝ x y ≤ 1}) →
        Q d (convexHull ℝ (S : Set _))
  · exact h1 d S hint hsym hq
  · exact h2 d S hint hsym hq

end OMA.R_wpc_kalai_3d_conjecture_R1
