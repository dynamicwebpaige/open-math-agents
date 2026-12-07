import OMAStatements.S_wp_conference_graph

-- Credit: @dynamicwebpaige

/-!
Exact, zero-strengthening case split for the existence of conference graphs (`wp-conference-graph`):

* `H1`: Existence of a conference graph `IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)`
  whenever `v` belongs to either of two infinite algebraic families:
  (1) all prime powers `IsPrimePow v` with `v ≡ 1 (mod 4)` (Paley graphs);
  (2) composite square orders `v = (2 ^ r - 1) ^ 2` (`r ≥ 2`) and
      `v = (2 ^ r * (q + 1) - 1) ^ 2` (`q` a prime power with `q ≡ 3 (mod 4)`),
      arising from skew-Hadamard doubling and the Goethals-Seidel / Turyn Kronecker construction.
* `H2`: Existence of a conference graph in the exact complementary case.
-/

namespace OMA.R_wp_conference_graph_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    (IsPrimePow v ∨
      ∃ r : ℕ, (2 ≤ r ∧ v = (2 ^ r - 1) ^ 2) ∨
        ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ v = (2 ^ r * (q + 1) - 1) ^ 2) →
    ∃ G : SimpleGraph (Fin v), G.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)

def H2 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ (IsPrimePow v ∨
      ∃ r : ℕ, (2 ≤ r ∧ v = (2 ^ r - 1) ^ 2) ∨
        ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ v = (2 ^ r * (q + 1) - 1) ^ 2) →
    ∃ G : SimpleGraph (Fin v), G.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)

theorem main : H1 → H2 → type_of% @OMA.S_wp_conference_graph.main := by
  intro h1 h2 v hv hmod hsq
  by_cases hc :
      IsPrimePow v ∨
        ∃ r : ℕ, (2 ≤ r ∧ v = (2 ^ r - 1) ^ 2) ∨
          ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ v = (2 ^ r * (q + 1) - 1) ^ 2
  · exact h1 v hv hmod hsq hc
  · exact h2 v hv hmod hsq hc

end OMA.R_wp_conference_graph_R1
