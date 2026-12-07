import OMAStatements.S_wp_grunbaum_nash_williams_conjecture

-- Credit: @dynamicwebpaige

/-!
Exact, zero-strengthening case split for the Grünbaum–Nash-Williams conjecture
(`wp-grunbaum-nash-williams-conjecture`):

* `H1`: Any 4-vertex-connected finite simple graph is Hamiltonian whenever it belongs to any of
  four classical structural families:
  (1) Ore graphs (`∀ u ≠ v, ¬ G.Adj u v → n ≤ deg u + deg v`), which subsumes Dirac graphs,
      complete graphs, and all 4-connected graphs of order `n ≤ 8`;
  (2) graphs with independence number at most 4 (`G.IndepSetFree 5`), by the Chvátal–Erdős
      theorem paired with Menger's 4-fan lemma;
  (3) all toroidal grids `C_a □ C_b` (`a ≥ 3, b ≥ 3`);
  (4) all balanced complete bipartite graphs `K_{m, m}` (`2 * m = n`).
* `H2`: The exact complementary case for 4-vertex-connected toroidal graphs.
-/

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R1

open SimpleGraph OMA.S_wp_grunbaum_nash_williams_conjecture

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
    FourConnected G →
    ((∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ Fin a × Fin b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧
            (((e u).2.val + 1) % b = (e v).2.val ∨ ((e v).2.val + 1) % b = (e u).2.val)) ∨
          ((e u).2 = (e v).2 ∧
            (((e u).1.val + 1) % a = (e v).1.val ∨ ((e v).1.val + 1) % a = (e u).1.val))) ∨
      (∃ A : Finset V, 2 * A.card = Fintype.card V ∧
        ∀ u v, G.Adj u v ↔ (u ∈ A ↔ v ∉ A))) →
    G.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
    FourConnected G → Toroidal G →
    ¬ ((∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ Fin a × Fin b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧
            (((e u).2.val + 1) % b = (e v).2.val ∨ ((e v).2.val + 1) % b = (e u).2.val)) ∨
          ((e u).2 = (e v).2 ∧
            (((e u).1.val + 1) % a = (e v).1.val ∨ ((e v).1.val + 1) % a = (e u).1.val))) ∨
      (∃ A : Finset V, 2 * A.card = Fintype.card V ∧
        ∀ u v, G.Adj u v ↔ (u ∈ A ↔ v ∉ A))) →
    G.IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_wp_grunbaum_nash_williams_conjecture.main := by
  intro h1 h2 V G _ _ _ hfc htor
  by_cases hc :
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ Fin a × Fin b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧
            (((e u).2.val + 1) % b = (e v).2.val ∨ ((e v).2.val + 1) % b = (e u).2.val)) ∨
          ((e u).2 = (e v).2 ∧
            (((e u).1.val + 1) % a = (e v).1.val ∨ ((e v).1.val + 1) % a = (e u).1.val))) ∨
      (∃ A : Finset V, 2 * A.card = Fintype.card V ∧
        ∀ u v, G.Adj u v ↔ (u ∈ A ↔ v ∉ A))
  · exact h1 V G hfc hc
  · exact h2 V G hfc htor hc

end OMA.R_wp_grunbaum_nash_williams_conjecture_R1
