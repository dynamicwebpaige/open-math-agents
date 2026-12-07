-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_star_chromatic_index_of_cubic_graphs

/-!
Reduction R1 for the star chromatic index of subcubic multigraphs
(`opg-star-chromatic-index-of-cubic-graphs`).

We perform an exact, zero-strengthening case split on `(n, m, G)` into two subgoals:
* `H1`: A 6-star-edge-coloring exists whenever `(n, m, G)` satisfies at least one of five
  structural conditions:
  (1) small edge count: `G.edgeSet.ncard ≤ 6`;
  (2) maximum degree at most 2: `∀ v, (G.incidenceSet v).ncard ≤ 2`;
  (3) at most one cubic vertex: `({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1`;
  (4) subcubic multiforest (no simple cycle of length at least 3, allowing parallel edges);
  (5) distance-2 line graph maximum degree at most 5 (`Δ(L(G)²) ≤ 5`).
* `H2`: The conjecture holds in the exact complementary case.
-/

namespace OMA.R_opg_star_chromatic_index_of_cubic_graphs_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.Loopless →
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    (G.edgeSet.ncard ≤ 6 ∨
      (∀ v, (G.incidenceSet v).ncard ≤ 2) ∨
      ({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1 ∨
      (∀ (k : ℕ) (v : Fin (k + 3) → Fin n) (e : Fin (k + 3) → G.edgeSet),
        Function.Injective v → ¬ ∀ i : Fin (k + 3), G.IsLink (e i).val (v i) (v (i + 1))) ∨
      (∀ e : G.edgeSet, ({f : G.edgeSet | f ≠ e ∧
        ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
          ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
            (∃ w, G.Inc g.val w ∧ G.Inc f.val w))}).ncard ≤ 5)) →
    ∃ col : G.edgeSet → Fin 6,
      OMA.S_opg_star_chromatic_index_of_cubic_graphs.IsStarEdgeColoring G col

def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.Loopless →
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    ¬ (G.edgeSet.ncard ≤ 6 ∨
      (∀ v, (G.incidenceSet v).ncard ≤ 2) ∨
      ({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1 ∨
      (∀ (k : ℕ) (v : Fin (k + 3) → Fin n) (e : Fin (k + 3) → G.edgeSet),
        Function.Injective v → ¬ ∀ i : Fin (k + 3), G.IsLink (e i).val (v i) (v (i + 1))) ∨
      (∀ e : G.edgeSet, ({f : G.edgeSet | f ≠ e ∧
        ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
          ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
            (∃ w, G.Inc g.val w ∧ G.Inc f.val w))}).ncard ≤ 5)) →
    ∃ col : G.edgeSet → Fin 6,
      OMA.S_opg_star_chromatic_index_of_cubic_graphs.IsStarEdgeColoring G col

theorem main : H1 → H2 → type_of% @OMA.S_opg_star_chromatic_index_of_cubic_graphs.main := by
  intro h1 h2 n m G hloop hdeg
  by_cases hc :
      G.edgeSet.ncard ≤ 6 ∨
      (∀ v, (G.incidenceSet v).ncard ≤ 2) ∨
      ({v : Fin n | (G.incidenceSet v).ncard = 3}).ncard ≤ 1 ∨
      (∀ (k : ℕ) (v : Fin (k + 3) → Fin n) (e : Fin (k + 3) → G.edgeSet),
        Function.Injective v → ¬ ∀ i : Fin (k + 3), G.IsLink (e i).val (v i) (v (i + 1))) ∨
      (∀ e : G.edgeSet, ({f : G.edgeSet | f ≠ e ∧
        ((∃ v, G.Inc e.val v ∧ G.Inc f.val v) ∨
          ∃ g : G.edgeSet, (∃ u, G.Inc e.val u ∧ G.Inc g.val u) ∧
            (∃ w, G.Inc g.val w ∧ G.Inc f.val w))}).ncard ≤ 5)
  · exact h1 n m G hloop hdeg hc
  · exact h2 n m G hloop hdeg hc

end OMA.R_opg_star_chromatic_index_of_cubic_graphs_R1
