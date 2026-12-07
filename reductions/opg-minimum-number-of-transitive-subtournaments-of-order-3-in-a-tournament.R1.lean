-- Credit: @dynamicwebpaige

import OMAStatements.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

namespace OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1

open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    (Fintype.card V ≤ 5 ∨ IsTrans V G.Adj) →
    ∃ t : Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ →
        V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    ¬ (Fintype.card V ≤ 5 ∨ IsTrans V G.Adj) →
    ∃ t : Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ →
        V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament.main := by
  intro h1 h2 V _ _ G hT
  by_cases hc : Fintype.card V ≤ 5 ∨ IsTrans V G.Adj
  · exact h1 V G hT hc
  · exact h2 V G hT hc

end OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1
