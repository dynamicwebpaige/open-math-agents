-- Credit: @dynamicwebpaige

import OMAStatements.S_wp_woodall_s_conjecture

namespace OMA.R_wp_woodall_s_conjecture_R1

open OMA.S_wp_woodall_s_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    (k ≤ 2 ∨
      (∀ S : Finset V, ¬ IsDicutSet E S) ∨
      (∃ A : Finset V, E = A ×ˢ Aᶜ) ∨
      (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ a : V × V, a ∈ E ↔ (e.symm a.1).val < (e.symm a.2).val)) →
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ¬ (k ≤ 2 ∨
      (∀ S : Finset V, ¬ IsDicutSet E S) ∨
      (∃ A : Finset V, E = A ×ˢ Aᶜ) ∨
      (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ a : V × V, a ∈ E ↔ (e.symm a.1).val < (e.symm a.2).val)) →
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j)

theorem main : H1 → H2 → type_of% @OMA.S_wp_woodall_s_conjecture.main := by
  intro h1 h2 V _ _ E k hcut
  by_cases hc : k ≤ 2 ∨
      (∀ S : Finset V, ¬ IsDicutSet E S) ∨
      (∃ A : Finset V, E = A ×ˢ Aᶜ) ∨
      (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ a : V × V, a ∈ E ↔ (e.symm a.1).val < (e.symm a.2).val)
  · exact h1 V E k hcut hc
  · exact h2 V E k hcut hc

end OMA.R_wp_woodall_s_conjecture_R1
