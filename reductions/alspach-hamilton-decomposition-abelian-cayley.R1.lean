-- Credit: @dynamicwebpaige

import OMAStatements.S_alspach_hamilton_decomposition_abelian_cayley

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley

def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    1 ≤ k → (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
      (cayley S).Connected →
      (k = 1 ∨ (∀ s ∈ S, s ≠ -s ∧ AddSubgroup.zmultiples s = ⊤) ∨ S = Finset.univ.erase 0) →
        ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
          (∀ i, (c i).IsHamiltonianCycle) ∧
          (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
          (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    1 ≤ k → (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
      (cayley S).Connected →
      2 ≤ k → (∃ s ∈ S, s = -s ∨ AddSubgroup.zmultiples s ≠ ⊤) → S ≠ Finset.univ.erase 0 →
        ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
          (∀ i, (c i).IsHamiltonianCycle) ∧
          (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
          (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 → type_of% @OMA.S_alspach_hamilton_decomposition_abelian_cayley.main := by
  intro h1 h2 A _ _ _ S k hk h0 hneg hcard hconn
  by_cases hk1 : k = 1
  · exact h1 A S k hk h0 hneg hcard hconn (Or.inl hk1)
  · by_cases hgen : ∀ s ∈ S, s ≠ -s ∧ AddSubgroup.zmultiples s = ⊤
    · exact h1 A S k hk h0 hneg hcard hconn (Or.inr (Or.inl hgen))
    · by_cases hfull : S = Finset.univ.erase 0
      · exact h1 A S k hk h0 hneg hcard hconn (Or.inr (Or.inr hfull))
      · have hk2 : 2 ≤ k := by omega
        have hex : ∃ s ∈ S, s = -s ∨ AddSubgroup.zmultiples s ≠ ⊤ := by
          by_contra hno
          apply hgen
          intro s hs
          constructor
          · intro heq
            exact hno ⟨s, hs, Or.inl heq⟩
          · by_contra hne
            exact hno ⟨s, hs, Or.inr hne⟩
        exact h2 A S k hk h0 hneg hcard hconn hk2 hex hfull

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1
