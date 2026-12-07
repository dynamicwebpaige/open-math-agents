-- Credit: @dynamicwebpaige

import OMAStatements.S_bondy_small_cycle_double_cover

namespace OMA.R_bondy_small_cycle_double_cover_R1

open OMA.S_bondy_small_cycle_double_cover

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
      (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
      (G = ⊤ ∨
        (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2) ∨
        (∃ c : Sym2 V → Fin 3,
          (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 3) ∧
            ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))) →
        ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
      (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
      G ≠ ⊤ →
      ¬ (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2) →
      ¬ (∃ c : Sym2 V → Fin 3,
          (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 3) ∧
            ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) →
        ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

theorem main : H1 → H2 → type_of% @OMA.S_bondy_small_cycle_double_cover.main := by
  intro h1 h2 V _ _ G hcard hbr
  by_cases htop : G = ⊤
  · exact h1 V G hcard hbr (Or.inl htop)
  · by_cases h2reg : ∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2
    · exact h1 V G hcard hbr (Or.inr (Or.inl h2reg))
    · by_cases h3col :
          ∃ c : Sym2 V → Fin 3,
            (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 3) ∧
              ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)
      · exact h1 V G hcard hbr (Or.inr (Or.inr h3col))
      · exact h2 V G hcard hbr htop h2reg h3col

end OMA.R_bondy_small_cycle_double_cover_R1
