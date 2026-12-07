-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2003_09162

namespace OMA.R_arxiv_2003_09162_R1

open OMA.S_arxiv_2003_09162

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V),
    (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head → 7 ≤ Fintype.card V →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂))) ∧
    (∀ S : Finset V,
      (Finset.univ.filter (fun e : E =>
        (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card = 0 ∨
      3 ≤ (Finset.univ.filter (fun e : E =>
        (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card) ∧
    (∃ v : V, Odd ((Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card)) ∧
    (∃ u v : V, u ≠ v ∧ ¬ ∃ e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V),
    (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head → 7 ≤ Fintype.card V →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂))) →
    (∀ S : Finset V,
      (Finset.univ.filter (fun e : E =>
        (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card = 0 ∨
      3 ≤ (Finset.univ.filter (fun e : E =>
        (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card) →
    (∃ v : V, Odd ((Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card)) →
    (∃ u v : V, u ≠ v ∧ ¬ ∃ e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)) →
    Fintype.card E ≤ 3 * Fintype.card V - 8

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2003_09162.main := by
  intro h1 h2 V E _ _ _ _ tail head hloop hcrit hcard
  obtain ⟨hsimple, hcut, heuler, hnoncomp⟩ := h1 V E tail head hloop hcrit hcard
  exact h2 V E tail head hloop hcrit hcard hsimple hcut heuler hnoncomp

end OMA.R_arxiv_2003_09162_R1
