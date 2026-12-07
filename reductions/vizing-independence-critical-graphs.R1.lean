-- Credit: @dynamicwebpaige

import OMAStatements.S_vizing_independence_critical_graphs

namespace OMA.R_vizing_independence_critical_graphs_R1

open OMA.S_vizing_independence_critical_graphs
open Classical

def H1 : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    ¬ G.IsBipartite ∧
      (∀ v : Fin n, 2 ≤ G.degree v) ∧
      (∀ u v : Fin n, G.Adj u v →
        max 2 (G.maxDegree - G.degree v + 1) ≤
          ((G.neighborFinset u).filter (fun w => G.degree w = G.maxDegree)).card)) ∧
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      (G.maxDegree ≤ 2 ∨
        G.maxDegree * (n - 1) < 2 * G.edgeFinset.card ∨
        (∀ x ∈ S, G.degree x = G.maxDegree)) →
      2 * S.card ≤ n)

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    ¬ G.IsBipartite →
    (∀ v : Fin n, 2 ≤ G.degree v) →
    (∀ u v : Fin n, G.Adj u v →
      max 2 (G.maxDegree - G.degree v + 1) ≤
        ((G.neighborFinset u).filter (fun w => G.degree w = G.maxDegree)).card) →
    3 ≤ G.maxDegree →
    2 * G.edgeFinset.card ≤ G.maxDegree * (n - 1) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      (∃ x ∈ S, G.degree x < G.maxDegree) →
      2 * S.card ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_vizing_independence_critical_graphs.main := by
  intro h1 h2 n G hcrit S hind
  obtain ⟨hnbip, hmindeg, hval⟩ := h1.1 n G hcrit
  by_cases hle2 : G.maxDegree ≤ 2
  · exact h1.2 n G hcrit S hind (Or.inl hle2)
  · by_cases hover : G.maxDegree * (n - 1) < 2 * G.edgeFinset.card
    · exact h1.2 n G hcrit S hind (Or.inr (Or.inl hover))
    · by_cases hall : ∀ x ∈ S, G.degree x = G.maxDegree
      · exact h1.2 n G hcrit S hind (Or.inr (Or.inr hall))
      · push Not at hall
        obtain ⟨x, hxS, hxne⟩ := hall
        have hxlt : G.degree x < G.maxDegree :=
          lt_of_le_of_ne (G.degree_le_maxDegree x) hxne
        exact h2 n G hcrit hnbip hmindeg hval (by omega) (by omega) S hind ⟨x, hxS, hxlt⟩

end OMA.R_vizing_independence_critical_graphs_R1
