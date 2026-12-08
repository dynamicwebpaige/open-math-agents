-- Credit: @dynamicwebpaige

import OMAStatements.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs

namespace OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (Fintype.card V * (Fintype.card V - 1) < ∑ v : V, G.degree v * (G.degree v - 1) ∨
      (∃ A : Finset V, (∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
        A.card * (A.card - 1) < ∑ b ∈ Aᶜ, G.degree b * (G.degree b - 1)) ∨
      (∀ (v : V) (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
        ∃ u w : V, u ∈ c.support ∧ w ∈ c.support ∧ G.Adj u w ∧ s(u, w) ∉ c.edges) ∨
      (∃ inst : AddCommGroup V, let _ := inst; ∃ S : Finset V,
        (∀ x ∈ S, -x ∈ S) ∧ 0 ∉ S ∧ ∀ u v : V, G.Adj u v ↔ v - u ∈ S) ∨
      (∃ (W : Type) (iF : Fintype W) (iD : DecidableEq W) (H : SimpleGraph W)
        (iR : DecidableRel H.Adj), let _ := iF; let _ := iD; let _ := iR;
        ((∀ w : W, 3 ≤ H.degree w) ∨ (∃ w : W, 4 ≤ H.degree w)) ∧
        ∃ e : V ≃ H.edgeSet, ∀ u v : V,
          G.Adj u v ↔ u ≠ v ∧ ∃ w : W, w ∈ (e u : Sym2 W) ∧ w ∈ (e v : Sym2 W))) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    ¬ (Fintype.card V * (Fintype.card V - 1) < ∑ v : V, G.degree v * (G.degree v - 1) ∨
      (∃ A : Finset V, (∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
        A.card * (A.card - 1) < ∑ b ∈ Aᶜ, G.degree b * (G.degree b - 1)) ∨
      (∀ (v : V) (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
        ∃ u w : V, u ∈ c.support ∧ w ∈ c.support ∧ G.Adj u w ∧ s(u, w) ∉ c.edges) ∨
      (∃ inst : AddCommGroup V, let _ := inst; ∃ S : Finset V,
        (∀ x ∈ S, -x ∈ S) ∧ 0 ∉ S ∧ ∀ u v : V, G.Adj u v ↔ v - u ∈ S) ∨
      (∃ (W : Type) (iF : Fintype W) (iD : DecidableEq W) (H : SimpleGraph W)
        (iR : DecidableRel H.Adj), let _ := iF; let _ := iD; let _ := iR;
        ((∀ w : W, 3 ≤ H.degree w) ∨ (∃ w : W, 4 ≤ H.degree w)) ∧
        ∃ e : V ≃ H.edgeSet, ∀ u v : V,
          G.Adj u v ↔ u ≠ v ∧ ∃ w : W, w ∈ (e u : Sym2 W) ∧ w ∈ (e v : Sym2 W))) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs.main := by
  intro h1 h2 V _ G _ hdeg
  let _ : DecidableEq V := Classical.decEq V
  by_cases hc :
      Fintype.card V * (Fintype.card V - 1) < ∑ v : V, G.degree v * (G.degree v - 1) ∨
      (∃ A : Finset V, (∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
        A.card * (A.card - 1) < ∑ b ∈ Aᶜ, G.degree b * (G.degree b - 1)) ∨
      (∀ (v : V) (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
        ∃ u w : V, u ∈ c.support ∧ w ∈ c.support ∧ G.Adj u w ∧ s(u, w) ∉ c.edges) ∨
      (∃ inst : AddCommGroup V, let _ := inst; ∃ S : Finset V,
        (∀ x ∈ S, -x ∈ S) ∧ 0 ∉ S ∧ ∀ u v : V, G.Adj u v ↔ v - u ∈ S) ∨
      (∃ (W : Type) (iF : Fintype W) (iD : DecidableEq W) (H : SimpleGraph W)
        (iR : DecidableRel H.Adj), let _ := iF; let _ := iD; let _ := iR;
        ((∀ w : W, 3 ≤ H.degree w) ∨ (∃ w : W, 4 ≤ H.degree w)) ∧
        ∃ e : V ≃ H.edgeSet, ∀ u v : V,
          G.Adj u v ↔ u ≠ v ∧ ∃ w : W, w ∈ (e u : Sym2 W) ∧ w ∈ (e v : Sym2 W))
  · exact h1 V G hdeg hc
  · exact h2 V G hdeg hc

end OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R1
