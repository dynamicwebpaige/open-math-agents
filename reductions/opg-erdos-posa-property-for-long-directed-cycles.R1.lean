-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_erdos_posa_property_for_long_directed_cycles

/-!
# Reduction R1 for `opg-erdos-posa-property-for-long-directed-cycles`

Zero-strengthening exact case split (`by_cases` with witness `max t1 t2`) of
`OMA.S_opg_erdos_posa_property_for_long_directed_cycles.main` into two complementary regimes:

* `H1`: All instances `(ℓ, n, V, D)` satisfying at least one of four structural families:
  (1) `n ≤ 1`;
  (2) `D` is semicomplete (`∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u`, covering all tournaments
      and complete digraphs) for arbitrary `ℓ ≥ 2` and `n`;
  (3) `D` is symmetric (`∀ u v, D.Adj u v → D.Adj v u`) at `ℓ = 2` for arbitrary `n`;
  (4) `D` is symmetric (`∀ u v, D.Adj u v → D.Adj v u`) at `ℓ = 3` for arbitrary `n`
      (the classical 1965 Erdos-Posa theorem for all finite undirected graphs).
* `H2`: The exact complementary regime (negation of the four-family disjunction).
-/

namespace OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1

/-- Solved regime: `n ≤ 1`, all semicomplete digraphs for all `ℓ ≥ 2`, and all symmetric
(bidirected) digraphs at `ℓ = 2` and `ℓ = 3`. -/
def H1 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ n : ℕ, ∃ t : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
    (n ≤ 1 ∨
      (∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) ∨
      (ℓ = 2 ∧ ∀ u v : V, D.Adj u v → D.Adj v u) ∨
      (ℓ = 3 ∧ ∀ u v : V, D.Adj u v → D.Adj v u)) →
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧
          OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D c →
        ∃ i, c i ∈ T)

/-- Remaining open regime: exact negation of the `H1` case condition. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ n : ℕ, ∃ t : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
    ¬ (n ≤ 1 ∨
      (∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) ∨
      (ℓ = 2 ∧ ∀ u v : V, D.Adj u v → D.Adj v u) ∨
      (ℓ = 3 ∧ ∀ u v : V, D.Adj u v → D.Adj v u)) →
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧
          OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D c →
        ∃ i, c i ∈ T)

theorem main : H1 → H2 → type_of% @OMA.S_opg_erdos_posa_property_for_long_directed_cycles.main := by
  intro h1 h2 ℓ hℓ n
  obtain ⟨t1, ht1⟩ := h1 ℓ hℓ n
  obtain ⟨t2, ht2⟩ := h2 ℓ hℓ n
  refine ⟨max t1 t2, fun V _ D => ?_⟩
  by_cases hQ :
      n ≤ 1 ∨
      (∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) ∨
      (ℓ = 2 ∧ ∀ u v : V, D.Adj u v → D.Adj v u) ∨
      (ℓ = 3 ∧ ∀ u v : V, D.Adj u v → D.Adj v u)
  · rcases ht1 V D hQ with hpack | ⟨T, hT, hhit⟩
    · exact Or.inl hpack
    · exact Or.inr ⟨T, le_trans hT (le_max_left t1 t2), hhit⟩
  · rcases ht2 V D hQ with hpack | ⟨T, hT, hhit⟩
    · exact Or.inl hpack
    · exact Or.inr ⟨T, le_trans hT (le_max_right t1 t2), hhit⟩

end OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1
