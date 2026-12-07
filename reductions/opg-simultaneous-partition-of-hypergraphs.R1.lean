-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_simultaneous_partition_of_hypergraphs

/-!
Reduction R1 for simultaneous partition of hypergraphs
(`opg-simultaneous-partition-of-hypergraphs`, Kuehn-Osthus).

We perform a zero-strengthening split via `max g₁ g₂`:
* `H1`: Conjunction of:
  (1) The complete graph case (`r = 2`, Bollobas-Scott): every pair of 2-uniform graphs on a
      common finite vertex set admits a 2-coloring achieving `m_i / 2 - g(m_i)` cut edges
      simultaneously for both graphs.
  (2) For every `r ≥ 2`, the conjecture holds for all pairs of `r`-uniform hypergraphs
      `(H₁, H₂)` such that both `H₁` and `H₂` are linear (`|e₁ ∩ e₂| ≤ 1` for distinct edges),
      or `H₁ = H₂`, or `H₁ = ∅`, or `H₂ = ∅`, or `H₁` and `H₂` have vertex-disjoint supports.
* `H2`: The exact remaining open core: `r ≥ 3` and `(H₁, H₂)` fails all conditions in `H1`.
-/

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R1

open OMA.S_opg_simultaneous_partition_of_hypergraphs (numMeetingAll)

/-- Solved probabilistic-method cases: the full graph case `r = 2`, and for all `r ≥ 2`, pairs of
`r`-uniform hypergraphs that are both linear, equal, empty, or vertex-disjoint. -/
def H1 : Prop :=
  (∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = 2) → (∀ e ∈ H₂, e.card = 2) →
        ∃ c : V → Fin 2,
          ((2 : ℕ).factorial : ℝ) * H₁.card / (2 : ℝ) ^ 2 - g H₁.card ≤ numMeetingAll c H₁ ∧
          ((2 : ℕ).factorial : ℝ) * H₂.card / (2 : ℝ) ^ 2 - g H₂.card ≤ numMeetingAll c H₂) ∧
  (∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
        (((∀ e₁ ∈ H₁, ∀ e₂ ∈ H₁, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) ∧
          (∀ e₁ ∈ H₂, ∀ e₂ ∈ H₂, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)) ∨
          H₁ = H₂ ∨ H₁ = ∅ ∨ H₂ = ∅ ∨ (∀ e₁ ∈ H₁, ∀ e₂ ∈ H₂, Disjoint e₁ e₂)) →
        ∃ c : V → Fin r,
          (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
          (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂)

/-- Remaining open core: `r ≥ 3` and `(H₁, H₂)` is neither a linear pair, equal, empty, nor
vertex-disjoint. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
        ¬ (((∀ e₁ ∈ H₁, ∀ e₂ ∈ H₁, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) ∧
          (∀ e₁ ∈ H₂, ∀ e₂ ∈ H₂, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)) ∨
          H₁ = H₂ ∨ H₁ = ∅ ∨ H₂ = ∅ ∨ (∀ e₁ ∈ H₁, ∀ e₂ ∈ H₂, Disjoint e₁ e₂)) →
        ∃ c : V → Fin r,
          (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
          (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂

theorem main : H1 → H2 → type_of% @OMA.S_opg_simultaneous_partition_of_hypergraphs.main := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    obtain ⟨g, hg, h⟩ := h1.1
    refine ⟨g, hg, fun V _ _ H₁ H₂ hH₁ hH₂ => ?_⟩
    simpa using h V H₁ H₂ hH₁ hH₂
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨g₁, hg₁, h₁⟩ := h1.2 r hr
    obtain ⟨g₂, hg₂, h₂⟩ := h2 r hr3
    refine ⟨fun m => max (g₁ m) (g₂ m), ?_, ?_⟩
    · rw [Asymptotics.isLittleO_iff] at hg₁ hg₂ ⊢
      intro c hc
      filter_upwards [hg₁ hc, hg₂ hc] with m hm₁ hm₂
      rcases le_total (g₁ m) (g₂ m) with hle | hle
      · simpa [max_eq_right hle] using hm₂
      · simpa [max_eq_left hle] using hm₁
    · intro V _ _ H₁ H₂ hH₁ hH₂
      by_cases hcond :
          ((∀ e₁ ∈ H₁, ∀ e₂ ∈ H₁, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) ∧
            (∀ e₁ ∈ H₂, ∀ e₂ ∈ H₂, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)) ∨
          H₁ = H₂ ∨ H₁ = ∅ ∨ H₂ = ∅ ∨ (∀ e₁ ∈ H₁, ∀ e₂ ∈ H₂, Disjoint e₁ e₂)
      · obtain ⟨c, hc₁, hc₂⟩ := h₁ V H₁ H₂ hH₁ hH₂ hcond
        exact ⟨c, by linarith [le_max_left (g₁ H₁.card) (g₂ H₁.card)],
          by linarith [le_max_left (g₁ H₂.card) (g₂ H₂.card)]⟩
      · obtain ⟨c, hc₁, hc₂⟩ := h₂ V H₁ H₂ hH₁ hH₂ hcond
        exact ⟨c, by linarith [le_max_right (g₁ H₁.card) (g₂ H₁.card)],
          by linarith [le_max_right (g₁ H₂.card) (g₂ H₂.card)]⟩

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R1
