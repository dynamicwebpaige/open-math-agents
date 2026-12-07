-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs

/-!
# Reduction R1 for `opg-arc-disjoint-strongly-connected-spanning-subdigraphs`

Exact, zero-strengthening case split (`by_cases` with witness `max k1 k2`) of the Bang-Jensen--Yeo
conjecture (`OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.main`) into two
complementary regimes:

* `H1`: All finite loopless `k`-arc-strong digraphs satisfying at least one of four structural
  families (proved in `H1` at optimal `k = 2`):
  (1) `Fintype.card V ≤ 1`;
  (2) symmetric (bidirected) digraphs (`∀ u v, D u v → D v u`), or more generally any digraph whose
      symmetric core `D a b ∧ D b a` is 2-edge-connected (connected and bridgeless, proved via
      Robbins's 1939 strong orientation theorem; subsumes all dense digraphs with
      `4 * δ⁺(D) > 3 * |V|` and `4 * δ⁻(D) > 3 * |V|`);
  (3) high-semi-degree tournaments (`∀ u v, u ≠ v → (D u v ↔ ¬ D v u)` with
      `Fintype.card V + 2 < 4 * d⁺(v)` and `Fintype.card V + 2 < 4 * d⁻(v)` for all `v`, including
      every regular tournament of odd order `n ≥ 5` and every almost-regular tournament of even
      order `n ≥ 8`, proved via Camion's 1959 Hamilton cycle theorem and cut-margin removal);
  (4) all directed square tori `C_m □ C_m` (`m ≥ 3`), sparse non-symmetric 2-arc-strong digraphs
      decomposed into two arc-disjoint directed Hamilton cycles across the anti-diagonal.
* `H2`: The exact complementary regime (negation of the four-family disjunction).
-/

namespace OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs

/-- Solved regime: trivial order `|V| ≤ 1`, symmetric / 2-edge-connected symmetric-core digraphs,
high-semi-degree tournaments, and all directed square tori `C_m □ C_m` (`m ≥ 3`). -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop),
    (∀ v, ¬ D v v) →
    (∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F) →
    (Fintype.card V ≤ 1 ∨
      (∀ u v, D u v → D v u) ∨
      (∀ u v, IsStrong fun a b => D a b ∧ D b a ∧ s(a, b) ≠ s(u, v)) ∨
      ((∀ u v, u ≠ v → (D u v ↔ ¬ D v u)) ∧
        ∀ v, Fintype.card V + 2 < 4 * Nat.card {w : V // D v w} ∧
          Fintype.card V + 2 < 4 * Nat.card {w : V // D w v}) ∨
      (∃ m : ℕ, 3 ≤ m ∧ ∃ e : V ≃ ZMod m × ZMod m, ∀ u v, D u v ↔
        ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2) ∨
        ((e v).1 = (e u).1 ∧ (e v).2 = (e u).2 + 1))) →
    ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i

/-- Remaining open regime: exact negation of the `H1` case condition. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop),
    (∀ v, ¬ D v v) →
    (∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F) →
    ¬ (Fintype.card V ≤ 1 ∨
      (∀ u v, D u v → D v u) ∨
      (∀ u v, IsStrong fun a b => D a b ∧ D b a ∧ s(a, b) ≠ s(u, v)) ∨
      ((∀ u v, u ≠ v → (D u v ↔ ¬ D v u)) ∧
        ∀ v, Fintype.card V + 2 < 4 * Nat.card {w : V // D v w} ∧
          Fintype.card V + 2 < 4 * Nat.card {w : V // D w v}) ∨
      (∃ m : ℕ, 3 ≤ m ∧ ∃ e : V ≃ ZMod m × ZMod m, ∀ u v, D u v ↔
        ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2) ∨
        ((e v).1 = (e u).1 ∧ (e v).2 = (e u).2 + 1))) →
    ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.main := by
  rintro ⟨k1, hk1⟩ ⟨k2, hk2⟩
  refine ⟨max k1 k2, fun V _ _ D hloop hstrong => ?_⟩
  by_cases hQ :
      Fintype.card V ≤ 1 ∨
      (∀ u v, D u v → D v u) ∨
      (∀ u v, IsStrong fun a b => D a b ∧ D b a ∧ s(a, b) ≠ s(u, v)) ∨
      ((∀ u v, u ≠ v → (D u v ↔ ¬ D v u)) ∧
        ∀ v, Fintype.card V + 2 < 4 * Nat.card {w : V // D v w} ∧
          Fintype.card V + 2 < 4 * Nat.card {w : V // D w v}) ∨
      (∃ m : ℕ, 3 ≤ m ∧ ∃ e : V ≃ ZMod m × ZMod m, ∀ u v, D u v ↔
        ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2) ∨
        ((e v).1 = (e u).1 ∧ (e v).2 = (e u).2 + 1))
  · exact hk1 V D hloop (fun F hF => hstrong F (lt_of_lt_of_le hF (le_max_left k1 k2))) hQ
  · exact hk2 V D hloop (fun F hF => hstrong F (lt_of_lt_of_le hF (le_max_right k1 k2))) hQ

end OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1
