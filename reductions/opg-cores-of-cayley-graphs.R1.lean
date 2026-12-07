-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_cores_of_cayley_graphs

/-!
Reduction R1 for Nešetřil and Šámal's conjecture on cores of cube-like graphs
(`opg-cores-of-cayley-graphs`).

We perform an exact, zero-strengthening case split on `(k, S)` into two subgoals:
* `H1`: The conjecture holds whenever `(k, S)` satisfies at least one of six structural conditions:
  (1) `cay k S` is itself a core;
  (2) `cay k S` has chromatic number and clique number equal to a power of two `2 ^ r`;
  (3) `cay k S` is bipartite (`2`-colorable);
  (4) `cay k S` has degree at most `3`, i.e., `(S \ {0}).ncard ≤ 3`;
  (5) `cay k S` has co-degree at most `2`, i.e., `((Set.univ \ {0}) \ S).ncard ≤ 2`;
  (6) the dimension satisfies `k ≤ 3`.
* `H2`: The conjecture holds in the exact complementary case.
-/

namespace OMA.R_opg_cores_of_cayley_graphs_R1

def H1 : Prop :=
  ∀ (k : ℕ) (S : Set (Fin k → ZMod 2)) (W : Type) [Fintype W] (H : SimpleGraph W),
    Nonempty (OMA.S_opg_cores_of_cayley_graphs.cay k S →g H) →
    Nonempty (H →g OMA.S_opg_cores_of_cayley_graphs.cay k S) →
    (∀ f : H →g H, Function.Bijective f) →
    ((∀ f : OMA.S_opg_cores_of_cayley_graphs.cay k S →g
          OMA.S_opg_cores_of_cayley_graphs.cay k S, Function.Bijective f) ∨
      (∃ r : ℕ, (OMA.S_opg_cores_of_cayley_graphs.cay k S).Colorable (2 ^ r) ∧
        ∃ e : (Fin r → ZMod 2) ↪ (Fin k → ZMod 2),
          ∀ x y, x ≠ y → (OMA.S_opg_cores_of_cayley_graphs.cay k S).Adj (e x) (e y)) ∨
      (OMA.S_opg_cores_of_cayley_graphs.cay k S).Colorable 2 ∨
      (S \ {0}).ncard ≤ 3 ∨
      ((Set.univ \ {0}) \ S).ncard ≤ 2 ∨
      k ≤ 3) →
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)),
      Nonempty (H ≃g OMA.S_opg_cores_of_cayley_graphs.cay j T)

def H2 : Prop :=
  ∀ (k : ℕ) (S : Set (Fin k → ZMod 2)) (W : Type) [Fintype W] (H : SimpleGraph W),
    Nonempty (OMA.S_opg_cores_of_cayley_graphs.cay k S →g H) →
    Nonempty (H →g OMA.S_opg_cores_of_cayley_graphs.cay k S) →
    (∀ f : H →g H, Function.Bijective f) →
    ¬ ((∀ f : OMA.S_opg_cores_of_cayley_graphs.cay k S →g
          OMA.S_opg_cores_of_cayley_graphs.cay k S, Function.Bijective f) ∨
      (∃ r : ℕ, (OMA.S_opg_cores_of_cayley_graphs.cay k S).Colorable (2 ^ r) ∧
        ∃ e : (Fin r → ZMod 2) ↪ (Fin k → ZMod 2),
          ∀ x y, x ≠ y → (OMA.S_opg_cores_of_cayley_graphs.cay k S).Adj (e x) (e y)) ∨
      (OMA.S_opg_cores_of_cayley_graphs.cay k S).Colorable 2 ∨
      (S \ {0}).ncard ≤ 3 ∨
      ((Set.univ \ {0}) \ S).ncard ≤ 2 ∨
      k ≤ 3) →
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)),
      Nonempty (H ≃g OMA.S_opg_cores_of_cayley_graphs.cay j T)

theorem main : H1 → H2 → type_of% @OMA.S_opg_cores_of_cayley_graphs.main := by
  intro h1 h2 k S W _ H hGH hHG hcore
  by_cases hc :
      (∀ f : OMA.S_opg_cores_of_cayley_graphs.cay k S →g
          OMA.S_opg_cores_of_cayley_graphs.cay k S, Function.Bijective f) ∨
      (∃ r : ℕ, (OMA.S_opg_cores_of_cayley_graphs.cay k S).Colorable (2 ^ r) ∧
        ∃ e : (Fin r → ZMod 2) ↪ (Fin k → ZMod 2),
          ∀ x y, x ≠ y → (OMA.S_opg_cores_of_cayley_graphs.cay k S).Adj (e x) (e y)) ∨
      (OMA.S_opg_cores_of_cayley_graphs.cay k S).Colorable 2 ∨
      (S \ {0}).ncard ≤ 3 ∨
      ((Set.univ \ {0}) \ S).ncard ≤ 2 ∨
      k ≤ 3
  · exact h1 k S W H hGH hHG hcore hc
  · exact h2 k S W H hGH hHG hcore hc

end OMA.R_opg_cores_of_cayley_graphs_R1
