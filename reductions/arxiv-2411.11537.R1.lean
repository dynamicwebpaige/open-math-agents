import OMAStatements.S_arxiv_2411_11537
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Credit: @dynamicwebpaige

/-!
# Reduction of Minh's Regularity Conjecture for Edge Ideals

Reduction of `OMA.S_arxiv_2411_11537.main` (arXiv:2411.11537, Conjecture A).

Unconditional results established here for all finite simple graphs `G`:
* Every ordinary monomial in `I(G)^k` belongs to the symbolic power `I(G)^(k)`
  (`isSymbolic_of_isOrdinary`).
* For `k = 1`, symbolic and ordinary monomials coincide for every graph `G`
  (`isSymbolic_iff_isOrdinary_one`), discharging the `k = 1` case unconditionally.

The remaining `2 ≤ k` cases are split into:
* `H1`: bipartite graphs (admitting a proper 2-coloring `color : Fin n → Bool`).
* `H2`: non-bipartite graphs (admitting no proper 2-coloring).
-/

namespace OMA.R_arxiv_2411_11537_R1

/-- Every ordinary monomial of the `k`-th power of an edge ideal lies in the `k`-th symbolic
power. -/
theorem isSymbolic_of_isOrdinary {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (a : OMA.S_arxiv_2411_11537.Exponent n) :
    OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G k a →
    OMA.S_arxiv_2411_11537.IsSymbolicMonomial G k a := by
  rintro ⟨edges, hadj, hdeg⟩ C hC
  have hterm :
      ∀ i : Fin k,
        1 ≤ ∑ u ∈ C,
          ((if (edges i).1 = u then 1 else 0) + (if (edges i).2 = u then 1 else 0) : ℕ) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    rcases hC _ _ (hadj i) with h1 | h2
    · simp [h1]
    · simp [h2]
  calc
    k = ∑ _i : Fin k, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin k, ∑ u ∈ C,
          ((if (edges i).1 = u then 1 else 0) + (if (edges i).2 = u then 1 else 0) : ℕ) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ u ∈ C, ∑ i : Fin k,
          ((if (edges i).1 = u then 1 else 0) + (if (edges i).2 = u then 1 else 0) : ℕ) :=
      Finset.sum_comm
    _ ≤ ∑ u ∈ C, a u := Finset.sum_le_sum fun u _ => hdeg u

/-- For `k = 1`, the symbolic and ordinary monomial predicates coincide for every graph `G`. -/
theorem isSymbolic_iff_isOrdinary_one {n : ℕ} (G : SimpleGraph (Fin n))
    (a : OMA.S_arxiv_2411_11537.Exponent n) :
    OMA.S_arxiv_2411_11537.IsSymbolicMonomial G 1 a ↔
    OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G 1 a := by
  refine ⟨?_, isSymbolic_of_isOrdinary G 1 a⟩
  intro hsym
  by_contra hnot
  let C : Finset (Fin n) := Finset.univ.filter (fun u => a u = 0)
  have hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
    intro u v huv
    by_cases hu : a u = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    · by_cases hv : a v = 0
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
      · exfalso
        apply hnot
        refine ⟨fun _ => (u, v), fun _ => huv, fun w => ?_⟩
        rw [Fin.sum_univ_one]
        have hne : u ≠ v := G.ne_of_adj huv
        by_cases hwu : u = w
        · subst hwu
          have hwv : v ≠ u := hne.symm
          simp [hwv]
          omega
        · by_cases hwv : v = w
          · subst hwv
            simp [hwu]
            omega
          · simp [hwu, hwv]
  have hk : 1 ≤ ∑ u ∈ C, a u := hsym C hC
  have hzero : ∑ u ∈ C, a u = 0 :=
    Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp hu).2
  omega

/-- Minh's regularity conjecture for bipartite graphs and `k ≥ 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
    2 ≤ k →
    (∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    ∀ r : ℤ,
      (OMA.S_arxiv_2411_11537.RegularityAtMost K
          (OMA.S_arxiv_2411_11537.IsSymbolicMonomial G k) r ↔
        OMA.S_arxiv_2411_11537.RegularityAtMost K
          (OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G k) r)

/-- Minh's regularity conjecture for non-bipartite graphs and `k ≥ 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
    2 ≤ k →
    (¬ ∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    ∀ r : ℤ,
      (OMA.S_arxiv_2411_11537.RegularityAtMost K
          (OMA.S_arxiv_2411_11537.IsSymbolicMonomial G k) r ↔
        OMA.S_arxiv_2411_11537.RegularityAtMost K
          (OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G k) r)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2411_11537.main := by
  intro h1 h2 n K _ G k hk r
  by_cases hk1 : k = 1
  · subst hk1
    have heq : OMA.S_arxiv_2411_11537.IsSymbolicMonomial G 1 =
        OMA.S_arxiv_2411_11537.IsOrdinaryMonomial G 1 := by
      funext a
      exact propext (isSymbolic_iff_isOrdinary_one G a)
    rw [heq]
  · have hk2 : 2 ≤ k := by omega
    by_cases hb : ∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v
    · exact h1 n K G k hk2 hb r
    · exact h2 n K G k hk2 hb r

end OMA.R_arxiv_2411_11537_R1
