-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

/-!
# Reduction R1 for `opg-rainbow-ap-4-in-an-almost-equinumerous-coloring`

Exact, zero-strengthening case split of
`OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring.main` on whether the almost-equinumerous
4-coloring `col : ZMod p → Fin 4` lies in one of five explicit, non-tautological infinite-prime
structural families:

1. Almost shift-equivariant colorings: there exist a nonzero shift `d : ZMod p` and a 4-cycle
   `σ : Equiv.Perm (Fin 4)` (`∀ c, σ (σ c) ≠ c`) such that `col (x + d) = σ (col x)` fails on
   strictly fewer than `p / 3` residues (subsuming all affine 4-interval, mod-4 periodic, and
   `k`-block periodic colorings as well as arbitrary corruptions of up to `⌊(p - 1) / 3⌋` points).
2. Anti-symmetric color-involution colorings for primes `p % 24 ≠ 1`: there exist a center
   `b : ZMod p` and a fixed-point-free color involution `τ : Equiv.Perm (Fin 4)` with
   `col (b - x) = τ (col (b + x))` for all `x ≠ 0`.
3. Affine quartic-residue coset colorings for primes `p ≡ 1 (mod 4)` with either `p ≡ 5 (mod 8)`
   or `1, 2, 3` lying in distinct quartic cosets: `col (b + ·)` is constant on each multiplicative
   coset of the 4th-power subgroup of `(ZMod p)ˣ`.
4. Two adjacent cyclic intervals: under some affine reindexing `x ↦ b + x * u` (`u ≠ 0`), two
   distinct color classes occupy contiguous adjacent intervals `[0, L₂)` and `[L₂, L₂ + L₃)`,
   with completely arbitrary interleaving of the remaining two colors on the complement.
5. Three cyclic-interval color classes: along some nonzero step `u : ZMod p`, at least three of
   the four color classes form single cyclic intervals (each having at most one exit transition).

Because the target statement has a leading existential threshold `∃ N : ℕ, ∀ p ≥ N, ...`,
taking `N = max N₁ N₂` yields an exact equivalence `(H1 ∧ H2) ↔ main` with zero strengthening.
-/

namespace OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R1

open OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

/-- Solved structural regime: almost shift-equivariant colorings (defect strictly less than `p / 3`),
anti-symmetric color-involution colorings (`p % 24 ≠ 1`), affine quartic-residue coset colorings,
colorings with two adjacent cyclic-interval color classes, and colorings with three cyclic-interval
color classes. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
    ((∃ d : ZMod p, d ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 4), (∀ c : Fin 4, σ (σ c) ≠ c) ∧
        3 * {x : ZMod p | col (x + d) ≠ σ (col x)}.ncard < p) ∨
      (p % 24 ≠ 1 ∧ ∃ b : ZMod p, ∃ τ : Equiv.Perm (Fin 4),
        (∀ c : Fin 4, τ (τ c) = c ∧ τ c ≠ c) ∧
        ∀ x : ZMod p, x ≠ 0 → col (b - x) = τ (col (b + x))) ∨
      (p % 4 = 1 ∧ (p % 8 = 5 ∨ ((∀ z : ZMod p, z ^ 4 ≠ 2) ∧ (∀ z : ZMod p, z ^ 4 ≠ 3) ∧
          (∀ z : ZMod p, z ^ 4 * 2 ≠ 3))) ∧
        ∃ b : ZMod p, ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 →
          (∃ z : ZMod p, z ≠ 0 ∧ y = z ^ 4 * x) → col (b + x) = col (b + y)) ∨
      (∃ u b : ZMod p, u ≠ 0 ∧ ∃ c₂ c₃ : Fin 4, c₂ ≠ c₃ ∧ ∃ L₂ L₃ : ℕ, L₂ + L₃ ≤ p ∧
        (∀ x : ZMod p, col (b + x * u) = c₂ ↔ x.val < L₂) ∧
        (∀ x : ZMod p, col (b + x * u) = c₃ ↔ L₂ ≤ x.val ∧ x.val < L₂ + L₃)) ∨
      (∃ u : ZMod p, u ≠ 0 ∧ ∃ c₀ : Fin 4, ∀ k : Fin 4, k ≠ c₀ →
        {x : ZMod p | col x = k ∧ col (x + u) ≠ k}.ncard ≤ 1)) →
    ∃ a r : ZMod p, r ≠ 0 ∧ Function.Injective (fun i : Fin 4 => col (a + i.val * r))

/-- Complementary open regime: exact negation of the `H1` structural predicate. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
    ¬ ((∃ d : ZMod p, d ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 4), (∀ c : Fin 4, σ (σ c) ≠ c) ∧
        3 * {x : ZMod p | col (x + d) ≠ σ (col x)}.ncard < p) ∨
      (p % 24 ≠ 1 ∧ ∃ b : ZMod p, ∃ τ : Equiv.Perm (Fin 4),
        (∀ c : Fin 4, τ (τ c) = c ∧ τ c ≠ c) ∧
        ∀ x : ZMod p, x ≠ 0 → col (b - x) = τ (col (b + x))) ∨
      (p % 4 = 1 ∧ (p % 8 = 5 ∨ ((∀ z : ZMod p, z ^ 4 ≠ 2) ∧ (∀ z : ZMod p, z ^ 4 ≠ 3) ∧
          (∀ z : ZMod p, z ^ 4 * 2 ≠ 3))) ∧
        ∃ b : ZMod p, ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 →
          (∃ z : ZMod p, z ≠ 0 ∧ y = z ^ 4 * x) → col (b + x) = col (b + y)) ∨
      (∃ u b : ZMod p, u ≠ 0 ∧ ∃ c₂ c₃ : Fin 4, c₂ ≠ c₃ ∧ ∃ L₂ L₃ : ℕ, L₂ + L₃ ≤ p ∧
        (∀ x : ZMod p, col (b + x * u) = c₂ ↔ x.val < L₂) ∧
        (∀ x : ZMod p, col (b + x * u) = c₃ ↔ L₂ ≤ x.val ∧ x.val < L₂ + L₃)) ∨
      (∃ u : ZMod p, u ≠ 0 ∧ ∃ c₀ : Fin 4, ∀ k : Fin 4, k ≠ c₀ →
        {x : ZMod p | col x = k ∧ col (x + u) ≠ k}.ncard ≤ 1)) →
    ∃ a r : ZMod p, r ≠ 0 ∧ Function.Injective (fun i : Fin 4 => col (a + i.val * r))

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, fun p hp hprime col hae => ?_⟩
  by_cases hq :
      (∃ d : ZMod p, d ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 4), (∀ c : Fin 4, σ (σ c) ≠ c) ∧
        3 * {x : ZMod p | col (x + d) ≠ σ (col x)}.ncard < p) ∨
      (p % 24 ≠ 1 ∧ ∃ b : ZMod p, ∃ τ : Equiv.Perm (Fin 4),
        (∀ c : Fin 4, τ (τ c) = c ∧ τ c ≠ c) ∧
        ∀ x : ZMod p, x ≠ 0 → col (b - x) = τ (col (b + x))) ∨
      (p % 4 = 1 ∧ (p % 8 = 5 ∨ ((∀ z : ZMod p, z ^ 4 ≠ 2) ∧ (∀ z : ZMod p, z ^ 4 ≠ 3) ∧
          (∀ z : ZMod p, z ^ 4 * 2 ≠ 3))) ∧
        ∃ b : ZMod p, ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 →
          (∃ z : ZMod p, z ≠ 0 ∧ y = z ^ 4 * x) → col (b + x) = col (b + y)) ∨
      (∃ u b : ZMod p, u ≠ 0 ∧ ∃ c₂ c₃ : Fin 4, c₂ ≠ c₃ ∧ ∃ L₂ L₃ : ℕ, L₂ + L₃ ≤ p ∧
        (∀ x : ZMod p, col (b + x * u) = c₂ ↔ x.val < L₂) ∧
        (∀ x : ZMod p, col (b + x * u) = c₃ ↔ L₂ ≤ x.val ∧ x.val < L₂ + L₃)) ∨
      (∃ u : ZMod p, u ≠ 0 ∧ ∃ c₀ : Fin 4, ∀ k : Fin 4, k ≠ c₀ →
        {x : ZMod p | col x = k ∧ col (x + u) ≠ k}.ncard ≤ 1)
  · exact h₁ p ((le_max_left N₁ N₂).trans hp) hprime col hae hq
  · exact h₂ p ((le_max_right N₁ N₂).trans hp) hprime col hae hq

end OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R1
