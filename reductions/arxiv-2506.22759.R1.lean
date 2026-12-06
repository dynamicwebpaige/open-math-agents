import OMAStatements.S_arxiv_2506_22759
import Mathlib

-- Credit: @dynamicwebpaige

/-!
Split Conjecture 20 of arXiv 2506.22759 (`IsLpLogvinenkoSeredaEigen m p A ↔ TGCC m A`
for `m ≥ 2`, `1 ≤ p < 2m / (m - 1)`, and measurable `A`) into its two directions:
- `H1`: Necessity (`IsLpLogvinenkoSeredaEigen m p A → TGCC m A`), proved in
  `proofs/arxiv-2506.22759.R1.H1.lean` via highest-weight spherical harmonic Gaussian beams.
- `H2`: Sufficiency (`TGCC m A → IsLpLogvinenkoSeredaEigen m p A`), the open direction.
-/

namespace OMA.R_arxiv_2506_22759_R1

open OMA.S_arxiv_2506_22759

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ p : ℝ, 1 ≤ p → p < 2 * (m : ℝ) / ((m : ℝ) - 1) →
    ∀ A : ℕ → Set (Sph m), (∀ k, MeasurableSet (A k)) →
      IsLpLogvinenkoSeredaEigen m p A → TGCC m A

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ p : ℝ, 1 ≤ p → p < 2 * (m : ℝ) / ((m : ℝ) - 1) →
    ∀ A : ℕ → Set (Sph m), (∀ k, MeasurableSet (A k)) →
      TGCC m A → IsLpLogvinenkoSeredaEigen m p A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_22759.main :=
  fun h1 h2 m hm p hp1 hp2 A hA => ⟨h1 m hm p hp1 hp2 A hA, h2 m hm p hp1 hp2 A hA⟩

end OMA.R_arxiv_2506_22759_R1
