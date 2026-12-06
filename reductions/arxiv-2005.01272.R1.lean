import OMAStatements.S_arxiv_2005_01272

-- Credit: @dynamicwebpaige

/-!
# Exact Combinatorial Reduction for Lovejoy-Osburn NT and M_omega Congruences

Reduction of `OMA.S_arxiv_2005_01272.main` (Lovejoy and Osburn, arXiv:2005.01272).

This reduction splits the problem into:
* `H1`: Unconditional combinatorial involution identities and modulo-`k` congruences
  eliminating the weighted statistics `NT(m, k, n)` and `Mω(m, k, n)` in favor of ordinary
  Dyson rank counts `N(m, k, n)` and ordinary Andrews-Garvan crank counts `M(m, k, n)`:
  - Ferrers conjugation identity and congruence for `NT m k n - NT (k - m) k n` (all `n`).
  - Andrews-Garvan-Kim crank involution identity and congruence for
    `Mω m k n - Mω (k - m) k n` (all `n ≥ 2`), together with the degenerate cases `n = 0`
    and `n = 1` (`2 ≤ m`, `m + 2 ≤ k`).
* `H2`: Exact equivalent reformulation of the conjecture where all eight congruences
  (`con116`, `con111`, `con131`, `con133`, `concr504`, `conrc512`, `concr713`, `concr723`)
  are expressed purely in terms of `N(m, k, n)` and `M(m, k, n)` with zero strengthening,
  alongside the three exact mod-5 equalities (`eqc54`, `eqcr52`, `eqcr54`).
-/

namespace OMA.R_arxiv_2005_01272_R1

open OMA.S_arxiv_2005_01272
open Classical

/-- Unconditional involution identities and congruences relating `NT` and `Mω` to ordinary
rank and crank counts. -/
def H1 : Prop :=
  let N (m k n : ℕ) : ℤ :=
    (((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => rank p ≡ (m : ℤ) [ZMOD k])).card : ℤ)
  let M (m k n : ℕ) : ℤ :=
    (((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ)
  (∀ n k m : ℕ, 1 ≤ k → 1 ≤ m → m < k →
    NT m k n - NT (k - m) k n =
      -(∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => rank p ≡ (m : ℤ) [ZMOD k]), rank p) ∧
    NT m k n - NT (k - m) k n ≡ -(m : ℤ) * N m k n [ZMOD k]) ∧
  (∀ n k m : ℕ, 2 ≤ n → 1 ≤ k → 1 ≤ m → m < k →
    Mω m k n - Mω (k - m) k n =
      -(∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k]), crank p) ∧
    Mω m k n - Mω (k - m) k n ≡ -(m : ℤ) * M m k n [ZMOD k]) ∧
  (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m < k →
    Mω m k 0 - Mω (k - m) k 0 ≡ -(m : ℤ) * M m k 0 [ZMOD k]) ∧
  (∀ k m : ℕ, 1 ≤ k → 2 ≤ m → m + 2 ≤ k →
    Mω m k 1 - Mω (k - m) k 1 ≡ -(m : ℤ) * M m k 1 [ZMOD k])

/-- Exact equivalent target with all eight congruences rewritten purely in terms of ordinary
Dyson rank counts `N` and Andrews-Garvan crank counts `M`. -/
def H2 : Prop :=
  let N (m k n : ℕ) : ℤ :=
    (((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => rank p ≡ (m : ℤ) [ZMOD k])).card : ℤ)
  let M (m k n : ℕ) : ℤ :=
    (((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ)
  ∀ n : ℕ,
    (N 1 11 (11 * n + 6) + 6 * N 2 11 (11 * n + 6) - N 3 11 (11 * n + 6) +
      N 4 11 (11 * n + 6) + 4 * N 5 11 (11 * n + 6) ≡ 0 [ZMOD 11]) ∧
    (N 1 11 (11 * n + 1) + 5 * N 2 11 (11 * n + 1) + 4 * N 3 11 (11 * n + 1) +
      3 * N 4 11 (11 * n + 1) - 2 * N 5 11 (11 * n + 1) ≡ 0 [ZMOD 11]) ∧
    (N 1 13 (13 * n + 1) + 2 * N 2 13 (13 * n + 1) + 5 * N 3 13 (13 * n + 1) +
      5 * N 6 13 (13 * n + 1) ≡ 0 [ZMOD 13]) ∧
    (N 1 13 (13 * n + 3) + 9 * N 3 13 (13 * n + 3) - 3 * N 4 13 (13 * n + 3) +
      5 * N 5 13 (13 * n + 3) + N 6 13 (13 * n + 3) ≡ 0 [ZMOD 13]) ∧
    (Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 2 * Mω 3 5 (5 * n + 4) - 2 * Mω 2 5 (5 * n + 4)) ∧
    (∀ i ∈ ({0, 4} : Finset ℕ), M 1 5 (5 * n + i) ≡ N 2 5 (5 * n + i) [ZMOD 5]) ∧
    (Mω 1 5 (5 * n + 2) - Mω 4 5 (5 * n + 2) = 2 * NT 3 5 (5 * n + 2) - 2 * NT 2 5 (5 * n + 2)) ∧
    (∀ i ∈ ({1, 2} : Finset ℕ), N 1 5 (5 * n + i) ≡ M 2 5 (5 * n + i) [ZMOD 5]) ∧
    (Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 4 * NT 4 5 (5 * n + 4) - 4 * NT 1 5 (5 * n + 4)) ∧
    (∀ i ∈ ({0, 2, 5, 6} : Finset ℕ), M 1 7 (7 * n + i) ≡ M 3 7 (7 * n + i) [ZMOD 7]) ∧
    (∀ i ∈ ({0, 1, 4, 5} : Finset ℕ), M 2 7 (7 * n + i) ≡ M 3 7 (7 * n + i) [ZMOD 7])

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_01272.main := by
  rintro ⟨hNT, hM2, hM0, hM1⟩ h2 n
  dsimp only at hNT hM2 hM0 hM1 h2
  rcases h2 n with ⟨hc116, hc111, hc131, hc133, he54, hcr504, her52, hrc512, her54, hcr713, hcr723⟩
  have hNTc : ∀ (x k m : ℕ), 1 ≤ k → 1 ≤ m → m < k →
      NT m k x - NT (k - m) k x ≡
        -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition x)).filter
          (fun p => rank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] :=
    fun x k m hk hm hmk => (hNT x k m hk hm hmk).2
  have hMne1 : ∀ (x k m : ℕ), x ≠ 1 → 1 ≤ k → 1 ≤ m → m < k →
      Mω m k x - Mω (k - m) k x ≡
        -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition x)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
    intro x k m hx hk hm hmk
    rcases x with _ | _ | x
    · exact hM0 k m hk hm hmk
    · exact absurd rfl hx
    · exact (hM2 (x + 2) k m (by omega) hk hm hmk).2
  have hMall : ∀ (x k m : ℕ), 1 ≤ k → 2 ≤ m → m + 2 ≤ k →
      Mω m k x - Mω (k - m) k x ≡
        -(m : ℤ) * (((Finset.univ : Finset (Nat.Partition x)).filter
          (fun p => crank p ≡ (m : ℤ) [ZMOD k])).card : ℤ) [ZMOD k] := by
    intro x k m hk hm hmk
    rcases x with _ | _ | x
    · exact hM0 k m hk (by omega) (by omega)
    · exact hM1 k m hk hm hmk
    · exact (hM2 (x + 2) k m (by omega) hk (by omega) (by omega)).2
  refine ⟨?_, ?_, ?_, ?_, he54, ?_, her52, ?_, her54, ?_, ?_⟩
  · -- con116
    have d1 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 6) 11 1 (by omega) (by omega) (by omega))
    have d2 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 6) 11 2 (by omega) (by omega) (by omega))
    have d3 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 6) 11 3 (by omega) (by omega) (by omega))
    have d4 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 6) 11 4 (by omega) (by omega) (by omega))
    have d5 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 6) 11 5 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp hc116
    obtain ⟨q1, hq1⟩ := d1
    obtain ⟨q2, hq2⟩ := d2
    obtain ⟨q3, hq3⟩ := d3
    obtain ⟨q4, hq4⟩ := d4
    obtain ⟨q5, hq5⟩ := d5
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨q1 + 3 * q2 - 4 * q3 + 3 * q4 + 3 * q5 - q0
      - (((Finset.univ : Finset (Nat.Partition (11 * n + 6))).filter
          (fun p => rank p ≡ (3 : ℤ) [ZMOD 11])).card : ℤ)
      + (((Finset.univ : Finset (Nat.Partition (11 * n + 6))).filter
          (fun p => rank p ≡ (4 : ℤ) [ZMOD 11])).card : ℤ)
      + (((Finset.univ : Finset (Nat.Partition (11 * n + 6))).filter
          (fun p => rank p ≡ (5 : ℤ) [ZMOD 11])).card : ℤ), ?_⟩
    norm_num at hq1 hq2 hq3 hq4 hq5 hq0 ⊢
    linarith
  · -- con111
    have d1 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 1) 11 1 (by omega) (by omega) (by omega))
    have d2 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 1) 11 2 (by omega) (by omega) (by omega))
    have d3 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 1) 11 3 (by omega) (by omega) (by omega))
    have d4 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 1) 11 4 (by omega) (by omega) (by omega))
    have d5 := Int.modEq_iff_dvd.mp (hNTc (11 * n + 1) 11 5 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp hc111
    obtain ⟨q1, hq1⟩ := d1
    obtain ⟨q2, hq2⟩ := d2
    obtain ⟨q3, hq3⟩ := d3
    obtain ⟨q4, hq4⟩ := d4
    obtain ⟨q5, hq5⟩ := d5
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨q1 - 3 * q2 + 5 * q3 - 2 * q4 + 4 * q5 - q0
      - (((Finset.univ : Finset (Nat.Partition (11 * n + 1))).filter
          (fun p => rank p ≡ (2 : ℤ) [ZMOD 11])).card : ℤ)
      + (((Finset.univ : Finset (Nat.Partition (11 * n + 1))).filter
          (fun p => rank p ≡ (3 : ℤ) [ZMOD 11])).card : ℤ)
      - (((Finset.univ : Finset (Nat.Partition (11 * n + 1))).filter
          (fun p => rank p ≡ (4 : ℤ) [ZMOD 11])).card : ℤ)
      + 2 * (((Finset.univ : Finset (Nat.Partition (11 * n + 1))).filter
          (fun p => rank p ≡ (5 : ℤ) [ZMOD 11])).card : ℤ), ?_⟩
    norm_num at hq1 hq2 hq3 hq4 hq5 hq0 ⊢
    linarith
  · -- con131
    have d1 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 1) 13 1 (by omega) (by omega) (by omega))
    have d2 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 1) 13 2 (by omega) (by omega) (by omega))
    have d3 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 1) 13 3 (by omega) (by omega) (by omega))
    have d6 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 1) 13 6 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp hc131
    obtain ⟨q1, hq1⟩ := d1
    obtain ⟨q2, hq2⟩ := d2
    obtain ⟨q3, hq3⟩ := d3
    obtain ⟨q6, hq6⟩ := d6
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨q1 + q2 + 6 * q3 + 3 * q6 - q0
      + (((Finset.univ : Finset (Nat.Partition (13 * n + 1))).filter
          (fun p => rank p ≡ (3 : ℤ) [ZMOD 13])).card : ℤ)
      + (((Finset.univ : Finset (Nat.Partition (13 * n + 1))).filter
          (fun p => rank p ≡ (6 : ℤ) [ZMOD 13])).card : ℤ), ?_⟩
    norm_num at hq1 hq2 hq3 hq6 hq0 ⊢
    linarith
  · -- con133
    have d1 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 3) 13 1 (by omega) (by omega) (by omega))
    have d3 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 3) 13 3 (by omega) (by omega) (by omega))
    have d4 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 3) 13 4 (by omega) (by omega) (by omega))
    have d5 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 3) 13 5 (by omega) (by omega) (by omega))
    have d6 := Int.modEq_iff_dvd.mp (hNTc (13 * n + 3) 13 6 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp hc133
    obtain ⟨q1, hq1⟩ := d1
    obtain ⟨q3, hq3⟩ := d3
    obtain ⟨q4, hq4⟩ := d4
    obtain ⟨q5, hq5⟩ := d5
    obtain ⟨q6, hq6⟩ := d6
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨q1 + 3 * q3 - 4 * q4 + q5 - 2 * q6 - q0
      - (((Finset.univ : Finset (Nat.Partition (13 * n + 3))).filter
          (fun p => rank p ≡ (4 : ℤ) [ZMOD 13])).card : ℤ)
      - (((Finset.univ : Finset (Nat.Partition (13 * n + 3))).filter
          (fun p => rank p ≡ (6 : ℤ) [ZMOD 13])).card : ℤ), ?_⟩
    norm_num at hq1 hq3 hq4 hq5 hq6 hq0 ⊢
    linarith
  · -- concr504
    intro i hi
    have hne1 : 5 * n + i ≠ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    have dm := Int.modEq_iff_dvd.mp (hMne1 (5 * n + i) 5 1 hne1 (by omega) (by omega) (by omega))
    have dn := Int.modEq_iff_dvd.mp (hNTc (5 * n + i) 5 2 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp (hcr504 i hi)
    obtain ⟨qm, hqm⟩ := dm
    obtain ⟨qn, hqn⟩ := dn
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨qm + 2 * qn - q0
      + (((Finset.univ : Finset (Nat.Partition (5 * n + i))).filter
          (fun p => rank p ≡ (2 : ℤ) [ZMOD 5])).card : ℤ), ?_⟩
    norm_num at hqm hqn hq0 ⊢
    linarith
  · -- conrc512
    intro i hi
    have dn := Int.modEq_iff_dvd.mp (hNTc (5 * n + i) 5 1 (by omega) (by omega) (by omega))
    have dm := Int.modEq_iff_dvd.mp (hMall (5 * n + i) 5 2 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp (hrc512 i hi)
    obtain ⟨qn, hqn⟩ := dn
    obtain ⟨qm, hqm⟩ := dm
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨qn + 2 * qm - q0
      + (((Finset.univ : Finset (Nat.Partition (5 * n + i))).filter
          (fun p => crank p ≡ (2 : ℤ) [ZMOD 5])).card : ℤ), ?_⟩
    norm_num at hqn hqm hq0 ⊢
    linarith
  · -- concr713
    intro i hi
    have hne1 : 7 * n + i ≠ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    have d1 := Int.modEq_iff_dvd.mp (hMne1 (7 * n + i) 7 1 hne1 (by omega) (by omega) (by omega))
    have d3 := Int.modEq_iff_dvd.mp (hMne1 (7 * n + i) 7 3 hne1 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp (hcr713 i hi)
    obtain ⟨q1, hq1⟩ := d1
    obtain ⟨q3, hq3⟩ := d3
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨q1 + 2 * q3 - q0
      + (((Finset.univ : Finset (Nat.Partition (7 * n + i))).filter
          (fun p => crank p ≡ (3 : ℤ) [ZMOD 7])).card : ℤ), ?_⟩
    norm_num at hq1 hq3 hq0 ⊢
    linarith
  · -- concr723
    intro i hi
    have d2 := Int.modEq_iff_dvd.mp (hMall (7 * n + i) 7 2 (by omega) (by omega) (by omega))
    have d3 := Int.modEq_iff_dvd.mp (hMall (7 * n + i) 7 3 (by omega) (by omega) (by omega))
    have hq := Int.modEq_iff_dvd.mp (hcr723 i hi)
    obtain ⟨q2, hq2⟩ := d2
    obtain ⟨q3, hq3⟩ := d3
    obtain ⟨q0, hq0⟩ := hq
    rw [Int.modEq_iff_dvd]
    refine ⟨q2 - 3 * q3 - 2 * q0
      - (((Finset.univ : Finset (Nat.Partition (7 * n + i))).filter
          (fun p => crank p ≡ (3 : ℤ) [ZMOD 7])).card : ℤ), ?_⟩
    norm_num at hq2 hq3 hq0 ⊢
    linarith

end OMA.R_arxiv_2005_01272_R1
