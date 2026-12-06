import OMAStatements.S_arxiv_2003_00622

-- Reduction R1 of arxiv-2003.00622 (Hypergraph blowups of even paths)
-- Credit: @dynamicwebpaige
-- Separates the exact sharp lower bound, positivity, and leading binomial asymptotic of
-- crosscutSize (H1, proved unconditionally across all parameters) from the remaining open
-- one-sided asymptotic Turan upper bound (H2).

namespace OMA.R_arxiv_2003_00622_R1

/-- Exact sharp lower bound via the crosscut family `Ψ_{k-1}(n, a + b)`, positivity for
`n ≥ a + b`, and leading binomial asymptotic of `crosscutSize`. -/
def H1 : Prop :=
  ∀ (a b k : ℕ), 1 ≤ a → 1 ≤ b → 3 ≤ a + b → a ≤ b → 2 ≤ k →
    (∀ n : ℕ, OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) ≤
      OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b) ∧
    (∀ n : ℕ, a + b ≤ n → 0 < OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1)) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ) /
          (((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ)))
      Filter.atTop (nhds 1)

/-- Pure one-sided asymptotic Turán upper bound in leading binomial form. -/
def H2 : Prop :=
  ∀ (a b k : ℕ), 1 ≤ a → 1 ≤ b → 3 ≤ a + b → a ≤ b → 2 ≤ k →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b : ℝ) ≤
          (1 + ε) * (((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ))

/-- Main reduction theorem for arxiv-2003.00622. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2003_00622.main := by
  intro h1 h2 a b k ha hb hab hle hk
  obtain ⟨hlower, hpos, hasymp⟩ := h1 a b k ha hb hab hle hk
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have hinv : Filter.Tendsto
      (fun n : ℕ =>
        (((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ)) /
          (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ))
      Filter.atTop (nhds 1) := by
    have h := hasymp.inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have hev_inv : ∀ᶠ n : ℕ in Filter.atTop,
      (((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ)) /
        (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ) < 1 + δ :=
    hinv.eventually (Iio_mem_nhds (by linarith))
  have hev_up : ∀ᶠ n : ℕ in Filter.atTop,
      (OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b : ℝ) ≤
        (1 + δ) * (((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ)) :=
    h2 a b k ha hb hab hle hk δ hδ_pos
  have hev_ge : ∀ᶠ n : ℕ in Filter.atTop, a + b ≤ n :=
    Filter.eventually_ge_atTop (a + b)
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      dist ((OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b : ℝ) /
        (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ)) 1 < ε := by
    filter_upwards [hev_ge, hev_up, hev_inv] with n hnge hup hinvn
    have hcs_pos : (0 : ℝ) < (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (hpos n hnge)
    have hlow_real : (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ) ≤
        (OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b : ℝ) :=
      Nat.cast_le.mpr (hlower n)
    have hge1 : (1 : ℝ) ≤ (OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b : ℝ) /
        (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ) :=
      (one_le_div hcs_pos).mpr hlow_real
    have hle_prod : (OMA.S_arxiv_2003_00622.turanNumber n (2 * k) a b : ℝ) /
        (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ) ≤
        (1 + δ) * ((((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ)) /
          (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hup hcs_pos.le
    have hprod_lt : (1 + δ) * ((((k - 1 : ℕ) : ℝ) * ((n - 1).choose (a + b - 1) : ℝ)) /
        (OMA.S_arxiv_2003_00622.crosscutSize n (a + b) (k - 1) : ℝ)) < (1 + δ) * (1 + δ) :=
      mul_lt_mul_of_pos_left hinvn (by linarith)
    have hsq_lt : (1 + δ) * (1 + δ) < 1 + ε := by
      nlinarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  exact Filter.eventually_atTop.mp hev_all

end OMA.R_arxiv_2003_00622_R1
