import OMAStatements.S_arxiv_1807_02955

-- Reduction R1 of arxiv-1807.02955: The irrationality measure of pi is 2.
-- Unconditionally establishes downward closure of exponents x and the exact
-- characterization of irrationalityMeasure x = 2 via IsGreatest (exponents x) 2.
-- Splits the conjecture into H1 (Dirichlet's 1842 approximation theorem: 2 in exponents x
-- for every irrational real x, giving the lower bound 2 <= mu(pi)) and H2 (the open
-- upper bound mu(pi) <= 2, i.e., no exponent mu > 2 belongs to exponents pi).
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_1807_02955_R1

/-- Downward closure of `OMA.S_arxiv_1807_02955.exponents x`:
if `μ₁ ≤ μ₂` and `μ₂ ∈ exponents x`, then `μ₁ ∈ exponents x`. -/
lemma mem_exponents_of_le {x μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (h₂ : μ₂ ∈ OMA.S_arxiv_1807_02955.exponents x) :
    μ₁ ∈ OMA.S_arxiv_1807_02955.exponents x := by
  refine h₂.mono ?_
  rintro ⟨p, q⟩ ⟨hq, hpos, hlt⟩
  refine ⟨hq, hpos, lt_of_lt_of_le hlt ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow_le : (q : ℝ) ^ μ₁ ≤ (q : ℝ) ^ μ₂ :=
    Real.rpow_le_rpow_of_exponent_le hq1 hμ
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ μ₁ :=
    Real.rpow_pos_of_pos hqpos μ₁
  exact one_div_le_one_div_of_le hpow_pos hpow_le

/-- If `c ∈ exponents x` and no `μ > c` belongs to `exponents x`, then `exponents x = Set.Iic c`. -/
lemma exponents_eq_Iic {x c : ℝ}
    (hmem : c ∈ OMA.S_arxiv_1807_02955.exponents x)
    (hupper : ∀ μ : ℝ, c < μ → μ ∉ OMA.S_arxiv_1807_02955.exponents x) :
    OMA.S_arxiv_1807_02955.exponents x = Set.Iic c := by
  ext μ
  constructor
  · intro hμ
    exact le_of_not_gt (fun hlt => hupper μ hlt hμ)
  · intro hμ
    exact mem_exponents_of_le hμ hmem

/-- Exact characterization of `2` as the greatest element of `exponents x`. -/
lemma isGreatest_exponents_two {x : ℝ}
    (hmem : (2 : ℝ) ∈ OMA.S_arxiv_1807_02955.exponents x)
    (hupper : ∀ μ : ℝ, 2 < μ → μ ∉ OMA.S_arxiv_1807_02955.exponents x) :
    IsGreatest (OMA.S_arxiv_1807_02955.exponents x) 2 := by
  rw [exponents_eq_Iic hmem hupper]
  exact isGreatest_Iic

/-- Exact characterization of `irrationalityMeasure x = 2`:
if `2 ∈ exponents x` and no `μ > 2` belongs to `exponents x`, then `irrationalityMeasure x = 2`. -/
lemma irrationalityMeasure_eq_two {x : ℝ}
    (hmem : (2 : ℝ) ∈ OMA.S_arxiv_1807_02955.exponents x)
    (hupper : ∀ μ : ℝ, 2 < μ → μ ∉ OMA.S_arxiv_1807_02955.exponents x) :
    OMA.S_arxiv_1807_02955.irrationalityMeasure x = 2 :=
  (isGreatest_exponents_two hmem hupper).csSup_eq

/-- Dirichlet's approximation theorem: every irrational real number has exponent `2`
in `OMA.S_arxiv_1807_02955.exponents x`. -/
def H1 : Prop :=
  ∀ x : ℝ, Irrational x → (2 : ℝ) ∈ OMA.S_arxiv_1807_02955.exponents x

/-- Open upper bound: no real exponent `μ > 2` lies in `OMA.S_arxiv_1807_02955.exponents Real.pi`. -/
def H2 : Prop :=
  ∀ μ : ℝ, 2 < μ → μ ∉ OMA.S_arxiv_1807_02955.exponents Real.pi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_02955.main := by
  intro h1 h2
  exact irrationalityMeasure_eq_two (h1 Real.pi irrational_pi) h2

end OMA.R_arxiv_1807_02955_R1
