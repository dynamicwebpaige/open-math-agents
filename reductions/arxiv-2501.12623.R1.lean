import OMAStatements.S_arxiv_2501_12623
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Zeta-Function Total-Degree Bound (arxiv-2501.12623)

We establish the structural algebraic and arithmetic reductions for the rational zeta
function of an affine variety defined by `r` polynomial equations of degree `≤ d` in
`n` variables over a finite field `F`:

1. **Rational logarithmic-derivative calculus**:
   - `logDeriv_normalize`: any nonzero polynomials `P, Q : Polynomial ℚ` satisfying the
     logarithmic-derivative identity `P' Q - P Q' = P Q * S` automatically reduce via
     `gcd` cancellation, characteristic-0 vanishing-order obstruction (`P₀(0) ≠ 0`,
     `Q₀(0) ≠ 0`), and constant-term normalization to coprime polynomials with
     `P₁.coeff 0 = 1`, `Q₁.coeff 0 = 1`, and no larger total degree.
   - Closure under zero, addition, negation, subtraction, finite sums, geometric series,
     and periodic divisor-indicator series (reusable in both `H1` and `H2`).
2. **Universe descent**:
   - `extensionPointCount_ringEquiv` and `exists_ringEquiv_type0`: transfer any finite
     field `F : Type u` along a ring equivalence to `GaloisField p k : Type`, preserving
     `extensionPointCount`, `pointCountSeries`, and polynomial total degrees.
3. **Trivial-equation elimination and degree tightening**:
   - Any nonzero constant equation gives `N_m = 0` (`P = Q = 1`, degree `0`).
   - All-zero equations give `N_m = (q^n)^m` (`P = 1, Q = 1 - q^n X`, degree `1`), proved
     via separability and splitting of `X ^ (q ^ m) - X` in `AlgebraicClosure F`.
   - Filtering out zero equations and tightening `d` to the exact maximum total degree
     preserves the bound `3^r * (n + r - 1).choose (r - 1) * (2 * d + 1)^n`.

This reduces `OMA.S_arxiv_2501_12623.main` to:
- `H1`: all affine-linear (`d = 1`) and univariate (`n = 1`) non-constant systems over
  finite fields in `Type`, with the sharp degree bound `if d = 1 then 1 else d` and no
  coprimality or constant-term normalization requirement.
- `H2`: genuine nonlinear multivariate systems (`2 ≤ n`, `2 ≤ d`) of non-constant
  equations over finite fields in `Type`, with exact max degree `d` and no coprimality
  or constant-term normalization requirement.
-/

namespace OMA.R_arxiv_2501_12623_R1

open OMA.S_arxiv_2501_12623

/-- H1: Sharp rational zeta-function bound for all affine-linear (`d = 1`) and univariate
(`n = 1`) non-constant polynomial systems over finite fields in `Type`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r d : ℕ), 0 < n → 0 < r → 0 < d →
    (n = 1 ∨ d = 1) →
    ∀ equations : Fin r → MvPolynomial (Fin n) F,
      (∀ j, 1 ≤ (equations j).totalDegree ∧ (equations j).totalDegree ≤ d) →
      ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧
        P.natDegree + Q.natDegree ≤ (if d = 1 then 1 else d) ∧
        (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
          (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
            (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * pointCountSeries equations

/-- H2: Unreduced rational zeta-function total-degree bound for genuine nonlinear
multivariate systems (`2 ≤ n`, `2 ≤ d`) of non-constant equations with max degree `d`
over finite fields in `Type`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r d : ℕ), 2 ≤ n → 0 < r → 2 ≤ d →
    ∀ equations : Fin r → MvPolynomial (Fin n) F,
      (∀ j, 1 ≤ (equations j).totalDegree ∧ (equations j).totalDegree ≤ d) →
      (∃ j, (equations j).totalDegree = d) →
      ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧
        P.natDegree + Q.natDegree ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n ∧
        (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
          (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
            (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * pointCountSeries equations

/-! ### Part 1: Rational logarithmic-derivative calculus -/

lemma logDeriv_zero :
    (1 : Polynomial ℚ) ≠ 0 ∧ (1 : Polynomial ℚ) ≠ 0 ∧
      (1 : Polynomial ℚ).natDegree + (1 : Polynomial ℚ).natDegree ≤ 0 ∧
      (((1 : Polynomial ℚ).derivative : PowerSeries ℚ) * ((1 : Polynomial ℚ) : PowerSeries ℚ) -
        ((1 : Polynomial ℚ) : PowerSeries ℚ) * ((1 : Polynomial ℚ).derivative : PowerSeries ℚ) =
          ((1 : Polynomial ℚ) : PowerSeries ℚ) * ((1 : Polynomial ℚ) : PowerSeries ℚ) * 0) := by
  refine ⟨one_ne_zero, one_ne_zero, by simp, ?_⟩
  simp

lemma logDeriv_add {P₁ Q₁ P₂ Q₂ : Polynomial ℚ} {S₁ S₂ : PowerSeries ℚ}
    (hP₁ : P₁ ≠ 0) (hQ₁ : Q₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h₁ : (P₁.derivative : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) -
      (P₁ : PowerSeries ℚ) * (Q₁.derivative : PowerSeries ℚ) =
        (P₁ : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) * S₁)
    (h₂ : (P₂.derivative : PowerSeries ℚ) * (Q₂ : PowerSeries ℚ) -
      (P₂ : PowerSeries ℚ) * (Q₂.derivative : PowerSeries ℚ) =
        (P₂ : PowerSeries ℚ) * (Q₂ : PowerSeries ℚ) * S₂) :
    P₁ * P₂ ≠ 0 ∧ Q₁ * Q₂ ≠ 0 ∧
      (P₁ * P₂).natDegree + (Q₁ * Q₂).natDegree ≤
        (P₁.natDegree + Q₁.natDegree) + (P₂.natDegree + Q₂.natDegree) ∧
      (((P₁ * P₂).derivative : PowerSeries ℚ) * ((Q₁ * Q₂ : Polynomial ℚ) : PowerSeries ℚ) -
        ((P₁ * P₂ : Polynomial ℚ) : PowerSeries ℚ) * ((Q₁ * Q₂).derivative : PowerSeries ℚ) =
          ((P₁ * P₂ : Polynomial ℚ) : PowerSeries ℚ) *
            ((Q₁ * Q₂ : Polynomial ℚ) : PowerSeries ℚ) * (S₁ + S₂)) := by
  refine ⟨mul_ne_zero hP₁ hP₂, mul_ne_zero hQ₁ hQ₂, ?_, ?_⟩
  · have hPdeg : (P₁ * P₂).natDegree ≤ P₁.natDegree + P₂.natDegree := Polynomial.natDegree_mul_le
    have hQdeg : (Q₁ * Q₂).natDegree ≤ Q₁.natDegree + Q₂.natDegree := Polynomial.natDegree_mul_le
    omega
  · simp only [Polynomial.derivative_mul, Polynomial.coe_add, Polynomial.coe_mul]
    linear_combination (P₂ : PowerSeries ℚ) * (Q₂ : PowerSeries ℚ) * h₁ +
      (P₁ : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) * h₂

lemma logDeriv_neg {P Q : Polynomial ℚ} {S : PowerSeries ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
      (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
        (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * S) :
    Q ≠ 0 ∧ P ≠ 0 ∧
      Q.natDegree + P.natDegree = P.natDegree + Q.natDegree ∧
      ((Q.derivative : PowerSeries ℚ) * (P : PowerSeries ℚ) -
        (Q : PowerSeries ℚ) * (P.derivative : PowerSeries ℚ) =
          (Q : PowerSeries ℚ) * (P : PowerSeries ℚ) * (-S)) := by
  refine ⟨hQ, hP, add_comm _ _, ?_⟩
  linear_combination -h

lemma logDeriv_sub {P₁ Q₁ P₂ Q₂ : Polynomial ℚ} {S₁ S₂ : PowerSeries ℚ}
    (hP₁ : P₁ ≠ 0) (hQ₁ : Q₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h₁ : (P₁.derivative : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) -
      (P₁ : PowerSeries ℚ) * (Q₁.derivative : PowerSeries ℚ) =
        (P₁ : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) * S₁)
    (h₂ : (P₂.derivative : PowerSeries ℚ) * (Q₂ : PowerSeries ℚ) -
      (P₂ : PowerSeries ℚ) * (Q₂.derivative : PowerSeries ℚ) =
        (P₂ : PowerSeries ℚ) * (Q₂ : PowerSeries ℚ) * S₂) :
    P₁ * Q₂ ≠ 0 ∧ Q₁ * P₂ ≠ 0 ∧
      (P₁ * Q₂).natDegree + (Q₁ * P₂).natDegree ≤
        (P₁.natDegree + Q₁.natDegree) + (P₂.natDegree + Q₂.natDegree) ∧
      (((P₁ * Q₂).derivative : PowerSeries ℚ) * ((Q₁ * P₂ : Polynomial ℚ) : PowerSeries ℚ) -
        ((P₁ * Q₂ : Polynomial ℚ) : PowerSeries ℚ) * ((Q₁ * P₂).derivative : PowerSeries ℚ) =
          ((P₁ * Q₂ : Polynomial ℚ) : PowerSeries ℚ) *
            ((Q₁ * P₂ : Polynomial ℚ) : PowerSeries ℚ) * (S₁ - S₂)) := by
  have hneg := logDeriv_neg hP₂ hQ₂ h₂
  have hadd := logDeriv_add hP₁ hQ₁ hneg.1 hneg.2.1 h₁ hneg.2.2.2
  refine ⟨hadd.1, hadd.2.1, ?_, ?_⟩
  · have := hadd.2.2.1
    omega
  · simpa [sub_eq_add_neg] using hadd.2.2.2

lemma logDeriv_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (S : ι → PowerSeries ℚ) (B : ι → ℕ)
    (hs : ∀ i ∈ s, ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧ P.natDegree + Q.natDegree ≤ B i ∧
      (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
        (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
          (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * S i) :
    ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧ P.natDegree + Q.natDegree ≤ ∑ i ∈ s, B i ∧
      (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
        (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
          (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * (∑ i ∈ s, S i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, ?_⟩
    simp
  | @insert a t hat ih =>
    obtain ⟨Pa, Qa, hPa, hQa, hBa, hLa⟩ := hs a (Finset.mem_insert_self a t)
    obtain ⟨Pt, Qt, hPt, hQt, hBt, hLt⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have hadd := logDeriv_add hPa hQa hPt hQt hLa hLt
    refine ⟨Pa * Pt, Qa * Qt, hadd.1, hadd.2.1, ?_, ?_⟩
    · rw [Finset.sum_insert hat]
      have := hadd.2.2.1
      omega
    · rw [Finset.sum_insert hat]
      exact hadd.2.2.2

lemma logDeriv_geom (c : ℚ) :
    (1 : Polynomial ℚ) ≠ 0 ∧ (1 - Polynomial.C c * Polynomial.X : Polynomial ℚ) ≠ 0 ∧
      (1 : Polynomial ℚ).natDegree +
        (1 - Polynomial.C c * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 ∧
      (((1 : Polynomial ℚ).derivative : PowerSeries ℚ) *
          ((1 - Polynomial.C c * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) -
        ((1 : Polynomial ℚ) : PowerSeries ℚ) *
          ((1 - Polynomial.C c * Polynomial.X : Polynomial ℚ).derivative : PowerSeries ℚ) =
        ((1 : Polynomial ℚ) : PowerSeries ℚ) *
          ((1 - Polynomial.C c * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) *
            PowerSeries.mk (fun m : ℕ => c ^ (m + 1))) := by
  have hQne : (1 - Polynomial.C c * Polynomial.X : Polynomial ℚ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    simp at h0
  have hQdeg : (1 - Polynomial.C c * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
    calc (1 - Polynomial.C c * Polynomial.X : Polynomial ℚ).natDegree
        ≤ max (1 : Polynomial ℚ).natDegree (Polynomial.C c * Polynomial.X).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max 0 ((Polynomial.C c).natDegree + (Polynomial.X : Polynomial ℚ).natDegree) := by
          gcongr
          · simp
          · exact Polynomial.natDegree_mul_le
      _ ≤ 1 := by simp
  refine ⟨one_ne_zero, hQne, by simp [hQdeg], ?_⟩
  have hderiv : (1 - Polynomial.C c * Polynomial.X : Polynomial ℚ).derivative = -Polynomial.C c := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
  rw [Polynomial.derivative_one, hderiv]
  simp only [Polynomial.coe_zero, Polynomial.coe_one, Polynomial.coe_neg, Polynomial.coe_C,
    Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, zero_mul, one_mul, zero_sub, neg_neg]
  ext m
  cases m with
  | zero =>
    simp [sub_mul, PowerSeries.coeff_C]
  | succ k =>
    simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_mk]
    have hX : PowerSeries.coeff (k + 1)
        (PowerSeries.C c * PowerSeries.X * PowerSeries.mk (fun m : ℕ => c ^ (m + 1))) =
        c * c ^ (k + 1) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have h1 : PowerSeries.X * PowerSeries.mk (fun m : ℕ => c ^ (m + 1)) =
          (PowerSeries.X : PowerSeries ℚ) ^ 1 * PowerSeries.mk (fun m : ℕ => c ^ (m + 1)) := by
        simp
      rw [h1, PowerSeries.coeff_X_pow_mul']
      simp
    rw [hX]
    ring

lemma logDeriv_periodic {e : ℕ} (he : 0 < e) :
    (1 : Polynomial ℚ) ≠ 0 ∧ (1 - Polynomial.X ^ e : Polynomial ℚ) ≠ 0 ∧
      (1 : Polynomial ℚ).natDegree + (1 - Polynomial.X ^ e : Polynomial ℚ).natDegree ≤ e ∧
      (((1 : Polynomial ℚ).derivative : PowerSeries ℚ) *
          ((1 - Polynomial.X ^ e : Polynomial ℚ) : PowerSeries ℚ) -
        ((1 : Polynomial ℚ) : PowerSeries ℚ) *
          ((1 - Polynomial.X ^ e : Polynomial ℚ).derivative : PowerSeries ℚ) =
        ((1 : Polynomial ℚ) : PowerSeries ℚ) *
          ((1 - Polynomial.X ^ e : Polynomial ℚ) : PowerSeries ℚ) *
            PowerSeries.mk (fun m : ℕ => if e ∣ (m + 1) then (e : ℚ) else 0)) := by
  have he0 : e ≠ 0 := Nat.pos_iff_ne_zero.mp he
  have hQne : (1 - Polynomial.X ^ e : Polynomial ℚ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    simp [Polynomial.coeff_X_pow, he0.symm] at h0
  have hQdeg : (1 - Polynomial.X ^ e : Polynomial ℚ).natDegree ≤ e := by
    calc (1 - Polynomial.X ^ e : Polynomial ℚ).natDegree
        ≤ max (1 : Polynomial ℚ).natDegree ((Polynomial.X : Polynomial ℚ) ^ e).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ e := by simp
  refine ⟨one_ne_zero, hQne, by simp [hQdeg], ?_⟩
  have hderiv : (1 - Polynomial.X ^ e : Polynomial ℚ).derivative =
      -(Polynomial.C (e : ℚ) * Polynomial.X ^ (e - 1)) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  rw [Polynomial.derivative_one, hderiv]
  simp only [Polynomial.coe_zero, Polynomial.coe_one, Polynomial.coe_neg, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_sub,
    zero_mul, one_mul, zero_sub, neg_neg]
  ext m
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hm : e ≤ m
  · have hne : m ≠ e - 1 := by omega
    have hdvd : (e ∣ m + 1) ↔ (e ∣ m - e + 1) := by
      have hsum : m + 1 = (m - e + 1) + e := by omega
      rw [hsum, Nat.dvd_add_self_right]
    simp [hne, hm, hdvd]
  · push Not at hm
    have hdvd : (e ∣ m + 1) ↔ m = e - 1 := by
      constructor
      · intro h
        have hle : e ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) h
        omega
      · intro h
        have heq : m + 1 = e := by omega
        rw [heq]
    simp [hm.not_ge, hdvd]

private lemma logDeriv_coeff_zero_ne_zero {P Q : Polynomial ℚ} {S : PowerSeries ℚ}
    (hP : P ≠ 0) (hcop : IsCoprime P Q)
    (heq : (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
      (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
        (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * S) :
    P.coeff 0 ≠ 0 := by
  intro hP0
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rcases hcop with ⟨a, b, hab⟩
    have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hab
    simp [Polynomial.mul_coeff_zero, hP0] at h0
    intro hQ0'
    simp [hQ0'] at h0
  set k : ℕ := P.natTrailingDegree
  have hk_pos : 1 ≤ k := by
    have hk0 : k ≠ 0 := by
      intro h0
      have := Polynomial.natTrailingDegree_eq_zero.mp h0
      rcases this with rfl | hne
      · exact hP rfl
      · exact hne hP0
    omega
  have hPk_ne : P.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
  have hPlt : ∀ i < k, P.coeff i = 0 := fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  have hmul_zero : ∀ T : PowerSeries ℚ,
      PowerSeries.coeff (k - 1) ((P : PowerSeries ℚ) * T) = 0 := by
    intro T
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = k - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hlt : x.1 < k := by omega
    simp [Polynomial.coeff_coe, hPlt x.1 hlt]
  have hcoeff := congrArg (PowerSeries.coeff (k - 1)) heq
  rw [map_sub, mul_assoc, hmul_zero, hmul_zero, sub_zero] at hcoeff
  have hlhs : PowerSeries.coeff (k - 1) ((P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ)) =
      P.coeff k * (k : ℚ) * Q.coeff 0 := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (k - 1, 0)]
    · have hk1 : k - 1 + 1 = k := by omega
      rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_derivative, hk1]
      have hcast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
        exact_mod_cast hk1
      rw [hcast]
    · intro x hx hne
      have hsum : x.1 + x.2 = k - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hlt : x.1 + 1 < k := by
        have hx1 : x.1 ≠ k - 1 := by
          intro heq1
          apply hne
          ext
          · exact heq1
          · omega
        omega
      simp [Polynomial.coeff_coe, Polynomial.coeff_derivative, hPlt (x.1 + 1) hlt]
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero (k - 1))) hmem
  rw [hlhs] at hcoeff
  have hk_rat : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hPk_ne hk_rat) hQ0 hcoeff

lemma logDeriv_normalize {P Q : Polynomial ℚ} {S : PowerSeries ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (heq : (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
      (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
        (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * S) :
    ∃ P₁ Q₁ : Polynomial ℚ, P₁.coeff 0 = 1 ∧ Q₁.coeff 0 = 1 ∧ IsCoprime P₁ Q₁ ∧
      P₁.natDegree + Q₁.natDegree ≤ P.natDegree + Q.natDegree ∧
      (P₁.derivative : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) -
        (P₁ : PowerSeries ℚ) * (Q₁.derivative : PowerSeries ℚ) =
          (P₁ : PowerSeries ℚ) * (Q₁ : PowerSeries ℚ) * S := by
  set g : Polynomial ℚ := EuclideanDomain.gcd P Q
  have hg_ne : g ≠ 0 := by
    intro hg0
    exact hP (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
  obtain ⟨P₀, hP_eq⟩ : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q₀, hQ_eq⟩ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP_eq; exact hP hP_eq
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ_eq; exact hQ hQ_eq
  have hcop₀ : IsCoprime P₀ Q₀ := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    have hbez : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    have hmul : g * 1 = g * (EuclideanDomain.gcdA P Q * P₀ + EuclideanDomain.gcdB P Q * Q₀) := by
      calc g * 1 = g := mul_one g
        _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := hbez
        _ = (g * P₀) * EuclideanDomain.gcdA P Q + (g * Q₀) * EuclideanDomain.gcdB P Q := by
            rw [← hP_eq, ← hQ_eq]
        _ = g * (EuclideanDomain.gcdA P Q * P₀ + EuclideanDomain.gcdB P Q * Q₀) := by ring
    exact (mul_left_cancel₀ hg_ne hmul).symm
  have hdeg₀ : P₀.natDegree + Q₀.natDegree ≤ P.natDegree + Q.natDegree := by
    have h1 : P.natDegree = g.natDegree + P₀.natDegree := by
      rw [hP_eq, Polynomial.natDegree_mul hg_ne hP₀_ne]
    have h2 : Q.natDegree = g.natDegree + Q₀.natDegree := by
      rw [hQ_eq, Polynomial.natDegree_mul hg_ne hQ₀_ne]
    omega
  have heq₀ : (P₀.derivative : PowerSeries ℚ) * (Q₀ : PowerSeries ℚ) -
      (P₀ : PowerSeries ℚ) * (Q₀.derivative : PowerSeries ℚ) =
        (P₀ : PowerSeries ℚ) * (Q₀ : PowerSeries ℚ) * S := by
    have hg2_ne : ((g : PowerSeries ℚ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (mt Polynomial.coe_eq_zero_iff.mp hg_ne)
    apply mul_left_cancel₀ hg2_ne
    have hsub := heq
    rw [hP_eq, hQ_eq] at hsub
    simp only [Polynomial.derivative_mul, Polynomial.coe_add, Polynomial.coe_mul] at hsub
    linear_combination hsub
  have hP₀0 : P₀.coeff 0 ≠ 0 := logDeriv_coeff_zero_ne_zero hP₀_ne hcop₀ heq₀
  have hQ₀0 : Q₀.coeff 0 ≠ 0 := by
    have hneg := logDeriv_neg hP₀_ne hQ₀_ne heq₀
    exact logDeriv_coeff_zero_ne_zero hQ₀_ne hcop₀.symm hneg.2.2.2
  let P₁ : Polynomial ℚ := Polynomial.C (P₀.coeff 0)⁻¹ * P₀
  let Q₁ : Polynomial ℚ := Polynomial.C (Q₀.coeff 0)⁻¹ * Q₀
  refine ⟨P₁, Q₁, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P₁, inv_mul_cancel₀ hP₀0]
  · simp [Q₁, inv_mul_cancel₀ hQ₀0]
  · rcases hcop₀ with ⟨a, b, hab⟩
    refine ⟨Polynomial.C (P₀.coeff 0) * a, Polynomial.C (Q₀.coeff 0) * b, ?_⟩
    have hP1 : Polynomial.C (P₀.coeff 0) * P₁ = P₀ := by
      simp [P₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hP₀0]
    have hQ1 : Polynomial.C (Q₀.coeff 0) * Q₁ = Q₀ := by
      simp [Q₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hQ₀0]
    calc Polynomial.C (P₀.coeff 0) * a * P₁ + Polynomial.C (Q₀.coeff 0) * b * Q₁
        = a * (Polynomial.C (P₀.coeff 0) * P₁) + b * (Polynomial.C (Q₀.coeff 0) * Q₁) := by ring
      _ = a * P₀ + b * Q₀ := by rw [hP1, hQ1]
      _ = 1 := hab
  · have hP1deg : P₁.natDegree = P₀.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hP₀0)
    have hQ1deg : Q₁.natDegree = Q₀.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hQ₀0)
    omega
  · simp only [P₁, Q₁, Polynomial.derivative_C_mul, Polynomial.coe_mul, Polynomial.coe_C]
    linear_combination PowerSeries.C (P₀.coeff 0)⁻¹ * PowerSeries.C (Q₀.coeff 0)⁻¹ * heq₀

/-! ### Part 2: Finite-field extension point counts and universe descent -/

lemma card_frobenius_fixed {F : Type*} [Field F] [Fintype F] (m : ℕ) (hm : 0 < m) :
    Nat.card {y : AlgebraicClosure F // y ^ (Fintype.card F ^ m) = y} = Fintype.card F ^ m := by
  classical
  obtain ⟨p, hp_char, k, hp_prime, hcard⟩ := FiniteField.card' F
  have : CharP F p := hp_char
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  set q : ℕ := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hp_dvd : p ∣ q ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self p (mul_ne_zero k.ne_zero (Nat.pos_iff_ne_zero.mp hm))
  let f : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hsep : f.Separable := galois_poly_separable p (q ^ m) hp_dvd
  have hdeg : f.natDegree = q ^ m := FiniteField.X_pow_card_pow_sub_X_natDegree_eq
    (K' := AlgebraicClosure F) (Nat.pos_iff_ne_zero.mp hm) hq_gt
  have hf_ne : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero
    (K' := AlgebraicClosure F) (Nat.pos_iff_ne_zero.mp hm) hq_gt
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard_roots : f.roots.card = q ^ m := by
    rw [← hdeg]
    exact (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  have hfinset_card : f.roots.toFinset.card = q ^ m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hequiv : {y : AlgebraicClosure F // y ^ (q ^ m) = y} ≃ f.roots.toFinset :=
    Equiv.subtypeEquivRight fun y => by
      simp [f, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot, sub_eq_zero]
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, hfinset_card]

lemma extensionPointCount_all_zero {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F) (hzero : ∀ j, equations j = 0)
    (m : ℕ) (hm : 0 < m) :
    extensionPointCount equations m = (Fintype.card F ^ n) ^ m := by
  unfold extensionPointCount
  have heq1 : {x : Fin n → AlgebraicClosure F //
      (∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i) ∧
      (∀ j : Fin r, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0)} ≃
      {x : Fin n → AlgebraicClosure F // ∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i} :=
    Equiv.subtypeEquivRight fun x => by
      simp [hzero]
  have heq2 : {x : Fin n → AlgebraicClosure F // ∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i} ≃
      (Fin n → {y : AlgebraicClosure F // y ^ (Fintype.card F ^ m) = y}) :=
    Equiv.subtypePiEquivPi (p := fun (_ : Fin n) (y : AlgebraicClosure F) =>
      y ^ (Fintype.card F ^ m) = y)
  rw [Nat.card_congr (heq1.trans heq2), Nat.card_fun, card_frobenius_fixed m hm,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]

lemma extensionPointCount_const_nonzero {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F)
    (hconst : ∃ j, (equations j).totalDegree = 0 ∧ equations j ≠ 0) (m : ℕ) :
    extensionPointCount equations m = 0 := by
  rcases hconst with ⟨j, hdeg, hne⟩
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
  have hc_ne : MvPolynomial.coeff 0 (equations j) ≠ 0 := by
    intro hc0
    apply hne
    rw [hdeg, hc0, map_zero]
  unfold extensionPointCount
  have : IsEmpty {x : Fin n → AlgebraicClosure F //
      (∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i) ∧
      (∀ l : Fin r, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations l) = 0)} := by
    refine ⟨fun ⟨x, _, heval⟩ => ?_⟩
    have hj := heval j
    rw [hdeg, MvPolynomial.eval₂_C] at hj
    exact hc_ne ((algebraMap F (AlgebraicClosure F)).injective (by simpa using hj))
  exact Nat.card_of_isEmpty

lemma extensionPointCount_ringEquiv {F : Type*} {K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] (e : F ≃+* K) {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F) (m : ℕ) :
    extensionPointCount equations m =
      extensionPointCount (fun j => MvPolynomial.map e.toRingHom (equations j)) m := by
  unfold extensionPointCount
  have hcard : Fintype.card F = Fintype.card K := Fintype.card_congr e.toEquiv
  let φ : AlgebraicClosure F ≃+* AlgebraicClosure K :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure K) e
  have hcomm : ∀ a : F, φ (algebraMap F (AlgebraicClosure F) a) =
      algebraMap K (AlgebraicClosure K) (e a) :=
    IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure F) (AlgebraicClosure K) e
  have heval : ∀ (x : Fin n → AlgebraicClosure F) (f : MvPolynomial (Fin n) F),
      MvPolynomial.eval₂ (algebraMap K (AlgebraicClosure K)) (fun i => φ (x i))
          (MvPolynomial.map e.toRingHom f) =
        φ (MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x f) := by
    intro x f
    rw [MvPolynomial.eval₂_map]
    symm
    change φ.toRingHom (MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x f) = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    ext a
    exact hcomm a
  let ψ : (Fin n → AlgebraicClosure F) ≃ (Fin n → AlgebraicClosure K) :=
    { toFun := fun x i => φ (x i)
      invFun := fun y i => φ.symm (y i)
      left_inv := fun x => funext fun i => φ.symm_apply_apply (x i)
      right_inv := fun y => funext fun i => φ.apply_symm_apply (y i) }
  refine Nat.card_congr (Equiv.subtypeEquiv ψ fun x => ?_)
  change ((∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i) ∧
      (∀ j : Fin r, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0)) ↔
    ((∀ i : Fin n, (φ (x i)) ^ (Fintype.card K ^ m) = φ (x i)) ∧
      (∀ j : Fin r, MvPolynomial.eval₂ (algebraMap K (AlgebraicClosure K)) (fun i => φ (x i))
        (MvPolynomial.map e.toRingHom (equations j)) = 0))
  constructor
  · rintro ⟨hfrob, hsol⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← hcard, ← map_pow, hfrob i]
    · rw [heval, hsol j, map_zero]
  · rintro ⟨hfrob, hsol⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · apply φ.injective
      rw [map_pow, hcard]
      exact hfrob i
    · apply φ.injective
      rw [← heval, map_zero]
      exact hsol j

lemma totalDegree_map_ringEquiv {F : Type*} {K : Type*} [CommSemiring F] [CommSemiring K]
    (e : F ≃+* K) {n : ℕ} (f : MvPolynomial (Fin n) F) :
    (MvPolynomial.map e.toRingHom f).totalDegree = f.totalDegree := by
  classical
  have hinj : Function.Injective e.toRingHom := e.injective
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective f hinj]

lemma exists_ringEquiv_type0 (F : Type*) [Field F] [Fintype F] :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (F ≃+* K) := by
  obtain ⟨p, _, k, hp_prime, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp_prime⟩
  let hKFin : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hK : Fintype.card (GaloisField p k) = p ^ (k : ℕ) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k k.ne_zero
  exact ⟨GaloisField p k, inferInstance, hKFin,
    ⟨FiniteField.ringEquivOfCardEq (hcard.trans hK.symm)⟩⟩

/-! ### Part 3: Degree-bound monotonicity and reduction to `H1` and `H2` -/

lemma bound_mono_r {n r' r d : ℕ} (hr' : 0 < r') (hrr : r' ≤ r) :
    3 ^ r' * (n + r' - 1).choose (r' - 1) * (2 * d + 1) ^ n ≤
      3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n := by
  have hchoose : ∀ a b : ℕ, 0 < a → a ≤ b →
      (n + a - 1).choose (a - 1) ≤ (n + b - 1).choose (b - 1) := by
    intro a b ha hab
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hm_pos : 0 < m := lt_of_lt_of_le ha hm
      have h1 : n + m.succ - 1 = (n + m - 1) + 1 := by omega
      have h2 : m.succ - 1 = (m - 1) + 1 := by omega
      calc (n + a - 1).choose (a - 1)
          ≤ (n + m - 1).choose (m - 1) := ih
        _ ≤ (n + m - 1).choose (m - 1) + (n + m - 1).choose ((m - 1) + 1) := Nat.le_add_right _ _
        _ = (n + m.succ - 1).choose (m.succ - 1) := by
            rw [h1, h2, Nat.choose_succ_succ]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hrr) (hchoose r' r hr' hrr)

lemma bound_mono_d {n r d' d : ℕ} (hdd : d' ≤ d) :
    3 ^ r * (n + r - 1).choose (r - 1) * (2 * d' + 1) ^ n ≤
      3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n := by
  gcongr

lemma one_le_bound {n r d : ℕ} (hr : 0 < r) :
    1 ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n := by
  have h1 : 0 < 3 ^ r := Nat.pow_pos (by norm_num)
  have h2 : 0 < (n + r - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have h3 : 0 < (2 * d + 1) ^ n := Nat.pow_pos (by omega)
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

lemma d_le_bound_of_n_eq_one {r d : ℕ} (hr : 0 < r) :
    d ≤ 3 ^ r * (1 + r - 1).choose (r - 1) * (2 * d + 1) ^ 1 := by
  have h1 : 1 ≤ 3 ^ r * (1 + r - 1).choose (r - 1) :=
    Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.choose_pos (by omega))
  calc d ≤ 2 * d + 1 := by omega
    _ = 1 * (2 * d + 1) ^ 1 := by ring
    _ ≤ 3 ^ r * (1 + r - 1).choose (r - 1) * (2 * d + 1) ^ 1 :=
        Nat.mul_le_mul_right _ h1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_12623.main := by
  classical
  intro h1 h2 F _ _ n r d hn hr hd equations hdeg
  -- Step 1: Universe descent from `F : Type u` to a finite field `K : Type`.
  obtain ⟨K, hKF, hKFin, ⟨e⟩⟩ := exists_ringEquiv_type0 F
  let _ : Field K := hKF
  let _ : Fintype K := hKFin
  let eqs : Fin r → MvPolynomial (Fin n) K := fun j => MvPolynomial.map e.toRingHom (equations j)
  have hseries_eq : pointCountSeries equations = pointCountSeries eqs := by
    unfold pointCountSeries
    congr 1
    funext m
    rw [extensionPointCount_ringEquiv e equations (m + 1)]
  rw [hseries_eq]
  have hdegK : ∀ j, (eqs j).totalDegree ≤ d := fun j => by
    rw [totalDegree_map_ringEquiv e (equations j)]
    exact hdeg j
  -- Step 2: Reduce to producing any unreduced nonzero pair `(P, Q)`.
  suffices hunred : ∃ P Q : Polynomial ℚ, P ≠ 0 ∧ Q ≠ 0 ∧
      P.natDegree + Q.natDegree ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n ∧
      (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
        (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
          (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * pointCountSeries eqs by
    obtain ⟨P, Q, hP, hQ, hPQdeg, hPQeq⟩ := hunred
    obtain ⟨P₁, Q₁, hP₁0, hQ₁0, hcop, hdeg₁, heq₁⟩ := logDeriv_normalize hP hQ hPQeq
    exact ⟨P₁, Q₁, hP₁0, hQ₁0, hcop, le_trans hdeg₁ hPQdeg, heq₁⟩
  -- Step 3: Handle nonzero constant equations.
  by_cases hconst : ∃ j, (eqs j).totalDegree = 0 ∧ eqs j ≠ 0
  · have hzeroS : pointCountSeries eqs = 0 := by
      unfold pointCountSeries
      ext m
      simp [extensionPointCount_const_nonzero eqs hconst (m + 1)]
    rw [hzeroS]
    have hz := logDeriv_zero
    exact ⟨1, 1, hz.1, hz.2.1, le_trans hz.2.2.1 (Nat.zero_le _), hz.2.2.2⟩
  push Not at hconst
  -- Step 4: Handle all-zero systems.
  by_cases hall0 : ∀ j, eqs j = 0
  · have hgeomS : pointCountSeries eqs =
        PowerSeries.mk (fun m : ℕ => ((Fintype.card K ^ n : ℕ) : ℚ) ^ (m + 1)) := by
      unfold pointCountSeries
      ext m
      simp only [PowerSeries.coeff_mk]
      rw [extensionPointCount_all_zero eqs hall0 (m + 1) (Nat.succ_pos m)]
      norm_cast
    rw [hgeomS]
    have hg := logDeriv_geom ((Fintype.card K ^ n : ℕ) : ℚ)
    exact ⟨1, 1 - Polynomial.C ((Fintype.card K ^ n : ℕ) : ℚ) * Polynomial.X,
      hg.1, hg.2.1, le_trans hg.2.2.1 (one_le_bound hr), hg.2.2.2⟩
  -- Step 5: Filter out zero equations and tighten `d` to the exact maximum degree.
  let S : Finset (Fin r) := Finset.univ.filter (fun j => eqs j ≠ 0)
  have hS_nonempty : S.Nonempty := by
    push Not at hall0
    obtain ⟨j, hj⟩ := hall0
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  set r' : ℕ := S.card
  have hr'_pos : 0 < r' := Finset.card_pos.mpr hS_nonempty
  have hr'_le : r' ≤ r := by
    simpa [r'] using S.card_le_univ
  let idx : Fin r' ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eqs' : Fin r' → MvPolynomial (Fin n) K := fun j => eqs (idx j).1
  have hseries' : pointCountSeries eqs = pointCountSeries eqs' := by
    unfold pointCountSeries
    congr 1
    funext m
    congr 1
    unfold extensionPointCount
    refine Nat.card_congr (Equiv.subtypeEquivRight (α := Fin n → AlgebraicClosure K) fun x => ?_)
    constructor
    · rintro ⟨hfrob, hsol⟩
      exact ⟨hfrob, fun j => hsol (idx j).1⟩
    · rintro ⟨hfrob, hsol⟩
      refine ⟨hfrob, fun j => ?_⟩
      by_cases hj : eqs j = 0
      · simp [hj]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hback := hsol (idx.symm ⟨j, hjS⟩)
        simpa [eqs'] using hback
  rw [hseries']
  have hdeg'_pos : ∀ j : Fin r', 1 ≤ (eqs' j).totalDegree := by
    intro j
    have hne : eqs' j ≠ 0 := (Finset.mem_filter.mp (idx j).2).2
    have h0 : (eqs' j).totalDegree ≠ 0 := fun h0 => hne (hconst (idx j).1 h0)
    omega
  have hdeg'_le : ∀ j : Fin r', (eqs' j).totalDegree ≤ d := fun j => hdegK (idx j).1
  set d' : ℕ := Finset.univ.sup (fun j : Fin r' => (eqs' j).totalDegree)
  have hmax : ∃ j : Fin r', (eqs' j).totalDegree = d' := by
    have huniv : (Finset.univ : Finset (Fin r')).Nonempty :=
      ⟨⟨0, hr'_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv
      (fun j : Fin r' => (eqs' j).totalDegree)
    exact ⟨j, hj.symm⟩
  have hd'_pos : 0 < d' := by
    obtain ⟨j, hj⟩ := hmax
    have := hdeg'_pos j
    omega
  have hd'_le : d' ≤ d := Finset.sup_le fun j _ => hdeg'_le j
  have hdeg'' : ∀ j : Fin r', 1 ≤ (eqs' j).totalDegree ∧ (eqs' j).totalDegree ≤ d' :=
    fun j => ⟨hdeg'_pos j, Finset.le_sup (f := fun l : Fin r' => (eqs' l).totalDegree)
      (Finset.mem_univ j)⟩
  have hbound_mono :
      3 ^ r' * (n + r' - 1).choose (r' - 1) * (2 * d' + 1) ^ n ≤
        3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n :=
    le_trans (bound_mono_d hd'_le) (bound_mono_r hr'_pos hr'_le)
  -- Step 6: Split between `H1` (`n = 1 ∨ d' = 1`) and `H2` (`2 ≤ n ∧ 2 ≤ d'`).
  by_cases hcase : n = 1 ∨ d' = 1
  · obtain ⟨P, Q, hP, hQ, hPQdeg, hPQeq⟩ := h1 K n r' d' hn hr'_pos hd'_pos hcase eqs' hdeg''
    refine ⟨P, Q, hP, hQ, le_trans hPQdeg (le_trans ?_ hbound_mono), hPQeq⟩
    by_cases hd1 : d' = 1
    · simp only [hd1, ↓reduceIte]
      exact one_le_bound hr'_pos
    · simp only [hd1, ↓reduceIte]
      have hn1 : n = 1 := hcase.resolve_right hd1
      subst hn1
      exact d_le_bound_of_n_eq_one hr'_pos
  · push Not at hcase
    have hn2 : 2 ≤ n := by omega
    have hd2 : 2 ≤ d' := by omega
    obtain ⟨P, Q, hP, hQ, hPQdeg, hPQeq⟩ := h2 K n r' d' hn2 hr'_pos hd2 eqs' hdeg'' hmax
    exact ⟨P, Q, hP, hQ, le_trans hPQdeg hbound_mono, hPQeq⟩

end OMA.R_arxiv_2501_12623_R1
