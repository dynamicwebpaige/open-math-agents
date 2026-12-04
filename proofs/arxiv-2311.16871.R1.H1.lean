import OMAReductions.R_arxiv_2311_16871_R1

-- Proof of step H1 of reduction R1 of arxiv-2311.16871
-- Credit: @dynamicwebpaige
-- Proves the uniform Jarník conic theorem (d = 2, ε ≥ 2/3) with explicit uniform constant
-- C = 40 via pure algebraic convexity on quadratic branches and Jarník's lattice-arc bound.

namespace JarnikConicH1

/-- Any degree-2 plane polynomial over `ℤ` expands into its 6 coefficients, and its
degree-2 homogeneous part over `ℚ` is the corresponding binary quadratic form. -/
lemma quadratic_expansion (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree = 2) :
    let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
    let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let m00 : Fin 2 →₀ ℕ := 0
    let a := f.coeff m20
    let b := f.coeff m11
    let c := f.coeff m02
    let u := f.coeff m10
    let v := f.coeff m01
    let w := f.coeff m00
    (∀ x y : ℤ, MvPolynomial.eval ![x, y] f =
      a * x ^ 2 + b * x * y + c * y ^ 2 + u * x + v * y + w) ∧
    MvPolynomial.homogeneousComponent 2 (f.map (Int.castRingHom ℚ)) =
      MvPolynomial.C (a : ℚ) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (b : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (c : ℚ) * MvPolynomial.X 1 ^ 2 := by
  intro m20 m11 m02 m10 m01 m00 a b c u v w
  have hm_class : ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 ≤ 2 →
      m ∈ ({m20, m11, m02, m10, m01, m00} : Finset (Fin 2 →₀ ℕ)) := by
    intro m hm
    have h0 : m 0 ≤ 2 := by omega
    have h1 : m 1 ≤ 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases hm0 : m 0 <;> interval_cases hm1 : m 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [m00, hm0, hm1])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [m01, hm0, hm1])))))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [m02, hm0, hm1])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [m10, hm0, hm1]))))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [m11, hm0, hm1]))
    · omega
    · exact Or.inl (by ext i; fin_cases i <;> simp [m20, hm0, hm1])
    · omega
    · omega
  have hne : m20 ≠ m11 ∧ m20 ≠ m02 ∧ m20 ≠ m10 ∧ m20 ≠ m01 ∧ m20 ≠ m00 ∧
      m11 ≠ m02 ∧ m11 ≠ m10 ∧ m11 ≠ m01 ∧ m11 ≠ m00 ∧
      m02 ≠ m10 ∧ m02 ≠ m01 ∧ m02 ≠ m00 ∧
      m10 ≠ m01 ∧ m10 ≠ m00 ∧ m01 ≠ m00 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := congrArg (fun t : Fin 2 →₀ ℕ => t 0) h
      have h1 := congrArg (fun t : Fin 2 →₀ ℕ => t 1) h
      simp [m20, m11, m02, m10, m01, m00] at h0 h1
  have hsub : f.support ⊆ ({m20, m11, m02, m10, m01, m00} : Finset (Fin 2 →₀ ℕ)) := by
    intro m hm
    have hle : m.sum (fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
    rw [hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    exact hm_class m hle
  have hf_sum : f = MvPolynomial.monomial m20 a + MvPolynomial.monomial m11 b +
      MvPolynomial.monomial m02 c + MvPolynomial.monomial m10 u +
      MvPolynomial.monomial m01 v + MvPolynomial.monomial m00 w := by
    have h1 : f = ∑ m ∈ ({m20, m11, m02, m10, m01, m00} : Finset (Fin 2 →₀ ℕ)),
        MvPolynomial.monomial m (f.coeff m) := by
      conv_lhs => rw [f.as_sum]
      refine Finset.sum_subset hsub ?_
      intro m _ hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
    rw [h1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
      hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2, or_self, not_false_eq_true]
    change MvPolynomial.monomial m20 a + (MvPolynomial.monomial m11 b +
      (MvPolynomial.monomial m02 c + (MvPolynomial.monomial m10 u +
      (MvPolynomial.monomial m01 v + MvPolynomial.monomial m00 w)))) = _
    ring
  constructor
  · intro x y
    rw [hf_sum]
    simp only [map_add, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [m20, m11, m02, m10, m01, m00]
    ring
  · let lead := MvPolynomial.homogeneousComponent 2 (f.map (Int.castRingHom ℚ))
    change lead = _
    have hlead_sub : lead.support ⊆ ({m20, m11, m02} : Finset (Fin 2 →₀ ℕ)) := by
      intro m hm
      have hne0 : lead.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [show lead.coeff m = if Finsupp.degree m = 2 then (f.map (Int.castRingHom ℚ)).coeff m else 0 by
        simp [lead, MvPolynomial.coeff_homogeneousComponent]] at hne0
      split_ifs at hne0 with hmd
      · have hsum : m 0 + m 1 = 2 := by
          have h1 : Finsupp.degree m = ∑ i : Fin 2, m i := by
            change ∑ i ∈ m.support, m i = ∑ i : Fin 2, m i
            exact Finset.sum_subset (Finset.subset_univ _)
              (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
          rw [Fin.sum_univ_two] at h1
          omega
        have h0 : m 0 ≤ 2 := by omega
        have h1 : m 1 ≤ 2 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        interval_cases hm0 : m 0 <;> interval_cases hm1 : m 1
        · omega
        · omega
        · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [m02, hm0, hm1]))
        · omega
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [m11, hm0, hm1]))
        · omega
        · exact Or.inl (by ext i; fin_cases i <;> simp [m20, hm0, hm1])
        · omega
        · omega
      · exact absurd rfl hne0
    have hlead_sum : lead = ∑ m ∈ ({m20, m11, m02} : Finset (Fin 2 →₀ ℕ)),
        MvPolynomial.monomial m (lead.coeff m) := by
      conv_lhs => rw [lead.as_sum]
      refine Finset.sum_subset hlead_sub ?_
      intro m _ hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
    rw [hlead_sum]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne.1, hne.2.1, hne.2.2.2.2.2.1, or_self, not_false_eq_true]
    have hdeg_eq : ∀ m : Fin 2 →₀ ℕ, Finsupp.degree m = m 0 + m 1 := by
      intro m
      have h1 : Finsupp.degree m = ∑ i : Fin 2, m i := by
        change ∑ i ∈ m.support, m i = ∑ i : Fin 2, m i
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      rwa [Fin.sum_univ_two] at h1
    have hc20 : lead.coeff m20 = (a : ℚ) := by
      have hdeg20 : Finsupp.degree m20 = 2 := by rw [hdeg_eq]; simp [m20]
      simp [lead, MvPolynomial.coeff_homogeneousComponent, hdeg20, MvPolynomial.coeff_map, a]
    have hc11 : lead.coeff m11 = (b : ℚ) := by
      have hdeg11 : Finsupp.degree m11 = 2 := by rw [hdeg_eq]; simp [m11]
      simp [lead, MvPolynomial.coeff_homogeneousComponent, hdeg11, MvPolynomial.coeff_map, b]
    have hc02 : lead.coeff m02 = (c : ℚ) := by
      have hdeg02 : Finsupp.degree m02 = 2 := by rw [hdeg_eq]; simp [m02]
      simp [lead, MvPolynomial.coeff_homogeneousComponent, hdeg02, MvPolynomial.coeff_map, c]
    rw [hc20, hc11, hc02]
    simp only [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [m20, m11, m02]
    ring

/-- If the binary quadratic form `a X^2 + b X Y + c Y^2` has no rational linear factor,
then `a ≠ 0`, `c ≠ 0`, and its discriminant `b^2 - 4 a c` is not a square in `ℚ`. -/
lemma quadratic_lead_notsq (a b c : ℤ)
    (hnolin : ¬ ∃ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = 1 ∧
      g ∣ (MvPolynomial.C (a : ℚ) * MvPolynomial.X 0 ^ 2 +
           MvPolynomial.C (b : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
           MvPolynomial.C (c : ℚ) * MvPolynomial.X 1 ^ 2)) :
    a ≠ 0 ∧ c ≠ 0 ∧ ∀ q : ℚ, q ^ 2 ≠ ((b ^ 2 - 4 * a * c : ℤ) : ℚ) := by
  have ha : a ≠ 0 := by
    intro ha0
    apply hnolin
    refine ⟨MvPolynomial.X (1 : Fin 2), MvPolynomial.totalDegree_X (1 : Fin 2), ?_⟩
    refine ⟨MvPolynomial.C (b : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (c : ℚ) * MvPolynomial.X 1, ?_⟩
    simp only [ha0, Int.cast_zero, map_zero, zero_mul, zero_add]
    ring
  have hc : c ≠ 0 := by
    intro hc0
    apply hnolin
    refine ⟨MvPolynomial.X (0 : Fin 2), MvPolynomial.totalDegree_X (0 : Fin 2), ?_⟩
    refine ⟨MvPolynomial.C (a : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (b : ℚ) * MvPolynomial.X 1, ?_⟩
    simp only [hc0, Int.cast_zero, map_zero, zero_mul, add_zero]
    ring
  refine ⟨ha, hc, ?_⟩
  intro q hq
  apply hnolin
  let g₁ : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (2 * (c : ℚ)) * MvPolynomial.X 1 +
    MvPolynomial.C ((b : ℚ) + q) * MvPolynomial.X 0
  let g₂ : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (2 * (c : ℚ)) * MvPolynomial.X 1 +
    MvPolynomial.C ((b : ℚ) - q) * MvPolynomial.X 0
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have h4c : 4 * (c : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hcQ
  have h2c : 2 * (c : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hcQ
  have hdeg_le : g₁.totalDegree ≤ 1 := by
    have h1 : (MvPolynomial.C (2 * (c : ℚ)) * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
      calc _ ≤ (MvPolynomial.C (2 * (c : ℚ))).totalDegree +
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    have h0 : (MvPolynomial.C ((b : ℚ) + q) * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 := by
      calc _ ≤ (MvPolynomial.C ((b : ℚ) + q)).totalDegree +
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h0)
  have hdeg_ge : 1 ≤ g₁.totalDegree := by
    have hcoeff : g₁.coeff (Finsupp.single (1 : Fin 2) 1) = 2 * (c : ℚ) := by
      have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h
        have h0 := congrArg (fun t : Fin 2 →₀ ℕ => t 0) h
        simp at h0
      simp only [g₁, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_true, hne01.symm, ite_false, mul_one, mul_zero, add_zero]
    have hmem : Finsupp.single (1 : Fin 2) 1 ∈ g₁.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact h2c
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [Finsupp.sum_single_index] using hle
  refine ⟨g₁, le_antisymm hdeg_le hdeg_ge, ?_⟩
  refine ⟨MvPolynomial.C ((4 * (c : ℚ))⁻¹) * g₂, ?_⟩
  have hq' : ((b : ℚ) + q) * ((b : ℚ) - q) = 4 * (a : ℚ) * (c : ℚ) := by
    push_cast at hq
    linarith
  have hcoeff0 : (4 * (c : ℚ))⁻¹ * ((b : ℚ) + q) * ((b : ℚ) - q) = (a : ℚ) := by
    calc (4 * (c : ℚ))⁻¹ * ((b : ℚ) + q) * ((b : ℚ) - q)
        = (4 * (c : ℚ))⁻¹ * (((b : ℚ) + q) * ((b : ℚ) - q)) := by ring
      _ = (4 * (c : ℚ))⁻¹ * (4 * (a : ℚ) * (c : ℚ)) := by rw [hq']
      _ = (a : ℚ) := by field_simp
  have hcoeff1 : (4 * (c : ℚ))⁻¹ *
      (2 * (c : ℚ) * ((b : ℚ) - q) + 2 * (c : ℚ) * ((b : ℚ) + q)) = (b : ℚ) := by
    field_simp
    ring
  have hcoeff2 : (4 * (c : ℚ))⁻¹ * (2 * (c : ℚ) * (2 * (c : ℚ))) = (c : ℚ) := by
    field_simp
    ring
  symm
  calc g₁ * (MvPolynomial.C ((4 * (c : ℚ))⁻¹) * g₂)
      = MvPolynomial.C ((4 * (c : ℚ))⁻¹ * ((b : ℚ) + q) * ((b : ℚ) - q)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((4 * (c : ℚ))⁻¹ *
          (2 * (c : ℚ) * ((b : ℚ) - q) + 2 * (c : ℚ) * ((b : ℚ) + q))) *
          MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C ((4 * (c : ℚ))⁻¹ * (2 * (c : ℚ) * (2 * (c : ℚ)))) *
          MvPolynomial.X 1 ^ 2 := by
        simp only [g₁, g₂, map_mul, map_add]
        ring
    _ = MvPolynomial.C (a : ℚ) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (b : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (c : ℚ) * MvPolynomial.X 1 ^ 2 := by
        rw [hcoeff0, hcoeff1, hcoeff2]

/-- In the degenerate case `D = 4 Δ γ - β^2 = 0`, because `Δ` is not a rational square,
the conic has at most one integral point. -/
lemma degenerate_unique (a b c u v w : ℤ) (hc : c ≠ 0)
    (hnotsq : ∀ q : ℚ, q ^ 2 ≠ ((b ^ 2 - 4 * a * c : ℤ) : ℚ))
    (hD : 4 * (b ^ 2 - 4 * a * c) * (v ^ 2 - 4 * c * w) - (2 * b * v - 4 * c * u) ^ 2 = 0)
    (x₁ y₁ x₂ y₂ : ℤ)
    (h1 : a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 + u * x₁ + v * y₁ + w = 0)
    (h2 : a * x₂ ^ 2 + b * x₂ * y₂ + c * y₂ ^ 2 + u * x₂ + v * y₂ + w = 0) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  set Δ : ℤ := b ^ 2 - 4 * a * c
  set β : ℤ := 2 * b * v - 4 * c * u
  have hΔ : Δ ≠ 0 := by
    intro h0
    have := hnotsq 0
    simp [Δ, h0] at this
  have hpoint : ∀ x y : ℤ,
      a * x ^ 2 + b * x * y + c * y ^ 2 + u * x + v * y + w = 0 →
      2 * Δ * x + β = 0 ∧ 2 * c * y + b * x + v = 0 := by
    intro x y hxy
    set Z : ℤ := 2 * c * y + b * x + v
    set X : ℤ := 2 * Δ * x + β
    have hid : 4 * Δ * Z ^ 2 = X ^ 2 := by
      linear_combination 16 * c * Δ * hxy + hD
    have hZ0 : Z = 0 := by
      by_contra hZne
      have hZneQ : (Z : ℚ) ≠ 0 := by exact_mod_cast hZne
      have h2Z : 2 * (Z : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hZneQ
      have hidQ : 4 * (Δ : ℚ) * (Z : ℚ) ^ 2 = (X : ℚ) ^ 2 := by exact_mod_cast hid
      apply hnotsq ((X : ℚ) / (2 * (Z : ℚ)))
      field_simp
      linarith
    have hX2 : X ^ 2 = 0 := by
      rw [hZ0] at hid
      linarith
    have hX0 : X = 0 := by nlinarith
    exact ⟨hX0, hZ0⟩
  obtain ⟨hX1, hZ1⟩ := hpoint x₁ y₁ h1
  obtain ⟨hX2, hZ2⟩ := hpoint x₂ y₂ h2
  have hx : x₁ = x₂ := by
    have : 2 * Δ * (x₁ - x₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · omega
  have hy : y₁ = y₂ := by
    rw [hx] at hZ1
    have : 2 * c * (y₁ - y₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · omega
  exact ⟨hx, hy⟩

/-- Pure integer algebraic convexity identity on a conic branch:
for `z_i ≥ 0` with `z_i^2 = Δ x_i^2 + β x_i + γ` and `4 Δ z_i^2 = X_i^2 + D`,
the determinant `det_z = (x₂ - x₁)(z₃ - z₂) - (x₃ - x₂)(z₂ - z₁)` has constant strict sign
determined solely by `(Δ, D)` (and on a fixed sign of `X` when `Δ > 0, D < 0`). -/
lemma algebraic_det_z_sign (Δ β γ : ℤ) (hΔ : Δ ≠ 0)
    (hD : 4 * Δ * γ - β ^ 2 ≠ 0)
    (x₁ x₂ x₃ z₁ z₂ z₃ : ℤ)
    (hx12 : x₁ < x₂) (hx23 : x₂ < x₃)
    (hz1 : 0 ≤ z₁) (hz2 : 0 ≤ z₂) (hz3 : 0 ≤ z₃)
    (hq1 : z₁ ^ 2 = Δ * x₁ ^ 2 + β * x₁ + γ)
    (hq2 : z₂ ^ 2 = Δ * x₂ ^ 2 + β * x₂ + γ)
    (hq3 : z₃ ^ 2 = Δ * x₃ ^ 2 + β * x₃ + γ)
    (hXsame : 0 ≤ (2 * Δ * x₁ + β) * (2 * Δ * x₃ + β)) :
    let det_z := (x₂ - x₁) * (z₃ - z₂) - (x₃ - x₂) * (z₂ - z₁)
    if 0 < Δ ∧ 0 < 4 * Δ * γ - β ^ 2 then 0 < det_z else det_z < 0 := by
  intro det_z
  set D : ℤ := 4 * Δ * γ - β ^ 2
  set X₁ : ℤ := 2 * Δ * x₁ + β
  set X₃ : ℤ := 2 * Δ * x₃ + β
  set L : ℤ := (x₂ - x₁) * z₃ + (x₃ - x₂) * z₁
  set R : ℤ := (x₃ - x₁) * z₂
  have hdet_eq : det_z = L - R := by
    simp only [det_z, L, R]
    ring
  have hL_nonneg : 0 ≤ L :=
    add_nonneg (mul_nonneg (by omega) hz3) (mul_nonneg (by omega) hz1)
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (by omega) hz2
  have hR2L2 : R ^ 2 - L ^ 2 =
      (x₂ - x₁) * (x₃ - x₂) * ((z₃ - z₁) ^ 2 - Δ * (x₃ - x₁) ^ 2) := by
    have h1 : R ^ 2 - L ^ 2 -
        (x₂ - x₁) * (x₃ - x₂) * ((z₃ - z₁) ^ 2 - Δ * (x₃ - x₁) ^ 2) =
        (x₃ - x₁) ^ 2 * (z₂ ^ 2 - (Δ * x₂ ^ 2 + β * x₂ + γ)) -
        (x₂ - x₁) * (x₃ - x₁) * (z₃ ^ 2 - (Δ * x₃ ^ 2 + β * x₃ + γ)) -
        (x₃ - x₂) * (x₃ - x₁) * (z₁ ^ 2 - (Δ * x₁ ^ 2 + β * x₁ + γ)) := by
      simp only [L, R]
      ring
    rw [hq1, hq2, hq3] at h1
    linarith
  have hpos_fac : 0 < (x₂ - x₁) * (x₃ - x₂) := mul_pos (by omega) (by omega)
  have h4z1 : 4 * Δ * z₁ ^ 2 = X₁ ^ 2 + D := by
    linear_combination 4 * Δ * hq1
  have h4z3 : 4 * Δ * z₃ ^ 2 = X₃ ^ 2 + D := by
    linear_combination 4 * Δ * hq3
  have h4fac : 4 * Δ * ((z₃ - z₁) ^ 2 - Δ * (x₃ - x₁) ^ 2) =
      2 * (X₁ * X₃ + D - 4 * Δ * z₁ * z₃) := by
    linear_combination h4z1 + h4z3
  have hsq_id : (X₁ * X₃ + D) ^ 2 - (4 * Δ * z₁ * z₃) ^ 2 = -D * (X₃ - X₁) ^ 2 := by
    have : (4 * Δ * z₁ * z₃) ^ 2 = (4 * Δ * z₁ ^ 2) * (4 * Δ * z₃ ^ 2) := by ring
    rw [this, h4z1, h4z3]
    ring
  have hXdiff_sq : 0 < (X₃ - X₁) ^ 2 := by
    have hne : X₃ - X₁ ≠ 0 := by
      have heq : X₃ - X₁ = 2 * Δ * (x₃ - x₁) := by simp only [X₁, X₃]; ring
      rw [heq]
      have hx13 : x₃ - x₁ ≠ 0 := by omega
      exact mul_ne_zero (mul_ne_zero (by norm_num) hΔ) hx13
    exact sq_pos_of_ne_zero hne
  split_ifs with hcase
  · rcases hcase with ⟨hΔpos, hDpos⟩
    have hlt_core : X₁ * X₃ + D < 4 * Δ * z₁ * z₃ := by
      have h4z_nonneg : 0 ≤ 4 * Δ * z₁ * z₃ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hΔpos)) hz1) hz3
      by_cases hsign : X₁ * X₃ + D < 0
      · linarith
      · have hsign' : 0 ≤ X₁ * X₃ + D := not_lt.mp hsign
        have hprod_pos : 0 < D * (X₃ - X₁) ^ 2 := mul_pos hDpos hXdiff_sq
        have hsq_lt : (X₁ * X₃ + D) ^ 2 < (4 * Δ * z₁ * z₃) ^ 2 := by
          linarith [hsq_id, hprod_pos]
        nlinarith only [hsign', h4z_nonneg, hsq_lt]
    have hfac_neg : (z₃ - z₁) ^ 2 - Δ * (x₃ - x₁) ^ 2 < 0 := by
      nlinarith only [hΔpos, h4fac, hlt_core]
    have hR2_lt_L2 : R ^ 2 < L ^ 2 := by
      nlinarith only [hR2L2, hpos_fac, hfac_neg]
    nlinarith only [hdet_eq, hL_nonneg, hR_nonneg, hR2_lt_L2]
  · have hfac_pos : 0 < (z₃ - z₁) ^ 2 - Δ * (x₃ - x₁) ^ 2 := by
      by_cases hΔneg : Δ < 0
      · have hx13 : 0 < (x₃ - x₁) ^ 2 := sq_pos_of_ne_zero (by omega)
        have hsqz : 0 ≤ (z₃ - z₁) ^ 2 := sq_nonneg (z₃ - z₁)
        nlinarith only [hΔneg, hx13, hsqz]
      · have hΔpos : 0 < Δ := by omega
        have hDneg : D < 0 := by
          have : ¬ (0 < D) := fun h => hcase ⟨hΔpos, h⟩
          omega
        have hX1_ge : -D ≤ X₁ ^ 2 := by
          have hnn : 0 ≤ 4 * Δ * z₁ ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hΔpos)) (sq_nonneg z₁)
          linarith [h4z1, hnn]
        have hX3_ge : -D ≤ X₃ ^ 2 := by
          have hnn : 0 ≤ 4 * Δ * z₃ ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hΔpos)) (sq_nonneg z₃)
          linarith [h4z3, hnn]
        have hsq : (-D) ^ 2 ≤ (X₁ * X₃) ^ 2 := by
          have hmul : (-D) * (-D) ≤ X₁ ^ 2 * X₃ ^ 2 :=
            mul_le_mul hX1_ge hX3_ge (by omega) (sq_nonneg X₁)
          have hl : (-D) ^ 2 = (-D) * (-D) := by ring
          have hr : (X₁ * X₃) ^ 2 = X₁ ^ 2 * X₃ ^ 2 := by ring
          linarith
        have hXprod_ge : -D ≤ X₁ * X₃ := by
          nlinarith only [hDneg, hXsame, hsq]
        have hsum_nonneg : 0 ≤ X₁ * X₃ + D := by linarith
        have h4z_nonneg : 0 ≤ 4 * Δ * z₁ * z₃ :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hΔpos)) hz1) hz3
        have hprod_pos : 0 < -D * (X₃ - X₁) ^ 2 := mul_pos (by omega) hXdiff_sq
        have hsq_gt : (4 * Δ * z₁ * z₃) ^ 2 < (X₁ * X₃ + D) ^ 2 := by
          linarith [hsq_id, hprod_pos]
        have hgt_core : 4 * Δ * z₁ * z₃ < X₁ * X₃ + D := by
          nlinarith only [hsum_nonneg, h4z_nonneg, hsq_gt]
        nlinarith only [hΔpos, h4fac, hgt_core]
    have hL2_lt_R2 : L ^ 2 < R ^ 2 := by
      nlinarith only [hR2L2, hpos_fac, hfac_pos]
    nlinarith only [hdet_eq, hL_nonneg, hR_nonneg, hL2_lt_R2]

/-- On each of the four `(sZ, sX)` branches of a non-degenerate conic (`D ≠ 0`),
`x` uniquely determines `y`, and the branch is either strictly convex everywhere
or strictly concave everywhere. -/
lemma branch_structure (a b c u v w : ℤ) (hc : c ≠ 0)
    (hΔ : b ^ 2 - 4 * a * c ≠ 0)
    (hD : 4 * (b ^ 2 - 4 * a * c) * (v ^ 2 - 4 * c * w) - (2 * b * v - 4 * c * u) ^ 2 ≠ 0)
    (sZ sX : Bool) :
    let Δ := b ^ 2 - 4 * a * c
    let β := 2 * b * v - 4 * c * u
    let Z : ℤ → ℤ → ℤ := fun x y => 2 * c * y + b * x + v
    let X : ℤ → ℤ := fun x => 2 * Δ * x + β
    let InBranch : ℤ → ℤ → Prop := fun x y =>
      a * x ^ 2 + b * x * y + c * y ^ 2 + u * x + v * y + w = 0 ∧
      (if sZ then 0 ≤ Z x y else Z x y < 0) ∧
      (if sX then 0 ≤ X x else X x < 0)
    (∀ x y₁ y₂, InBranch x y₁ → InBranch x y₂ → y₁ = y₂) ∧
    ((∀ x₁ y₁ x₂ y₂ x₃ y₃, InBranch x₁ y₁ → InBranch x₂ y₂ → InBranch x₃ y₃ →
        x₁ < x₂ → x₂ < x₃ → (x₂ - x₁) * (y₃ - y₂) > (x₃ - x₂) * (y₂ - y₁)) ∨
     (∀ x₁ y₁ x₂ y₂ x₃ y₃, InBranch x₁ y₁ → InBranch x₂ y₂ → InBranch x₃ y₃ →
        x₁ < x₂ → x₂ < x₃ → (x₂ - x₁) * (y₃ - y₂) < (x₃ - x₂) * (y₂ - y₁))) := by
  intro Δ β Z X InBranch
  set γ : ℤ := v ^ 2 - 4 * c * w
  have hsq : ∀ x y : ℤ,
      a * x ^ 2 + b * x * y + c * y ^ 2 + u * x + v * y + w = 0 →
      (Z x y) ^ 2 = Δ * x ^ 2 + β * x + γ := by
    intro x y hxy
    linear_combination 4 * c * hxy
  constructor
  · intro x y₁ y₂ hb1 hb2
    have hz1 := hsq x y₁ hb1.1
    have hz2 := hsq x y₂ hb2.1
    have hZeq : Z x y₁ = Z x y₂ := by
      have h1 := hb1.2.1
      have h2 := hb2.2.1
      cases sZ
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        nlinarith only [hz1, hz2, h1, h2]
      · simp only [↓reduceIte] at h1 h2
        nlinarith only [hz1, hz2, h1, h2]
    have hmul : 2 * c * (y₁ - y₂) = 0 := by
      simp only [Z] at hZeq
      linarith
    rcases mul_eq_zero.mp hmul with h | h
    · omega
    · omega
  · have hdet_rel : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
        let z₁ := if sZ then Z x₁ y₁ else -(Z x₁ y₁)
        let z₂ := if sZ then Z x₂ y₂ else -(Z x₂ y₂)
        let z₃ := if sZ then Z x₃ y₃ else -(Z x₃ y₃)
        2 * c * ((x₂ - x₁) * (y₃ - y₂) - (x₃ - x₂) * (y₂ - y₁)) =
          (if sZ then 1 else -1) * ((x₂ - x₁) * (z₃ - z₂) - (x₃ - x₂) * (z₂ - z₁)) := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ z₁ z₂ z₃
      cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte, z₁, z₂, z₃, Z] <;> ring
    have hcore : ∀ x₁ y₁ x₂ y₂ x₃ y₃, InBranch x₁ y₁ → InBranch x₂ y₂ → InBranch x₃ y₃ →
        x₁ < x₂ → x₂ < x₃ →
        let z₁ := if sZ then Z x₁ y₁ else -(Z x₁ y₁)
        let z₂ := if sZ then Z x₂ y₂ else -(Z x₂ y₂)
        let z₃ := if sZ then Z x₃ y₃ else -(Z x₃ y₃)
        let det_z := (x₂ - x₁) * (z₃ - z₂) - (x₃ - x₂) * (z₂ - z₁)
        if 0 < Δ ∧ 0 < 4 * Δ * γ - β ^ 2 then 0 < det_z else det_z < 0 := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
      have hz1 : 0 ≤ (if sZ then Z x₁ y₁ else -(Z x₁ y₁)) := by
        have h := hb1.2.1
        cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
      have hz2 : 0 ≤ (if sZ then Z x₂ y₂ else -(Z x₂ y₂)) := by
        have h := hb2.2.1
        cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
      have hz3 : 0 ≤ (if sZ then Z x₃ y₃ else -(Z x₃ y₃)) := by
        have h := hb3.2.1
        cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
      have hq1 : (if sZ then Z x₁ y₁ else -(Z x₁ y₁)) ^ 2 = Δ * x₁ ^ 2 + β * x₁ + γ := by
        cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq] <;> exact hsq x₁ y₁ hb1.1
      have hq2 : (if sZ then Z x₂ y₂ else -(Z x₂ y₂)) ^ 2 = Δ * x₂ ^ 2 + β * x₂ + γ := by
        cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq] <;> exact hsq x₂ y₂ hb2.1
      have hq3 : (if sZ then Z x₃ y₃ else -(Z x₃ y₃)) ^ 2 = Δ * x₃ ^ 2 + β * x₃ + γ := by
        cases sZ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq] <;> exact hsq x₃ y₃ hb3.1
      have hXsame : 0 ≤ (2 * Δ * x₁ + β) * (2 * Δ * x₃ + β) := by
        have h1 := hb1.2.2
        have h3 := hb3.2.2
        cases sX <;> simp only [Bool.false_eq_true, ↓reduceIte, X] at h1 h3 <;> nlinarith only [h1, h3]
      exact algebraic_det_z_sign Δ β γ hΔ hD x₁ x₂ x₃ _ _ _ hx12 hx23 hz1 hz2 hz3 hq1 hq2 hq3 hXsame
    by_cases hpos_det : 0 < Δ ∧ 0 < 4 * Δ * γ - β ^ 2
    · rcases lt_or_gt_of_ne hc with hcneg | hcpos <;> cases sZ
      · left
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, and_self, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [Bool.false_eq_true, ↓reduceIte] at hrel hdz
        nlinarith only [hcneg, hdz, hrel]
      · right
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, and_self, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [↓reduceIte] at hrel hdz
        nlinarith only [hcneg, hdz, hrel]
      · right
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, and_self, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [Bool.false_eq_true, ↓reduceIte] at hrel hdz
        nlinarith only [hcpos, hdz, hrel]
      · left
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, and_self, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [↓reduceIte] at hrel hdz
        nlinarith only [hcpos, hdz, hrel]
    · rcases lt_or_gt_of_ne hc with hcneg | hcpos <;> cases sZ
      · right
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [Bool.false_eq_true, ↓reduceIte] at hrel hdz
        nlinarith only [hcneg, hdz, hrel]
      · left
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [↓reduceIte] at hrel hdz
        nlinarith only [hcneg, hdz, hrel]
      · left
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [Bool.false_eq_true, ↓reduceIte] at hrel hdz
        nlinarith only [hcpos, hdz, hrel]
      · right
        intro x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        have hdz := hcore x₁ y₁ x₂ y₂ x₃ y₃ hb1 hb2 hb3 hx12 hx23
        simp only [hpos_det, ↓reduceIte] at hdz
        have hrel := hdet_rel x₁ y₁ x₂ y₂ x₃ y₃
        simp only [↓reduceIte] at hrel hdz
        nlinarith only [hcpos, hdz, hrel]

/-- Telescoping sum of consecutive differences on `Fin (m + 1)`. -/
lemma sum_fin_succ_sub {m : ℕ} (f : Fin (m + 1) → ℤ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have hrew : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fin.succ_castSucc]
    rw [hrew, h1, Fin.castSucc_zero, Fin.succ_last]
    ring

/-- If every step strictly increases between `a` and `b`, then `y a < y b`. -/
lemma strict_inc_of_pos_steps {m : ℕ} (y : Fin (m + 1) → ℤ)
    (a b : Fin (m + 1)) (hab : a < b)
    (hpos : ∀ i : Fin m, a.val ≤ i.val → i.val < b.val → y i.castSucc < y i.succ) :
    y a < y b := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + (d + 1) :=
    ⟨b.val - a.val - 1, by have : a.val < b.val := hab; omega⟩
  clear hab
  induction d generalizing b with
  | zero =>
    have hlt : a.val < m := by omega
    let i : Fin m := ⟨a.val, hlt⟩
    have hi1 : i.castSucc = a := Fin.ext rfl
    have hi2 : i.succ = b := Fin.ext (by simp [i]; omega)
    have hstep := hpos i (le_refl _) (by simp [i]; omega)
    rwa [hi1, hi2] at hstep
  | succ d ih =>
    have hmid_lt : a.val + (d + 1) < m + 1 := by omega
    let mid : Fin (m + 1) := ⟨a.val + (d + 1), hmid_lt⟩
    have h1 : y a < y mid := ih mid (by
      intro i hia him
      exact hpos i hia (by simp [mid] at him; omega)) (by simp [mid])
    have hlt : mid.val < m := by simp [mid]; omega
    let i : Fin m := ⟨mid.val, hlt⟩
    have hi1 : i.castSucc = mid := Fin.ext rfl
    have hi2 : i.succ = b := Fin.ext (by simp [i, mid]; omega)
    have h2 : y mid < y b := by
      have hstep := hpos i (by simp [i, mid]) (by simp [i, mid]; omega)
      rwa [hi1, hi2] at hstep
    omega

/-- Jarník's elementary lattice-arc bound: any strictly convex sequence of `n` lattice points
in `[-N, N]^2` (with `N ≤ B` and `1 ≤ B`) has cardinality `n ≤ 10 * B ^ (2 / 3)`. -/
lemma jarnik_convex_arc_bound {n N : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (hNB : (N : ℝ) ≤ B)
    (x y : Fin n → ℤ)
    (hx_mono : StrictMono x)
    (hbox : ∀ i : Fin n, -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ) ∧ -(N : ℤ) ≤ y i ∧ y i ≤ (N : ℤ))
    (hconv : ∀ i j k : Fin n, i < j → j < k →
      (x j - x i) * (y k - y j) > (x k - x j) * (y j - y i)) :
    (n : ℝ) ≤ 10 * B ^ ((2 : ℝ) / 3) := by
  have hBpos : 0 < B := by linarith
  have hB23_ge1 : (1 : ℝ) ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
  rcases n with _ | m
  · simp only [Nat.cast_zero]
    linarith
  let dx : Fin m → ℤ := fun i => x i.succ - x i.castSucc
  let dy : Fin m → ℤ := fun i => y i.succ - y i.castSucc
  have hdx_pos : ∀ i : Fin m, 0 < dx i := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_mono (by simp [Fin.lt_def])
    simp only [dx]
    omega
  let slope : Fin m → ℚ := fun i => (dy i : ℚ) / (dx i : ℚ)
  have hslope_step : ∀ k : ℕ, ∀ hk : k + 1 < m,
      slope ⟨k, by omega⟩ < slope ⟨k + 1, hk⟩ := by
    intro k hk
    let i0 : Fin (m + 1) := ⟨k, by omega⟩
    let i1 : Fin (m + 1) := ⟨k + 1, by omega⟩
    let i2 : Fin (m + 1) := ⟨k + 2, by omega⟩
    have hc := hconv i0 i1 i2 (by simp [i0, i1, Fin.lt_def]) (by simp [i1, i2, Fin.lt_def])
    have hd0 : 0 < (dx ⟨k, by omega⟩ : ℚ) := by exact_mod_cast hdx_pos ⟨k, by omega⟩
    have hd1 : 0 < (dx ⟨k + 1, hk⟩ : ℚ) := by exact_mod_cast hdx_pos ⟨k + 1, hk⟩
    simp only [slope]
    rw [div_lt_div_iff₀ hd0 hd1]
    have hcQ : ((x i1 - x i0) * (y i2 - y i1) : ℚ) > ((x i2 - x i1) * (y i1 - y i0) : ℚ) := by
      exact_mod_cast hc
    have hdx0_eq : (dx ⟨k, by omega⟩ : ℚ) = (x i1 - x i0 : ℚ) := by
      simp [dx, i0, i1]
    have hdy0_eq : (dy ⟨k, by omega⟩ : ℚ) = (y i1 - y i0 : ℚ) := by
      simp [dy, i0, i1]
    have hdx1_eq : (dx ⟨k + 1, hk⟩ : ℚ) = (x i2 - x i1 : ℚ) := by
      simp [dx, i1, i2]
    have hdy1_eq : (dy ⟨k + 1, hk⟩ : ℚ) = (y i2 - y i1 : ℚ) := by
      simp [dy, i1, i2]
    rw [hdx0_eq, hdy0_eq, hdx1_eq, hdy1_eq]
    linarith
  have hslope_mono : StrictMono slope := by
    intro i j hij
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + (d + 1) :=
      ⟨j.val - i.val - 1, by have : i.val < j.val := hij; omega⟩
    clear hij
    induction d generalizing j with
    | zero =>
      have hk : i.val + 1 < m := by omega
      have hs := hslope_step i.val hk
      have h1 : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
      have h2 : (⟨i.val + 1, hk⟩ : Fin m) = j := Fin.ext (by simp; omega)
      rwa [h1, h2] at hs
    | succ d ih =>
      have hmid_lt : i.val + (d + 1) < m := by omega
      let mid : Fin m := ⟨i.val + (d + 1), hmid_lt⟩
      have h1 : slope i < slope mid := ih (j := mid) (by simp [mid])
      have hk : mid.val + 1 < m := by simp [mid]; omega
      have h2 : slope mid < slope j := by
        have hs := hslope_step mid.val hk
        have hm1 : (⟨mid.val, by omega⟩ : Fin m) = mid := Fin.ext rfl
        have hm2 : (⟨mid.val + 1, hk⟩ : Fin m) = j := Fin.ext (by simp [mid]; omega)
        rwa [hm1, hm2] at hs
      exact h1.trans h2
  have hvec_inj : Function.Injective (fun i : Fin m => ((dx i).natAbs, dy i)) := by
    intro i j hij
    have h1 : (dx i).natAbs = (dx j).natAbs := congrArg Prod.fst hij
    have h2 : dy i = dy j := congrArg Prod.snd hij
    have hdxi : ((dx i).natAbs : ℤ) = dx i := Int.natAbs_of_nonneg (le_of_lt (hdx_pos i))
    have hdxj : ((dx j).natAbs : ℤ) = dx j := Int.natAbs_of_nonneg (le_of_lt (hdx_pos j))
    have hdx_eq : dx i = dx j := by omega
    apply hslope_mono.injective
    simp only [slope, hdx_eq, h2]
  have hdy_sign_mono : ∀ i j : Fin m, i < j → 0 ≤ dy i → 0 < dy j := by
    intro i j hij hdi
    have hdi_q : (0 : ℚ) ≤ slope i := by
      have h1 : (0 : ℚ) ≤ (dy i : ℚ) := by exact_mod_cast hdi
      have h2 : (0 : ℚ) < (dx i : ℚ) := by exact_mod_cast hdx_pos i
      exact div_nonneg h1 (le_of_lt h2)
    have hlt_q : (0 : ℚ) < slope j := lt_of_le_of_lt hdi_q (hslope_mono hij)
    have hdxj_q : (0 : ℚ) < (dx j : ℚ) := by exact_mod_cast hdx_pos j
    have hdyj_q : (0 : ℚ) < (dy j : ℚ) := by
      have h := mul_pos hlt_q hdxj_q
      simp only [slope] at h
      rwa [div_mul_cancel₀ _ (ne_of_gt hdxj_q)] at h
    exact_mod_cast hdyj_q
  have hsum_dx : ∑ i : Fin m, (dx i).natAbs ≤ 2 * N := by
    have hZ : ∑ i : Fin m, ((dx i).natAbs : ℤ) ≤ (2 * N : ℕ) := by
      have heq : ∑ i : Fin m, ((dx i).natAbs : ℤ) = ∑ i : Fin m, dx i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Int.natAbs_of_nonneg (le_of_lt (hdx_pos i))
      rw [heq]
      change ∑ i : Fin m, (x i.succ - x i.castSucc) ≤ (2 * N : ℕ)
      rw [sum_fin_succ_sub x]
      have h0 := hbox 0
      have hm := hbox (Fin.last m)
      push_cast
      omega
    exact_mod_cast (by simpa [Nat.cast_sum] using hZ : ((∑ i : Fin m, (dx i).natAbs : ℕ) : ℤ) ≤ (2 * N : ℕ))
  have hsum_dy : ∑ i : Fin m, (dy i).natAbs ≤ 4 * N := by
    obtain ⟨k0, _, hk0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m + 1))) y
      Finset.univ_nonempty
    have hleft : ∀ i : Fin m, i.val < k0.val → y i.succ ≤ y i.castSucc := by
      intro i hi
      by_contra hlt
      have hlt' : y i.castSucc < y i.succ := not_le.mp hlt
      have hinc : y i.castSucc < y k0 := by
        refine strict_inc_of_pos_steps y i.castSucc k0 (by simp [Fin.lt_def]; exact hi) ?_
        intro j hji _
        by_cases hjeq : j = i
        · subst hjeq; exact hlt'
        · have hij : i < j := by
            rw [Fin.lt_def]
            have : j.val ≠ i.val := fun h => hjeq (Fin.ext h)
            simp at hji
            omega
          have hdj := hdy_sign_mono i j hij (by simp [dy]; omega)
          simp [dy] at hdj
          omega
      have hmin := hk0_min i.castSucc (Finset.mem_univ _)
      omega
    have hright : ∀ i : Fin m, k0.val ≤ i.val → y i.castSucc ≤ y i.succ := by
      intro i hi
      by_contra hlt
      have hlt' : y i.succ < y i.castSucc := not_le.mp hlt
      have hdec : (-y k0) < (-y i.succ) := by
        refine strict_inc_of_pos_steps (fun k => -(y k)) k0 i.succ
          (by simp [Fin.lt_def]; omega) ?_
        intro j hkj hji
        have hdj_neg : dy j < 0 := by
          by_contra hnonneg
          have hnonneg' : 0 ≤ dy j := not_lt.mp hnonneg
          by_cases hjeq : j = i
          · subst hjeq
            simp [dy] at hnonneg'
            omega
          · have hlt_ji : j < i := by
              rw [Fin.lt_def]
              have : j.val ≠ i.val := fun h => hjeq (Fin.ext h)
              simp at hji
              omega
            have hdi_pos := hdy_sign_mono j i hlt_ji hnonneg'
            simp [dy] at hdi_pos
            omega
        simp [dy] at hdj_neg
        omega
      have hmin := hk0_min i.succ (Finset.mem_univ _)
      omega
    let f1 : Fin (m + 1) → ℤ := fun k => if k.val ≤ k0.val then -(y k) else -(y k0)
    let f2 : Fin (m + 1) → ℤ := fun k => if k.val ≤ k0.val then y k0 else y k
    have hterm : ∀ i : Fin m,
        ((dy i).natAbs : ℤ) = (f1 i.succ - f1 i.castSucc) + (f2 i.succ - f2 i.castSucc) := by
      intro i
      have hdy_eq : dy i = y i.succ - y i.castSucc := rfl
      by_cases hi : i.val < k0.val
      · have hle_y := hleft i hi
        have h1 : i.castSucc.val ≤ k0.val := by simp; omega
        have h2 : i.succ.val ≤ k0.val := by simp; omega
        have habs : ((dy i).natAbs : ℤ) = y i.castSucc - y i.succ := by
          rcases Int.natAbs_eq (dy i) with h | h <;> omega
        simp only [f1, f2, h1, h2, ↓reduceIte]
        omega
      · have hi' : k0.val ≤ i.val := not_lt.mp hi
        have hge_y := hright i hi'
        have habs : ((dy i).natAbs : ℤ) = y i.succ - y i.castSucc := by
          rcases Int.natAbs_eq (dy i) with h | h <;> omega
        have h2 : ¬ (i.succ.val ≤ k0.val) := by simp; omega
        by_cases heq : i.val = k0.val
        · have hik0 : i.castSucc = k0 := Fin.ext (by simp [heq])
          rw [habs, hik0]
          simp only [f1, f2, h2, le_refl, ↓reduceIte]
          ring
        · have h1 : ¬ (i.castSucc.val ≤ k0.val) := by simp; omega
          simp only [f1, f2, h1, h2, ↓reduceIte]
          omega
    have hZ : ∑ i : Fin m, ((dy i).natAbs : ℤ) ≤ (4 * N : ℕ) := by
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
        sum_fin_succ_sub f1, sum_fin_succ_sub f2]
      have hf1_last : f1 (Fin.last m) = -(y k0) := by
        simp only [f1, Fin.val_last]
        split_ifs with h
        · have hk_eq : Fin.last m = k0 := Fin.ext (by simp; omega)
          rw [hk_eq]
        · rfl
      have hf1_zero : f1 0 = -(y 0) := by simp [f1]
      have hf2_last : f2 (Fin.last m) = y (Fin.last m) := by
        simp only [f2, Fin.val_last]
        split_ifs with h
        · have hk_eq : Fin.last m = k0 := Fin.ext (by simp; omega)
          rw [hk_eq]
        · rfl
      have hf2_zero : f2 0 = y k0 := by simp [f2]
      rw [hf1_last, hf1_zero, hf2_last, hf2_zero]
      have h0 := hbox 0
      have hm := hbox (Fin.last m)
      have hk0 := hbox k0
      push_cast
      omega
    exact_mod_cast (by simpa [Nat.cast_sum] using hZ : ((∑ i : Fin m, (dy i).natAbs : ℕ) : ℤ) ≤ (4 * N : ℕ))
  have hsum_total : ∑ i : Fin m, ((dx i).natAbs + (dy i).natAbs) ≤ 6 * N := by
    rw [Finset.sum_add_distrib]
    omega
  let R : ℕ := Nat.floor (B ^ ((1 : ℝ) / 3))
  have hB13_ge1 : (1 : ℝ) ≤ B ^ ((1 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
  have hB13_pos : (0 : ℝ) < B ^ ((1 : ℝ) / 3) := by linarith
  have hR_pos : 1 ≤ R := Nat.le_floor (by simpa using hB13_ge1)
  have hR_le : (R : ℝ) ≤ B ^ ((1 : ℝ) / 3) := Nat.floor_le (by linarith)
  have hB13_lt : B ^ ((1 : ℝ) / 3) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  let Small : Finset (Fin m) :=
    Finset.univ.filter (fun i => (dx i).natAbs + (dy i).natAbs ≤ R)
  let Large : Finset (Fin m) :=
    Finset.univ.filter (fun i => ¬ ((dx i).natAbs + (dy i).natAbs ≤ R))
  have hpart : Small.card + Large.card = m := by
    have hdisj : Disjoint Small Large := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
    have hunion : Small ∪ Large = Finset.univ := by
      ext i
      simp only [Small, Large, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hSmall_le : Small.card ≤ R * (2 * R + 1) := by
    let box : Finset (ℕ × ℤ) := Finset.Icc 1 R ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
    have himg_sub : Small.image (fun i => ((dx i).natAbs, dy i)) ⊆ box := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      have hle : (dx i).natAbs + (dy i).natAbs ≤ R := (Finset.mem_filter.mp hi).2
      have hdx1 : 1 ≤ (dx i).natAbs := by
        have := hdx_pos i
        omega
      have hdy_le : (dy i).natAbs ≤ R := by omega
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hdy_bounds : -((dy i).natAbs : ℤ) ≤ dy i ∧ dy i ≤ ((dy i).natAbs : ℤ) := by
        rcases Int.natAbs_eq (dy i) with h | h <;> omega
      have hR' : ((dy i).natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast hdy_le
      exact ⟨⟨hdx1, by omega⟩, by omega, by omega⟩
    have hcard_eq : (Small.image (fun i => ((dx i).natAbs, dy i))).card = Small.card :=
      Finset.card_image_of_injective Small hvec_inj
    have hbox_card : box.card = R * (2 * R + 1) := by
      simp only [box, Finset.card_product, Nat.card_Icc, Int.card_Icc]
      have h1 : R + 1 - 1 = R := by omega
      have h2 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
      rw [h1, h2]
    calc Small.card = (Small.image (fun i => ((dx i).natAbs, dy i))).card := hcard_eq.symm
      _ ≤ box.card := Finset.card_le_card himg_sub
      _ = R * (2 * R + 1) := hbox_card
  have hLarge_le : Large.card * (R + 1) ≤ 6 * N := by
    calc Large.card * (R + 1)
        = ∑ _i ∈ Large, (R + 1) := by simp
      _ ≤ ∑ i ∈ Large, ((dx i).natAbs + (dy i).natAbs) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hgt := (Finset.mem_filter.mp hi).2
          omega
      _ ≤ ∑ i : Fin m, ((dx i).natAbs + (dy i).natAbs) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 6 * N := hsum_total
  have hpow_sq : (B ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = B ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (le_of_lt hBpos)]
    norm_num
  have hpow_mul : B ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) = B := by
    rw [← Real.rpow_add hBpos]
    norm_num
  have hSmall_real : (Small.card : ℝ) ≤ 3 * B ^ ((2 : ℝ) / 3) := by
    have h1 : (Small.card : ℝ) ≤ (R : ℝ) * (2 * (R : ℝ) + 1) := by
      exact_mod_cast hSmall_le
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
    have hR2 : (R : ℝ) ^ (2 : ℕ) ≤ (B ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hR_le 2
    rw [hpow_sq] at hR2
    nlinarith
  have hLarge_real : (Large.card : ℝ) ≤ 6 * B ^ ((2 : ℝ) / 3) := by
    have h1 : (Large.card : ℝ) * ((R : ℝ) + 1) ≤ 6 * (N : ℝ) := by
      exact_mod_cast hLarge_le
    have h2 : (Large.card : ℝ) * B ^ ((1 : ℝ) / 3) ≤
        (6 * B ^ ((2 : ℝ) / 3)) * B ^ ((1 : ℝ) / 3) := by
      have hL_nonneg : (0 : ℝ) ≤ (Large.card : ℝ) := by positivity
      calc (Large.card : ℝ) * B ^ ((1 : ℝ) / 3)
          ≤ (Large.card : ℝ) * ((R : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (le_of_lt hB13_lt) hL_nonneg
        _ ≤ 6 * (N : ℝ) := h1
        _ ≤ 6 * B := by linarith
        _ = (6 * B ^ ((2 : ℝ) / 3)) * B ^ ((1 : ℝ) / 3) := by
            rw [mul_assoc, hpow_mul]
    exact le_of_mul_le_mul_right h2 hB13_pos
  have hpart_real : ((m + 1 : ℕ) : ℝ) = (Small.card : ℝ) + (Large.card : ℝ) + 1 := by
    have : m + 1 = Small.card + Large.card + 1 := by omega
    exact_mod_cast this
  linarith

/-- Bounding any finite subset of `[-N, N]^2` on which `x` uniquely determines `y` and
the points are either strictly convex or strictly concave. -/
lemma branch_finset_bound {N : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (hNB : (N : ℝ) ≤ B)
    (P : Finset (ℤ × ℤ))
    (hbox : ∀ p ∈ P, -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ))
    (huniq : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 → p₁.2 = p₂.2)
    (hcurv :
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P, p₁.1 < p₂.1 → p₂.1 < p₃.1 →
        (p₂.1 - p₁.1) * (p₃.2 - p₂.2) > (p₃.1 - p₂.1) * (p₂.2 - p₁.2)) ∨
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P, p₁.1 < p₂.1 → p₂.1 < p₃.1 →
        (p₂.1 - p₁.1) * (p₃.2 - p₂.2) < (p₃.1 - p₂.1) * (p₂.2 - p₁.2))) :
    (P.card : ℝ) ≤ 10 * B ^ ((2 : ℝ) / 3) := by
  let xs : Finset ℤ := P.image Prod.fst
  have hcard : xs.card = P.card := by
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ heq
    exact Prod.ext heq (huniq p₁ hp₁ p₂ hp₂ heq)
  let e : Fin P.card ↪o ℤ := xs.orderEmbOfFin hcard
  have hex : ∀ i : Fin P.card, ∃ y : ℤ, (e i, y) ∈ P := by
    intro i
    have hmem : e i ∈ xs := Finset.orderEmbOfFin_mem xs hcard i
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
    exact ⟨p.2, by rwa [← hpeq]⟩
  let y : Fin P.card → ℤ := fun i => Classical.choose (hex i)
  have hy_mem : ∀ i : Fin P.card, (e i, y i) ∈ P := fun i => Classical.choose_spec (hex i)
  rcases hcurv with hconv | hconc
  · exact jarnik_convex_arc_bound hB hNB e y e.strictMono
      (fun i => hbox (e i, y i) (hy_mem i))
      (fun i j k hij hjk =>
        hconv (e i, y i) (hy_mem i) (e j, y j) (hy_mem j) (e k, y k) (hy_mem k)
          (e.strictMono hij) (e.strictMono hjk))
  · refine jarnik_convex_arc_bound hB hNB e (fun i => -(y i)) e.strictMono ?_ ?_
    · intro i
      have hb := hbox (e i, y i) (hy_mem i)
      omega
    · intro i j k hij hjk
      have h := hconc (e i, y i) (hy_mem i) (e j, y j) (hy_mem j) (e k, y k) (hy_mem k)
        (e.strictMono hij) (e.strictMono hjk)
      nlinarith

end JarnikConicH1

open JarnikConicH1 in
theorem OMA.solution : OMA.R_arxiv_2311_16871_R1.H1 := by
  intro ε hε
  refine ⟨40, by norm_num, ?_⟩
  intro f hdeg hnolin B hB
  have hB23_ge1 : (1 : ℝ) ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
  have hpow : B ^ ((2 : ℝ) / 3) ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB hε
  obtain ⟨heval, hlead⟩ := quadratic_expansion f hdeg
  set m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  set m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  set m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set m00 : Fin 2 →₀ ℕ := 0
  set a := f.coeff m20
  set b := f.coeff m11
  set c := f.coeff m02
  set u := f.coeff m10
  set v := f.coeff m01
  set w := f.coeff m00
  rw [hlead] at hnolin
  obtain ⟨_, hc, hnotsq⟩ := quadratic_lead_notsq a b c hnolin
  set Δ : ℤ := b ^ 2 - 4 * a * c
  set β : ℤ := 2 * b * v - 4 * c * u
  set γ : ℤ := v ^ 2 - 4 * c * w
  set D : ℤ := 4 * Δ * γ - β ^ 2
  have hΔ : Δ ≠ 0 := by
    intro h0
    have := hnotsq 0
    simp [Δ, h0] at this
  let N : ℕ := Nat.floor B
  have hNB : (N : ℝ) ≤ B := Nat.floor_le (by linarith)
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let Pall : Finset (ℤ × ℤ) :=
    box.filter (fun p => a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + u * p.1 + v * p.2 + w = 0)
  have hS_sub : {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B} ⊆
      ((Pall.image (fun p => ![p.1, p.2])) : Set (Fin 2 → ℤ)) := by
    intro x hx
    rcases hx with ⟨hfx, hbox_x⟩
    have hx_eq : x = ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    have h0 := OMA.R_arxiv_2311_16871_R1.mem_Icc_floor_of_abs_le (hbox_x 0)
    have h1 := OMA.R_arxiv_2311_16871_R1.mem_Icc_floor_of_abs_le (hbox_x 1)
    have hq0 : a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 + u * (x 0) + v * (x 1) + w = 0 := by
      rw [← heval (x 0) (x 1), ← hx_eq]
      exact hfx
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(x 0, x 1), ?_, hx_eq.symm⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h0, h1⟩, hq0⟩
  have hncard_le : {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard ≤
      Pall.card := by
    calc {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard
        ≤ ((Pall.image (fun p => ![p.1, p.2])) : Set (Fin 2 → ℤ)).ncard :=
          Set.ncard_le_ncard hS_sub (Pall.image _).finite_toSet
      _ = (Pall.image (fun p => ![p.1, p.2])).card := Set.ncard_coe_finset _
      _ ≤ Pall.card := Finset.card_image_le
  have hPall_bound : (Pall.card : ℝ) ≤ 40 * B ^ ((2 : ℝ) / 3) := by
    by_cases hD0 : D = 0
    · have hcard1 : Pall.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro p₁ hp₁ p₂ hp₂
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        obtain ⟨hx, hy⟩ := degenerate_unique a b c u v w hc hnotsq hD0 p₁.1 p₁.2 p₂.1 p₂.2 h1 h2
        exact Prod.ext hx hy
      have h1r : (Pall.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      linarith
    · let Z : ℤ → ℤ → ℤ := fun x y => 2 * c * y + b * x + v
      let X : ℤ → ℤ := fun x => 2 * Δ * x + β
      let br : Bool → Bool → Finset (ℤ × ℤ) := fun sZ sX =>
        Pall.filter (fun p =>
          (if sZ then 0 ≤ Z p.1 p.2 else Z p.1 p.2 < 0) ∧
          (if sX then 0 ≤ X p.1 else X p.1 < 0))
      have hbr_bound : ∀ sZ sX : Bool, ((br sZ sX).card : ℝ) ≤ 10 * B ^ ((2 : ℝ) / 3) := by
        intro sZ sX
        obtain ⟨huniq, hcurv⟩ := branch_structure a b c u v w hc hΔ hD0 sZ sX
        refine branch_finset_bound hB hNB (br sZ sX) ?_ ?_ ?_
        · intro p hp
          have hp_box := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp_box
          exact ⟨hp_box.1.1, hp_box.1.2, hp_box.2.1, hp_box.2.2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := Finset.mem_filter.mp hp₁
          have h2 := Finset.mem_filter.mp hp₂
          have heq1 := (Finset.mem_filter.mp h1.1).2
          have heq2 := (Finset.mem_filter.mp h2.1).2
          have hp2' : p₁.1 = p₂.1 := heq
          rw [← hp2'] at heq2 h2
          exact huniq p₁.1 p₁.2 p₂.2 ⟨heq1, h1.2.1, h1.2.2⟩ ⟨heq2, h2.2.1, h2.2.2⟩
        · rcases hcurv with hconv | hconc
          · left
            intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h23
            have h1 := Finset.mem_filter.mp hp₁
            have h2 := Finset.mem_filter.mp hp₂
            have h3 := Finset.mem_filter.mp hp₃
            exact hconv p₁.1 p₁.2 p₂.1 p₂.2 p₃.1 p₃.2
              ⟨(Finset.mem_filter.mp h1.1).2, h1.2.1, h1.2.2⟩
              ⟨(Finset.mem_filter.mp h2.1).2, h2.2.1, h2.2.2⟩
              ⟨(Finset.mem_filter.mp h3.1).2, h3.2.1, h3.2.2⟩ h12 h23
          · right
            intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h23
            have h1 := Finset.mem_filter.mp hp₁
            have h2 := Finset.mem_filter.mp hp₂
            have h3 := Finset.mem_filter.mp hp₃
            exact hconc p₁.1 p₁.2 p₂.1 p₂.2 p₃.1 p₃.2
              ⟨(Finset.mem_filter.mp h1.1).2, h1.2.1, h1.2.2⟩
              ⟨(Finset.mem_filter.mp h2.1).2, h2.2.1, h2.2.2⟩
              ⟨(Finset.mem_filter.mp h3.1).2, h3.2.1, h3.2.2⟩ h12 h23
      have hcover : Pall ⊆ ((br true true ∪ br true false) ∪ br false true) ∪ br false false := by
        intro p hp
        simp only [Finset.mem_union, br, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte]
        by_cases hZ : 0 ≤ Z p.1 p.2 <;> by_cases hX : 0 ≤ X p.1
        · exact Or.inl (Or.inl (Or.inl ⟨hp, hZ, hX⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hp, hZ, by omega⟩))
        · exact Or.inl (Or.inr ⟨hp, by omega, hX⟩)
        · exact Or.inr ⟨hp, by omega, by omega⟩
      have hcard_sum : Pall.card ≤
          (br true true).card + (br true false).card +
          (br false true).card + (br false false).card := by
        calc Pall.card
            ≤ (((br true true ∪ br true false) ∪ br false true) ∪ br false false).card :=
              Finset.card_le_card hcover
          _ ≤ ((br true true ∪ br true false) ∪ br false true).card + (br false false).card :=
              Finset.card_union_le _ _
          _ ≤ (br true true ∪ br true false).card + (br false true).card + (br false false).card := by
              linarith [Finset.card_union_le (br true true ∪ br true false) (br false true)]
          _ ≤ (br true true).card + (br true false).card +
              (br false true).card + (br false false).card := by
              linarith [Finset.card_union_le (br true true) (br true false)]
      have hcard_real : (Pall.card : ℝ) ≤
          ((br true true).card : ℝ) + ((br true false).card : ℝ) +
          ((br false true).card : ℝ) + ((br false false).card : ℝ) := by
        exact_mod_cast hcard_sum
      linarith [hbr_bound true true, hbr_bound true false, hbr_bound false true, hbr_bound false false]
  have hncard_real :
      ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ) ≤
        (Pall.card : ℝ) := by
    exact_mod_cast hncard_le
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 40)]
