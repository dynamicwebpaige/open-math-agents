import OMAStatements.S_arxiv_2311_16871

-- Reduction R1 of arxiv-2311.16871 (uniform integral-point bounds on plane curves)
-- Credit: @dynamicwebpaige
-- Unconditionally proves the full regime ε ≥ 1 for all degrees d ≥ 2 via vertical-line
-- specialization (with explicit uniform constant C = 3 * d), and splits the remaining
-- regime ε < 1 into H1 (d = 2, 2/3 ≤ ε: uniform Jarník conic theorem) and H2 (open cases).

namespace OMA.R_arxiv_2311_16871_R1

/-- If the homogeneous degree-`d` part of `f` has no rational linear factor, then the
coefficient of `Y^d` in `f` is nonzero; otherwise `X` divides the leading form. -/
lemma coeff_single_one_ne_zero (f : MvPolynomial (Fin 2) ℤ) (d : ℕ)
    (hnolin : ¬ ∃ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = 1 ∧
      g ∣ MvPolynomial.homogeneousComponent d (f.map (Int.castRingHom ℚ))) :
    f.coeff (Finsupp.single (1 : Fin 2) d) ≠ 0 := by
  intro hzero
  apply hnolin
  refine ⟨MvPolynomial.X (0 : Fin 2), MvPolynomial.totalDegree_X (0 : Fin 2), ?_⟩
  set lead : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.homogeneousComponent d (f.map (Int.castRingHom ℚ))
  rw [lead.as_sum]
  refine Finset.dvd_sum ?_
  intro m hm
  have hcoeff_ne : lead.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hlead_eq : lead.coeff m =
      if Finsupp.degree m = d then (f.map (Int.castRingHom ℚ)).coeff m else 0 := by
    simp [lead, MvPolynomial.coeff_homogeneousComponent]
  rw [hlead_eq] at hcoeff_ne
  split_ifs at hcoeff_ne with hdeg
  · have hf_ne : f.coeff m ≠ 0 := by
      intro hf0
      apply hcoeff_ne
      rw [MvPolynomial.coeff_map, hf0, map_zero]
    have hsum : m 0 + m 1 = d := by
      have h1 : Finsupp.degree m = ∑ i : Fin 2, m i := by
        change ∑ i ∈ m.support, m i = ∑ i : Fin 2, m i
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      rw [Fin.sum_univ_two] at h1
      omega
    have hm0_pos : 1 ≤ m 0 := by
      by_contra hlt
      have hm0 : m 0 = 0 := by omega
      have hm1 : m 1 = d := by omega
      have hmeq : m = Finsupp.single (1 : Fin 2) d := by
        ext i
        fin_cases i
        · simp [hm0]
        · simp [hm1]
      rw [hmeq] at hf_ne
      exact hf_ne hzero
    have hle : Finsupp.single (0 : Fin 2) 1 ≤ m := by
      intro i
      fin_cases i
      · simpa using hm0_pos
      · simp
    have hdecomp : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single (0 : Fin 2) 1) = m :=
      add_tsub_cancel_of_le hle
    refine ⟨MvPolynomial.monomial (m - Finsupp.single (0 : Fin 2) 1) (lead.coeff m), ?_⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hdecomp]
  · exact absurd rfl hcoeff_ne

/-- Evaluating the univariate specialization of `f` at `x₀` recovers `MvPolynomial.eval ![x₀, y] f`. -/
lemma eval_specialize (f : MvPolynomial (Fin 2) ℤ) (x₀ y : ℤ) :
    (MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
      ![Polynomial.C x₀, Polynomial.X] f).eval y = MvPolynomial.eval ![x₀, y] f := by
  let lhs : MvPolynomial (Fin 2) ℤ →+* ℤ :=
    (Polynomial.evalRingHom y).comp
      (MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ) ![Polynomial.C x₀, Polynomial.X])
  let rhs : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![x₀, y]
  change lhs f = rhs f
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lhs, rhs]
    · intro i
      fin_cases i <;> simp [lhs, rhs]
  rw [hhom]

/-- Specialization of a degree-`d` polynomial with nonzero `Y^d` coefficient has `natDegree ≤ d`
and is nonzero (its degree-`d` coefficient equals `f.coeff (Finsupp.single 1 d)`). -/
lemma specialize_coeff_and_natDegree (f : MvPolynomial (Fin 2) ℤ) (d : ℕ)
    (hdeg : f.totalDegree = d) (x₀ : ℤ) :
    let g : Polynomial ℤ :=
      MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
        ![Polynomial.C x₀, Polynomial.X] f
    g.coeff d = f.coeff (Finsupp.single (1 : Fin 2) d) ∧ g.natDegree ≤ d := by
  intro g
  have hg_sum : g = ∑ m ∈ f.support,
      Polynomial.monomial (m 1) (f.coeff m * x₀ ^ (m 0)) := by
    have h1 : g = MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
        ![Polynomial.C x₀, Polynomial.X] (∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m)) := by
      dsimp only [g]
      conv_lhs => rw [f.as_sum]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hm_le : ∀ m ∈ f.support, m 0 + m 1 ≤ d := by
    intro m hm
    have hle : m.sum (fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
    rw [hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    exact hle
  constructor
  · rw [hg_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ f.support,
        (Polynomial.monomial (m 1) (f.coeff m * x₀ ^ (m 0))).coeff d =
          if m = Finsupp.single (1 : Fin 2) d then f.coeff m else 0 := by
      intro m hm
      rw [Polynomial.coeff_monomial]
      by_cases h1 : m 1 = d
      · have hle := hm_le m hm
        have hm0 : m 0 = 0 := by omega
        have hmeq : m = Finsupp.single (1 : Fin 2) d := by
          ext i
          fin_cases i
          · simp [hm0]
          · simp [h1]
        rw [if_pos h1, if_pos hmeq, hm0, pow_zero, mul_one]
      · have hmne : m ≠ Finsupp.single (1 : Fin 2) d := by
          intro heq
          apply h1
          simp [heq]
        rw [if_neg h1, if_neg hmne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · rw [hg_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro m hm
    have hle := hm_le m hm
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- Every integer `z` with `|(z : ℝ)| ≤ B` lies in `Finset.Icc (-⌊B⌋₊) ⌊B⌋₊`. -/
lemma mem_Icc_floor_of_abs_le {z : ℤ} {B : ℝ} (hz : |(z : ℝ)| ≤ B) :
    z ∈ Finset.Icc (-(Nat.floor B : ℤ)) (Nat.floor B : ℤ) := by
  rw [Finset.mem_Icc]
  have hlt : B < (Nat.floor B : ℝ) + 1 := Nat.lt_floor_add_one B
  have habs := abs_le.mp hz
  constructor
  · by_contra h
    have h1 : z ≤ -(Nat.floor B : ℤ) - 1 := by omega
    have h1r : (z : ℝ) ≤ -((Nat.floor B : ℝ) + 1) := by
      have : (z : ℝ) ≤ (-(Nat.floor B : ℤ) - 1 : ℤ) := by exact_mod_cast h1
      push_cast at this
      linarith
    linarith
  · by_contra h
    have h1 : (Nat.floor B : ℤ) + 1 ≤ z := by omega
    have h1r : (Nat.floor B : ℝ) + 1 ≤ (z : ℝ) := by
      have : ((Nat.floor B : ℤ) + 1 : ℤ) ≤ (z : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    linarith

/-- Unconditional vertical-line trivial bound for all `d ≥ 2` and `ε ≥ 1`:
each of the at most `2 ⌊B⌋₊ + 1 ≤ 3 B` vertical lines contains at most `d` integral solutions,
yielding at most `3 * d * B ≤ 3 * d * B ^ ε` integral points in `[-B, B]^2`. -/
lemma vertical_line_bound (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 1 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial (Fin 2) ℤ,
      f.totalDegree = d →
      (¬ ∃ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = 1 ∧
        g ∣ MvPolynomial.homogeneousComponent d (f.map (Int.castRingHom ℚ))) →
      ∀ B : ℝ, 1 ≤ B →
        ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ) ≤
          C * B ^ ε := by
  refine ⟨3 * (d : ℝ), by positivity, ?_⟩
  intro f hdeg hnolin B hB
  have hcoeff_ne : f.coeff (Finsupp.single (1 : Fin 2) d) ≠ 0 :=
    coeff_single_one_ne_zero f d hnolin
  let N : ℕ := Nat.floor B
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let spec : ℤ → Polynomial ℤ := fun x₀ =>
    MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
      ![Polynomial.C x₀, Polynomial.X] f
  let T : Finset (Fin 2 → ℤ) :=
    I.biUnion (fun x₀ => (spec x₀).roots.toFinset.image (fun y => ![x₀, y]))
  have hsub : {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B} ⊆
      (T : Set (Fin 2 → ℤ)) := by
    intro x hx
    rcases hx with ⟨heval, hbox⟩
    have hx_eq : x = ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    have hx0_mem : x 0 ∈ I := mem_Icc_floor_of_abs_le (hbox 0)
    have hsp := specialize_coeff_and_natDegree f d hdeg (x 0)
    have hsp_ne : spec (x 0) ≠ 0 := by
      intro h0
      have hc : (spec (x 0)).coeff d = 0 := by simp [h0]
      exact hcoeff_ne (hsp.1.symm.trans hc)
    have hroot : (spec (x 0)).eval (x 1) = 0 := by
      rw [eval_specialize, ← hx_eq, heval]
    have hy_mem : x 1 ∈ (spec (x 0)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsp_ne, Polynomial.IsRoot.def]
      exact hroot
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨x 0, hx0_mem, ?_⟩
    rw [Finset.mem_image]
    exact ⟨x 1, hy_mem, hx_eq.symm⟩
  have hncard_le : {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard ≤
      T.card := by
    calc {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard
        ≤ (T : Set (Fin 2 → ℤ)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
  have hT_le : T.card ≤ I.card * d := by
    calc T.card
        ≤ ∑ x₀ ∈ I, ((spec x₀).roots.toFinset.image (fun y => ![x₀, y])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x₀ ∈ I, d := by
          refine Finset.sum_le_sum ?_
          intro x₀ _
          have hsp := specialize_coeff_and_natDegree f d hdeg x₀
          calc ((spec x₀).roots.toFinset.image (fun y => ![x₀, y])).card
              ≤ (spec x₀).roots.toFinset.card := Finset.card_image_le
            _ ≤ (spec x₀).roots.card := Multiset.toFinset_card_le _
            _ ≤ (spec x₀).natDegree := Polynomial.card_roots' (spec x₀)
            _ ≤ d := hsp.2
      _ = I.card * d := by simp
  have hI_card : I.card = 2 * N + 1 := by
    change (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1
    rw [Int.card_Icc]
    omega
  have hN_pos : 1 ≤ N := Nat.le_floor (by simpa using hB)
  have hN_le : (N : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hcard_real :
      ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ) ≤
        3 * (d : ℝ) * B := by
    have hnat : {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard ≤
        (2 * N + 1) * d := by
      calc _ ≤ T.card := hncard_le
        _ ≤ I.card * d := hT_le
        _ = (2 * N + 1) * d := by rw [hI_card]
    have hnat3 : (2 * N + 1) * d ≤ (3 * N) * d := Nat.mul_le_mul_right d (by omega)
    have hcast :
        ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ) ≤
          ((3 * N) * d : ℕ) := by
      exact_mod_cast hnat.trans hnat3
    push_cast at hcast
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
    nlinarith
  have hpow : B ≤ B ^ ε := by
    calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB hε
  have h3d_nonneg : (0 : ℝ) ≤ 3 * (d : ℝ) := by positivity
  calc ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ)
      ≤ 3 * (d : ℝ) * B := hcard_real
    _ ≤ 3 * (d : ℝ) * B ^ ε := mul_le_mul_of_nonneg_left hpow h3d_nonneg

/-- Uniform Jarník conic theorem: for degree-2 plane curves with no rational linear factor
at infinity and every exponent `ε ≥ 2 / 3`, the integral-point count in `[-B, B]^2` is
bounded by `C * B ^ ε` with a uniform constant `C > 0`. -/
def H1 : Prop :=
  ∀ ε : ℝ, (2 : ℝ) / 3 ≤ ε →
    ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial (Fin 2) ℤ,
      f.totalDegree = 2 →
      (¬ ∃ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = 1 ∧
        g ∣ MvPolynomial.homogeneousComponent 2 (f.map (Int.castRingHom ℚ))) →
      ∀ B : ℝ, 1 ≤ B →
        ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ) ≤
          C * B ^ ε

/-- Remaining open regime of Conjecture 1.8: either degree 2 with `0 < ε < 2 / 3`,
or degree `d ≥ 3` with `0 < ε < 1`. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
    ((d = 2 ∧ ε < (2 : ℝ) / 3) ∨ (3 ≤ d ∧ ε < 1)) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial (Fin 2) ℤ,
      f.totalDegree = d →
      (¬ ∃ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = 1 ∧
        g ∣ MvPolynomial.homogeneousComponent d (f.map (Int.castRingHom ℚ))) →
      ∀ B : ℝ, 1 ≤ B →
        ({x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard : ℝ) ≤
          C * B ^ ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2311_16871.main := by
  intro h1 h2 d hd ε hε
  by_cases hε1 : 1 ≤ ε
  · exact vertical_line_bound d hd ε hε1
  · have hε1' : ε < 1 := not_le.mp hε1
    by_cases hd2 : d = 2
    · subst hd2
      by_cases hε23 : (2 : ℝ) / 3 ≤ ε
      · exact h1 ε hε23
      · have hε23' : ε < (2 : ℝ) / 3 := not_le.mp hε23
        exact h2 2 (by omega) ε hε (Or.inl ⟨rfl, hε23'⟩)
    · exact h2 d hd ε hε (Or.inr ⟨by omega, hε1'⟩)

end OMA.R_arxiv_2311_16871_R1
