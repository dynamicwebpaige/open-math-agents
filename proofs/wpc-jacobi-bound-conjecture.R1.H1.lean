import OMAReductions.R_wpc_jacobi_bound_conjecture_R1

-- Credit: @dynamicwebpaige

/-!
Proof of `OMA.R_wpc_jacobi_bound_conjecture_R1.H1`: the Jacobi bound holds for:
1. `n = 0`;
2. `n = 1` (Ritt's 1932 order theorem for every single differential polynomial, including all
   singular components);
3. all permuted-decoupled systems (`∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ j → ord j (U (σ i)) = ⊥`)
   for every `n : ℕ` (including all singular components);
4. all non-singular permuted-triangular systems
   (`∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ), ∀ i, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
     (∀ j, i < j → ord (τ j) (U (σ i)) = ⊥) ∧ pderiv (τ i, m i) (U (σ i)) ∉ P`) for every `n : ℕ`.
-/

universe u

namespace OMA.P_wpc_jacobi_bound_conjecture_R1_H1

open OMA.S_wpc_jacobi_bound_conjecture MvPolynomial

/-! ### Section 1: Basic properties of `diffDeriv` and `pderiv` -/

private noncomputable def coeffDeriv {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) : MvPolynomial (Fin n × ℕ) K :=
  ∑ m ∈ f.support, monomial m (δ (f.coeff m))

private noncomputable def varDeriv {K : Type u} [Field K] {n : ℕ} :
    Derivation K (MvPolynomial (Fin n × ℕ) K) (MvPolynomial (Fin n × ℕ) K) :=
  mkDerivation K (fun v : Fin n × ℕ => (X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) K))

private lemma diffDeriv_eq {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ f = coeffDeriv δ f + varDeriv f := rfl

private lemma coeff_coeffDeriv {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) (m : (Fin n × ℕ) →₀ ℕ) :
    coeff m (coeffDeriv δ f) = δ (coeff m f) := by
  classical
  simp only [coeffDeriv, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm, map_zero]

private lemma coeffDeriv_zero {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K) :
    coeffDeriv δ (0 : MvPolynomial (Fin n × ℕ) K) = 0 := by
  ext m
  simp [coeff_coeffDeriv]

private lemma coeffDeriv_add {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    coeffDeriv δ (f + g) = coeffDeriv δ f + coeffDeriv δ g := by
  ext m
  simp [coeff_coeffDeriv, map_add]

private lemma coeffDeriv_X {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (v : Fin n × ℕ) :
    coeffDeriv δ (X v : MvPolynomial (Fin n × ℕ) K) = 0 := by
  ext m
  rw [coeff_coeffDeriv, coeff_X, coeff_zero]
  split_ifs
  · exact δ.map_one_eq_zero
  · exact map_zero δ

private lemma coeffDeriv_mul {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    coeffDeriv δ (f * g) = f * coeffDeriv δ g + coeffDeriv δ f * g := by
  classical
  ext m
  rw [coeff_coeffDeriv, coeff_mul, map_sum, coeff_add, coeff_mul, coeff_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, coeff_coeffDeriv, coeff_coeffDeriv]
  ring

private lemma diffDeriv_zero {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K) :
    diffDeriv δ (0 : MvPolynomial (Fin n × ℕ) K) = 0 := by
  rw [diffDeriv_eq, coeffDeriv_zero, map_zero, add_zero]

private lemma diffDeriv_add {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (f + g) = diffDeriv δ f + diffDeriv δ g := by
  rw [diffDeriv_eq, diffDeriv_eq, diffDeriv_eq, coeffDeriv_add, map_add]
  ring

private lemma diffDeriv_sum {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (∑ i ∈ s, f i) = ∑ i ∈ s, diffDeriv δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using diffDeriv_zero δ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, diffDeriv_add, ih, Finset.sum_insert ha]

private lemma diffDeriv_X {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (v : Fin n × ℕ) :
    diffDeriv δ (X v : MvPolynomial (Fin n × ℕ) K) = X (v.1, v.2 + 1) := by
  rw [diffDeriv_eq, coeffDeriv_X, zero_add, varDeriv, mkDerivation_X]

private lemma diffDeriv_mul {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (f * g) = f * diffDeriv δ g + diffDeriv δ f * g := by
  rw [diffDeriv_eq, diffDeriv_eq, diffDeriv_eq, coeffDeriv_mul, varDeriv.leibniz,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma diffDeriv_iterate_mem {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} (hdiff : ∀ p ∈ P, diffDeriv δ p ∈ P)
    {f : MvPolynomial (Fin n × ℕ) K} (hf : f ∈ P) :
    ∀ r : ℕ, (diffDeriv δ)^[r] f ∈ P := by
  intro r
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact hdiff _ ih

private lemma vars_coeffDeriv_subset {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) :
    (coeffDeriv δ f).vars ⊆ f.vars := by
  intro v hv
  rw [mem_vars_iff_mem_support] at hv ⊢
  obtain ⟨d, hd, hvd⟩ := hv
  refine ⟨d, ?_, hvd⟩
  rw [mem_support_iff, coeff_coeffDeriv] at hd
  rw [mem_support_iff]
  intro h0
  exact hd (by rw [h0, map_zero])

private lemma vars_pderiv_subset {K : Type u} [Field K] {σ : Type*}
    (v : σ) (f : MvPolynomial σ K) :
    (pderiv v f).vars ⊆ f.vars := by
  classical
  intro w hw
  rw [mem_vars_iff_mem_support] at hw ⊢
  obtain ⟨m, hm, hwm⟩ := hw
  rw [mem_support_iff, coeff_pderiv] at hm
  refine ⟨m + Finsupp.single v 1, ?_, ?_⟩
  · rw [mem_support_iff]
    exact left_ne_zero_of_mul hm
  · rw [Finsupp.mem_support_iff] at hwm ⊢
    rw [Finsupp.add_apply]
    omega

private lemma pderiv_ne_zero_of_mem_vars {K : Type u} [Field K] [CharZero K] {σ : Type*}
    {v : σ} {f : MvPolynomial σ K} (hv : v ∈ f.vars) :
    pderiv v f ≠ 0 := by
  classical
  rw [mem_vars_iff_mem_support] at hv
  obtain ⟨d, hd, hvd⟩ := hv
  rw [Finsupp.mem_support_iff] at hvd
  rw [mem_support_iff] at hd
  let m : σ →₀ ℕ := d - Finsupp.single v 1
  have hmd : m + Finsupp.single v 1 = d := by
    ext w
    simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hw
    · subst hw; omega
    · omega
  intro h0
  have hc := congrArg (coeff m) h0
  rw [coeff_pderiv, hmd, coeff_zero] at hc
  have hnat : ((m v + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact mul_ne_zero hd hnat (by simpa [Nat.cast_add, Nat.cast_one] using hc)

private lemma degreeOf_pderiv_lt {K : Type u} [Field K] {σ : Type*}
    {v : σ} {f : MvPolynomial σ K} (hv : v ∈ f.vars) :
    degreeOf v (pderiv v f) < degreeOf v f := by
  classical
  have hpos : 0 < degreeOf v f := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hv)
  rw [degreeOf_lt_iff hpos]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : m + Finsupp.single v 1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := monomial_le_degreeOf v hm'
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

private lemma varDeriv_eq_sum_pderiv {K : Type u} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n × ℕ) K) :
    varDeriv f = ∑ v ∈ f.vars, pderiv v f * X (v.1, v.2 + 1) := by
  classical
  have hD_apply : ∀ (s : Finset (Fin n × ℕ)) (g : MvPolynomial (Fin n × ℕ) K),
      (∑ v ∈ s, (X (v.1, v.2 + 1) : MvPolynomial (Fin n × ℕ) K) • pderiv v) g =
        ∑ v ∈ s, pderiv v g * X (v.1, v.2 + 1) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply,
        smul_eq_mul, mul_comm, ih]
  rw [← hD_apply f.vars f]
  refine derivation_eq_of_forall_mem_vars fun w hw => ?_
  rw [varDeriv, mkDerivation_X, hD_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hvw
    rw [pderiv_X_of_ne (Ne.symm hvw), zero_mul]
  · intro hnw
    exact absurd hw hnw

private lemma mem_vars_diffDeriv {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {f : MvPolynomial (Fin n × ℕ) K} {w : Fin n × ℕ} (hw : w ∈ (diffDeriv δ f).vars) :
    w ∈ f.vars ∨ ∃ k : ℕ, (w.1, k) ∈ f.vars ∧ w.2 = k + 1 := by
  classical
  rw [diffDeriv_eq, varDeriv_eq_sum_pderiv] at hw
  have hsub := vars_add_subset _ _ hw
  rw [Finset.mem_union] at hsub
  rcases hsub with hc | hv
  · exact Or.inl (vars_coeffDeriv_subset δ f hc)
  · have hsum := vars_sum_subset _ _ hv
    rw [Finset.mem_biUnion] at hsum
    obtain ⟨v, hv_mem, hw_term⟩ := hsum
    have hmul := vars_mul _ _ hw_term
    rw [Finset.mem_union] at hmul
    rcases hmul with hp | hx
    · exact Or.inl (vars_pderiv_subset v f hp)
    · rw [vars_X, Finset.mem_singleton] at hx
      right
      refine ⟨v.2, ?_, by rw [hx]⟩
      have h1 : w.1 = v.1 := by rw [hx]
      rw [h1]
      exact hv_mem

/-! ### Section 2: General separant formula -/

private lemma diffDeriv_separant_step_one {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {f : MvPolynomial (Fin n × ℕ) K} {i₀ : Fin n} {m : ℕ} {P_coord : Fin n → Prop}
    (hcoord : ∀ v ∈ f.vars, P_coord v.1)
    (hord : ∀ v ∈ f.vars, v.1 = i₀ → v.2 ≤ m)
    (hmem : (i₀, m) ∈ f.vars) :
    ∃ g : MvPolynomial (Fin n × ℕ) K,
      diffDeriv δ f = pderiv (i₀, m) f * X (i₀, m + 1) + g ∧
      (∀ w ∈ g.vars, P_coord w.1) ∧
      (∀ w ∈ g.vars, w.1 = i₀ → w.2 < m + 1) := by
  classical
  let g : MvPolynomial (Fin n × ℕ) K :=
    coeffDeriv δ f + ∑ v ∈ f.vars.erase (i₀, m), pderiv v f * X (v.1, v.2 + 1)
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [diffDeriv_eq, varDeriv_eq_sum_pderiv, ← Finset.add_sum_erase _ _ hmem]
    dsimp only [g]
    ring
  · intro w hw
    have hsub := vars_add_subset _ _ hw
    rw [Finset.mem_union] at hsub
    rcases hsub with hc | hs
    · exact hcoord w (vars_coeffDeriv_subset δ f hc)
    · have hsum := vars_sum_subset _ _ hs
      rw [Finset.mem_biUnion] at hsum
      obtain ⟨v, hv_er, hw_term⟩ := hsum
      have hv : v ∈ f.vars := Finset.mem_of_mem_erase hv_er
      have hmul := vars_mul _ _ hw_term
      rw [Finset.mem_union] at hmul
      rcases hmul with hp | hx
      · exact hcoord w (vars_pderiv_subset v f hp)
      · rw [vars_X, Finset.mem_singleton] at hx
        rw [hx]
        exact hcoord v hv
  · intro w hw hw1
    have hsub := vars_add_subset _ _ hw
    rw [Finset.mem_union] at hsub
    rcases hsub with hc | hs
    · have hle := hord w (vars_coeffDeriv_subset δ f hc) hw1
      omega
    · have hsum := vars_sum_subset _ _ hs
      rw [Finset.mem_biUnion] at hsum
      obtain ⟨v, hv_er, hw_term⟩ := hsum
      have hv_ne : v ≠ (i₀, m) := Finset.ne_of_mem_erase hv_er
      have hv : v ∈ f.vars := Finset.mem_of_mem_erase hv_er
      have hmul := vars_mul _ _ hw_term
      rw [Finset.mem_union] at hmul
      rcases hmul with hp | hx
      · have hle := hord w (vars_pderiv_subset v f hp) hw1
        omega
      · rw [vars_X, Finset.mem_singleton] at hx
        have hv1 : v.1 = i₀ := by
          have : w.1 = v.1 := by rw [hx]
          exact this.symm.trans hw1
        have hle := hord v hv hv1
        have hv2_ne : v.2 ≠ m := by
          intro hm
          exact hv_ne (Prod.ext hv1 hm)
        have hw2 : w.2 = v.2 + 1 := by rw [hx]
        omega

private lemma diffDeriv_separant_iterate {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    {f : MvPolynomial (Fin n × ℕ) K} {i₀ : Fin n} {m : ℕ} {P_coord : Fin n → Prop}
    (hcoord : ∀ v ∈ f.vars, P_coord v.1)
    (hord : ∀ v ∈ f.vars, v.1 = i₀ → v.2 ≤ m)
    (hmem : (i₀, m) ∈ f.vars) :
    ∀ r : ℕ, ∃ g : MvPolynomial (Fin n × ℕ) K,
      (diffDeriv δ)^[r + 1] f = pderiv (i₀, m) f * X (i₀, m + r + 1) + g ∧
      (∀ w ∈ g.vars, P_coord w.1) ∧
      (∀ w ∈ g.vars, w.1 = i₀ → w.2 < m + r + 1) := by
  classical
  have hPi₀ : P_coord i₀ := hcoord (i₀, m) hmem
  intro r
  induction r with
  | zero =>
    simpa only [zero_add, add_zero, Function.iterate_one] using
      diffDeriv_separant_step_one δ hcoord hord hmem
  | succ r ih =>
    obtain ⟨g, hiter, hg_coord, hg_ord⟩ := ih
    let S : MvPolynomial (Fin n × ℕ) K := pderiv (i₀, m) f
    let g' : MvPolynomial (Fin n × ℕ) K :=
      diffDeriv δ S * X (i₀, m + r + 1) + diffDeriv δ g
    refine ⟨g', ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hiter, diffDeriv_add, diffDeriv_mul, diffDeriv_X]
      dsimp only [S, g']
      have heq : m + r + 1 + 1 = m + (r + 1) + 1 := by omega
      rw [heq]
      ring
    · intro w hw
      have hsub := vars_add_subset _ _ hw
      rw [Finset.mem_union] at hsub
      rcases hsub with h1 | h2
      · have hmul := vars_mul _ _ h1
        rw [Finset.mem_union] at hmul
        rcases hmul with hdS | hX
        · rcases mem_vars_diffDeriv δ hdS with hS | ⟨k, hk, _⟩
          · exact hcoord w (vars_pderiv_subset _ _ hS)
          · exact hcoord (w.1, k) (vars_pderiv_subset _ _ hk)
        · rw [vars_X, Finset.mem_singleton] at hX
          rw [hX]
          exact hPi₀
      · rcases mem_vars_diffDeriv δ h2 with hg | ⟨k, hk, _⟩
        · exact hg_coord w hg
        · exact hg_coord (w.1, k) hk
    · intro w hw hw1
      have hsub := vars_add_subset _ _ hw
      rw [Finset.mem_union] at hsub
      rcases hsub with h1 | h2
      · have hmul := vars_mul _ _ h1
        rw [Finset.mem_union] at hmul
        rcases hmul with hdS | hX
        · rcases mem_vars_diffDeriv δ hdS with hS | ⟨k, hk, hk2⟩
          · have hle := hord w (vars_pderiv_subset _ _ hS) hw1
            omega
          · have hle := hord (w.1, k) (vars_pderiv_subset _ _ hk) hw1
            dsimp only at hle
            omega
        · rw [vars_X, Finset.mem_singleton] at hX
          rw [hX]
          dsimp only
          omega
      · rcases mem_vars_diffDeriv δ h2 with hg | ⟨k, hk, hk2⟩
        · have hlt := hg_ord w hg hw1
          omega
        · have hlt := hg_ord (w.1, k) hk hw1
          dsimp only at hlt
          omega

/-! ### Section 3: `ord` and `jacobiNumber` helper lemmas -/

private lemma ord_eq_bot_iff {K : Type u} [Field K] {n : ℕ} (j : Fin n)
    (f : MvPolynomial (Fin n × ℕ) K) :
    ord j f = ⊥ ↔ ∀ v ∈ f.vars, v.1 ≠ j := by
  unfold ord
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h v hv hv1
    exact WithBot.coe_ne_bot (h v (Finset.mem_filter.mpr ⟨hv, hv1⟩))
  · intro h v hv
    rw [Finset.mem_filter] at hv
    exact absurd hv.2 (h v hv.1)

private lemma mem_vars_of_ord_eq_coe {K : Type u} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n × ℕ) K} {m : ℕ} (h : ord j f = (m : WithBot ℕ)) :
    (j, m) ∈ f.vars := by
  unfold ord at h
  have hne : (f.vars.filter (fun v => v.1 = j)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sup_empty] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨v, hv, hv_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun v => (v.2 : WithBot ℕ))
  rw [h] at hv_eq
  have hv2 : v.2 = m := WithBot.coe_injective hv_eq.symm
  rw [Finset.mem_filter] at hv
  have hveq : v = (j, m) := Prod.ext hv.2 hv2
  rw [← hveq]
  exact hv.1

private lemma le_of_ord_eq_coe {K : Type u} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n × ℕ) K} {m : ℕ} (h : ord j f = (m : WithBot ℕ))
    {v : Fin n × ℕ} (hv : v ∈ f.vars) (hv1 : v.1 = j) : v.2 ≤ m := by
  have hle : (v.2 : WithBot ℕ) ≤ ord j f := by
    unfold ord
    exact Finset.le_sup (f := fun v : Fin n × ℕ => (v.2 : WithBot ℕ))
      (Finset.mem_filter.mpr ⟨hv, hv1⟩)
  rw [h] at hle
  exact WithBot.coe_le_coe.mp hle

private lemma vars_nonempty_of_mem_prime {K : Type u} [Field K] {σ : Type*}
    {P : Ideal (MvPolynomial σ K)} (hP : P.IsPrime)
    {f : MvPolynomial σ K} (hfP : f ∈ P) (hf0 : f ≠ 0) :
    f.vars.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  let c : K := f.coeff 0
  have hC : f = C c := vars_eq_empty_iff_eq_C.mp hemp
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact hf0 hC
  have h1 : (1 : MvPolynomial σ K) ∈ P := by
    have hmul : C c⁻¹ * f = 1 := by
      rw [hC, ← map_mul, inv_mul_cancel₀ hc0, map_one]
    rw [← hmul]
    exact P.mul_mem_left _ hfP
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)

private lemma exists_ord_eq_coe_of_decoupled {K : Type u} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} (hP : P.IsPrime)
    {i : Fin n} {f : MvPolynomial (Fin n × ℕ) K} (hfP : f ∈ P) (hf0 : f ≠ 0)
    (hother : ∀ j : Fin n, i ≠ j → ord j f = ⊥) :
    ∃ m : ℕ, ord i f = (m : WithBot ℕ) := by
  have hne : ord i f ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv⟩ := vars_nonempty_of_mem_prime hP hfP hf0
    by_cases hvi : v.1 = i
    · exact (ord_eq_bot_iff i f).mp hbot v hv hvi
    · exact (ord_eq_bot_iff v.1 f).mp (hother v.1 (Ne.symm hvi)) v hv rfl
  exact WithBot.ne_bot_iff_exists.mp hne |>.imp fun m hm => hm.symm

private lemma withBot_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i : WithBot ℕ) = ((∑ i ∈ s, f i : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    rfl

private lemma withBot_sum_eq_bot_of_mem {ι : Type*} (s : Finset ι) (f : ι → WithBot ℕ)
    {i : ι} (hi : i ∈ s) (hbot : f i = ⊥) :
    ∑ j ∈ s, f j = ⊥ := by
  classical
  rw [← Finset.add_sum_erase s f hi, hbot, WithBot.bot_add]

private lemma jacobiNumber_comp_perm {K : Type u} [Field K] {n : ℕ}
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (σ : Equiv.Perm (Fin n)) :
    jacobiNumber (fun i => U (σ i)) = jacobiNumber U := by
  unfold jacobiNumber
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ρ _ => ?_
    have heq : ∑ i : Fin n, ord i (U (σ (ρ i))) = ∑ i : Fin n, ord i (U ((ρ.trans σ) i)) :=
      Finset.sum_congr rfl fun i _ => rfl
    rw [heq]
    exact Finset.le_sup (f := fun τ : Equiv.Perm (Fin n) => ∑ i, ord i (U (τ i)))
      (Finset.mem_univ (ρ.trans σ))
  · refine Finset.sup_le fun ρ _ => ?_
    have heq : ∑ i : Fin n, ord i (U (ρ i)) = ∑ i : Fin n, ord i (U (σ ((ρ.trans σ.symm) i))) :=
      Finset.sum_congr rfl fun i _ => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [heq]
    exact Finset.le_sup (f := fun τ : Equiv.Perm (Fin n) => ∑ i, ord i (U (σ (τ i))))
      (Finset.mem_univ (ρ.trans σ.symm))

private lemma jacobiNumber_of_decoupled {K : Type u} [Field K] {n : ℕ}
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (m : Fin n → ℕ)
    (hdiag : ∀ i : Fin n, ord i (U i) = (m i : WithBot ℕ))
    (hoff : ∀ i j : Fin n, i ≠ j → ord j (U i) = ⊥) :
    jacobiNumber U = ((∑ i : Fin n, m i : ℕ) : WithBot ℕ) := by
  unfold jacobiNumber
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun σ _ => ?_
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.coe_one, id_eq, hdiag, withBot_sum_coe]
      exact le_rfl
    · have hex : ∃ i : Fin n, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      rw [withBot_sum_eq_bot_of_mem Finset.univ _ (Finset.mem_univ i) (hoff (σ i) i hi)]
      exact bot_le
  · have h1 := Finset.le_sup (f := fun σ : Equiv.Perm (Fin n) => ∑ i, ord i (U (σ i)))
      (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    simpa only [Equiv.Perm.coe_one, id_eq, hdiag, withBot_sum_coe] using h1

private lemma exists_jacobiNumber_ge_of_perm_pair {K : Type u} [Field K] {n : ℕ}
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ)
    (hord : ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ)) :
    ∃ M : ℕ, jacobiNumber U = (M : WithBot ℕ) ∧ ∑ i : Fin n, m i ≤ M := by
  have hle : ((∑ i : Fin n, m i : ℕ) : WithBot ℕ) ≤ jacobiNumber U := by
    let ρ : Equiv.Perm (Fin n) := τ.symm.trans σ
    have hsum : ∑ k : Fin n, ord k (U (ρ k)) = ((∑ i : Fin n, m i : ℕ) : WithBot ℕ) := by
      rw [← Equiv.sum_comp τ (fun k : Fin n => ord k (U (ρ k)))]
      simp only [ρ, Equiv.trans_apply, Equiv.symm_apply_apply, hord, withBot_sum_coe]
    rw [← hsum]
    unfold jacobiNumber
    exact Finset.le_sup (f := fun π : Equiv.Perm (Fin n) => ∑ k, ord k (U (π k)))
      (Finset.mem_univ ρ)
  have hne : jacobiNumber U ≠ ⊥ := by
    intro hbot
    rw [hbot] at hle
    exact WithBot.coe_ne_bot (le_bot_iff.mp hle)
  obtain ⟨M, hM⟩ := WithBot.ne_bot_iff_exists.mp hne
  refine ⟨M, hM.symm, ?_⟩
  rw [← hM] at hle
  exact WithBot.coe_le_coe.mp hle

/-! ### Section 4: Algebraic closure and transcendence degree toolkit -/

private lemma derivative_aeval_eq_aeval_pderiv {K : Type u} [Field K] {σ : Type*}
    {T : Type*} [CommRing T] [Algebra K T]
    (v₀ : σ) (φ : σ → Polynomial T)
    (hφ₀ : φ v₀ = Polynomial.X)
    (hφ_other : ∀ w : σ, w ≠ v₀ → Polynomial.derivative (φ w) = 0)
    (g : MvPolynomial σ K) :
    Polynomial.derivative (aeval φ g) = aeval φ (pderiv v₀ g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero]
    change Polynomial.derivative (Polynomial.C (algebraMap K T a)) = 0
    exact Polynomial.derivative_C
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p w hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, pderiv_mul]
    by_cases hw : w = v₀
    · subst hw
      simp only [hφ₀, Polynomial.derivative_X, pderiv_X_self, mul_one, map_add, map_mul, aeval_X]
    · simp only [hφ_other w hw, mul_zero, add_zero, pderiv_X_of_ne hw, mul_zero, add_zero,
        map_mul, aeval_X]

private lemma isAlgebraic_of_mem_prime_pderiv_not_mem {K : Type u} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} [P.IsPrime]
    (S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P))
    {f : MvPolynomial (Fin n × ℕ) K} {v₀ : Fin n × ℕ}
    (hfP : f ∈ P) (hpderiv : pderiv v₀ f ∉ P)
    (hvars : ∀ w ∈ f.vars, w ≠ v₀ → IsAlgebraic S (Ideal.Quotient.mk P (X w))) :
    IsAlgebraic S (Ideal.Quotient.mk P (X v₀)) := by
  classical
  let A := MvPolynomial (Fin n × ℕ) K ⧸ P
  let T : Subalgebra S A := Subalgebra.algebraicClosure S A
  let TK : Subalgebra K A := T.restrictScalars K
  let y : Fin n × ℕ → A := fun v => Ideal.Quotient.mk P (X v)
  let φ : Fin n × ℕ → Polynomial TK := fun w =>
    if w = v₀ then Polynomial.X
    else if hw : y w ∈ TK then Polynomial.C ⟨y w, hw⟩
    else 0
  have hφ₀ : φ v₀ = Polynomial.X := by simp [φ]
  have hφ_other : ∀ w, w ≠ v₀ → Polynomial.derivative (φ w) = 0 := by
    intro w hw
    simp only [φ, hw, ↓reduceIte]
    split_ifs
    · exact Polynomial.derivative_C
    · exact Polynomial.derivative_zero
  let ψ : Polynomial TK →ₐ[K] A := (Polynomial.aeval (y v₀)).restrictScalars K
  have hψ_aeval : ∀ g : MvPolynomial (Fin n × ℕ) K,
      (∀ w ∈ g.vars, w ≠ v₀ → y w ∈ TK) →
      ψ (aeval φ g) = Ideal.Quotient.mkₐ K P g := by
    intro g hg
    change ((ψ.comp (aeval φ)).toRingHom) g = (Ideal.Quotient.mkₐ K P).toRingHom g
    refine hom_congr_vars ?_ ?_ rfl
    · ext a
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply,
        RingHom.coe_coe, AlgHom.comp_apply, aeval_C, AlgHom.commutes, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    · intro w hw _
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, aeval_X,
        Ideal.Quotient.mkₐ_eq_mk]
      by_cases hw0 : w = v₀
      · subst hw0
        simp [ψ, hφ₀, y]
      · have hmem : y w ∈ TK := hg w hw hw0
        simp [ψ, φ, hw0, hmem, y]
  let q : Polynomial TK := aeval φ f
  have hq_eval : Polynomial.aeval (y v₀) q = 0 := by
    change ψ (aeval φ f) = 0
    rw [hψ_aeval f (fun w hw hw0 => hvars w hw hw0), Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hderiv0 : Polynomial.derivative q = 0 := by rw [hq0, Polynomial.derivative_zero]
    have hderiv_eq : Polynomial.derivative q = aeval φ (pderiv v₀ f) :=
      derivative_aeval_eq_aeval_pderiv v₀ φ hφ₀ hφ_other f
    have hval : ψ (aeval φ (pderiv v₀ f)) = 0 := by
      rw [← hderiv_eq, hderiv0, map_zero]
    rw [hψ_aeval (pderiv v₀ f) (fun w hw hw0 => hvars w (vars_pderiv_subset v₀ f hw) hw0),
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hval
    exact hpderiv hval
  have halg_TK : IsAlgebraic TK (y v₀) := ⟨q, hq_ne, hq_eval⟩
  let e : TK ≃+* T :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have halg_T : IsAlgebraic T (y v₀) := by
    obtain ⟨p, hp_ne, hp_eval⟩ := halg_TK
    refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp_eval
  have : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq (R := S) (S := T) (A := A) fun _ => rfl
  exact IsAlgebraic.restrictScalars (R := S) (S := T) (A := A) halg_T

private lemma isAlgebraic_mk_of_forall_vars {K : Type u} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} [P.IsPrime]
    (S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P))
    {g : MvPolynomial (Fin n × ℕ) K}
    (hg : ∀ v ∈ g.vars, IsAlgebraic S (Ideal.Quotient.mk P (X v))) :
    IsAlgebraic S (Ideal.Quotient.mk P g) := by
  let A := MvPolynomial (Fin n × ℕ) K ⧸ P
  let TK : Subalgebra K A := (Subalgebra.algebraicClosure S A).restrictScalars K
  have hg_supp : g ∈ supported K {v : Fin n × ℕ | IsAlgebraic S (Ideal.Quotient.mk P (X v))} := by
    rw [mem_supported]
    intro v hv
    exact hg v hv
  have hmap : supported K {v : Fin n × ℕ | IsAlgebraic S (Ideal.Quotient.mk P (X v))} ≤
      TK.comap (Ideal.Quotient.mkₐ K P) := by
    rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  exact hmap hg_supp

private lemma trdeg_le_card_of_forall_isAlgebraic {K : Type u} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} [P.IsPrime]
    (B : Finset (Fin n × ℕ))
    (hall : ∀ v : Fin n × ℕ,
      IsAlgebraic (Algebra.adjoin K
        ((fun b => Ideal.Quotient.mk P (X b)) '' (B : Set (Fin n × ℕ))))
        (Ideal.Quotient.mk P (X v))) :
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (B.card : Cardinal) := by
  classical
  let A := MvPolynomial (Fin n × ℕ) K ⧸ P
  let Bf : Finset A := B.image (fun b => Ideal.Quotient.mk P (X b))
  let s : Set A := (fun b => Ideal.Quotient.mk P (X b)) '' (B : Set (Fin n × ℕ))
  let S : Subalgebra K A := Algebra.adjoin K s
  have hs_eq : s = (Bf : Set A) := by
    ext x
    simp [s, Bf]
  have : Algebra.IsAlgebraic S A := by
    refine ⟨fun a => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact isAlgebraic_mk_of_forall_vars S (fun v _ => hall v)
  have h1 : Algebra.trdeg K A ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk K s
  have h2 : Cardinal.mk s = (Bf.card : Cardinal) := by
    rw [hs_eq]
    exact Cardinal.mk_coe_finset (s := Bf)
  have h3 : (Bf.card : Cardinal) ≤ (B.card : Cardinal) :=
    Nat.cast_le.mpr Finset.card_image_le
  exact h1.trans (h2.le.trans h3)

private lemma isAlgebraic_of_separant_relation {K : Type u} [Field K] {n : ℕ}
    (δ : Derivation ℤ K K)
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} [P.IsPrime]
    (hdiff : ∀ p ∈ P, diffDeriv δ p ∈ P)
    (S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P))
    {f : MvPolynomial (Fin n × ℕ) K} {i₀ : Fin n} {m : ℕ} {P_coord : Fin n → Prop}
    (hfP : f ∈ P)
    (hcoord : ∀ v ∈ f.vars, P_coord v.1)
    (hord : ∀ v ∈ f.vars, v.1 = i₀ → v.2 ≤ m)
    (hmem : (i₀, m) ∈ f.vars)
    (hpderiv : pderiv (i₀, m) f ∉ P)
    (hother : ∀ j : Fin n, P_coord j → j ≠ i₀ → ∀ k : ℕ,
      IsAlgebraic S (Ideal.Quotient.mk P (X (j, k))))
    (hbelow : ∀ l : ℕ, l < m → IsAlgebraic S (Ideal.Quotient.mk P (X (i₀, l)))) :
    ∀ k : ℕ, IsAlgebraic S (Ideal.Quotient.mk P (X (i₀, k))) := by
  have hm_alg : IsAlgebraic S (Ideal.Quotient.mk P (X (i₀, m))) := by
    refine isAlgebraic_of_mem_prime_pderiv_not_mem S hfP hpderiv ?_
    intro w hw hwne
    by_cases hw1 : w.1 = i₀
    · have hle := hord w hw hw1
      have hlt : w.2 < m := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (Prod.ext hw1 h) hwne
      have hweq : w = (i₀, w.2) := Prod.ext hw1 rfl
      rw [hweq]
      exact hbelow w.2 hlt
    · have hweq : w = (w.1, w.2) := Prod.ext rfl rfl
      rw [hweq]
      exact hother w.1 (hcoord w hw) hw1 w.2
  have hS_alg : IsAlgebraic S (Ideal.Quotient.mk P (pderiv (i₀, m) f)) := by
    refine isAlgebraic_mk_of_forall_vars S fun w hw => ?_
    have hwf : w ∈ f.vars := vars_pderiv_subset _ _ hw
    by_cases hw1 : w.1 = i₀
    · have hle := hord w hwf hw1
      have hweq : w = (i₀, w.2) := Prod.ext hw1 rfl
      rw [hweq]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hbelow w.2 hlt
      · rw [heq]; exact hm_alg
    · have hweq : w = (w.1, w.2) := Prod.ext rfl rfl
      rw [hweq]
      exact hother w.1 (hcoord w hwf) hw1 w.2
  have hS_ne : Ideal.Quotient.mk P (pderiv (i₀, m) f) ≠ 0 := by
    intro h0
    exact hpderiv (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · exact hbelow k hlt
    · exact hm_alg
    · let r : ℕ := k - m - 1
      have hkr : m + r + 1 = k := by omega
      obtain ⟨g, hiter, hg_coord, hg_ord⟩ := diffDeriv_separant_iterate δ hcoord hord hmem r
      have hiter_mem : (diffDeriv δ)^[r + 1] f ∈ P := diffDeriv_iterate_mem δ hdiff hfP (r + 1)
      have hq0 : Ideal.Quotient.mk P ((diffDeriv δ)^[r + 1] f) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hiter_mem
      rw [hiter, hkr, map_add, map_mul] at hq0
      have hprod_eq : Ideal.Quotient.mk P (pderiv (i₀, m) f) * Ideal.Quotient.mk P (X (i₀, k)) =
          -(Ideal.Quotient.mk P g) := eq_neg_of_add_eq_zero_left hq0
      have hg_alg : IsAlgebraic S (Ideal.Quotient.mk P g) := by
        refine isAlgebraic_mk_of_forall_vars S fun w hw => ?_
        by_cases hw1 : w.1 = i₀
        · have hlt := hg_ord w hw hw1
          rw [hkr] at hlt
          have hweq : w = (i₀, w.2) := Prod.ext hw1 rfl
          rw [hweq]
          exact ih w.2 hlt
        · have hweq : w = (w.1, w.2) := Prod.ext rfl rfl
          rw [hweq]
          exact hother w.1 (hg_coord w hw) hw1 w.2
      have hprod_alg :
          IsAlgebraic S (Ideal.Quotient.mk P (pderiv (i₀, m) f) * Ideal.Quotient.mk P (X (i₀, k))) := by
        rw [hprod_eq]
        exact hg_alg.neg
      exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hS_ne) hS_alg hprod_alg

/-! ### Section 5: 1-variable Ritt induction (handles singular components) -/

private lemma ritt_single_var_algebraic {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (δ : Derivation ℤ K K)
    {P : Ideal (MvPolynomial (Fin n × ℕ) K)} [hP : P.IsPrime]
    (hdiff : ∀ p ∈ P, diffDeriv δ p ∈ P)
    (S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P))
    (i₀ : Fin n) :
    ∀ (m d : ℕ) (f : MvPolynomial (Fin n × ℕ) K),
      f ∈ P → f ≠ 0 →
      (∀ v ∈ f.vars, v.1 = i₀) →
      (∀ v ∈ f.vars, v.2 ≤ m) →
      f.degreeOf (i₀, m) ≤ d →
      (∀ l : ℕ, l < m → IsAlgebraic S (Ideal.Quotient.mk P (X (i₀, l)))) →
      ∀ k : ℕ, IsAlgebraic S (Ideal.Quotient.mk P (X (i₀, k))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihd =>
      intro f hfP hf0 hcoord hord hdeg hbelow
      by_cases hmem : (i₀, m) ∈ f.vars
      · let g : MvPolynomial (Fin n × ℕ) K := pderiv (i₀, m) f
        by_cases hgP : g ∈ P
        · have hg0 : g ≠ 0 := pderiv_ne_zero_of_mem_vars hmem
          have hg_sub : g.vars ⊆ f.vars := vars_pderiv_subset _ _
          have hg_deg_lt : g.degreeOf (i₀, m) < d :=
            lt_of_lt_of_le (degreeOf_pderiv_lt hmem) hdeg
          exact ihd (g.degreeOf (i₀, m)) hg_deg_lt g hgP hg0
            (fun v hv => hcoord v (hg_sub hv))
            (fun v hv => hord v (hg_sub hv))
            le_rfl hbelow
        · exact isAlgebraic_of_separant_relation δ hdiff S hfP
            (P_coord := fun j => j = i₀) hcoord
            (fun v hv _ => hord v hv) hmem hgP
            (fun j hj hne => absurd hj hne) hbelow
      · obtain ⟨v₀, hv₀⟩ := vars_nonempty_of_mem_prime hP hfP hf0
        have hv₀_1 : v₀.1 = i₀ := hcoord v₀ hv₀
        have hv₀_le : v₀.2 ≤ m := hord v₀ hv₀
        have hv₀_ne : v₀.2 ≠ m := fun heq => by
          have hveq : v₀ = (i₀, m) := Prod.ext hv₀_1 heq
          exact hmem (hveq ▸ hv₀)
        have hm_pos : 0 < m := by omega
        refine ihm (m - 1) (by omega) (f.degreeOf (i₀, m - 1)) f hfP hf0 hcoord ?_ le_rfl ?_
        · intro v hv
          have hv1 : v.1 = i₀ := hcoord v hv
          have hvle : v.2 ≤ m := hord v hv
          have hvne : v.2 ≠ m := fun heq => by
            have hveq : v = (i₀, m) := Prod.ext hv1 heq
            exact hmem (hveq ▸ hv)
          omega
        · intro l hl
          exact hbelow l (by omega)

/-! ### Section 6: Nonvanishing of equations in decoupled components -/

private def splitVarEquiv {n : ℕ} (i₀ : Fin n) :
    (Fin n × ℕ) ≃ ℕ ⊕ {v : Fin n × ℕ // v.1 ≠ i₀} where
  toFun v := if h : v.1 = i₀ then Sum.inl v.2 else Sum.inr ⟨v, h⟩
  invFun := Sum.elim (fun k => (i₀, k)) Subtype.val
  left_inv v := by
    dsimp only
    split_ifs with h
    · exact Prod.ext h.symm rfl
    · rfl
  right_inv x := by
    cases x with
    | inl k => simp
    | inr a => simp [a.2]

private noncomputable def splitPolyEquiv (K : Type u) [Field K] {n : ℕ} (i₀ : Fin n) :
    MvPolynomial (Fin n × ℕ) K ≃ₐ[K] MvPolynomial ℕ (MvPolynomial {v : Fin n × ℕ // v.1 ≠ i₀} K) :=
  (renameEquiv K (splitVarEquiv i₀)).trans (sumAlgEquiv K ℕ {v : Fin n × ℕ // v.1 ≠ i₀})

private lemma splitPolyEquiv_rename {K : Type u} [Field K] {n : ℕ} (i₀ : Fin n)
    (c : MvPolynomial {v : Fin n × ℕ // v.1 ≠ i₀} K) :
    splitPolyEquiv K i₀ (rename Subtype.val c) = C c := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    simp only [splitPolyEquiv, AlgEquiv.trans_apply, rename_C, renameEquiv_apply, sumAlgEquiv_C_inl]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, hp]
    simp only [splitPolyEquiv, AlgEquiv.trans_apply, rename_X, renameEquiv_apply,
      splitVarEquiv, Equiv.coe_fn_mk, a.2, ↓reduceDIte, sumAlgEquiv_X_inr]
    rw [← map_mul]

private lemma splitPolyEquiv_symm_C {K : Type u} [Field K] {n : ℕ} (i₀ : Fin n)
    (c : MvPolynomial {v : Fin n × ℕ // v.1 ≠ i₀} K) :
    (splitPolyEquiv K i₀).symm (C c) = rename Subtype.val c := by
  rw [← splitPolyEquiv_rename i₀ c, AlgEquiv.symm_apply_apply]

private lemma splitPolyEquiv_X_self {K : Type u} [Field K] {n : ℕ} (i₀ : Fin n) (k : ℕ) :
    splitPolyEquiv K i₀ (X (i₀, k)) = X k := by
  simp [splitPolyEquiv, splitVarEquiv]

private lemma splitPoly_decomp {K : Type u} [Field K] {n : ℕ} (i₀ : Fin n)
    (f : MvPolynomial (Fin n × ℕ) K) :
    f = ∑ d ∈ (splitPolyEquiv K i₀ f).support,
      rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d) *
        (splitPolyEquiv K i₀).symm (monomial d 1) := by
  have hsum : splitPolyEquiv K i₀ f =
      ∑ d ∈ (splitPolyEquiv K i₀ f).support,
        C ((splitPolyEquiv K i₀ f).coeff d) * monomial d 1 := by
    conv_lhs => rw [(splitPolyEquiv K i₀ f).as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [C_mul_monomial, mul_one]
  calc f = (splitPolyEquiv K i₀).symm (splitPolyEquiv K i₀ f) :=
        ((splitPolyEquiv K i₀).symm_apply_apply f).symm
    _ = (splitPolyEquiv K i₀).symm
        (∑ d ∈ (splitPolyEquiv K i₀ f).support,
          C ((splitPolyEquiv K i₀ f).coeff d) * monomial d 1) := congrArg _ hsum
    _ = ∑ d ∈ (splitPolyEquiv K i₀ f).support,
        (splitPolyEquiv K i₀).symm (C ((splitPolyEquiv K i₀ f).coeff d)) *
          (splitPolyEquiv K i₀).symm (monomial d 1) := by
        simp only [map_sum, map_mul]
    _ = ∑ d ∈ (splitPolyEquiv K i₀ f).support,
        rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d) *
          (splitPolyEquiv K i₀).symm (monomial d 1) := by
        simp only [splitPolyEquiv_symm_C]

private noncomputable def dropCoordMap {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (i₀ : Fin n) :
    MvPolynomial (Fin n × ℕ) K →ₐ[K]
      MvPolynomial ℕ (MvPolynomial {v : Fin n × ℕ // v.1 ≠ i₀} K ⧸
        Ideal.comap (rename (Subtype.val : {v : Fin n × ℕ // v.1 ≠ i₀} → Fin n × ℕ)).toRingHom P) :=
  (mapAlgHom (Ideal.Quotient.mkₐ K
    (Ideal.comap (rename (Subtype.val : {v : Fin n × ℕ // v.1 ≠ i₀} → Fin n × ℕ)).toRingHom P))).comp
    (splitPolyEquiv K i₀).toAlgHom

private noncomputable def dropCoordIdeal {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (i₀ : Fin n) :
    Ideal (MvPolynomial (Fin n × ℕ) K) :=
  RingHom.ker (dropCoordMap P i₀).toRingHom

private lemma mem_dropCoordIdeal_iff {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (i₀ : Fin n) (f : MvPolynomial (Fin n × ℕ) K) :
    f ∈ dropCoordIdeal P i₀ ↔
      ∀ d : ℕ →₀ ℕ, rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d) ∈ P := by
  change dropCoordMap P i₀ f = 0 ↔ _
  simp only [dropCoordMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change map (Ideal.Quotient.mkₐ K _).toRingHom (splitPolyEquiv K i₀ f) = 0 ↔ _
  rw [MvPolynomial.ext_iff]
  refine forall_congr' fun d => ?_
  rw [coeff_map, coeff_zero]
  change Ideal.Quotient.mk _ ((splitPolyEquiv K i₀ f).coeff d) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rfl

private lemma dropCoordIdeal_isPrime {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) [P.IsPrime] (i₀ : Fin n) :
    (dropCoordIdeal P i₀).IsPrime := by
  have : (Ideal.comap (rename (Subtype.val : {v : Fin n × ℕ // v.1 ≠ i₀} → Fin n × ℕ)).toRingHom P).IsPrime :=
    Ideal.IsPrime.comap _
  have : IsDomain (MvPolynomial {v : Fin n × ℕ // v.1 ≠ i₀} K ⧸
      Ideal.comap (rename (Subtype.val : {v : Fin n × ℕ // v.1 ≠ i₀} → Fin n × ℕ)).toRingHom P) :=
    Ideal.Quotient.isDomain _
  exact RingHom.ker_isPrime (dropCoordMap P i₀).toRingHom

private lemma dropCoordIdeal_le {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (i₀ : Fin n) :
    dropCoordIdeal P i₀ ≤ P := by
  intro f hfQ
  rw [splitPoly_decomp i₀ f]
  refine P.sum_mem fun d _ => P.mul_mem_right _ ((mem_dropCoordIdeal_iff P i₀ f).mp hfQ d)

private lemma rename_mem_dropCoordIdeal {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (i₀ : Fin n)
    (g : MvPolynomial {v : Fin n × ℕ // v.1 ≠ i₀} K)
    (hgP : rename Subtype.val g ∈ P) :
    rename Subtype.val g ∈ dropCoordIdeal P i₀ := by
  change dropCoordMap P i₀ (rename Subtype.val g) = 0
  simp only [dropCoordMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitPolyEquiv_rename]
  change map (Ideal.Quotient.mkₐ K _).toRingHom (C g) = 0
  rw [map_C]
  change C (Ideal.Quotient.mk _ g) = 0
  have hg₀ : g ∈ Ideal.comap
      (rename (Subtype.val : {v : Fin n × ℕ // v.1 ≠ i₀} → Fin n × ℕ)).toRingHom P := hgP
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg₀, map_zero]

private lemma dropCoordIdeal_diff {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P) (i₀ : Fin n) :
    ∀ f ∈ dropCoordIdeal P i₀, diffDeriv δ f ∈ dropCoordIdeal P i₀ := by
  classical
  intro f hfQ
  rw [show diffDeriv δ f =
      diffDeriv δ (∑ d ∈ (splitPolyEquiv K i₀ f).support,
        rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d) *
          (splitPolyEquiv K i₀).symm (monomial d 1)) from
    congrArg (diffDeriv δ) (splitPoly_decomp i₀ f)]
  rw [diffDeriv_sum]
  refine (dropCoordIdeal P i₀).sum_mem fun d _ => ?_
  rw [diffDeriv_mul]
  have hcP : rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d) ∈ P :=
    (mem_dropCoordIdeal_iff P i₀ f).mp hfQ d
  refine (dropCoordIdeal P i₀).add_mem
    ((dropCoordIdeal P i₀).mul_mem_right _ (rename_mem_dropCoordIdeal P i₀ _ hcP)) ?_
  refine (dropCoordIdeal P i₀).mul_mem_right _ ?_
  have hvars_ι : ∀ v ∈ (rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d)).vars, v.1 ≠ i₀ := by
    intro v hv
    have hren := vars_rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d) hv
    rw [Finset.mem_image] at hren
    obtain ⟨a, _, rfl⟩ := hren
    exact a.2
  have hvars_d : ↑(diffDeriv δ (rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d))).vars ⊆
      {v : Fin n × ℕ | v.1 ≠ i₀} := by
    intro w hw
    rcases mem_vars_diffDeriv δ hw with h1 | ⟨k, hk, _⟩
    · exact hvars_ι w h1
    · exact hvars_ι (w.1, k) hk
  have hmem_supp : diffDeriv δ (rename Subtype.val ((splitPolyEquiv K i₀ f).coeff d)) ∈
      supported K {v : Fin n × ℕ | v.1 ≠ i₀} :=
    mem_supported.mpr hvars_d
  rw [supported_eq_range_rename, AlgHom.mem_range] at hmem_supp
  obtain ⟨h, hh⟩ := hmem_supp
  rw [← hh]
  exact rename_mem_dropCoordIdeal P i₀ h (hh.symm ▸ hP_diff _ hcP)

private lemma dropCoordIdeal_algIndep {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) [hP : P.IsPrime] (i₀ : Fin n) :
    AlgebraicIndependent K (fun k : ℕ => Ideal.Quotient.mk (dropCoordIdeal P i₀) (X (i₀, k))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 : aeval (fun k : ℕ => X (i₀, k)) p ∈ dropCoordIdeal P i₀ := by
    have hcomp_hom : (Ideal.Quotient.mkₐ K (dropCoordIdeal P i₀)).comp
        (aeval (fun k : ℕ => X (i₀, k))) =
        aeval (fun k : ℕ => Ideal.Quotient.mk (dropCoordIdeal P i₀) (X (i₀, k))) := by
      ext k
      simp
    have hcomp : Ideal.Quotient.mk (dropCoordIdeal P i₀) (aeval (fun k : ℕ => X (i₀, k)) p) =
        aeval (fun k : ℕ => Ideal.Quotient.mk (dropCoordIdeal P i₀) (X (i₀, k))) p :=
      AlgHom.congr_fun hcomp_hom p
    rw [← hcomp] at hp
    exact Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hsplit : ∀ q : MvPolynomial ℕ K,
      splitPolyEquiv K i₀ (aeval (fun k : ℕ => X (i₀, k)) q) = map C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [aeval_C, map_C]
      change splitPolyEquiv K i₀ (C a) = C (C a)
      rw [← splitPolyEquiv_rename i₀ (C a), rename_C]
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, hq₁, hq₂]
    | mul_X q₁ k hq₁ =>
      simp only [map_mul, aeval_X, map_X, hq₁, splitPolyEquiv_X_self]
  have hmem := (mem_dropCoordIdeal_iff P i₀ _).mp h1
  rw [hsplit p] at hmem
  ext d
  rw [coeff_zero]
  have hd := hmem d
  rw [coeff_map, rename_C] at hd
  by_contra hne
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hd ((isUnit_iff_ne_zero.mpr hne).map C))

private lemma ne_zero_of_decoupled_component {K : Type u} [Field K] {n : ℕ}
    (δ : Derivation ℤ K K) (U : Fin n → MvPolynomial (Fin n × ℕ) K)
    (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (hfin : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0)
    (hdec : ∀ i j : Fin n, i ≠ j → ord j (U i) = ⊥) :
    ∀ i₀ : Fin n, U i₀ ≠ 0 := by
  intro i₀ hU0
  have : P.IsPrime := hcomp.prop.1
  let Q := dropCoordIdeal P i₀
  have hQ_U : ∀ i : Fin n, U i ∈ Q := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hU0]
      exact Q.zero_mem
    · have hvars_U : ↑(U i).vars ⊆ {v : Fin n × ℕ | v.1 ≠ i₀} := fun v hv =>
        (ord_eq_bot_iff i₀ (U i)).mp (hdec i i₀ hi) v hv
      have hmem_supp : U i ∈ supported K {v : Fin n × ℕ | v.1 ≠ i₀} :=
        mem_supported.mpr hvars_U
      rw [supported_eq_range_rename, AlgHom.mem_range] at hmem_supp
      obtain ⟨g, hg⟩ := hmem_supp
      rw [← hg]
      exact rename_mem_dropCoordIdeal P i₀ g (hg.symm ▸ hcomp.prop.2.2 i)
  have hQP : Q = P := le_antisymm (dropCoordIdeal_le P i₀)
    (hcomp.le_of_le ⟨dropCoordIdeal_isPrime P i₀, dropCoordIdeal_diff δ P hcomp.prop.2.1 i₀, hQ_U⟩
      (dropCoordIdeal_le P i₀))
  rw [← hQP] at hfin
  have hle := (dropCoordIdeal_algIndep P i₀).lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_denumerable, Cardinal.lift_aleph0, Cardinal.lift_id'] at hle
  exact not_le_of_gt hfin hle

/-! ### Section 7: Solving decoupled and permuted-triangular regimes -/

private lemma jacobi_of_decoupled {K : Type u} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    (n : ℕ) (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (hfin : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0)
    (hdec : ∀ i j : Fin n, i ≠ j → ord j (U i) = ⊥) :
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal) := by
  classical
  have hP_prime : P.IsPrime := hcomp.prop.1
  have hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P := hcomp.prop.2.1
  have hP_U : ∀ i, U i ∈ P := hcomp.prop.2.2
  have hne : ∀ i : Fin n, U i ≠ 0 := ne_zero_of_decoupled_component δ U P hcomp hfin hdec
  have hex : ∀ i : Fin n, ∃ m : ℕ, ord i (U i) = (m : WithBot ℕ) := fun i =>
    exists_ord_eq_coe_of_decoupled hP_prime (hP_U i) (hne i) (fun j hij => hdec i j hij)
  choose m hm using hex
  refine ⟨∑ i : Fin n, m i, jacobiNumber_of_decoupled U m hm hdec, ?_⟩
  let B : Finset (Fin n × ℕ) :=
    Finset.univ.biUnion (fun i : Fin n => (Finset.range (m i)).image (fun l => (i, l)))
  have hB_card : B.card = ∑ i : Fin n, m i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_image] at hxi hxj
      obtain ⟨a, _, rfl⟩ := hxi
      obtain ⟨b, _, hab⟩ := hxj
      exact hij (congrArg Prod.fst hab).symm
  rw [← hB_card]
  refine trdeg_le_card_of_forall_isAlgebraic B ?_
  intro v
  let s : Set (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
    (fun b => Ideal.Quotient.mk P (X b)) '' (B : Set (Fin n × ℕ))
  let S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P) := Algebra.adjoin K s
  have hcoord : ∀ w ∈ (U v.1).vars, w.1 = v.1 := by
    intro w hw
    by_contra hne'
    exact (ord_eq_bot_iff w.1 (U v.1)).mp (hdec v.1 w.1 (Ne.symm hne')) w hw rfl
  have hord : ∀ w ∈ (U v.1).vars, w.2 ≤ m v.1 := fun w hw =>
    le_of_ord_eq_coe (hm v.1) hw (hcoord w hw)
  have hbelow : ∀ l : ℕ, l < m v.1 → IsAlgebraic S (Ideal.Quotient.mk P (X (v.1, l))) := by
    intro l hl
    have hmemB : (v.1, l) ∈ B := by
      rw [Finset.mem_biUnion]
      exact ⟨v.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩⟩
    have hmems : Ideal.Quotient.mk P (X (v.1, l)) ∈ s := ⟨(v.1, l), hmemB, rfl⟩
    exact isAlgebraic_algebraMap (R := S) ⟨Ideal.Quotient.mk P (X (v.1, l)), Algebra.subset_adjoin hmems⟩
  have hres := ritt_single_var_algebraic δ hP_diff S v.1 (m v.1) ((U v.1).degreeOf (v.1, m v.1))
    (U v.1) (hP_U v.1) (hne v.1) hcoord hord le_rfl hbelow v.2
  exact hres

private lemma jacobi_of_perm_decoupled {K : Type u} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    (n : ℕ) (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (hfin : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0)
    (σ : Equiv.Perm (Fin n)) (hdec : ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥) :
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal) := by
  have hcomp' : IsComponent δ (fun i => U (σ i)) P := by
    refine ⟨⟨hcomp.prop.1, hcomp.prop.2.1, fun i => hcomp.prop.2.2 (σ i)⟩, ?_⟩
    intro Q ⟨hQp, hQd, hQU⟩ hQP
    exact hcomp.le_of_le ⟨hQp, hQd, fun i => by simpa using hQU (σ.symm i)⟩ hQP
  obtain ⟨m, hmJ, hmle⟩ := jacobi_of_decoupled δ n (fun i => U (σ i)) P hcomp' hfin hdec
  rw [jacobiNumber_comp_perm U σ] at hmJ
  exact ⟨m, hmJ, hmle⟩

private lemma jacobi_of_nonsingular_triangular {K : Type u} [Field K] (δ : Derivation ℤ K K)
    (n : ℕ) (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ)
    (htri : ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
      (∀ j : Fin n, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
      pderiv (τ i, m i) (U (σ i)) ∉ P) :
    ∃ M : ℕ, jacobiNumber U = (M : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (M : Cardinal) := by
  classical
  have hP_prime : P.IsPrime := hcomp.prop.1
  have hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P := hcomp.prop.2.1
  have hP_U : ∀ i, U i ∈ P := hcomp.prop.2.2
  obtain ⟨M, hJM, hsum_le⟩ :=
    exists_jacobiNumber_ge_of_perm_pair U σ τ m (fun i => (htri i).1)
  refine ⟨M, hJM, ?_⟩
  let B : Finset (Fin n × ℕ) :=
    Finset.univ.biUnion (fun i : Fin n => (Finset.range (m i)).image (fun l => (τ i, l)))
  have hB_card : B.card = ∑ i : Fin n, m i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_image] at hxi hxj
      obtain ⟨a, _, rfl⟩ := hxi
      obtain ⟨b, _, hab⟩ := hxj
      exact hij (τ.injective (congrArg Prod.fst hab).symm)
  let s : Set (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
    (fun b => Ideal.Quotient.mk P (X b)) '' (B : Set (Fin n × ℕ))
  let S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P) := Algebra.adjoin K s
  have halg_coord : ∀ r : ℕ, ∀ (hr : r < n), ∀ k : ℕ,
      IsAlgebraic S (Ideal.Quotient.mk P (X (τ ⟨r, hr⟩, k))) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ihr =>
      intro hr
      let i : Fin n := ⟨r, hr⟩
      have hcoord : ∀ v ∈ (U (σ i)).vars, τ.symm v.1 ≤ i := by
        intro v hv
        by_contra hnot
        have hlt : i < τ.symm v.1 := lt_of_not_ge hnot
        have hbot := (htri i).2.1 (τ.symm v.1) hlt
        rw [Equiv.apply_symm_apply] at hbot
        exact (ord_eq_bot_iff v.1 (U (σ i))).mp hbot v hv rfl
      have hord : ∀ v ∈ (U (σ i)).vars, v.1 = τ i → v.2 ≤ m i := fun v hv hv1 =>
        le_of_ord_eq_coe (htri i).1 hv hv1
      have hmem : (τ i, m i) ∈ (U (σ i)).vars := mem_vars_of_ord_eq_coe (htri i).1
      have hother : ∀ j : Fin n, τ.symm j ≤ i → j ≠ τ i → ∀ k : ℕ,
          IsAlgebraic S (Ideal.Quotient.mk P (X (j, k))) := by
        intro j hle hne k
        have hlt : (τ.symm j).val < r := by
          have hlt' : τ.symm j < i := lt_of_le_of_ne hle (fun h => hne (by rw [← h, Equiv.apply_symm_apply]))
          exact hlt'
        have hres := ihr (τ.symm j).val hlt (τ.symm j).isLt k
        simpa only [Fin.eta, Equiv.apply_symm_apply] using hres
      have hbelow : ∀ l : ℕ, l < m i → IsAlgebraic S (Ideal.Quotient.mk P (X (τ i, l))) := by
        intro l hl
        have hmemB : (τ i, l) ∈ B := by
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩⟩
        have hmems : Ideal.Quotient.mk P (X (τ i, l)) ∈ s := ⟨(τ i, l), hmemB, rfl⟩
        exact isAlgebraic_algebraMap (R := S) ⟨Ideal.Quotient.mk P (X (τ i, l)), Algebra.subset_adjoin hmems⟩
      exact isAlgebraic_of_separant_relation δ hP_diff S (hP_U (σ i)) hcoord hord hmem
        (htri i).2.2 hother hbelow
  have htr : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (B.card : Cardinal) := by
    refine trdeg_le_card_of_forall_isAlgebraic B fun v => ?_
    have hres := halg_coord (τ.symm v.1).val (τ.symm v.1).isLt v.2
    simpa only [Fin.eta, Equiv.apply_symm_apply] using hres
  rw [hB_card] at htr
  exact htr.trans (Nat.cast_le.mpr hsum_le)

end OMA.P_wpc_jacobi_bound_conjecture_R1_H1

theorem OMA.solution : OMA.R_wpc_jacobi_bound_conjecture_R1.H1 := by
  intro K _ _ δ n U P hcomp hfin hcase
  rcases hcase with rfl | rfl | ⟨σ, hdec⟩ | ⟨σ, τ, m, htri⟩
  · exact OMA.P_wpc_jacobi_bound_conjecture_R1_H1.jacobi_of_decoupled δ 0 U P hcomp hfin
      (fun i => Fin.elim0 i)
  · exact OMA.P_wpc_jacobi_bound_conjecture_R1_H1.jacobi_of_decoupled δ 1 U P hcomp hfin
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · exact OMA.P_wpc_jacobi_bound_conjecture_R1_H1.jacobi_of_perm_decoupled δ n U P hcomp hfin σ hdec
  · exact OMA.P_wpc_jacobi_bound_conjecture_R1_H1.jacobi_of_nonsingular_triangular δ n U P hcomp σ τ m htri
