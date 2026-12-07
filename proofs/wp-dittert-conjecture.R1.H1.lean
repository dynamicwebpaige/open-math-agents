-- Credit: @dynamicwebpaige
import OMAReductions.R_wp_dittert_conjecture_R1

/-!
Proof of `OMA.R_wp_dittert_conjecture_R1.H1`: Dittert's inequality and strict uniqueness for
the five families in `R1`:
1. `n ≤ 2`;
2. nonnegative rank-1 matrices;
3. matrices with an all-zero row or an all-zero column;
4. generalized permutation (monomial) matrices;
5. nonnegative combinations `a J_n + b P_π`.
-/

namespace DittertH1

open OMA.S_wp_dittert_conjecture Matrix

private lemma factorial_lt_pow_self {n : ℕ} (hn : 2 ≤ n) : n.factorial < n ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm ((m + 1) ^ m) (m + 1)]
    calc (m + 1) * m.factorial
        < (m + 1) * m ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ (m + 1) * (m + 1) ^ m :=
          Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) m)

private lemma factorial_le_sub_factorial_mul_pow {n k : ℕ} (hk : k ≤ n) :
    n.factorial ≤ (n - k).factorial * n ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ n := by omega
    have hstep : n - m = (n - (m + 1)) + 1 := by omega
    have hfac : (n - m).factorial ≤ n * (n - (m + 1)).factorial := by
      rw [hstep, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    calc n.factorial
        ≤ (n - m).factorial * n ^ m := ih hm
      _ ≤ (n * (n - (m + 1)).factorial) * n ^ m := Nat.mul_le_mul_right _ hfac
      _ = (n - (m + 1)).factorial * n ^ (m + 1) := by rw [pow_succ]; ring

private lemma dittertPhi_uniformMatrix {n : ℕ} (hn : 0 < n) :
    dittertPhi (uniformMatrix n) = 2 - (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrow : ∀ i : Fin n, ∑ j : Fin n, uniformMatrix n i j = 1 := by
    intro i
    simp [uniformMatrix, hnR]
  have hcol : ∀ j : Fin n, ∑ i : Fin n, uniformMatrix n i j = 1 := by
    intro j
    simp [uniformMatrix, hnR]
  have hperm : (uniformMatrix n).permanent = (n.factorial : ℝ) / (n : ℝ) ^ n := by
    rw [Matrix.permanent]
    simp [uniformMatrix, Fintype.card_perm, div_eq_mul_inv]
  rw [dittertPhi]
  simp only [hrow, hcol, Finset.prod_const_one, hperm]
  ring

private lemma one_lt_dittertPhi_uniformMatrix {n : ℕ} (hn : 2 ≤ n) :
    1 < dittertPhi (uniformMatrix n) := by
  rw [dittertPhi_uniformMatrix (by omega)]
  have hlt : (n.factorial : ℝ) < (n : ℝ) ^ n := by
    exact_mod_cast factorial_lt_pow_self hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hdiv : (n.factorial : ℝ) / (n : ℝ) ^ n < 1 := (div_lt_one hpos).mpr hlt
  linarith

private lemma prod_le_one_of_sum_eq {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = (n : ℝ)) : ∏ i, f i ≤ 1 := by
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ≤ Real.exp (f i - 1) := by
    intro i _
    linarith [Real.add_one_le_exp (f i - 1)]
  calc ∏ i, f i
      ≤ ∏ i, Real.exp (f i - 1) := Finset.prod_le_prod (fun i _ => hf i) hle
    _ = Real.exp (∑ i, (f i - 1)) := (Real.exp_sum Finset.univ (fun i => f i - 1)).symm
    _ = Real.exp 0 := by
        congr 1
        simp [Finset.sum_sub_distrib, hsum]
    _ = 1 := Real.exp_zero

private lemma eq_one_of_prod_eq_one {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = (n : ℝ)) (hprod : ∏ i, f i = 1) :
    ∀ i, f i = 1 := by
  intro i₀
  by_contra hne
  have hpos : ∀ i, 0 < f i := by
    intro i
    rcases lt_or_eq_of_le (hf i) with h | h
    · exact h
    · exfalso
      have hzero : ∏ k, f k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      linarith
  have hlt_i0 : f i₀ < Real.exp (f i₀ - 1) := by
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]
  have hle_rest : ∏ i ∈ Finset.univ.erase i₀, f i ≤
      ∏ i ∈ Finset.univ.erase i₀, Real.exp (f i - 1) :=
    Finset.prod_le_prod (fun i _ => hf i) (fun i _ => by linarith [Real.add_one_le_exp (f i - 1)])
  have hpos_rest : 0 < ∏ i ∈ Finset.univ.erase i₀, f i :=
    Finset.prod_pos (fun i _ => hpos i)
  have hlt : ∏ i, f i < ∏ i, Real.exp (f i - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (f i - 1)) (Finset.mem_univ i₀)]
    calc f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i
        < Real.exp (f i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, f i :=
          mul_lt_mul_of_pos_right hlt_i0 hpos_rest
      _ ≤ Real.exp (f i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, Real.exp (f i - 1) :=
          mul_le_mul_of_nonneg_left hle_rest (Real.exp_pos _).le
  have hexp_eq : ∏ i, Real.exp (f i - 1) = 1 := by
    rw [← Real.exp_sum]
    have h0 : ∑ i : Fin n, (f i - 1) = 0 := by simp [Finset.sum_sub_distrib, hsum]
    rw [h0, Real.exp_zero]
  linarith

private lemma permanent_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x
    · left; rfl
    · right; rfl
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hfin2 (σ 0) with h0 | h0
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa using h0
      · rcases hfin2 (σ 1) with h1 | h1
        · exfalso
          have hEq : (0 : Fin 2) = 1 := σ.injective (h0.trans h1.symm)
          exact absurd hEq (by decide)
        · simpa using h1
    · right
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa using h0
      · rcases hfin2 (σ 1) with h1 | h1
        · simpa using h1
        · exfalso
          have hEq : (0 : Fin 2) = 1 := σ.injective (h0.trans h1.symm)
          exact absurd hEq (by decide)
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp at h0
  rw [Matrix.permanent, huniv, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  simp
  ring

private lemma case_le_two {n : ℕ} (hn : 0 < n) (hn2 : n ≤ 2)
    (A : Matrix (Fin n) (Fin n) ℝ) (hsum : ∑ i, ∑ j, A i j = (n : ℝ)) :
    dittertPhi A ≤ dittertPhi (uniformMatrix n) ∧
      (dittertPhi A = dittertPhi (uniformMatrix n) → A = uniformMatrix n) := by
  have hcases : n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl
  · have h00 : A 0 0 = 1 := by simpa [Fin.sum_univ_one] using hsum
    have hAeq : A = uniformMatrix 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [uniformMatrix, h00]
    subst hAeq
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hsum2 : A 0 0 + A 0 1 + (A 1 0 + A 1 1) = 2 := by
      simpa [Fin.sum_univ_two] using hsum
    have hphi : dittertPhi A =
        (A 0 0 + A 0 1) * (A 1 0 + A 1 1) + (A 0 0 + A 1 0) * (A 0 1 + A 1 1) -
          (A 0 0 * A 1 1 + A 0 1 * A 1 0) := by
      rw [dittertPhi, permanent_fin_two]
      simp [Fin.prod_univ_two, Fin.sum_univ_two]
    have hunif : dittertPhi (uniformMatrix 2) = 3 / 2 := by
      rw [dittertPhi_uniformMatrix (by omega)]
      norm_num [Nat.factorial]
    have hid : 3 / 2 - dittertPhi A =
        ((A 0 0 - 1 / 2) ^ 2 + (A 0 1 - 1 / 2) ^ 2 +
          (A 1 0 - 1 / 2) ^ 2 + (A 1 1 - 1 / 2) ^ 2) / 2 := by
      rw [hphi]
      nlinarith
    rw [hunif]
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (A 0 0 - 1 / 2), sq_nonneg (A 0 1 - 1 / 2),
        sq_nonneg (A 1 0 - 1 / 2), sq_nonneg (A 1 1 - 1 / 2)]
    · intro heq
      have h00 : A 0 0 = 1 / 2 := by
        nlinarith [sq_nonneg (A 0 0 - 1 / 2), sq_nonneg (A 0 1 - 1 / 2),
          sq_nonneg (A 1 0 - 1 / 2), sq_nonneg (A 1 1 - 1 / 2)]
      have h01 : A 0 1 = 1 / 2 := by
        nlinarith [sq_nonneg (A 0 0 - 1 / 2), sq_nonneg (A 0 1 - 1 / 2),
          sq_nonneg (A 1 0 - 1 / 2), sq_nonneg (A 1 1 - 1 / 2)]
      have h10 : A 1 0 = 1 / 2 := by
        nlinarith [sq_nonneg (A 0 0 - 1 / 2), sq_nonneg (A 0 1 - 1 / 2),
          sq_nonneg (A 1 0 - 1 / 2), sq_nonneg (A 1 1 - 1 / 2)]
      have h11 : A 1 1 = 1 / 2 := by
        nlinarith [sq_nonneg (A 0 0 - 1 / 2), sq_nonneg (A 0 1 - 1 / 2),
          sq_nonneg (A 1 0 - 1 / 2), sq_nonneg (A 1 1 - 1 / 2)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uniformMatrix, h00, h01, h10, h11]

private lemma case_rank_one {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsum : ∑ i, ∑ j, A i j = (n : ℝ))
    (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (huv : ∀ i j, A i j = u i * v j) :
    dittertPhi A ≤ dittertPhi (uniformMatrix n) ∧
      (dittertPhi A = dittertPhi (uniformMatrix n) → A = uniformMatrix n) := by
  set U : ℝ := ∑ i, u i
  set V : ℝ := ∑ j, v j
  have hUV : U * V = (n : ℝ) := by
    calc U * V = ∑ i, ∑ j, u i * v j := by
          simp only [U, V, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, A i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (huv i j).symm
      _ = (n : ℝ) := hsum
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun i _ => hu i
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun j _ => hv j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hU_pos : 0 < U := by
    rcases lt_or_eq_of_le hU_nonneg with h | h
    · exact h
    · exfalso; rw [← h, zero_mul] at hUV; linarith
  have hV_pos : 0 < V := by
    rcases lt_or_eq_of_le hV_nonneg with h | h
    · exact h
    · exfalso; rw [← h, mul_zero] at hUV; linarith
  set f : Fin n → ℝ := fun i => ((n : ℝ) / U) * u i
  set g : Fin n → ℝ := fun j => ((n : ℝ) / V) * v j
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i => mul_nonneg (div_nonneg hn_pos.le hU_pos.le) (hu i)
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j => mul_nonneg (div_nonneg hn_pos.le hV_pos.le) (hv j)
  have hf_sum : ∑ i, f i = (n : ℝ) := by
    simp only [f, ← Finset.mul_sum]
    change ((n : ℝ) / U) * U = (n : ℝ)
    field_simp [hU_pos.ne']
  have hg_sum : ∑ j, g j = (n : ℝ) := by
    simp only [g, ← Finset.mul_sum]
    change ((n : ℝ) / V) * V = (n : ℝ)
    field_simp [hV_pos.ne']
  set x : ℝ := ∏ i, f i
  set y : ℝ := ∏ j, g j
  have hx_nonneg : 0 ≤ x := Finset.prod_nonneg fun i _ => hf_nonneg i
  have hy_nonneg : 0 ≤ y := Finset.prod_nonneg fun j _ => hg_nonneg j
  have hx_le : x ≤ 1 := prod_le_one_of_sum_eq hf_nonneg hf_sum
  have hy_le : y ≤ 1 := prod_le_one_of_sum_eq hg_nonneg hg_sum
  have hV_eq : V = (n : ℝ) / U := eq_div_of_mul_eq hU_pos.ne' (by linarith)
  have hU_eq : U = (n : ℝ) / V := eq_div_of_mul_eq hV_pos.ne' hUV
  have hrow_prod : ∏ i, ∑ j, A i j = x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    calc ∑ j, A i j = ∑ j, u i * v j := Finset.sum_congr rfl fun j _ => huv i j
      _ = u i * V := by rw [← Finset.mul_sum]
      _ = f i := by simp only [f, hV_eq]; ring
  have hcol_prod : ∏ j, ∑ i, A i j = y := by
    refine Finset.prod_congr rfl fun j _ => ?_
    calc ∑ i, A i j = ∑ i, u i * v j := Finset.sum_congr rfl fun i _ => huv i j
      _ = U * v j := by rw [← Finset.sum_mul]
      _ = g j := by simp only [g, hU_eq]
  set c : ℝ := (n.factorial : ℝ) / (n : ℝ) ^ n
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hc_lt_one : c < 1 := by
    dsimp [c]
    have hlt : (n.factorial : ℝ) < (n : ℝ) ^ n := by exact_mod_cast factorial_lt_pow_self hn
    exact (div_lt_one (by positivity)).mpr hlt
  have hperm : A.permanent = c * x * y := by
    have hperm1 : A.permanent = (n.factorial : ℝ) * (∏ i, u i) * (∏ j, v j) := by
      rw [Matrix.permanent]
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          ∏ i, A (σ i) i = (∏ i, u i) * (∏ j, v j) := by
        intro σ
        calc ∏ i, A (σ i) i = ∏ i, (u (σ i) * v i) :=
              Finset.prod_congr rfl fun i _ => huv (σ i) i
          _ = (∏ i, u (σ i)) * (∏ i, v i) := Finset.prod_mul_distrib
          _ = (∏ i, u i) * (∏ j, v j) := by rw [Equiv.prod_comp σ u]
      calc ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i
          = ∑ _σ : Equiv.Perm (Fin n), (∏ i, u i) * (∏ j, v j) :=
            Finset.sum_congr rfl fun σ _ => hterm σ
        _ = (n.factorial : ℝ) * (∏ i, u i) * (∏ j, v j) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            ring
    have hx_eq : x = ((n : ℝ) / U) ^ n * ∏ i, u i := by
      dsimp only [x, f]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hy_eq : y = ((n : ℝ) / V) ^ n * ∏ j, v j := by
      dsimp only [y, g]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hperm1, hx_eq, hy_eq]
    dsimp [c]
    have hpow : ((n : ℝ) / U) ^ n * ((n : ℝ) / V) ^ n = (n : ℝ) ^ n := by
      rw [← mul_pow]
      have hfrac : ((n : ℝ) / U) * ((n : ℝ) / V) = (n : ℝ) := by
        have hUV' : U * V = (n : ℝ) := hUV
        field_simp [hU_pos.ne', hV_pos.ne']
        nlinarith
      rw [hfrac]
    have hnn : (n : ℝ) ^ n ≠ 0 := by positivity
    calc (n.factorial : ℝ) * (∏ i, u i) * (∏ j, v j)
        = (n.factorial : ℝ) / (n : ℝ) ^ n * ((n : ℝ) ^ n) * (∏ i, u i) * (∏ j, v j) := by
          field_simp [hnn]
      _ = (n.factorial : ℝ) / (n : ℝ) ^ n *
            (((n : ℝ) / U) ^ n * ((n : ℝ) / V) ^ n) * (∏ i, u i) * (∏ j, v j) := by
          rw [hpow]
      _ = (n.factorial : ℝ) / (n : ℝ) ^ n *
            (((n : ℝ) / U) ^ n * ∏ i, u i) * (((n : ℝ) / V) ^ n * ∏ j, v j) := by
          ring
  have hdiff : dittertPhi (uniformMatrix n) - dittertPhi A =
      (1 - x) * (1 - c * y) + (1 - y) * (1 - c) := by
    rw [dittertPhi_uniformMatrix (by omega), dittertPhi, hrow_prod, hcol_prod, hperm]
    dsimp [c]
    ring
  have h1cy_pos : 0 < 1 - c * y := by nlinarith
  have h1c_pos : 0 < 1 - c := by linarith
  have ht1 : 0 ≤ (1 - x) * (1 - c * y) := mul_nonneg (by linarith) h1cy_pos.le
  have ht2 : 0 ≤ (1 - y) * (1 - c) := mul_nonneg (by linarith) h1c_pos.le
  refine ⟨by linarith, ?_⟩
  intro heq
  have hsum0 : (1 - x) * (1 - c * y) + (1 - y) * (1 - c) = 0 := by linarith
  have h1x_mul : (1 - x) * (1 - c * y) = 0 := by linarith
  have h1y_mul : (1 - y) * (1 - c) = 0 := by linarith
  have hx1 : x = 1 := by
    have := (mul_eq_zero.mp h1x_mul).resolve_right h1cy_pos.ne'
    linarith
  have hy1 : y = 1 := by
    have := (mul_eq_zero.mp h1y_mul).resolve_right h1c_pos.ne'
    linarith
  have hf1 : ∀ i, f i = 1 := eq_one_of_prod_eq_one hf_nonneg hf_sum hx1
  have hg1 : ∀ j, g j = 1 := eq_one_of_prod_eq_one hg_nonneg hg_sum hy1
  ext i j
  rw [huv i j, uniformMatrix]
  have hui : u i = U / (n : ℝ) := by
    have hfi : ((n : ℝ) / U) * u i = 1 := hf1 i
    field_simp [hU_pos.ne', hn_pos.ne'] at hfi ⊢
    linarith
  have hvj : v j = V / (n : ℝ) := by
    have hgj : ((n : ℝ) / V) * v j = 1 := hg1 j
    field_simp [hV_pos.ne', hn_pos.ne'] at hgj ⊢
    linarith
  rw [hui, hvj]
  simp only [Matrix.of_apply]
  field_simp [hn_pos.ne']
  nlinarith

private lemma case_zero_row {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hsum : ∑ i, ∑ j, A i j = (n : ℝ))
    (i₀ : Fin n) (hi₀ : ∀ j, A i₀ j = 0) :
    dittertPhi A ≤ dittertPhi (uniformMatrix n) ∧
      (dittertPhi A = dittertPhi (uniformMatrix n) → A = uniformMatrix n) := by
  have hrow0 : ∏ i, ∑ j, A i j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hperm0 : A.permanent = 0 := by
    rw [Matrix.permanent]
    refine Finset.sum_eq_zero fun σ _ => ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) ?_
    simpa using hi₀ (σ.symm i₀)
  have hcol_nonneg : ∀ j, 0 ≤ ∑ i, A i j := fun j => Finset.sum_nonneg fun i _ => hA i j
  have hcol_sum : ∑ j, ∑ i, A i j = (n : ℝ) := by rw [Finset.sum_comm]; exact hsum
  have hcol_le : ∏ j, ∑ i, A i j ≤ 1 := prod_le_one_of_sum_eq hcol_nonneg hcol_sum
  have hlt : dittertPhi A < dittertPhi (uniformMatrix n) := by
    have h1 := one_lt_dittertPhi_uniformMatrix hn
    rw [dittertPhi, hrow0, hperm0]
    linarith
  exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

private lemma case_zero_col {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hsum : ∑ i, ∑ j, A i j = (n : ℝ))
    (j₀ : Fin n) (hj₀ : ∀ i, A i j₀ = 0) :
    dittertPhi A ≤ dittertPhi (uniformMatrix n) ∧
      (dittertPhi A = dittertPhi (uniformMatrix n) → A = uniformMatrix n) := by
  have hcol0 : ∏ j, ∑ i, A i j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hperm0 : A.permanent = 0 := by
    rw [Matrix.permanent]
    refine Finset.sum_eq_zero fun σ _ => ?_
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (hj₀ (σ j₀))
  have hrow_nonneg : ∀ i, 0 ≤ ∑ j, A i j := fun i => Finset.sum_nonneg fun j _ => hA i j
  have hrow_le : ∏ i, ∑ j, A i j ≤ 1 := prod_le_one_of_sum_eq hrow_nonneg hsum
  have hlt : dittertPhi A < dittertPhi (uniformMatrix n) := by
    have h1 := one_lt_dittertPhi_uniformMatrix hn
    rw [dittertPhi, hcol0, hperm0]
    linarith
  exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

private lemma case_monomial {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hsum : ∑ i, ∑ j, A i j = (n : ℝ))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i j, j ≠ σ i → A i j = 0) :
    dittertPhi A ≤ dittertPhi (uniformMatrix n) ∧
      (dittertPhi A = dittertPhi (uniformMatrix n) → A = uniformMatrix n) := by
  set d : Fin n → ℝ := fun i => A i (σ i)
  have hrow : ∀ i, ∑ j, A i j = d i := by
    intro i
    rw [Finset.sum_eq_single (σ i)]
    · intro j _ hne; exact hσ i j hne
    · intro h; exact absurd (Finset.mem_univ (σ i)) h
  have hcol : ∀ j, ∑ i, A i j = d (σ.symm j) := by
    intro j
    calc ∑ i, A i j = A (σ.symm j) j := by
          refine Finset.sum_eq_single (σ.symm j) ?_ ?_
          · intro i _ hne
            apply hσ i j
            intro heq
            apply hne
            have := congrArg σ.symm heq
            simpa using this.symm
          · intro h; exact absurd (Finset.mem_univ (σ.symm j)) h
      _ = d (σ.symm j) := by simp [d]
  have hperm : A.permanent = ∏ i, d i := by
    rw [Matrix.permanent]
    calc ∑ τ : Equiv.Perm (Fin n), ∏ i, A (τ i) i
        = ∏ i, A (σ.symm i) i := by
          refine Finset.sum_eq_single σ.symm ?_ ?_
          · intro τ _ hne
            have hex : ∃ j, τ j ≠ σ.symm j := by
              by_contra hall
              exact hne (Equiv.ext fun j => by_contra fun hj => hall ⟨j, hj⟩)
            rcases hex with ⟨j, hj⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j) (hσ (τ j) j ?_)
            intro heq
            apply hj
            have := congrArg σ.symm heq
            simpa using this.symm
          · intro h; exact absurd (Finset.mem_univ σ.symm) h
      _ = ∏ j, d (σ.symm j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [d]
      _ = ∏ i, d i := Equiv.prod_comp σ.symm d
  have hd_sum : ∑ i, d i = (n : ℝ) := by
    calc ∑ i, d i = ∑ i, ∑ j, A i j := Finset.sum_congr rfl fun i _ => (hrow i).symm
      _ = (n : ℝ) := hsum
  have hd_le : ∏ i, d i ≤ 1 := prod_le_one_of_sum_eq (fun i => hA i (σ i)) hd_sum
  have hcol_prod : ∏ j, ∑ i, A i j = ∏ i, d i := by
    calc ∏ j, ∑ i, A i j = ∏ j, d (σ.symm j) := Finset.prod_congr rfl fun j _ => hcol j
      _ = ∏ i, d i := Equiv.prod_comp σ.symm d
  have hphi : dittertPhi A = ∏ i, d i := by
    rw [dittertPhi, Finset.prod_congr rfl (fun i _ => hrow i), hcol_prod, hperm]
    ring
  have hlt : dittertPhi A < dittertPhi (uniformMatrix n) := by
    rw [hphi]
    exact lt_of_le_of_lt hd_le (one_lt_dittertPhi_uniformMatrix hn)
  exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

private lemma card_perm_fixing_finset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i ∈ S, τ i = i)).card =
      (n - S.card).factorial := by
  classical
  have hpres : ∀ (τ : Equiv.Perm (Fin n)), (∀ i ∈ S, τ i = i) → ∀ x : Fin n, τ x ∉ S ↔ x ∉ S := by
    intro τ hτ x
    constructor
    · intro h hx
      exact h (by rwa [hτ x hx])
    · intro h hx
      have hfix : τ (τ x) = τ x := hτ (τ x) hx
      have hxx : τ x = x := τ.injective hfix
      exact h (hxx ▸ hx)
  let e : {τ : Equiv.Perm (Fin n) // ∀ i ∈ S, τ i = i} ≃ Equiv.Perm {i : Fin n // i ∉ S} :=
    { toFun := fun τ => τ.1.subtypePerm (hpres τ.1 τ.2)
      invFun := fun σ => ⟨Equiv.Perm.ofSubtype σ, fun i hi =>
        Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp [hi])⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        dsimp only
        by_cases hx : x ∉ S
        · rw [Equiv.Perm.ofSubtype_apply_of_mem (τ.subtypePerm (hpres τ hτ)) hx]
          rfl
        · have hxS : x ∈ S := not_not.mp hx
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem (τ.subtypePerm (hpres τ hτ)) hx, hτ x hxS]
      right_inv := fun σ => by
        ext ⟨x, hx⟩
        simp }
  have hcard1 :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i ∈ S, τ i = i)).card =
        Fintype.card {τ : Equiv.Perm (Fin n) // ∀ i ∈ S, τ i = i} := by
    rw [Fintype.card_subtype]
  have hcard2 : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ \ S := by
      ext i; simp
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard1, Fintype.card_congr e, Fintype.card_perm, hcard2]

private lemma case_convex_perm {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsum : ∑ i, ∑ j, A i j = (n : ℝ))
    (π : Equiv.Perm (Fin n)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAeq : ∀ i j, A i j = a + if j = π i then b else 0) :
    dittertPhi A ≤ dittertPhi (uniformMatrix n) ∧
      (dittertPhi A = dittertPhi (uniformMatrix n) → A = uniformMatrix n) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow_raw : ∀ i, ∑ j, A i j = (n : ℝ) * a + b := by
    intro i
    calc ∑ j, A i j = ∑ j, (a + if j = π i then b else 0) :=
          Finset.sum_congr rfl fun j _ => hAeq i j
      _ = (∑ _j : Fin n, a) + ∑ j : Fin n, if j = π i then b else 0 := Finset.sum_add_distrib
      _ = (n : ℝ) * a + b := by simp
  have hab : (n : ℝ) * a + b = 1 := by
    have htot : (n : ℝ) * ((n : ℝ) * a + b) = (n : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) * a + b) = ∑ _i : Fin n, ((n : ℝ) * a + b) := by simp; ring
        _ = ∑ i, ∑ j, A i j := Finset.sum_congr rfl fun i _ => (hrow_raw i).symm
        _ = (n : ℝ) := hsum
    exact mul_left_cancel₀ hnR (by linarith)
  have hrow : ∀ i, ∑ j, A i j = 1 := fun i => (hrow_raw i).trans hab
  have hcol : ∀ j, ∑ i, A i j = 1 := by
    intro j
    calc ∑ i, A i j = ∑ i, (a + if j = π i then b else 0) :=
          Finset.sum_congr rfl fun i _ => hAeq i j
      _ = (∑ _i : Fin n, a) + ∑ i : Fin n, if i = π.symm j then b else 0 := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : j = π i ↔ i = π.symm j := by
            constructor
            · intro h; rw [h, Equiv.symm_apply_apply]
            · intro h; rw [h, Equiv.apply_symm_apply]
          simp [hiff]
      _ = (n : ℝ) * a + b := by simp
      _ = 1 := hab
  have hphi : dittertPhi A = 2 - A.permanent := by
    rw [dittertPhi]
    simp only [hrow, hcol, Finset.prod_const_one]
    ring
  have hperm_exp : A.permanent =
      ∑ S : Finset (Fin n), ((n - S.card).factorial : ℝ) * b ^ S.card * a ^ (n - S.card) := by
    rw [Matrix.permanent]
    have hshift : ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i =
        ∑ τ : Equiv.Perm (Fin n), ∏ i, ((if τ i = i then b else 0) + a) := by
      refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hAeq (σ i) i]
      have hiff : i = π (σ i) ↔ (Equiv.mulLeft π σ) i = i := by
        simp [Equiv.mulLeft, Equiv.Perm.mul_apply, eq_comm]
      rw [add_comm]
      congr 1
      by_cases h : i = π (σ i)
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    rw [hshift]
    have hexpand : ∀ τ : Equiv.Perm (Fin n),
        ∏ i : Fin n, ((if τ i = i then b else 0) + a) =
          ∑ S : Finset (Fin n),
            if ∀ i ∈ S, τ i = i then b ^ S.card * a ^ (n - S.card) else 0 := by
      intro τ
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hcompl : (Finset.univ \ S).card = n - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have ha_prod : ∏ _i ∈ Finset.univ \ S, a = a ^ (n - S.card) := by
        rw [Finset.prod_const, hcompl]
      have hcompl_eq : Sᶜ = Finset.univ \ S := by ext i; simp
      rw [hcompl_eq, ha_prod]
      by_cases hfix : ∀ i ∈ S, τ i = i
      · rw [if_pos hfix]
        have hb_prod : ∏ i ∈ S, (if τ i = i then b else 0) = b ^ S.card := by
          calc ∏ i ∈ S, (if τ i = i then b else 0) = ∏ _i ∈ S, b :=
                Finset.prod_congr rfl fun i hi => if_pos (hfix i hi)
            _ = b ^ S.card := Finset.prod_const b
        rw [hb_prod]
      · rw [if_neg hfix]
        have hex : ∃ i ∈ S, τ i ≠ i := by
          by_contra hall
          exact hfix fun i hi => by_contra fun hne => hall ⟨i, hi, hne⟩
        rcases hex with ⟨i, hiS, hne⟩
        have hb0 : ∏ j ∈ S, (if τ j = j then b else 0) = 0 :=
          Finset.prod_eq_zero hiS (if_neg hne)
        rw [hb0, zero_mul]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_perm_fixing_finset S]
    ring
  have hunif_exp : (n.factorial : ℝ) / (n : ℝ) ^ n =
      ∑ S : Finset (Fin n),
        ((n.factorial : ℝ) / (n : ℝ) ^ S.card) * b ^ S.card * a ^ (n - S.card) := by
    have h1n : (1 : ℝ) / (n : ℝ) = b / (n : ℝ) + a := by
      field_simp [hnR]
      linarith
    have hpow : (1 / (n : ℝ)) ^ n =
        ∑ S : Finset (Fin n), (b / (n : ℝ)) ^ S.card * a ^ (n - S.card) := by
      calc (1 / (n : ℝ)) ^ n = ∏ _i : Fin n, (b / (n : ℝ) + a) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1n]
        _ = ∑ S : Finset (Fin n), (∏ _i ∈ S, (b / (n : ℝ))) * (∏ _i ∈ Sᶜ, a) := Fintype.prod_add _ _
        _ = ∑ S : Finset (Fin n), (b / (n : ℝ)) ^ S.card * a ^ (n - S.card) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            have hcompl : Sᶜ.card = n - S.card := by
              have : Sᶜ = Finset.univ \ S := by ext i; simp
              rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            rw [Finset.prod_const, Finset.prod_const, hcompl]
    calc (n.factorial : ℝ) / (n : ℝ) ^ n
        = (n.factorial : ℝ) * (1 / (n : ℝ)) ^ n := by rw [div_pow, one_pow, mul_one_div]
      _ = (n.factorial : ℝ) * ∑ S : Finset (Fin n), (b / (n : ℝ)) ^ S.card * a ^ (n - S.card) := by
            rw [hpow]
      _ = ∑ S : Finset (Fin n),
            ((n.factorial : ℝ) / (n : ℝ) ^ S.card) * b ^ S.card * a ^ (n - S.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [div_pow]
            ring
  have hterm_le : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      ((n.factorial : ℝ) / (n : ℝ) ^ S.card) * b ^ S.card * a ^ (n - S.card) ≤
        ((n - S.card).factorial : ℝ) * b ^ S.card * a ^ (n - S.card) := by
    intro S _
    have hcard_le : S.card ≤ n := by
      simpa using Finset.card_le_univ S
    have hcoeff : (n.factorial : ℝ) / (n : ℝ) ^ S.card ≤ ((n - S.card).factorial : ℝ) := by
      have hpos : (0 : ℝ) < (n : ℝ) ^ S.card := by positivity
      rw [div_le_iff₀ hpos]
      exact_mod_cast factorial_le_sub_factorial_mul_pow hcard_le
    have hba : 0 ≤ b ^ S.card * a ^ (n - S.card) := mul_nonneg (pow_nonneg hb _) (pow_nonneg ha _)
    have hmul := mul_le_mul_of_nonneg_right hcoeff hba
    linarith
  have hperm_ge : (n.factorial : ℝ) / (n : ℝ) ^ n ≤ A.permanent := by
    rw [hunif_exp, hperm_exp]
    exact Finset.sum_le_sum hterm_le
  rw [hphi, dittertPhi_uniformMatrix (by omega)]
  refine ⟨by linarith, ?_⟩
  intro heq
  have hperm_eq : A.permanent = (n.factorial : ℝ) / (n : ℝ) ^ n := by linarith
  have hb0 : b = 0 := by
    rcases lt_or_eq_of_le hb with hbpos | hbeq
    · exfalso
      have hstrict : (n.factorial : ℝ) / (n : ℝ) ^ n < A.permanent := by
        rw [hunif_exp, hperm_exp]
        refine Finset.sum_lt_sum hterm_le ⟨Finset.univ, Finset.mem_univ _, ?_⟩
        simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero,
          Nat.cast_one, pow_zero, mul_one, one_mul]
        have hlt_c : (n.factorial : ℝ) / (n : ℝ) ^ n < 1 := by
          have hlt : (n.factorial : ℝ) < (n : ℝ) ^ n := by exact_mod_cast factorial_lt_pow_self hn
          exact (div_lt_one (by positivity)).mpr hlt
        have hbn_pos : 0 < b ^ n := pow_pos hbpos n
        nlinarith
      linarith
    · exact hbeq.symm
  have ha_eq : a = (1 : ℝ) / (n : ℝ) := by
    rw [hb0, add_zero] at hab
    field_simp [hnR]
    linarith
  ext i j
  rw [hAeq i j, ha_eq, hb0]
  simp [uniformMatrix]

theorem h1 : OMA.R_wp_dittert_conjecture_R1.H1 := by
  intro n hn A hA hsum hcases
  by_cases hn2 : n ≤ 2
  · exact case_le_two hn hn2 A hsum
  · have hn_ge2 : 2 ≤ n := by omega
    rcases hcases with hle2 | hrank1 | hzero | hmono | hconv
    · exact absurd hle2 hn2
    · rcases hrank1 with ⟨u, v, hu, hv, huv⟩
      exact case_rank_one hn_ge2 A hsum u v hu hv huv
    · rcases hzero with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
      · exact case_zero_row hn_ge2 A hA hsum i₀ hi₀
      · exact case_zero_col hn_ge2 A hA hsum j₀ hj₀
    · rcases hmono with ⟨σ, hσ⟩
      exact case_monomial hn_ge2 A hA hsum σ hσ
    · rcases hconv with ⟨π, a, b, ha, hb, hAeq⟩
      exact case_convex_perm hn_ge2 A hsum π a b ha hb hAeq

end DittertH1

theorem OMA.solution : OMA.R_wp_dittert_conjecture_R1.H1 :=
  DittertH1.h1
