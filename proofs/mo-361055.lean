-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_361055

/-!
Disproof of mo-361055: Connected minimal factors of linear-complexity minimal subshifts need not be
equicontinuous.

We construct a Liouville Furstenberg skew product S(x, y) = (x + alpha, y + f(x)) on the 2-torus
T2 = AddCircle 1 x AddCircle 1 (compact, connected, metric), proved minimal and non-equicontinuous,
together with a 2-letter minimal subshift X of linear word complexity that factors continuously
onto (T2, S).
-/

namespace OMA.P_mo_361055

open scoped Topology
open Filter Set Metric

/-! ### Section 1: Power-of-two parameters -/

/-- Exponent sequence for the periods Q k = 2 ^ E k. -/
def E : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * (k + 12) + 7 * E k

/-- Period Q k = 2 ^ E k at stage k. -/
def Q (k : ℕ) : ℕ := 2 ^ E k

/-- Grid refinement parameter M k = 2 ^ (k + 12 + 3 * E k) = 2 ^ (k + 12) * Q k ^ 3. -/
def M (k : ℕ) : ℕ := 2 ^ (k + 12 + 3 * E k)

/-- Shift e (j + 1) = Q j corresponding to +1/M j in the x-coordinate. -/
def eParam (j : ℕ) : ℕ := Q j

/-- Shift d (j + 1) = M j * Q j corresponding to +1/M j in the y-coordinate. -/
def dParam (j : ℕ) : ℕ := M j * Q j

/-- Half-grid count m (j + 1) = M j / 2. -/
def mParam (j : ℕ) : ℕ := 2 ^ (j + 11 + 3 * E j)

/-- Step length L (j + 1) = M (j + 1) / M j. -/
def LParam (j : ℕ) : ℕ := 2 ^ (6 * j + 73 + 18 * E j)

/-- Repetition count r (j + 1) = L (j + 1) / Q (j + 1). -/
def rParam (j : ℕ) : ℕ := 2 ^ (4 * j + 49 + 11 * E j)

lemma Q_zero : Q 0 = 1 := rfl

lemma Q_pos (k : ℕ) : 0 < Q k := by
  unfold Q; positivity

lemma M_pos (k : ℕ) : 0 < M k := by
  unfold M; positivity

lemma M_eq (k : ℕ) : M k = 2 ^ (k + 12) * Q k ^ 3 := by
  unfold M Q
  rw [pow_add, ← pow_mul, mul_comm 3 (E k)]

lemma Q_succ (k : ℕ) : Q (k + 1) = M k * M k * Q k := by
  unfold Q M
  rw [E, ← pow_add, ← pow_add]
  congr 1
  omega

lemma two_mul_mParam (j : ℕ) : 2 * mParam j = M j := by
  unfold mParam M
  rw [← pow_succ']
  congr 1
  omega

lemma M_mul_dParam (j : ℕ) : M j * dParam j = Q (j + 1) := by
  unfold dParam
  rw [Q_succ]
  ring

lemma M_mul_LParam (j : ℕ) : M j * LParam j = M (j + 1) := by
  unfold M LParam
  rw [E, ← pow_add]
  congr 1
  omega

lemma rParam_mul_Q_succ (j : ℕ) : rParam j * Q (j + 1) = LParam j := by
  unfold rParam Q LParam
  rw [E, ← pow_add]
  congr 1
  omega

lemma Q_le_Q_succ (k : ℕ) : Q k * 2 ^ 24 ≤ Q (k + 1) := by
  rw [Q_succ, M_eq]
  have h1 : 1 ≤ Q k := Q_pos k
  have h2 : 2 ^ 12 ≤ 2 ^ (k + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ 12 ≤ 2 ^ (k + 12) * Q k ^ 3 := by
    calc 2 ^ 12 ≤ 2 ^ (k + 12) := h2
      _ = 2 ^ (k + 12) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (k + 12) * Q k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h1)
  have h4 : 2 ^ 24 ≤ (2 ^ (k + 12) * Q k ^ 3) * (2 ^ (k + 12) * Q k ^ 3) := by
    calc 2 ^ 24 = 2 ^ 12 * 2 ^ 12 := by norm_num
      _ ≤ _ := Nat.mul_le_mul h3 h3
  calc Q k * 2 ^ 24 = 2 ^ 24 * Q k := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h4

lemma Q_mono {i j : ℕ} (h : i ≤ j) : Q i ≤ Q j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have h1 := Q_le_Q_succ m
    change Q i ≤ Q (m + 1)
    omega

lemma M_ge (k : ℕ) : 2 ^ 12 ≤ M k := by
  rw [M_eq]
  have h1 : 1 ≤ Q k ^ 3 := Nat.one_le_pow _ _ (Q_pos k)
  have h2 : 2 ^ 12 ≤ 2 ^ (k + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

lemma mParam_ge (j : ℕ) : 2 ^ 11 ≤ mParam j := by
  unfold mParam
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma rParam_ge (j : ℕ) : 2 ^ 49 ≤ rParam j := by
  unfold rParam
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma LParam_ge (j : ℕ) : 2 ^ 73 ≤ LParam j := by
  unfold LParam
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma dParam_lt_Q_succ (j : ℕ) : dParam j < Q (j + 1) := by
  rw [← M_mul_dParam j]
  have hM : 2 ≤ M j := by have := M_ge j; omega
  have hd : 0 < dParam j := by unfold dParam; exact Nat.mul_pos (M_pos j) (Q_pos j)
  nlinarith

lemma eParam_lt_dParam (j : ℕ) : eParam j < dParam j := by
  unfold eParam dParam
  have hM : 2 ≤ M j := by have := M_ge j; omega
  have hQ : 0 < Q j := Q_pos j
  nlinarith

lemma eParam_lt_Q_succ (j : ℕ) : eParam j < Q (j + 1) :=
  lt_trans (eParam_lt_dParam j) (dParam_lt_Q_succ j)

lemma two_le_E_succ (j : ℕ) : 24 ≤ E (j + 1) := by
  unfold E; omega

lemma Q_succ_div_two_mul_two (j : ℕ) : 2 * (Q (j + 1) / 2) = Q (j + 1) := by
  unfold Q
  have hE : 1 ≤ E (j + 1) := by have := two_le_E_succ j; omega
  have hdiv : 2 ^ E (j + 1) = 2 * 2 ^ (E (j + 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hE, pow_succ']
  omega

/-! ### Section 2: Circle triangle wave and Liouville Furstenberg skew product on T2 -/

local instance fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

/-- The unit circle R / Z. -/
abbrev T1 : Type := AddCircle (1 : ℝ)

/-- The 2-torus (R / Z) x (R / Z). -/
abbrev T2 : Type := T1 × T1

/-- The 1-periodic triangle wave psi(u) = min({u}, 1 - {u}) = ‖(u : T1)‖. -/
noncomputable def psi (u : ℝ) : ℝ := ‖(u : T1)‖

lemma coe_T1_add (a b : ℝ) : ((a + b : ℝ) : T1) = (a : T1) + (b : T1) := rfl

lemma coe_T1_sub (a b : ℝ) : ((a - b : ℝ) : T1) = (a : T1) - (b : T1) := rfl

lemma coe_T1_add_int (u : ℝ) (z : ℤ) : ((u + z : ℝ) : T1) = (u : T1) := by
  have hsub : ∀ v : ℝ, ((v - 1 : ℝ) : T1) = (v : T1) := fun v => by
    have h := AddCircle.coe_add_period (1 : ℝ) (v - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show u + ((n + 1 : ℤ) : ℝ) = (u + (n : ℤ)) + 1 by push_cast; ring]
    rw [AddCircle.coe_add_period, ih]
  | pred n ih =>
    rw [show u + ((-n - 1 : ℤ) : ℝ) = (u + ((-n : ℤ) : ℝ)) - 1 by push_cast; ring]
    rw [hsub, ih]

lemma coe_T1_add_nat (u : ℝ) (n : ℕ) : ((u + n : ℝ) : T1) = (u : T1) := by
  simpa using coe_T1_add_int u (n : ℤ)

lemma norm_coe_T1_le_abs (u : ℝ) : ‖(u : T1)‖ ≤ |u| := by
  have h := round_le u 0
  simp only [Int.cast_zero, sub_zero] at h
  simpa [AddCircle.norm_eq] using h

lemma dist_coe_T1_le_abs (u v : ℝ) : dist (u : T1) (v : T1) ≤ |u - v| := by
  rw [dist_eq_norm, ← coe_T1_sub]
  exact norm_coe_T1_le_abs (u - v)

lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := norm_nonneg _

lemma psi_le_half (u : ℝ) : psi u ≤ 1 / 2 := by
  simpa [psi] using AddCircle.norm_le_half_period (1 : ℝ) (x := (u : T1)) one_ne_zero

lemma psi_add_int (u : ℝ) (z : ℤ) : psi (u + z) = psi u := by
  simp only [psi, coe_T1_add_int]

lemma psi_add_nat (u : ℝ) (n : ℕ) : psi (u + n) = psi u := by
  simp only [psi, coe_T1_add_nat]

lemma psi_lip (u v : ℝ) : |psi u - psi v| ≤ |u - v| := by
  unfold psi
  calc |‖(u : T1)‖ - ‖(v : T1)‖|
      ≤ ‖(u : T1) - (v : T1)‖ := abs_norm_sub_norm_le _ _
    _ = ‖((u - v : ℝ) : T1)‖ := by rw [coe_T1_sub]
    _ ≤ |u - v| := norm_coe_T1_le_abs (u - v)

lemma psi_continuous : Continuous psi :=
  continuous_norm.comp (QuotientAddGroup.continuous_mk)

lemma psi_zero : psi 0 = 0 := by simp [psi]

lemma psi_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : psi u = |u| := by
  unfold psi
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hu)

lemma psi_half : psi (1 / 2) = 1 / 2 := by
  rw [psi_eq_abs_of_abs_le_half (by norm_num)]
  norm_num

lemma psi_quarter : psi (1 / 4) = 1 / 4 := by
  rw [psi_eq_abs_of_abs_le_half (by norm_num)]
  norm_num

lemma psi_three_quarters : psi (3 / 4) = 1 / 4 := by
  have h : (3 / 4 : ℝ) = (-1 / 4 : ℝ) + (1 : ℤ) := by norm_num
  rw [h, psi_add_int, psi_eq_abs_of_abs_le_half (by norm_num)]
  norm_num

lemma psi_of_nonneg_of_le_half {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : psi u = u := by
  rw [psi_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, h1⟩), abs_of_nonneg h0]

lemma psi_of_half_le_of_le_one {u : ℝ} (h0 : 1 / 2 ≤ u) (h1 : u ≤ 1) : psi u = 1 - u := by
  have h : u = (u - 1) + (1 : ℤ) := by ring
  rw [h, psi_add_int, psi_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
    abs_of_nonpos (by linarith)]
  ring

/-- Rotation increment terms alpha_term k = 1 / (M k * Q k) and beta_term k = 1 / (M k^2 * Q k). -/
noncomputable def αTerm (k : ℕ) : ℝ := 1 / ((M k : ℝ) * (Q k : ℝ))
noncomputable def βTerm (k : ℕ) : ℝ := 1 / ((M k : ℝ) * (M k : ℝ) * (Q k : ℝ))

noncomputable def αSeq (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, αTerm j
noncomputable def βSeq (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, βTerm j

lemma αTerm_pos (k : ℕ) : 0 < αTerm k := by
  unfold αTerm
  have hM : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  have hQ : (0 : ℝ) < Q k := Nat.cast_pos.mpr (Q_pos k)
  positivity

lemma βTerm_pos (k : ℕ) : 0 < βTerm k := by
  unfold βTerm
  have hM : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  have hQ : (0 : ℝ) < Q k := Nat.cast_pos.mpr (Q_pos k)
  positivity

lemma αTerm_le_pow (k : ℕ) : αTerm k ≤ (1 / 2 : ℝ) ^ (k + 12) := by
  unfold αTerm
  have hMQ : (2 : ℝ) ^ (k + 12) ≤ (M k : ℝ) * (Q k : ℝ) := by
    have h1 : 2 ^ (k + 12) ≤ M k * Q k := by
      rw [M_eq]
      have hQ : 1 ≤ Q k := Q_pos k
      have hQ4 : 1 ≤ Q k ^ 3 * Q k := Nat.mul_pos (Nat.pow_pos hQ) hQ
      calc 2 ^ (k + 12) = 2 ^ (k + 12) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (k + 12) * (Q k ^ 3 * Q k) := Nat.mul_le_mul_left _ hQ4
        _ = 2 ^ (k + 12) * Q k ^ 3 * Q k := by ring
    exact_mod_cast h1
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hMQ

lemma βTerm_le_αTerm (k : ℕ) : βTerm k ≤ αTerm k := by
  unfold βTerm αTerm
  have hM1 : (1 : ℝ) ≤ M k := Nat.one_le_cast.mpr (M_pos k)
  have hM : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  have hQ : (0 : ℝ) < Q k := Nat.cast_pos.mpr (Q_pos k)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_pos hM hQ]

lemma summable_αTerm : Summable αTerm := by
  refine Summable.of_nonneg_of_le (fun k => (αTerm_pos k).le) αTerm_le_pow ?_
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact (summable_nat_add_iff 12).mpr hs

lemma summable_βTerm : Summable βTerm :=
  Summable.of_nonneg_of_le (fun k => (βTerm_pos k).le) βTerm_le_αTerm summable_αTerm

noncomputable def αLim : ℝ := ∑' k, αTerm k
noncomputable def βLim : ℝ := ∑' k, βTerm k

lemma αTerm_succ_le_half (k : ℕ) : αTerm (k + 1) ≤ (1 / 2 : ℝ) * αTerm k := by
  unfold αTerm
  have hM : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  have hQ : (0 : ℝ) < Q k := Nat.cast_pos.mpr (Q_pos k)
  have hM1 : (0 : ℝ) < M (k + 1) := Nat.cast_pos.mpr (M_pos (k + 1))
  have hQ1 : (0 : ℝ) < Q (k + 1) := Nat.cast_pos.mpr (Q_pos (k + 1))
  have hle : 2 * ((M k : ℝ) * (Q k : ℝ)) ≤ (M (k + 1) : ℝ) * (Q (k + 1) : ℝ) := by
    have hnat : 2 * (M k * Q k) ≤ M (k + 1) * Q (k + 1) := by
      have h1 : M k ≤ M (k + 1) := by
        rw [← M_mul_LParam k]
        exact Nat.le_mul_of_pos_right _ (by have := LParam_ge k; omega)
      have h2 : 2 * Q k ≤ Q (k + 1) := by have := Q_le_Q_succ k; omega
      calc 2 * (M k * Q k) = M k * (2 * Q k) := by ring
        _ ≤ M (k + 1) * Q (k + 1) := Nat.mul_le_mul h1 h2
    exact_mod_cast hnat
  rw [one_div, one_div, one_div]
  calc ((M (k + 1) : ℝ) * (Q (k + 1) : ℝ))⁻¹
      ≤ (2 * ((M k : ℝ) * (Q k : ℝ)))⁻¹ := inv_anti₀ (by positivity) hle
    _ = 2⁻¹ * ((M k : ℝ) * (Q k : ℝ))⁻¹ := by ring

lemma αTerm_add_le (k j : ℕ) : αTerm (k + j) ≤ (1 / 2 : ℝ) ^ j * αTerm k := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc αTerm (k + (j + 1)) = αTerm (k + j + 1) := rfl
      _ ≤ (1 / 2 : ℝ) * αTerm (k + j) := αTerm_succ_le_half (k + j)
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * αTerm k) := by gcongr
      _ = (1 / 2 : ℝ) ^ (j + 1) * αTerm k := by ring

lemma αLim_sub_αSeq_nonneg (k : ℕ) : 0 ≤ αLim - αSeq k := by
  unfold αLim αSeq
  rw [← summable_αTerm.sum_add_tsum_nat_add k, add_sub_cancel_left]
  exact tsum_nonneg fun j => (αTerm_pos _).le

lemma αLim_sub_αSeq_le (k : ℕ) : αLim - αSeq k ≤ 2 * αTerm k := by
  unfold αLim αSeq
  rw [← summable_αTerm.sum_add_tsum_nat_add k, add_sub_cancel_left]
  have hs : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * αTerm k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  calc ∑' j, αTerm (j + k)
      = ∑' j, αTerm (k + j) := by congr 1; funext j; rw [add_comm]
    _ ≤ ∑' j, (1 / 2 : ℝ) ^ j * αTerm k :=
        Summable.tsum_le_tsum (fun j => αTerm_add_le k j)
          ((summable_nat_add_iff k).mpr summable_αTerm |>.congr fun j => by rw [add_comm]) hs
    _ = (∑' j : ℕ, (1 / 2 : ℝ) ^ j) * αTerm k := tsum_mul_right
    _ = 2 * αTerm k := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma Q_mul_αSeq_is_nat (k : ℕ) : ∃ z : ℕ, (Q k : ℝ) * αSeq k = z := by
  induction k with
  | zero => exact ⟨0, by simp [αSeq]⟩
  | succ k ih =>
    rcases ih with ⟨z, hz⟩
    refine ⟨M k * M k * z + M k, ?_⟩
    rw [αSeq, Finset.sum_range_succ, ← αSeq, mul_add]
    have hQ : (Q (k + 1) : ℝ) = (M k : ℝ) * (M k : ℝ) * (Q k : ℝ) := by exact_mod_cast Q_succ k
    have hM0 : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos k).ne'
    have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
    rw [hQ]
    calc (M k : ℝ) * (M k : ℝ) * (Q k : ℝ) * αSeq k + (M k : ℝ) * (M k : ℝ) * (Q k : ℝ) * αTerm k
        = (M k : ℝ) * (M k : ℝ) * ((Q k : ℝ) * αSeq k) + (M k : ℝ) := by
          unfold αTerm; field_simp
      _ = (M k : ℝ) * (M k : ℝ) * (z : ℝ) + (M k : ℝ) := by rw [hz]
      _ = ((M k * M k * z + M k : ℕ) : ℝ) := by push_cast; ring

lemma Q_mul_βSeq_is_nat (k : ℕ) : ∃ z : ℕ, (Q k : ℝ) * βSeq k = z := by
  induction k with
  | zero => exact ⟨0, by simp [βSeq]⟩
  | succ k ih =>
    rcases ih with ⟨z, hz⟩
    refine ⟨M k * M k * z + 1, ?_⟩
    rw [βSeq, Finset.sum_range_succ, ← βSeq, mul_add]
    have hQ : (Q (k + 1) : ℝ) = (M k : ℝ) * (M k : ℝ) * (Q k : ℝ) := by exact_mod_cast Q_succ k
    have hM0 : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos k).ne'
    have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
    rw [hQ]
    calc (M k : ℝ) * (M k : ℝ) * (Q k : ℝ) * βSeq k + (M k : ℝ) * (M k : ℝ) * (Q k : ℝ) * βTerm k
        = (M k : ℝ) * (M k : ℝ) * ((Q k : ℝ) * βSeq k) + 1 := by
          unfold βTerm; field_simp
      _ = (M k : ℝ) * (M k : ℝ) * (z : ℝ) + 1 := by rw [hz]
      _ = ((M k * M k * z + 1 : ℕ) : ℝ) := by push_cast; ring

lemma coe_T1_Q_mul_αSeq (k : ℕ) : (((Q k : ℝ) * αSeq k : ℝ) : T1) = 0 := by
  rcases Q_mul_αSeq_is_nat k with ⟨z, hz⟩
  rw [hz]
  simpa using coe_T1_add_nat 0 z

lemma coe_T1_Q_mul_βSeq (k : ℕ) : (((Q k : ℝ) * βSeq k : ℝ) : T1) = 0 := by
  rcases Q_mul_βSeq_is_nat k with ⟨z, hz⟩
  rw [hz]
  simpa using coe_T1_add_nat 0 z

lemma coe_T1_eParam_mul_αSeq (k : ℕ) :
    (((eParam k : ℝ) * αSeq (k + 1) : ℝ) : T1) = ((1 / (M k : ℝ) : ℝ) : T1) := by
  unfold eParam αSeq
  rw [Finset.sum_range_succ, ← αSeq, mul_add]
  rcases Q_mul_αSeq_is_nat k with ⟨z, hz⟩
  have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
  have hterm : (Q k : ℝ) * αTerm k = 1 / (M k : ℝ) := by unfold αTerm; field_simp
  rw [hz, hterm, add_comm]
  exact coe_T1_add_nat (1 / (M k : ℝ)) z

lemma coe_T1_eParam_mul_βSeq (k : ℕ) :
    (((eParam k : ℝ) * βSeq (k + 1) : ℝ) : T1) = ((1 / ((M k : ℝ) * (M k : ℝ)) : ℝ) : T1) := by
  unfold eParam βSeq
  rw [Finset.sum_range_succ, ← βSeq, mul_add]
  rcases Q_mul_βSeq_is_nat k with ⟨z, hz⟩
  have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
  have hterm : (Q k : ℝ) * βTerm k = 1 / ((M k : ℝ) * (M k : ℝ)) := by unfold βTerm; field_simp
  rw [hz, hterm, add_comm]
  exact coe_T1_add_nat (1 / ((M k : ℝ) * (M k : ℝ))) z

lemma coe_T1_dParam_mul_αSeq (k : ℕ) :
    (((dParam k : ℝ) * αSeq (k + 1) : ℝ) : T1) = 0 := by
  unfold dParam αSeq
  rw [Finset.sum_range_succ, ← αSeq, Nat.cast_mul, mul_add]
  rcases Q_mul_αSeq_is_nat k with ⟨z, hz⟩
  have hM0 : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos k).ne'
  have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
  have h1 : (M k : ℝ) * (Q k : ℝ) * αSeq k + (M k : ℝ) * (Q k : ℝ) * αTerm k =
      ((M k * z + 1 : ℕ) : ℝ) := by
    have hterm : (M k : ℝ) * (Q k : ℝ) * αTerm k = 1 := by unfold αTerm; field_simp
    rw [mul_assoc, hz, hterm]; push_cast; ring
  rw [h1]
  simpa using coe_T1_add_nat 0 (M k * z + 1)

lemma coe_T1_dParam_mul_βSeq (k : ℕ) :
    (((dParam k : ℝ) * βSeq (k + 1) : ℝ) : T1) = ((1 / (M k : ℝ) : ℝ) : T1) := by
  unfold dParam βSeq
  rw [Finset.sum_range_succ, ← βSeq, Nat.cast_mul, mul_add]
  rcases Q_mul_βSeq_is_nat k with ⟨z, hz⟩
  have hM0 : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos k).ne'
  have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
  have h1 : (M k : ℝ) * (Q k : ℝ) * βSeq k + (M k : ℝ) * (Q k : ℝ) * βTerm k =
      1 / (M k : ℝ) + ((M k * z : ℕ) : ℝ) := by
    have hterm : (M k : ℝ) * (Q k : ℝ) * βTerm k = 1 / (M k : ℝ) := by unfold βTerm; field_simp
    rw [mul_assoc, hz, hterm]; push_cast; ring
  rw [h1]
  exact coe_T1_add_nat (1 / (M k : ℝ)) (M k * z)

/-- Cumulative shear Phi_k(x) = sum_{j < k} psi(Q j * x). -/
noncomputable def ΦFn (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range k, psi ((Q j : ℝ) * x)

/-- Lipschitz bound Lambda_k = sum_{j < k} Q j. -/
noncomputable def Λ (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (Q j : ℝ)

lemma Λ_nonneg (k : ℕ) : 0 ≤ Λ k :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma Λ_succ_le (k : ℕ) : Λ (k + 1) ≤ 2 * (Q k : ℝ) := by
  induction k with
  | zero => simp [Λ, Q_zero]
  | succ k ih =>
    rw [Λ, Finset.sum_range_succ, ← Λ]
    have hQ : (2 : ℝ) * (Q k : ℝ) ≤ (Q (k + 1) : ℝ) := by
      have := Q_le_Q_succ k
      have hnat : 2 * Q k ≤ Q (k + 1) := by omega
      exact_mod_cast hnat
    linarith

lemma ΦFn_zero (k : ℕ) : ΦFn k 0 = 0 := by
  simp [ΦFn, psi_zero]

lemma ΦFn_add_int (k : ℕ) (x : ℝ) (z : ℤ) : ΦFn k (x + z) = ΦFn k x := by
  unfold ΦFn
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add]
  have hz : (Q j : ℝ) * (z : ℝ) = ((Q j * z : ℤ) : ℝ) := by push_cast; ring
  rw [hz, psi_add_int]

lemma ΦFn_lip (k : ℕ) (x y : ℝ) : |ΦFn k x - ΦFn k y| ≤ Λ k * |x - y| := by
  unfold ΦFn Λ
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  calc |psi ((Q j : ℝ) * x) - psi ((Q j : ℝ) * y)|
      ≤ |(Q j : ℝ) * x - (Q j : ℝ) * y| := psi_lip _ _
    _ = |(Q j : ℝ) * (x - y)| := by congr 1; ring
    _ = (Q j : ℝ) * |x - y| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

lemma ΦFn_continuous (k : ℕ) : Continuous (ΦFn k) :=
  continuous_finsetSum _ fun _ _ => psi_continuous.comp (continuous_const.mul continuous_id)

/-- Stage-k cocycle f_k(x) = beta_k + Phi_k(x + alpha_k) - Phi_k(x). -/
noncomputable def fSeq (k : ℕ) (x : ℝ) : ℝ := βSeq k + ΦFn k (x + αSeq k) - ΦFn k x

noncomputable def fDiff (k : ℕ) (x : ℝ) : ℝ := fSeq (k + 1) x - fSeq k x

lemma fSeq_zero (x : ℝ) : fSeq 0 x = 0 := by simp [fSeq, βSeq, ΦFn]

lemma fSeq_add_int (k : ℕ) (x : ℝ) (z : ℤ) : fSeq k (x + z) = fSeq k x := by
  unfold fSeq
  rw [show x + (z : ℝ) + αSeq k = (x + αSeq k) + z by ring, ΦFn_add_int, ΦFn_add_int]

lemma fDiff_add_int (k : ℕ) (x : ℝ) (z : ℤ) : fDiff k (x + z) = fDiff k x := by
  unfold fDiff
  rw [fSeq_add_int, fSeq_add_int]

lemma fDiff_eq (k : ℕ) (x : ℝ) :
    fDiff k x = βTerm k + (ΦFn (k + 1) (x + αSeq (k + 1)) - ΦFn (k + 1) (x + αSeq k)) := by
  unfold fDiff fSeq
  have hβ : βSeq (k + 1) = βSeq k + βTerm k := by
    rw [βSeq, Finset.sum_range_succ, ← βSeq]
  have hΦ : ΦFn (k + 1) (x + αSeq k) = ΦFn k (x + αSeq k) + psi ((Q k : ℝ) * (x + αSeq k)) := by
    rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
  have hΦ0 : ΦFn (k + 1) x = ΦFn k x + psi ((Q k : ℝ) * x) := by
    rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
  have hper : psi ((Q k : ℝ) * (x + αSeq k)) = psi ((Q k : ℝ) * x) := by
    rcases Q_mul_αSeq_is_nat k with ⟨z, hz⟩
    rw [mul_add, hz, psi_add_nat]
  linarith

lemma abs_fDiff_le (k : ℕ) (x : ℝ) :
    |fDiff k x| ≤ 1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) := by
  have hα : αSeq (k + 1) - αSeq k = αTerm k := by
    rw [αSeq, Finset.sum_range_succ, ← αSeq]; ring
  have hlip := ΦFn_lip (k + 1) (x + αSeq (k + 1)) (x + αSeq k)
  have hsub : x + αSeq (k + 1) - (x + αSeq k) = αTerm k := by linarith
  rw [hsub, abs_of_pos (αTerm_pos k)] at hlip
  have hΛ : Λ (k + 1) ≤ 2 * (Q k : ℝ) := Λ_succ_le k
  have hβ : βTerm k ≤ αTerm k := βTerm_le_αTerm k
  have htri : |fDiff k x| ≤ (1 + 2 * (Q k : ℝ)) * αTerm k := by
    rw [fDiff_eq]
    calc |βTerm k + (ΦFn (k + 1) (x + αSeq (k + 1)) - ΦFn (k + 1) (x + αSeq k))|
        ≤ |βTerm k| + |ΦFn (k + 1) (x + αSeq (k + 1)) - ΦFn (k + 1) (x + αSeq k)| := abs_add_le _ _
      _ ≤ αTerm k + Λ (k + 1) * αTerm k := by
          rw [abs_of_pos (βTerm_pos k)]; linarith
      _ ≤ αTerm k + 2 * (Q k : ℝ) * αTerm k := by
          have := αTerm_pos k; nlinarith
      _ = (1 + 2 * (Q k : ℝ)) * αTerm k := by ring
  have hM : (M k : ℝ) = (2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 3 := by exact_mod_cast M_eq k
  have hQ1 : (1 : ℝ) ≤ Q k := Nat.one_le_cast.mpr (Q_pos k)
  have hQpos : (0 : ℝ) < Q k := by linarith
  have h12 : 1 + 2 * (Q k : ℝ) ≤ 4 * (Q k : ℝ) := by linarith
  calc |fDiff k x| ≤ (1 + 2 * (Q k : ℝ)) * αTerm k := htri
    _ ≤ (4 * (Q k : ℝ)) * (1 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 3 * (Q k : ℝ))) := by
        unfold αTerm; rw [hM]; gcongr
    _ = 1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) := by
        have hpow : (2 : ℝ) ^ (k + 12) = 4 * (2 : ℝ) ^ (k + 10) := by
          rw [show k + 12 = (k + 10) + 2 by omega, pow_add]; norm_num; ring
        rw [hpow]
        field_simp

lemma fDiff_bound_summable :
    Summable (fun k : ℕ => 1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_nat_add_iff 10).mpr (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  have hQ1 : (1 : ℝ) ≤ (Q k : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr (Q_pos k))
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 10)]

lemma fDiff_continuous (k : ℕ) : Continuous (fDiff k) := by
  unfold fDiff fSeq
  exact ((continuous_const.add ((ΦFn_continuous (k + 1)).comp (continuous_id.add continuous_const))).sub
    (ΦFn_continuous (k + 1))).sub
    ((continuous_const.add ((ΦFn_continuous k).comp (continuous_id.add continuous_const))).sub
      (ΦFn_continuous k))

/-- Limit cocycle f_lim(x) = lim_{k -> infinity} f_k(x). -/
noncomputable def fLim (x : ℝ) : ℝ := ∑' k, fDiff k x

lemma sum_fDiff (k : ℕ) (x : ℝ) : ∑ j ∈ Finset.range k, fDiff j x = fSeq k x := by
  induction k with
  | zero => simp [fSeq_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fDiff]
    ring

lemma tendstoUniformly_fSeq : TendstoUniformly fSeq fLim atTop := by
  have h := tendstoUniformly_tsum_nat (f := fDiff) fDiff_bound_summable (fun k x => by
    simpa [Real.norm_eq_abs] using abs_fDiff_le k x)
  have heq : (fun N x => ∑ n ∈ Finset.range N, fDiff n x) = fSeq := by
    funext N x; exact sum_fDiff N x
  rw [heq] at h
  exact h

lemma fLim_continuous : Continuous fLim :=
  tendstoUniformly_fSeq.continuous ((Eventually.of_forall fun k => by
    unfold fSeq
    exact (continuous_const.add ((ΦFn_continuous k).comp (continuous_id.add continuous_const))).sub
      (ΦFn_continuous k)).frequently)

lemma fLim_add_int (x : ℝ) (z : ℤ) : fLim (x + z) = fLim x := by
  unfold fLim
  congr 1; funext k; exact fDiff_add_int k x z

lemma abs_fLim_sub_fSeq_le (k : ℕ) (x : ℝ) :
    |fLim x - fSeq k x| ≤ 2 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) := by
  have hs : Summable (fun j => fDiff j x) :=
    Summable.of_norm_bounded fDiff_bound_summable (fun j => by
      simpa [Real.norm_eq_abs] using abs_fDiff_le j x)
  rw [fLim, ← hs.sum_add_tsum_nat_add k, sum_fDiff, add_sub_cancel_left]
  have htail : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * (1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hbound : ∀ j : ℕ, ‖fDiff (j + k) x‖ ≤
      (1 / 2 : ℝ) ^ j * (1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3)) := by
    intro j
    rw [Real.norm_eq_abs]
    refine (abs_fDiff_le (j + k) x).trans ?_
    have hQ : (Q k : ℝ) ^ 3 ≤ (Q (j + k) : ℝ) ^ 3 := by
      gcongr; exact_mod_cast Q_mono (Nat.le_add_left k j)
    have hpow : (2 : ℝ) ^ (j + k + 10) = (2 : ℝ) ^ j * (2 : ℝ) ^ (k + 10) := by
      rw [show j + k + 10 = j + (k + 10) by omega, pow_add]
    rw [hpow, one_div_pow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j * (2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3 := by
      have := Q_pos k; positivity
    calc 1 / ((2 : ℝ) ^ j * (2 : ℝ) ^ (k + 10) * (Q (j + k) : ℝ) ^ 3)
        ≤ 1 / ((2 : ℝ) ^ j * (2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) := by
          apply one_div_le_one_div_of_le hpos
          have h2 : (0 : ℝ) < (2 : ℝ) ^ j * (2 : ℝ) ^ (k + 10) := by positivity
          exact mul_le_mul_of_nonneg_left hQ h2.le
      _ = (1 / (2 : ℝ) ^ j) * (1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3)) := by field_simp
  calc |∑' j, fDiff (j + k) x|
      = ‖∑' j, fDiff (j + k) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j, ‖fDiff (j + k) x‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff k).mpr hs).norm
    _ ≤ ∑' j, (1 / 2 : ℝ) ^ j * (1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3)) :=
        Summable.tsum_le_tsum hbound ((summable_nat_add_iff k).mpr hs).norm htail
    _ = (∑' j : ℕ, (1 / 2 : ℝ) ^ j) * (1 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3)) := tsum_mul_right
    _ = 2 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

lemma fSeq_lip (k : ℕ) (x y : ℝ) : |fSeq k x - fSeq k y| ≤ 2 * Λ k * |x - y| := by
  unfold fSeq
  have h1 : βSeq k + ΦFn k (x + αSeq k) - ΦFn k x - (βSeq k + ΦFn k (y + αSeq k) - ΦFn k y) =
      (ΦFn k (x + αSeq k) - ΦFn k (y + αSeq k)) + (ΦFn k y - ΦFn k x) := by ring
  rw [h1]
  calc |(ΦFn k (x + αSeq k) - ΦFn k (y + αSeq k)) + (ΦFn k y - ΦFn k x)|
      ≤ |ΦFn k (x + αSeq k) - ΦFn k (y + αSeq k)| + |ΦFn k y - ΦFn k x| := abs_add_le _ _
    _ ≤ Λ k * |(x + αSeq k) - (y + αSeq k)| + Λ k * |y - x| :=
        add_le_add (ΦFn_lip k _ _) (ΦFn_lip k _ _)
    _ = 2 * Λ k * |x - y| := by
        rw [show x + αSeq k - (y + αSeq k) = x - y by ring, abs_sub_comm y x]; ring

/-- Descend a 1-periodic real function to T1 -> T1. -/
noncomputable def liftT1 (g : ℝ → ℝ) (hg : ∀ x (z : ℤ), g (x + z) = g x) : T1 → T1 :=
  Quotient.lift (fun x : ℝ => ((g x : ℝ) : T1)) fun a b hab => by
    have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.leftRel_apply.mp hab
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨z, hz⟩
    have hb : b = a + z := by
      have : z • (1 : ℝ) = (z : ℝ) := by simp
      linarith
    rw [hb, hg a z]

lemma liftT1_coe (g : ℝ → ℝ) (hg : ∀ x (z : ℤ), g (x + z) = g x) (x : ℝ) :
    liftT1 g hg (x : T1) = ((g x : ℝ) : T1) := rfl

lemma continuous_liftT1 {g : ℝ → ℝ} (hg : ∀ x (z : ℤ), g (x + z) = g x) (hc : Continuous g) :
    Continuous (liftT1 g hg) :=
  Continuous.quotient_lift (QuotientAddGroup.continuous_mk.comp hc) _

noncomputable def fLimT1 : T1 → T1 := liftT1 fLim fLim_add_int
noncomputable def fSeqT1 (k : ℕ) : T1 → T1 := liftT1 (fSeq k) (fSeq_add_int k)
noncomputable def ΦT1 (k : ℕ) : T1 → T1 := liftT1 (ΦFn k) (ΦFn_add_int k)

/-- The Furstenberg skew product homeomorphism S(x, y) = (x + alphaLim, y + fLim(x)) on T2. -/
noncomputable def SHomeo : T2 ≃ₜ T2 where
  toFun p := (p.1 + (αLim : T1), p.2 + fLimT1 p.1)
  invFun p := (p.1 - (αLim : T1), p.2 - fLimT1 (p.1 - (αLim : T1)))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun :=
    (continuous_fst.add continuous_const).prodMk
      (continuous_snd.add ((continuous_liftT1 fLim_add_int fLim_continuous).comp continuous_fst))
  continuous_invFun :=
    (continuous_fst.sub continuous_const).prodMk
      (continuous_snd.sub
        ((continuous_liftT1 fLim_add_int fLim_continuous).comp (continuous_fst.sub continuous_const)))

/-- Stage-k approximating maps T_k, H_k, R_k on T2. -/
noncomputable def TMap (k : ℕ) (p : T2) : T2 :=
  (p.1 + (αSeq k : T1), p.2 + fSeqT1 k p.1)

noncomputable def HMap (k : ℕ) (p : T2) : T2 :=
  (p.1, p.2 + ΦT1 k p.1)

noncomputable def HMapInv (k : ℕ) (p : T2) : T2 :=
  (p.1, p.2 - ΦT1 k p.1)

noncomputable def RMap (k : ℕ) (p : T2) : T2 :=
  (p.1 + (αSeq k : T1), p.2 + (βSeq k : T1))

lemma HMap_HMapInv (k : ℕ) (p : T2) : HMap k (HMapInv k p) = p := by
  ext <;> simp [HMap, HMapInv]

lemma HMapInv_HMap (k : ℕ) (p : T2) : HMapInv k (HMap k p) = p := by
  ext <;> simp [HMap, HMapInv]

lemma HMap_zero (k : ℕ) : HMap k (0, 0) = (0, 0) := by
  ext
  · rfl
  · change (0 : T1) + liftT1 (ΦFn k) (ΦFn_add_int k) ((0 : ℝ) : T1) = 0
    rw [liftT1_coe, ΦFn_zero]
    simp

lemma TMap_HMap (k : ℕ) (p : T2) : TMap k (HMap k p) = HMap k (RMap k p) := by
  rcases p with ⟨x, y⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    ext
    · rfl
    · change y + liftT1 (ΦFn k) _ (x : T1) + liftT1 (fSeq k) _ (x : T1) =
        y + (βSeq k : T1) + liftT1 (ΦFn k) _ ((x : T1) + (αSeq k : T1))
      have hadd : (x : T1) + (αSeq k : T1) = ((x + αSeq k : ℝ) : T1) := (coe_T1_add _ _).symm
      rw [hadd, liftT1_coe, liftT1_coe, liftT1_coe]
      have hreal : ΦFn k x + fSeq k x = βSeq k + ΦFn k (x + αSeq k) := by
        unfold fSeq; ring
      calc y + ((ΦFn k x : ℝ) : T1) + ((fSeq k x : ℝ) : T1)
          = y + (((ΦFn k x + fSeq k x : ℝ) : T1)) := by rw [coe_T1_add, add_assoc]
        _ = y + (((βSeq k + ΦFn k (x + αSeq k) : ℝ) : T1)) := by rw [hreal]
        _ = y + (βSeq k : T1) + ((ΦFn k (x + αSeq k) : ℝ) : T1) := by rw [coe_T1_add, add_assoc]

lemma TMap_iter_HMap (k n : ℕ) (p : T2) :
    (TMap k)^[n] (HMap k p) = HMap k ((RMap k)^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, TMap_HMap, ih, ← Function.iterate_succ_apply]

lemma RMap_iter (k n : ℕ) (p : T2) :
    (RMap k)^[n] p = (p.1 + ((n * αSeq k : ℝ) : T1), p.2 + ((n * βSeq k : ℝ) : T1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, RMap]
    ext
    · simp only [Nat.cast_add, Nat.cast_one]
      have h : (((n + 1 : ℝ) * αSeq k : ℝ) : T1) = ((n * αSeq k : ℝ) : T1) + (αSeq k : T1) := by
        rw [add_mul, one_mul, coe_T1_add]
      rw [h, add_assoc]
    · simp only [Nat.cast_add, Nat.cast_one]
      have h : (((n + 1 : ℝ) * βSeq k : ℝ) : T1) = ((n * βSeq k : ℝ) : T1) + (βSeq k : T1) := by
        rw [add_mul, one_mul, coe_T1_add]
      rw [h, add_assoc]

lemma TMap_iter_zero (k n : ℕ) :
    (TMap k)^[n] (0, 0) = HMap k (((n * αSeq k : ℝ) : T1), ((n * βSeq k : ℝ) : T1)) := by
  have h := TMap_iter_HMap k n (0, 0)
  rw [HMap_zero, RMap_iter] at h
  simpa using h

lemma TMap_periodic (k : ℕ) (p : T2) : (TMap k)^[Q k] p = p := by
  have h := TMap_iter_HMap k (Q k) (HMapInv k p)
  rw [HMap_HMapInv, RMap_iter, coe_T1_Q_mul_αSeq, coe_T1_Q_mul_βSeq, add_zero, add_zero,
    HMap_HMapInv] at h
  exact h

lemma HMap_lip_aux (k : ℕ) (x₁ x₂ y₁ y₂ : ℝ) :
    dist (HMap k ((x₁ : T1), (y₁ : T1))) (HMap k ((x₂ : T1), (y₂ : T1))) ≤
      max |x₁ - x₂| (|y₁ - y₂| + Λ k * |x₁ - x₂|) := by
  rw [Prod.dist_eq]
  apply max_le_max (dist_coe_T1_le_abs x₁ x₂)
  change dist ((y₁ : T1) + liftT1 (ΦFn k) _ (x₁ : T1)) ((y₂ : T1) + liftT1 (ΦFn k) _ (x₂ : T1)) ≤ _
  rw [liftT1_coe, liftT1_coe]
  have h1 : (y₁ : T1) + ((ΦFn k x₁ : ℝ) : T1) = ((y₁ + ΦFn k x₁ : ℝ) : T1) := (coe_T1_add _ _).symm
  have h2 : (y₂ : T1) + ((ΦFn k x₂ : ℝ) : T1) = ((y₂ + ΦFn k x₂ : ℝ) : T1) := (coe_T1_add _ _).symm
  rw [h1, h2]
  refine (dist_coe_T1_le_abs _ _).trans ?_
  calc |(y₁ + ΦFn k x₁) - (y₂ + ΦFn k x₂)|
      = |(y₁ - y₂) + (ΦFn k x₁ - ΦFn k x₂)| := by congr 1; ring
    _ ≤ |y₁ - y₂| + |ΦFn k x₁ - ΦFn k x₂| := abs_add_le _ _
    _ ≤ |y₁ - y₂| + Λ k * |x₁ - x₂| := by linarith [ΦFn_lip k x₁ x₂]

lemma SHomeo_iter_formula (n : ℕ) (x y : ℝ) :
    SHomeo^[n] ((x : T1), (y : T1)) =
      (((x + n * αLim : ℝ) : T1),
       ((y + ∑ i ∈ Finset.range n, fLim (x + i * αLim) : ℝ) : T1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change ((((x + n * αLim : ℝ) : T1) + (αLim : T1)),
      ((y + ∑ i ∈ Finset.range n, fLim (x + i * αLim) : ℝ) : T1) +
        liftT1 fLim fLim_add_int ((x + n * αLim : ℝ) : T1)) = _
    rw [liftT1_coe]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← coe_T1_add]; congr 1; push_cast; ring
    · dsimp only; rw [← coe_T1_add, Finset.sum_range_succ]; congr 1; ring

lemma TMap_iter_formula (k n : ℕ) (x y : ℝ) :
    (TMap k)^[n] ((x : T1), (y : T1)) =
      (((x + n * αSeq k : ℝ) : T1),
       ((y + ∑ i ∈ Finset.range n, fSeq k (x + i * αSeq k) : ℝ) : T1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change ((((x + n * αSeq k : ℝ) : T1) + (αSeq k : T1)),
      ((y + ∑ i ∈ Finset.range n, fSeq k (x + i * αSeq k) : ℝ) : T1) +
        liftT1 (fSeq k) (fSeq_add_int k) ((x + n * αSeq k : ℝ) : T1)) = _
    rw [liftT1_coe]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← coe_T1_add]; congr 1; push_cast; ring
    · dsimp only; rw [← coe_T1_add, Finset.sum_range_succ]; congr 1; ring

lemma dist_SHomeo_iter_TMap_iter {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ Q k) (p : T2) :
    dist (SHomeo^[n] p) ((TMap k)^[n] p) ≤ (1 / 2 : ℝ) ^ (k + 6) := by
  rcases p with ⟨x, y⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
  induction y using QuotientAddGroup.induction_on with
  | H y =>
  rw [SHomeo_iter_formula, TMap_iter_formula, Prod.dist_eq]
  have hQpos : (0 : ℝ) < Q k := Nat.cast_pos.mpr (Q_pos k)
  have hQ1 : (1 : ℝ) ≤ Q k := Nat.one_le_cast.mpr (Q_pos k)
  have hn_le : (n : ℝ) ≤ Q k := Nat.cast_le.mpr hn
  have hα_diff : |αLim - αSeq k| ≤ 2 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 4) := by
    rw [abs_of_nonneg (αLim_sub_αSeq_nonneg k)]
    refine (αLim_sub_αSeq_le k).trans ?_
    unfold αTerm
    have hM : (M k : ℝ) = (2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 3 := by exact_mod_cast M_eq k
    rw [hM]; exact le_of_eq (by ring)
  have hΛ : Λ k ≤ 2 * (Q k : ℝ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    calc Λ (j + 1) ≤ 2 * (Q j : ℝ) := Λ_succ_le j
      _ ≤ 2 * (Q (j + 1) : ℝ) := by gcongr; exact_mod_cast Q_mono (Nat.le_succ j)
  apply max_le
  · refine (dist_coe_T1_le_abs _ _).trans ?_
    have h1 : (x + n * αLim) - (x + n * αSeq k) = (n : ℝ) * (αLim - αSeq k) := by ring
    rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |αLim - αSeq k|
        ≤ (Q k : ℝ) * (2 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 4)) :=
          mul_le_mul hn_le hα_diff (abs_nonneg _) hQpos.le
      _ ≤ 2 / (2 : ℝ) ^ (k + 12) := by
          have hQ3 : (1 : ℝ) ≤ (Q k : ℝ) ^ 3 := one_le_pow₀ hQ1
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 12) := by positivity
          rw [show (Q k : ℝ) * (2 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 4)) =
            2 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 3) by field_simp]
          exact div_le_div_of_nonneg_left (by norm_num) hpow (by nlinarith)
      _ ≤ (1 / 2 : ℝ) ^ (k + 6) := by
          rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℝ) ^ (k + 12) = 64 * (2 : ℝ) ^ (k + 6) := by
            rw [show k + 12 = (k + 6) + 6 by omega, pow_add]; norm_num; ring
          linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 6)]
  · refine (dist_coe_T1_le_abs _ _).trans ?_
    have hsub : (y + ∑ i ∈ Finset.range n, fLim (x + i * αLim)) -
        (y + ∑ i ∈ Finset.range n, fSeq k (x + i * αSeq k)) =
        ∑ i ∈ Finset.range n, (fLim (x + i * αLim) - fSeq k (x + i * αSeq k)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hsub]
    have hterm : ∀ i ∈ Finset.range n,
        |fLim (x + i * αLim) - fSeq k (x + i * αSeq k)| ≤
          1 / ((2 : ℝ) ^ (k + 7) * (Q k : ℝ)) := by
      intro i hi
      have hi_lt : (i : ℝ) ≤ Q k := by
        have : i < Q k := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
        exact_mod_cast this.le
      have hsplit : fLim (x + i * αLim) - fSeq k (x + i * αSeq k) =
          (fLim (x + i * αLim) - fSeq k (x + i * αLim)) +
          (fSeq k (x + i * αLim) - fSeq k (x + i * αSeq k)) := by ring
      rw [hsplit]
      have hA : |fLim (x + i * αLim) - fSeq k (x + i * αLim)| ≤
          2 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) := abs_fLim_sub_fSeq_le k _
      have hB : |fSeq k (x + i * αLim) - fSeq k (x + i * αSeq k)| ≤
          8 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 2) := by
        refine (fSeq_lip k _ _).trans ?_
        have hdiff : (x + i * αLim) - (x + i * αSeq k) = (i : ℝ) * (αLim - αSeq k) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
        calc 2 * Λ k * ((i : ℝ) * |αLim - αSeq k|)
            ≤ 2 * (2 * (Q k : ℝ)) * ((Q k : ℝ) * (2 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 4))) := by
              gcongr
          _ = 8 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 2) := by field_simp; ring
      have hA' : 2 / ((2 : ℝ) ^ (k + 10) * (Q k : ℝ) ^ 3) ≤
          1 / (2 * ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) := by
        have hpow : (2 : ℝ) ^ (k + 10) = 8 * (2 : ℝ) ^ (k + 7) := by
          rw [show k + 10 = (k + 7) + 3 by omega, pow_add]; norm_num; ring
        have hQ2 : (1 : ℝ) ≤ (Q k : ℝ) ^ 2 := one_le_pow₀ hQ1
        rw [hpow]
        have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 7) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hp hQpos]
      have hB' : 8 / ((2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 2) ≤
          1 / (2 * ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) := by
        have hpow : (2 : ℝ) ^ (k + 12) = 32 * (2 : ℝ) ^ (k + 7) := by
          rw [show k + 12 = (k + 7) + 5 by omega, pow_add]; norm_num; ring
        rw [hpow]
        have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 7) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hp hQpos]
      calc |fLim (x + i * αLim) - fSeq k (x + i * αLim) +
              (fSeq k (x + i * αLim) - fSeq k (x + i * αSeq k))|
          ≤ |fLim (x + i * αLim) - fSeq k (x + i * αLim)| +
              |fSeq k (x + i * αLim) - fSeq k (x + i * αSeq k)| := abs_add_le _ _
        _ ≤ 1 / (2 * ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) +
              1 / (2 * ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) := add_le_add (hA.trans hA') (hB.trans hB')
        _ = 1 / ((2 : ℝ) ^ (k + 7) * (Q k : ℝ)) := by ring
    calc |∑ i ∈ Finset.range n, (fLim (x + i * αLim) - fSeq k (x + i * αSeq k))|
        ≤ ∑ i ∈ Finset.range n, |fLim (x + i * αLim) - fSeq k (x + i * αSeq k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, (1 / ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (1 / ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) := by simp
      _ ≤ (Q k : ℝ) * (1 / ((2 : ℝ) ^ (k + 7) * (Q k : ℝ))) := by gcongr
      _ = 1 / (2 : ℝ) ^ (k + 7) := by field_simp
      _ ≤ (1 / 2 : ℝ) ^ (k + 6) := by
          rw [one_div_pow]
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### Section 3: Minimality and non-equicontinuity of (T2, SHomeo) -/

/-- The finite orbit of R_{k+1} is (1/M_k x 2/M_k)-dense in T2. -/
lemma RMap_grid_dense (k : ℕ) (p q : T2) :
    ∃ n < Q (k + 1), dist (HMap (k + 1) ((RMap (k + 1))^[n] p)) (HMap (k + 1) q) ≤
      (1 / 2 : ℝ) ^ (k + 5) := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  induction px using QuotientAddGroup.induction_on with | H px =>
  induction py using QuotientAddGroup.induction_on with | H py =>
  induction qx using QuotientAddGroup.induction_on with | H qx =>
  induction qy using QuotientAddGroup.induction_on with | H qy =>
  have hMpos : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  let fx : ℝ := Int.fract (qx - px)
  let a : ℕ := Int.toNat ⌊fx * (M k : ℝ)⌋
  have hfx0 : 0 ≤ fx := Int.fract_nonneg _
  have hfx1 : fx < 1 := Int.fract_lt_one _
  have ha_lt : a < M k := by
    have hfl : ⌊fx * (M k : ℝ)⌋ < (M k : ℤ) := by
      rw [Int.floor_lt]; norm_cast; nlinarith
    have hnn : 0 ≤ ⌊fx * (M k : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    omega
  have ha_real : (a : ℝ) = (⌊fx * (M k : ℝ)⌋ : ℝ) := by
    have hnn : 0 ≤ ⌊fx * (M k : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hdx : |fx - (a : ℝ) / (M k : ℝ)| ≤ 1 / (M k : ℝ) := by
    rw [ha_real]
    have h1 : (⌊fx * (M k : ℝ)⌋ : ℝ) / (M k : ℝ) ≤ fx :=
      (div_le_iff₀ hMpos).mpr (Int.floor_le _)
    have h2 : fx < ((⌊fx * (M k : ℝ)⌋ : ℝ) + 1) / (M k : ℝ) :=
      (lt_div_iff₀ hMpos).mpr (Int.lt_floor_add_one _)
    rw [add_div] at h2
    rw [abs_le]
    constructor <;> linarith
  let fy : ℝ := Int.fract (qy - py - (a : ℝ) / ((M k : ℝ) * (M k : ℝ)))
  let b : ℕ := Int.toNat ⌊fy * (M k : ℝ)⌋
  have hfy0 : 0 ≤ fy := Int.fract_nonneg _
  have hfy1 : fy < 1 := Int.fract_lt_one _
  have hb_lt : b < M k := by
    have hfl : ⌊fy * (M k : ℝ)⌋ < (M k : ℤ) := by
      rw [Int.floor_lt]; norm_cast; nlinarith
    have hnn : 0 ≤ ⌊fy * (M k : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    omega
  have hb_real : (b : ℝ) = (⌊fy * (M k : ℝ)⌋ : ℝ) := by
    have hnn : 0 ≤ ⌊fy * (M k : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hdy : |fy - (b : ℝ) / (M k : ℝ)| ≤ 1 / (M k : ℝ) := by
    rw [hb_real]
    have h1 : (⌊fy * (M k : ℝ)⌋ : ℝ) / (M k : ℝ) ≤ fy :=
      (div_le_iff₀ hMpos).mpr (Int.floor_le _)
    have h2 : fy < ((⌊fy * (M k : ℝ)⌋ : ℝ) + 1) / (M k : ℝ) :=
      (lt_div_iff₀ hMpos).mpr (Int.lt_floor_add_one _)
    rw [add_div] at h2
    rw [abs_le]
    constructor <;> linarith
  let n : ℕ := a * eParam k + b * dParam k
  have hn_lt : n < Q (k + 1) := by
    unfold n eParam dParam
    rw [Q_succ]
    have hQ : 0 < Q k := Q_pos k
    calc a * Q k + b * (M k * Q k)
        ≤ (M k - 1) * Q k + (M k - 1) * (M k * Q k) := by
          apply Nat.add_le_add <;> exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt ‹_›)
      _ < M k * Q k + (M k - 1) * (M k * Q k) := by
          have : M k - 1 < M k := Nat.sub_lt (M_pos k) (by norm_num)
          nlinarith
      _ = M k * M k * Q k := by
          have hM1 : 1 ≤ M k := M_pos k
          zify [hM1]; ring
  refine ⟨n, hn_lt, ?_⟩
  rw [RMap_iter]
  have hn_x : (((n : ℝ) * αSeq (k + 1) : ℝ) : T1) = (((a : ℝ) / (M k : ℝ) : ℝ) : T1) := by
    have h1 : (n : ℝ) * αSeq (k + 1) =
        (a : ℝ) * ((eParam k : ℝ) * αSeq (k + 1)) + (b : ℝ) * ((dParam k : ℝ) * αSeq (k + 1)) := by
      unfold n; push_cast; ring
    rw [h1]
    have h2 : (((a : ℝ) * ((eParam k : ℝ) * αSeq (k + 1)) +
        (b : ℝ) * ((dParam k : ℝ) * αSeq (k + 1)) : ℝ) : T1) =
        a • (((eParam k : ℝ) * αSeq (k + 1) : ℝ) : T1) +
        b • (((dParam k : ℝ) * αSeq (k + 1) : ℝ) : T1) := by
      rw [coe_T1_add]; simp
    rw [h2, coe_T1_eParam_mul_αSeq, coe_T1_dParam_mul_αSeq, smul_zero, add_zero]
    rw [show ((a : ℝ) / (M k : ℝ) : ℝ) = (a : ℝ) * (1 / (M k : ℝ)) by ring]
    simp
  have hn_y : (((n : ℝ) * βSeq (k + 1) : ℝ) : T1) =
      (((a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ) : ℝ) : T1) := by
    have h1 : (n : ℝ) * βSeq (k + 1) =
        (a : ℝ) * ((eParam k : ℝ) * βSeq (k + 1)) + (b : ℝ) * ((dParam k : ℝ) * βSeq (k + 1)) := by
      unfold n; push_cast; ring
    rw [h1]
    have h2 : (((a : ℝ) * ((eParam k : ℝ) * βSeq (k + 1)) +
        (b : ℝ) * ((dParam k : ℝ) * βSeq (k + 1)) : ℝ) : T1) =
        a • (((eParam k : ℝ) * βSeq (k + 1) : ℝ) : T1) +
        b • (((dParam k : ℝ) * βSeq (k + 1) : ℝ) : T1) := by
      rw [coe_T1_add]; simp
    rw [h2, coe_T1_eParam_mul_βSeq, coe_T1_dParam_mul_βSeq]
    rw [show ((a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ) : ℝ) =
      (a : ℝ) * (1 / ((M k : ℝ) * (M k : ℝ))) + (b : ℝ) * (1 / (M k : ℝ)) by ring]
    rw [coe_T1_add]; simp
  rw [hn_x, hn_y]
  have hqx : (qx : T1) = ((px + fx : ℝ) : T1) := by
    have : qx = (px + fx) + (⌊qx - px⌋ : ℤ) := by unfold fx; rw [Int.fract]; ring
    rw [this, coe_T1_add_int]
  have hqy : (qy : T1) = ((py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + fy : ℝ) : T1) := by
    have : qy = (py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + fy) +
        (⌊qy - py - (a : ℝ) / ((M k : ℝ) * (M k : ℝ))⌋ : ℤ) := by
      unfold fy; rw [Int.fract]; ring
    rw [this, coe_T1_add_int]
  have hp1 : (px : T1) + (((a : ℝ) / (M k : ℝ) : ℝ) : T1) = ((px + (a : ℝ) / (M k : ℝ) : ℝ) : T1) :=
    (coe_T1_add _ _).symm
  have hp2 : (py : T1) + (((a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ) : ℝ) : T1) =
      ((py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ) : ℝ) : T1) := by
    rw [← coe_T1_add]; congr 1; ring
  rw [hp1, hp2, hqx, hqy]
  refine (HMap_lip_aux (k + 1) _ _ _ _).trans ?_
  have hdiffx : |(px + (a : ℝ) / (M k : ℝ)) - (px + fx)| ≤ 1 / (M k : ℝ) := by
    rw [show (px + (a : ℝ) / (M k : ℝ)) - (px + fx) = -(fx - (a : ℝ) / (M k : ℝ)) by ring, abs_neg]
    exact hdx
  have hdiffy : |(py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ)) -
      (py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + fy)| ≤ 1 / (M k : ℝ) := by
    rw [show (py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ)) -
      (py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + fy) = -(fy - (b : ℝ) / (M k : ℝ)) by ring, abs_neg]
    exact hdy
  have hΛ : Λ (k + 1) ≤ 2 * (Q k : ℝ) := Λ_succ_le k
  have hM : (M k : ℝ) = (2 : ℝ) ^ (k + 12) * (Q k : ℝ) ^ 3 := by exact_mod_cast M_eq k
  have hQ1 : (1 : ℝ) ≤ Q k := Nat.one_le_cast.mpr (Q_pos k)
  have hfinal : (1 + 2 * (Q k : ℝ)) / (M k : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 5) := by
    rw [hM, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (k + 12) = 128 * (2 : ℝ) ^ (k + 5) := by
      rw [show k + 12 = (k + 5) + 7 by omega, pow_add]; norm_num; ring
    rw [hpow]
    have hQ3 : (Q k : ℝ) ≤ (Q k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (Q k : ℝ) ^ 2 := one_le_pow₀ hQ1
      calc (Q k : ℝ) = (Q k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Q k : ℝ) * (Q k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = (Q k : ℝ) ^ 3 := by ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 5) := by positivity
    calc (1 + 2 * (Q k : ℝ)) * (2 : ℝ) ^ (k + 5)
        ≤ (128 * (Q k : ℝ) ^ 3) * (2 : ℝ) ^ (k + 5) :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = 1 * (128 * (2 : ℝ) ^ (k + 5) * (Q k : ℝ) ^ 3) := by ring
  apply max_le
  · refine hdiffx.trans ?_
    calc 1 / (M k : ℝ) ≤ (1 + 2 * (Q k : ℝ)) / (M k : ℝ) := by
          apply div_le_div_of_nonneg_right _ hMpos.le; linarith
      _ ≤ (1 / 2 : ℝ) ^ (k + 5) := hfinal
  · calc |py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + (b : ℝ) / (M k : ℝ) -
            (py + (a : ℝ) / ((M k : ℝ) * (M k : ℝ)) + fy)| +
            Λ (k + 1) * |px + (a : ℝ) / (M k : ℝ) - (px + fx)|
        ≤ 1 / (M k : ℝ) + (2 * (Q k : ℝ)) * (1 / (M k : ℝ)) := by
          apply add_le_add hdiffy
          exact mul_le_mul hΛ hdiffx (abs_nonneg _) (by positivity)
      _ = (1 + 2 * (Q k : ℝ)) / (M k : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (k + 5) := hfinal

/-- Every orbit of SHomeo is dense in T2 (minimality). -/
lemma SHomeo_minimal (y : T2) :
    Dense (Set.range fun n : ℤ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ n) y) := by
  rw [Metric.dense_iff]
  intro q ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 4) < ε := by
    have ht : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, lt_of_le_of_lt ?_ hk⟩
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  obtain ⟨n, hn_lt, hn_dist⟩ := RMap_grid_dense k (HMapInv (k + 1) y) (HMapInv (k + 1) q)
  rw [← TMap_iter_HMap, HMap_HMapInv, HMap_HMapInv] at hn_dist
  refine ⟨((SHomeo.toEquiv : Equiv.Perm T2) ^ (n : ℤ)) y, ?_, ⟨(n : ℤ), rfl⟩⟩
  rw [Metric.mem_ball]
  have hiter : ((SHomeo.toEquiv : Equiv.Perm T2) ^ (n : ℤ)) y = SHomeo^[n] y := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    rfl
  rw [hiter]
  have happrox := dist_SHomeo_iter_TMap_iter (k := k + 1) (by omega) hn_lt.le y
  have hle : (1 / 2 : ℝ) ^ (k + 1 + 6) ≤ (1 / 2 : ℝ) ^ (k + 5) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsum : (1 / 2 : ℝ) ^ (k + 5) + (1 / 2 : ℝ) ^ (k + 5) = (1 / 2 : ℝ) ^ (k + 4) := by
    rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring
  calc dist (SHomeo^[n] y) q
      ≤ dist (SHomeo^[n] y) ((TMap (k + 1))^[n] y) + dist ((TMap (k + 1))^[n] y) q :=
        dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (k + 1 + 6) + (1 / 2 : ℝ) ^ (k + 5) := add_le_add happrox hn_dist
    _ ≤ (1 / 2 : ℝ) ^ (k + 5) + (1 / 2 : ℝ) ^ (k + 5) := by linarith
    _ = (1 / 2 : ℝ) ^ (k + 4) := hsum
    _ < ε := hk

/-- SHomeo is NOT equicontinuous on T2. -/
lemma SHomeo_not_equicontinuous :
    ¬ Equicontinuous (fun n : ℤ => (((SHomeo.toEquiv : Equiv.Perm T2) ^ n : Equiv.Perm T2) : T2 → T2)) := by
  intro hEq
  have hAt := Metric.equicontinuousAt_iff.mp (hEq (0, 0)) (1 / 4) (by norm_num)
  rcases hAt with ⟨δ, hδ_pos, hδ⟩
  obtain ⟨k, hk1, hkδ⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / (4 * (Q k : ℝ)) < δ := by
    have ht : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hδ_pos)).exists
    refine ⟨j + 1, by omega, lt_of_le_of_lt ?_ hj⟩
    have hpow : 2 ^ (j + 1) ≤ Q (j + 1) := by
      unfold Q
      apply Nat.pow_le_pow_right (by norm_num)
      induction j with
      | zero => simp [E]
      | succ j ih => rw [E]; omega
    have hQ : (2 : ℝ) ^ j ≤ 4 * (Q (j + 1) : ℝ) := by
      have h1 : (2 : ℝ) ^ (j + 1) ≤ Q (j + 1) := by exact_mod_cast hpow
      have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hQ
  let x₂ : ℝ := 1 / (4 * (Q k : ℝ))
  let z₂ : T2 := ((x₂ : T1), (0 : T1))
  have hz₂_dist : dist z₂ (0, 0) < δ := by
    rw [Prod.dist_eq]
    have h0 : dist (0 : T1) 0 = 0 := dist_self 0
    rw [h0, max_eq_left dist_nonneg]
    calc dist (x₂ : T1) ((0 : ℝ) : T1)
        ≤ |x₂ - 0| := dist_coe_T1_le_abs x₂ 0
      _ = x₂ := by rw [sub_zero, abs_of_pos]; unfold x₂; have := Q_pos k; positivity
      _ < δ := hkδ
  let n : ℕ := mParam k
  have hn_lt : n ≤ Q (k + 1) := by
    have h1 : n ≤ M k := by have := two_mul_mParam k; omega
    have h2 : M k ≤ Q (k + 1) := by
      rw [Q_succ]
      have hMQ : 1 ≤ M k * Q k := Nat.mul_pos (M_pos k) (Q_pos k)
      calc M k = M k * 1 := (mul_one _).symm
        _ ≤ M k * (M k * Q k) := Nat.mul_le_mul_left _ hMQ
        _ = M k * M k * Q k := by ring
    omega
  have hsmall := hδ z₂ hz₂_dist (n : ℤ)
  have hiter1 : ((SHomeo.toEquiv : Equiv.Perm T2) ^ (n : ℤ)) (0, 0) = SHomeo^[n] (0, 0) := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl
  have hiter2 : ((SHomeo.toEquiv : Equiv.Perm T2) ^ (n : ℤ)) z₂ = SHomeo^[n] z₂ := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl
  rw [hiter1, hiter2] at hsmall
  have hT1 : (TMap (k + 1))^[n] (0, 0) =
      (((n * αSeq (k + 1) : ℝ) : T1),
       ((n * βSeq (k + 1) + ΦFn (k + 1) (n * αSeq (k + 1)) - ΦFn (k + 1) 0 : ℝ) : T1)) := by
    rw [TMap_iter_zero, HMap]
    dsimp only
    rw [ΦT1, liftT1_coe, ΦFn_zero, sub_zero]
    refine Prod.ext rfl (coe_T1_add _ _).symm
  have hT2 : (TMap (k + 1))^[n] z₂ =
      (((x₂ + n * αSeq (k + 1) : ℝ) : T1),
       ((n * βSeq (k + 1) + ΦFn (k + 1) (x₂ + n * αSeq (k + 1)) - ΦFn (k + 1) x₂ : ℝ) : T1)) := by
    have hz₂' : z₂ = HMap (k + 1) ((x₂ : T1), ((-ΦFn (k + 1) x₂ : ℝ) : T1)) := by
      refine Prod.ext rfl ?_
      change (0 : T1) = ((-ΦFn (k + 1) x₂ : ℝ) : T1) + liftT1 (ΦFn (k + 1)) _ (x₂ : T1)
      rw [liftT1_coe, ← coe_T1_add]; simp
    rw [hz₂', TMap_iter_HMap, RMap_iter, HMap]
    dsimp only
    have hx : (x₂ : T1) + ((n * αSeq (k + 1) : ℝ) : T1) = ((x₂ + n * αSeq (k + 1) : ℝ) : T1) :=
      (coe_T1_add _ _).symm
    rw [hx, ΦT1, liftT1_coe]
    refine Prod.ext rfl ?_
    dsimp only
    rw [← coe_T1_add, ← coe_T1_add]; congr 1; abel
  have hQ_nα : ∃ z : ℤ, (Q k : ℝ) * ((n : ℝ) * αSeq (k + 1)) = 1 / 2 + z := by
    rcases Q_mul_αSeq_is_nat k with ⟨z₀, hz₀⟩
    refine ⟨(n * z₀ : ℕ), ?_⟩
    rw [αSeq, Finset.sum_range_succ, ← αSeq]
    have h2n : (2 : ℝ) * (n : ℝ) = (M k : ℝ) := by exact_mod_cast two_mul_mParam k
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := mParam_ge k; omega)
    have hM0 : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos k).ne'
    have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
    have hterm : (Q k : ℝ) * ((n : ℝ) * αTerm k) = 1 / 2 := by
      unfold αTerm
      rw [← h2n]; field_simp
    calc (Q k : ℝ) * ((n : ℝ) * (αSeq k + αTerm k))
        = (n : ℝ) * ((Q k : ℝ) * αSeq k) + (Q k : ℝ) * ((n : ℝ) * αTerm k) := by ring
      _ = (n : ℝ) * (z₀ : ℝ) + 1 / 2 := by rw [hz₀, hterm]
      _ = 1 / 2 + ((n * z₀ : ℕ) : ℝ) := by push_cast; ring
  rcases hQ_nα with ⟨zα, hzα⟩
  have hphi_k_0 : psi ((Q k : ℝ) * ((n : ℝ) * αSeq (k + 1))) - psi ((Q k : ℝ) * 0) = 1 / 2 := by
    rw [hzα, psi_add_int, psi_half, mul_zero, psi_zero, sub_zero]
  have hphi_k_x2 : psi ((Q k : ℝ) * (x₂ + (n : ℝ) * αSeq (k + 1))) - psi ((Q k : ℝ) * x₂) = 0 := by
    have hQ0 : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos k).ne'
    have hQx2 : (Q k : ℝ) * x₂ = 1 / 4 := by unfold x₂; field_simp
    rw [mul_add, hQx2, hzα, show (1 / 4 : ℝ) + (1 / 2 + (zα : ℝ)) = (3 / 4 : ℝ) + (zα : ℝ) by ring,
      psi_add_int, psi_three_quarters, psi_quarter, sub_self]
  have hΦk_diff : |(ΦFn k ((n : ℝ) * αSeq (k + 1)) - ΦFn k 0) -
      (ΦFn k (x₂ + (n : ℝ) * αSeq (k + 1)) - ΦFn k x₂)| ≤ 1 / 16 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hΛj : Λ (j + 1) ≤ 2 * (Q j : ℝ) := Λ_succ_le j
    have hQratio : (Q j : ℝ) * 2 ^ 24 ≤ (Q (j + 1) : ℝ) := by exact_mod_cast Q_le_Q_succ j
    have hQpos : (0 : ℝ) < Q (j + 1) := Nat.cast_pos.mpr (Q_pos (j + 1))
    have hx2_pos : 0 ≤ x₂ := by unfold x₂; positivity
    have h1 := ΦFn_lip (j + 1) ((n : ℝ) * αSeq (j + 1 + 1)) (x₂ + (n : ℝ) * αSeq (j + 1 + 1))
    have h2 := ΦFn_lip (j + 1) x₂ 0
    have hre : (ΦFn (j + 1) ((n : ℝ) * αSeq (j + 1 + 1)) - ΦFn (j + 1) 0) -
        (ΦFn (j + 1) (x₂ + (n : ℝ) * αSeq (j + 1 + 1)) - ΦFn (j + 1) x₂) =
        (ΦFn (j + 1) ((n : ℝ) * αSeq (j + 1 + 1)) - ΦFn (j + 1) (x₂ + (n : ℝ) * αSeq (j + 1 + 1))) +
        (ΦFn (j + 1) x₂ - ΦFn (j + 1) 0) := by ring
    rw [hre]
    calc |(ΦFn (j + 1) ((n : ℝ) * αSeq (j + 1 + 1)) - ΦFn (j + 1) (x₂ + (n : ℝ) * αSeq (j + 1 + 1))) +
            (ΦFn (j + 1) x₂ - ΦFn (j + 1) 0)|
        ≤ |ΦFn (j + 1) ((n : ℝ) * αSeq (j + 1 + 1)) - ΦFn (j + 1) (x₂ + (n : ℝ) * αSeq (j + 1 + 1))| +
          |ΦFn (j + 1) x₂ - ΦFn (j + 1) 0| := abs_add_le _ _
      _ ≤ Λ (j + 1) * |-x₂| + Λ (j + 1) * |x₂| := by
          have hs1 : (n : ℝ) * αSeq (j + 1 + 1) - (x₂ + (n : ℝ) * αSeq (j + 1 + 1)) = -x₂ := by ring
          rw [hs1] at h1; rw [sub_zero] at h2; exact add_le_add h1 h2
      _ = 2 * Λ (j + 1) * x₂ := by rw [abs_neg, abs_of_nonneg hx2_pos]; ring
      _ ≤ 2 * (2 * (Q j : ℝ)) * (1 / (4 * (Q (j + 1) : ℝ))) := by
          unfold x₂; gcongr
      _ = (Q j : ℝ) / (Q (j + 1) : ℝ) := by field_simp; ring
      _ ≤ 1 / 16 := by
          rw [div_le_div_iff₀ hQpos (by norm_num)]
          have : (0 : ℝ) ≤ Q j := Nat.cast_nonneg _
          linarith
  let err : ℝ := (ΦFn k ((n : ℝ) * αSeq (k + 1)) - ΦFn k 0) -
      (ΦFn k (x₂ + (n : ℝ) * αSeq (k + 1)) - ΦFn k x₂)
  have hT_dist : 7 / 16 ≤ dist ((TMap (k + 1))^[n] (0, 0)) ((TMap (k + 1))^[n] z₂) := by
    rw [hT1, hT2, Prod.dist_eq]
    refine le_max_of_le_right ?_
    rw [dist_eq_norm, ← coe_T1_sub]
    have hreal : (n * βSeq (k + 1) + ΦFn (k + 1) (n * αSeq (k + 1)) - ΦFn (k + 1) 0) -
        (n * βSeq (k + 1) + ΦFn (k + 1) (x₂ + n * αSeq (k + 1)) - ΦFn (k + 1) x₂) =
        1 / 2 + err := by
      have h1 : ΦFn (k + 1) (n * αSeq (k + 1)) = ΦFn k (n * αSeq (k + 1)) + psi ((Q k : ℝ) * (n * αSeq (k + 1))) := by
        rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
      have h2 : ΦFn (k + 1) 0 = ΦFn k 0 + psi ((Q k : ℝ) * 0) := by
        rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
      have h3 : ΦFn (k + 1) (x₂ + n * αSeq (k + 1)) =
          ΦFn k (x₂ + n * αSeq (k + 1)) + psi ((Q k : ℝ) * (x₂ + n * αSeq (k + 1))) := by
        rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
      have h4 : ΦFn (k + 1) x₂ = ΦFn k x₂ + psi ((Q k : ℝ) * x₂) := by
        rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
      unfold err; linarith
    rw [hreal]
    have hnorm : ‖((1 / 2 + err : ℝ) : T1)‖ ≥ ‖((1 / 2 : ℝ) : T1)‖ - ‖((err : ℝ) : T1)‖ := by
      have := norm_sub_norm_le ((1 / 2 : ℝ) : T1) ((-err : ℝ) : T1)
      have h1 : ((1 / 2 : ℝ) : T1) - ((-err : ℝ) : T1) = ((1 / 2 + err : ℝ) : T1) := by
        rw [← coe_T1_sub]; congr 1; ring
      have h2 : ‖((-err : ℝ) : T1)‖ = ‖((err : ℝ) : T1)‖ := by
        have : ((-err : ℝ) : T1) = -((err : ℝ) : T1) := by
          rw [show -err = 0 - err by ring, coe_T1_sub]; simp
        rw [this, norm_neg]
      rw [h1, h2] at this
      linarith
    have hhalf : ‖((1 / 2 : ℝ) : T1)‖ = 1 / 2 := psi_half
    have herr : ‖((err : ℝ) : T1)‖ ≤ 1 / 16 := (norm_coe_T1_le_abs err).trans hΦk_diff
    linarith
  have ha1 := dist_SHomeo_iter_TMap_iter (k := k + 1) (by omega) hn_lt (0, 0)
  have ha2 := dist_SHomeo_iter_TMap_iter (k := k + 1) (by omega) hn_lt z₂
  have hpow : (1 / 2 : ℝ) ^ (k + 1 + 6) ≤ 1 / 64 := by
    calc (1 / 2 : ℝ) ^ (k + 1 + 6) ≤ (1 / 2 : ℝ) ^ 6 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  have htri1 := dist_triangle ((TMap (k + 1))^[n] (0, 0)) (SHomeo^[n] (0, 0)) ((TMap (k + 1))^[n] z₂)
  have htri2 := dist_triangle (SHomeo^[n] (0, 0)) (SHomeo^[n] z₂) ((TMap (k + 1))^[n] z₂)
  rw [dist_comm ((TMap (k + 1))^[n] (0, 0)) (SHomeo^[n] (0, 0))] at htri1
  linarith

/-- For any fixed integer time t, TMap m at (t mod Q m) converges to SHomeo^t (0, 0) as m -> infinity. -/
lemma tendsto_TMap_zpow_zero (t : ℤ) :
    Tendsto (fun m : ℕ => (TMap m)^[(t % (Q m : ℤ)).toNat] (0, 0)) atTop
      (𝓝 (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0))) := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · have hev : ∀ᶠ m in atTop,
        dist ((TMap m)^[((n : ℤ) % (Q m : ℤ)).toNat] (0, 0))
          (((SHomeo.toEquiv : Equiv.Perm T2) ^ (n : ℤ)) (0, 0)) ≤ (1 / 2 : ℝ) ^ (m + 6) := by
      filter_upwards [eventually_ge_atTop (max 1 n)] with m hm
      have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
      have hmn : n ≤ m := le_trans (le_max_right _ _) hm
      have hnQ : n < Q m := by
        have h1 : m < Q m := by
          unfold Q
          have hE : m ≤ E m := by
            induction m with
            | zero => simp [E]
            | succ j ih => rw [E]; omega
          exact lt_of_le_of_lt hE (Nat.lt_two_pow_self)
        omega
      have hmod : ((n : ℤ) % (Q m : ℤ)).toNat = n := by
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hnQ)]
        simp
      rw [hmod, zpow_natCast, Equiv.Perm.coe_pow, dist_comm]
      exact dist_SHomeo_iter_TMap_iter hm1 hnQ.le (0, 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 6)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 6))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨max N₁ N₂, fun m hm => lt_of_le_of_lt (hN₁ m (le_trans (le_max_left _ _) hm))
      (hN₂ m (le_trans (le_max_right _ _) hm))⟩
  · -- Negative time t = -(n : ℤ): apply SHomeo^[n] and use continuity of (SHomeo.symm)^[n]
    have hiter_neg : ((SHomeo.toEquiv : Equiv.Perm T2) ^ (-(n : ℤ))) (0, 0) =
        (SHomeo.symm)^[n] (0, 0) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
      rfl
    rw [hiter_neg]
    have hcont : Continuous (fun p : T2 => (SHomeo.symm)^[n] p) :=
      SHomeo.continuous_invFun.iterate n
    have hconv0 : Tendsto (fun m : ℕ => SHomeo^[n] ((TMap m)^[((-(n : ℤ)) % (Q m : ℤ)).toNat] (0, 0)))
        atTop (𝓝 (0, 0)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 6)) atTop (𝓝 0) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 6))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
      refine ⟨max (max 1 n) N₁, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      have hmn : n ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      have hmN : N₁ ≤ m := le_trans (le_max_right _ _) hm
      have hnQ : n < Q m := by
        have h1 : m < Q m := by
          unfold Q
          have hE : m ≤ E m := by
            induction m with
            | zero => simp [E]
            | succ j ih => rw [E]; omega
          exact lt_of_le_of_lt hE (Nat.lt_two_pow_self)
        omega
      let u : ℕ := ((-(n : ℤ)) % (Q m : ℤ)).toNat
      have hu_add : n + u = Q m ∨ (n = 0 ∧ u = 0) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · right; simp [u]
        · left
          have h1 : (-(n : ℤ)) % (Q m : ℤ) = (Q m : ℤ) - (n : ℤ) := by
            have hlt : 0 ≤ (Q m : ℤ) - (n : ℤ) := by omega
            have hlt2 : (Q m : ℤ) - (n : ℤ) < (Q m : ℤ) := by omega
            have heq : -(n : ℤ) = ((Q m : ℤ) - (n : ℤ)) + (-1) * (Q m : ℤ) := by ring
            rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlt hlt2]
          have : u = Q m - n := by
            unfold u; rw [h1]; omega
          omega
      have hTm0 : (TMap m)^[n] ((TMap m)^[u] (0, 0)) = (0, 0) := by
        rw [← Function.iterate_add_apply]
        rcases hu_add with h | ⟨rfl, hu0⟩
        · rw [h, TMap_periodic]
        · simp [hu0]
      have happrox := dist_SHomeo_iter_TMap_iter hm1 hnQ.le ((TMap m)^[u] (0, 0))
      rw [hTm0] at happrox
      exact lt_of_le_of_lt happrox (hN₁ m hmN)
    have hcomp := (hcont.tendsto (0, 0)).comp hconv0
    refine hcomp.congr fun m => ?_
    change (SHomeo.symm)^[n] (SHomeo^[n] _) = _
    have hinv : Function.LeftInverse SHomeo.symm SHomeo := SHomeo.left_inv
    exact hinv.iterate n _

/-! ### Section 4: Word hierarchy, index maps, primitivity, and tracking bounds -/

lemma HMap_lip_T1 (k : ℕ) (x₁ x₂ y₁ y₂ : T1) :
    dist (HMap k (x₁, y₁)) (HMap k (x₂, y₂)) ≤
      max (dist x₁ x₂) (dist y₁ y₂ + Λ k * dist x₁ x₂) := by
  induction x₁ using QuotientAddGroup.induction_on with | H u₁ =>
  induction x₂ using QuotientAddGroup.induction_on with | H u₂ =>
  induction y₁ using QuotientAddGroup.induction_on with | H v₁ =>
  induction y₂ using QuotientAddGroup.induction_on with | H v₂ =>
  let δ : ℝ := (u₁ - u₂) - (round (u₁ - u₂) : ℝ)
  have hδ_abs : |δ| = dist (u₁ : T1) (u₂ : T1) := by
    rw [dist_eq_norm, ← coe_T1_sub, AddCircle.norm_eq]
    simp [δ]
  have hu₁ : (u₁ : T1) = ((u₂ + δ : ℝ) : T1) := by
    have h : u₂ + δ = u₁ + ((-round (u₁ - u₂) : ℤ) : ℝ) := by unfold δ; push_cast; ring
    rw [h, coe_T1_add_int]
  rw [Prod.dist_eq]
  apply max_le_max le_rfl
  change dist ((v₁ : T1) + ΦT1 k (u₁ : T1)) ((v₂ : T1) + ΦT1 k (u₂ : T1)) ≤ _
  conv_lhs => rw [hu₁]
  rw [ΦT1, liftT1_coe, liftT1_coe, dist_eq_norm]
  have hsub : ((v₁ : T1) + ((ΦFn k (u₂ + δ) : ℝ) : T1)) - ((v₂ : T1) + ((ΦFn k u₂ : ℝ) : T1)) =
      ((v₁ : T1) - (v₂ : T1)) + ((ΦFn k (u₂ + δ) - ΦFn k u₂ : ℝ) : T1) := by
    rw [coe_T1_sub]; abel
  rw [hsub]
  calc ‖((v₁ : T1) - (v₂ : T1)) + ((ΦFn k (u₂ + δ) - ΦFn k u₂ : ℝ) : T1)‖
      ≤ ‖(v₁ : T1) - (v₂ : T1)‖ + ‖((ΦFn k (u₂ + δ) - ΦFn k u₂ : ℝ) : T1)‖ := norm_add_le _ _
    _ ≤ dist (v₁ : T1) (v₂ : T1) + |ΦFn k (u₂ + δ) - ΦFn k u₂| := by
        rw [dist_eq_norm]; exact add_le_add_right (norm_coe_T1_le_abs _) _
    _ ≤ dist (v₁ : T1) (v₂ : T1) + Λ k * |u₂ + δ - u₂| := by
        linarith [ΦFn_lip k (u₂ + δ) u₂]
    _ = dist (v₁ : T1) (v₂ : T1) + Λ k * dist (u₁ : T1) (u₂ : T1) := by
        rw [add_sub_cancel_left, hδ_abs]

/-- Repeat a list n times. -/
def rep {α : Type*} (n : ℕ) (l : List α) : List α :=
  (List.replicate n l).flatten

lemma rep_zero {α : Type*} (l : List α) : rep 0 l = [] := rfl

lemma rep_succ {α : Type*} (n : ℕ) (l : List α) : rep (n + 1) l = l ++ rep n l := by
  simp [rep, List.replicate_succ]

lemma rep_one {α : Type*} (l : List α) : rep 1 l = l := by
  simp [rep]

lemma rep_add {α : Type*} (a b : ℕ) (l : List α) : rep (a + b) l = rep a l ++ rep b l := by
  induction a with
  | zero => simp [rep_zero]
  | succ a ih => rw [Nat.succ_add, rep_succ, rep_succ, ih, List.append_assoc]

lemma rep_succ_right {α : Type*} (n : ℕ) (l : List α) : rep (n + 1) l = rep n l ++ l := by
  rw [rep_add, rep_one]

lemma rep_length {α : Type*} (n : ℕ) (l : List α) : (rep n l).length = n * l.length := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, List.length_append, ih, Nat.succ_mul, add_comm]

lemma rep_map {α β : Type*} (f : α → β) (n : ℕ) (l : List α) :
    (rep n l).map f = rep n (l.map f) := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, rep_succ, List.map_append, ih]

lemma rep_count {α : Type*} [BEq α] (a : α) (n : ℕ) (l : List α) :
    (rep n l).count a = n * l.count a := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, List.count_append, ih, Nat.succ_mul, add_comm]

lemma mem_rep {α : Type*} {x : α} {n : ℕ} {l : List α} (hx : x ∈ rep n l) : x ∈ l := by
  induction n with
  | zero => simp [rep_zero] at hx
  | succ n ih =>
    rw [rep_succ, List.mem_append] at hx
    rcases hx with h | h
    · exact h
    · exact ih h

lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h2 : i < (l₁ ++ l₂).length
  · have hsub : i - l₁.length < l₂.length := by rw [List.length_append] at h2; omega
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ hsub, List.getElem_append_right hi]
  · have hsub : l₂.length ≤ i - l₁.length := by rw [List.length_append] at h2; omega
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h2), List.getD_eq_default _ _ hsub]

lemma getD_drop {α : Type*} (l : List α) (n i : ℕ) (d : α) :
    (l.drop n).getD i d = l.getD (n + i) d := by
  by_cases h : n + i < l.length
  · have h' : i < (l.drop n).length := by rw [List.length_drop]; omega
    rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h, List.getElem_drop]
  · have h' : (l.drop n).length ≤ i := by rw [List.length_drop]; omega
    rw [List.getD_eq_default _ _ h', List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

lemma getD_rep {α : Type*} (n : ℕ) (l : List α) (d : α) {i : ℕ}
    (hi : i < n * l.length) :
    (rep n l).getD i d = l.getD (i % l.length) d := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rep_succ]
    by_cases h : i < l.length
    · rw [getD_append_left _ _ _ h, Nat.mod_eq_of_lt h]
    · have hge : l.length ≤ i := Nat.le_of_not_lt h
      rw [getD_append_right _ _ _ hge]
      have hi' : i - l.length < n * l.length := by rw [Nat.succ_mul] at hi; omega
      rw [ih hi']
      congr 1
      have hsub : i - l.length + l.length = i := Nat.sub_add_cancel hge
      conv_rhs => rw [← hsub, Nat.add_mod_right]

lemma getD_range {n i : ℕ} (hi : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]

lemma map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hi2]

/-- Named building blocks of the stage (j+1) -> (j+2) substitution. -/
def blockA {α : Type*} (j : ℕ) (base : List α) : List α := base.drop (dParam j)
def blockS {α : Type*} (j : ℕ) (base : List α) : List α := base.drop (Q (j + 1) - dParam j)
def blockG {α : Type*} (j : ℕ) (base : List α) : List α := base.drop (eParam j)

def blockU {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (rParam j - 1) base ++ blockA j base

def blockD {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (rParam j) base ++ blockS j base

def blockB {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (mParam j) (blockU j base) ++ rep (mParam j) (blockD j base)

def blockBp {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (mParam j) (blockU j base) ++ rep (mParam j - 1) (blockD j base) ++
    rep (rParam j - 1) base ++ blockS j base

def blockC {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (dParam j - 1) (blockB j base) ++ blockBp j base ++ blockG j base

def blockEp {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (M j) (blockC j base)

def blockE {α : Type*} (j : ℕ) (base : List α) : List α :=
  blockEp j base ++ blockS j base

def blockF {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (LParam j - 1) (blockE j base) ++ blockEp j base

def stepBuild {α : Type*} (j : ℕ) (base : List α) : List α :=
  rep (M j) (blockF j base) ++ base

lemma blockA_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockA j base).length = Q (j + 1) - dParam j := by
  simp [blockA, hb]

lemma blockS_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockS j base).length = dParam j := by
  have hd := dParam_lt_Q_succ j
  simp only [blockS, List.length_drop, hb]; omega

lemma blockG_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockG j base).length = Q (j + 1) - eParam j := by
  simp [blockG, hb]

lemma sub_one_mul_add {a b : ℕ} (ha : 1 ≤ a) : (a - 1) * b + b = a * b := by
  have h : (a - 1) + 1 = a := Nat.sub_add_cancel ha
  calc (a - 1) * b + b = ((a - 1) + 1) * b := by rw [Nat.add_mul, one_mul]
    _ = a * b := by rw [h]

lemma blockU_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockU j base).length = LParam j - dParam j := by
  have hr : 1 ≤ rParam j := by have := rParam_ge j; omega
  have hd := dParam_lt_Q_succ j
  have hL := rParam_mul_Q_succ j
  simp only [blockU, List.length_append, rep_length, blockA_length j hb, hb]
  have hmul : (rParam j - 1) * Q (j + 1) + Q (j + 1) = LParam j := by
    rw [sub_one_mul_add hr, hL]
  omega

lemma blockD_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockD j base).length = LParam j + dParam j := by
  simp only [blockD, List.length_append, rep_length, blockS_length j hb, hb, rParam_mul_Q_succ]

lemma blockB_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockB j base).length = M (j + 1) := by
  have hd : dParam j ≤ LParam j := by
    have h1 := dParam_lt_Q_succ j
    have h2 := rParam_mul_Q_succ j
    have h3 : 1 ≤ rParam j := by have := rParam_ge j; omega
    nlinarith
  simp only [blockB, List.length_append, rep_length, blockU_length j hb, blockD_length j hb]
  have h2m := two_mul_mParam j
  have hML := M_mul_LParam j
  zify [hd]
  have h2m' : (2 : ℤ) * (mParam j : ℤ) = (M j : ℤ) := by exact_mod_cast h2m
  have hML' : (M j : ℤ) * (LParam j : ℤ) = (M (j + 1) : ℤ) := by exact_mod_cast hML
  linear_combination (LParam j : ℤ) * h2m' + hML'

lemma blockBp_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockBp j base).length = M (j + 1) - Q (j + 1) := by
  have hm : 1 ≤ mParam j := by have := mParam_ge j; omega
  have hr : 1 ≤ rParam j := by have := rParam_ge j; omega
  have hB := blockB_length j hb
  have hQ_le_M : Q (j + 1) ≤ M (j + 1) := by
    have h1 := rParam_mul_Q_succ j
    have h2 := M_mul_LParam j
    have hM1 : 1 ≤ M j := M_pos j
    nlinarith
  have hD_eq : (blockD j base).length = (rep (rParam j - 1) base ++ blockS j base).length + Q (j + 1) := by
    simp only [blockD, List.length_append, rep_length, hb]
    have := sub_one_mul_add (b := Q (j + 1)) hr
    omega
  have hB_eq : (blockB j base).length = (blockBp j base).length + Q (j + 1) := by
    simp only [blockB, blockBp, List.length_append, rep_length]
    have hms := sub_one_mul_add (b := (blockD j base).length) hm
    have hlen : (rep (rParam j - 1) base ++ blockS j base).length =
        (rParam j - 1) * base.length + (blockS j base).length := by
      simp [rep_length]
    omega
  omega

lemma blockC_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockC j base).length = dParam j * M (j + 1) - eParam j := by
  have hd1 : 1 ≤ dParam j := by unfold dParam; exact Nat.mul_pos (M_pos j) (Q_pos j)
  have he := eParam_lt_Q_succ j
  have hQM : Q (j + 1) ≤ M (j + 1) := by
    have h1 := rParam_mul_Q_succ j
    have h2 := M_mul_LParam j
    have hr : 1 ≤ rParam j := by have := rParam_ge j; omega
    have hM1 : 1 ≤ M j := M_pos j
    nlinarith
  simp only [blockC, List.length_append, rep_length, blockB_length j hb, blockBp_length j hb,
    blockG_length j hb]
  have hmul := sub_one_mul_add (b := M (j + 1)) hd1
  omega

lemma blockEp_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockEp j base).length = M (j + 1) * Q (j + 1) - dParam j := by
  have he_le : eParam j ≤ dParam j * M (j + 1) := by
    have h1 := eParam_lt_dParam j
    have h2 : 1 ≤ M (j + 1) := M_pos (j + 1)
    nlinarith
  simp only [blockEp, rep_length, blockC_length j hb]
  rw [Nat.mul_sub_left_distrib]
  have h1 : M j * (dParam j * M (j + 1)) = M (j + 1) * Q (j + 1) := by
    rw [← mul_assoc, M_mul_dParam j, mul_comm]
  have h2 : M j * eParam j = dParam j := rfl
  rw [h1, h2]

lemma blockE_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockE j base).length = M (j + 1) * Q (j + 1) := by
  have hd_le : dParam j ≤ M (j + 1) * Q (j + 1) := by
    have h1 := dParam_lt_Q_succ j
    have h2 : 1 ≤ M (j + 1) := M_pos (j + 1)
    nlinarith
  simp only [blockE, List.length_append, blockEp_length j hb, blockS_length j hb]
  omega

lemma blockF_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (blockF j base).length = LParam j * M (j + 1) * Q (j + 1) - dParam j := by
  have hL1 : 1 ≤ LParam j := by have := LParam_ge j; omega
  have hd_le : dParam j ≤ M (j + 1) * Q (j + 1) := by
    have h1 := dParam_lt_Q_succ j
    have h2 : 1 ≤ M (j + 1) := M_pos (j + 1)
    nlinarith
  simp only [blockF, List.length_append, rep_length, blockE_length j hb, blockEp_length j hb]
  have hmul : (LParam j - 1) * (M (j + 1) * Q (j + 1)) + M (j + 1) * Q (j + 1) =
      LParam j * M (j + 1) * Q (j + 1) := by
    rw [sub_one_mul_add hL1, mul_assoc]
  omega

lemma stepBuild_length {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    (stepBuild j base).length = Q (j + 2) := by
  have hd_le : dParam j ≤ LParam j * M (j + 1) * Q (j + 1) := by
    have h1 := dParam_lt_Q_succ j
    have h2 : 1 ≤ LParam j * M (j + 1) := Nat.mul_pos (by have := LParam_ge j; omega) (M_pos (j + 1))
    nlinarith
  simp only [stepBuild, List.length_append, rep_length, blockF_length j hb, hb]
  rw [Nat.mul_sub_left_distrib]
  have h1 : M j * (LParam j * M (j + 1) * Q (j + 1)) = Q (j + 2) := by
    rw [Q_succ (j + 1), ← M_mul_LParam j]; ring
  have h2 : M j * dParam j = Q (j + 1) := M_mul_dParam j
  have hQle : Q (j + 1) ≤ Q (j + 2) := Q_mono (Nat.le_succ _)
  rw [h1, h2]
  omega

lemma blockA_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockA j base).map f = blockA j (base.map f) := by simp [blockA]
lemma blockS_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockS j base).map f = blockS j (base.map f) := by simp [blockS]
lemma blockG_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockG j base).map f = blockG j (base.map f) := by simp [blockG]
lemma blockU_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockU j base).map f = blockU j (base.map f) := by
  simp only [blockU, List.map_append, rep_map, blockA_map]
lemma blockD_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockD j base).map f = blockD j (base.map f) := by
  simp only [blockD, List.map_append, rep_map, blockS_map]
lemma blockB_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockB j base).map f = blockB j (base.map f) := by
  simp only [blockB, List.map_append, rep_map, blockU_map, blockD_map]
lemma blockBp_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockBp j base).map f = blockBp j (base.map f) := by
  simp only [blockBp, List.map_append, rep_map, blockU_map, blockD_map, blockS_map]
lemma blockC_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockC j base).map f = blockC j (base.map f) := by
  simp only [blockC, List.map_append, rep_map, blockB_map, blockBp_map, blockG_map]
lemma blockEp_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockEp j base).map f = blockEp j (base.map f) := by
  simp only [blockEp, rep_map, blockC_map]
lemma blockE_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockE j base).map f = blockE j (base.map f) := by
  simp only [blockE, List.map_append, blockEp_map, blockS_map]
lemma blockF_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (blockF j base).map f = blockF j (base.map f) := by
  simp only [blockF, List.map_append, rep_map, blockE_map, blockEp_map]

lemma stepBuild_map {α β : Type*} (f : α → β) (j : ℕ) (base : List α) :
    (stepBuild j base).map f = stepBuild j (base.map f) := by
  simp only [stepBuild, List.map_append, rep_map, blockF_map]

lemma mem_blockU {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockU j base) : x ∈ base := by
  rw [blockU, List.mem_append] at hx
  rcases hx with h | h
  · exact mem_rep h
  · exact List.mem_of_mem_drop h

lemma mem_blockD {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockD j base) : x ∈ base := by
  rw [blockD, List.mem_append] at hx
  rcases hx with h | h
  · exact mem_rep h
  · exact List.mem_of_mem_drop h

lemma mem_blockB {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockB j base) : x ∈ base := by
  rw [blockB, List.mem_append] at hx
  rcases hx with h | h
  · exact mem_blockU (mem_rep h)
  · exact mem_blockD (mem_rep h)

lemma mem_blockBp {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockBp j base) : x ∈ base := by
  simp only [blockBp, List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact mem_blockU (mem_rep h)
  · exact mem_blockD (mem_rep h)
  · exact mem_rep h
  · exact List.mem_of_mem_drop h

lemma mem_blockC {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockC j base) : x ∈ base := by
  simp only [blockC, List.mem_append] at hx
  rcases hx with (h | h) | h
  · exact mem_blockB (mem_rep h)
  · exact mem_blockBp h
  · exact List.mem_of_mem_drop h

lemma mem_blockEp {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockEp j base) : x ∈ base :=
  mem_blockC (mem_rep hx)

lemma mem_blockE {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockE j base) : x ∈ base := by
  rw [blockE, List.mem_append] at hx
  rcases hx with h | h
  · exact mem_blockEp h
  · exact List.mem_of_mem_drop h

lemma mem_blockF {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ blockF j base) : x ∈ base := by
  rw [blockF, List.mem_append] at hx
  rcases hx with h | h
  · exact mem_blockE (mem_rep h)
  · exact mem_blockEp h

lemma mem_stepBuild {α : Type*} {x : α} {j : ℕ} {base : List α} (hx : x ∈ stepBuild j base) :
    x ∈ base := by
  rw [stepBuild, List.mem_append] at hx
  rcases hx with h | h
  · exact mem_blockF (mem_rep h)
  · exact h

/-- The index map tauList j : List Nat of length Q (j + 2) taking values in [0, Q (j + 1)). -/
def tauList (j : ℕ) : List ℕ := stepBuild j (List.range (Q (j + 1)))

lemma tauList_length (j : ℕ) : (tauList j).length = Q (j + 2) :=
  stepBuild_length j (List.length_range)

lemma tauList_mem_lt (j : ℕ) {x : ℕ} (hx : x ∈ tauList j) : x < Q (j + 1) :=
  List.mem_range.mp (mem_stepBuild hx)

/-- Base word of length n with a single 1 at index 0. -/
def baseWord (n : ℕ) : List (Fin 2) := 1 :: List.replicate (n - 1) 0

lemma baseWord_length {n : ℕ} (hn : 0 < n) : (baseWord n).length = n := by
  unfold baseWord
  rw [List.length_cons, List.length_replicate]
  omega

lemma baseWord_count_one (n : ℕ) : (baseWord n).count 1 = 1 := by
  unfold baseWord
  rw [List.count_cons_self, List.count_replicate]
  have h : ((0 : Fin 2) == (1 : Fin 2)) = false := rfl
  rw [h]; simp

/-- The symbolic words wList k of length Q k over Fin 2. -/
def wList : ℕ → List (Fin 2)
  | 0 => [1]
  | 1 => baseWord (Q 1)
  | j + 2 => stepBuild j (wList (j + 1))

lemma wList_length (k : ℕ) : (wList k).length = Q k := by
  match k with
  | 0 => simp [wList, Q_zero]
  | 1 => exact baseWord_length (Q_pos 1)
  | j + 2 => exact stepBuild_length j (wList_length (j + 1))

lemma wList_count_one_odd (k : ℕ) : (wList k).count 1 % 2 = 1 := by
  match k with
  | 0 => simp [wList]
  | 1 => rw [wList, baseWord_count_one]
  | j + 2 =>
    have ih := wList_count_one_odd (j + 1)
    rw [wList, stepBuild, List.count_append, rep_count]
    have h2 : 2 ∣ M j := by
      rw [← two_mul_mParam j]; exact dvd_mul_right 2 _
    rcases h2 with ⟨c, hc⟩
    rw [hc, mul_assoc]
    omega

/-- Primitivity of wList k: no nontrivial cyclic shift fixes wList k. -/
lemma wList_primitive (k : ℕ) {i₁ i₂ : ℕ} (hi₁ : i₁ < Q k) (hi₂ : i₂ < Q k)
    (h : ∀ s < Q k, (wList k).getD ((i₁ + s) % Q k) 0 = (wList k).getD ((i₂ + s) % Q k) 0) :
    i₁ = i₂ := by
  match k with
  | 0 => rw [Q_zero] at hi₁ hi₂; omega
  | j + 1 =>
    by_contra hne
    have hsym : ∀ a b : ℕ, a < Q (j + 1) → b < Q (j + 1) → a < b →
        (∀ s < Q (j + 1), (wList (j + 1)).getD ((a + s) % Q (j + 1)) 0 =
          (wList (j + 1)).getD ((b + s) % Q (j + 1)) 0) → False := by
      intro a b ha hb hab heq
      set q := Q (j + 1)
      set p := b - a
      have hq_pos : 0 < q := Q_pos (j + 1)
      have hp_pos : 0 < p := by omega
      have hp_lt : p < q := by omega
      have hper : ∀ s : ℕ, (wList (j + 1)).getD ((s + p) % q) 0 = (wList (j + 1)).getD (s % q) 0 := by
        intro s
        let t := (s + q - a) % q
        have ht : t < q := Nat.mod_lt _ hq_pos
        have h1 : (a + t) % q = s % q := by
          have hge : a ≤ s + q := by omega
          calc (a + (s + q - a) % q) % q
              = (a + (s + q - a)) % q := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (s + q) % q := by rw [Nat.add_sub_cancel' hge]
            _ = s % q := Nat.add_mod_right s q
        have h2 : (b + t) % q = (s + p) % q := by
          have hb_eq : b = a + p := by omega
          rw [hb_eq, show a + p + t = (a + t) + p by omega, Nat.add_mod, h1, ← Nat.add_mod]
        have h3 := heq t ht
        rw [h1, h2] at h3
        exact h3.symm
      have hper_mul : ∀ c s : ℕ, (wList (j + 1)).getD ((s + c * p) % q) 0 =
          (wList (j + 1)).getD (s % q) 0 := by
        intro c
        induction c with
        | zero => intro s; simp
        | succ c ih =>
          intro s
          rw [Nat.succ_mul, ← add_assoc, hper, ih]
      let g := Nat.gcd p q
      have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p q
      have hg_le_p : g ≤ p := Nat.gcd_le_left q hp_pos
      have hg_lt_q : g < q := lt_of_le_of_lt hg_le_p hp_lt
      have hg_dvd_half : g ∣ q / 2 := by
        have hq_pow : q = 2 ^ E (j + 1) := rfl
        rw [hq_pow] at hg_dvd_q
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_q with ⟨e, he_le, hg_eq⟩
        have hE1 : 1 ≤ E (j + 1) := by have := two_le_E_succ j; omega
        have he_lt : e < E (j + 1) := by
          by_contra hge
          have hEq : e = E (j + 1) := by omega
          rw [hEq] at hg_eq
          exact (ne_of_lt hg_lt_q) hg_eq
        have hhalf : q / 2 = 2 ^ (E (j + 1) - 1) := by
          have h2q := Q_succ_div_two_mul_two j
          have hpow : 2 * 2 ^ (E (j + 1) - 1) = 2 ^ E (j + 1) := by
            conv_rhs => rw [← Nat.sub_add_cancel hE1, pow_succ']
          change 2 * (q / 2) = q at h2q
          change 2 * 2 ^ (E (j + 1) - 1) = q at hpow
          omega
        rw [hhalf, hg_eq]
        exact Nat.pow_dvd_pow 2 (by omega)
      -- Bezout: find c : ℕ with (c * p) % q = g
      have hex_c : ∃ c : ℕ, (c * p) % q = g := by
        let x : ℤ := Nat.gcdA p q
        let y : ℤ := Nat.gcdB p q
        have hbez : (g : ℤ) = (p : ℤ) * x + (q : ℤ) * y := Nat.gcd_eq_gcd_ab p q
        let c : ℕ := (x % (q : ℤ)).toNat
        have hc_int : (c : ℤ) = x % (q : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
        refine ⟨c, ?_⟩
        have hmod : ((c * p : ℕ) : ℤ) % (q : ℤ) = (g : ℤ) % (q : ℤ) := by
          push_cast
          rw [hc_int, mul_comm, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          rw [hbez, Int.add_mul_emod_self_left]
        have hg_mod : (g : ℤ) % (q : ℤ) = (g : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg g) (Int.ofNat_lt.mpr hg_lt_q)
        rw [hg_mod] at hmod
        exact_mod_cast hmod
      rcases hex_c with ⟨c, hc⟩
      have hper_g : ∀ s : ℕ, (wList (j + 1)).getD ((s + g) % q) 0 = (wList (j + 1)).getD (s % q) 0 := by
        intro s
        have h1 := hper_mul c s
        rw [Nat.add_mod, hc] at h1
        rwa [Nat.add_mod, Nat.mod_eq_of_lt hg_lt_q]
      have hper_g_mul : ∀ m s : ℕ, (wList (j + 1)).getD ((s + m * g) % q) 0 =
          (wList (j + 1)).getD (s % q) 0 := by
        intro m
        induction m with
        | zero => intro s; simp
        | succ m ih => intro s; rw [Nat.succ_mul, ← add_assoc, hper_g, ih]
      rcases hg_dvd_half with ⟨m, hm⟩
      have hhalf_eq : (wList (j + 1)).take (q / 2) = (wList (j + 1)).drop (q / 2) := by
        have hlen : (wList (j + 1)).length = q := wList_length (j + 1)
        have h2q : 2 * (q / 2) = q := Q_succ_div_two_mul_two j
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro s hs1 hs2
          have hs_lt : s < q / 2 := by simp [hlen] at hs1; omega
          have h1 : ((wList (j + 1)).take (q / 2))[s] = (wList (j + 1)).getD (s % q) 0 := by
            rw [List.getElem_take, Nat.mod_eq_of_lt (by omega : s < q),
              List.getD_eq_getElem _ _ (by omega)]
          have h2 : ((wList (j + 1)).drop (q / 2))[s] = (wList (j + 1)).getD ((s + q / 2) % q) 0 := by
            rw [List.getElem_drop, ← List.getD_eq_getElem (wList (j + 1)) 0 (by omega),
              add_comm (q / 2) s, Nat.mod_eq_of_lt (by omega : s + q / 2 < q)]
          rw [h1, h2, hm, mul_comm g m, hper_g_mul]
      have hsplit : wList (j + 1) = (wList (j + 1)).take (q / 2) ++ (wList (j + 1)).drop (q / 2) :=
        (List.take_append_drop (q / 2) (wList (j + 1))).symm
      have hcnt : (wList (j + 1)).count 1 = 2 * ((wList (j + 1)).take (q / 2)).count 1 := by
        conv_lhs => rw [hsplit, List.count_append, ← hhalf_eq]
        omega
      have hodd := wList_count_one_odd (j + 1)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsym i₁ i₂ hi₁ hi₂ hlt h
    · exact hsym i₂ i₁ hi₂ hi₁ hgt (fun s hs => (h s hs).symm)

/-- Helper: reduce a tracking bound on tauList j to finding a shift (a, b). -/
lemma tracking_of_shift (j t tauVal : ℕ) (a b : ℤ) (ha0 : 0 ≤ a) (haM : a ≤ (M j : ℤ))
    (hmod : (tauVal : ℤ) ≡ (t : ℤ) + a * (eParam j : ℤ) + b * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)])
    (hx : dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) (((a : ℝ) / (M j : ℝ)) : T1) ≤
      4 / (M j : ℝ))
    (hy : dist ((((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ))) : ℝ) : T1) (((b : ℝ) / (M j : ℝ)) : T1) ≤ 6 / (M j : ℝ)) :
    dist ((TMap (j + 2))^[t] (0, 0)) ((TMap (j + 1))^[tauVal] (0, 0)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
  rw [TMap_iter_zero (j + 2) t, TMap_iter_zero (j + 1) tauVal]
  -- Rewrite HMap (j + 2) in terms of HMap (j + 1) + psi (Q (j + 1) * x)
  have hH2 : HMap (j + 2) (((t * αSeq (j + 2) : ℝ) : T1), ((t * βSeq (j + 2) : ℝ) : T1)) =
      HMap (j + 1) (((t * αSeq (j + 2) : ℝ) : T1),
        ((t * βSeq (j + 2) + psi ((t : ℝ) / (M (j + 1) : ℝ)) : ℝ) : T1)) := by
    simp only [HMap, ΦT1, liftT1_coe]
    refine Prod.ext rfl ?_
    dsimp only
    rw [← coe_T1_add, ← coe_T1_add]
    congr 1
    rw [ΦFn, Finset.sum_range_succ, ← ΦFn]
    have hpsi : psi ((Q (j + 1) : ℝ) * ((t : ℝ) * αSeq (j + 2))) = psi ((t : ℝ) / (M (j + 1) : ℝ)) := by
      rw [αSeq, Finset.sum_range_succ, ← αSeq]
      rcases Q_mul_αSeq_is_nat (j + 1) with ⟨z, hz⟩
      have hQ0 : (Q (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos (j + 1)).ne'
      have hterm : (Q (j + 1) : ℝ) * ((t : ℝ) * αTerm (j + 1)) = (t : ℝ) / (M (j + 1) : ℝ) := by
        unfold αTerm; field_simp
      rw [mul_add, mul_add, show (Q (j + 1) : ℝ) * ((t : ℝ) * αSeq (j + 1)) = (t : ℝ) * ((Q (j + 1) : ℝ) * αSeq (j + 1)) by ring,
        hz, hterm, add_comm]
      have hnat : (t : ℝ) * (z : ℝ) = ((t * z : ℕ) : ℝ) := by push_cast; ring
      rw [hnat, psi_add_nat]
    rw [hpsi]; ring
  rw [hH2]
  -- Express tauVal * αSeq (j + 1) and tauVal * βSeq (j + 1) in T1 via hmod
  rcases Int.ModEq.dvd hmod.symm with ⟨q, hq⟩
  have htau_eq : (tauVal : ℝ) = (t : ℝ) + (a : ℝ) * (eParam j : ℝ) + (b : ℝ) * (dParam j : ℝ) +
      (q : ℝ) * (Q (j + 1) : ℝ) := by
    have h1 : (tauVal : ℤ) = (t : ℤ) + a * (eParam j : ℤ) + b * (dParam j : ℤ) + (Q (j + 1) : ℤ) * q := by
      linarith
    exact_mod_cast (by linarith : (tauVal : ℤ) = (t : ℤ) + a * (eParam j : ℤ) + b * (dParam j : ℤ) + q * (Q (j + 1) : ℤ))
  have hT1_zmul : ∀ (z : ℤ) (u : ℝ), (((z : ℝ) * u : ℝ) : T1) = z • (u : T1) := fun z u => by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℤ) : ℝ) * u = ((n : ℤ) : ℝ) * u + u by push_cast; ring, coe_T1_add, ih,
        add_zsmul, one_zsmul]
    | pred n ih =>
      rw [show ((-n - 1 : ℤ) : ℝ) * u = ((-n : ℤ) : ℝ) * u - u by push_cast; ring, coe_T1_sub, ih,
        sub_zsmul, one_zsmul]
      abel
  have htau_x : (((tauVal : ℝ) * αSeq (j + 1) : ℝ) : T1) =
      (((t : ℝ) * αSeq (j + 1) + (a : ℝ) / (M j : ℝ) : ℝ) : T1) := by
    rw [htau_eq]
    have hexp : ((t : ℝ) + (a : ℝ) * (eParam j : ℝ) + (b : ℝ) * (dParam j : ℝ) +
        (q : ℝ) * (Q (j + 1) : ℝ)) * αSeq (j + 1) =
        (t : ℝ) * αSeq (j + 1) + (a : ℝ) * ((eParam j : ℝ) * αSeq (j + 1)) +
        (b : ℝ) * ((dParam j : ℝ) * αSeq (j + 1)) + (q : ℝ) * ((Q (j + 1) : ℝ) * αSeq (j + 1)) := by ring
    rw [hexp, coe_T1_add, coe_T1_add, coe_T1_add, hT1_zmul, hT1_zmul, hT1_zmul,
      coe_T1_eParam_mul_αSeq, coe_T1_dParam_mul_αSeq, coe_T1_Q_mul_αSeq,
      smul_zero, smul_zero, add_zero, add_zero, coe_T1_add]
    congr 1
    rw [← hT1_zmul]; congr 1; ring
  have htau_y : (((tauVal : ℝ) * βSeq (j + 1) : ℝ) : T1) =
      (((t : ℝ) * βSeq (j + 1) + (a : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (b : ℝ) / (M j : ℝ) : ℝ) : T1) := by
    rw [htau_eq]
    have hexp : ((t : ℝ) + (a : ℝ) * (eParam j : ℝ) + (b : ℝ) * (dParam j : ℝ) +
        (q : ℝ) * (Q (j + 1) : ℝ)) * βSeq (j + 1) =
        (t : ℝ) * βSeq (j + 1) + (a : ℝ) * ((eParam j : ℝ) * βSeq (j + 1)) +
        (b : ℝ) * ((dParam j : ℝ) * βSeq (j + 1)) + (q : ℝ) * ((Q (j + 1) : ℝ) * βSeq (j + 1)) := by ring
    rw [hexp, coe_T1_add, coe_T1_add, coe_T1_add, hT1_zmul, hT1_zmul, hT1_zmul,
      coe_T1_eParam_mul_βSeq, coe_T1_dParam_mul_βSeq, coe_T1_Q_mul_βSeq,
      smul_zero, add_zero, coe_T1_add, coe_T1_add]
    congr 1
    · congr 1; rw [← hT1_zmul]; congr 1; ring
    · rw [← hT1_zmul]; congr 1; ring
  rw [htau_x, htau_y]
  refine (HMap_lip_T1 (j + 1) _ _ _ _).trans ?_
  have hα_step : (t : ℝ) * αSeq (j + 2) = (t : ℝ) * αSeq (j + 1) +
      (t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
    rw [αSeq, Finset.sum_range_succ, ← αSeq, mul_add]; unfold αTerm; ring
  have hβ_step : (t : ℝ) * βSeq (j + 2) = (t : ℝ) * βSeq (j + 1) +
      (t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
    rw [βSeq, Finset.sum_range_succ, ← βSeq, mul_add]; unfold βTerm; ring
  have hdx : dist (((t : ℝ) * αSeq (j + 2) : ℝ) : T1)
      (((t : ℝ) * αSeq (j + 1) + (a : ℝ) / (M j : ℝ) : ℝ) : T1) ≤ 4 / (M j : ℝ) := by
    rw [hα_step, coe_T1_add, coe_T1_add, dist_add_left]
    exact hx
  have hdy : dist (((t : ℝ) * βSeq (j + 2) + psi ((t : ℝ) / (M (j + 1) : ℝ)) : ℝ) : T1)
      (((t : ℝ) * βSeq (j + 1) + (a : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (b : ℝ) / (M j : ℝ) : ℝ) : T1) ≤
      7 / (M j : ℝ) := by
    rw [hβ_step, add_assoc ((t : ℝ) * βSeq (j + 1)), add_assoc ((t : ℝ) * βSeq (j + 1)),
      coe_T1_add ((t : ℝ) * βSeq (j + 1)) _, coe_T1_add ((t : ℝ) * βSeq (j + 1)) _, dist_add_left]
    have ha_small : dist (((a : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (b : ℝ) / (M j : ℝ) : ℝ) : T1)
        (((b : ℝ) / (M j : ℝ) : ℝ) : T1) ≤ 1 / (M j : ℝ) := by
      refine (dist_coe_T1_le_abs _ _).trans ?_
      rw [add_sub_cancel_right]
      have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
      have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
      have haM' : (a : ℝ) ≤ M j := Int.cast_le.mpr haM
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hMpos]
      nlinarith
    calc dist _ (((a : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (b : ℝ) / (M j : ℝ) : ℝ) : T1)
        ≤ dist _ (((b : ℝ) / (M j : ℝ) : ℝ) : T1) +
            dist (((b : ℝ) / (M j : ℝ) : ℝ) : T1)
              (((a : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (b : ℝ) / (M j : ℝ) : ℝ) : T1) :=
          dist_triangle _ _ _
      _ ≤ 6 / (M j : ℝ) + 1 / (M j : ℝ) := by rw [dist_comm (((b : ℝ) / (M j : ℝ) : ℝ) : T1)]; exact add_le_add hy ha_small
      _ = 7 / (M j : ℝ) := by ring
  have hΛ : Λ (j + 1) ≤ 2 * (Q j : ℝ) := Λ_succ_le j
  have hM : (M j : ℝ) = (2 : ℝ) ^ (j + 12) * (Q j : ℝ) ^ 3 := by exact_mod_cast M_eq j
  have hQ1 : (1 : ℝ) ≤ Q j := Nat.one_le_cast.mpr (Q_pos j)
  have hQpos : (0 : ℝ) < Q j := by linarith
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hfinal : 7 / (M j : ℝ) + 2 * (Q j : ℝ) * (4 / (M j : ℝ)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
    rw [show 7 / (M j : ℝ) + 2 * (Q j : ℝ) * (4 / (M j : ℝ)) = (7 + 8 * (Q j : ℝ)) / (M j : ℝ) by ring,
      hM, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (j + 12) = 64 * (2 : ℝ) ^ (j + 6) := by
      rw [show j + 12 = (j + 6) + 6 by omega, pow_add]; norm_num; ring
    rw [hpow]
    have hQ3 : (Q j : ℝ) ≤ (Q j : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (Q j : ℝ) ^ 2 := one_le_pow₀ hQ1
      calc (Q j : ℝ) = (Q j : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Q j : ℝ) * (Q j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hQpos.le
        _ = (Q j : ℝ) ^ 3 := by ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 6) := by positivity
    calc (7 + 8 * (Q j : ℝ)) * (2 : ℝ) ^ (j + 6)
        ≤ (64 * (Q j : ℝ) ^ 3) * (2 : ℝ) ^ (j + 6) :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = 1 * (64 * (2 : ℝ) ^ (j + 6) * (Q j : ℝ) ^ 3) := by ring
  apply max_le
  · calc dist _ _ ≤ 4 / (M j : ℝ) := hdx
      _ ≤ 7 / (M j : ℝ) + 2 * (Q j : ℝ) * (4 / (M j : ℝ)) := by
          have : 0 ≤ 2 * (Q j : ℝ) * (4 / (M j : ℝ)) := by positivity
          have : 4 / (M j : ℝ) ≤ 7 / (M j : ℝ) := by gcongr; norm_num
          linarith
      _ ≤ (1 / 2 : ℝ) ^ (j + 6) := hfinal
  · calc dist _ _ + Λ (j + 1) * dist _ _
        ≤ 7 / (M j : ℝ) + (2 * (Q j : ℝ)) * (4 / (M j : ℝ)) :=
          add_le_add hdy (mul_le_mul hΛ hdx dist_nonneg (by positivity))
      _ ≤ (1 / 2 : ℝ) ^ (j + 6) := hfinal

lemma abs_sub_le_of_nonneg_le {u v B : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huB : u ≤ B) (hvB : v ≤ B) :
    |u - v| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩

lemma div_mul_le_one_div {x B m : ℝ} (hB : 0 < B) (hm : 0 < m) (hx : x ≤ B) :
    x / (m * B) ≤ 1 / m := by
  rw [div_le_div_iff₀ (mul_pos hm hB) hm, one_mul, mul_comm m B]
  exact mul_le_mul_of_nonneg_right hx hm.le

lemma div_mul_le_two_div {x B m : ℝ} (hB : 0 < B) (hm : 0 < m) (hx : x ≤ 2 * B) :
    x / (m * B) ≤ 2 / m := by
  rw [div_le_div_iff₀ (mul_pos hm hB) hm]
  calc x * m ≤ (2 * B) * m := mul_le_mul_of_nonneg_right hx hm.le
    _ = 2 * (m * B) := by ring

/-- Tracking inside blockB or blockBp: finds b2 in [0, mParam j] matching psi(i / M(j+1)). -/
lemma blockB_track (j i : ℕ) (isBp : Bool)
    (hi : i < (if isBp then blockBp j (List.range (Q (j + 1))) else blockB j (List.range (Q (j + 1)))).length) :
    ∃ b₂ : ℕ, b₂ ≤ mParam j ∧
      (((if isBp then blockBp j (List.range (Q (j + 1)))
          else blockB j (List.range (Q (j + 1)))).getD i 0 : ℕ) : ℤ) ≡
        (i : ℤ) + (b₂ : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] ∧
      |psi ((i : ℝ) / (M (j + 1) : ℝ)) - (b₂ : ℝ) / (M j : ℝ)| ≤ 3 / (M j : ℝ) := by
  set base := List.range (Q (j + 1))
  have hbase : base.length = Q (j + 1) := List.length_range
  have hUlen : (blockU j base).length = LParam j - dParam j := blockU_length j hbase
  have hDlen : (blockD j base).length = LParam j + dParam j := blockD_length j hbase
  have hr : 1 ≤ rParam j := by have := rParam_ge j; omega
  have hm : 1 ≤ mParam j := by have := mParam_ge j; omega
  have hQpos : 0 < Q (j + 1) := Q_pos (j + 1)
  have hd_lt : dParam j < Q (j + 1) := dParam_lt_Q_succ j
  have hQ_le_L : Q (j + 1) ≤ LParam j := by
    rw [← rParam_mul_Q_succ j]; exact Nat.le_mul_of_pos_left _ hr
  have hd_lt_L : dParam j < LParam j := lt_of_lt_of_le hd_lt hQ_le_L
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hLpos : (0 : ℝ) < LParam j := Nat.cast_pos.mpr (by have := LParam_ge j; omega)
  have hML : (M (j + 1) : ℝ) = (M j : ℝ) * (LParam j : ℝ) := by exact_mod_cast (M_mul_LParam j).symm
  have h2m : (2 : ℝ) * (mParam j : ℝ) = (M j : ℝ) := by exact_mod_cast two_mul_mParam j
  have hQ_dvd_L : (Q (j + 1) : ℤ) ∣ (LParam j : ℤ) := by
    refine ⟨(rParam j : ℤ), ?_⟩
    have := rParam_mul_Q_succ j
    exact_mod_cast (by rw [mul_comm]; exact this.symm)
  -- Split between the U-half (first mParam j copies of blockU) and the D-half
  by_cases hUhalf : i < mParam j * (LParam j - dParam j)
  · have hgetU : (if isBp then blockBp j base else blockB j base).getD i 0 =
        (rep (mParam j) (blockU j base)).getD i 0 := by
      cases isBp
      · simp only [Bool.false_eq_true, ↓reduceIte, blockB]
        exact getD_append_left _ _ _ (by rw [rep_length, hUlen]; exact hUhalf)
      · simp only [↓reduceIte, blockBp, List.append_assoc]
        exact getD_append_left _ _ _ (by rw [rep_length, hUlen]; exact hUhalf)
    rw [hgetU, getD_rep (mParam j) (blockU j base) 0 (by rw [hUlen]; exact hUhalf)]
    rw [hUlen]
    set q := i / (LParam j - dParam j)
    set rem := i % (LParam j - dParam j)
    have hq_lt : q < mParam j := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hUhalf)
    have hrem_lt : rem < LParam j - dParam j := Nat.mod_lt i (by omega)
    have hi_eq : i = q * (LParam j - dParam j) + rem := by
      have := Nat.div_add_mod i (LParam j - dParam j)
      rw [mul_comm] at this; exact this.symm
    have hrem_mod : (rem : ℤ) ≡ (i : ℤ) + (q : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
      have h1 : (i : ℤ) + (q : ℤ) * (dParam j : ℤ) - (rem : ℤ) = (q : ℤ) * (LParam j : ℤ) := by
        have hi' : (i : ℤ) = (q : ℤ) * ((LParam j : ℤ) - (dParam j : ℤ)) + (rem : ℤ) := by
          have : dParam j ≤ LParam j := hd_lt_L.le
          zify [this] at hi_eq; linarith
        linarith
      exact (Int.modEq_iff_dvd.mpr (by rw [h1]; exact dvd_mul_of_dvd_right hQ_dvd_L _))
    have hpsi_q : |psi ((i : ℝ) / (M (j + 1) : ℝ)) - (q : ℝ) / (M j : ℝ)| ≤ 1 / (M j : ℝ) := by
      have hq_half : (q : ℝ) / (M j : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hMpos (by norm_num)]
        have : (q : ℝ) ≤ mParam j := by exact_mod_cast hq_lt.le
        linarith
      have hpsi_eq : psi ((q : ℝ) / (M j : ℝ)) = (q : ℝ) / (M j : ℝ) :=
        psi_of_nonneg_of_le_half (by positivity) hq_half
      rw [← hpsi_eq]
      refine (psi_lip _ _).trans ?_
      have hi_real : (i : ℝ) = (q : ℝ) * (LParam j : ℝ) - (q : ℝ) * (dParam j : ℝ) + (rem : ℝ) := by
        have : dParam j ≤ LParam j := hd_lt_L.le
        have h' : (i : ℤ) = (q : ℤ) * ((LParam j : ℤ) - (dParam j : ℤ)) + (rem : ℤ) := by
          zify [this] at hi_eq; linarith
        have h'' : (i : ℝ) = (q : ℝ) * ((LParam j : ℝ) - (dParam j : ℝ)) + (rem : ℝ) := by
          exact_mod_cast h'
        linarith
      rw [hML, hi_real]
      have hsub : ((q : ℝ) * (LParam j : ℝ) - (q : ℝ) * (dParam j : ℝ) + (rem : ℝ)) /
          ((M j : ℝ) * (LParam j : ℝ)) - (q : ℝ) / (M j : ℝ) =
          ((rem : ℝ) - (q : ℝ) * (dParam j : ℝ)) / ((M j : ℝ) * (LParam j : ℝ)) := by
        field_simp; ring
      rw [hsub, abs_div, abs_of_pos (mul_pos hMpos hLpos)]
      have hqd : (q : ℝ) * (dParam j : ℝ) ≤ (LParam j : ℝ) := by
        have h1 : q * dParam j ≤ Q (j + 1) := by
          rw [← M_mul_dParam j]
          have : q ≤ M j := by have := two_mul_mParam j; omega
          exact Nat.mul_le_mul_right _ this
        exact_mod_cast le_trans h1 hQ_le_L
      have hrem_r : (rem : ℝ) ≤ (LParam j : ℝ) := by exact_mod_cast (by omega : rem ≤ LParam j)
      have habs : |(rem : ℝ) - (q : ℝ) * (dParam j : ℝ)| ≤ (LParam j : ℝ) :=
        abs_sub_le_of_nonneg_le (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hrem_r hqd
      exact div_mul_le_one_div hLpos hMpos habs
    -- Now split blockU = rep (rParam j - 1) base ++ blockA j base
    by_cases hrem : rem < (rParam j - 1) * Q (j + 1)
    · refine ⟨q, hq_lt.le, ?_, hpsi_q.trans (by gcongr; norm_num)⟩
      unfold blockU
      rw [getD_append_left _ _ _ (by rw [rep_length, hbase]; exact hrem),
        getD_rep (rParam j - 1) base 0 (by rw [hbase]; exact hrem),
        hbase, getD_range (Nat.mod_lt rem hQpos)]
      exact (Int.modEq_iff_dvd.mpr ⟨(rem / Q (j + 1) : ℤ), by
        have := Nat.div_add_mod rem (Q (j + 1)); zify at this ⊢; linarith⟩).trans hrem_mod
    · refine ⟨q + 1, hq_lt, ?_, ?_⟩
      · unfold blockU blockA
        have hge : (rParam j - 1) * Q (j + 1) ≤ rem := Nat.le_of_not_lt hrem
        rw [getD_append_right _ _ _ (by rw [rep_length, hbase]; exact hge), rep_length, hbase,
          getD_drop]
        have hidx_lt : dParam j + (rem - (rParam j - 1) * Q (j + 1)) < Q (j + 1) := by
          have hmul : (rParam j - 1) * Q (j + 1) + Q (j + 1) = LParam j := by
            rw [sub_one_mul_add hr, rParam_mul_Q_succ j]
          omega
        rw [getD_range hidx_lt]
        have h1 : ((dParam j + (rem - (rParam j - 1) * Q (j + 1)) : ℕ) : ℤ) ≡
            (rem : ℤ) + (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
          refine Int.modEq_iff_dvd.mpr ⟨(rParam j - 1 : ℕ), ?_⟩
          zify [hge]; ring
        refine h1.trans ?_
        have h2 := hrem_mod.add_right (dParam j : ℤ)
        have h3 : (i : ℤ) + (q : ℤ) * (dParam j : ℤ) + (dParam j : ℤ) =
            (i : ℤ) + ((q + 1 : ℕ) : ℤ) * (dParam j : ℤ) := by push_cast; ring
        rw [h3] at h2
        exact h2
      · have hstep : |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((q + 1 : ℕ) : ℝ) / (M j : ℝ)| ≤
            |psi ((i : ℝ) / (M (j + 1) : ℝ)) - (q : ℝ) / (M j : ℝ)| + 1 / (M j : ℝ) := by
          have h1 : psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((q + 1 : ℕ) : ℝ) / (M j : ℝ) =
              (psi ((i : ℝ) / (M (j + 1) : ℝ)) - (q : ℝ) / (M j : ℝ)) - 1 / (M j : ℝ) := by
            push_cast; ring
          rw [h1]
          calc |(psi ((i : ℝ) / (M (j + 1) : ℝ)) - (q : ℝ) / (M j : ℝ)) - 1 / (M j : ℝ)|
              ≤ |psi ((i : ℝ) / (M (j + 1) : ℝ)) - (q : ℝ) / (M j : ℝ)| + |1 / (M j : ℝ)| := abs_sub _ _
            _ = _ := by rw [abs_of_pos (div_pos one_pos hMpos)]
        calc |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((q + 1 : ℕ) : ℝ) / (M j : ℝ)|
            ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) := by linarith
          _ = 2 / (M j : ℝ) := by ring
          _ ≤ 3 / (M j : ℝ) := by gcongr; norm_num
  · -- D-half: i >= mParam j * (LParam j - dParam j)
    have hi_ge : mParam j * (LParam j - dParam j) ≤ i := Nat.le_of_not_lt hUhalf
    set i' := i - mParam j * (LParam j - dParam j)
    have hi'_lt : i' < mParam j * (LParam j + dParam j) := by
      cases isBp
      · simp only [Bool.false_eq_true, ↓reduceIte, blockB_length j hbase] at hi
        have hB := blockB_length j hbase
        simp only [blockB, List.length_append, rep_length, hUlen, hDlen] at hB
        omega
      · simp only [↓reduceIte, blockBp_length j hbase] at hi
        have hB := blockB_length j hbase
        simp only [blockB, List.length_append, rep_length, hUlen, hDlen] at hB
        omega
    set q := i' / (LParam j + dParam j)
    set rem := i' % (LParam j + dParam j)
    have hq_lt : q < mParam j := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi'_lt)
    have hrem_lt : rem < LParam j + dParam j := Nat.mod_lt i' (by omega)
    have hi'_eq : i' = q * (LParam j + dParam j) + rem := by
      have := Nat.div_add_mod i' (LParam j + dParam j)
      rw [mul_comm] at this; exact this.symm
    have hrem_mod : (rem : ℤ) ≡ (i : ℤ) + ((mParam j - q : ℕ) : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
      have h1 : (i : ℤ) + ((mParam j - q : ℕ) : ℤ) * (dParam j : ℤ) - (rem : ℤ) =
          ((mParam j + q : ℕ) : ℤ) * (LParam j : ℤ) := by
        have hdL : dParam j ≤ LParam j := hd_lt_L.le
        have hqm : q ≤ mParam j := hq_lt.le
        have hi_z : (i : ℤ) = (mParam j : ℤ) * ((LParam j : ℤ) - (dParam j : ℤ)) +
            (q : ℤ) * ((LParam j : ℤ) + (dParam j : ℤ)) + (rem : ℤ) := by
          have : i = mParam j * (LParam j - dParam j) + (q * (LParam j + dParam j) + rem) := by omega
          zify [hdL] at this; linarith
        zify [hqm]; linarith
      exact Int.modEq_iff_dvd.mpr (by rw [h1]; exact dvd_mul_of_dvd_right hQ_dvd_L _)
    have hpsi_q : |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q : ℕ) : ℝ) / (M j : ℝ)| ≤
        2 / (M j : ℝ) := by
      have hhalf_le : 1 / 2 ≤ ((mParam j + q : ℕ) : ℝ) / (M j : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hMpos]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
      have hle_one : ((mParam j + q : ℕ) : ℝ) / (M j : ℝ) ≤ 1 := by
        rw [div_le_one hMpos]
        have : mParam j + q ≤ M j := by have := two_mul_mParam j; omega
        exact_mod_cast this
      have hpsi_eq : psi (((mParam j + q : ℕ) : ℝ) / (M j : ℝ)) = ((mParam j - q : ℕ) : ℝ) / (M j : ℝ) := by
        rw [psi_of_half_le_of_le_one hhalf_le hle_one]
        have hqm : q ≤ mParam j := hq_lt.le
        have hsub : (1 : ℝ) - ((mParam j + q : ℕ) : ℝ) / (M j : ℝ) =
            ((M j : ℝ) - ((mParam j : ℝ) + (q : ℝ))) / (M j : ℝ) := by
          push_cast; field_simp
        rw [hsub]
        have hnum : (M j : ℝ) - ((mParam j : ℝ) + (q : ℝ)) = ((mParam j - q : ℕ) : ℝ) := by
          rw [Nat.cast_sub hqm]; linarith
        rw [hnum]
      rw [← hpsi_eq]
      refine (psi_lip _ _).trans ?_
      have hdL : dParam j ≤ LParam j := hd_lt_L.le
      have hi_real : (i : ℝ) = ((mParam j + q : ℕ) : ℝ) * (LParam j : ℝ) +
          ((q : ℝ) - (mParam j : ℝ)) * (dParam j : ℝ) + (rem : ℝ) := by
        have : i = mParam j * (LParam j - dParam j) + (q * (LParam j + dParam j) + rem) := by omega
        have hz : (i : ℤ) = (mParam j : ℤ) * ((LParam j : ℤ) - (dParam j : ℤ)) +
            (q : ℤ) * ((LParam j : ℤ) + (dParam j : ℤ)) + (rem : ℤ) := by
          zify [hdL] at this; linarith
        have hr' : (i : ℝ) = (mParam j : ℝ) * ((LParam j : ℝ) - (dParam j : ℝ)) +
            (q : ℝ) * ((LParam j : ℝ) + (dParam j : ℝ)) + (rem : ℝ) := by exact_mod_cast hz
        push_cast; linarith
      rw [hML, hi_real]
      have hsub : (((mParam j + q : ℕ) : ℝ) * (LParam j : ℝ) +
          ((q : ℝ) - (mParam j : ℝ)) * (dParam j : ℝ) + (rem : ℝ)) / ((M j : ℝ) * (LParam j : ℝ)) -
          ((mParam j + q : ℕ) : ℝ) / (M j : ℝ) =
          (((q : ℝ) - (mParam j : ℝ)) * (dParam j : ℝ) + (rem : ℝ)) / ((M j : ℝ) * (LParam j : ℝ)) := by
        field_simp; ring
      rw [hsub, abs_div, abs_of_pos (mul_pos hMpos hLpos)]
      have hmd : (mParam j : ℝ) * (dParam j : ℝ) ≤ (LParam j : ℝ) := by
        have h1 : mParam j * dParam j ≤ Q (j + 1) := by
          rw [← M_mul_dParam j]
          exact Nat.mul_le_mul_right _ (by have := two_mul_mParam j; omega)
        exact_mod_cast le_trans h1 hQ_le_L
      have hrem_r : (rem : ℝ) ≤ 2 * (LParam j : ℝ) := by
        exact_mod_cast (by omega : rem ≤ 2 * LParam j)
      have habs : |((q : ℝ) - (mParam j : ℝ)) * (dParam j : ℝ) + (rem : ℝ)| ≤ 2 * (LParam j : ℝ) := by
        have hqm_r : (q : ℝ) ≤ mParam j := by exact_mod_cast hq_lt.le
        have hqd_nonneg : 0 ≤ (q : ℝ) * (dParam j : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrem_nonneg : 0 ≤ (rem : ℝ) := Nat.cast_nonneg _
        have h1 : (q : ℝ) * (dParam j : ℝ) ≤ (mParam j : ℝ) * (dParam j : ℝ) :=
          mul_le_mul_of_nonneg_right hqm_r (Nat.cast_nonneg _)
        rw [sub_mul, abs_le]
        constructor <;> linarith
      exact div_mul_le_two_div hLpos hMpos habs
    -- Now determine the exact element at i in the D-half (either rep rParam base ++ S, or in Bp last step rep (rParam - 1) base ++ S)
    have hD_get : (if isBp then blockBp j base else blockB j base).getD i 0 =
        if isBp ∧ q = mParam j - 1 then
          (rep (rParam j - 1) base ++ blockS j base).getD rem 0
        else
          (blockD j base).getD rem 0 := by
      cases isBp
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, blockB]
        rw [getD_append_right _ _ _ (by rw [rep_length, hUlen]; exact hi_ge), rep_length, hUlen,
          getD_rep (mParam j) (blockD j base) 0 (by rw [hDlen]; exact hi'_lt),
          hDlen]
      · simp only [true_and, ↓reduceIte, blockBp, List.append_assoc]
        rw [getD_append_right _ _ _ (by rw [rep_length, hUlen]; exact hi_ge), rep_length, hUlen]
        by_cases hq_last : q = mParam j - 1
        · simp only [hq_last, ↓reduceIte]
          have hge_D : (mParam j - 1) * (LParam j + dParam j) ≤ i' := by
            rw [hi'_eq, hq_last]; omega
          rw [getD_append_right _ _ _ (by rw [rep_length, hDlen]; exact hge_D), rep_length, hDlen]
          congr 1; change i' - (mParam j - 1) * (LParam j + dParam j) = rem
          rw [hi'_eq, hq_last, Nat.add_sub_cancel_left]
        · simp only [hq_last, ↓reduceIte]
          have hlt_D : i' < (mParam j - 1) * (LParam j + dParam j) := by
            have : q < mParam j - 1 := by omega
            have h1 : (q + 1) * (LParam j + dParam j) ≤ (mParam j - 1) * (LParam j + dParam j) :=
              Nat.mul_le_mul_right _ this
            rw [hi'_eq]; rw [Nat.succ_mul] at h1; omega
          rw [getD_append_left _ _ _ (by rw [rep_length, hDlen]; exact hlt_D),
            getD_rep (mParam j - 1) (blockD j base) 0 (by rw [hDlen]; exact hlt_D),
            hDlen]
    rw [hD_get]
    -- Unified split: let rCount be (rParam j - 1) if (isBp ∧ q = mParam j - 1) else rParam j
    set rCount := if isBp ∧ q = mParam j - 1 then rParam j - 1 else rParam j
    have hrCount_eq : (if isBp ∧ q = mParam j - 1 then
          (rep (rParam j - 1) base ++ blockS j base).getD rem 0
        else (blockD j base).getD rem 0) = (rep rCount base ++ blockS j base).getD rem 0 := by
      by_cases hc : isBp ∧ q = mParam j - 1
      · simp [rCount, hc]
      · simp [rCount, hc, blockD]
    rw [hrCount_eq]
    have hrem_bound : rem < rCount * Q (j + 1) + dParam j := by
      dsimp only [rCount]
      by_cases hc : isBp ∧ q = mParam j - 1
      · rw [if_pos hc]
        rcases hc with ⟨rfl, hq_last⟩
        simp only [↓reduceIte, blockBp_length j hbase] at hi
        have hB := blockB_length j hbase
        simp only [blockB, List.length_append, rep_length, hUlen, hDlen] at hB
        have h1 : (rParam j - 1) * Q (j + 1) + Q (j + 1) = LParam j := by
          rw [sub_one_mul_add hr, rParam_mul_Q_succ j]
        have h2 : (mParam j - 1) * (LParam j + dParam j) + (LParam j + dParam j) =
            mParam j * (LParam j + dParam j) := sub_one_mul_add hm
        have h3 : i' = (mParam j - 1) * (LParam j + dParam j) + rem := by rw [hi'_eq, hq_last]
        have h4 : i = mParam j * (LParam j - dParam j) + i' := by omega
        omega
      · rw [if_neg hc, rParam_mul_Q_succ]
        exact hrem_lt
    by_cases hrem_in : rem < rCount * Q (j + 1)
    · refine ⟨mParam j - q, Nat.sub_le _ _, ?_, hpsi_q.trans (by gcongr; norm_num)⟩
      rw [getD_append_left _ _ _ (by rw [rep_length, hbase]; exact hrem_in),
        getD_rep rCount base 0 (by rw [hbase]; exact hrem_in),
        hbase, getD_range (Nat.mod_lt rem hQpos)]
      exact (Int.modEq_iff_dvd.mpr ⟨(rem / Q (j + 1) : ℤ), by
        have := Nat.div_add_mod rem (Q (j + 1)); zify at this ⊢; linarith⟩).trans hrem_mod
    · refine ⟨mParam j - q - 1, (Nat.sub_le _ _).trans (Nat.sub_le _ _), ?_, ?_⟩
      · have hge : rCount * Q (j + 1) ≤ rem := Nat.le_of_not_lt hrem_in
        rw [getD_append_right _ _ _ (by rw [rep_length, hbase]; exact hge), rep_length, hbase]
        unfold blockS
        rw [getD_drop, getD_range (by omega)]
        have h1 : ((Q (j + 1) - dParam j + (rem - rCount * Q (j + 1)) : ℕ) : ℤ) ≡
            (rem : ℤ) - (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
          refine Int.modEq_iff_dvd.mpr ⟨(rCount : ℤ) - 1, ?_⟩
          zify [hd_lt.le, hge]; ring
        refine h1.trans ?_
        have h2 := hrem_mod.sub_right (dParam j : ℤ)
        have h3 : (i : ℤ) + ((mParam j - q : ℕ) : ℤ) * (dParam j : ℤ) - (dParam j : ℤ) =
            (i : ℤ) + ((mParam j - q - 1 : ℕ) : ℤ) * (dParam j : ℤ) := by
          have hmq1 : 1 ≤ mParam j - q := by omega
          zify [hmq1]; ring
        rw [h3] at h2
        exact h2
      · have hmq1 : 1 ≤ mParam j - q := by omega
        have hstep : |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q - 1 : ℕ) : ℝ) / (M j : ℝ)| ≤
            |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q : ℕ) : ℝ) / (M j : ℝ)| + 1 / (M j : ℝ) := by
          have h1 : psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q - 1 : ℕ) : ℝ) / (M j : ℝ) =
              (psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q : ℕ) : ℝ) / (M j : ℝ)) + 1 / (M j : ℝ) := by
            rw [Nat.cast_sub hmq1, Nat.cast_one]; ring
          rw [h1]
          calc |(psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q : ℕ) : ℝ) / (M j : ℝ)) + 1 / (M j : ℝ)|
              ≤ |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q : ℕ) : ℝ) / (M j : ℝ)| + |1 / (M j : ℝ)| :=
                abs_add_le _ _
            _ = _ := by rw [abs_of_pos (div_pos one_pos hMpos)]
        calc |psi ((i : ℝ) / (M (j + 1) : ℝ)) - ((mParam j - q - 1 : ℕ) : ℝ) / (M j : ℝ)|
            ≤ 2 / (M j : ℝ) + 1 / (M j : ℝ) := by linarith
          _ = 3 / (M j : ℝ) := by ring

/-- Auxiliary arithmetic bounds used in tauList_track. -/
lemma M_le_M_succ (j : ℕ) : M j ≤ M (j + 1) := by
  rw [← M_mul_LParam j]
  exact Nat.le_mul_of_pos_right _ (by have := LParam_ge j; omega)

lemma M_mul_Q_succ_le_M_succ (j : ℕ) : M j * Q (j + 1) ≤ M (j + 1) := by
  rw [← M_mul_LParam j, ← rParam_mul_Q_succ j]
  have hr : 1 ≤ rParam j := by have := rParam_ge j; omega
  calc M j * Q (j + 1) = M j * (1 * Q (j + 1)) := by rw [one_mul]
    _ ≤ M j * (rParam j * Q (j + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)

lemma Q_succ_le_M_succ (j : ℕ) : Q (j + 1) ≤ M (j + 1) :=
  le_trans (Nat.le_mul_of_pos_left _ (M_pos j)) (M_mul_Q_succ_le_M_succ j)

lemma dParam_le_M_succ_mul_Q_succ (j : ℕ) : dParam j ≤ M (j + 1) * Q (j + 1) :=
  le_trans (dParam_lt_Q_succ j).le (Nat.le_mul_of_pos_left _ (M_pos (j + 1)))

lemma dParam_le_L_mul_M_mul_Q (j : ℕ) : dParam j ≤ LParam j * M (j + 1) * Q (j + 1) := by
  rw [mul_assoc]
  exact le_trans (dParam_le_M_succ_mul_Q_succ j)
    (Nat.le_mul_of_pos_left _ (by have := LParam_ge j; omega))

lemma eParam_le_dParam_mul_M_succ (j : ℕ) : eParam j ≤ dParam j * M (j + 1) :=
  le_trans (eParam_lt_dParam j).le (Nat.le_mul_of_pos_right _ (M_pos (j + 1)))

lemma Q_succ_dvd_M_succ_int (j : ℕ) : (Q (j + 1) : ℤ) ∣ (M (j + 1) : ℤ) := by
  rw [← M_mul_LParam j, ← rParam_mul_Q_succ j]
  exact ⟨(M j * rParam j : ℤ), by push_cast; ring⟩

lemma div_M_succ_le_div_M (j : ℕ) : (1 : ℝ) / (M (j + 1) : ℝ) ≤ 1 / (M j : ℝ) :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr (M_pos j)) (by exact_mod_cast M_le_M_succ j)

lemma Q_succ_div_M_succ_le_inv_M (j : ℕ) : (Q (j + 1) : ℝ) / (M (j + 1) : ℝ) ≤ 1 / (M j : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (M_pos (j + 1))) (Nat.cast_pos.mpr (M_pos j)), one_mul, mul_comm]
  exact_mod_cast M_mul_Q_succ_le_M_succ j

/-- Case 1 of tauList_track: t lies in the trailing `base` of stepBuild. -/
lemma tauList_track_end (j t : ℕ) (ht : t < Q (j + 2))
    (ht_end : M j * (blockF j (List.range (Q (j + 1)))).length ≤ t) :
    dist ((TMap (j + 2))^[t] (0, 0)) ((TMap (j + 1))^[(tauList j).getD t 0] (0, 0)) ≤
      (1 / 2 : ℝ) ^ (j + 6) := by
  set base := List.range (Q (j + 1))
  have hbase : base.length = Q (j + 1) := List.length_range
  have hlen := stepBuild_length j hbase
  simp only [stepBuild, List.length_append, rep_length, hbase] at hlen
  have hQ12 : Q (j + 1) ≤ Q (j + 2) := Q_mono (Nat.le_succ _)
  have hMF : M j * (blockF j base).length = Q (j + 2) - Q (j + 1) := by omega
  have hlt_base : t - M j * (blockF j base).length < Q (j + 1) := by omega
  have hget : (tauList j).getD t 0 = t - M j * (blockF j base).length := by
    unfold tauList stepBuild
    rw [getD_append_right _ _ _ (by rw [rep_length]; exact ht_end), rep_length]
    exact getD_range hlt_base
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hM1pos : (0 : ℝ) < M (j + 1) := Nat.cast_pos.mpr (M_pos (j + 1))
  have hQ1pos : (0 : ℝ) < Q (j + 1) := Nat.cast_pos.mpr (Q_pos (j + 1))
  have hQ2pos : (0 : ℝ) < Q (j + 2) := Nat.cast_pos.mpr (Q_pos (j + 2))
  have hQ2_eq : (Q (j + 2) : ℝ) = (M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ) := by
    exact_mod_cast Q_succ (j + 1)
  have hsub : (Q (j + 2) : ℝ) - (t : ℝ) ≤ (Q (j + 1) : ℝ) := by
    have : Q (j + 2) - t ≤ Q (j + 1) := by omega
    have h1 : ((Q (j + 2) - t : ℕ) : ℝ) ≤ (Q (j + 1) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub ht.le] at h1; exact h1
  have hsub_nn : 0 ≤ (Q (j + 2) : ℝ) - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht.le)
  refine tracking_of_shift j t ((tauList j).getD t 0) 0 0 le_rfl (by positivity) ?_ ?_ ?_
  · rw [hget, zero_mul, add_zero, zero_mul, add_zero]
    refine Int.modEq_iff_dvd.mpr ⟨((M (j + 1) * M (j + 1) - 1 : ℕ) : ℤ), ?_⟩
    have hM1sq : (M (j + 1) * M (j + 1) - 1) * Q (j + 1) = Q (j + 2) - Q (j + 1) := by
      rw [Q_succ (j + 1), Nat.sub_mul, one_mul]
    zify [ht_end, hQ12] at hMF hM1sq ⊢; linarith
  · rw [Int.cast_zero, zero_div]
    have hzero : (((M (j + 1) : ℝ) : T1)) = ((0 : ℝ) : T1) := by
      have := coe_T1_add_nat 0 (M (j + 1))
      rwa [zero_add] at this
    rw [← hzero]
    refine (dist_coe_T1_le_abs _ _).trans ?_
    have hdiff : (t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (M (j + 1) : ℝ) =
        -((Q (j + 2) : ℝ) - (t : ℝ)) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
      have hMQ : (M (j + 1) : ℝ) * ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) = (Q (j + 2) : ℝ) := by
        rw [hQ2_eq]; ring
      calc (t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (M (j + 1) : ℝ)
          = (t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
              (Q (j + 2) : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
            rw [← hMQ, mul_div_cancel_right₀ _ (mul_pos hM1pos hQ1pos).ne']
        _ = -((Q (j + 2) : ℝ) - (t : ℝ)) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
            rw [← sub_div]; ring
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg hsub_nn, abs_of_pos (mul_pos hM1pos hQ1pos)]
    calc ((Q (j + 2) : ℝ) - (t : ℝ)) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))
        ≤ (Q (j + 1) : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by gcongr
      _ = 1 / (M (j + 1) : ℝ) := by rw [div_mul_cancel_right₀ hQ1pos.ne', one_div]
      _ ≤ 1 / (M j : ℝ) := div_M_succ_le_div_M j
      _ ≤ 4 / (M j : ℝ) := by gcongr; norm_num
  · rw [Int.cast_zero, zero_div]
    have hone : ((1 : ℝ) : T1) = ((0 : ℝ) : T1) := by
      have := coe_T1_add_nat 0 1
      rw [Nat.cast_one, zero_add] at this
      exact this
    rw [← hone]
    refine (dist_coe_T1_le_abs _ _).trans ?_
    have h1 : |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - 1| ≤ 1 / (M j : ℝ) := by
      rw [← hQ2_eq, div_sub_one hQ2pos.ne', ← neg_sub, neg_div,
        abs_neg, abs_of_nonneg (div_nonneg hsub_nn hQ2pos.le)]
      calc ((Q (j + 2) : ℝ) - (t : ℝ)) / (Q (j + 2) : ℝ)
          ≤ (Q (j + 1) : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
            rw [← hQ2_eq]; exact div_le_div_of_nonneg_right hsub hQ2pos.le
        _ = 1 / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ)) := by rw [div_mul_cancel_right₀ hQ1pos.ne', one_div]
        _ ≤ 1 / (M (j + 1) : ℝ) := by
            apply one_div_le_one_div_of_le hM1pos
            have : (1 : ℝ) ≤ M (j + 1) := Nat.one_le_cast.mpr (M_pos (j + 1))
            exact le_mul_of_one_le_left hM1pos.le this
        _ ≤ 1 / (M j : ℝ) := div_M_succ_le_div_M j
    have h2 : psi ((t : ℝ) / (M (j + 1) : ℝ)) ≤ 1 / (M j : ℝ) := by
      have hQ2_div : (Q (j + 2) : ℝ) / (M (j + 1) : ℝ) = ((M (j + 1) * Q (j + 1) : ℕ) : ℝ) := by
        rw [hQ2_eq, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ hM1pos.ne']
      have hpsi_eq : psi ((t : ℝ) / (M (j + 1) : ℝ)) =
          psi (-(((Q (j + 2) : ℝ) - (t : ℝ)) / (M (j + 1) : ℝ))) := by
        have h : (t : ℝ) / (M (j + 1) : ℝ) = -(((Q (j + 2) : ℝ) - (t : ℝ)) / (M (j + 1) : ℝ)) +
            ((M (j + 1) * Q (j + 1) : ℕ) : ℝ) := by rw [← hQ2_div]; ring
        rw [h, psi_add_nat]
      rw [hpsi_eq]
      refine (norm_coe_T1_le_abs _).trans ?_
      rw [abs_neg, abs_of_nonneg (div_nonneg hsub_nn hM1pos.le)]
      exact (div_le_div_of_nonneg_right hsub hM1pos.le).trans (Q_succ_div_M_succ_le_inv_M j)
    have htri : |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) - 1| ≤
        |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - 1| +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) := by
      rw [show (t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) - 1 =
        ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - 1) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (psi_nonneg _)])
    calc |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
          psi ((t : ℝ) / (M (j + 1) : ℝ)) - 1|
        ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) := by linarith
      _ = 2 / (M j : ℝ) := by ring
      _ ≤ 6 / (M j : ℝ) := by gcongr; norm_num

/-- Slow-y bound for t = b1 * F.length + t1 with b1 < M j and t1 < F.length. -/
lemma slow_y_bound (j t b₁ t₁ : ℕ) (hb₁ : b₁ < M j)
    (ht₁ : t₁ < LParam j * M (j + 1) * Q (j + 1) - dParam j)
    (ht_eq : t = b₁ * (LParam j * M (j + 1) * Q (j + 1) - dParam j) + t₁) :
    |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)| ≤
      1 / (M j : ℝ) := by
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  set D : ℝ := (LParam j : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)
  have hden_pos : (0 : ℝ) < D := by
    have := LParam_ge j; have := M_pos (j + 1); have := Q_pos (j + 1); positivity
  have hML : (M (j + 1) : ℝ) = (M j : ℝ) * (LParam j : ℝ) := by exact_mod_cast (M_mul_LParam j).symm
  have hdL := dParam_le_L_mul_M_mul_Q j
  have ht_real : (t : ℝ) = (b₁ : ℝ) * D - (b₁ : ℝ) * (dParam j : ℝ) + (t₁ : ℝ) := by
    have h1 : (t : ℝ) = (b₁ : ℝ) * ((LParam j * M (j + 1) * Q (j + 1) - dParam j : ℕ) : ℝ) + (t₁ : ℝ) := by
      exact_mod_cast ht_eq
    rw [h1, Nat.cast_sub hdL]; push_cast; dsimp only [D]; ring
  have hQ2 : (M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ) = (M j : ℝ) * D := by
    calc (M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)
        = ((M j : ℝ) * (LParam j : ℝ)) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ) := by rw [hML]
      _ = (M j : ℝ) * D := by dsimp only [D]; ring
  rw [ht_real, hQ2]
  have hsub : ((b₁ : ℝ) * D - (b₁ : ℝ) * (dParam j : ℝ) + (t₁ : ℝ)) / ((M j : ℝ) * D) -
      (b₁ : ℝ) / (M j : ℝ) = ((t₁ : ℝ) - (b₁ : ℝ) * (dParam j : ℝ)) / ((M j : ℝ) * D) := by
    rw [show (b₁ : ℝ) / (M j : ℝ) = ((b₁ : ℝ) * D) / ((M j : ℝ) * D) from
      (mul_div_mul_right _ _ hden_pos.ne').symm, ← sub_div]
    ring
  rw [hsub, abs_div, abs_of_pos (mul_pos hMpos hden_pos)]
  have hb₁d : (b₁ : ℝ) * (dParam j : ℝ) ≤ D := by
    have h1 : b₁ * dParam j ≤ Q (j + 1) := by rw [← M_mul_dParam j]; exact Nat.mul_le_mul_right _ hb₁.le
    have h2 : Q (j + 1) ≤ LParam j * M (j + 1) * Q (j + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by have := LParam_ge j; omega) (M_pos (j + 1)))
    dsimp only [D]; exact_mod_cast le_trans h1 h2
  have ht₁_r : (t₁ : ℝ) ≤ D := by
    dsimp only [D]; exact_mod_cast (by omega : t₁ ≤ LParam j * M (j + 1) * Q (j + 1))
  exact div_mul_le_one_div hden_pos hMpos
    (abs_sub_le_of_nonneg_le (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht₁_r hb₁d)

/-- x-bound for t₂ = a * C.length + t₃ with a < M j and t₃ < C.length. -/
lemma mid_x_bound (j t₂ a t₃ : ℕ) (ha : a < M j)
    (ht₃ : t₃ < dParam j * M (j + 1) - eParam j)
    (ht₂_eq : t₂ = a * (dParam j * M (j + 1) - eParam j) + t₃) :
    |(t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (a : ℝ) / (M j : ℝ)| ≤ 1 / (M j : ℝ) := by
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  set D : ℝ := (dParam j : ℝ) * (M (j + 1) : ℝ)
  have hden_pos : (0 : ℝ) < D := by
    have : 0 < dParam j := by unfold dParam; exact Nat.mul_pos (M_pos j) (Q_pos j)
    have := M_pos (j + 1); positivity
  have hMQ : (M (j + 1) : ℝ) * (Q (j + 1) : ℝ) = (M j : ℝ) * D := by
    have h' : (M j : ℝ) * (dParam j : ℝ) = (Q (j + 1) : ℝ) := by exact_mod_cast M_mul_dParam j
    rw [← h']; dsimp only [D]; ring
  have he_le := eParam_le_dParam_mul_M_succ j
  have ht₂_r : (t₂ : ℝ) = (a : ℝ) * D - (a : ℝ) * (eParam j : ℝ) + (t₃ : ℝ) := by
    have h1 : (t₂ : ℝ) = (a : ℝ) * ((dParam j * M (j + 1) - eParam j : ℕ) : ℝ) + (t₃ : ℝ) := by
      exact_mod_cast ht₂_eq
    rw [h1, Nat.cast_sub he_le]; push_cast; dsimp only [D]; ring
  rw [hMQ, ht₂_r]
  have hsub : ((a : ℝ) * D - (a : ℝ) * (eParam j : ℝ) + (t₃ : ℝ)) / ((M j : ℝ) * D) -
      (a : ℝ) / (M j : ℝ) = ((t₃ : ℝ) - (a : ℝ) * (eParam j : ℝ)) / ((M j : ℝ) * D) := by
    rw [show (a : ℝ) / (M j : ℝ) = ((a : ℝ) * D) / ((M j : ℝ) * D) from
      (mul_div_mul_right _ _ hden_pos.ne').symm, ← sub_div]
    ring
  rw [hsub, abs_div, abs_of_pos (mul_pos hMpos hden_pos)]
  have hae : (a : ℝ) * (eParam j : ℝ) ≤ D := by
    have h1 : a * eParam j ≤ dParam j := by unfold dParam eParam; exact Nat.mul_le_mul_right _ ha.le
    dsimp only [D]; exact_mod_cast le_trans h1 (Nat.le_mul_of_pos_right _ (M_pos (j + 1)))
  have ht₃_r : (t₃ : ℝ) ≤ D := by
    dsimp only [D]; exact_mod_cast (by omega : t₃ ≤ dParam j * M (j + 1))
  exact div_mul_le_one_div hden_pos hMpos
    (abs_sub_le_of_nonneg_le (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht₃_r hae)

/-- Case 2a of tauList_track: t₂ lies in the trailing blockS of blockE. -/
lemma tauList_track_S (j t b₁ t₂ : ℕ)
    (ht₂_lt : t₂ < M (j + 1) * Q (j + 1))
    (ht₂_S : M (j + 1) * Q (j + 1) - dParam j ≤ t₂)
    (hb₁_slow_y : |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
      (b₁ : ℝ) / (M j : ℝ)| ≤ 1 / (M j : ℝ))
    (ht_t₂_mod : (t₂ : ℤ) ≡ (t : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)])
    (ht_t₂_x : dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
      (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) ≤ 1 / (M j : ℝ))
    (ht_t₂_psi : |psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))| ≤ 1 / (M j : ℝ)) :
    dist ((TMap (j + 2))^[t] (0, 0))
      ((TMap (j + 1))^[(blockE j (List.range (Q (j + 1)))).getD t₂ 0] (0, 0)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
  set base := List.range (Q (j + 1))
  have hbase : base.length = Q (j + 1) := List.length_range
  have hEplen : (blockEp j base).length = M (j + 1) * Q (j + 1) - dParam j := blockEp_length j hbase
  have hd_lt : dParam j < Q (j + 1) := dParam_lt_Q_succ j
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hM1pos : (0 : ℝ) < M (j + 1) := Nat.cast_pos.mpr (M_pos (j + 1))
  have hQ1pos : (0 : ℝ) < Q (j + 1) := Nat.cast_pos.mpr (Q_pos (j + 1))
  have h1M : (0 : ℝ) < 1 / (M j : ℝ) := div_pos one_pos hMpos
  have hgetS : (blockE j base).getD t₂ 0 = Q (j + 1) - dParam j + (t₂ - (blockEp j base).length) := by
    unfold blockE blockS
    rw [getD_append_right _ _ _ (by rw [hEplen]; exact ht₂_S), getD_drop, hEplen]
    exact getD_range (by omega)
  rw [hgetS]
  have hsub : ((M (j + 1) * Q (j + 1) : ℕ) : ℝ) - (t₂ : ℝ) ≤ (Q (j + 1) : ℝ) := by
    have : M (j + 1) * Q (j + 1) - t₂ ≤ Q (j + 1) := by omega
    have h1 : ((M (j + 1) * Q (j + 1) - t₂ : ℕ) : ℝ) ≤ (Q (j + 1) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub ht₂_lt.le] at h1; exact h1
  have hnn : 0 ≤ ((M (j + 1) * Q (j + 1) : ℕ) : ℝ) - (t₂ : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast ht₂_lt.le)
  refine tracking_of_shift j t _ 0 (b₁ : ℤ) le_rfl (by positivity) ?_ ?_ ?_
  · rw [zero_mul, add_zero]
    have h1 : ((Q (j + 1) - dParam j + (t₂ - (blockEp j base).length) : ℕ) : ℤ) ≡
        (t₂ : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
      have hdMQ := dParam_le_M_succ_mul_Q_succ j
      have hM1 : 1 ≤ M (j + 1) := M_pos (j + 1)
      have ht₂_ge : (blockEp j base).length ≤ t₂ := by rw [hEplen]; exact ht₂_S
      refine Int.modEq_iff_dvd.mpr ⟨((M (j + 1) - 1 : ℕ) : ℤ), ?_⟩
      have hmul : (M (j + 1) - 1) * Q (j + 1) + Q (j + 1) = M (j + 1) * Q (j + 1) := sub_one_mul_add hM1
      zify [hd_lt.le, ht₂_ge, hdMQ] at hEplen hmul ⊢; linarith
    exact h1.trans ht_t₂_mod
  · rw [Int.cast_zero, zero_div]
    refine (dist_triangle _ (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) _).trans ?_
    have ht₂_x : dist (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) ((0 : ℝ) : T1) ≤
        1 / (M j : ℝ) := by
      have hone : ((1 : ℝ) : T1) = ((0 : ℝ) : T1) := by
        have := coe_T1_add_nat 0 1; rw [Nat.cast_one, zero_add] at this; exact this
      rw [← hone]
      refine (dist_coe_T1_le_abs _ _).trans ?_
      rw [div_sub_one (mul_pos hM1pos hQ1pos).ne', ← neg_sub, neg_div,
        abs_neg, abs_of_nonneg (div_nonneg (by rwa [Nat.cast_mul] at hnn) (mul_pos hM1pos hQ1pos).le)]
      calc ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ) - (t₂ : ℝ)) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))
          ≤ (Q (j + 1) : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by
            gcongr; rwa [Nat.cast_mul] at hsub
        _ = 1 / (M (j + 1) : ℝ) := by rw [div_mul_cancel_right₀ hQ1pos.ne', one_div]
        _ ≤ 1 / (M j : ℝ) := div_M_succ_le_div_M j
    calc dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
            (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) +
          dist (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) ((0 : ℝ) : T1)
        ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) := add_le_add ht_t₂_x ht₂_x
      _ = 2 / (M j : ℝ) := by ring
      _ ≤ 4 / (M j : ℝ) := by gcongr; norm_num
  · have ht₂_psi : psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) ≤ 1 / (M j : ℝ) := by
      have h : (t₂ : ℝ) / (M (j + 1) : ℝ) = -((((M (j + 1) * Q (j + 1) : ℕ) : ℝ) - (t₂ : ℝ)) / (M (j + 1) : ℝ)) +
          (Q (j + 1) : ℝ) := by
        rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hM1pos.ne']; ring
      rw [h, psi_add_nat]
      refine (norm_coe_T1_le_abs _).trans ?_
      rw [abs_neg, abs_of_nonneg (div_nonneg hnn hM1pos.le)]
      exact (div_le_div_of_nonneg_right hsub hM1pos.le).trans (Q_succ_div_M_succ_le_inv_M j)
    refine (dist_coe_T1_le_abs _ _).trans ?_
    have hpsi_t : |psi ((t : ℝ) / (M (j + 1) : ℝ))| ≤ 2 / (M j : ℝ) := by
      rw [abs_of_nonneg (psi_nonneg _)]
      have h1 := (abs_le.mp ht_t₂_psi).2
      calc psi ((t : ℝ) / (M (j + 1) : ℝ)) ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) := by linarith
        _ = 2 / (M j : ℝ) := by ring
    have hsplit : (t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) - ((b₁ : ℤ) : ℝ) / (M j : ℝ) =
        ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) := by push_cast; ring
    rw [hsplit]
    have htri := abs_add_le ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ))
      (psi ((t : ℝ) / (M (j + 1) : ℝ)))
    calc |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ) +
          psi ((t : ℝ) / (M (j + 1) : ℝ))|
        ≤ 1 / (M j : ℝ) + 2 / (M j : ℝ) := by linarith
      _ = 3 / (M j : ℝ) := by ring
      _ ≤ 6 / (M j : ℝ) := by gcongr; norm_num

/-- Case 2b-i of tauList_track: t₃ lies in the trailing blockG of blockC. -/
lemma tauList_track_G (j t b₁ t₂ a t₃ : ℕ) (ha_lt : a < M j)
    (ht₃_lt : t₃ < dParam j * M (j + 1) - eParam j)
    (ht₃_G : dParam j * M (j + 1) - Q (j + 1) ≤ t₃)
    (hb₁_slow_y : |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
      (b₁ : ℝ) / (M j : ℝ)| ≤ 1 / (M j : ℝ))
    (ht_x_a : dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
      (((a : ℝ) / (M j : ℝ)) : T1) ≤ 2 / (M j : ℝ))
    (ht₃_mod : (t₃ : ℤ) ≡ (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)])
    (ht_t₂_psi : |psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))| ≤ 1 / (M j : ℝ))
    (ht₂_t₃_psi : |psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ))| ≤ 1 / (M j : ℝ)) :
    dist ((TMap (j + 2))^[t] (0, 0))
      ((TMap (j + 1))^[(blockC j (List.range (Q (j + 1)))).getD t₃ 0] (0, 0)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
  set base := List.range (Q (j + 1))
  have hbase : base.length = Q (j + 1) := List.length_range
  have hBlen : (blockB j base).length = M (j + 1) := blockB_length j hbase
  have hBplen : (blockBp j base).length = M (j + 1) - Q (j + 1) := blockBp_length j hbase
  have hd1 : 1 ≤ dParam j := by unfold dParam; exact Nat.mul_pos (M_pos j) (Q_pos j)
  have hBBp_len : (rep (dParam j - 1) (blockB j base) ++ blockBp j base).length =
      dParam j * M (j + 1) - Q (j + 1) := by
    have hQM := Q_succ_le_M_succ j
    simp only [List.length_append, rep_length, hBlen, hBplen]
    have := sub_one_mul_add (b := M (j + 1)) hd1
    omega
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hM1pos : (0 : ℝ) < M (j + 1) := Nat.cast_pos.mpr (M_pos (j + 1))
  have h1M : (0 : ℝ) < 1 / (M j : ℝ) := div_pos one_pos hMpos
  have hgetG : (blockC j base).getD t₃ 0 = eParam j + (t₃ - (dParam j * M (j + 1) - Q (j + 1))) := by
    unfold blockC blockG
    rw [getD_append_right _ _ _ (by rw [hBBp_len]; exact ht₃_G), getD_drop, hBBp_len]
    exact getD_range (by omega)
  rw [hgetG]
  refine tracking_of_shift j t _ ((a + 1 : ℕ) : ℤ) (b₁ : ℤ) (by positivity) (by exact_mod_cast ha_lt) ?_ ?_ ?_
  · have h1 : ((eParam j + (t₃ - (dParam j * M (j + 1) - Q (j + 1))) : ℕ) : ℤ) ≡
        (t₃ : ℤ) + (eParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
      have hQM : Q (j + 1) ≤ dParam j * M (j + 1) :=
        le_trans (Q_succ_le_M_succ j) (Nat.le_mul_of_pos_left _ hd1)
      have hsub : (t₃ : ℤ) + (eParam j : ℤ) -
          ((eParam j + (t₃ - (dParam j * M (j + 1) - Q (j + 1))) : ℕ) : ℤ) =
          (dParam j : ℤ) * (M (j + 1) : ℤ) - (Q (j + 1) : ℤ) := by
        zify [ht₃_G, hQM]; ring
      refine Int.modEq_iff_dvd.mpr ?_
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_right (Q_succ_dvd_M_succ_int j) _) dvd_rfl
    refine h1.trans ?_
    have h2 := ht₃_mod.add_right (eParam j : ℤ)
    have h3 : (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) + (eParam j : ℤ) =
        (t : ℤ) + ((a + 1 : ℕ) : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) := by push_cast; ring
    rw [h3] at h2; exact h2
  · have hstep : dist (((a : ℝ) / (M j : ℝ)) : T1) ((((a + 1 : ℕ) : ℝ) / (M j : ℝ)) : T1) ≤ 1 / (M j : ℝ) := by
      refine (dist_coe_T1_le_abs _ _).trans ?_
      rw [show (a : ℝ) / (M j : ℝ) - ((a + 1 : ℕ) : ℝ) / (M j : ℝ) = -(1 / (M j : ℝ)) by push_cast; ring,
        abs_neg, abs_of_pos h1M]
    calc dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
          ((((((a + 1 : ℕ) : ℤ) : ℝ)) / (M j : ℝ)) : T1)
        ≤ dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) (((a : ℝ) / (M j : ℝ)) : T1) +
          dist (((a : ℝ) / (M j : ℝ)) : T1) ((((a + 1 : ℕ) : ℝ) / (M j : ℝ)) : T1) := by
            rw [Int.cast_natCast]; exact dist_triangle _ _ _
      _ ≤ 2 / (M j : ℝ) + 1 / (M j : ℝ) := add_le_add ht_x_a hstep
      _ = 3 / (M j : ℝ) := by ring
      _ ≤ 4 / (M j : ℝ) := by gcongr; norm_num
  · have ht₃_psi : psi ((t₃ : ℝ) / (M (j + 1) : ℝ)) ≤ 1 / (M j : ℝ) := by
      have h : (t₃ : ℝ) / (M (j + 1) : ℝ) = -((((dParam j * M (j + 1) : ℕ) : ℝ) - (t₃ : ℝ)) / (M (j + 1) : ℝ)) +
          (dParam j : ℝ) := by
        rw [Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hM1pos.ne']; ring
      rw [h, psi_add_nat]
      refine (norm_coe_T1_le_abs _).trans ?_
      have hle : t₃ ≤ dParam j * M (j + 1) := by omega
      have hnn : 0 ≤ ((dParam j * M (j + 1) : ℕ) : ℝ) - (t₃ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
      have hsub : ((dParam j * M (j + 1) : ℕ) : ℝ) - (t₃ : ℝ) ≤ (Q (j + 1) : ℝ) := by
        have : dParam j * M (j + 1) - t₃ ≤ Q (j + 1) := by omega
        have h1 : ((dParam j * M (j + 1) - t₃ : ℕ) : ℝ) ≤ (Q (j + 1) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hle] at h1; exact h1
      rw [abs_neg, abs_of_nonneg (div_nonneg hnn hM1pos.le)]
      exact (div_le_div_of_nonneg_right hsub hM1pos.le).trans (Q_succ_div_M_succ_le_inv_M j)
    refine (dist_coe_T1_le_abs _ _).trans ?_
    have hpsi_t : |psi ((t : ℝ) / (M (j + 1) : ℝ))| ≤ 3 / (M j : ℝ) := by
      rw [abs_of_nonneg (psi_nonneg _)]
      have h1 := (abs_le.mp ht_t₂_psi).2
      have h2 := (abs_le.mp ht₂_t₃_psi).2
      calc psi ((t : ℝ) / (M (j + 1) : ℝ)) ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) + 1 / (M j : ℝ) := by linarith
        _ = 3 / (M j : ℝ) := by ring
    have hsplit : (t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) - ((b₁ : ℤ) : ℝ) / (M j : ℝ) =
        ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) := by push_cast; ring
    rw [hsplit]
    have htri := abs_add_le ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ))
      (psi ((t : ℝ) / (M (j + 1) : ℝ)))
    calc |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ) +
          psi ((t : ℝ) / (M (j + 1) : ℝ))|
        ≤ 1 / (M j : ℝ) + 3 / (M j : ℝ) := by linarith
      _ = 4 / (M j : ℝ) := by ring
      _ ≤ 6 / (M j : ℝ) := by gcongr; norm_num

/-- Case 2b-ii of tauList_track: t₃ lies in rep (dParam j - 1) B ++ Bp inside blockC. -/
lemma tauList_track_B (j t b₁ t₂ a t₃ : ℕ) (ha_lt : a < M j)
    (ht₃_lt : t₃ < dParam j * M (j + 1) - Q (j + 1))
    (hb₁_slow_y : |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
      (b₁ : ℝ) / (M j : ℝ)| ≤ 1 / (M j : ℝ))
    (ht_x_a : dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
      (((a : ℝ) / (M j : ℝ)) : T1) ≤ 2 / (M j : ℝ))
    (ht₃_mod : (t₃ : ℤ) ≡ (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)])
    (ht_t₂_psi : |psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))| ≤ 1 / (M j : ℝ))
    (ht₂_t₃_psi : |psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ))| ≤ 1 / (M j : ℝ)) :
    dist ((TMap (j + 2))^[t] (0, 0))
      ((TMap (j + 1))^[(blockC j (List.range (Q (j + 1)))).getD t₃ 0] (0, 0)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
  set base := List.range (Q (j + 1))
  have hbase : base.length = Q (j + 1) := List.length_range
  have hBlen : (blockB j base).length = M (j + 1) := blockB_length j hbase
  have hBplen : (blockBp j base).length = M (j + 1) - Q (j + 1) := blockBp_length j hbase
  have hd1 : 1 ≤ dParam j := by unfold dParam; exact Nat.mul_pos (M_pos j) (Q_pos j)
  have hBBp_len : (rep (dParam j - 1) (blockB j base) ++ blockBp j base).length =
      dParam j * M (j + 1) - Q (j + 1) := by
    have hQM := Q_succ_le_M_succ j
    simp only [List.length_append, rep_length, hBlen, hBplen]
    have := sub_one_mul_add (b := M (j + 1)) hd1
    omega
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hM1pos : (0 : ℝ) < M (j + 1) := Nat.cast_pos.mpr (M_pos (j + 1))
  have hgetBBp : (blockC j base).getD t₃ 0 = (rep (dParam j - 1) (blockB j base) ++ blockBp j base).getD t₃ 0 := by
    unfold blockC; exact getD_append_left _ _ _ (by rw [hBBp_len]; exact ht₃_lt)
  rw [hgetBBp]
  set c₂ := t₃ / M (j + 1)
  set t₄ := t₃ % M (j + 1)
  have ht₄_lt : t₄ < M (j + 1) := Nat.mod_lt t₃ (M_pos (j + 1))
  have ht₃_eq : t₃ = c₂ * M (j + 1) + t₄ := by
    have := Nat.div_add_mod t₃ (M (j + 1)); rw [mul_comm] at this; exact this.symm
  have hc₂_lt : c₂ < dParam j :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  let isBp : Bool := decide (c₂ = dParam j - 1)
  have ht₄_len : t₄ < (if isBp then blockBp j base else blockB j base).length := by
    by_cases hc : c₂ = dParam j - 1
    · simp only [isBp, hc, decide_true, ↓reduceIte, hBplen]
      have hmul := sub_one_mul_add (b := M (j + 1)) hd1
      have h3 : t₃ = (dParam j - 1) * M (j + 1) + t₄ := by rw [ht₃_eq, hc]
      omega
    · simp only [isBp, hc, decide_false, Bool.false_eq_true, ↓reduceIte, hBlen]
      exact ht₄_lt
  have hgetB : (rep (dParam j - 1) (blockB j base) ++ blockBp j base).getD t₃ 0 =
      (if isBp then blockBp j base else blockB j base).getD t₄ 0 := by
    by_cases hc : c₂ = dParam j - 1
    · simp only [isBp, hc, decide_true, ↓reduceIte]
      have hge : (dParam j - 1) * M (j + 1) ≤ t₃ := by rw [ht₃_eq, hc]; omega
      rw [getD_append_right _ _ _ (by rw [rep_length, hBlen]; exact hge), rep_length, hBlen]
      congr 1; rw [ht₃_eq, hc, Nat.add_sub_cancel_left]
    · simp only [isBp, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt : t₃ < (dParam j - 1) * M (j + 1) := by
        have h1 : c₂ + 1 ≤ dParam j - 1 := by omega
        have h2 : (c₂ + 1) * M (j + 1) ≤ (dParam j - 1) * M (j + 1) := Nat.mul_le_mul_right _ h1
        rw [ht₃_eq]; rw [Nat.succ_mul] at h2; omega
      rw [getD_append_left _ _ _ (by rw [rep_length, hBlen]; exact hlt),
        getD_rep (dParam j - 1) (blockB j base) 0 (by rw [hBlen]; exact hlt), hBlen]
  rw [hgetB]
  obtain ⟨b₂, _, hb₂_mod, hb₂_psi⟩ := blockB_track j t₄ isBp ht₄_len
  refine tracking_of_shift j t _ (a : ℤ) ((b₁ + b₂ : ℕ) : ℤ) (by positivity) (by exact_mod_cast ha_lt.le) ?_ ?_ ?_
  · have ht₄_mod : (t₄ : ℤ) ≡ (t₃ : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ?_
      have h1 : (t₃ : ℤ) - (t₄ : ℤ) = (c₂ : ℤ) * (M (j + 1) : ℤ) := by
        have : (t₃ : ℤ) = (c₂ : ℤ) * (M (j + 1) : ℤ) + (t₄ : ℤ) := by exact_mod_cast ht₃_eq
        linarith
      rw [h1]; exact dvd_mul_of_dvd_right (Q_succ_dvd_M_succ_int j) _
    refine hb₂_mod.trans ?_
    have h2 := (ht₄_mod.trans ht₃_mod).add_right ((b₂ : ℤ) * (dParam j : ℤ))
    have h3 : (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) + (b₂ : ℤ) * (dParam j : ℤ) =
        (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + ((b₁ + b₂ : ℕ) : ℤ) * (dParam j : ℤ) := by push_cast; ring
    rw [h3] at h2; exact h2
  · exact ht_x_a.trans (by gcongr; norm_num)
  · have ht₃_psi_eq : psi ((t₃ : ℝ) / (M (j + 1) : ℝ)) = psi ((t₄ : ℝ) / (M (j + 1) : ℝ)) := by
      have h : (t₃ : ℝ) / (M (j + 1) : ℝ) = (t₄ : ℝ) / (M (j + 1) : ℝ) + (c₂ : ℝ) := by
        have h' : (t₃ : ℝ) = (c₂ : ℝ) * (M (j + 1) : ℝ) + (t₄ : ℝ) := by exact_mod_cast ht₃_eq
        rw [h', add_div, mul_div_cancel_right₀ _ hM1pos.ne', add_comm]
      rw [h, psi_add_nat]
    refine (dist_coe_T1_le_abs _ _).trans ?_
    have hsplit : (t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        psi ((t : ℝ) / (M (j + 1) : ℝ)) - (((b₁ + b₂ : ℕ) : ℤ) : ℝ) / (M j : ℝ) =
        ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)) +
        (psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))) +
        (psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ))) +
        (psi ((t₄ : ℝ) / (M (j + 1) : ℝ)) - (b₂ : ℝ) / (M j : ℝ)) := by
      rw [← ht₃_psi_eq]; push_cast; ring
    rw [hsplit]
    have h1 := abs_add_le
      (((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)) +
        (psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))) +
        (psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ))))
      (psi ((t₄ : ℝ) / (M (j + 1) : ℝ)) - (b₂ : ℝ) / (M j : ℝ))
    have h2 := abs_add_le
      (((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)) +
        (psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))))
      (psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ)))
    have h3 := abs_add_le
      ((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ))
      (psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ)))
    calc |((t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (b₁ : ℝ) / (M j : ℝ)) +
            (psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))) +
            (psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ))) +
            (psi ((t₄ : ℝ) / (M (j + 1) : ℝ)) - (b₂ : ℝ) / (M j : ℝ))|
        ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) + 1 / (M j : ℝ) + 3 / (M j : ℝ) := by linarith
      _ = 6 / (M j : ℝ) := by ring

/-- One-step tracking bound: TMap (j + 2)^[t] 0 is within (1/2)^(j+6) of TMap (j + 1)^[tauList j t] 0. -/
lemma tauList_track (j t : ℕ) (ht : t < Q (j + 2)) :
    dist ((TMap (j + 2))^[t] (0, 0)) ((TMap (j + 1))^[(tauList j).getD t 0] (0, 0)) ≤
      (1 / 2 : ℝ) ^ (j + 6) := by
  set base := List.range (Q (j + 1))
  have hbase : base.length = Q (j + 1) := List.length_range
  by_cases ht_end : M j * (blockF j base).length ≤ t
  · exact tauList_track_end j t ht ht_end
  have hClen : (blockC j base).length = dParam j * M (j + 1) - eParam j := blockC_length j hbase
  have hEplen : (blockEp j base).length = M (j + 1) * Q (j + 1) - dParam j := blockEp_length j hbase
  have hElen : (blockE j base).length = M (j + 1) * Q (j + 1) := blockE_length j hbase
  have hFlen : (blockF j base).length = LParam j * M (j + 1) * Q (j + 1) - dParam j := blockF_length j hbase
  have hQpos : 0 < Q (j + 1) := Q_pos (j + 1)
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hM1pos : (0 : ℝ) < M (j + 1) := Nat.cast_pos.mpr (M_pos (j + 1))
  have hQ1pos : (0 : ℝ) < Q (j + 1) := Nat.cast_pos.mpr hQpos
  have hd_lt : dParam j < Q (j + 1) := dParam_lt_Q_succ j
  have ht_lt_MF : t < M j * (blockF j base).length := Nat.lt_of_not_ge ht_end
  have hF_pos : 0 < (blockF j base).length := by
    rw [hFlen]
    have h2 : Q (j + 1) ≤ LParam j * M (j + 1) * Q (j + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by have := LParam_ge j; omega) (M_pos (j + 1)))
    omega
  have hgetF : (tauList j).getD t 0 = (blockF j base).getD (t % (blockF j base).length) 0 := by
    unfold tauList stepBuild
    rw [getD_append_left _ _ _ (by rw [rep_length]; exact ht_lt_MF),
      getD_rep (M j) (blockF j base) 0 ht_lt_MF]
  set b₁ := t / (blockF j base).length
  set t₁ := t % (blockF j base).length
  have hb₁_lt : b₁ < M j := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht_lt_MF)
  have ht₁_lt : t₁ < (blockF j base).length := Nat.mod_lt t hF_pos
  have ht_eq1 : t = b₁ * (blockF j base).length + t₁ := by
    have := Nat.div_add_mod t (blockF j base).length; rw [mul_comm] at this; exact this.symm
  have hb₁_slow_y : |(t : ℝ) / ((M (j + 1) : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
      (b₁ : ℝ) / (M j : ℝ)| ≤ 1 / (M j : ℝ) :=
    slow_y_bound j t b₁ t₁ hb₁_lt (by rwa [← hFlen]) (by rwa [← hFlen])
  have hMQ_pos : 0 < M (j + 1) * Q (j + 1) := Nat.mul_pos (M_pos (j + 1)) hQpos
  set c₁ := t₁ / (M (j + 1) * Q (j + 1))
  set t₂ := t₁ % (M (j + 1) * Q (j + 1))
  have ht₂_lt : t₂ < M (j + 1) * Q (j + 1) := Nat.mod_lt t₁ hMQ_pos
  have ht₁_eq : t₁ = c₁ * (M (j + 1) * Q (j + 1)) + t₂ := by
    have := Nat.div_add_mod t₁ (M (j + 1) * Q (j + 1)); rw [mul_comm] at this; exact this.symm
  have hassoc : LParam j * (M (j + 1) * Q (j + 1)) = LParam j * M (j + 1) * Q (j + 1) := (mul_assoc _ _ _).symm
  have hc₁_lt : c₁ < LParam j := by
    have h1 : t₁ < LParam j * (M (j + 1) * Q (j + 1)) := by rw [hassoc]; rw [hFlen] at ht₁_lt; omega
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
  have hgetE : (blockF j base).getD t₁ 0 =
      if c₁ = LParam j - 1 then (blockEp j base).getD t₂ 0 else (blockE j base).getD t₂ 0 := by
    unfold blockF
    by_cases hc : c₁ = LParam j - 1
    · simp only [hc, ↓reduceIte]
      have hge : (LParam j - 1) * (blockE j base).length ≤ t₁ := by rw [hElen, ht₁_eq, hc]; omega
      rw [getD_append_right _ _ _ (by rw [rep_length]; exact hge), rep_length, hElen]
      congr 1; rw [ht₁_eq, hc, Nat.add_sub_cancel_left]
    · simp only [hc, ↓reduceIte]
      have hlt : t₁ < (LParam j - 1) * (blockE j base).length := by
        have h1 : c₁ + 1 ≤ LParam j - 1 := by omega
        have h2 : (c₁ + 1) * (M (j + 1) * Q (j + 1)) ≤ (LParam j - 1) * (M (j + 1) * Q (j + 1)) :=
          Nat.mul_le_mul_right _ h1
        rw [hElen, ht₁_eq]; rw [Nat.succ_mul] at h2; omega
      rw [getD_append_left _ _ _ (by rw [rep_length]; exact hlt),
        getD_rep (LParam j - 1) (blockE j base) 0 hlt, hElen]
  rw [hgetF, hgetE]
  have hdL := dParam_le_L_mul_M_mul_Q j
  have ht_z : (t : ℤ) = (b₁ : ℤ) * ((LParam j : ℤ) * (M (j + 1) : ℤ) * (Q (j + 1) : ℤ) - (dParam j : ℤ)) +
      ((c₁ : ℤ) * ((M (j + 1) : ℤ) * (Q (j + 1) : ℤ)) + (t₂ : ℤ)) := by
    have ht1 : t = b₁ * (LParam j * M (j + 1) * Q (j + 1) - dParam j) + t₁ := by rwa [← hFlen]
    zify [hdL] at ht1 ht₁_eq; linarith
  have ht_t₂_mod : (t₂ : ℤ) ≡ (t : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨((b₁ * LParam j + c₁) * M (j + 1) : ℕ), ?_⟩
    push_cast; linarith
  have hb₁d_r : (b₁ : ℝ) * (dParam j : ℝ) ≤ (Q (j + 1) : ℝ) := by
    have : b₁ * dParam j ≤ Q (j + 1) := by rw [← M_mul_dParam j]; exact Nat.mul_le_mul_right _ hb₁_lt.le
    exact_mod_cast this
  have ht_t₂_x : dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
      (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) ≤ 1 / (M j : ℝ) := by
    have ht_r : (t : ℝ) = ((b₁ * LParam j + c₁ : ℕ) : ℝ) * ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
        (b₁ : ℝ) * (dParam j : ℝ) + (t₂ : ℝ) := by
      have hr' : (t : ℝ) = (b₁ : ℝ) * ((LParam j : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ) - (dParam j : ℝ)) +
          ((c₁ : ℝ) * ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) + (t₂ : ℝ)) := by exact_mod_cast ht_z
      push_cast; linarith
    have hdiv : (t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) =
        ((t₂ : ℝ) - (b₁ : ℝ) * (dParam j : ℝ)) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) +
        ((b₁ * LParam j + c₁ : ℕ) : ℝ) := by
      rw [ht_r, show ((b₁ * LParam j + c₁ : ℕ) : ℝ) * ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) -
          (b₁ : ℝ) * (dParam j : ℝ) + (t₂ : ℝ) = ((t₂ : ℝ) - (b₁ : ℝ) * (dParam j : ℝ)) +
          ((b₁ * LParam j + c₁ : ℕ) : ℝ) * ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) by ring,
        add_div, mul_div_cancel_right₀ _ (mul_pos hM1pos hQ1pos).ne']
    rw [hdiv, coe_T1_add_nat]
    refine (dist_coe_T1_le_abs _ _).trans ?_
    rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos (mul_pos hM1pos hQ1pos)]
    calc (b₁ : ℝ) * (dParam j : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))
        ≤ (Q (j + 1) : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) := by gcongr
      _ = 1 / (M (j + 1) : ℝ) := by rw [div_mul_cancel_right₀ hQ1pos.ne', one_div]
      _ ≤ 1 / (M j : ℝ) := div_M_succ_le_div_M j
  have ht_t₂_psi : |psi ((t : ℝ) / (M (j + 1) : ℝ)) - psi ((t₂ : ℝ) / (M (j + 1) : ℝ))| ≤ 1 / (M j : ℝ) := by
    have ht_r : (t : ℝ) = (((b₁ * LParam j + c₁) * Q (j + 1) : ℕ) : ℝ) * (M (j + 1) : ℝ) -
        (b₁ : ℝ) * (dParam j : ℝ) + (t₂ : ℝ) := by
      have hr' : (t : ℝ) = (b₁ : ℝ) * ((LParam j : ℝ) * (M (j + 1) : ℝ) * (Q (j + 1) : ℝ) - (dParam j : ℝ)) +
          ((c₁ : ℝ) * ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) + (t₂ : ℝ)) := by exact_mod_cast ht_z
      push_cast; linarith
    have hdiv : (t : ℝ) / (M (j + 1) : ℝ) =
        ((t₂ : ℝ) - (b₁ : ℝ) * (dParam j : ℝ)) / (M (j + 1) : ℝ) +
        (((b₁ * LParam j + c₁) * Q (j + 1) : ℕ) : ℝ) := by
      rw [ht_r, show (((b₁ * LParam j + c₁) * Q (j + 1) : ℕ) : ℝ) * (M (j + 1) : ℝ) -
          (b₁ : ℝ) * (dParam j : ℝ) + (t₂ : ℝ) = ((t₂ : ℝ) - (b₁ : ℝ) * (dParam j : ℝ)) +
          (((b₁ * LParam j + c₁) * Q (j + 1) : ℕ) : ℝ) * (M (j + 1) : ℝ) by ring,
        add_div, mul_div_cancel_right₀ _ hM1pos.ne']
    rw [hdiv, psi_add_nat]
    refine (psi_lip _ _).trans ?_
    rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hM1pos]
    exact (div_le_div_of_nonneg_right hb₁d_r hM1pos.le).trans (Q_succ_div_M_succ_le_inv_M j)
  by_cases ht₂_S : M (j + 1) * Q (j + 1) - dParam j ≤ t₂
  · have hc₁_ne : c₁ ≠ LParam j - 1 := by
      intro hEq
      have hL1 : 1 ≤ LParam j := by have := LParam_ge j; omega
      have hdMQ := dParam_le_M_succ_mul_Q_succ j
      have hmul : (LParam j - 1) * (M (j + 1) * Q (j + 1)) + M (j + 1) * Q (j + 1) =
          LParam j * M (j + 1) * Q (j + 1) := by rw [sub_one_mul_add hL1, hassoc]
      have ht₁_eq' : t₁ = (LParam j - 1) * (M (j + 1) * Q (j + 1)) + t₂ := by rw [ht₁_eq, hEq]
      rw [hFlen] at ht₁_lt
      omega
    simp only [hc₁_ne, ↓reduceIte]
    exact tauList_track_S j t b₁ t₂ ht₂_lt ht₂_S hb₁_slow_y ht_t₂_mod ht_t₂_x ht_t₂_psi
  have ht₂_lt_Ep : t₂ < (blockEp j base).length := by rw [hEplen]; omega
  have hgetEp : (if c₁ = LParam j - 1 then (blockEp j base).getD t₂ 0 else (blockE j base).getD t₂ 0) =
      (blockEp j base).getD t₂ 0 := by
    split_ifs with h
    · rfl
    · unfold blockE; exact getD_append_left _ _ _ ht₂_lt_Ep
  rw [hgetEp]
  have hC_pos : 0 < (blockC j base).length := by
    rw [hClen]
    have h1 := eParam_lt_dParam j
    have h2 : dParam j ≤ dParam j * M (j + 1) := Nat.le_mul_of_pos_right _ (M_pos (j + 1))
    omega
  have ht₂_lt_MC : t₂ < M j * (blockC j base).length := by simpa [blockEp, rep_length] using ht₂_lt_Ep
  unfold blockEp
  rw [getD_rep (M j) (blockC j base) 0 ht₂_lt_MC]
  set a := t₂ / (blockC j base).length
  set t₃ := t₂ % (blockC j base).length
  have ha_lt : a < M j := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht₂_lt_MC)
  have ht₃_lt : t₃ < (blockC j base).length := Nat.mod_lt t₂ hC_pos
  have ht₂_eq : t₂ = a * (blockC j base).length + t₃ := by
    have := Nat.div_add_mod t₂ (blockC j base).length; rw [mul_comm] at this; exact this.symm
  have ht₂_x_a : |(t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ)) - (a : ℝ) / (M j : ℝ)| ≤
      1 / (M j : ℝ) :=
    mid_x_bound j t₂ a t₃ ha_lt (by rwa [← hClen]) (by rwa [← hClen])
  have ht_x_a : dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
      (((a : ℝ) / (M j : ℝ)) : T1) ≤ 2 / (M j : ℝ) := by
    have htri := dist_triangle (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1)
      (((t₂ : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) (((a : ℝ) / (M j : ℝ)) : T1)
    have h2 := (dist_coe_T1_le_abs _ _).trans ht₂_x_a
    calc dist (((t : ℝ) / ((M (j + 1) : ℝ) * (Q (j + 1) : ℝ))) : T1) (((a : ℝ) / (M j : ℝ)) : T1)
        ≤ 1 / (M j : ℝ) + 1 / (M j : ℝ) := by linarith
      _ = 2 / (M j : ℝ) := by ring
  have he_le := eParam_le_dParam_mul_M_succ j
  have ht₂_z : (t₂ : ℤ) = (a : ℤ) * ((dParam j : ℤ) * (M (j + 1) : ℤ) - (eParam j : ℤ)) + (t₃ : ℤ) := by
    have h1 : t₂ = a * (dParam j * M (j + 1) - eParam j) + t₃ := by rwa [← hClen]
    zify [he_le] at h1; linarith
  have ht₃_mod : (t₃ : ℤ) ≡ (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
    have h1 : (t₃ : ℤ) ≡ (t₂ : ℤ) + (a : ℤ) * (eParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
      have hsub : (t₂ : ℤ) + (a : ℤ) * (eParam j : ℤ) - (t₃ : ℤ) =
          ((a * dParam j : ℕ) : ℤ) * (M (j + 1) : ℤ) := by push_cast; linarith
      exact Int.modEq_iff_dvd.mpr (by rw [hsub]; exact dvd_mul_of_dvd_right (Q_succ_dvd_M_succ_int j) _)
    refine h1.trans ?_
    have h2 := ht_t₂_mod.add_right ((a : ℤ) * (eParam j : ℤ))
    have h3 : (t : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) + (a : ℤ) * (eParam j : ℤ) =
        (t : ℤ) + (a : ℤ) * (eParam j : ℤ) + (b₁ : ℤ) * (dParam j : ℤ) := by ring
    rw [h3] at h2; exact h2
  have ht₂_t₃_psi : |psi ((t₂ : ℝ) / (M (j + 1) : ℝ)) - psi ((t₃ : ℝ) / (M (j + 1) : ℝ))| ≤
      1 / (M j : ℝ) := by
    have ht₂_r : (t₂ : ℝ) = ((a * dParam j : ℕ) : ℝ) * (M (j + 1) : ℝ) -
        (a : ℝ) * (eParam j : ℝ) + (t₃ : ℝ) := by
      have hr' : (t₂ : ℝ) = (a : ℝ) * ((dParam j : ℝ) * (M (j + 1) : ℝ) - (eParam j : ℝ)) + (t₃ : ℝ) := by
        exact_mod_cast ht₂_z
      push_cast; linarith
    have hdiv : (t₂ : ℝ) / (M (j + 1) : ℝ) =
        ((t₃ : ℝ) - (a : ℝ) * (eParam j : ℝ)) / (M (j + 1) : ℝ) + ((a * dParam j : ℕ) : ℝ) := by
      rw [ht₂_r, show ((a * dParam j : ℕ) : ℝ) * (M (j + 1) : ℝ) - (a : ℝ) * (eParam j : ℝ) + (t₃ : ℝ) =
          ((t₃ : ℝ) - (a : ℝ) * (eParam j : ℝ)) + ((a * dParam j : ℕ) : ℝ) * (M (j + 1) : ℝ) by ring,
        add_div, mul_div_cancel_right₀ _ hM1pos.ne']
    rw [hdiv, psi_add_nat]
    refine (psi_lip _ _).trans ?_
    rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hM1pos]
    have hae : (a : ℝ) * (eParam j : ℝ) ≤ (Q (j + 1) : ℝ) := by
      have h1 : a * eParam j ≤ dParam j := by unfold dParam eParam; exact Nat.mul_le_mul_right _ ha_lt.le
      exact_mod_cast le_trans h1 hd_lt.le
    exact (div_le_div_of_nonneg_right hae hM1pos.le).trans (Q_succ_div_M_succ_le_inv_M j)
  by_cases ht₃_G : dParam j * M (j + 1) - Q (j + 1) ≤ t₃
  · exact tauList_track_G j t b₁ t₂ a t₃ ha_lt (by rwa [← hClen]) ht₃_G hb₁_slow_y ht_x_a ht₃_mod ht_t₂_psi ht₂_t₃_psi
  · exact tauList_track_B j t b₁ t₂ a t₃ ha_lt (Nat.lt_of_not_ge ht₃_G) hb₁_slow_y ht_x_a ht₃_mod ht_t₂_psi ht₂_t₃_psi

/-- Iterated index map rhoStep j n : List Nat of length Q (j + 1 + n) taking values in [0, Q (j + 1)). -/
def rhoStep (j : ℕ) : ℕ → List ℕ
  | 0 => List.range (Q (j + 1))
  | n + 1 => stepBuild (j + n) (rhoStep j n)

lemma rhoStep_length (j n : ℕ) : (rhoStep j n).length = Q (j + 1 + n) := by
  induction n with
  | zero => simp [rhoStep]
  | succ n ih =>
    rw [rhoStep]
    have h := stepBuild_length (j + n) (show (rhoStep j n).length = Q (j + n + 1) by
      rw [ih]; congr 1; omega)
    rw [h]; congr 1; omega

lemma rhoStep_mem_lt (j n : ℕ) {x : ℕ} (hx : x ∈ rhoStep j n) : x < Q (j + 1) := by
  induction n with
  | zero => exact List.mem_range.mp hx
  | succ n ih => exact ih (mem_stepBuild hx)

lemma rhoStep_succ_eq_map (j n : ℕ) :
    rhoStep j (n + 1) = (tauList (j + n)).map (fun i => (rhoStep j n).getD i 0) := by
  rw [rhoStep, tauList, stepBuild_map]
  congr 1
  have hlen : (rhoStep j n).length = Q (j + n + 1) := by
    rw [rhoStep_length]; congr 1; omega
  rw [← hlen]
  exact (map_getD_range (rhoStep j n) 0).symm

lemma wList_eq_map_rhoStep (j n : ℕ) :
    wList (j + 1 + n) = (rhoStep j n).map (fun i => (wList (j + 1)).getD i 0) := by
  induction n with
  | zero =>
    simp only [add_zero, rhoStep]
    have hlen : (wList (j + 1)).length = Q (j + 1) := wList_length (j + 1)
    rw [← hlen]
    exact (map_getD_range (wList (j + 1)) 0).symm
  | succ n ih =>
    rw [show j + 1 + (n + 1) = (j + n) + 2 by omega, wList, rhoStep, stepBuild_map]
    congr 1
    simpa only [show j + n + 1 = j + 1 + n by omega] using ih

lemma rhoStep_track_sum (j n t : ℕ) (ht : t < Q (j + 1 + n)) :
    dist ((TMap (j + 1 + n))^[t] (0, 0)) ((TMap (j + 1))^[(rhoStep j n).getD t 0] (0, 0)) ≤
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + i + 6) := by
  induction n generalizing t with
  | zero =>
    simp only [add_zero, rhoStep, Finset.range_zero, Finset.sum_empty]
    rw [getD_range ht, dist_self]
  | succ n ih =>
    have ht' : t < Q (j + n + 2) := by convert ht using 2; omega
    have hstep := tauList_track (j + n) t ht'
    set u := (tauList (j + n)).getD t 0
    have hu_lt : u < Q (j + 1 + n) := by
      have hlen : (tauList (j + n)).length = Q (j + n + 2) := tauList_length (j + n)
      have hmem : u ∈ tauList (j + n) := by
        unfold u
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      have hlt := tauList_mem_lt (j + n) hmem
      convert hlt using 2; omega
    have hget : (rhoStep j (n + 1)).getD t 0 = (rhoStep j n).getD u 0 := by
      rw [rhoStep_succ_eq_map]
      have hlt_tau : t < (tauList (j + n)).length := by rw [tauList_length]; exact ht'
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt_tau), List.getElem_map]
      congr 1
      exact (List.getD_eq_getElem _ _ hlt_tau).symm
    rw [hget, Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + i + 6))]
    have hih := ih u hu_lt
    have hEq1 : j + 1 + (n + 1) = j + n + 2 := by omega
    have hEq2 : j + 1 + n = j + n + 1 := by omega
    rw [hEq1]
    rw [← hEq2] at hstep
    exact (dist_triangle _ ((TMap (j + 1 + n))^[u] (0, 0)) _).trans (add_le_add hstep hih)

lemma rhoStep_track (j n t : ℕ) (ht : t < Q (j + 1 + n)) :
    dist ((TMap (j + 1 + n))^[t] (0, 0)) ((TMap (j + 1))^[(rhoStep j n).getD t 0] (0, 0)) ≤
      (1 / 2 : ℝ) ^ (j + 5) := by
  refine (rhoStep_track_sum j n t ht).trans ?_
  have hsum : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + i + 6) =
      (1 / 2 : ℝ) ^ (j + 6) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show j + i + 6 = (j + 6) + i by omega, pow_add]
  rw [hsum]
  have hgeom : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hval : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
    rw [hval n]
    have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  calc (1 / 2 : ℝ) ^ (j + 6) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i
      ≤ (1 / 2 : ℝ) ^ (j + 6) * 2 := by gcongr
    _ = (1 / 2 : ℝ) ^ (j + 5) := by
        rw [show j + 6 = (j + 5) + 1 by omega, pow_succ]; ring

/-! ### Section 5: Structural drop identities, chunk invariant, limit subshift X, and minimality -/

lemma rep_eq_cons_left {α : Type*} {n : ℕ} (hn : 1 ≤ n) (l : List α) :
    rep n l = l ++ rep (n - 1) l := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, rep_succ]

lemma rep_eq_cons_right {α : Type*} {n : ℕ} (hn : 1 ≤ n) (l : List α) :
    rep n l = rep (n - 1) l ++ l := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, rep_succ_right]

lemma dParam_ge (j : ℕ) : 2 ^ 12 ≤ dParam j := by
  unfold dParam
  have hM := M_ge j
  have hQ := Q_pos j
  nlinarith

lemma blockU_eq_cons {α : Type*} (j : ℕ) (base : List α) :
    blockU j base = base ++ (rep (rParam j - 2) base ++ blockA j base) := by
  have hr : 2 ≤ rParam j := by have := rParam_ge j; omega
  unfold blockU
  rw [rep_eq_cons_left (by omega : 1 ≤ rParam j - 1), show rParam j - 1 - 1 = rParam j - 2 by omega,
    List.append_assoc]

lemma blockB_eq_cons {α : Type*} (j : ℕ) (base : List α) :
    blockB j base = blockU j base ++ (rep (mParam j - 1) (blockU j base) ++ rep (mParam j) (blockD j base)) := by
  have hm : 1 ≤ mParam j := by have := mParam_ge j; omega
  unfold blockB
  rw [rep_eq_cons_left hm, List.append_assoc]

lemma blockC_eq_cons {α : Type*} (j : ℕ) (base : List α) :
    blockC j base = blockB j base ++
      (rep (dParam j - 2) (blockB j base) ++ blockBp j base ++ blockG j base) := by
  have hd : 2 ≤ dParam j := by have := dParam_ge j; omega
  unfold blockC
  rw [rep_eq_cons_left (by omega : 1 ≤ dParam j - 1), show dParam j - 1 - 1 = dParam j - 2 by omega]
  simp only [List.append_assoc]

lemma blockEp_eq_cons {α : Type*} (j : ℕ) (base : List α) :
    blockEp j base = blockC j base ++ rep (M j - 1) (blockC j base) := by
  have hM : 1 ≤ M j := M_pos j
  unfold blockEp
  exact rep_eq_cons_left hM _

lemma blockF_eq_cons {α : Type*} (j : ℕ) (base : List α) :
    blockF j base = blockE j base ++ (rep (LParam j - 2) (blockE j base) ++ blockEp j base) := by
  have hL : 2 ≤ LParam j := by have := LParam_ge j; omega
  unfold blockF
  rw [rep_eq_cons_left (by omega : 1 ≤ LParam j - 1), show LParam j - 1 - 1 = LParam j - 2 by omega,
    List.append_assoc]

lemma stepBuild_eq_cons_F {α : Type*} (j : ℕ) (base : List α) :
    stepBuild j base = blockF j base ++ (rep (M j - 1) (blockF j base) ++ base) := by
  have hM : 1 ≤ M j := M_pos j
  unfold stepBuild
  rw [rep_eq_cons_left hM, List.append_assoc]

lemma stepBuild_eq_cons_E {α : Type*} (j : ℕ) (base : List α) :
    stepBuild j base = blockE j base ++
      (rep (LParam j - 2) (blockE j base) ++ blockEp j base ++ rep (M j - 1) (blockF j base) ++ base) := by
  rw [stepBuild_eq_cons_F, blockF_eq_cons]
  simp only [List.append_assoc]

lemma blockEp_eq_cons_base {α : Type*} (j : ℕ) (base : List α) :
    blockEp j base = base ++
      (rep (rParam j - 2) base ++ blockA j base ++
       rep (mParam j - 1) (blockU j base) ++ rep (mParam j) (blockD j base) ++
       rep (dParam j - 2) (blockB j base) ++ blockBp j base ++ blockG j base ++
       rep (M j - 1) (blockC j base)) := by
  rw [blockEp_eq_cons, blockC_eq_cons, blockB_eq_cons, blockU_eq_cons]
  simp only [List.append_assoc]

lemma stepBuild_eq_cons_base {α : Type*} (j : ℕ) (base : List α) :
    stepBuild j base = base ++
      (rep (rParam j - 2) base ++ blockA j base ++
       rep (mParam j - 1) (blockU j base) ++ rep (mParam j) (blockD j base) ++
       rep (dParam j - 2) (blockB j base) ++ blockBp j base ++ blockG j base ++
       rep (M j - 1) (blockC j base) ++ blockS j base ++
       rep (LParam j - 2) (blockE j base) ++ blockEp j base ++
       rep (M j - 1) (blockF j base) ++ base) := by
  rw [stepBuild_eq_cons_E, blockE, blockEp_eq_cons_base]
  simp only [List.append_assoc]

lemma blockA_stepBuild {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    blockA (j + 1) (stepBuild j base) =
      rep (LParam j - 2) (blockE j base) ++ blockEp j base ++
        rep (M j - 1) (blockF j base) ++ base := by
  unfold blockA
  have hd : dParam (j + 1) = (blockE j base).length := by
    rw [blockE_length j hb]; rfl
  rw [stepBuild_eq_cons_E, hd, List.drop_left]

lemma blockG_stepBuild {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    blockG (j + 1) (stepBuild j base) =
      rep (rParam j - 2) base ++ blockA j base ++
        rep (mParam j - 1) (blockU j base) ++ rep (mParam j) (blockD j base) ++
        rep (dParam j - 2) (blockB j base) ++ blockBp j base ++ blockG j base ++
        rep (M j - 1) (blockC j base) ++ blockS j base ++
        rep (LParam j - 2) (blockE j base) ++ blockEp j base ++
        rep (M j - 1) (blockF j base) ++ base := by
  change (stepBuild j base).drop (eParam (j + 1)) = _
  have he : eParam (j + 1) = base.length := by rw [hb]; rfl
  rw [stepBuild_eq_cons_base, he, List.drop_left]

lemma blockS_stepBuild {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1)) :
    blockS (j + 1) (stepBuild j base) =
      blockS j base ++
        (rep (rParam j - 2) base ++ blockA j base ++
         rep (mParam j - 1) (blockU j base) ++ rep (mParam j) (blockD j base) ++
         rep (dParam j - 2) (blockB j base) ++ blockBp j base ++ blockG j base ++
         rep (M j - 1) (blockC j base) ++ base) := by
  set tailRest :=
    rep (rParam j - 2) base ++ blockA j base ++
    rep (mParam j - 1) (blockU j base) ++ rep (mParam j) (blockD j base) ++
    rep (dParam j - 2) (blockB j base) ++ blockBp j base ++ blockG j base ++
    rep (M j - 1) (blockC j base) ++ base
  set front := rep (M j - 1) (blockF j base) ++ rep (LParam j - 1) (blockE j base) ++
    base.take (Q (j + 1) - dParam j)
  have hbase_split : base.take (Q (j + 1) - dParam j) ++ blockS j base = base :=
    List.take_append_drop (Q (j + 1) - dParam j) base
  have hEp_tail : base.take (Q (j + 1) - dParam j) ++ (blockS j base ++ tailRest) =
      blockEp j base ++ base := by
    calc base.take (Q (j + 1) - dParam j) ++ (blockS j base ++ tailRest)
        = (base.take (Q (j + 1) - dParam j) ++ blockS j base) ++ tailRest := by simp [List.append_assoc]
      _ = base ++ tailRest := by rw [hbase_split]
      _ = blockEp j base ++ base := by
          dsimp only [tailRest]
          rw [blockEp_eq_cons_base]
          simp only [List.append_assoc]
  have hsplit : stepBuild j base = front ++ (blockS j base ++ tailRest) := by
    have hM : 1 ≤ M j := M_pos j
    calc stepBuild j base
        = rep (M j - 1) (blockF j base) ++ blockF j base ++ base := by
          unfold stepBuild; rw [rep_eq_cons_right hM]
      _ = rep (M j - 1) (blockF j base) ++ rep (LParam j - 1) (blockE j base) ++
            (blockEp j base ++ base) := by
          unfold blockF; simp only [List.append_assoc]
      _ = front ++ (blockS j base ++ tailRest) := by
          rw [← hEp_tail]; dsimp only [front]; simp only [List.append_assoc]
  have htail_len : (blockS j base ++ tailRest).length = dParam (j + 1) := by
    have h1 := congrArg List.length hEp_tail
    conv_lhs at h1 => rw [List.length_append, List.length_take, hb, Nat.min_eq_left (Nat.sub_le _ _)]
    conv_rhs at h1 => rw [List.length_append, blockEp_length j hb, hb]
    have hd := dParam_lt_Q_succ j
    have hdMQ := dParam_le_M_succ_mul_Q_succ j
    change (blockS j base ++ tailRest).length = M (j + 1) * Q (j + 1)
    omega
  have hfront_len : front.length = Q (j + 2) - dParam (j + 1) := by
    have h1 := congrArg List.length hsplit
    rw [stepBuild_length j hb, List.length_append, htail_len] at h1
    omega
  change (stepBuild j base).drop (Q (j + 2) - dParam (j + 1)) = _
  rw [hsplit, ← hfront_len, List.drop_left]

lemma stepBuild_getD_front {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1))
    {i : ℕ} (hi : i < Q (j + 1)) (d : α) :
    (stepBuild j base).getD i d = base.getD i d := by
  rw [stepBuild_eq_cons_base]
  exact getD_append_left _ _ _ (by rw [hb]; exact hi)

lemma stepBuild_getD_back {α : Type*} (j : ℕ) {base : List α} (hb : base.length = Q (j + 1))
    {i : ℕ} (hlo : Q (j + 2) - Q (j + 1) ≤ i) (d : α) :
    (stepBuild j base).getD i d = base.getD (i - (Q (j + 2) - Q (j + 1))) d := by
  have hMF : (rep (M j) (blockF j base)).length = Q (j + 2) - Q (j + 1) := by
    have hlen := stepBuild_length j hb
    rw [stepBuild, List.length_append, hb] at hlen
    omega
  rw [stepBuild, getD_append_right _ _ _ (by rw [hMF]; exact hlo), hMF]

/-- The 5 allowed glitch strings between pure runs of base at scale k. -/
def IsGlitch {α : Type*} (k : ℕ) (base : List α) (g : List α) : Prop :=
  g = blockA k base ∨
  g = blockS k base ∨
  g = blockS k base ++ blockG k base ∨
  g = blockS k base ++ blockG k base ++ blockS k base ∨
  g = blockS k base ++ blockG k base ++ base ++ blockS k base

/-- Raw chunk decomposition ending in a specified tail gEnd. -/
def IsRawChunked {α : Type*} (k : ℕ) (base : List α) (gEnd : List α) (l : List α) : Prop :=
  ∃ (a₀ : ℕ) (mid : List (List α × ℕ)),
    60 ≤ a₀ ∧
    (∀ p ∈ mid, IsGlitch k base p.1 ∧ 60 ≤ p.2) ∧
    l = rep a₀ base ++ (mid.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd

/-- Standard chunk decomposition (ending with S ++ G ++ base). -/
def IsChunked {α : Type*} (k : ℕ) (base : List α) (l : List α) : Prop :=
  IsRawChunked k base (blockS k base ++ blockG k base ++ base) l

lemma IsRawChunked.append {α : Type*} {k : ℕ} {base g₁ g₂ l₁ l₂ : List α}
    (h₁ : IsRawChunked k base g₁ l₁) (h₂ : IsRawChunked k base g₂ l₂)
    (hg₁ : IsGlitch k base g₁) :
    IsRawChunked k base g₂ (l₁ ++ l₂) := by
  rcases h₁ with ⟨a₁, mid₁, ha₁, hmid₁, rfl⟩
  rcases h₂ with ⟨a₂, mid₂, ha₂, hmid₂, rfl⟩
  refine ⟨a₁, mid₁ ++ (g₁, a₂) :: mid₂, ha₁, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with h | rfl | h
    · exact hmid₁ p h
    · exact ⟨hg₁, ha₂⟩
    · exact hmid₂ p h
  · simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]

lemma IsRawChunked.rep {α : Type*} {k : ℕ} {base g l : List α} {m : ℕ} (hm : 1 ≤ m)
    (hl : IsRawChunked k base g l) (hg : IsGlitch k base g) :
    IsRawChunked k base g (rep m l) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n with
  | zero => simpa [rep_one] using hl
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, rep_succ]
    exact hl.append ih hg

lemma IsRawChunked.append_end {α : Type*} {k : ℕ} {base g₁ g₂ l : List α}
    (h : IsRawChunked k base g₁ l) :
    IsRawChunked k base (g₁ ++ g₂) (l ++ g₂) := by
  rcases h with ⟨a₀, mid, ha₀, hmid, rfl⟩
  exact ⟨a₀, mid, ha₀, hmid, by simp only [List.append_assoc]⟩

lemma IsChunked.append {α : Type*} {k : ℕ} {base l₁ l₂ : List α}
    (h₁ : IsChunked k base l₁) (h₂ : IsChunked k base l₂) :
    IsChunked k base (l₁ ++ l₂) := by
  rcases h₁ with ⟨a₁, mid₁, ha₁, hmid₁, rfl⟩
  rcases h₂ with ⟨a₂, mid₂, ha₂, hmid₂, rfl⟩
  refine ⟨a₁, mid₁ ++ (blockS k base ++ blockG k base, a₂ + 1) :: mid₂, ha₁, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with h | rfl | h
    · exact hmid₁ p h
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact hmid₂ p h
  · simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc, rep_succ]

lemma IsChunked.append_S {α : Type*} {k : ℕ} {base l₁ tail : List α}
    (h₁ : IsChunked k base l₁) (h₂ : IsChunked k base tail) :
    IsChunked k base (l₁ ++ (blockS k base ++ tail)) := by
  rcases h₁ with ⟨a₁, mid₁, ha₁, hmid₁, rfl⟩
  rcases h₂ with ⟨a₂, mid₂, ha₂, hmid₂, rfl⟩
  refine ⟨a₁, mid₁ ++ (blockS k base ++ blockG k base ++ base ++ blockS k base, a₂) :: mid₂, ha₁, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with h | rfl | h
    · exact hmid₁ p h
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ha₂⟩
    · exact hmid₂ p h
  · simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]

lemma IsChunked.rep {α : Type*} {k : ℕ} {base l : List α} {m : ℕ} (hm : 1 ≤ m)
    (hl : IsChunked k base l) : IsChunked k base (rep m l) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n with
  | zero => simpa [rep_one] using hl
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, rep_succ]
    exact hl.append ih

lemma isChunked_base_blocks {α : Type*} (k : ℕ) {base : List α} (hb : base.length = Q (k + 1)) :
    IsChunked k base (stepBuild k base) ∧
    IsChunked k base (blockA (k + 1) (stepBuild k base)) ∧
    IsChunked k base (blockG (k + 1) (stepBuild k base)) ∧
    ∃ tail, blockS (k + 1) (stepBuild k base) = blockS k base ++ tail ∧ IsChunked k base tail := by
  have hr : 62 ≤ rParam k := by have := rParam_ge k; omega
  have hm : 2 ≤ mParam k := by have := mParam_ge k; omega
  have hd : 3 ≤ dParam k := by have := dParam_ge k; omega
  have hM : 2 ≤ M k := by have := M_ge k; omega
  have hL : 3 ≤ LParam k := by have := LParam_ge k; omega
  have hgA : IsGlitch k base (blockA k base) := Or.inl rfl
  have hgS : IsGlitch k base (blockS k base) := Or.inr (Or.inl rfl)
  have hgSG : IsGlitch k base (blockS k base ++ blockG k base) := Or.inr (Or.inr (Or.inl rfl))
  have hgSGS : IsGlitch k base (blockS k base ++ blockG k base ++ blockS k base) :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hU : IsRawChunked k base (blockA k base) (blockU k base) :=
    ⟨rParam k - 1, [], by omega, by simp, by simp [blockU]⟩
  have hU2 : IsRawChunked k base (blockA k base) (rep (rParam k - 2) base ++ blockA k base) :=
    ⟨rParam k - 2, [], by omega, by simp, by simp⟩
  have hD : IsRawChunked k base (blockS k base) (blockD k base) :=
    ⟨rParam k, [], by omega, by simp, by simp [blockD]⟩
  have hD2 : IsRawChunked k base (blockS k base) (rep (rParam k - 1) base ++ blockS k base) :=
    ⟨rParam k - 1, [], by omega, by simp, by simp⟩
  have hB : IsRawChunked k base (blockS k base) (blockB k base) :=
    (hU.rep (by omega) hgA).append (hD.rep (by omega) hgS) hgA
  have hBp : IsRawChunked k base (blockS k base) (blockBp k base) := by
    unfold blockBp
    rw [List.append_assoc (rep (mParam k) (blockU k base) ++ rep (mParam k - 1) (blockD k base))]
    exact ((hU.rep (by omega) hgA).append (hD.rep (by omega) hgS) hgA).append hD2 hgS
  have hC : IsRawChunked k base (blockS k base ++ blockG k base) (blockC k base) := by
    unfold blockC
    exact ((hB.rep (by omega) hgS).append hBp hgS).append_end
  have hEp : IsRawChunked k base (blockS k base ++ blockG k base) (blockEp k base) :=
    hC.rep (by omega) hgSG
  have hE : IsRawChunked k base (blockS k base ++ blockG k base ++ blockS k base) (blockE k base) :=
    hEp.append_end
  have hF : IsRawChunked k base (blockS k base ++ blockG k base) (blockF k base) :=
    (hE.rep (by omega) hgSGS).append hEp hgSGS
  have hSB : IsChunked k base (stepBuild k base) :=
    (hF.rep (by omega) hgSG).append_end
  have hA1 : IsChunked k base (blockA (k + 1) (stepBuild k base)) := by
    rw [blockA_stepBuild k hb]
    exact (((hE.rep (by omega) hgSGS).append hEp hgSGS).append (hF.rep (by omega) hgSG) hgSG).append_end
  have hTail : IsChunked k base
      (rep (rParam k - 2) base ++ blockA k base ++
       rep (mParam k - 1) (blockU k base) ++ rep (mParam k) (blockD k base) ++
       rep (dParam k - 2) (blockB k base) ++ blockBp k base ++ blockG k base ++
       rep (M k - 1) (blockC k base) ++ base) := by
    have h1 := hU2.append (hU.rep (m := mParam k - 1) (by omega) hgA) hgA
    have h2 := h1.append (hD.rep (m := mParam k) (by omega) hgS) hgA
    have h3 := h2.append (hB.rep (m := dParam k - 2) (by omega) hgS) hgS
    have h4 := h3.append hBp hgS
    have h5 := h4.append_end (g₂ := blockG k base)
    have h6 := h5.append (hC.rep (m := M k - 1) (by omega) hgSG) hgSG
    exact h6.append_end
  have hG1 : IsChunked k base (blockG (k + 1) (stepBuild k base)) := by
    rw [blockG_stepBuild k hb]
    have h1 := hU2.append (hU.rep (m := mParam k - 1) (by omega) hgA) hgA
    have h2 := h1.append (hD.rep (m := mParam k) (by omega) hgS) hgA
    have h3 := h2.append (hB.rep (m := dParam k - 2) (by omega) hgS) hgS
    have h4 := h3.append hBp hgS
    have h5 := h4.append_end (g₂ := blockG k base)
    have h6 := h5.append (hC.rep (m := M k - 1) (by omega) hgSG) hgSG
    have h7 := h6.append_end (g₂ := blockS k base)
    have h8 := h7.append (hE.rep (m := LParam k - 2) (by omega) hgSGS) hgSGS
    have h9 := h8.append hEp hgSGS
    have h10 := h9.append (hF.rep (m := M k - 1) (by omega) hgSG) hgSG
    exact h10.append_end
  refine ⟨hSB, hA1, hG1, ?_⟩
  exact ⟨_, blockS_stepBuild k hb, hTail⟩

lemma isChunked_step_blocks {α : Type*} (k j : ℕ) {base b : List α} (hb_len : b.length = Q (j + 1))
    (hb : IsChunked k base b)
    (hA : IsChunked k base (blockA j b))
    (hG : IsChunked k base (blockG j b))
    (hS : ∃ tail, blockS j b = blockS k base ++ tail ∧ IsChunked k base tail) :
    IsChunked k base (stepBuild j b) ∧
    IsChunked k base (blockA (j + 1) (stepBuild j b)) ∧
    IsChunked k base (blockG (j + 1) (stepBuild j b)) ∧
    ∃ tail, blockS (j + 1) (stepBuild j b) = blockS k base ++ tail ∧ IsChunked k base tail := by
  rcases hS with ⟨sTail, hsEq, hsChunk⟩
  have hr : 3 ≤ rParam j := by have := rParam_ge j; omega
  have hm : 2 ≤ mParam j := by have := mParam_ge j; omega
  have hd : 3 ≤ dParam j := by have := dParam_ge j; omega
  have hM : 2 ≤ M j := by have := M_ge j; omega
  have hL : 3 ≤ LParam j := by have := LParam_ge j; omega
  have hU : IsChunked k base (blockU j b) := (hb.rep (by omega)).append hA
  have hD : IsChunked k base (blockD j b) := by
    unfold blockD; rw [hsEq]; exact (hb.rep (by omega)).append_S hsChunk
  have hB : IsChunked k base (blockB j b) := (hU.rep (by omega)).append (hD.rep (by omega))
  have hBp : IsChunked k base (blockBp j b) := by
    unfold blockBp; rw [hsEq]
    exact (((hU.rep (by omega)).append (hD.rep (by omega))).append (hb.rep (by omega))).append_S hsChunk
  have hC : IsChunked k base (blockC j b) :=
    ((hB.rep (by omega)).append hBp).append hG
  have hEp : IsChunked k base (blockEp j b) := hC.rep (by omega)
  have hE : IsChunked k base (blockE j b) := by
    unfold blockE; rw [hsEq]; exact hEp.append_S hsChunk
  have hF : IsChunked k base (blockF j b) := (hE.rep (by omega)).append hEp
  have hSB : IsChunked k base (stepBuild j b) := (hF.rep (by omega)).append hb
  have hA1 : IsChunked k base (blockA (j + 1) (stepBuild j b)) := by
    rw [blockA_stepBuild j hb_len]
    exact (((hE.rep (by omega)).append hEp).append (hF.rep (by omega))).append hb
  have hFront : IsChunked k base
      (rep (rParam j - 2) b ++ blockA j b ++
       rep (mParam j - 1) (blockU j b) ++ rep (mParam j) (blockD j b) ++
       rep (dParam j - 2) (blockB j b) ++ blockBp j b ++ blockG j b ++
       rep (M j - 1) (blockC j b)) :=
    (((((((hb.rep (m := rParam j - 2) (by omega)).append hA).append
      (hU.rep (m := mParam j - 1) (by omega))).append
      (hD.rep (m := mParam j) (by omega))).append
      (hB.rep (m := dParam j - 2) (by omega))).append hBp).append hG).append
      (hC.rep (m := M j - 1) (by omega))
  have hG1 : IsChunked k base (blockG (j + 1) (stepBuild j b)) := by
    rw [blockG_stepBuild j hb_len]
    have h1 : IsChunked k base
        (rep (rParam j - 2) b ++ blockA j b ++
         rep (mParam j - 1) (blockU j b) ++ rep (mParam j) (blockD j b) ++
         rep (dParam j - 2) (blockB j b) ++ blockBp j b ++ blockG j b ++
         rep (M j - 1) (blockC j b) ++ blockS j b) := by
      rw [hsEq]; exact hFront.append_S hsChunk
    exact (((h1.append (hE.rep (m := LParam j - 2) (by omega))).append hEp).append
      (hF.rep (m := M j - 1) (by omega))).append hb
  refine ⟨hSB, hA1, hG1, ?_⟩
  refine ⟨sTail ++ (rep (rParam j - 2) b ++ blockA j b ++
      rep (mParam j - 1) (blockU j b) ++ rep (mParam j) (blockD j b) ++
      rep (dParam j - 2) (blockB j b) ++ blockBp j b ++ blockG j b ++
      rep (M j - 1) (blockC j b) ++ b), ?_, hsChunk.append (hFront.append hb)⟩
  rw [blockS_stepBuild j hb_len, hsEq, List.append_assoc]

/-- Generic iterated stepBuild starting from any base of length Q (k + 1). -/
def iterBuild {α : Type*} (k : ℕ) (base : List α) : ℕ → List α
  | 0 => base
  | n + 1 => stepBuild (k + n) (iterBuild k base n)

lemma iterBuild_length {α : Type*} (k : ℕ) {base : List α} (hb : base.length = Q (k + 1)) (n : ℕ) :
    (iterBuild k base n).length = Q (k + 1 + n) := by
  induction n with
  | zero => simpa [iterBuild] using hb
  | succ n ih =>
    rw [iterBuild]
    have h := stepBuild_length (k + n) (show (iterBuild k base n).length = Q (k + n + 1) by
      rw [ih]; congr 1; omega)
    rw [h]; congr 1; omega

lemma iterBuild_isChunked_all {α : Type*} (k : ℕ) {base : List α} (hb : base.length = Q (k + 1)) :
    ∀ n : ℕ, 1 ≤ n →
      IsChunked k base (iterBuild k base n) ∧
      IsChunked k base (blockA (k + n) (iterBuild k base n)) ∧
      IsChunked k base (blockG (k + n) (iterBuild k base n)) ∧
      ∃ tail, blockS (k + n) (iterBuild k base n) = blockS k base ++ tail ∧ IsChunked k base tail := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    simpa [iterBuild] using isChunked_base_blocks k hb
  | succ m ih =>
    rcases ih with ⟨hb', hA', hG', hS'⟩
    have hlen : (iterBuild k base (m + 1)).length = Q (k + (m + 1) + 1) := by
      rw [iterBuild_length k hb]; congr 1; omega
    have hres := isChunked_step_blocks k (k + (m + 1)) hlen hb' hA' hG' hS'
    have hEq : k + (m + 1) + 1 = k + (m + 1 + 1) := by omega
    rw [iterBuild]
    simpa only [hEq] using hres

lemma rhoStep_eq_iterBuild (k n : ℕ) :
    rhoStep k n = iterBuild k (List.range (Q (k + 1))) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rhoStep, iterBuild, ih]

lemma wList_eq_iterBuild (k n : ℕ) :
    wList (k + 1 + n) = iterBuild k (wList (k + 1)) n := by
  induction n with
  | zero => simp [iterBuild]
  | succ n ih =>
    rw [show k + 1 + (n + 1) = (k + n) + 2 by omega, wList, iterBuild]
    congr 1
    simpa only [show k + n + 1 = k + 1 + n by omega] using ih

lemma rhoStep_isChunked (k n : ℕ) (hn : 1 ≤ n) :
    IsChunked k (List.range (Q (k + 1))) (rhoStep k n) := by
  rw [rhoStep_eq_iterBuild]
  exact (iterBuild_isChunked_all k List.length_range n hn).1

lemma wList_isChunked (k n : ℕ) (hn : 1 ≤ n) :
    IsChunked k (wList (k + 1)) (wList (k + 1 + n)) := by
  rw [wList_eq_iterBuild]
  exact (iterBuild_isChunked_all k (wList_length (k + 1)) n hn).1

lemma glitch_length_lt {α : Type*} (k : ℕ) {base g : List α} (hb : base.length = Q (k + 1))
    (hg : IsGlitch k base g ∨ g = blockS k base ++ blockG k base ++ base) :
    g.length < 3 * Q (k + 1) := by
  have hd := dParam_lt_Q_succ k
  have he := eParam_lt_dParam k
  have h2d : 2 * dParam k < Q (k + 1) := by
    rw [← M_mul_dParam k]
    have hM := M_ge k
    have hd1 := dParam_ge k
    nlinarith
  have hA := blockA_length k hb
  have hS := blockS_length k hb
  have hG := blockG_length k hb
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl
  · omega
  · omega
  · simp only [List.length_append, hS, hG]; omega
  · simp only [List.length_append, hS, hG]; omega
  · simp only [List.length_append, hS, hG, hb]; omega
  · simp only [List.length_append, hS, hG, hb]; omega

/-- Window structure lemma: any window of length <= 50 * Q(k+1) in a chunked list meets at most one glitch. -/
lemma isRawChunked_window {α : Type*} (k : ℕ) {base : List α} (hb : base.length = Q (k + 1))
    (gEnd : List α) (hgEnd : IsGlitch k base gEnd ∨ gEnd = blockS k base ++ blockG k base ++ base)
    (a₀ : ℕ) (mid : List (List α × ℕ)) (ha₀ : 60 ≤ a₀)
    (hmid : ∀ p ∈ mid, IsGlitch k base p.1 ∧ 60 ≤ p.2)
    (pos W : ℕ) (hW : W ≤ 50 * Q (k + 1))
    (hpos : pos + W ≤ (rep a₀ base ++ (mid.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd).length)
    (d : α) :
    ∃ (b₁ b₂ u₁ u₂ off : ℕ) (g : List α),
      b₁ ≤ b₂ ∧ b₂ ≤ W ∧ b₂ - b₁ < 3 * Q (k + 1) ∧
      (IsGlitch k base g ∨ g = blockS k base ++ blockG k base ++ base) ∧
      (∀ s < b₁, (rep a₀ base ++ (mid.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd).getD (pos + s) d =
        base.getD ((u₁ + s) % Q (k + 1)) d) ∧
      (0 < b₁ → b₁ < b₂ → (u₁ + b₁) % Q (k + 1) = 0) ∧
      (∀ s, b₁ ≤ s → s < b₂ →
        (rep a₀ base ++ (mid.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd).getD (pos + s) d =
          g.getD (off + (s - b₁)) d) ∧
      (0 < b₁ → off = 0) ∧
      (b₂ < W → off + (b₂ - b₁) = g.length) ∧
      (∀ s, b₂ ≤ s → s < W →
        (rep a₀ base ++ (mid.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd).getD (pos + s) d =
          base.getD ((u₂ + (s - b₂)) % Q (k + 1)) d) ∧
      (b₂ < W → u₂ = 0) := by
  set q := Q (k + 1)
  have hq_pos : 0 < q := Q_pos (k + 1)
  induction mid generalizing a₀ pos with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.append_nil] at hpos ⊢
    have hA₀ : (rep a₀ base).length = a₀ * q := by rw [rep_length, hb]
    have hg_lt : gEnd.length < 3 * q := glitch_length_lt k hb hgEnd
    rw [List.length_append, hA₀] at hpos
    by_cases h1 : pos + W ≤ a₀ * q
    · refine ⟨W, W, pos, 0, 0, gEnd, le_rfl, le_rfl, by omega, hgEnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rw [getD_append_left _ _ _ (by rw [hA₀]; omega),
          getD_rep a₀ base d (by rw [hb]; omega), hb]
      · intro _ hlt; omega
      · intro s hge hlt; omega
      · intro _; rfl
      · intro hlt; omega
      · intro s hge hlt; omega
      · intro hlt; omega
    · by_cases h2 : pos < a₀ * q
      · refine ⟨a₀ * q - pos, W, pos, 0, 0, gEnd, by omega, le_rfl, by omega, hgEnd,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rw [getD_append_left _ _ _ (by rw [hA₀]; omega),
            getD_rep a₀ base d (by rw [hb]; omega), hb]
        · intro _ _
          rw [show pos + (a₀ * q - pos) = a₀ * q by omega, Nat.mul_mod_left]
        · intro s hge hlt
          rw [getD_append_right _ _ _ (by rw [hA₀]; omega), hA₀, zero_add]
          congr 1; omega
        · intro _; rfl
        · intro hlt; omega
        · intro s hge hlt; omega
        · intro hlt; omega
      · refine ⟨0, W, 0, 0, pos - a₀ * q, gEnd, Nat.zero_le _, le_rfl, by omega, hgEnd,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs; omega
        · intro hlt; omega
        · intro s _ hlt
          rw [getD_append_right _ _ _ (by rw [hA₀]; omega), hA₀]
          congr 1; omega
        · intro hlt; omega
        · intro hlt; omega
        · intro s hge hlt; omega
        · intro hlt; omega
  | cons hd tl ih =>
    rcases hd with ⟨g₁, a₁⟩
    have hg₁ : IsGlitch k base g₁ := (hmid (g₁, a₁) (by simp)).1
    have ha₁ : 60 ≤ a₁ := (hmid (g₁, a₁) (by simp)).2
    have htl : ∀ p ∈ tl, IsGlitch k base p.1 ∧ 60 ≤ p.2 := fun p hp => hmid p (by simp [hp])
    have hg₁_lt : g₁.length < 3 * q := glitch_length_lt k hb (Or.inl hg₁)
    have hA₀ : (rep a₀ base).length = a₀ * q := by rw [rep_length, hb]
    have hA₁ : (rep a₁ base).length = a₁ * q := by rw [rep_length, hb]
    have ha₁q : 60 * q ≤ a₁ * q := Nat.mul_le_mul_right q ha₁
    have hL_eq : rep a₀ base ++ (((g₁, a₁) :: tl).map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd =
        rep a₀ base ++ g₁ ++ (rep a₁ base ++ (tl.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd) := by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [hL_eq] at hpos ⊢
    set rest := (tl.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd
    by_cases h1 : pos + W ≤ a₀ * q
    · refine ⟨W, W, pos, 0, 0, g₁, le_rfl, le_rfl, by omega, Or.inl hg₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rw [List.append_assoc, getD_append_left _ _ _ (by rw [hA₀]; omega),
          getD_rep a₀ base d (by rw [hb]; omega), hb]
      · intro _ hlt; omega
      · intro s hge hlt; omega
      · intro _; rfl
      · intro hlt; omega
      · intro s hge hlt; omega
      · intro hlt; omega
    · by_cases h2 : pos < a₀ * q
      · by_cases h3 : pos + W ≤ a₀ * q + g₁.length
        · refine ⟨a₀ * q - pos, W, pos, 0, 0, g₁, by omega, le_rfl, by omega, Or.inl hg₁,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro s hs
            rw [List.append_assoc, getD_append_left _ _ _ (by rw [hA₀]; omega),
              getD_rep a₀ base d (by rw [hb]; omega), hb]
          · intro _ _
            rw [show pos + (a₀ * q - pos) = a₀ * q by omega, Nat.mul_mod_left]
          · intro s hge hlt
            rw [getD_append_left _ _ _ (by rw [List.length_append, hA₀]; omega),
              getD_append_right _ _ _ (by rw [hA₀]; omega), hA₀, zero_add]
            congr 1; omega
          · intro _; rfl
          · intro hlt; omega
          · intro s hge hlt; omega
          · intro hlt; omega
        · refine ⟨a₀ * q - pos, a₀ * q + g₁.length - pos, pos, 0, 0, g₁, by omega, by omega,
            by omega, Or.inl hg₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro s hs
            rw [List.append_assoc, getD_append_left _ _ _ (by rw [hA₀]; omega),
              getD_rep a₀ base d (by rw [hb]; omega), hb]
          · intro _ _
            rw [show pos + (a₀ * q - pos) = a₀ * q by omega, Nat.mul_mod_left]
          · intro s hge hlt
            rw [getD_append_left _ _ _ (by rw [List.length_append, hA₀]; omega),
              getD_append_right _ _ _ (by rw [hA₀]; omega), hA₀, zero_add]
            congr 1; omega
          · intro _; rfl
          · intro _; omega
          · intro s hge hlt
            have hge' : (rep a₀ base ++ g₁).length ≤ pos + s := by
              rw [List.length_append, hA₀]; omega
            have hlt_a₁ : pos + s - (rep a₀ base ++ g₁).length < a₁ * q := by
              rw [List.length_append, hA₀]; omega
            rw [getD_append_right _ _ _ hge', List.append_assoc,
              getD_append_left _ _ _ (by rw [hA₁]; exact hlt_a₁),
              getD_rep a₁ base d (by rw [hb]; exact hlt_a₁), hb, zero_add]
            congr 2; rw [List.length_append, hA₀]; omega
          · intro _; rfl
      · by_cases h3 : pos < a₀ * q + g₁.length
        · by_cases h4 : pos + W ≤ a₀ * q + g₁.length
          · refine ⟨0, W, 0, 0, pos - a₀ * q, g₁, Nat.zero_le _, le_rfl, by omega, Or.inl hg₁,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro s hs; omega
            · intro hlt; omega
            · intro s _ hlt
              rw [getD_append_left _ _ _ (by rw [List.length_append, hA₀]; omega),
                getD_append_right _ _ _ (by rw [hA₀]; omega), hA₀]
              congr 1; omega
            · intro hlt; omega
            · intro hlt; omega
            · intro s hge hlt; omega
            · intro hlt; omega
          · refine ⟨0, a₀ * q + g₁.length - pos, 0, 0, pos - a₀ * q, g₁, Nat.zero_le _, by omega,
              by omega, Or.inl hg₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro s hs; omega
            · intro hlt; omega
            · intro s _ hlt
              rw [getD_append_left _ _ _ (by rw [List.length_append, hA₀]; omega),
                getD_append_right _ _ _ (by rw [hA₀]; omega), hA₀]
              congr 1; omega
            · intro hlt; omega
            · intro _; omega
            · intro s hge hlt
              have hge' : (rep a₀ base ++ g₁).length ≤ pos + s := by
                rw [List.length_append, hA₀]; omega
              have hlt_a₁ : pos + s - (rep a₀ base ++ g₁).length < a₁ * q := by
                rw [List.length_append, hA₀]; omega
              rw [getD_append_right _ _ _ hge', List.append_assoc,
                getD_append_left _ _ _ (by rw [hA₁]; exact hlt_a₁),
                getD_rep a₁ base d (by rw [hb]; exact hlt_a₁), hb, zero_add]
              congr 2; rw [List.length_append, hA₀]; omega
            · intro _; rfl
        · -- Window starts at or after a₀ * q + g₁.length: recurse on tl
          have hge_pre : (rep a₀ base ++ g₁).length ≤ pos := by
            rw [List.length_append, hA₀]; omega
          have hpos' : (pos - (rep a₀ base ++ g₁).length) + W ≤
              (rep a₁ base ++ (tl.map (fun p => p.1 ++ rep p.2 base)).flatten ++ gEnd).length := by
            rw [List.length_append] at hpos; omega
          obtain ⟨b₁, b₂, u₁, u₂, off, g, hb₁₂, hb₂W, hgap, hg, hL1, hmod1, hMid, hoff0, hoffEnd, hL2, hu₂0⟩ :=
            ih a₁ ha₁ htl (pos - (rep a₀ base ++ g₁).length) hpos'
          refine ⟨b₁, b₂, u₁, u₂, off, g, hb₁₂, hb₂W, hgap, hg, ?_, hmod1, ?_, hoff0, hoffEnd, ?_, hu₂0⟩
          · intro s hs
            rw [getD_append_right _ _ _ (by omega), show pos + s - (rep a₀ base ++ g₁).length =
              (pos - (rep a₀ base ++ g₁).length) + s by omega]
            exact hL1 s hs
          · intro s hge hlt
            rw [getD_append_right _ _ _ (by omega), show pos + s - (rep a₀ base ++ g₁).length =
              (pos - (rep a₀ base ++ g₁).length) + s by omega]
            exact hMid s hge hlt
          · intro s hge hlt
            rw [getD_append_right _ _ _ (by omega), show pos + s - (rep a₀ base ++ g₁).length =
              (pos - (rep a₀ base ++ g₁).length) + s by omega]
            exact hL2 s hge hlt

lemma isChunked_window {α : Type*} (k : ℕ) {base l : List α} (hb : base.length = Q (k + 1))
    (hl : IsChunked k base l) (pos W : ℕ) (hW : W ≤ 50 * Q (k + 1)) (hpos : pos + W ≤ l.length) (d : α) :
    ∃ (b₁ b₂ u₁ u₂ off : ℕ) (g : List α),
      b₁ ≤ b₂ ∧ b₂ ≤ W ∧ b₂ - b₁ < 3 * Q (k + 1) ∧
      (IsGlitch k base g ∨ g = blockS k base ++ blockG k base ++ base) ∧
      (∀ s < b₁, l.getD (pos + s) d = base.getD ((u₁ + s) % Q (k + 1)) d) ∧
      (0 < b₁ → b₁ < b₂ → (u₁ + b₁) % Q (k + 1) = 0) ∧
      (∀ s, b₁ ≤ s → s < b₂ → l.getD (pos + s) d = g.getD (off + (s - b₁)) d) ∧
      (0 < b₁ → off = 0) ∧
      (b₂ < W → off + (b₂ - b₁) = g.length) ∧
      (∀ s, b₂ ≤ s → s < W → l.getD (pos + s) d = base.getD ((u₂ + (s - b₂)) % Q (k + 1)) d) ∧
      (b₂ < W → u₂ = 0) := by
  rcases hl with ⟨a₀, mid, ha₀, hmid, rfl⟩
  exact isRawChunked_window k hb _ (Or.inr rfl) a₀ mid ha₀ hmid pos W hW hpos d

lemma isChunked_window_contains_double {α : Type*} (k : ℕ) {base l : List α}
    (hb : base.length = Q (k + 1)) (hl : IsChunked k base l)
    (pos : ℕ) (hpos : pos + 10 * Q (k + 1) ≤ l.length) (d : α) :
    ∃ u : ℕ, u + 2 * Q (k + 1) ≤ 10 * Q (k + 1) ∧
      ∀ r < 2 * Q (k + 1), l.getD (pos + u + r) d = (base ++ base).getD r d := by
  set q := Q (k + 1)
  have hq : 0 < q := Q_pos (k + 1)
  obtain ⟨b₁, b₂, u₁, u₂, _, _, hb₁₂, hb₂W, hgap, _, hL1, _, _, _, _, hL2, _⟩ :=
    isChunked_window k hb hl pos (10 * q) (by omega) hpos d
  have hget_double : ∀ r < 2 * q, (base ++ base).getD r d = base.getD (r % q) d := by
    intro r hr
    by_cases hlt : r < q
    · rw [getD_append_left _ _ _ (by rw [hb]; exact hlt), Nat.mod_eq_of_lt hlt]
    · rw [getD_append_right _ _ _ (by rw [hb]; omega), hb]
      congr 1
      rw [← Nat.mod_eq_of_lt (by omega : r - q < q), ← Nat.add_mod_right (r - q) q,
        Nat.sub_add_cancel (by omega)]
  by_cases hleft : 3 * q ≤ b₁
  · set sh := (q - u₁ % q) % q
    have hsh_lt : sh < q := Nat.mod_lt _ hq
    refine ⟨sh, by omega, fun r hr => ?_⟩
    rw [add_assoc, hL1 (sh + r) (by omega), hget_double r hr]
    congr 1
    have h0 : (u₁ + sh) % q = 0 := by
      have hu : u₁ % q < q := Nat.mod_lt _ hq
      by_cases h0 : u₁ % q = 0
      · dsimp only [sh]; rw [h0, Nat.sub_zero, Nat.mod_self, add_zero, h0]
      · dsimp only [sh]; rw [Nat.mod_eq_of_lt (by omega : q - u₁ % q < q)]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q - u₁ % q < q),
          show u₁ % q + (q - u₁ % q) = q by omega, Nat.mod_self]
    rw [← add_assoc, Nat.add_mod, h0, zero_add, Nat.mod_mod]
  · have hright : 3 * q ≤ 10 * q - b₂ := by omega
    set sh := (q - u₂ % q) % q
    have hsh_lt : sh < q := Nat.mod_lt _ hq
    refine ⟨b₂ + sh, by omega, fun r hr => ?_⟩
    rw [add_assoc, hL2 (b₂ + sh + r) (by omega) (by omega), hget_double r hr]
    congr 1
    have h0 : (u₂ + sh) % q = 0 := by
      have hu : u₂ % q < q := Nat.mod_lt _ hq
      by_cases h0 : u₂ % q = 0
      · dsimp only [sh]; rw [h0, Nat.sub_zero, Nat.mod_self, add_zero, h0]
      · dsimp only [sh]; rw [Nat.mod_eq_of_lt (by omega : q - u₂ % q < q)]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q - u₂ % q < q),
          show u₂ % q + (q - u₂ % q) = q by omega, Nat.mod_self]
    rw [show u₂ + (b₂ + sh + r - b₂) = (u₂ + sh) + r by omega, Nat.add_mod, h0, zero_add, Nat.mod_mod]

/-! ### Limit sequence xStar, limit index map rhoLim, and minimal subshift X -/

lemma lt_Q_succ (n : ℕ) : n < Q (n + 1) := by
  have hE : n < E (n + 1) := by
    induction n with
    | zero => unfold E; omega
    | succ n ih => unfold E; omega
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ < 2 ^ E (n + 1) := Nat.pow_lt_pow_right (by norm_num) hE

lemma getD_double_mod {α : Type*} {l : List α} {q : ℕ} (hl : l.length = q) (hq : 0 < q)
    (t : ℤ) (hlo : -(q : ℤ) ≤ t) (hhi : t < (q : ℤ)) (d : α) :
    (l ++ l).getD (t + (q : ℤ)).toNat d = l.getD (t % (q : ℤ)).toNat d := by
  by_cases ht : 0 ≤ t
  · have hge : q ≤ (t + (q : ℤ)).toNat := by omega
    rw [getD_append_right _ _ _ (by rw [hl]; exact hge), hl]
    congr 1
    have hmod : t % (q : ℤ) = t := Int.emod_eq_of_lt ht hhi
    rw [hmod]; omega
  · have hlt : (t + (q : ℤ)).toNat < q := by omega
    rw [getD_append_left _ _ _ (by rw [hl]; exact hlt)]
    congr 1
    have hmod : t % (q : ℤ) = t + (q : ℤ) := by
      have h1 : (t + (q : ℤ)) % (q : ℤ) = t + (q : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← Int.add_emod_right t (q : ℤ), h1]
    rw [hmod]

/-- Stage-k periodic approximation to xStar. -/
def xApprox (k : ℕ) (t : ℤ) : Fin 2 :=
  (wList k).getD (t % (Q k : ℤ)).toNat 0

lemma xApprox_succ (j : ℕ) (t : ℤ) (hlo : -(Q (j + 1) : ℤ) ≤ t) (hhi : t < (Q (j + 1) : ℤ)) :
    xApprox (j + 2) t = xApprox (j + 1) t := by
  unfold xApprox
  rw [wList]
  have hQ12 : Q (j + 1) ≤ Q (j + 2) := Q_mono (Nat.le_succ _)
  by_cases ht : 0 ≤ t
  · have hm1 : t % (Q (j + 1) : ℤ) = t := Int.emod_eq_of_lt ht hhi
    have hm2 : t % (Q (j + 2) : ℤ) = t := Int.emod_eq_of_lt ht (by omega)
    rw [hm1, hm2]
    exact stepBuild_getD_front j (wList_length (j + 1)) (by omega) 0
  · have hm1 : t % (Q (j + 1) : ℤ) = t + (Q (j + 1) : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hm2 : t % (Q (j + 2) : ℤ) = t + (Q (j + 2) : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm1, hm2, stepBuild_getD_back j (wList_length (j + 1)) (by omega) 0]
    congr 1; omega

lemma xApprox_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) {t : ℤ}
    (hlo : -(Q k₁ : ℤ) ≤ t) (hhi : t < (Q k₁ : ℤ)) :
    xApprox k₂ t = xApprox k₁ t := by
  induction hle with
  | refl => rfl
  | @step m hle' ih =>
    have hQm : Q k₁ ≤ Q m := Q_mono hle'
    have hm1 : 1 ≤ m := le_trans hk₁ hle'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hstep : xApprox (j + 2) t = xApprox (j + 1) t :=
      xApprox_succ j t (by omega) (by omega)
    exact hstep.trans ih

/-- The two-sided limit binary sequence xStar : Z -> Fin 2. -/
def xStar (t : ℤ) : Fin 2 := xApprox (t.natAbs + 1) t

lemma xStar_eq_xApprox {k : ℕ} (hk : 1 ≤ k) {t : ℤ}
    (hlo : -(Q k : ℤ) ≤ t) (hhi : t < (Q k : ℤ)) :
    xStar t = xApprox k t := by
  unfold xStar
  set m := max k (t.natAbs + 1)
  have h1 : xApprox m t = xApprox k t := xApprox_mono hk (le_max_left _ _) hlo hhi
  have ht_lt : t.natAbs < Q (t.natAbs + 1) := lt_Q_succ t.natAbs
  have h2 : xApprox m t = xApprox (t.natAbs + 1) t :=
    xApprox_mono (by omega : 1 ≤ t.natAbs + 1) (le_max_right _ _) (by omega) (by omega)
  exact h2.symm.trans h1

/-- Stage-n approximation to the limit index map rhoLim j. -/
def rhoApprox (j n : ℕ) (t : ℤ) : ℕ :=
  (rhoStep j n).getD (t % (Q (j + 1 + n) : ℤ)).toNat 0

lemma rhoApprox_succ (j n : ℕ) (t : ℤ)
    (hlo : -(Q (j + 1 + n) : ℤ) ≤ t) (hhi : t < (Q (j + 1 + n) : ℤ)) :
    rhoApprox j (n + 1) t = rhoApprox j n t := by
  unfold rhoApprox
  rw [rhoStep]
  have hEq1 : j + 1 + n = j + n + 1 := by omega
  have hEq2 : j + 1 + (n + 1) = j + n + 2 := by omega
  have hlen : (rhoStep j n).length = Q (j + n + 1) := by rw [rhoStep_length, hEq1]
  have hQ12 : Q (j + n + 1) ≤ Q (j + n + 2) := Q_mono (Nat.le_succ _)
  rw [hEq1] at hlo hhi ⊢
  rw [hEq2]
  by_cases ht : 0 ≤ t
  · have hm1 : t % (Q (j + n + 1) : ℤ) = t := Int.emod_eq_of_lt ht hhi
    have hm2 : t % (Q (j + n + 2) : ℤ) = t := Int.emod_eq_of_lt ht (by omega)
    rw [hm1, hm2]
    exact stepBuild_getD_front (j + n) hlen (by omega) 0
  · have hm1 : t % (Q (j + n + 1) : ℤ) = t + (Q (j + n + 1) : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hm2 : t % (Q (j + n + 2) : ℤ) = t + (Q (j + n + 2) : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm1, hm2, stepBuild_getD_back (j + n) hlen (by omega) 0]
    congr 1; omega

lemma rhoApprox_mono (j : ℕ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {t : ℤ}
    (hlo : -(Q (j + 1 + n₁) : ℤ) ≤ t) (hhi : t < (Q (j + 1 + n₁) : ℤ)) :
    rhoApprox j n₂ t = rhoApprox j n₁ t := by
  induction hle with
  | refl => rfl
  | @step m hle' ih =>
    have hQm : Q (j + 1 + n₁) ≤ Q (j + 1 + m) := Q_mono (Nat.add_le_add_left hle' (j + 1))
    exact (rhoApprox_succ j m t (by omega) (by omega)).trans ih

/-- The limit index map rhoLim j : Z -> [0, Q (j + 1)). -/
def rhoLim (j : ℕ) (t : ℤ) : ℕ := rhoApprox j (t.natAbs + 1) t

lemma rhoLim_eq_rhoApprox {j n : ℕ} {t : ℤ}
    (hlo : -(Q (j + 1 + n) : ℤ) ≤ t) (hhi : t < (Q (j + 1 + n) : ℤ)) :
    rhoLim j t = rhoApprox j n t := by
  unfold rhoLim
  set m := max n (t.natAbs + 1)
  have h1 := rhoApprox_mono j (t := t) (le_max_left n (t.natAbs + 1)) hlo hhi
  have ht_lt : t.natAbs < Q (j + 1 + (t.natAbs + 1)) :=
    lt_of_lt_of_le (lt_Q_succ t.natAbs) (Q_mono (by omega))
  have h2 := rhoApprox_mono j (t := t) (le_max_right n (t.natAbs + 1)) (by omega) (by omega)
  exact h2.symm.trans h1

lemma rhoLim_lt (j : ℕ) (t : ℤ) : rhoLim j t < Q (j + 1) := by
  unfold rhoLim rhoApprox
  set n := t.natAbs + 1
  have hq : 0 < Q (j + 1 + n) := Q_pos _
  have hidx : (t % (Q (j + 1 + n) : ℤ)).toNat < (rhoStep j n).length := by
    rw [rhoStep_length]
    have h1 := Int.emod_nonneg t (show (Q (j + 1 + n) : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < Q (j + 1 + n) by omega)
    omega
  rw [List.getD_eq_getElem _ _ hidx]
  exact rhoStep_mem_lt j n (List.getElem_mem hidx)

lemma xStar_eq_wList_rhoLim (j : ℕ) (t : ℤ) :
    xStar t = (wList (j + 1)).getD (rhoLim j t) 0 := by
  set n := t.natAbs + 1
  have ht_lt : t.natAbs < Q (j + 1 + n) := lt_of_lt_of_le (lt_Q_succ t.natAbs) (Q_mono (by omega))
  rw [xStar_eq_xApprox (k := j + 1 + n) (by omega) (by omega) (by omega),
    rhoLim_eq_rhoApprox (n := n) (by omega) (by omega)]
  unfold xApprox rhoApprox
  rw [wList_eq_map_rhoStep j n]
  have hidx : (t % (Q (j + 1 + n) : ℤ)).toNat < (rhoStep j n).length := by
    rw [rhoStep_length]
    have hq := Q_pos (j + 1 + n)
    have h1 := Int.emod_nonneg t (show (Q (j + 1 + n) : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < Q (j + 1 + n) by omega)
    omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map,
    ← List.getD_eq_getElem (rhoStep j n) 0 hidx]

/-- Limit tracking bound: SHomeo^t (0, 0) is within (1/2)^(j+5) of TMap(j+1)^[rhoLim j t] (0, 0). -/
lemma rhoLim_track (j : ℕ) (t : ℤ) :
    dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0))
      ((TMap (j + 1))^[rhoLim j t] (0, 0)) ≤ (1 / 2 : ℝ) ^ (j + 5) := by
  set p := (TMap (j + 1))^[rhoLim j t] (0, 0)
  have htend : Filter.Tendsto
      (fun n : ℕ => (TMap (j + 1 + n))^[(t % (Q (j + 1 + n) : ℤ)).toNat] (0, 0))
      Filter.atTop (nhds (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0))) := by
    have hshift : Filter.Tendsto (fun n : ℕ => j + 1 + n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    exact (tendsto_TMap_zpow_zero t).comp hshift
  have hdist_tend : Filter.Tendsto
      (fun n : ℕ => dist ((TMap (j + 1 + n))^[(t % (Q (j + 1 + n) : ℤ)).toNat] (0, 0)) p)
      Filter.atTop (nhds (dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0)) p)) :=
    ((continuous_id.dist continuous_const).tendsto _).comp htend
  refine le_of_tendsto hdist_tend ?_
  rw [Filter.eventually_atTop]
  refine ⟨t.natAbs + 1, fun n hn => ?_⟩
  have ht_lt : t.natAbs < Q (j + 1 + n) :=
    lt_of_lt_of_le (lt_Q_succ t.natAbs) (Q_mono (by omega))
  have hrho : rhoLim j t = (rhoStep j n).getD (t % (Q (j + 1 + n) : ℤ)).toNat 0 :=
    rhoLim_eq_rhoApprox (by omega) (by omega)
  have hidx : (t % (Q (j + 1 + n) : ℤ)).toNat < Q (j + 1 + n) := by
    have hq := Q_pos (j + 1 + n)
    have h1 := Int.emod_nonneg t (show (Q (j + 1 + n) : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < Q (j + 1 + n) by omega)
    omega
  dsimp only [p]
  rw [hrho]
  exact rhoStep_track j n (t % (Q (j + 1 + n) : ℤ)).toNat hidx

/-- The two-sided subshift X := closure of the orbit of xStar. -/
def X : Set (ℤ → Fin 2) :=
  closure (Set.range fun n : ℤ => (OMA.S_mo_361055.shift 2 ^ n) xStar)

lemma shift_zpow_apply (n : ℤ) (x : ℤ → Fin 2) (i : ℤ) :
    (OMA.S_mo_361055.shift 2 ^ n) x i = x (i + n) := by
  induction n using Int.induction_on generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    change x ((i + (n : ℤ)) + 1) = x (i + ((n : ℤ) + 1))
    rw [add_assoc]
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    change x ((i + (-(n : ℤ))) - 1) = x (i + (-(n : ℤ) - 1))
    congr 1; ring

lemma shift_continuous : Continuous (OMA.S_mo_361055.shift 2 : (ℤ → Fin 2) → (ℤ → Fin 2)) :=
  continuous_pi fun i => continuous_apply (i + 1)

lemma shift_symm_continuous :
    Continuous ((OMA.S_mo_361055.shift 2).symm : (ℤ → Fin 2) → (ℤ → Fin 2)) :=
  continuous_pi fun i => continuous_apply (i - 1)

lemma shift_zpow_continuous (n : ℤ) :
    Continuous ((OMA.S_mo_361055.shift 2 ^ n : Equiv.Perm (ℤ → Fin 2)) : (ℤ → Fin 2) → (ℤ → Fin 2)) :=
  continuous_pi fun i => by
    have h : (fun x : ℤ → Fin 2 => (OMA.S_mo_361055.shift 2 ^ n) x i) = fun x => x (i + n) := by
      funext x; exact shift_zpow_apply n x i
    rw [h]; exact continuous_apply (i + n)

lemma X_shift_invariant {x : ℤ → Fin 2} (hx : x ∈ X) :
    OMA.S_mo_361055.shift 2 x ∈ X ∧ (OMA.S_mo_361055.shift 2).symm x ∈ X := by
  constructor
  · have hsub := image_closure_subset_closure_image shift_continuous
      (s := Set.range fun n : ℤ => (OMA.S_mo_361055.shift 2 ^ n) xStar)
    refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n + 1, ?_⟩
    funext i
    dsimp only
    rw [shift_zpow_apply]
    change xStar (i + (n + 1)) = (OMA.S_mo_361055.shift 2 ^ n) xStar (i + 1)
    rw [shift_zpow_apply]; congr 1; ring
  · have hsub := image_closure_subset_closure_image shift_symm_continuous
      (s := Set.range fun n : ℤ => (OMA.S_mo_361055.shift 2 ^ n) xStar)
    refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n - 1, ?_⟩
    funext i
    dsimp only
    rw [shift_zpow_apply]
    change xStar (i + (n - 1)) = (OMA.S_mo_361055.shift 2 ^ n) xStar (i - 1)
    rw [shift_zpow_apply]; congr 1; ring

lemma X_shift_zpow_mem {x : ℤ → Fin 2} (hx : x ∈ X) (n : ℤ) :
    (OMA.S_mo_361055.shift 2 ^ n) x ∈ X := by
  induction n using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    have hEq : (OMA.S_mo_361055.shift 2 ^ ((n : ℤ) + 1)) x =
        OMA.S_mo_361055.shift 2 ((OMA.S_mo_361055.shift 2 ^ (n : ℤ)) x) := by
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    rw [hEq]; exact (X_shift_invariant ih).1
  | pred n ih =>
    have hEq : (OMA.S_mo_361055.shift 2 ^ (-(n : ℤ) - 1)) x =
        (OMA.S_mo_361055.shift 2).symm ((OMA.S_mo_361055.shift 2 ^ (-(n : ℤ))) x) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
    rw [hEq]; exact (X_shift_invariant ih).2

lemma isOpen_cylinder_box (x : ℤ → Fin 2) (a b : ℤ) :
    IsOpen {y : ℤ → Fin 2 | ∀ i : ℤ, a ≤ i → i < b → y i = x i} := by
  have hEq : {y : ℤ → Fin 2 | ∀ i : ℤ, a ≤ i → i < b → y i = x i} =
      ⋂ i ∈ Finset.Ico a b, (fun y : ℤ → Fin 2 => y i) ⁻¹' {x i} := by
    ext y; simp [Finset.mem_Ico]
  rw [hEq]
  exact isOpen_biInter_finset fun i _ =>
    (continuous_apply (A := fun _ : ℤ => Fin 2) i).isOpen_preimage ({x i} : Set (Fin 2)) (isOpen_discrete _)

lemma nhds_pi_contains_box (x : ℤ → Fin 2) {U : Set (ℤ → Fin 2)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ R : ℕ, {y : ℤ → Fin 2 | ∀ i : ℤ, -(R : ℤ) ≤ i → i < (R : ℤ) → y i = x i} ⊆ U := by
  have hmem : U ∈ nhds x := hU.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, hIfin, t, ht, hsub⟩
  set R : ℕ := (hIfin.toFinset.sup (fun i : ℤ => i.natAbs)) + 1
  refine ⟨R, fun y hy => hsub ?_⟩
  intro i hi
  have hi_mem : i ∈ hIfin.toFinset := hIfin.mem_toFinset.mpr hi
  have hle : i.natAbs ≤ hIfin.toFinset.sup (fun j : ℤ => j.natAbs) :=
    Finset.le_sup (f := fun j : ℤ => j.natAbs) hi_mem
  have heq : y i = x i := hy i (by omega) (by omega)
  rw [heq]
  exact mem_of_mem_nhds (ht i)

/-- Every length-(10 * Q(k+1)) window of xStar contains wList(k+1) ++ wList(k+1). -/
lemma xStar_window_contains_double (k : ℕ) (t : ℤ) :
    ∃ u : ℕ, u + 2 * Q (k + 1) ≤ 10 * Q (k + 1) ∧
      ∀ r < 2 * Q (k + 1), xStar (t + (u : ℤ) + (r : ℤ)) = (wList (k + 1) ++ wList (k + 1)).getD r 0 := by
  set q := Q (k + 1)
  set n := t.natAbs + 10 * q + 1
  have hn1 : 1 ≤ n := by omega
  have hQn_gt : t.natAbs + 10 * q < Q (k + 1 + n) :=
    lt_of_lt_of_le (lt_Q_succ (t.natAbs + 10 * q)) (Q_mono (by omega))
  set L := wList (k + 1 + n) ++ wList (k + 1 + n)
  have hchunk : IsChunked k (wList (k + 1)) L :=
    (wList_isChunked k n hn1).append (wList_isChunked k n hn1)
  have hLlen : L.length = 2 * Q (k + 1 + n) := by
    simp only [L, List.length_append, wList_length]; omega
  set pos := (t + (Q (k + 1 + n) : ℤ)).toNat
  have hpos_bound : pos + 10 * q ≤ L.length := by rw [hLlen]; omega
  obtain ⟨u, hu_le, hu_eq⟩ := isChunked_window_contains_double k (wList_length (k + 1)) hchunk pos hpos_bound 0
  refine ⟨u, hu_le, fun r hr => ?_⟩
  have hs_lo : -(Q (k + 1 + n) : ℤ) ≤ t + (u : ℤ) + (r : ℤ) := by omega
  have hs_hi : t + (u : ℤ) + (r : ℤ) < (Q (k + 1 + n) : ℤ) := by omega
  rw [xStar_eq_xApprox (k := k + 1 + n) (by omega) hs_lo hs_hi]
  unfold xApprox
  rw [← getD_double_mod (wList_length (k + 1 + n)) (Q_pos _) _ hs_lo hs_hi 0]
  have hidx : (t + (u : ℤ) + (r : ℤ) + (Q (k + 1 + n) : ℤ)).toNat = pos + u + r := by omega
  rw [hidx]
  exact hu_eq r hr

/-- X is a minimal subshift on Fin 2. -/
lemma X_isMinimalSubshift : OMA.S_mo_361055.IsMinimalSubshift 2 X := by
  refine ⟨⟨xStar, subset_closure ⟨0, by simp⟩⟩, isClosed_closure,
    fun x hx => X_shift_invariant hx, ?_⟩
  intro x hx
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨n, rfl⟩
    exact X_shift_zpow_mem hx n
  · -- First show xStar belongs to closure (orbit of x)
    have hxStar_mem : xStar ∈ closure (Set.range fun n : ℤ => (OMA.S_mo_361055.shift 2 ^ n) x) := by
      rw [_root_.mem_closure_iff]
      intro U hU hxStarU
      obtain ⟨R, hR⟩ := nhds_pi_contains_box xStar hU hxStarU
      set k := R
      set q := Q (k + 1)
      have hRq : R < q := lt_Q_succ R
      -- x is in closure(orbit of xStar), so match x on [0, 10*q) with some shift^t xStar
      have hbox_open := isOpen_cylinder_box x 0 (10 * q : ℤ)
      have hbox_mem : x ∈ {y : ℤ → Fin 2 | ∀ i : ℤ, 0 ≤ i → i < (10 * q : ℤ) → y i = x i} :=
        fun _ _ _ => rfl
      obtain ⟨_, hbox_y, ⟨t, rfl⟩⟩ := _root_.mem_closure_iff.mp hx _ hbox_open hbox_mem
      obtain ⟨u, hu_le, hu_eq⟩ := xStar_window_contains_double k t
      refine ⟨(OMA.S_mo_361055.shift 2 ^ ((u : ℤ) + (q : ℤ))) x, hR ?_, ⟨(u : ℤ) + (q : ℤ), rfl⟩⟩
      intro i hi_lo hi_hi
      rw [shift_zpow_apply]
      set r := (i + (q : ℤ)).toNat
      have hr_lt : r < 2 * q := by omega
      have hur_lo : (0 : ℤ) ≤ (u : ℤ) + (r : ℤ) := by omega
      have hur_hi : (u : ℤ) + (r : ℤ) < (10 * q : ℤ) := by omega
      have hcoord : i + ((u : ℤ) + (q : ℤ)) = (u : ℤ) + (r : ℤ) := by omega
      rw [hcoord]
      have hx_eq : (OMA.S_mo_361055.shift 2 ^ t) xStar ((u : ℤ) + (r : ℤ)) = x ((u : ℤ) + (r : ℤ)) :=
        hbox_y _ hur_lo hur_hi
      rw [← hx_eq, shift_zpow_apply, show (u : ℤ) + (r : ℤ) + t = t + (u : ℤ) + (r : ℤ) by ring,
        hu_eq r hr_lt]
      rw [xStar_eq_xApprox (k := k + 1) (by omega) (by omega) (by omega)]
      unfold xApprox
      exact getD_double_mod (wList_length (k + 1)) (Q_pos (k + 1)) i (by omega) (by omega) 0
    -- By shift-invariance of closure(orbit of x), the entire orbit of xStar lies in it
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨m, rfl⟩
    have hsub := image_closure_subset_closure_image (shift_zpow_continuous m)
      (s := Set.range fun n : ℤ => (OMA.S_mo_361055.shift 2 ^ n) x)
    refine closure_mono ?_ (hsub ⟨xStar, hxStar_mem, rfl⟩)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨m + n, ?_⟩
    dsimp only
    rw [zpow_add, Equiv.Perm.mul_apply]

/-! ### Section 5.5: Linear word complexity of X -/

/-- Length-n subword of l starting at index i. -/
def wordAt (l : List (Fin 2)) (i n : ℕ) : Fin n → Fin 2 :=
  fun r => l.getD (i + r.1) 0

/-- Finset of all contiguous length-n subwords of l. -/
def subwords (n : ℕ) (l : List (Fin 2)) : Finset (Fin n → Fin 2) :=
  (Finset.range (l.length + 1 - n)).image (fun i => wordAt l i n)

/-- Finset of length-n subwords of l₁ ++ l₂ crossing the boundary between l₁ and l₂. -/
def crossing (n : ℕ) (l₁ l₂ : List (Fin 2)) : Finset (Fin n → Fin 2) :=
  (Finset.Ico (l₁.length + 1 - n) l₁.length).image (fun i => wordAt (l₁ ++ l₂) i n)

lemma mem_subwords {n : ℕ} (_hn : 1 ≤ n) {l : List (Fin 2)} {w : Fin n → Fin 2} :
    w ∈ subwords n l ↔ ∃ i : ℕ, i + n ≤ l.length ∧ wordAt l i n = w := by
  simp only [subwords, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

lemma crossing_card_le (n : ℕ) (l₁ l₂ : List (Fin 2)) :
    (crossing n l₁ l₂).card ≤ n := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Ico]
  omega

lemma subwords_card_le {n : ℕ} (hn : 1 ≤ n) (l : List (Fin 2)) :
    (subwords n l).card ≤ l.length := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_range]
  omega

lemma subwords_append_subset {n : ℕ} (hn : 1 ≤ n) (l₁ l₂ : List (Fin 2)) :
    subwords n (l₁ ++ l₂) ⊆ subwords n l₁ ∪ subwords n l₂ ∪ crossing n l₁ l₂ := by
  intro w hw
  rw [mem_subwords hn] at hw
  rcases hw with ⟨i, hi, rfl⟩
  rw [List.length_append] at hi
  by_cases h1 : i + n ≤ l₁.length
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rw [mem_subwords hn]
    refine ⟨i, h1, ?_⟩
    funext r
    unfold wordAt
    exact (getD_append_left l₁ l₂ 0 (by omega)).symm
  · by_cases h2 : l₁.length ≤ i
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [mem_subwords hn]
      refine ⟨i - l₁.length, by omega, ?_⟩
      funext r
      unfold wordAt
      rw [getD_append_right l₁ l₂ 0 (by omega)]
      congr 1; omega
    · refine Finset.mem_union_right _ ?_
      simp only [crossing, Finset.mem_image, Finset.mem_Ico]
      exact ⟨i, ⟨by omega, by omega⟩, rfl⟩

lemma subwords_append_card_le {n : ℕ} (hn : 1 ≤ n) (l₁ l₂ : List (Fin 2)) :
    (subwords n (l₁ ++ l₂)).card ≤ (subwords n l₁).card + (subwords n l₂).card + n := by
  calc (subwords n (l₁ ++ l₂)).card
      ≤ (subwords n l₁ ∪ subwords n l₂ ∪ crossing n l₁ l₂).card :=
        Finset.card_le_card (subwords_append_subset hn l₁ l₂)
    _ ≤ (subwords n l₁ ∪ subwords n l₂).card + (crossing n l₁ l₂).card := Finset.card_union_le _ _
    _ ≤ (subwords n l₁).card + (subwords n l₂).card + n :=
        Nat.add_le_add (Finset.card_union_le _ _) (crossing_card_le n l₁ l₂)

lemma subwords_append_left_subset {n : ℕ} (hn : 1 ≤ n) (l₁ l₂ : List (Fin 2)) :
    subwords n l₁ ⊆ subwords n (l₁ ++ l₂) := by
  intro w hw
  rw [mem_subwords hn] at hw ⊢
  rcases hw with ⟨i, hi, rfl⟩
  refine ⟨i, by rw [List.length_append]; omega, ?_⟩
  funext r
  unfold wordAt
  exact getD_append_left l₁ l₂ 0 (by omega)

lemma subwords_append_right_subset {n : ℕ} (hn : 1 ≤ n) (l₁ l₂ : List (Fin 2)) :
    subwords n l₂ ⊆ subwords n (l₁ ++ l₂) := by
  intro w hw
  rw [mem_subwords hn] at hw ⊢
  rcases hw with ⟨i, hi, rfl⟩
  refine ⟨l₁.length + i, by rw [List.length_append]; omega, ?_⟩
  funext r
  unfold wordAt
  rw [getD_append_right l₁ l₂ 0 (by omega)]
  congr 1; omega

lemma subwords_drop_subset {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (l : List (Fin 2)) :
    subwords n (l.drop k) ⊆ subwords n l := by
  intro w hw
  rw [mem_subwords hn] at hw ⊢
  rcases hw with ⟨i, hi, rfl⟩
  rw [List.length_drop] at hi
  refine ⟨k + i, by omega, ?_⟩
  funext r
  unfold wordAt
  rw [getD_drop, add_assoc]

/-- Periodic words of length n generated by cyclic shifts of p. -/
def periodicWords (n : ℕ) (p : List (Fin 2)) : Finset (Fin n → Fin 2) :=
  (Finset.range p.length).image (fun j r => p.getD ((j + r.1) % p.length) 0)

lemma periodicWords_card_le (n : ℕ) (p : List (Fin 2)) :
    (periodicWords n p).card ≤ p.length :=
  Finset.card_image_le.trans (by rw [Finset.card_range])

lemma subwords_rep_subset_periodic {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {p : List (Fin 2)}
    (hp : 0 < p.length) :
    subwords n (rep m p) ⊆ periodicWords n p := by
  intro w hw
  rw [mem_subwords hn] at hw
  rcases hw with ⟨i, hi, rfl⟩
  rw [rep_length] at hi
  simp only [periodicWords, Finset.mem_image, Finset.mem_range]
  refine ⟨i % p.length, Nat.mod_lt i hp, ?_⟩
  funext r
  unfold wordAt
  rw [getD_rep m p 0 (by omega)]
  congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma subwords_rep_card_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {p : List (Fin 2)} (hp : 0 < p.length) :
    (subwords n (rep m p)).card ≤ p.length :=
  (Finset.card_le_card (subwords_rep_subset_periodic hn m hp)).trans (periodicWords_card_le n p)

lemma subwords_rep_subset_double {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {p : List (Fin 2)}
    (hnp : n ≤ p.length) :
    subwords n (rep m p) ⊆ subwords n (p ++ p) := by
  intro w hw
  rw [mem_subwords hn] at hw ⊢
  rcases hw with ⟨i, hi, rfl⟩
  rw [rep_length] at hi
  have hp : 0 < p.length := by omega
  refine ⟨i % p.length, by rw [List.length_append]; have := Nat.mod_lt i hp; omega, ?_⟩
  funext r
  unfold wordAt
  rw [getD_rep m p 0 (by omega)]
  have hlt : i % p.length < p.length := Nat.mod_lt i hp
  by_cases h1 : i % p.length + r.1 < p.length
  · rw [getD_append_left p p 0 h1]
    congr 1
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r.1 < p.length), Nat.mod_eq_of_lt h1]
  · rw [getD_append_right p p 0 (by omega)]
    congr 1
    have h2 : i % p.length + r.1 - p.length < p.length := by omega
    conv_rhs =>
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r.1 < p.length),
        show i % p.length + r.1 = (i % p.length + r.1 - p.length) + p.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]

/-- Clean version: subwords of (a₁ ++ a₂) ++ b decompose into left, right, and (a₂ ++ b). -/
lemma subwords_append_left_cut {n : ℕ} (hn : 1 ≤ n) {a₁ a₂ b : List (Fin 2)}
    (ha₂ : n ≤ a₂.length) :
    subwords n ((a₁ ++ a₂) ++ b) ⊆ subwords n (a₁ ++ a₂) ∪ subwords n (a₂ ++ b) := by
  intro w hw
  rw [mem_subwords hn] at hw
  rcases hw with ⟨i, hi, rfl⟩
  simp only [List.length_append] at hi
  by_cases h1 : i + n ≤ a₁.length + a₂.length
  · refine Finset.mem_union_left _ ?_
    rw [mem_subwords hn]
    refine ⟨i, by rw [List.length_append]; exact h1, ?_⟩
    funext r; unfold wordAt
    exact (getD_append_left (a₁ ++ a₂) b 0 (by rw [List.length_append]; omega)).symm
  · refine Finset.mem_union_right _ ?_
    rw [mem_subwords hn]
    refine ⟨i - a₁.length, by rw [List.length_append]; omega, ?_⟩
    funext r; unfold wordAt
    rw [List.append_assoc, getD_append_right a₁ (a₂ ++ b) 0 (by omega)]
    congr 1; omega

lemma subwords_append_right_cut {n : ℕ} (hn : 1 ≤ n) {a b₁ b₂ : List (Fin 2)}
    (hb₁ : n ≤ b₁.length) :
    subwords n (a ++ (b₁ ++ b₂)) ⊆ subwords n (a ++ b₁) ∪ subwords n (b₁ ++ b₂) := by
  intro w hw
  rw [mem_subwords hn] at hw
  rcases hw with ⟨i, hi, rfl⟩
  simp only [List.length_append] at hi
  by_cases h1 : i < a.length
  · refine Finset.mem_union_left _ ?_
    rw [mem_subwords hn]
    refine ⟨i, by rw [List.length_append]; omega, ?_⟩
    funext r; unfold wordAt
    rw [← List.append_assoc, getD_append_left (a ++ b₁) b₂ 0 (by rw [List.length_append]; omega)]
  · refine Finset.mem_union_right _ ?_
    rw [mem_subwords hn]
    refine ⟨i - a.length, by rw [List.length_append]; omega, ?_⟩
    funext r; unfold wordAt
    rw [getD_append_right a (b₁ ++ b₂) 0 (by omega)]
    congr 1; omega

/-- Master subword decomposition for any raw chunked list with runs >= m₀ and n <= (rep m₀ W).length. -/
lemma rawChunked_subwords_subset (j n m₀ : ℕ) (hn : 1 ≤ n) {W : List (Fin 2)}
    (hR0 : n ≤ (rep m₀ W).length) (gEnd : List (Fin 2))
    (a₀ : ℕ) (mid : List (List (Fin 2) × ℕ))
    (ha₀ : m₀ ≤ a₀) (hmid : ∀ p ∈ mid, IsGlitch j W p.1 ∧ m₀ ≤ p.2)
    (S : Finset (Fin n → Fin 2))
    (hrep : ∀ a, m₀ ≤ a → subwords n (rep a W) ⊆ S)
    (hEnd : subwords n (rep m₀ W ++ gEnd) ⊆ S)
    (hG : ∀ g, IsGlitch j W g → subwords n (rep m₀ W ++ g ++ rep m₀ W) ⊆ S) :
    subwords n (rep a₀ W ++ (mid.map (fun p => p.1 ++ rep p.2 W)).flatten ++ gEnd) ⊆ S := by
  induction mid generalizing a₀ with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.append_nil]
    have hsplit : rep a₀ W = rep (a₀ - m₀) W ++ rep m₀ W := by
      rw [← rep_add, Nat.sub_add_cancel ha₀]
    rw [hsplit]
    refine (subwords_append_left_cut hn hR0).trans (Finset.union_subset ?_ hEnd)
    rw [← hsplit]
    exact hrep a₀ ha₀
  | cons hd tl ih =>
    rcases hd with ⟨g₁, a₁⟩
    have hg₁ : IsGlitch j W g₁ := (hmid (g₁, a₁) (by simp)).1
    have ha₁ : m₀ ≤ a₁ := (hmid (g₁, a₁) (by simp)).2
    have htl : ∀ p ∈ tl, IsGlitch j W p.1 ∧ m₀ ≤ p.2 := fun p hp => hmid p (by simp [hp])
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    set rest := (tl.map (fun p => p.1 ++ rep p.2 W)).flatten ++ gEnd
    have hIH : subwords n (rep a₁ W ++ rest) ⊆ S := by
      dsimp only [rest]; rw [← List.append_assoc]; exact ih a₁ ha₁ htl
    have hsplit0 : rep a₀ W = rep (a₀ - m₀) W ++ rep m₀ W := by
      rw [← rep_add, Nat.sub_add_cancel ha₀]
    have hsplit1 : rep a₁ W = rep m₀ W ++ rep (a₁ - m₀) W := by
      rw [← rep_add, Nat.add_sub_cancel' ha₁]
    rw [hsplit0]
    refine (subwords_append_left_cut hn hR0).trans (Finset.union_subset ?_ ?_)
    · rw [← hsplit0]; exact hrep a₀ ha₀
    · rw [show rep m₀ W ++ (g₁ ++ (rep a₁ W ++ rest)) =
        (rep m₀ W ++ g₁) ++ (rep m₀ W ++ (rep (a₁ - m₀) W ++ rest)) by
          rw [hsplit1]; simp only [List.append_assoc]]
      refine (subwords_append_right_cut hn hR0).trans (Finset.union_subset ?_ ?_)
      · exact hG g₁ hg₁
      · rw [← List.append_assoc, ← hsplit1]
        exact hIH

/-- Adjacent-pair lemma for flattening segments all of length >= n. -/
lemma subwords_flatten_pairs {n : ℕ} (hn : 1 ≤ n) (segs : List (List (Fin 2)))
    (S : Finset (Fin n → Fin 2))
    (hlen : ∀ s ∈ segs, n ≤ s.length)
    (hsingle : ∀ s ∈ segs, subwords n s ⊆ S)
    (hpair : ∀ i, i + 1 < segs.length →
      subwords n (segs.getD i [] ++ segs.getD (i + 1) []) ⊆ S) :
    subwords n segs.flatten ⊆ S := by
  induction segs with
  | nil =>
    intro w hw; rw [mem_subwords hn] at hw; rcases hw with ⟨i, hi, _⟩; simp at hi; omega
  | cons s₁ tl ih =>
    cases tl with
    | nil =>
      simpa using hsingle s₁ (by simp)
    | cons s₂ rest =>
      have hs₂ : n ≤ s₂.length := hlen s₂ (by simp)
      have h12 : subwords n (s₁ ++ s₂) ⊆ S := by
        simpa using hpair 0 (by simp)
      have htail : subwords n (s₂ :: rest).flatten ⊆ S := by
        refine ih (fun s hs => hlen s (by simp [hs])) (fun s hs => hsingle s (by simp [hs])) ?_
        intro i hi
        have h := hpair (i + 1) (by simpa using hi)
        simpa using h
      simp only [List.flatten_cons]
      refine (subwords_append_right_cut hn hs₂).trans (Finset.union_subset h12 ?_)
      simpa [List.flatten_cons] using htail

lemma subwords_from_alphabet {n : ℕ} (hn : 1 ≤ n) (segs : List (List (Fin 2)))
    (alph : Finset (List (Fin 2)))
    (hmem : ∀ s ∈ segs, s ∈ alph) (hlen : ∀ s ∈ alph, n ≤ s.length) :
    (subwords n segs.flatten).card ≤
      (∑ s ∈ alph, (subwords n s).card) + alph.card * alph.card * n := by
  set S := alph.biUnion (subwords n) ∪ (alph ×ˢ alph).biUnion (fun p => crossing n p.1 p.2)
  have hsub : subwords n segs.flatten ⊆ S := by
    refine subwords_flatten_pairs hn segs S (fun s hs => hlen s (hmem s hs)) ?_ ?_
    · intro s hs w hw
      simp only [S, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl ⟨s, hmem s hs, hw⟩
    · intro i hi w hw
      have h1 : segs.getD i [] ∈ alph := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact hmem _ (List.getElem_mem _)
      have h2 : segs.getD (i + 1) [] ∈ alph := by
        rw [List.getD_eq_getElem _ _ hi]
        exact hmem _ (List.getElem_mem _)
      have h12 := subwords_append_subset hn _ _ hw
      simp only [Finset.mem_union] at h12
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
      rcases h12 with (hw1 | hw2) | hw3
      · exact Or.inl ⟨segs.getD i [], h1, hw1⟩
      · exact Or.inl ⟨segs.getD (i + 1) [], h2, hw2⟩
      · exact Or.inr ⟨(segs.getD i [], segs.getD (i + 1) []), ⟨h1, h2⟩, hw3⟩
  calc (subwords n segs.flatten).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (alph.biUnion (subwords n)).card + ((alph ×ˢ alph).biUnion (fun p => crossing n p.1 p.2)).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ s ∈ alph, (subwords n s).card) + ∑ p ∈ alph ×ˢ alph, (crossing n p.1 p.2).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ (∑ s ∈ alph, (subwords n s).card) + ∑ _p ∈ alph ×ˢ alph, n :=
        Nat.add_le_add_left (Finset.sum_le_sum fun p _ => crossing_card_le n p.1 p.2) _
    _ = (∑ s ∈ alph, (subwords n s).card) + alph.card * alph.card * n := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product]

/-- Helper: adding a finite list of suffix pieces of W adds at most pieces.length * n subwords. -/
lemma subwords_pieces_union {n : ℕ} (hn : 1 ≤ n) (W : List (Fin 2)) (pieces : List (List (Fin 2)))
    (hsub : ∀ p ∈ pieces, subwords n p ⊆ subwords n W) :
    ∃ E : Finset (Fin n → Fin 2), E.card ≤ pieces.length * n ∧
      subwords n pieces.flatten ⊆ subwords n W ∪ E := by
  induction pieces with
  | nil =>
    refine ⟨∅, by simp, ?_⟩
    intro w hw; rw [mem_subwords hn] at hw; rcases hw with ⟨i, hi, _⟩; simp at hi; omega
  | cons p tl ih =>
    obtain ⟨E, hEcard, hEsub⟩ := ih (fun q hq => hsub q (by simp [hq]))
    refine ⟨E ∪ crossing n p tl.flatten, ?_, ?_⟩
    · calc (E ∪ crossing n p tl.flatten).card
          ≤ E.card + (crossing n p tl.flatten).card := Finset.card_union_le _ _
        _ ≤ tl.length * n + n := Nat.add_le_add hEcard (crossing_card_le n _ _)
        _ = (p :: tl).length * n := by simp [Nat.succ_mul]
    · simp only [List.flatten_cons]
      refine (subwords_append_subset hn p tl.flatten).trans ?_
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact (hsub p (by simp)).trans Finset.subset_union_left
      · exact hEsub.trans (Finset.union_subset_union_right Finset.subset_union_left)
      · exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right

/-- Finite-context closure: any chunked list at level j has subwords within subwords(W) + 23*n. -/
lemma isChunked_subwords_card_bound (j n : ℕ) (hn : 1 ≤ n) {W : List (Fin 2)}
    (hW : W.length = Q (j + 1)) (hnW : n ≤ Q (j + 1)) :
    ∃ E : Finset (Fin n → Fin 2), E.card ≤ 25 * n ∧
      ∀ l : List (Fin 2), IsChunked j W l → subwords n l ⊆ subwords n W ∪ E := by
  have hA : subwords n (blockA j W) ⊆ subwords n W := subwords_drop_subset hn _ W
  have hS : subwords n (blockS j W) ⊆ subwords n W := subwords_drop_subset hn _ W
  have hG : subwords n (blockG j W) ⊆ subwords n W := subwords_drop_subset hn _ W
  obtain ⟨E0, hE0c, hE0s⟩ := subwords_pieces_union hn W [W, W] (by simp)
  obtain ⟨E1, hE1c, hE1s⟩ := subwords_pieces_union hn W [W, blockA j W, W] (by simp [hA])
  obtain ⟨E2, hE2c, hE2s⟩ := subwords_pieces_union hn W [W, blockS j W, W] (by simp [hS])
  obtain ⟨E3, hE3c, hE3s⟩ := subwords_pieces_union hn W [W, blockS j W, blockG j W, W] (by simp [hS, hG])
  obtain ⟨E4, hE4c, hE4s⟩ := subwords_pieces_union hn W [W, blockS j W, blockG j W, blockS j W, W]
    (by simp [hS, hG])
  obtain ⟨E5, hE5c, hE5s⟩ := subwords_pieces_union hn W [W, blockS j W, blockG j W, W, blockS j W, W]
    (by simp [hS, hG])
  set E := E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5
  refine ⟨E, ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hE0c hE1c hE2c hE3c hE4c hE5c
    have hc1 := Finset.card_union_le (E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4) E5
    have hc2 := Finset.card_union_le (E0 ∪ E1 ∪ E2 ∪ E3) E4
    have hc3 := Finset.card_union_le (E0 ∪ E1 ∪ E2) E3
    have hc4 := Finset.card_union_le (E0 ∪ E1) E2
    have hc5 := Finset.card_union_le E0 E1
    dsimp only [E]; omega
  · intro l hl
    rcases hl with ⟨a₀, mid, ha₀, hmid, rfl⟩
    have hR0 : n ≤ (rep 1 W).length := by rw [rep_one, hW]; exact hnW
    refine rawChunked_subwords_subset j n 1 hn hR0 _ a₀ mid (by omega)
      (fun p hp => ⟨(hmid p hp).1, by have := (hmid p hp).2; omega⟩) (subwords n W ∪ E) ?_ ?_ ?_
    · intro a _
      refine (subwords_rep_subset_double hn a (by rw [hW]; exact hnW)).trans ?_
      have h0 : W ++ W = [W, W].flatten := by simp
      rw [h0]
      exact hE0s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))
    · rw [rep_one]
      have h3 : W ++ (blockS j W ++ blockG j W ++ W) = [W, blockS j W, blockG j W, W].flatten := by
        simp [List.append_assoc]
      rw [h3]
      exact hE3s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))
    · intro g hg
      rw [rep_one]
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · have h : W ++ blockA j W ++ W = [W, blockA j W, W].flatten := by simp [List.append_assoc]
        rw [h]; exact hE1s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))
      · have h : W ++ blockS j W ++ W = [W, blockS j W, W].flatten := by simp [List.append_assoc]
        rw [h]; exact hE2s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))
      · have h : W ++ (blockS j W ++ blockG j W) ++ W = [W, blockS j W, blockG j W, W].flatten := by
          simp [List.append_assoc]
        rw [h]; exact hE3s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))
      · have h : W ++ (blockS j W ++ blockG j W ++ blockS j W) ++ W =
            [W, blockS j W, blockG j W, blockS j W, W].flatten := by simp [List.append_assoc]
        rw [h]; exact hE4s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))
      · have h : W ++ (blockS j W ++ blockG j W ++ W ++ blockS j W) ++ W =
            [W, blockS j W, blockG j W, W, blockS j W, W].flatten := by simp [List.append_assoc]
        rw [h]; exact hE5s.trans (Finset.union_subset_union_right (by dsimp only [E]; intro x hx; simp [hx]))

/-- Large-run chunk decomposition for stepBuild j W: every pure run has >= rParam j - 1 copies of W. -/
def IsLargeRaw (j : ℕ) (W gEnd l : List (Fin 2)) : Prop :=
  ∃ (a₀ : ℕ) (mid : List (List (Fin 2) × ℕ)),
    rParam j - 1 ≤ a₀ ∧
    (∀ p ∈ mid, IsGlitch j W p.1 ∧ rParam j - 1 ≤ p.2) ∧
    l = rep a₀ W ++ (mid.map (fun p => p.1 ++ rep p.2 W)).flatten ++ gEnd

lemma IsLargeRaw.append {j : ℕ} {W g₁ g₂ l₁ l₂ : List (Fin 2)}
    (h₁ : IsLargeRaw j W g₁ l₁) (h₂ : IsLargeRaw j W g₂ l₂) (hg₁ : IsGlitch j W g₁) :
    IsLargeRaw j W g₂ (l₁ ++ l₂) := by
  rcases h₁ with ⟨a₁, mid₁, ha₁, hmid₁, rfl⟩
  rcases h₂ with ⟨a₂, mid₂, ha₂, hmid₂, rfl⟩
  refine ⟨a₁, mid₁ ++ (g₁, a₂) :: mid₂, ha₁, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with h | rfl | h
    · exact hmid₁ p h
    · exact ⟨hg₁, ha₂⟩
    · exact hmid₂ p h
  · simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]

lemma IsLargeRaw.rep {j : ℕ} {W g l : List (Fin 2)} {m : ℕ} (hm : 1 ≤ m)
    (hl : IsLargeRaw j W g l) (hg : IsGlitch j W g) :
    IsLargeRaw j W g (rep m l) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n with
  | zero => simpa [rep_one] using hl
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, rep_succ]
    exact hl.append ih hg

lemma IsLargeRaw.append_end {j : ℕ} {W g₁ g₂ l : List (Fin 2)} (h : IsLargeRaw j W g₁ l) :
    IsLargeRaw j W (g₁ ++ g₂) (l ++ g₂) := by
  rcases h with ⟨a₀, mid, ha₀, hmid, rfl⟩
  exact ⟨a₀, mid, ha₀, hmid, by simp only [List.append_assoc]⟩

lemma stepBuild_isLargeRaw (j : ℕ) (W : List (Fin 2)) :
    IsLargeRaw j W (blockS j W ++ blockG j W ++ W) (stepBuild j W) := by
  have hm : 2 ≤ mParam j := by have := mParam_ge j; omega
  have hd : 2 ≤ dParam j := by have := dParam_ge j; omega
  have hM : 2 ≤ M j := by have := M_ge j; omega
  have hL : 3 ≤ LParam j := by have := LParam_ge j; omega
  have hgA : IsGlitch j W (blockA j W) := Or.inl rfl
  have hgS : IsGlitch j W (blockS j W) := Or.inr (Or.inl rfl)
  have hgSG : IsGlitch j W (blockS j W ++ blockG j W) := Or.inr (Or.inr (Or.inl rfl))
  have hgSGS : IsGlitch j W (blockS j W ++ blockG j W ++ blockS j W) :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hU : IsLargeRaw j W (blockA j W) (blockU j W) :=
    ⟨rParam j - 1, [], le_rfl, by simp, by simp [blockU]⟩
  have hD : IsLargeRaw j W (blockS j W) (blockD j W) :=
    ⟨rParam j, [], Nat.sub_le _ _, by simp, by simp [blockD]⟩
  have hD2 : IsLargeRaw j W (blockS j W) (rep (rParam j - 1) W ++ blockS j W) :=
    ⟨rParam j - 1, [], le_rfl, by simp, by simp⟩
  have hB : IsLargeRaw j W (blockS j W) (blockB j W) :=
    (hU.rep (m := mParam j) (by omega) hgA).append (hD.rep (m := mParam j) (by omega) hgS) hgA
  have hBp : IsLargeRaw j W (blockS j W) (blockBp j W) := by
    unfold blockBp
    rw [List.append_assoc (rep (mParam j) (blockU j W) ++ rep (mParam j - 1) (blockD j W))]
    exact ((hU.rep (m := mParam j) (by omega) hgA).append
      (hD.rep (m := mParam j - 1) (by omega) hgS) hgA).append hD2 hgS
  have hC : IsLargeRaw j W (blockS j W ++ blockG j W) (blockC j W) := by
    unfold blockC
    exact ((hB.rep (m := dParam j - 1) (by omega) hgS).append hBp hgS).append_end
  have hEp : IsLargeRaw j W (blockS j W ++ blockG j W) (blockEp j W) :=
    hC.rep (m := M j) (by omega) hgSG
  have hE : IsLargeRaw j W (blockS j W ++ blockG j W ++ blockS j W) (blockE j W) := hEp.append_end
  have hF : IsLargeRaw j W (blockS j W ++ blockG j W) (blockF j W) :=
    (hE.rep (m := LParam j - 1) (by omega) hgSGS).append hEp hgSGS
  exact (hF.rep (m := M j) (by omega) hgSG).append_end

/-- Scale 1 bound: Q (j + 1) <= n <= (rParam j - 1) * Q (j + 1). -/
lemma subwords_stepBuild_scale1 (j n : ℕ) {W : List (Fin 2)} (hW : W.length = Q (j + 1))
    (hlo : Q (j + 1) ≤ n) (hhi : n ≤ (rParam j - 1) * Q (j + 1)) :
    (subwords n (stepBuild j W)).card ≤ 50 * n := by
  have hn : 1 ≤ n := le_trans (Q_pos (j + 1)) hlo
  have hWpos : 0 < W.length := by rw [hW]; exact Q_pos (j + 1)
  set R0 := rep (rParam j - 1) W
  have hR0_len : n ≤ R0.length := by dsimp only [R0]; rw [rep_length, hW]; exact hhi
  rcases stepBuild_isLargeRaw j W with ⟨a₀, mid, ha₀, hmid, hEq⟩
  rw [hEq]
  set S0 := periodicWords n W
  set S1 := subwords n (R0 ++ blockA j W ++ R0)
  set S2 := subwords n (R0 ++ blockS j W ++ R0)
  set S3 := subwords n (R0 ++ (blockS j W ++ blockG j W) ++ R0)
  set S4 := subwords n (R0 ++ (blockS j W ++ blockG j W ++ blockS j W) ++ R0)
  set S5 := subwords n (R0 ++ (blockS j W ++ blockG j W ++ W ++ blockS j W) ++ R0)
  set SEnd := subwords n (R0 ++ (blockS j W ++ blockG j W ++ W))
  set S := S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ SEnd
  have hsub : subwords n (rep a₀ W ++ (mid.map (fun p => p.1 ++ rep p.2 W)).flatten ++
      (blockS j W ++ blockG j W ++ W)) ⊆ S := by
    refine rawChunked_subwords_subset j n (rParam j - 1) hn hR0_len _ a₀ mid ha₀ hmid S ?_ ?_ ?_
    · intro a _
      exact (subwords_rep_subset_periodic hn a hWpos).trans fun x hx => by
        simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
    · intro x hx; simp only [S, Finset.mem_union]; exact Or.inr hx
    · intro g hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · intro x hx; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
      · intro x hx; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · intro x hx; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · intro x hx; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hx))
      · intro x hx; simp only [S, Finset.mem_union]; exact Or.inl (Or.inr hx)
  have hR0_card : (subwords n R0).card ≤ n :=
    (subwords_rep_card_le hn _ hWpos).trans (by rw [hW]; exact hlo)
  have htmpl : ∀ g : List (Fin 2), g.length < 3 * Q (j + 1) →
      (subwords n (R0 ++ g ++ R0)).card ≤ 7 * n := by
    intro g hg
    have h1 := subwords_append_card_le hn (R0 ++ g) R0
    have h2 := subwords_append_card_le hn R0 g
    have h3 := subwords_card_le hn g
    omega
  have hEnd_card : SEnd.card ≤ 5 * n := by
    have h1 := subwords_append_card_le hn R0 (blockS j W ++ blockG j W ++ W)
    have h2 := subwords_card_le hn (blockS j W ++ blockG j W ++ W)
    have h3 := glitch_length_lt j hW (Or.inr rfl)
    dsimp only [SEnd]; omega
  have hS0 : S0.card ≤ n := (periodicWords_card_le n W).trans (by rw [hW]; exact hlo)
  have hS1 : S1.card ≤ 7 * n := htmpl _ (glitch_length_lt j hW (Or.inl (Or.inl rfl)))
  have hS2 : S2.card ≤ 7 * n := htmpl _ (glitch_length_lt j hW (Or.inl (Or.inr (Or.inl rfl))))
  have hS3 : S3.card ≤ 7 * n := htmpl _ (glitch_length_lt j hW (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hS4 : S4.card ≤ 7 * n := htmpl _ (glitch_length_lt j hW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hS5 : S5.card ≤ 7 * n := htmpl _ (glitch_length_lt j hW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  calc (subwords n _).card ≤ S.card := Finset.card_le_card hsub
    _ ≤ S0.card + S1.card + S2.card + S3.card + S4.card + S5.card + SEnd.card := by
        have c1 := Finset.card_union_le (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) SEnd
        have c2 := Finset.card_union_le (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4) S5
        have c3 := Finset.card_union_le (S0 ∪ S1 ∪ S2 ∪ S3) S4
        have c4 := Finset.card_union_le (S0 ∪ S1 ∪ S2) S3
        have c5 := Finset.card_union_le (S0 ∪ S1) S2
        have c6 := Finset.card_union_le S0 S1
        dsimp only [S]; omega
    _ ≤ 50 * n := by omega

/-- Helper: build a list of segments from a finite alphabet for rep m. -/
lemma rep_eq_flatten_of_mem {α : Type*} (m : ℕ) {l : List α} {alph : Finset (List α)}
    (h : ∃ segs : List (List α), segs.flatten = l ∧ ∀ s ∈ segs, s ∈ alph) :
    ∃ segs : List (List α), segs.flatten = rep m l ∧ ∀ s ∈ segs, s ∈ alph := by
  rcases h with ⟨segs, hflat, hmem⟩
  induction m with
  | zero => exact ⟨[], by simp [rep_zero], by simp⟩
  | succ m ih =>
    rcases ih with ⟨segs', hflat', hmem'⟩
    refine ⟨segs ++ segs', by rw [List.flatten_append, hflat, hflat', rep_succ], ?_⟩
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hmem s hs
    · exact hmem' s hs

/-- Scale 2 bound: (rParam j - 1) * Q (j + 1) < n <= M (j + 1) - Q (j + 1). -/
lemma subwords_stepBuild_scale2 (j n : ℕ) {W : List (Fin 2)} (hW : W.length = Q (j + 1))
    (hlo : (rParam j - 1) * Q (j + 1) < n) (hhi : n ≤ M (j + 1) - Q (j + 1)) :
    (subwords n (stepBuild j W)).card ≤ 100 * n := by
  have hn : 1 ≤ n := by omega
  have hr : 2 ≤ rParam j := by have := rParam_ge j; omega
  have hm : 1 ≤ mParam j := by have := mParam_ge j; omega
  have hd : 1 ≤ dParam j := by have := dParam_ge j; omega
  have hM : 1 ≤ M j := M_pos j
  have hL : 1 ≤ LParam j := by have := LParam_ge j; omega
  have hq_le_n : Q (j + 1) ≤ n := by
    have h1 : Q (j + 1) ≤ (rParam j - 1) * Q (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL_le_2n : LParam j ≤ 2 * n := by
    have h1 : (rParam j - 1) * Q (j + 1) + Q (j + 1) = LParam j := by
      rw [sub_one_mul_add (by omega : 1 ≤ rParam j), rParam_mul_Q_succ j]
    omega
  have hd_lt : dParam j < Q (j + 1) := dParam_lt_Q_succ j
  set B := blockB j W
  set BG := blockBp j W ++ blockG j W
  set BGS := blockBp j W ++ blockG j W ++ blockS j W
  set BGW := blockBp j W ++ blockG j W ++ W
  set alph : Finset (List (Fin 2)) := {B, BG, BGS, BGW}
  have halph_card : alph.card ≤ 4 := by
    calc alph.card ≤ ({BG, BGS, BGW} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({BGS, BGW} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({BGW} : Finset _).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hC_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockC j W ∧ ∀ s ∈ segs, s ∈ alph := by
    refine ⟨List.replicate (dParam j - 1) B ++ [BG], ?_, ?_⟩
    · rw [List.flatten_append]; simp [blockC, rep, B, BG, List.append_assoc]
    · intro s hs
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
      rcases hs with ⟨_, rfl⟩ | rfl <;> simp [alph]
  have hEp_seg := rep_eq_flatten_of_mem (M j) hC_seg
  have hCS_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockC j W ++ blockS j W ∧ ∀ s ∈ segs, s ∈ alph := by
    refine ⟨List.replicate (dParam j - 1) B ++ [BGS], ?_, ?_⟩
    · rw [List.flatten_append]; simp [blockC, rep, B, BGS, List.append_assoc]
    · intro s hs
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
      rcases hs with ⟨_, rfl⟩ | rfl <;> simp [alph]
  have hCW_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockC j W ++ W ∧ ∀ s ∈ segs, s ∈ alph := by
    refine ⟨List.replicate (dParam j - 1) B ++ [BGW], ?_, ?_⟩
    · rw [List.flatten_append]; simp [blockC, rep, B, BGW, List.append_assoc]
    · intro s hs
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
      rcases hs with ⟨_, rfl⟩ | rfl <;> simp [alph]
  have hE_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockE j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (M j - 1) hC_seg with ⟨s1, hf1, hm1⟩
    rcases hCS_seg with ⟨s2, hf2, hm2⟩
    refine ⟨s1 ++ s2, ?_, fun s hs => (List.mem_append.mp hs).elim (hm1 s) (hm2 s)⟩
    rw [List.flatten_append, hf1, hf2]
    unfold blockE blockEp
    rw [rep_eq_cons_right hM, List.append_assoc]
  have hF_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockF j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (LParam j - 1) hE_seg with ⟨s1, hf1, hm1⟩
    rcases hEp_seg with ⟨s2, hf2, hm2⟩
    refine ⟨s1 ++ s2, ?_, fun s hs => (List.mem_append.mp hs).elim (hm1 s) (hm2 s)⟩
    rw [List.flatten_append, hf1, hf2]; rfl
  have hSB_seg : ∃ segs : List (List (Fin 2)), segs.flatten = stepBuild j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (M j - 1) hF_seg with ⟨s1, hf1, hm1⟩
    rcases rep_eq_flatten_of_mem (LParam j - 1) hE_seg with ⟨s2, hf2, hm2⟩
    rcases rep_eq_flatten_of_mem (M j - 1) hC_seg with ⟨s3, hf3, hm3⟩
    rcases hCW_seg with ⟨s4, hf4, hm4⟩
    refine ⟨s1 ++ s2 ++ s3 ++ s4, ?_, ?_⟩
    · simp only [List.flatten_append, hf1, hf2, hf3, hf4]
      unfold stepBuild
      rw [rep_eq_cons_right hM]
      unfold blockF blockEp
      rw [rep_eq_cons_right hM]
      simp only [List.append_assoc]
    · intro s hs
      simp only [List.mem_append] at hs
      rcases hs with ((h | h) | h) | h
      · exact hm1 s h
      · exact hm2 s h
      · exact hm3 s h
      · exact hm4 s h
  rcases hSB_seg with ⟨segs, hflat, hmem⟩
  have hlen : ∀ s ∈ alph, n ≤ s.length := by
    intro s hs
    simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
    have hBlen : B.length = M (j + 1) := blockB_length j hW
    have hBplen := blockBp_length j hW
    rcases hs with rfl | rfl | rfl | rfl
    · omega
    · simp only [BG, List.length_append, hBplen]; omega
    · simp only [BGS, List.length_append, hBplen]; omega
    · simp only [BGW, List.length_append, hBplen]; omega
  have hUlen := blockU_length j hW
  have hDlen := blockD_length j hW
  have hQ_le_L : Q (j + 1) ≤ LParam j := by
    rw [← rParam_mul_Q_succ j]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hUpos : 0 < (blockU j W).length := by omega
  have hDpos : 0 < (blockD j W).length := by omega
  have hB_card : (subwords n B).card ≤ 5 * n := by
    have h1 := subwords_append_card_le hn (rep (mParam j) (blockU j W)) (rep (mParam j) (blockD j W))
    have h2 := subwords_rep_card_le hn (mParam j) hUpos
    have h3 := subwords_rep_card_le hn (mParam j) hDpos
    change (subwords n (rep (mParam j) (blockU j W) ++ rep (mParam j) (blockD j W))).card ≤ 5 * n
    omega
  have hBp_card : (subwords n (blockBp j W)).card ≤ 10 * n := by
    have h1 := subwords_append_card_le hn
      (rep (mParam j) (blockU j W) ++ rep (mParam j - 1) (blockD j W) ++ rep (rParam j - 1) W) (blockS j W)
    have h2 := subwords_append_card_le hn
      (rep (mParam j) (blockU j W) ++ rep (mParam j - 1) (blockD j W)) (rep (rParam j - 1) W)
    have h3 := subwords_append_card_le hn
      (rep (mParam j) (blockU j W)) (rep (mParam j - 1) (blockD j W))
    have h4 := subwords_rep_card_le hn (mParam j) hUpos
    have h5 := subwords_rep_card_le hn (mParam j - 1) hDpos
    have h6 := subwords_rep_card_le hn (rParam j - 1) (by rw [hW]; exact Q_pos (j + 1))
    have h7 := subwords_card_le hn (blockS j W)
    have hSlen := blockS_length j hW
    unfold blockBp; omega
  have hBG_card : (subwords n BG).card ≤ 12 * n := by
    have h1 := subwords_append_card_le hn (blockBp j W) (blockG j W)
    have h2 := subwords_card_le hn (blockG j W)
    have hGlen := blockG_length j hW
    dsimp only [BG]; omega
  have hBGS_card : (subwords n BGS).card ≤ 14 * n := by
    have h1 : (subwords n BGS).card ≤ (subwords n BG).card + (subwords n (blockS j W)).card + n :=
      subwords_append_card_le hn BG (blockS j W)
    have h2 := subwords_card_le hn (blockS j W)
    have hSlen := blockS_length j hW
    omega
  have hBGW_card : (subwords n BGW).card ≤ 14 * n := by
    have h1 : (subwords n BGW).card ≤ (subwords n BG).card + (subwords n W).card + n :=
      subwords_append_card_le hn BG W
    have h2 := subwords_card_le hn W
    omega
  have hsum_le : ∑ s ∈ alph, (subwords n s).card ≤ 56 * n := by
    have h1 : ∀ s ∈ alph, (subwords n s).card ≤ 14 * n := by
      intro s hs
      simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    calc ∑ s ∈ alph, (subwords n s).card
        ≤ ∑ _s ∈ alph, (14 * n) := Finset.sum_le_sum h1
      _ = alph.card * (14 * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * (14 * n) := Nat.mul_le_mul_right _ halph_card
      _ = 56 * n := by ring
  have hcross : alph.card * alph.card * n ≤ 16 * n := by
    have : alph.card * alph.card ≤ 16 := by nlinarith
    exact Nat.mul_le_mul_right n this
  rw [← hflat]
  have hmain := subwords_from_alphabet hn segs alph hmem hlen
  omega

/-- Scale 3 bound: M (j + 1) - Q (j + 1) < n <= dParam j * M (j + 1) - eParam j. -/
lemma subwords_stepBuild_scale3 (j n : ℕ) {W : List (Fin 2)} (hW : W.length = Q (j + 1))
    (hlo : M (j + 1) - Q (j + 1) < n) (hhi : n ≤ dParam j * M (j + 1) - eParam j) :
    (subwords n (stepBuild j W)).card ≤ 60 * n := by
  have hn : 1 ≤ n := by omega
  have hM : 1 ≤ M j := M_pos j
  have hL : 1 ≤ LParam j := by have := LParam_ge j; omega
  have hMQ : M j * Q (j + 1) ≤ M (j + 1) := M_mul_Q_succ_le_M_succ j
  have hMge : 2 ≤ M j := by have := M_ge j; omega
  have h2Q : 2 * Q (j + 1) ≤ M (j + 1) := le_trans (Nat.mul_le_mul_right _ hMge) hMQ
  have hq_le_n : Q (j + 1) ≤ n := by omega
  have hM1_le_2n : M (j + 1) ≤ 2 * n := by omega
  set C := blockC j W
  set CS := blockC j W ++ blockS j W
  set CW := blockC j W ++ W
  set alph : Finset (List (Fin 2)) := {C, CS, CW}
  have halph_card : alph.card ≤ 3 := by
    calc alph.card ≤ ({CS, CW} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({CW} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hC_seg : ∃ segs : List (List (Fin 2)), segs.flatten = C ∧ ∀ s ∈ segs, s ∈ alph :=
    ⟨[C], by simp, by simp [alph]⟩
  have hEp_seg := rep_eq_flatten_of_mem (M j) hC_seg
  have hE_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockE j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (M j - 1) hC_seg with ⟨s1, hf1, hm1⟩
    refine ⟨s1 ++ [CS], ?_, ?_⟩
    · rw [List.flatten_append, hf1]; simp [blockE, blockEp, rep_eq_cons_right hM, CS, C, List.append_assoc]
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with h | rfl
      · exact hm1 s h
      · simp [alph]
  have hF_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockF j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (LParam j - 1) hE_seg with ⟨s1, hf1, hm1⟩
    rcases hEp_seg with ⟨s2, hf2, hm2⟩
    refine ⟨s1 ++ s2, ?_, fun s hs => (List.mem_append.mp hs).elim (hm1 s) (hm2 s)⟩
    rw [List.flatten_append, hf1, hf2]; rfl
  have hSB_seg : ∃ segs : List (List (Fin 2)), segs.flatten = stepBuild j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (M j - 1) hF_seg with ⟨s1, hf1, hm1⟩
    rcases rep_eq_flatten_of_mem (LParam j - 1) hE_seg with ⟨s2, hf2, hm2⟩
    rcases rep_eq_flatten_of_mem (M j - 1) hC_seg with ⟨s3, hf3, hm3⟩
    refine ⟨s1 ++ s2 ++ s3 ++ [CW], ?_, ?_⟩
    · simp only [List.flatten_append, hf1, hf2, hf3, List.flatten_cons, List.flatten_nil, List.append_nil]
      unfold stepBuild
      rw [rep_eq_cons_right hM]
      unfold blockF blockEp
      rw [rep_eq_cons_right hM]
      simp only [CW, C, List.append_assoc]
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with ((h | h) | h) | rfl
      · exact hm1 s h
      · exact hm2 s h
      · exact hm3 s h
      · simp [alph]
  rcases hSB_seg with ⟨segs, hflat, hmem⟩
  have hClen : C.length = dParam j * M (j + 1) - eParam j := blockC_length j hW
  have hlen : ∀ s ∈ alph, n ≤ s.length := by
    intro s hs
    simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · omega
    · simp only [CS, List.length_append]; change n ≤ C.length + (blockS j W).length; omega
    · simp only [CW, List.length_append]; change n ≤ C.length + W.length; omega
  have hBlen := blockB_length j hW
  have hBplen := blockBp_length j hW
  have hGlen := blockG_length j hW
  have hSlen := blockS_length j hW
  have hC_card : (subwords n C).card ≤ 8 * n := by
    have h1 := subwords_append_card_le hn (rep (dParam j - 1) (blockB j W) ++ blockBp j W) (blockG j W)
    have h2 := subwords_append_card_le hn (rep (dParam j - 1) (blockB j W)) (blockBp j W)
    have h3 := subwords_rep_card_le hn (dParam j - 1) (by rw [hBlen]; exact M_pos (j + 1))
    have h4 := subwords_card_le hn (blockBp j W)
    have h5 := subwords_card_le hn (blockG j W)
    dsimp only [C, blockC]; omega
  have hCS_card : (subwords n CS).card ≤ 10 * n := by
    have h1 : (subwords n CS).card ≤ (subwords n C).card + (subwords n (blockS j W)).card + n :=
      subwords_append_card_le hn C (blockS j W)
    have h2 := subwords_card_le hn (blockS j W)
    have hd := dParam_lt_Q_succ j
    omega
  have hCW_card : (subwords n CW).card ≤ 10 * n := by
    have h1 : (subwords n CW).card ≤ (subwords n C).card + (subwords n W).card + n :=
      subwords_append_card_le hn C W
    have h2 := subwords_card_le hn W
    omega
  have hsum_le : ∑ s ∈ alph, (subwords n s).card ≤ 30 * n := by
    have h1 : ∀ s ∈ alph, (subwords n s).card ≤ 10 * n := by
      intro s hs
      simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    calc ∑ s ∈ alph, (subwords n s).card
        ≤ ∑ _s ∈ alph, (10 * n) := Finset.sum_le_sum h1
      _ = alph.card * (10 * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 * (10 * n) := Nat.mul_le_mul_right _ halph_card
      _ = 30 * n := by ring
  have hcross : alph.card * alph.card * n ≤ 9 * n := by
    have : alph.card * alph.card ≤ 9 := by nlinarith
    exact Nat.mul_le_mul_right n this
  rw [← hflat]
  have hmain := subwords_from_alphabet hn segs alph hmem hlen
  omega

/-- Scale 4 bound: dParam j * M (j + 1) - eParam j < n <= M (j + 1) * Q (j + 1) - dParam j. -/
lemma subwords_stepBuild_scale4 (j n : ℕ) {W : List (Fin 2)} (hW : W.length = Q (j + 1))
    (hlo : dParam j * M (j + 1) - eParam j < n) (hhi : n ≤ M (j + 1) * Q (j + 1) - dParam j) :
    (subwords n (stepBuild j W)).card ≤ 40 * n := by
  have hn : 1 ≤ n := by omega
  have hM : 1 ≤ M j := M_pos j
  have hL : 1 ≤ LParam j := by have := LParam_ge j; omega
  have hClen := blockC_length j hW
  have hEplen := blockEp_length j hW
  have hElen := blockE_length j hW
  have hSlen := blockS_length j hW
  have hq_le_n : Q (j + 1) ≤ n := by
    have h1 : Q (j + 1) ≤ M (j + 1) := Q_succ_le_M_succ j
    have hd : 2 ≤ dParam j := by have := dParam_ge j; omega
    have he := eParam_lt_Q_succ j
    have h2Q : 2 * Q (j + 1) ≤ dParam j * M (j + 1) :=
      le_trans (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul_left _ h1)
    omega
  set Ep := blockEp j W
  set E := blockE j W
  set EpW := blockEp j W ++ W
  set alph : Finset (List (Fin 2)) := {Ep, E, EpW}
  have halph_card : alph.card ≤ 3 := by
    calc alph.card ≤ ({E, EpW} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({EpW} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hE_seg : ∃ segs : List (List (Fin 2)), segs.flatten = E ∧ ∀ s ∈ segs, s ∈ alph :=
    ⟨[E], by simp, by simp [alph]⟩
  have hF_seg : ∃ segs : List (List (Fin 2)), segs.flatten = blockF j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (LParam j - 1) hE_seg with ⟨s1, hf1, hm1⟩
    refine ⟨s1 ++ [Ep], ?_, ?_⟩
    · rw [List.flatten_append, hf1]; simp [blockF, Ep, E]
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with h | rfl
      · exact hm1 s h
      · simp [alph]
  have hSB_seg : ∃ segs : List (List (Fin 2)), segs.flatten = stepBuild j W ∧ ∀ s ∈ segs, s ∈ alph := by
    rcases rep_eq_flatten_of_mem (M j - 1) hF_seg with ⟨s1, hf1, hm1⟩
    rcases rep_eq_flatten_of_mem (LParam j - 1) hE_seg with ⟨s2, hf2, hm2⟩
    refine ⟨s1 ++ s2 ++ [EpW], ?_, ?_⟩
    · simp only [List.flatten_append, hf1, hf2, List.flatten_cons, List.flatten_nil, List.append_nil]
      unfold stepBuild; rw [rep_eq_cons_right hM]; unfold blockF
      simp only [EpW, E, List.append_assoc]
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with (h | h) | rfl
      · exact hm1 s h
      · exact hm2 s h
      · simp [alph]
  rcases hSB_seg with ⟨segs, hflat, hmem⟩
  have hlen : ∀ s ∈ alph, n ≤ s.length := by
    intro s hs
    simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · omega
    · omega
    · simp only [EpW, List.length_append]; change n ≤ Ep.length + W.length; omega
  have hCpos : 0 < (blockC j W).length := by
    rw [hClen]
    have hle : dParam j ≤ dParam j * M (j + 1) := Nat.le_mul_of_pos_right _ (M_pos (j + 1))
    have := eParam_lt_dParam j
    omega
  have hEp_card : (subwords n Ep).card ≤ n := by
    have h1 := subwords_rep_card_le hn (M j) hCpos
    dsimp only [Ep, blockEp]; omega
  have hE_card : (subwords n E).card ≤ 3 * n := by
    have h1 : (subwords n E).card ≤ (subwords n Ep).card + (subwords n (blockS j W)).card + n :=
      subwords_append_card_le hn Ep (blockS j W)
    have h2 := subwords_card_le hn (blockS j W)
    have hd := dParam_lt_Q_succ j
    omega
  have hEpW_card : (subwords n EpW).card ≤ 3 * n := by
    have h1 : (subwords n EpW).card ≤ (subwords n Ep).card + (subwords n W).card + n :=
      subwords_append_card_le hn Ep W
    have h2 := subwords_card_le hn W
    omega
  have hsum_le : ∑ s ∈ alph, (subwords n s).card ≤ 9 * n := by
    have h1 : ∀ s ∈ alph, (subwords n s).card ≤ 3 * n := by
      intro s hs
      simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    calc ∑ s ∈ alph, (subwords n s).card
        ≤ ∑ _s ∈ alph, (3 * n) := Finset.sum_le_sum h1
      _ = alph.card * (3 * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 * (3 * n) := Nat.mul_le_mul_right _ halph_card
      _ = 9 * n := by ring
  have hcross : alph.card * alph.card * n ≤ 9 * n := by
    have : alph.card * alph.card ≤ 9 := by nlinarith
    exact Nat.mul_le_mul_right n this
  rw [← hflat]
  have hmain := subwords_from_alphabet hn segs alph hmem hlen
  omega

/-- Scale 5 bound: M (j + 1) * Q (j + 1) - dParam j < n <= LParam j * M (j + 1) * Q (j + 1) - dParam j. -/
lemma subwords_stepBuild_scale5 (j n : ℕ) {W : List (Fin 2)} (hW : W.length = Q (j + 1))
    (hlo : M (j + 1) * Q (j + 1) - dParam j < n)
    (hhi : n ≤ LParam j * M (j + 1) * Q (j + 1) - dParam j) :
    (subwords n (stepBuild j W)).card ≤ 30 * n := by
  have hn : 1 ≤ n := by omega
  have hM : 1 ≤ M j := M_pos j
  have hEplen := blockEp_length j hW
  have hElen := blockE_length j hW
  have hFlen := blockF_length j hW
  have hd_lt := dParam_lt_Q_succ j
  have hq_le_n : Q (j + 1) ≤ n := by
    have hM1 : 2 ≤ M (j + 1) := by have := M_ge (j + 1); omega
    have h2Q : 2 * Q (j + 1) ≤ M (j + 1) * Q (j + 1) := Nat.mul_le_mul_right _ hM1
    omega
  have hE_le_2n : M (j + 1) * Q (j + 1) ≤ 2 * n := by omega
  set F := blockF j W
  set FW := blockF j W ++ W
  set alph : Finset (List (Fin 2)) := {F, FW}
  have halph_card : alph.card ≤ 2 := by
    calc alph.card ≤ ({FW} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have hSB_seg : ∃ segs : List (List (Fin 2)), segs.flatten = stepBuild j W ∧ ∀ s ∈ segs, s ∈ alph := by
    refine ⟨List.replicate (M j - 1) F ++ [FW], ?_, ?_⟩
    · rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      change rep (M j - 1) F ++ (F ++ W) = rep (M j) F ++ W
      rw [← List.append_assoc, ← rep_eq_cons_right hM]
    · intro s hs
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
      rcases hs with ⟨_, rfl⟩ | rfl <;> simp [alph]
  rcases hSB_seg with ⟨segs, hflat, hmem⟩
  have hlen : ∀ s ∈ alph, n ≤ s.length := by
    intro s hs
    simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · omega
    · simp only [FW, List.length_append]; change n ≤ F.length + W.length; omega
  have hF_card : (subwords n F).card ≤ 4 * n := by
    have h1 := subwords_append_card_le hn (rep (LParam j - 1) (blockE j W)) (blockEp j W)
    have h2 := subwords_rep_card_le hn (LParam j - 1) (by rw [hElen]; exact Nat.mul_pos (M_pos (j + 1)) (Q_pos (j + 1)))
    have h3 := subwords_card_le hn (blockEp j W)
    dsimp only [F, blockF]; omega
  have hFW_card : (subwords n FW).card ≤ 6 * n := by
    have h1 : (subwords n FW).card ≤ (subwords n F).card + (subwords n W).card + n :=
      subwords_append_card_le hn F W
    have h2 := subwords_card_le hn W
    omega
  have hsum_le : ∑ s ∈ alph, (subwords n s).card ≤ 12 * n := by
    have h1 : ∀ s ∈ alph, (subwords n s).card ≤ 6 * n := by
      intro s hs
      simp only [alph, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> omega
    calc ∑ s ∈ alph, (subwords n s).card
        ≤ ∑ _s ∈ alph, (6 * n) := Finset.sum_le_sum h1
      _ = alph.card * (6 * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (6 * n) := Nat.mul_le_mul_right _ halph_card
      _ = 12 * n := by ring
  have hcross : alph.card * alph.card * n ≤ 4 * n := by
    have : alph.card * alph.card ≤ 4 := by nlinarith
    exact Nat.mul_le_mul_right n this
  rw [← hflat]
  have hmain := subwords_from_alphabet hn segs alph hmem hlen
  omega

/-- Combined 6-scale bound: for Q (j + 1) <= n <= Q (j + 2), stepBuild j W has <= 100 * n subwords. -/
lemma subwords_stepBuild_linear (j n : ℕ) {W : List (Fin 2)} (hW : W.length = Q (j + 1))
    (hlo : Q (j + 1) ≤ n) :
    (subwords n (stepBuild j W)).card ≤ 100 * n := by
  by_cases h1 : n ≤ (rParam j - 1) * Q (j + 1)
  · exact (subwords_stepBuild_scale1 j n hW hlo h1).trans (by omega)
  · by_cases h2 : n ≤ M (j + 1) - Q (j + 1)
    · exact subwords_stepBuild_scale2 j n hW (by omega) h2
    · by_cases h3 : n ≤ dParam j * M (j + 1) - eParam j
      · exact (subwords_stepBuild_scale3 j n hW (by omega) h3).trans (by omega)
      · by_cases h4 : n ≤ M (j + 1) * Q (j + 1) - dParam j
        · exact (subwords_stepBuild_scale4 j n hW (by omega) h4).trans (by omega)
        · by_cases h5 : n ≤ LParam j * M (j + 1) * Q (j + 1) - dParam j
          · exact (subwords_stepBuild_scale5 j n hW (by omega) h5).trans (by omega)
          · -- Scale 6: F.length < n
            have hn : 1 ≤ n := le_trans (Q_pos (j + 1)) hlo
            have hFlen := blockF_length j hW
            have hFpos : 0 < (blockF j W).length := by
              rw [hFlen]
              have hQ_le : Q (j + 1) ≤ LParam j * M (j + 1) * Q (j + 1) :=
                Nat.le_mul_of_pos_left _ (Nat.mul_pos (by have := LParam_ge j; omega) (M_pos (j + 1)))
              have := dParam_lt_Q_succ j
              omega
            have hc1 := subwords_append_card_le hn (rep (M j) (blockF j W)) W
            have hc2 := subwords_rep_card_le hn (M j) hFpos
            have hc3 := subwords_card_le hn W
            unfold stepBuild; omega

lemma subwords_wList_mono {n k₁ k₂ : ℕ} (hn : 1 ≤ n) (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    subwords n (wList k₁) ⊆ subwords n (wList k₂) := by
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m hle' ih =>
    have hm1 : 1 ≤ m := le_trans hk₁ hle'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hstep : subwords n (wList (j + 1)) ⊆ subwords n (wList (j + 2)) := by
      rw [wList, stepBuild_eq_cons_base]
      exact subwords_append_left_subset hn _ _
    exact ih.trans hstep

lemma words_subset_subwords_wList {n : ℕ} (hn : 1 ≤ n) {w : Fin n → Fin 2}
    (hw : w ∈ OMA.S_mo_361055.words 2 X n) :
    ∃ m : ℕ, 2 ≤ m ∧ w ∈ subwords n (wList m) := by
  rcases hw with ⟨x, hx, i, hxi⟩
  have hbox_open := isOpen_cylinder_box x i (i + (n : ℤ))
  have hbox_mem : x ∈ {y : ℤ → Fin 2 | ∀ r : ℤ, i ≤ r → r < i + (n : ℤ) → y r = x r} :=
    fun _ _ _ => rfl
  obtain ⟨_, hbox_y, ⟨t, rfl⟩⟩ := _root_.mem_closure_iff.mp hx _ hbox_open hbox_mem
  set k := (t + i).natAbs + n
  have hQgt : (t + i).natAbs + n < Q (k + 1) := lt_Q_succ k
  have hlen1 := wList_length (k + 1)
  have hdouble : w ∈ subwords n (wList (k + 1) ++ wList (k + 1)) := by
    rw [mem_subwords hn]
    set pos := (t + i + (Q (k + 1) : ℤ)).toNat
    refine ⟨pos, by rw [List.length_append, hlen1]; omega, ?_⟩
    funext r
    unfold wordAt
    have hcoord : i + (r.1 : ℤ) + t = t + i + (r.1 : ℤ) := by ring
    have hx_eq := hbox_y (i + (r.1 : ℤ)) (by omega) (by omega)
    dsimp only at hx_eq
    rw [← hxi r, ← hx_eq, shift_zpow_apply, hcoord]
    have hs_lo : -(Q (k + 1) : ℤ) ≤ t + i + (r.1 : ℤ) := by omega
    have hs_hi : t + i + (r.1 : ℤ) < (Q (k + 1) : ℤ) := by omega
    rw [xStar_eq_xApprox (k := k + 1) (by omega) hs_lo hs_hi]
    unfold xApprox
    rw [← getD_double_mod hlen1 (Q_pos (k + 1)) _ hs_lo hs_hi 0]
    congr 1; omega
  -- wList (k + 1) ++ wList (k + 1) is a front of wList (k + 2)
  have hfront : ∃ rest, wList (k + 2) = (wList (k + 1) ++ wList (k + 1)) ++ rest := by
    have hr : 3 ≤ rParam k := by have := rParam_ge k; omega
    have h1 := stepBuild_eq_cons_base k (wList (k + 1))
    rw [wList, h1, rep_eq_cons_left (by omega : 1 ≤ rParam k - 2)]
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  rcases hfront with ⟨rest, hrest⟩
  refine ⟨k + 2, by omega, ?_⟩
  rw [hrest]
  exact subwords_append_left_subset hn _ _ hdouble

lemma exists_Q_interval {n : ℕ} (hn : Q 1 ≤ n) : ∃ j : ℕ, Q (j + 1) ≤ n ∧ n ≤ Q (j + 2) := by
  have hle : ∃ k : ℕ, n ≤ Q (k + 1) := ⟨n, (lt_Q_succ n).le⟩
  classical
  set k := Nat.find hle
  have hk_le : n ≤ Q (k + 1) := Nat.find_spec hle
  by_cases hk0 : k = 0
  · refine ⟨0, hn, ?_⟩
    rw [hk0] at hk_le
    exact hk_le.trans (Q_mono (by omega))
  · refine ⟨k - 1, ?_, ?_⟩
    · have hlt : ¬ n ≤ Q ((k - 1) + 1) := Nat.find_min hle (by omega)
      omega
    · rwa [show k - 1 + 2 = k + 1 by omega]

/-- X has linear word complexity. -/
lemma X_linearComplexity : OMA.S_mo_361055.LinearComplexity 2 X := by
  refine ⟨max 200 (2 ^ Q 1), fun n hn => ?_⟩
  by_cases hsmall : n < Q 1
  · have hsub : OMA.S_mo_361055.words 2 X n ⊆ (Finset.univ : Finset (Fin n → Fin 2)) :=
      fun _ _ => Finset.mem_univ _
    calc (OMA.S_mo_361055.words 2 X n).ncard
        ≤ ((Finset.univ : Finset (Fin n → Fin 2)) : Set (Fin n → Fin 2)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.univ : Finset (Fin n → Fin 2)).card := Set.ncard_coe_finset _
      _ = 2 ^ n := by simp
      _ ≤ 2 ^ Q 1 := Nat.pow_le_pow_right (by norm_num) hsmall.le
      _ ≤ 2 ^ Q 1 * n := Nat.le_mul_of_pos_right _ hn
      _ ≤ max 200 (2 ^ Q 1) * n := Nat.mul_le_mul_right n (le_max_right _ _)
  · obtain ⟨j, hj_lo, hj_hi⟩ := exists_Q_interval (Nat.le_of_not_lt hsmall)
    obtain ⟨E, hEcard, hEsub⟩ := isChunked_subwords_card_bound (j + 1) n hn (wList_length (j + 2)) hj_hi
    have hsub : OMA.S_mo_361055.words 2 X n ⊆ ((subwords n (wList (j + 2)) ∪ E : Finset _) : Set _) := by
      intro w hw
      obtain ⟨m, hm2, hwm⟩ := words_subset_subwords_wList hn hw
      set m' := max m (j + 3)
      have hwm' : w ∈ subwords n (wList m') :=
        subwords_wList_mono hn (by omega) (le_max_left m (j + 3)) hwm
      have hm'_eq : m' = (j + 1) + 1 + (m' - (j + 2)) := by omega
      have hchunk : IsChunked (j + 1) (wList (j + 2)) (wList m') := by
        rw [hm'_eq]; exact wList_isChunked (j + 1) (m' - (j + 2)) (by omega)
      exact hEsub (wList m') hchunk hwm'
    have hW2 : (subwords n (wList (j + 2))).card ≤ 100 * n := by
      rw [wList]
      exact subwords_stepBuild_linear j n (wList_length (j + 1)) hj_lo
    calc (OMA.S_mo_361055.words 2 X n).ncard
        ≤ ((subwords n (wList (j + 2)) ∪ E : Finset _) : Set _).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (subwords n (wList (j + 2)) ∪ E).card := Set.ncard_coe_finset _
      _ ≤ (subwords n (wList (j + 2))).card + E.card := Finset.card_union_le _ _
      _ ≤ 100 * n + 25 * n := Nat.add_le_add hW2 hEcard
      _ ≤ 200 * n := by omega
      _ ≤ max 200 (2 ^ Q 1) * n := Nat.mul_le_mul_right n (le_max_left _ _)

/-! ### Section 6: Continuous surjective equivariant factor map from X to T2 -/

lemma glitch_length_pos (j : ℕ) {g : List ℕ}
    (hg : IsGlitch j (List.range (Q (j + 1))) g ∨
      g = blockS j (List.range (Q (j + 1))) ++ blockG j (List.range (Q (j + 1))) ++ List.range (Q (j + 1))) :
    0 < g.length := by
  have hb : (List.range (Q (j + 1))).length = Q (j + 1) := List.length_range
  have hd_pos : 0 < dParam j := by have := dParam_ge j; omega
  have hd_lt : dParam j < Q (j + 1) := dParam_lt_Q_succ j
  have hA := blockA_length j hb
  have hS := blockS_length j hb
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl
  · omega
  · omega
  · simp only [List.length_append, hS]; omega
  · simp only [List.length_append, hS]; omega
  · simp only [List.length_append, hS]; omega
  · simp only [List.length_append, hS]; omega

lemma glitch_mod_length (j : ℕ) {g : List ℕ}
    (hg : IsGlitch j (List.range (Q (j + 1))) g ∨
      g = blockS j (List.range (Q (j + 1))) ++ blockG j (List.range (Q (j + 1))) ++ List.range (Q (j + 1))) :
    ∃ cₓ cᵧ : ℤ, |cₓ| ≤ 1 ∧ |cᵧ| ≤ 2 ∧
      (g.length : ℤ) ≡ cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
  have hb : (List.range (Q (j + 1))).length = Q (j + 1) := List.length_range
  have hd : dParam j ≤ Q (j + 1) := (dParam_lt_Q_succ j).le
  have he : eParam j ≤ Q (j + 1) := (eParam_lt_Q_succ j).le
  have hA := blockA_length j hb
  have hS := blockS_length j hb
  have hG := blockG_length j hb
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl
  · refine ⟨0, -1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩⟩
    rw [hA]; zify [hd]; ring
  · refine ⟨0, 1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨0, ?_⟩⟩
    rw [hS]; ring
  · refine ⟨-1, 1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩⟩
    simp only [List.length_append, hS, hG]; zify [he]; ring
  · refine ⟨-1, 2, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩⟩
    simp only [List.length_append, hS, hG]; zify [he]; ring
  · refine ⟨-1, 2, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-2, ?_⟩⟩
    simp only [List.length_append, hS, hG, hb]; zify [he]; ring
  · refine ⟨-1, 1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-2, ?_⟩⟩
    simp only [List.length_append, hS, hG, hb]; zify [he]; ring

lemma glitch_mod_getD (j : ℕ) {g : List ℕ}
    (hg : IsGlitch j (List.range (Q (j + 1))) g ∨
      g = blockS j (List.range (Q (j + 1))) ++ blockG j (List.range (Q (j + 1))) ++ List.range (Q (j + 1)))
    {r : ℕ} (hr : r < g.length) :
    ∃ cₓ cᵧ : ℤ, |cₓ| ≤ 1 ∧ |cᵧ| ≤ 2 ∧
      (g.getD r 0 : ℤ) ≡ (r : ℤ) + cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
  set base := List.range (Q (j + 1))
  have hb : base.length = Q (j + 1) := List.length_range
  have hd : dParam j ≤ Q (j + 1) := (dParam_lt_Q_succ j).le
  have he : eParam j ≤ Q (j + 1) := (eParam_lt_Q_succ j).le
  have hA := blockA_length j hb
  have hS := blockS_length j hb
  have hG := blockG_length j hb
  have getA : ∀ i < Q (j + 1) - dParam j, (blockA j base).getD i 0 = dParam j + i := fun i hi => by
    unfold blockA; rw [getD_drop, getD_range (by omega)]
  have getS : ∀ i < dParam j, (blockS j base).getD i 0 = Q (j + 1) - dParam j + i := fun i hi => by
    unfold blockS; rw [getD_drop, getD_range (by omega)]
  have getG : ∀ i < Q (j + 1) - eParam j, (blockG j base).getD i 0 = eParam j + i := fun i hi => by
    unfold blockG; rw [getD_drop, getD_range (by omega)]
  -- Helper for S ++ G
  have hSG_get : ∀ i < (blockS j base ++ blockG j base).length,
      ∃ cₓ cᵧ : ℤ, |cₓ| ≤ 1 ∧ |cᵧ| ≤ 1 ∧
        ((blockS j base ++ blockG j base).getD i 0 : ℤ) ≡
          (i : ℤ) + cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
    intro i hi
    simp only [List.length_append, hS, hG] at hi
    by_cases h1 : i < dParam j
    · rw [getD_append_left _ _ _ (by rw [hS]; exact h1), getS i h1]
      refine ⟨0, -1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩⟩
      zify [hd]; ring
    · rw [getD_append_right _ _ _ (by rw [hS]; omega), hS, getG (i - dParam j) (by omega)]
      refine ⟨1, -1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨0, ?_⟩⟩
      zify [show dParam j ≤ i by omega]; ring
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl
  · rw [hA] at hr
    rw [getA r hr]
    refine ⟨0, 1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨0, ?_⟩⟩
    push_cast; ring
  · rw [hS] at hr
    rw [getS r hr]
    refine ⟨0, -1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩⟩
    zify [hd]; ring
  · obtain ⟨cx, cy, hcx, hcy, hmod⟩ := hSG_get r hr
    exact ⟨cx, cy, hcx, by linarith, hmod⟩
  · by_cases h1 : r < (blockS j base ++ blockG j base).length
    · rw [getD_append_left _ _ _ h1]
      obtain ⟨cx, cy, hcx, hcy, hmod⟩ := hSG_get r h1
      exact ⟨cx, cy, hcx, by linarith, hmod⟩
    · have hlenSG : (blockS j base ++ blockG j base).length = dParam j + (Q (j + 1) - eParam j) := by
        rw [List.length_append, hS, hG]
      rw [List.length_append, hlenSG, hS] at hr
      rw [getD_append_right _ _ _ (Nat.le_of_not_lt h1), hlenSG, getS _ (by omega)]
      refine ⟨1, -2, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨0, ?_⟩⟩
      have hge : dParam j + (Q (j + 1) - eParam j) ≤ r := by omega
      zify [hd, he, hge]; ring
  · by_cases h1 : r < (blockS j base ++ blockG j base).length
    · rw [List.append_assoc, getD_append_left _ _ _ h1]
      obtain ⟨cx, cy, hcx, hcy, hmod⟩ := hSG_get r h1
      exact ⟨cx, cy, hcx, by linarith, hmod⟩
    · have hlenSG : (blockS j base ++ blockG j base).length = dParam j + (Q (j + 1) - eParam j) := by
        rw [List.length_append, hS, hG]
      by_cases h2 : r < (blockS j base ++ blockG j base ++ base).length
      · rw [getD_append_left _ _ _ h2, getD_append_right _ _ _ (Nat.le_of_not_lt h1), hlenSG]
        rw [List.length_append, hlenSG, hb] at h2
        rw [getD_range (by omega)]
        refine ⟨1, -1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨1, ?_⟩⟩
        have hge : dParam j + (Q (j + 1) - eParam j) ≤ r := by omega
        zify [he, hge]; ring
      · have hlenSGW : (blockS j base ++ blockG j base ++ base).length =
            dParam j + (Q (j + 1) - eParam j) + Q (j + 1) := by
          rw [List.length_append, hlenSG, hb]
        rw [List.length_append, hlenSGW, hS] at hr
        rw [getD_append_right _ _ _ (Nat.le_of_not_lt h2), hlenSGW, getS _ (by omega)]
        refine ⟨1, -2, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨1, ?_⟩⟩
        have hge : dParam j + (Q (j + 1) - eParam j) + Q (j + 1) ≤ r := by omega
        zify [hd, he, hge]; ring
  · by_cases h1 : r < (blockS j base ++ blockG j base).length
    · rw [getD_append_left _ _ _ h1]
      obtain ⟨cx, cy, hcx, hcy, hmod⟩ := hSG_get r h1
      exact ⟨cx, cy, hcx, by linarith, hmod⟩
    · have hlenSG : (blockS j base ++ blockG j base).length = dParam j + (Q (j + 1) - eParam j) := by
        rw [List.length_append, hS, hG]
      rw [List.length_append, hlenSG, hb] at hr
      rw [getD_append_right _ _ _ (Nat.le_of_not_lt h1), hlenSG, getD_range (by omega)]
      refine ⟨1, -1, by norm_num, by norm_num, Int.modEq_iff_dvd.mpr ⟨1, ?_⟩⟩
      have hge : dParam j + (Q (j + 1) - eParam j) ≤ r := by omega
      zify [he, hge]; ring

/-- Walking across a single-glitch window from p to a glitch-free position p' changes rho by <= (2, 4) jumps. -/
lemma window_jump_mod (j pos W b₁ b₂ u₁ u₂ off p p' : ℕ) {L g : List ℕ}
    (hb₁₂ : b₁ ≤ b₂) (hp : p ≤ p') (hp' : p' < W) (hp'_out : p' < b₁ ∨ b₂ ≤ p')
    (hg : IsGlitch j (List.range (Q (j + 1))) g ∨
      g = blockS j (List.range (Q (j + 1))) ++ blockG j (List.range (Q (j + 1))) ++ List.range (Q (j + 1)))
    (hL1 : ∀ s < b₁, L.getD (pos + s) 0 = (List.range (Q (j + 1))).getD ((u₁ + s) % Q (j + 1)) 0)
    (hmod1 : 0 < b₁ → b₁ < b₂ → (u₁ + b₁) % Q (j + 1) = 0)
    (hMid : ∀ s, b₁ ≤ s → s < b₂ → L.getD (pos + s) 0 = g.getD (off + (s - b₁)) 0)
    (hoff0 : 0 < b₁ → off = 0)
    (hoffEnd : b₂ < W → off + (b₂ - b₁) = g.length)
    (hL2 : ∀ s, b₂ ≤ s → s < W → L.getD (pos + s) 0 = (List.range (Q (j + 1))).getD ((u₂ + (s - b₂)) % Q (j + 1)) 0)
    (hu₂0 : b₂ < W → u₂ = 0) :
    ∃ cₓ cᵧ : ℤ, |cₓ| ≤ 2 ∧ |cᵧ| ≤ 4 ∧
      (L.getD (pos + p') 0 : ℤ) - (L.getD (pos + p) 0 : ℤ) ≡
        ((p' - p : ℕ) : ℤ) + cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
  set q := Q (j + 1)
  have hq : 0 < q := Q_pos (j + 1)
  have hmod_nat : ∀ m : ℕ, ((m % q : ℕ) : ℤ) ≡ (m : ℤ) [ZMOD (q : ℤ)] := fun m => by
    refine Int.modEq_iff_dvd.mpr ⟨(m / q : ℕ), ?_⟩
    have := Nat.div_add_mod m q
    zify at this ⊢; linarith
  rcases hp'_out with hp'_lt | hp'_ge
  · -- Both p and p' < b₁
    have hp_lt : p < b₁ := by omega
    rw [hL1 p hp_lt, hL1 p' hp'_lt, getD_range (Nat.mod_lt _ hq), getD_range (Nat.mod_lt _ hq)]
    refine ⟨0, 0, by norm_num, by norm_num, ?_⟩
    rw [zero_mul, zero_mul, add_zero, add_zero]
    have h1 := (hmod_nat (u₁ + p')).sub (hmod_nat (u₁ + p))
    refine h1.trans ?_
    have hEq : ((u₁ + p' : ℕ) : ℤ) - ((u₁ + p : ℕ) : ℤ) = ((p' - p : ℕ) : ℤ) := by zify [hp]; ring
    rw [hEq]
  · have hb₂_lt : b₂ < W := by omega
    have hu2 : u₂ = 0 := hu₂0 hb₂_lt
    have hp'_val : L.getD (pos + p') 0 = (p' - b₂) % q := by
      rw [hL2 p' hp'_ge hp', hu2, zero_add, getD_range (Nat.mod_lt _ hq)]
    by_cases hp_ge : b₂ ≤ p
    · -- Both p and p' >= b₂
      have hp_val : L.getD (pos + p) 0 = (p - b₂) % q := by
        rw [hL2 p hp_ge (by omega), hu2, zero_add, getD_range (Nat.mod_lt _ hq)]
      rw [hp'_val, hp_val]
      refine ⟨0, 0, by norm_num, by norm_num, ?_⟩
      rw [zero_mul, zero_mul, add_zero, add_zero]
      refine ((hmod_nat (p' - b₂)).sub (hmod_nat (p - b₂))).trans ?_
      have hEq : ((p' - b₂ : ℕ) : ℤ) - ((p - b₂ : ℕ) : ℤ) = ((p' - p : ℕ) : ℤ) := by
        zify [hp_ge, hp'_ge, hp]; ring
      rw [hEq]
    · have hend : off + (b₂ - b₁) = g.length := hoffEnd hb₂_lt
      obtain ⟨gx, gy, hgx, hgy, hgmod⟩ := glitch_mod_length j hg
      by_cases hp_lt : p < b₁
      · -- p < b₁ <= b₂ <= p'
        have hb₁_pos : 0 < b₁ := by omega
        have hoff : off = 0 := hoff0 hb₁_pos
        have hg_pos : 0 < g.length := glitch_length_pos j hg
        have hb₁₂_lt : b₁ < b₂ := by omega
        have hzero : (u₁ + b₁) % q = 0 := hmod1 hb₁_pos hb₁₂_lt
        have hp_val : L.getD (pos + p) 0 = (u₁ + p) % q := by
          rw [hL1 p hp_lt, getD_range (Nat.mod_lt _ hq)]
        rw [hp'_val, hp_val]
        refine ⟨-gx, -gy, by rw [abs_neg]; linarith, by rw [abs_neg]; linarith, ?_⟩
        have h1 : (((p' - b₂) % q : ℕ) : ℤ) - (((u₁ + p) % q : ℕ) : ℤ) ≡
            ((p' - b₂ : ℕ) : ℤ) - ((u₁ + p : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
          (hmod_nat (p' - b₂)).sub (hmod_nat (u₁ + p))
        have hu1_dvd : (q : ℤ) ∣ ((u₁ + b₁ : ℕ) : ℤ) := by
          have : q ∣ u₁ + b₁ := Nat.dvd_of_mod_eq_zero hzero
          exact_mod_cast this
        have h2 : ((p' - b₂ : ℕ) : ℤ) - ((u₁ + p : ℕ) : ℤ) ≡
            ((p' - p : ℕ) : ℤ) - (g.length : ℤ) [ZMOD (q : ℤ)] := by
          refine Int.modEq_iff_dvd.mpr ?_
          have hsub : ((p' - p : ℕ) : ℤ) - (g.length : ℤ) -
              (((p' - b₂ : ℕ) : ℤ) - ((u₁ + p : ℕ) : ℤ)) = ((u₁ + b₁ : ℕ) : ℤ) := by
            have hg_eq : g.length = b₂ - b₁ := by omega
            rw [hg_eq]; zify [hp, hp'_ge, hb₁₂]; ring
          rw [hsub]; exact hu1_dvd
        have h3 : ((p' - p : ℕ) : ℤ) - (g.length : ℤ) ≡
            ((p' - p : ℕ) : ℤ) + (-gx) * (eParam j : ℤ) + (-gy) * (dParam j : ℤ) [ZMOD (q : ℤ)] := by
          have h := hgmod.neg.add_left ((p' - p : ℕ) : ℤ)
          convert h using 1 <;> ring
        exact h1.trans (h2.trans h3)
      · -- b₁ <= p < b₂ <= p'
        have hp_mid_ge : b₁ ≤ p := Nat.le_of_not_lt hp_lt
        have hp_mid_lt : p < b₂ := Nat.lt_of_not_ge hp_ge
        have hr_lt : off + (p - b₁) < g.length := by omega
        rw [hp'_val, hMid p hp_mid_ge hp_mid_lt]
        obtain ⟨rx, ry, hrx, hry, hrmod⟩ := glitch_mod_getD j hg hr_lt
        refine ⟨-gx - rx, -gy - ry, ?_, ?_, ?_⟩
        · have := abs_sub (-gx) rx; rw [abs_neg] at this; linarith
        · have := abs_sub (-gy) ry; rw [abs_neg] at this; linarith
        · have h1 := (hmod_nat (p' - b₂)).sub hrmod
          have h2 : ((p' - b₂ : ℕ) : ℤ) -
              (((off + (p - b₁) : ℕ) : ℤ) + rx * (eParam j : ℤ) + ry * (dParam j : ℤ)) =
              ((p' - p : ℕ) : ℤ) - (g.length : ℤ) - rx * (eParam j : ℤ) - ry * (dParam j : ℤ) := by
            zify [hp, hp'_ge, hp_mid_ge, hb₁₂] at hend ⊢; linarith
          rw [h2] at h1
          refine h1.trans ?_
          have h3 := hgmod.neg.add_left ((p' - p : ℕ) : ℤ)
          have h4 := h3.sub_right (rx * (eParam j : ℤ))
          have h5 := h4.sub_right (ry * (dParam j : ℤ))
          convert h5 using 1 <;> ring

/-- Small modular shift in TMap (j + 1) produces tiny distance on T2. -/
lemma TMap_dist_of_shift (j u₁ u₂ : ℕ) (cₓ cᵧ : ℤ) (hcx : |cₓ| ≤ 4) (hcy : |cᵧ| ≤ 8)
    (hmod : (u₁ : ℤ) - (u₂ : ℤ) ≡ cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)]) :
    dist ((TMap (j + 1))^[u₁] (0, 0)) ((TMap (j + 1))^[u₂] (0, 0)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
  rw [TMap_iter_zero (j + 1) u₁, TMap_iter_zero (j + 1) u₂]
  rcases Int.ModEq.dvd hmod.symm with ⟨q, hq⟩
  have hu_eq : (u₁ : ℝ) = (u₂ : ℝ) + (cₓ : ℝ) * (eParam j : ℝ) + (cᵧ : ℝ) * (dParam j : ℝ) +
      (q : ℝ) * (Q (j + 1) : ℝ) := by
    have h1 : (u₁ : ℤ) = (u₂ : ℤ) + cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) + q * (Q (j + 1) : ℤ) := by
      linarith
    exact_mod_cast h1
  have hT1_zmul : ∀ (z : ℤ) (u : ℝ), (((z : ℝ) * u : ℝ) : T1) = z • (u : T1) := fun z u => by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℤ) : ℝ) * u = ((n : ℤ) : ℝ) * u + u by push_cast; ring, coe_T1_add, ih,
        add_zsmul, one_zsmul]
    | pred n ih =>
      rw [show ((-n - 1 : ℤ) : ℝ) * u = ((-n : ℤ) : ℝ) * u - u by push_cast; ring, coe_T1_sub, ih,
        sub_zsmul, one_zsmul]; abel
  have hu_x : (((u₁ : ℝ) * αSeq (j + 1) : ℝ) : T1) =
      (((u₂ : ℝ) * αSeq (j + 1) + (cₓ : ℝ) / (M j : ℝ) : ℝ) : T1) := by
    rw [hu_eq]
    have hexp : ((u₂ : ℝ) + (cₓ : ℝ) * (eParam j : ℝ) + (cᵧ : ℝ) * (dParam j : ℝ) +
        (q : ℝ) * (Q (j + 1) : ℝ)) * αSeq (j + 1) =
        (u₂ : ℝ) * αSeq (j + 1) + (cₓ : ℝ) * ((eParam j : ℝ) * αSeq (j + 1)) +
        (cᵧ : ℝ) * ((dParam j : ℝ) * αSeq (j + 1)) + (q : ℝ) * ((Q (j + 1) : ℝ) * αSeq (j + 1)) := by ring
    rw [hexp, coe_T1_add, coe_T1_add, coe_T1_add, hT1_zmul, hT1_zmul, hT1_zmul,
      coe_T1_eParam_mul_αSeq, coe_T1_dParam_mul_αSeq, coe_T1_Q_mul_αSeq,
      smul_zero, smul_zero, add_zero, add_zero, coe_T1_add]
    congr 1; rw [← hT1_zmul]; congr 1; ring
  have hu_y : (((u₁ : ℝ) * βSeq (j + 1) : ℝ) : T1) =
      (((u₂ : ℝ) * βSeq (j + 1) + (cₓ : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (cᵧ : ℝ) / (M j : ℝ) : ℝ) : T1) := by
    rw [hu_eq]
    have hexp : ((u₂ : ℝ) + (cₓ : ℝ) * (eParam j : ℝ) + (cᵧ : ℝ) * (dParam j : ℝ) +
        (q : ℝ) * (Q (j + 1) : ℝ)) * βSeq (j + 1) =
        (u₂ : ℝ) * βSeq (j + 1) + (cₓ : ℝ) * ((eParam j : ℝ) * βSeq (j + 1)) +
        (cᵧ : ℝ) * ((dParam j : ℝ) * βSeq (j + 1)) + (q : ℝ) * ((Q (j + 1) : ℝ) * βSeq (j + 1)) := by ring
    rw [hexp, coe_T1_add, coe_T1_add, coe_T1_add, hT1_zmul, hT1_zmul, hT1_zmul,
      coe_T1_eParam_mul_βSeq, coe_T1_dParam_mul_βSeq, coe_T1_Q_mul_βSeq,
      smul_zero, add_zero, coe_T1_add, coe_T1_add]
    congr 1
    · congr 1; rw [← hT1_zmul]; congr 1; ring
    · rw [← hT1_zmul]; congr 1; ring
  rw [hu_x, hu_y]
  refine (HMap_lip_T1 (j + 1) _ _ _ _).trans ?_
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.mpr (M_pos j)
  have hM1 : (1 : ℝ) ≤ M j := Nat.one_le_cast.mpr (M_pos j)
  have hcx_r : |(cₓ : ℝ)| ≤ 4 := by exact_mod_cast hcx
  have hcy_r : |(cᵧ : ℝ)| ≤ 8 := by exact_mod_cast hcy
  have hdx : dist (((u₂ : ℝ) * αSeq (j + 1) + (cₓ : ℝ) / (M j : ℝ) : ℝ) : T1)
      (((u₂ : ℝ) * αSeq (j + 1) : ℝ) : T1) ≤ 4 / (M j : ℝ) := by
    refine (dist_coe_T1_le_abs _ _).trans ?_
    rw [add_sub_cancel_left, abs_div, abs_of_pos hMpos]
    exact div_le_div_of_nonneg_right hcx_r hMpos.le
  have hdy : dist (((u₂ : ℝ) * βSeq (j + 1) + (cₓ : ℝ) / ((M j : ℝ) * (M j : ℝ)) +
        (cᵧ : ℝ) / (M j : ℝ) : ℝ) : T1)
      (((u₂ : ℝ) * βSeq (j + 1) : ℝ) : T1) ≤ 12 / (M j : ℝ) := by
    refine (dist_coe_T1_le_abs _ _).trans ?_
    rw [show (u₂ : ℝ) * βSeq (j + 1) + (cₓ : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (cᵧ : ℝ) / (M j : ℝ) -
        (u₂ : ℝ) * βSeq (j + 1) = (cₓ : ℝ) / ((M j : ℝ) * (M j : ℝ)) + (cᵧ : ℝ) / (M j : ℝ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (mul_pos hMpos hMpos), abs_of_pos hMpos]
    have h1 : |(cₓ : ℝ)| / ((M j : ℝ) * (M j : ℝ)) ≤ 4 / (M j : ℝ) := by
      calc |(cₓ : ℝ)| / ((M j : ℝ) * (M j : ℝ))
          ≤ 4 / ((M j : ℝ) * (M j : ℝ)) := div_le_div_of_nonneg_right hcx_r (mul_pos hMpos hMpos).le
        _ ≤ 4 / (M j : ℝ) := div_le_div_of_nonneg_left (by norm_num) hMpos (le_mul_of_one_le_right hMpos.le hM1)
    have h2 : |(cᵧ : ℝ)| / (M j : ℝ) ≤ 8 / (M j : ℝ) := div_le_div_of_nonneg_right hcy_r hMpos.le
    calc |(cₓ : ℝ)| / ((M j : ℝ) * (M j : ℝ)) + |(cᵧ : ℝ)| / (M j : ℝ)
        ≤ 4 / (M j : ℝ) + 8 / (M j : ℝ) := add_le_add h1 h2
      _ = 12 / (M j : ℝ) := by ring
  have hΛ : Λ (j + 1) ≤ 2 * (Q j : ℝ) := Λ_succ_le j
  have hM : (M j : ℝ) = (2 : ℝ) ^ (j + 12) * (Q j : ℝ) ^ 3 := by exact_mod_cast M_eq j
  have hQ1 : (1 : ℝ) ≤ Q j := Nat.one_le_cast.mpr (Q_pos j)
  have hQpos : (0 : ℝ) < Q j := by linarith
  have hfinal : 12 / (M j : ℝ) + 2 * (Q j : ℝ) * (4 / (M j : ℝ)) ≤ (1 / 2 : ℝ) ^ (j + 6) := by
    rw [show 12 / (M j : ℝ) + 2 * (Q j : ℝ) * (4 / (M j : ℝ)) = (12 + 8 * (Q j : ℝ)) / (M j : ℝ) by ring,
      hM, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (j + 12) = 64 * (2 : ℝ) ^ (j + 6) := by
      rw [show j + 12 = (j + 6) + 6 by omega, pow_add]; norm_num; ring
    rw [hpow]
    have hQ3 : (Q j : ℝ) ≤ (Q j : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (Q j : ℝ) ^ 2 := one_le_pow₀ hQ1
      calc (Q j : ℝ) = (Q j : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Q j : ℝ) * (Q j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hQpos.le
        _ = (Q j : ℝ) ^ 3 := by ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 6) := by positivity
    calc (12 + 8 * (Q j : ℝ)) * (2 : ℝ) ^ (j + 6)
        ≤ (64 * (Q j : ℝ) ^ 3) * (2 : ℝ) ^ (j + 6) :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = 1 * (64 * (2 : ℝ) ^ (j + 6) * (Q j : ℝ) ^ 3) := by ring
  apply max_le
  · calc dist _ _ ≤ 4 / (M j : ℝ) := hdx
      _ ≤ 12 / (M j : ℝ) + 2 * (Q j : ℝ) * (4 / (M j : ℝ)) := by
          have : 0 ≤ 2 * (Q j : ℝ) * (4 / (M j : ℝ)) := by positivity
          have : 4 / (M j : ℝ) ≤ 12 / (M j : ℝ) := by gcongr; norm_num
          linarith
      _ ≤ (1 / 2 : ℝ) ^ (j + 6) := hfinal
  · calc dist _ _ + Λ (j + 1) * dist _ _
        ≤ 12 / (M j : ℝ) + (2 * (Q j : ℝ)) * (4 / (M j : ℝ)) :=
          add_le_add hdy (mul_le_mul hΛ hdx dist_nonneg (by positivity))
      _ ≤ (1 / 2 : ℝ) ^ (j + 6) := hfinal

lemma exists_good_offset (q b₁ b₂ b₁' b₂' : ℕ) (h1 : b₂ - b₁ < 3 * q) (h2 : b₂' - b₁' < 3 * q) :
    ∃ s₀ : ℕ, (s₀ = 0 ∨ s₀ = 5 * q ∨ s₀ = 10 * q) ∧
      (b₂ ≤ 20 * q + s₀ ∨ 21 * q + s₀ ≤ b₁) ∧
      (b₂' ≤ 20 * q + s₀ ∨ 21 * q + s₀ ≤ b₁') := by
  by_cases h0 : (b₂ ≤ 20 * q ∨ 21 * q ≤ b₁) ∧ (b₂' ≤ 20 * q ∨ 21 * q ≤ b₁')
  · exact ⟨0, Or.inl rfl, by simpa using h0.1, by simpa using h0.2⟩
  · by_cases h5 : (b₂ ≤ 25 * q ∨ 26 * q ≤ b₁) ∧ (b₂' ≤ 25 * q ∨ 26 * q ≤ b₁')
    · exact ⟨5 * q, Or.inr (Or.inl rfl), by omega, by omega⟩
    · refine ⟨10 * q, Or.inr (Or.inr rfl), ?_, ?_⟩ <;> omega

/-- Core modular jump lemma on an abstract chunked index list L. -/
lemma rho_window_diff_mod (j pos₁ pos₂ : ℕ) {L : List ℕ}
    (hchunk : IsChunked j (List.range (Q (j + 1))) L)
    (hpos1 : pos₁ + 40 * Q (j + 1) ≤ L.length)
    (hpos2 : pos₂ + 40 * Q (j + 1) ≤ L.length)
    (hmatch : ∀ s < 40 * Q (j + 1),
      (wList (j + 1)).getD (L.getD (pos₁ + s) 0) 0 = (wList (j + 1)).getD (L.getD (pos₂ + s) 0) 0)
    (hlt : ∀ s < 40 * Q (j + 1), L.getD (pos₁ + s) 0 < Q (j + 1) ∧ L.getD (pos₂ + s) 0 < Q (j + 1)) :
    ∃ cₓ cᵧ : ℤ, |cₓ| ≤ 4 ∧ |cᵧ| ≤ 8 ∧
      (L.getD (pos₁ + 20 * Q (j + 1)) 0 : ℤ) - (L.getD (pos₂ + 20 * Q (j + 1)) 0 : ℤ) ≡
        cₓ * (eParam j : ℤ) + cᵧ * (dParam j : ℤ) [ZMOD (Q (j + 1) : ℤ)] := by
  set q := Q (j + 1)
  have hq : 0 < q := Q_pos (j + 1)
  obtain ⟨b₁, b₂, u₁, u₂, off, g, hb₁₂, hb₂W, hgap, hg, hL1, hmod1, hMid, hoff0, hoffEnd, hL2, hu₂0⟩ :=
    isChunked_window j List.length_range hchunk pos₁ (40 * q) (by omega) hpos1 0
  obtain ⟨b₁', b₂', u₁', u₂', off', g', hb₁₂', hb₂W', hgap', hg', hL1', hmod1', hMid', hoff0', hoffEnd', hL2', hu₂0'⟩ :=
    isChunked_window j List.length_range hchunk pos₂ (40 * q) (by omega) hpos2 0
  obtain ⟨s₀, hs₀_cases, hdisj1, hdisj2⟩ := exists_good_offset q b₁ b₂ b₁' b₂' hgap hgap'
  have hs₀_le : s₀ ≤ 10 * q := by rcases hs₀_cases with rfl | rfl | rfl <;> omega
  set p := 20 * q
  set p' := 20 * q + s₀
  have hp_le : p ≤ p' := by omega
  have hp'_lt : p' < 40 * q := by omega
  have hpure1 : ∀ r < q, L.getD (pos₁ + (p' + r)) 0 = (L.getD (pos₁ + p') 0 + r) % q := by
    intro r hr
    rcases hdisj1 with hge | hlt1
    · rw [hL2 (p' + r) (by omega) (by omega), hL2 p' (by omega) hp'_lt,
        getD_range (Nat.mod_lt _ hq), getD_range (Nat.mod_lt _ hq)]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show u₂ + (p' + r - b₂) = u₂ + (p' - b₂) + r by omega]
    · rw [hL1 (p' + r) (by omega), hL1 p' (by omega),
        getD_range (Nat.mod_lt _ hq), getD_range (Nat.mod_lt _ hq)]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← add_assoc]
  have hpure2 : ∀ r < q, L.getD (pos₂ + (p' + r)) 0 = (L.getD (pos₂ + p') 0 + r) % q := by
    intro r hr
    rcases hdisj2 with hge | hlt2
    · rw [hL2' (p' + r) (by omega) (by omega), hL2' p' (by omega) hp'_lt,
        getD_range (Nat.mod_lt _ hq), getD_range (Nat.mod_lt _ hq)]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show u₂' + (p' + r - b₂') = u₂' + (p' - b₂') + r by omega]
    · rw [hL1' (p' + r) (by omega), hL1' p' (by omega),
        getD_range (Nat.mod_lt _ hq), getD_range (Nat.mod_lt _ hq)]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← add_assoc]
  have hsame_p' : L.getD (pos₁ + p') 0 = L.getD (pos₂ + p') 0 := by
    refine wList_primitive (j + 1) (hlt p' hp'_lt).1 (hlt p' hp'_lt).2 (fun r hr => ?_)
    rw [← hpure1 r hr, ← hpure2 r hr]
    exact hmatch (p' + r) (by omega)
  obtain ⟨cx1, cy1, hcx1, hcy1, hjump1⟩ := window_jump_mod j pos₁ (40 * q) b₁ b₂ u₁ u₂ off p p'
    hb₁₂ hp_le hp'_lt (hdisj1.elim Or.inr fun h => Or.inl (by omega)) hg hL1 hmod1 hMid hoff0 hoffEnd hL2 hu₂0
  obtain ⟨cx2, cy2, hcx2, hcy2, hjump2⟩ := window_jump_mod j pos₂ (40 * q) b₁' b₂' u₁' u₂' off' p p'
    hb₁₂' hp_le hp'_lt (hdisj2.elim Or.inr fun h => Or.inl (by omega)) hg' hL1' hmod1' hMid' hoff0' hoffEnd' hL2' hu₂0'
  refine ⟨cx2 - cx1, cy2 - cy1, ?_, ?_, ?_⟩
  · have := abs_sub cx2 cx1; linarith
  · have := abs_sub cy2 cy1; linarith
  · have hsub := hjump2.sub hjump1
    rw [hsame_p'] at hsub
    have hlhs : ((L.getD (pos₂ + p') 0 : ℤ) - (L.getD (pos₂ + p) 0 : ℤ)) -
        ((L.getD (pos₂ + p') 0 : ℤ) - (L.getD (pos₁ + p) 0 : ℤ)) =
        (L.getD (pos₁ + p) 0 : ℤ) - (L.getD (pos₂ + p) 0 : ℤ) := by ring
    have hrhs : (((p' - p : ℕ) : ℤ) + cx2 * (eParam j : ℤ) + cy2 * (dParam j : ℤ)) -
        (((p' - p : ℕ) : ℤ) + cx1 * (eParam j : ℤ) + cy1 * (dParam j : ℤ)) =
        (cx2 - cx1) * (eParam j : ℤ) + (cy2 - cy1) * (dParam j : ℤ) := by ring
    rw [hlhs, hrhs] at hsub
    exact hsub

/-- Uniform continuity of the orbit map t |-> SHomeo^t (0, 0) in the symbolic topology of xStar. -/
lemma orbit_uniform_cont (j : ℕ) (t₁ t₂ : ℤ)
    (hmatch : ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s → s < (20 * Q (j + 1) : ℤ) →
      xStar (t₁ + s) = xStar (t₂ + s)) :
    dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₁) (0, 0))
      (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₂) (0, 0)) ≤ (1 / 2 : ℝ) ^ j := by
  set q := Q (j + 1)
  set n := t₁.natAbs + t₂.natAbs + 30 * q + 1
  have hn1 : 1 ≤ n := by omega
  have hQn_gt : t₁.natAbs + t₂.natAbs + 30 * q < Q (j + 1 + n) :=
    lt_of_lt_of_le (lt_Q_succ (t₁.natAbs + t₂.natAbs + 30 * q)) (Q_mono (by omega))
  set L := rhoStep j n ++ rhoStep j n
  have hchunk : IsChunked j (List.range q) L :=
    (rhoStep_isChunked j n hn1).append (rhoStep_isChunked j n hn1)
  have hLlen : L.length = 2 * Q (j + 1 + n) := by
    simp only [L, List.length_append, rhoStep_length]; omega
  set pos₁ := (t₁ - (20 * q : ℤ) + (Q (j + 1 + n) : ℤ)).toNat
  set pos₂ := (t₂ - (20 * q : ℤ) + (Q (j + 1 + n) : ℤ)).toNat
  have hpos1 : pos₁ + 40 * q ≤ L.length := by rw [hLlen]; omega
  have hpos2 : pos₂ + 40 * q ≤ L.length := by rw [hLlen]; omega
  have hL_eq1 : ∀ s < 40 * q, L.getD (pos₁ + s) 0 = rhoLim j (t₁ + ((s : ℤ) - (20 * q : ℤ))) := by
    intro s hs
    have hlo : -(Q (j + 1 + n) : ℤ) ≤ t₁ + ((s : ℤ) - (20 * q : ℤ)) := by omega
    have hhi : t₁ + ((s : ℤ) - (20 * q : ℤ)) < (Q (j + 1 + n) : ℤ) := by omega
    rw [rhoLim_eq_rhoApprox (n := n) hlo hhi]
    unfold rhoApprox
    rw [← getD_double_mod (rhoStep_length j n) (Q_pos _) _ hlo hhi 0,
      show pos₁ + s = (t₁ + ((s : ℤ) - (20 * q : ℤ)) + (Q (j + 1 + n) : ℤ)).toNat by omega]
  have hL_eq2 : ∀ s < 40 * q, L.getD (pos₂ + s) 0 = rhoLim j (t₂ + ((s : ℤ) - (20 * q : ℤ))) := by
    intro s hs
    have hlo : -(Q (j + 1 + n) : ℤ) ≤ t₂ + ((s : ℤ) - (20 * q : ℤ)) := by omega
    have hhi : t₂ + ((s : ℤ) - (20 * q : ℤ)) < (Q (j + 1 + n) : ℤ) := by omega
    rw [rhoLim_eq_rhoApprox (n := n) hlo hhi]
    unfold rhoApprox
    rw [← getD_double_mod (rhoStep_length j n) (Q_pos _) _ hlo hhi 0,
      show pos₂ + s = (t₂ + ((s : ℤ) - (20 * q : ℤ)) + (Q (j + 1 + n) : ℤ)).toNat by omega]
  obtain ⟨cx, cy, hcx, hcy, hmod⟩ := rho_window_diff_mod j pos₁ pos₂ hchunk hpos1 hpos2
    (fun s hs => by
      rw [hL_eq1 s hs, hL_eq2 s hs, ← xStar_eq_wList_rhoLim, ← xStar_eq_wList_rhoLim]
      exact hmatch ((s : ℤ) - (20 * q : ℤ)) (by omega) (by omega))
    (fun s hs => by
      rw [hL_eq1 s hs, hL_eq2 s hs]
      exact ⟨rhoLim_lt j _, rhoLim_lt j _⟩)
  have hrho1_p : L.getD (pos₁ + 20 * q) 0 = rhoLim j t₁ := by
    rw [hL_eq1 (20 * q) (by have := Q_pos (j + 1); omega),
      show t₁ + (((20 * q : ℕ) : ℤ) - (20 * q : ℤ)) = t₁ by push_cast; ring]
  have hrho2_p : L.getD (pos₂ + 20 * q) 0 = rhoLim j t₂ := by
    rw [hL_eq2 (20 * q) (by have := Q_pos (j + 1); omega),
      show t₂ + (((20 * q : ℕ) : ℤ) - (20 * q : ℤ)) = t₂ by push_cast; ring]
  rw [hrho1_p, hrho2_p] at hmod
  have hTdist : dist ((TMap (j + 1))^[rhoLim j t₁] (0, 0)) ((TMap (j + 1))^[rhoLim j t₂] (0, 0)) ≤
      (1 / 2 : ℝ) ^ (j + 6) :=
    TMap_dist_of_shift j (rhoLim j t₁) (rhoLim j t₂) cx cy hcx hcy hmod
  have htr1 := rhoLim_track j t₁
  have htr2 := rhoLim_track j t₂
  calc dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₁) (0, 0))
          (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₂) (0, 0))
      ≤ dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₁) (0, 0)) ((TMap (j + 1))^[rhoLim j t₁] (0, 0)) +
        dist ((TMap (j + 1))^[rhoLim j t₁] (0, 0)) (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₂) (0, 0)) :=
          dist_triangle _ _ _
    _ ≤ dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₁) (0, 0)) ((TMap (j + 1))^[rhoLim j t₁] (0, 0)) +
        (dist ((TMap (j + 1))^[rhoLim j t₁] (0, 0)) ((TMap (j + 1))^[rhoLim j t₂] (0, 0)) +
         dist ((TMap (j + 1))^[rhoLim j t₂] (0, 0)) (((SHomeo.toEquiv : Equiv.Perm T2) ^ t₂) (0, 0))) := by
          gcongr; exact dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (j + 5) + ((1 / 2 : ℝ) ^ (j + 6) + (1 / 2 : ℝ) ^ (j + 5)) := by
          rw [dist_comm ((TMap (j + 1))^[rhoLim j t₂] (0, 0))]; linarith
    _ ≤ (1 / 2 : ℝ) ^ j := by
          have hp5 : (1 / 2 : ℝ) ^ (j + 5) = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [pow_add]; norm_num; ring
          have hp6 : (1 / 2 : ℝ) ^ (j + 6) = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [pow_add]; norm_num; ring
          rw [hp5, hp6]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
          linarith

lemma exists_approxTime (x : X) (j : ℕ) :
    ∃ t : ℤ, ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s → s < (20 * Q (j + 1) : ℤ) →
      xStar (t + s) = x.1 s := by
  have hopen := isOpen_cylinder_box x.1 (-(20 * Q (j + 1) : ℤ)) (20 * Q (j + 1) : ℤ)
  have hmem : x.1 ∈ {y : ℤ → Fin 2 | ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s →
      s < (20 * Q (j + 1) : ℤ) → y s = x.1 s} := fun _ _ _ => rfl
  obtain ⟨_, hy, ⟨t, rfl⟩⟩ := _root_.mem_closure_iff.mp x.2 _ hopen hmem
  refine ⟨t, fun s hlo hhi => ?_⟩
  have h1 := hy s hlo hhi
  dsimp only at h1
  rw [shift_zpow_apply, add_comm] at h1
  exact h1

/-- Chosen orbit time matching x on [-20 * Q (j + 1), 20 * Q (j + 1)). -/
noncomputable def approxTime (x : X) (j : ℕ) : ℤ :=
  Classical.choose (exists_approxTime x j)

lemma approxTime_spec (x : X) (j : ℕ) :
    ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s → s < (20 * Q (j + 1) : ℤ) →
      xStar (approxTime x j + s) = x.1 s :=
  Classical.choose_spec (exists_approxTime x j)

lemma approxPt_cauchy (x : X) :
    CauchySeq (fun j : ℕ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x j) (0, 0)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmatch : ∀ s : ℤ, -(20 * Q (N + 1) : ℤ) ≤ s → s < (20 * Q (N + 1) : ℤ) →
      xStar (approxTime x m + s) = xStar (approxTime x n + s) := by
    intro s hlo hhi
    have hQm : Q (N + 1) ≤ Q (m + 1) := Q_mono (by omega)
    have hQn : Q (N + 1) ≤ Q (n + 1) := Q_mono (by omega)
    rw [approxTime_spec x m s (by omega) (by omega), approxTime_spec x n s (by omega) (by omega)]
  exact (orbit_uniform_cont N (approxTime x m) (approxTime x n) hmatch).trans_lt hN

/-- The continuous surjective equivariant factor map pi : X -> T2. -/
noncomputable def factorMap (x : X) : T2 :=
  Classical.choose (cauchySeq_tendsto_of_complete (approxPt_cauchy x))

lemma factorMap_tendsto (x : X) :
    Filter.Tendsto (fun j : ℕ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x j) (0, 0))
      Filter.atTop (nhds (factorMap x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (approxPt_cauchy x))

lemma factorMap_dist_le (x : X) (j : ℕ) (t : ℤ)
    (hmatch : ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s → s < (20 * Q (j + 1) : ℤ) →
      xStar (t + s) = x.1 s) :
    dist (factorMap x) (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0)) ≤ (1 / 2 : ℝ) ^ j := by
  have htend : Filter.Tendsto
      (fun m : ℕ => dist (((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x m) (0, 0))
        (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0)))
      Filter.atTop (nhds (dist (factorMap x) (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0)))) :=
    ((continuous_id.dist continuous_const).tendsto _).comp (factorMap_tendsto x)
  refine le_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨j, fun m hm => ?_⟩
  have hQm : Q (j + 1) ≤ Q (m + 1) := Q_mono (by omega)
  refine orbit_uniform_cont j (approxTime x m) t fun s hlo hhi => ?_
  rw [approxTime_spec x m s (by omega) (by omega), hmatch s hlo hhi]

lemma factorMap_orbit (t : ℤ) :
    factorMap ⟨(OMA.S_mo_361055.shift 2 ^ t) xStar, subset_closure ⟨t, rfl⟩⟩ =
      ((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0) := by
  have h0 : dist (factorMap ⟨(OMA.S_mo_361055.shift 2 ^ t) xStar, subset_closure ⟨t, rfl⟩⟩)
      (((SHomeo.toEquiv : Equiv.Perm T2) ^ t) (0, 0)) ≤ 0 := by
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      fun j => factorMap_dist_le _ j t fun s _ _ => ?_
    change xStar (t + s) = (OMA.S_mo_361055.shift 2 ^ t) xStar s
    rw [shift_zpow_apply, add_comm]
  exact dist_le_zero.mp h0

lemma factorMap_continuous : Continuous factorMap := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hopen : IsOpen {y : X | ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s →
      s < (20 * Q (j + 1) : ℤ) → y.1 s = x.1 s} :=
    (isOpen_cylinder_box x.1 (-(20 * Q (j + 1) : ℤ)) (20 * Q (j + 1) : ℤ)).preimage continuous_subtype_val
  have hmem : x ∈ {y : X | ∀ s : ℤ, -(20 * Q (j + 1) : ℤ) ≤ s →
      s < (20 * Q (j + 1) : ℤ) → y.1 s = x.1 s} := fun _ _ _ => rfl
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun y hy => ?_
  have h1 : dist (factorMap x) (((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x j) (0, 0)) ≤
      (1 / 2 : ℝ) ^ j := factorMap_dist_le x j (approxTime x j) (approxTime_spec x j)
  have h2 : dist (factorMap y) (((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x j) (0, 0)) ≤
      (1 / 2 : ℝ) ^ j := factorMap_dist_le y j (approxTime x j) fun s hlo hhi => by
        rw [approxTime_spec x j s hlo hhi, ← hy s hlo hhi]
  have htri := dist_triangle (factorMap y) (((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x j) (0, 0))
    (factorMap x)
  rw [dist_comm (((SHomeo.toEquiv : Equiv.Perm T2) ^ approxTime x j) (0, 0)) (factorMap x)] at htri
  change dist (factorMap y) (factorMap x) < ε
  linarith

lemma factorMap_equivariant :
    ∀ x : X, ∀ hx : OMA.S_mo_361055.shift 2 x.1 ∈ X,
      factorMap ⟨OMA.S_mo_361055.shift 2 x.1, hx⟩ = SHomeo (factorMap x) := by
  intro x hx
  set x' : X := ⟨OMA.S_mo_361055.shift 2 x.1, hx⟩
  have h1 : Filter.Tendsto
      (fun j : ℕ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ (approxTime x (j + 1) + 1)) (0, 0))
      Filter.atTop (nhds (SHomeo (factorMap x))) := by
    have hshift : Filter.Tendsto (fun j : ℕ => j + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hcomp := (SHomeo.continuous.tendsto (factorMap x)).comp ((factorMap_tendsto x).comp hshift)
    refine hcomp.congr fun j => ?_
    dsimp only [Function.comp_apply]
    rw [add_comm (approxTime x (j + 1)) 1, zpow_one_add, Equiv.Perm.mul_apply]
    rfl
  have h2 : Filter.Tendsto
      (fun j : ℕ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ (approxTime x (j + 1) + 1)) (0, 0))
      Filter.atTop (nhds (factorMap x')) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun j hj => ?_⟩
    rw [dist_comm]
    refine (factorMap_dist_le x' j (approxTime x (j + 1) + 1) ?_).trans_lt ?_
    · intro s hlo hhi
      have hQstep : 2 * Q (j + 1) ≤ Q (j + 1 + 1) := by
        rw [Q_succ (j + 1)]
        have hM : 2 ≤ M (j + 1) * M (j + 1) := by have := M_ge (j + 1); nlinarith
        exact Nat.mul_le_mul_right _ hM
      have hQ1 : 1 ≤ Q (j + 1) := Q_pos (j + 1)
      have hEq : approxTime x (j + 1) + 1 + s = approxTime x (j + 1) + (s + 1) := by ring
      rw [hEq]
      exact approxTime_spec x (j + 1) (s + 1) (by omega) (by omega)
    · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) hj).trans_lt hN
  exact tendsto_nhds_unique h2 h1

lemma factorMap_surjective : Function.Surjective factorMap := by
  have hcompX : IsCompact X := (isClosed_closure : IsClosed X).isCompact
  have : CompactSpace X := isCompact_iff_compactSpace.mp hcompX
  have hclosed : IsClosed (Set.range factorMap) :=
    (isCompact_range factorMap_continuous).isClosed
  have hsub : (Set.range fun n : ℤ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ n) (0, 0)) ⊆
      Set.range factorMap := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨(OMA.S_mo_361055.shift 2 ^ t) xStar, subset_closure ⟨t, rfl⟩⟩, factorMap_orbit t⟩
  have hdense : Dense (Set.range fun n : ℤ => ((SHomeo.toEquiv : Equiv.Perm T2) ^ n) (0, 0)) :=
    SHomeo_minimal (0, 0)
  have huniv : Set.range factorMap = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hdense.closure_eq]
    exact closure_minimal hsub hclosed
  intro y
  have hy : y ∈ Set.range factorMap := by rw [huniv]; trivial
  exact hy

end OMA.P_mo_361055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361055.main) := by
  have : Fact ((0 : ℝ) < 1) := OMA.P_mo_361055.fact_zero_lt_one
  intro h
  exact OMA.P_mo_361055.SHomeo_not_equicontinuous
    (h 2 OMA.P_mo_361055.X OMA.P_mo_361055.T2 OMA.P_mo_361055.SHomeo
      OMA.P_mo_361055.factorMap
      OMA.P_mo_361055.X_isMinimalSubshift
      OMA.P_mo_361055.X_linearComplexity
      OMA.P_mo_361055.SHomeo_minimal
      OMA.P_mo_361055.factorMap_continuous
      OMA.P_mo_361055.factorMap_surjective
      OMA.P_mo_361055.factorMap_equivariant)
