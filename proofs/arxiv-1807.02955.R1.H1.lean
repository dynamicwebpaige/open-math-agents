import OMAReductions.R_arxiv_1807_02955_R1

-- Proof of H1 of arxiv-1807.02955.R1: Dirichlet's 1842 Approximation Theorem.
-- Every irrational real number x satisfies 2 in OMA.S_arxiv_1807_02955.exponents x,
-- i.e., there are infinitely many pairs (p, q) in Z x N with q > 0 and
-- 0 < |x - p / q| < 1 / q^2.
-- Completely self-contained proof via the pigeonhole principle on fractional parts
-- {i * x} for i in Fin (Q + 1) partitioned into Q subintervals of [0, 1).
-- Credit: @dynamicwebpaige

namespace OMA.P_arxiv_1807_02955_R1_H1

private lemma dirichlet_approx {x : ℝ} (hx : Irrational x) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧
      0 < |x - (p : ℝ) / (q : ℝ)| ∧
      |x - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let f : Fin (Q + 1) → Fin Q := fun i =>
    ⟨⌊(Q : ℝ) * Int.fract ((i.1 : ℝ) * x)⌋₊,
      (Nat.floor_lt (mul_nonneg hQ_pos.le (Int.fract_nonneg _))).mpr (by
        have hlt : Int.fract ((i.1 : ℝ) * x) < 1 := Int.fract_lt_one _
        nlinarith)⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have ⟨i, j, hij, hfij⟩ : ∃ i j : Fin (Q + 1), i.1 < j.1 ∧ f i = f j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hfab⟩
    · exact ⟨b, a, hgt, hfab.symm⟩
  let k : ℕ := (f i).1
  have hi_eq : ⌊(Q : ℝ) * Int.fract ((i.1 : ℝ) * x)⌋₊ = k := rfl
  have hj_eq : ⌊(Q : ℝ) * Int.fract ((j.1 : ℝ) * x)⌋₊ = k :=
    congrArg Fin.val hfij.symm
  have hi_le : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i.1 : ℝ) * x) := by
    rw [← hi_eq]
    exact Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
  have hi_lt : (Q : ℝ) * Int.fract ((i.1 : ℝ) * x) < (k : ℝ) + 1 := by
    rw [← hi_eq]
    exact Nat.lt_floor_add_one _
  have hj_le : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((j.1 : ℝ) * x) := by
    rw [← hj_eq]
    exact Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
  have hj_lt : (Q : ℝ) * Int.fract ((j.1 : ℝ) * x) < (k : ℝ) + 1 := by
    rw [← hj_eq]
    exact Nat.lt_floor_add_one _
  have hmul_abs :
      |(Q : ℝ) * (Int.fract ((j.1 : ℝ) * x) - Int.fract ((i.1 : ℝ) * x))| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hQ_pos] at hmul_abs
  have hdiff_lt : |Int.fract ((j.1 : ℝ) * x) - Int.fract ((i.1 : ℝ) * x)| < 1 / (Q : ℝ) := by
    rw [lt_div_iff₀ hQ_pos]
    linarith
  let q : ℕ := j.1 - i.1
  let p : ℤ := ⌊(j.1 : ℝ) * x⌋ - ⌊(i.1 : ℝ) * x⌋
  have hq1 : 1 ≤ q := by omega
  have hqQ : q ≤ Q := by
    have hj_le_Q : j.1 ≤ Q := Nat.lt_succ_iff.mp j.2
    omega
  have hqx_eq :
      (q : ℝ) * x - (p : ℝ) = Int.fract ((j.1 : ℝ) * x) - Int.fract ((i.1 : ℝ) * x) := by
    have hq_cast : (q : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := Nat.cast_sub hij.le
    have hp_cast : (p : ℝ) = (⌊(j.1 : ℝ) * x⌋ : ℝ) - (⌊(i.1 : ℝ) * x⌋ : ℝ) := by
      simp [p]
    rw [hq_cast, hp_cast, Int.fract, Int.fract]
    ring
  have hqx_lt : |(q : ℝ) * x - (p : ℝ)| < 1 / (Q : ℝ) := by
    rw [hqx_eq]
    exact hdiff_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hdiv_eq : x - (p : ℝ) / (q : ℝ) = ((q : ℝ) * x - (p : ℝ)) / (q : ℝ) := by
    field_simp
  have hlt_qQ : |x - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := by
    rw [hdiv_eq, abs_div, abs_of_pos hq_pos]
    calc
      |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) < (1 / (Q : ℝ)) / (q : ℝ) :=
        div_lt_div_of_pos_right hqx_lt hq_pos
      _ = 1 / ((q : ℝ) * (Q : ℝ)) := by ring
  have hne : x ≠ (p : ℝ) / (q : ℝ) := by
    intro heq
    apply hx
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    push_cast
    exact heq.symm
  have hpos : 0 < |x - (p : ℝ) / (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact ⟨p, q, hq1, hqQ, hpos, hlt_qQ⟩

private lemma two_mem_exponents_of_irrational :
    ∀ x : ℝ, Irrational x → (2 : ℝ) ∈ OMA.S_arxiv_1807_02955.exponents x := by
  intro x hx hfin
  let F : Finset (ℤ × ℕ) := hfin.toFinset
  rcases F.eq_empty_or_nonempty with hF | hF
  · obtain ⟨p, q, hq1, hqQ, hpos, hlt⟩ := dirichlet_approx hx (le_refl 1)
    have hq_eq : q = 1 := by omega
    subst hq_eq
    have hmemS :
        (p, 1) ∈ {pq : ℤ × ℕ | 0 < pq.2 ∧ 0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
          |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (2 : ℝ)} := by
      refine ⟨Nat.zero_lt_one, hpos, ?_⟩
      simpa using hlt
    have hmemF : (p, 1) ∈ F := hfin.mem_toFinset.mpr hmemS
    simp [hF] at hmemF
  · let δ : ℝ := F.inf' hF (fun pq => |x - (pq.1 : ℝ) / (pq.2 : ℝ)|)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff hF]
      intro pq hpq
      exact (hfin.mem_toFinset.mp hpq).2.1
    let Q : ℕ := Nat.ceil (1 / δ) + 1
    have hQ1 : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le _)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
    have hQ_inv : 1 / (Q : ℝ) < δ := by
      have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
      have hltQ : 1 / δ < (Q : ℝ) := by
        simp only [Q, Nat.cast_add, Nat.cast_one]
        linarith
      rw [div_lt_iff₀ hQ_pos]
      rw [div_lt_iff₀ hδ_pos] at hltQ
      linarith
    obtain ⟨p, q, hq1, hqQ, hpos, hlt⟩ := dirichlet_approx hx hQ1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
    have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
    have hlt_sq : |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      refine lt_of_lt_of_le hlt ?_
      apply one_div_le_one_div_of_le (sq_pos_of_pos hq_pos)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hq_le_Q hq_pos.le
    have hmemS :
        (p, q) ∈ {pq : ℤ × ℕ | 0 < pq.2 ∧ 0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
          |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (2 : ℝ)} :=
      ⟨hq1, hpos, hlt_sq⟩
    have hmemF : (p, q) ∈ F := hfin.mem_toFinset.mpr hmemS
    have hδ_le : δ ≤ |x - (p : ℝ) / (q : ℝ)| := Finset.inf'_le _ hmemF
    have hlt_Q : |x - (p : ℝ) / (q : ℝ)| < 1 / (Q : ℝ) := by
      refine lt_of_lt_of_le hlt ?_
      apply one_div_le_one_div_of_le hQ_pos
      calc
        (Q : ℝ) = 1 * (Q : ℝ) := (one_mul _).symm
        _ ≤ (q : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_right hq_ge_one hQ_pos.le
    linarith

end OMA.P_arxiv_1807_02955_R1_H1

theorem OMA.solution : OMA.R_arxiv_1807_02955_R1.H1 :=
  OMA.P_arxiv_1807_02955_R1_H1.two_mem_exponents_of_irrational
