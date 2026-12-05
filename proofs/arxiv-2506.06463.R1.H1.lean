-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2506_06463_R1

namespace OMA.KatznelsonLower

open Finset

private lemma log_le_harmonic (X : ℕ) :
    Real.log ((X : ℝ) + 1) ≤ ∑ k ∈ Icc 1 X, (1 : ℝ) / (k : ℝ) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X + 1)]
    have hx : (0 : ℝ) < (X : ℝ) + 1 := by positivity
    have hx1 : (0 : ℝ) < (X : ℝ) + 2 := by positivity
    have hstep : Real.log (((X + 1 : ℕ) : ℝ) + 1) - Real.log ((X : ℝ) + 1) ≤
        1 / ((X + 1 : ℕ) : ℝ) := by
      have hcast1 : (((X + 1 : ℕ) : ℝ) + 1) = (X : ℝ) + 2 := by push_cast; ring
      have hcast2 : ((X + 1 : ℕ) : ℝ) = (X : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2, ← Real.log_div hx1.ne' hx.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
      have heq : ((X : ℝ) + 2) / ((X : ℝ) + 1) - 1 = 1 / ((X : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

private lemma sum_inv_sq_le_two_sub {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hdiff : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1) ^ 2 =
        1 / ((N : ℝ) * ((N : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    have hnonneg : (0 : ℝ) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ 2) := by positivity
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    have h := sum_inv_sq_le_two_sub (Nat.succ_pos N)
    have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma harmonic_le_two_mul_totient_sum (X : ℕ) :
    ∑ k ∈ Icc 1 X, (1 : ℝ) / (k : ℝ) ≤
      2 * ∑ d ∈ Icc 1 X, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
  have h1 : ∑ k ∈ Icc 1 X, (1 : ℝ) / (k : ℝ) =
      ∑ k ∈ Icc 1 X, ∑ d ∈ k.divisors, (Nat.totient d : ℝ) / (k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [← Finset.sum_div]
    have htot : ∑ d ∈ k.divisors, (Nat.totient d : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.sum_totient k
    rw [htot]
    field_simp
  have h1' : ∑ k ∈ Icc 1 X, ∑ d ∈ k.divisors, (Nat.totient d : ℝ) / (k : ℝ) ^ 2 =
      ∑ x ∈ (Icc 1 X).sigma Nat.divisors, (Nat.totient x.2 : ℝ) / (x.1 : ℝ) ^ 2 :=
    (Finset.sum_sigma (Icc 1 X) Nat.divisors
      (fun x => (Nat.totient x.2 : ℝ) / (x.1 : ℝ) ^ 2)).symm
  rw [h1, h1']
  have h2 : ∑ x ∈ (Icc 1 X).sigma Nat.divisors, (Nat.totient x.2 : ℝ) / (x.1 : ℝ) ^ 2 =
      ∑ y ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)),
        (Nat.totient y.1 : ℝ) / ((y.1 * y.2 : ℕ) : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun y => ⟨y.1 * y.2, y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_sigma] at hx ⊢
      obtain ⟨hx1, hx2⟩ := hx
      have hk1 : 1 ≤ x.1 := (mem_Icc.mp hx1).1
      have hkX : x.1 ≤ X := (mem_Icc.mp hx1).2
      have hdvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hx2
      have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hdvd
      refine ⟨mem_Icc.mpr ⟨hdpos, hdle.trans hkX⟩, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hkX⟩⟩
      exact Nat.div_pos hdle hdpos
    · intro y hy
      rw [mem_sigma] at hy ⊢
      obtain ⟨hy1, hy2⟩ := hy
      have hd1 : 1 ≤ y.1 := (mem_Icc.mp hy1).1
      have hm1 : 1 ≤ y.2 := (mem_Icc.mp hy2).1
      have hmle : y.2 ≤ X / y.1 := (mem_Icc.mp hy2).2
      have hmul_pos : 1 ≤ y.1 * y.2 := Nat.mul_pos hd1 hm1
      have hmul_le : y.1 * y.2 ≤ X :=
        (Nat.mul_le_mul_left y.1 hmle).trans (Nat.mul_div_le X y.1)
      exact ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, Nat.ne_of_gt hmul_pos⟩⟩
    · intro x hx
      rw [mem_sigma] at hx
      have hdvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hx.2
      exact Sigma.ext (Nat.mul_div_cancel' hdvd) (heq_of_eq rfl)
    · intro y hy
      rw [mem_sigma] at hy
      have hdpos : 0 < y.1 := (mem_Icc.mp hy.1).1
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 hdpos))
    · intro x hx
      rw [mem_sigma] at hx
      have hdvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hx.2
      rw [Nat.mul_div_cancel' hdvd]
  rw [h2, Finset.sum_sigma]
  have h3 : ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d),
        (Nat.totient d : ℝ) / ((d * m : ℕ) : ℝ) ^ 2 =
      ∑ d ∈ Icc 1 X, ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) *
        ∑ m ∈ Icc 1 (X / d), (1 : ℝ) / (m : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [h3]
  calc ∑ d ∈ Icc 1 X, ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) *
          ∑ m ∈ Icc 1 (X / d), (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ d ∈ Icc 1 X, ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) * 2 := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two (X / d)) (by positivity)
    _ = 2 * ∑ d ∈ Icc 1 X, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]

private lemma half_log_le_totient_sum (X : ℕ) :
    (1 / 2 : ℝ) * Real.log ((X : ℝ) + 1) ≤
      ∑ d ∈ Icc 1 X, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
  have h1 := log_le_harmonic X
  have h2 := harmonic_le_two_mul_totient_sum X
  linarith

private def coprimeSet (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun a0 => Nat.Coprime a0 M)

private lemma card_coprimeSet {M : ℕ} (hM : 1 ≤ M) :
    (coprimeSet M).card = Nat.totient M := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp [coprimeSet, Nat.totient_one]
  · rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [coprimeSet, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hcop⟩
      refine ⟨?_, hcop.symm⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exfalso
        simp only [Nat.Coprime, Nat.gcd_self] at hcop
        omega
      · exact hlt
    · rintro ⟨hlt, hcop⟩
      refine ⟨⟨?_, le_of_lt hlt⟩, hcop.symm⟩
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp only [Nat.Coprime, Nat.gcd_zero_right] at hcop
      omega

private abbrev Param (k : ℕ) := Σ _M : ℕ, ℕ × (Fin k → ℕ)

private def paramsAt (k M : ℕ) : Finset (ℕ × (Fin k → ℕ)) :=
  coprimeSet M ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 M)

private def params (k X : ℕ) : Finset (Param k) :=
  (Icc 1 X).sigma (fun M => paramsAt k M)

private lemma card_paramsAt (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (paramsAt k M).card = Nat.totient M * M ^ k := by
  simp [paramsAt, card_product, card_coprimeSet hM, Fintype.card_piFinset]

private def paramHead {k : ℕ} (p : Param k) : Fin (k + 1) → ℤ :=
  Fin.cons (p.2.1 : ℤ) (fun j => (p.2.2 j : ℤ))

private def paramVec {k : ℕ} (p : Param k) : Fin (k + 2) → ℤ :=
  Fin.snoc (paramHead p) (p.1 : ℤ)

private def boxHead (k L : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  Fintype.piFinset (fun _ : Fin (k + 1) => range (L + 1))

private def dotNat {k : ℕ} (p : Param k) (r : Fin (k + 1) → ℕ) : ℕ :=
  p.2.1 * r 0 + ∑ j : Fin k, p.2.2 j * r j.succ

private def rowHead (k L : ℕ) (p : Param k) : Finset (Fin (k + 1) → ℕ) :=
  (boxHead k L).filter (fun r => p.1 ∣ dotNat p r)

private def fullRow {k : ℕ} (p : Param k) (r : Fin (k + 1) → ℕ) : Fin (k + 2) → ℤ :=
  Fin.snoc (fun j : Fin (k + 1) => (r j : ℤ)) (-((dotNat p r / p.1 : ℕ) : ℤ))

private lemma fullRow_dot_paramVec {k L : ℕ} {p : Param k} {r : Fin (k + 1) → ℕ}
    (hr : r ∈ rowHead k L p) :
    ∑ j : Fin (k + 2), fullRow p r j * paramVec p j = 0 := by
  have hdvd : p.1 ∣ dotNat p r := (mem_filter.mp hr).2
  rw [Fin.sum_univ_castSucc]
  simp only [fullRow, paramVec, Fin.snoc_castSucc, Fin.snoc_last]
  have hhead : ∑ j : Fin (k + 1), (r j : ℤ) * paramHead p j = (dotNat p r : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [paramHead, Fin.cons_zero, Fin.cons_succ, dotNat]
    push_cast
    rw [mul_comm (r 0 : ℤ) (p.2.1 : ℤ)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdiv : ((dotNat p r / p.1 : ℕ) : ℤ) * (p.1 : ℤ) = (dotNat p r : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [hhead]
  linarith

private lemma fullRow_abs_le {k L X : ℕ} {T : ℝ} {p : Param k} {r : Fin (k + 1) → ℕ}
    (hp : p ∈ params k X) (hr : r ∈ rowHead k L p)
    (hLT : ((k + 2 : ℕ) : ℝ) * (L : ℝ) ≤ T) :
    ∀ j : Fin (k + 2), |(fullRow p r j : ℝ)| ≤ T := by
  rw [params, mem_sigma] at hp
  obtain ⟨hpM, hpq⟩ := hp
  have hM1 : 1 ≤ p.1 := (mem_Icc.mp hpM).1
  rw [paramsAt, mem_product] at hpq
  have ha0 : p.2.1 ≤ p.1 := (mem_Icc.mp (mem_filter.mp hpq.1).1).2
  have hamid : ∀ j : Fin k, p.2.2 j ≤ p.1 := fun j =>
    (mem_Icc.mp (Fintype.mem_piFinset.mp hpq.2 j)).2
  have hrL : ∀ j : Fin (k + 1), r j ≤ L := fun j =>
    Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hr).1 j))
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hkn : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  have hLleT : (L : ℝ) ≤ T := by nlinarith
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp only [fullRow, Fin.snoc_last, Int.cast_neg, Int.cast_natCast, abs_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hdot_le : dotNat p r ≤ p.1 * ((k + 1) * L) := by
      unfold dotNat
      have h0 : p.2.1 * r 0 ≤ p.1 * L := Nat.mul_le_mul ha0 (hrL 0)
      have hs : ∑ i : Fin k, p.2.2 i * r i.succ ≤ k * (p.1 * L) := by
        calc ∑ i : Fin k, p.2.2 i * r i.succ
            ≤ ∑ _i : Fin k, p.1 * L :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hamid i) (hrL i.succ)
          _ = k * (p.1 * L) := by simp
      calc p.2.1 * r 0 + ∑ i : Fin k, p.2.2 i * r i.succ
          ≤ p.1 * L + k * (p.1 * L) := Nat.add_le_add h0 hs
        _ = p.1 * ((k + 1) * L) := by ring
    have hq_le : dotNat p r / p.1 ≤ (k + 1) * L := by
      calc dotNat p r / p.1
          ≤ (p.1 * ((k + 1) * L)) / p.1 := Nat.div_le_div_right hdot_le
        _ = (k + 1) * L := Nat.mul_div_cancel_left _ (by omega)
    have hq_real : ((dotNat p r / p.1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast hq_le
    have hstep : ((k + 1 : ℕ) : ℝ) * (L : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (L : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hL0
      exact_mod_cast (by omega : k + 1 ≤ k + 2)
    linarith
  · intro i
    simp only [fullRow, Fin.snoc_castSucc, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hri : (r i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hrL i
    linarith

private lemma card_mod_congr_ge (L M a0 s : ℕ) (hM : 1 ≤ M) (hcop : Nat.Coprime a0 M) :
    (L + 1) / M ≤ ((range (L + 1)).filter (fun r0 => M ∣ a0 * r0 + s)).card := by
  have : NeZero M := ⟨by omega⟩
  let v : (ZMod M)ˣ := ZMod.unitOfCoprime a0 hcop
  let x : ZMod M := -(v⁻¹ : ZMod M) * (s : ZMod M)
  let u : ℕ := x.val
  have hu_lt : u < M := ZMod.val_lt x
  have hu_dvd : M ∣ a0 * u + s := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hu_cast : (u : ZMod M) = x := ZMod.natCast_zmod_val x
    have hv_cast : (a0 : ZMod M) = (v : ZMod M) := (ZMod.coe_unitOfCoprime a0 hcop).symm
    rw [hu_cast, hv_cast]
    dsimp only [x]
    calc (v : ZMod M) * (-(v⁻¹ : ZMod M) * (s : ZMod M)) + (s : ZMod M)
        = -((v : ZMod M) * (v⁻¹ : ZMod M)) * (s : ZMod M) + (s : ZMod M) := by ring
      _ = -(1 : ZMod M) * (s : ZMod M) + (s : ZMod M) := by simp
      _ = 0 := by ring
  let g : ℕ → ℕ := fun t => t * M + u
  rw [← Finset.card_range ((L + 1) / M)]
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro t ht
    rw [mem_coe, mem_range] at ht
    rw [mem_coe, mem_filter, mem_range]
    constructor
    · have ht1 : t + 1 ≤ (L + 1) / M := ht
      calc t * M + u < t * M + M := Nat.add_lt_add_left hu_lt (t * M)
        _ = (t + 1) * M := by ring
        _ ≤ ((L + 1) / M) * M := Nat.mul_le_mul_right M ht1
        _ ≤ L + 1 := Nat.div_mul_le_self (L + 1) M
    · have hrew : a0 * (t * M + u) + s = (a0 * u + s) + M * (a0 * t) := by ring
      rw [hrew]
      exact dvd_add hu_dvd (dvd_mul_right M (a0 * t))
  · intro t1 _ t2 _ hEq
    have hmul : t1 * M = t2 * M := by
      dsimp only [g] at hEq
      omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hmul

private lemma card_rowHead_ge {k L X : ℕ} {p : Param k} (hp : p ∈ params k X) :
    (L + 1) ^ k * ((L + 1) / p.1) ≤ (rowHead k L p).card := by
  rw [params, mem_sigma] at hp
  have hM1 : 1 ≤ p.1 := (mem_Icc.mp hp.1).1
  have hcop : Nat.Coprime p.2.1 p.1 := (mem_filter.mp (mem_product.mp hp.2).1).2
  let tailBox : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => range (L + 1))
  let fiber : (Fin k → ℕ) → Finset ℕ :=
    fun rt => (range (L + 1)).filter (fun r0 => p.1 ∣ p.2.1 * r0 + ∑ j : Fin k, p.2.2 j * rt j)
  have htb : tailBox.card = (L + 1) ^ k := by
    simp [tailBox, Fintype.card_piFinset]
  have hsig : (L + 1) ^ k * ((L + 1) / p.1) ≤ (tailBox.sigma fiber).card := by
    rw [Finset.card_sigma]
    calc (L + 1) ^ k * ((L + 1) / p.1)
        = ∑ _rt ∈ tailBox, ((L + 1) / p.1) := by rw [Finset.sum_const, smul_eq_mul, htb]
      _ ≤ ∑ rt ∈ tailBox, (fiber rt).card :=
          Finset.sum_le_sum fun rt _ => card_mod_congr_ge L p.1 p.2.1 _ hM1 hcop
  refine hsig.trans ?_
  refine Finset.card_le_card_of_injOn (fun x : Σ _ : Fin k → ℕ, ℕ => Fin.cons x.2 x.1) ?_ ?_
  · intro x hx
    rw [mem_coe, mem_sigma] at hx
    rw [mem_coe, rowHead, mem_filter]
    constructor
    · rw [boxHead, Fintype.mem_piFinset]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using (mem_filter.mp hx.2).1
      · intro j
        simpa using Fintype.mem_piFinset.mp hx.1 j
    · simpa [dotNat] using (mem_filter.mp hx.2).2
  · intro x _ y _ hEq
    have h2 : x.2 = y.2 := by
      have := congrFun hEq 0
      simpa using this
    have h1 : x.1 = y.1 := by
      funext j
      have := congrFun hEq j.succ
      simpa using this
    exact Sigma.ext h1 (heq_of_eq h2)

private lemma exists_orthog_nonzero {k t : ℕ} (ht : t < k + 1)
    (v : Fin t → Fin (k + 1) → ℚ) :
    ∃ c : Fin (k + 1) → ℚ, c ≠ 0 ∧ ∀ i : Fin t, ∑ j : Fin (k + 1), v i j * c j = 0 := by
  let A : (Fin (k + 1) → ℚ) →ₗ[ℚ] (Fin t → ℚ) :=
    { toFun := fun c i => ∑ j : Fin (k + 1), v i j * c j
      map_add' := fun c1 c2 => by
        funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext i
        simp [Finset.mul_sum, mul_left_comm] }
  have hrn : Module.finrank ℚ (LinearMap.range A) + Module.finrank ℚ (LinearMap.ker A) =
      Module.finrank ℚ (Fin (k + 1) → ℚ) :=
    LinearMap.finrank_range_add_finrank_ker A
  have hdom : Module.finrank ℚ (Fin (k + 1) → ℚ) = k + 1 := by
    simp
  have hcod : Module.finrank ℚ (LinearMap.range A) ≤ t := by
    calc Module.finrank ℚ (LinearMap.range A)
        ≤ Module.finrank ℚ (Fin t → ℚ) := Submodule.finrank_le _
      _ = t := by simp
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker A) := by omega
  have hker_ne : LinearMap.ker A ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc_ne, fun i => ?_⟩
  have h0 : A c = 0 := LinearMap.mem_ker.mp hc_mem
  exact congrFun h0 i

private lemma card_boxHead_mem_span_le {k L t : ℕ} (ht : t < k + 1)
    (v : Fin t → Fin (k + 1) → ℚ) :
    letI := Classical.decPred (fun r : Fin (k + 1) → ℕ =>
      (fun j => (r j : ℚ)) ∈ Submodule.span ℚ (Set.range v))
    ((boxHead k L).filter (fun r =>
      (fun j => (r j : ℚ)) ∈ Submodule.span ℚ (Set.range v))).card ≤ (L + 1) ^ k := by
  classical
  obtain ⟨c, hc_ne, hc_orth⟩ := exists_orthog_nonzero ht v
  have hspan_orth : ∀ w ∈ Submodule.span ℚ (Set.range v),
      ∑ j : Fin (k + 1), w j * c j = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      exact hc_orth i
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro a x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (k + 1), c j0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hc_ne (funext h)
  let targetBox : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => range (L + 1))
  have htarget : targetBox.card = (L + 1) ^ k := by
    simp [targetBox, Fintype.card_piFinset]
  rw [← htarget]
  refine Finset.card_le_card_of_injOn (fun r i => r (j0.succAbove i)) ?_ ?_
  · intro r hr
    rw [mem_coe, mem_filter] at hr
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    exact Fintype.mem_piFinset.mp hr.1 (j0.succAbove i)
  · intro r1 hr1 r2 hr2 hEq
    rw [mem_coe, mem_filter] at hr1 hr2
    have hEq' : ∀ i : Fin k, r1 (j0.succAbove i) = r2 (j0.succAbove i) := fun i => congrFun hEq i
    have h1 := hspan_orth _ hr1.2
    have h2 := hspan_orth _ hr2.2
    rw [Fin.sum_univ_succAbove _ j0] at h1 h2
    have hsum_eq : ∑ i : Fin k, (r1 (j0.succAbove i) : ℚ) * c (j0.succAbove i) =
        ∑ i : Fin k, (r2 (j0.succAbove i) : ℚ) * c (j0.succAbove i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hEq' i]
    have hj0_eq : (r1 j0 : ℚ) * c j0 = (r2 j0 : ℚ) * c j0 := by linarith
    have hrj0 : r1 j0 = r2 j0 := by
      exact_mod_cast mul_right_cancel₀ hj0 hj0_eq
    funext j
    by_cases hj : j = j0
    · rw [hj, hrj0]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hEq' i

private lemma linearIndependent_snoc {k t : ℕ} {v : Fin t → Fin (k + 1) → ℚ}
    {w : Fin (k + 1) → ℚ} (hv : LinearIndependent ℚ v)
    (hw : w ∉ Submodule.span ℚ (Set.range v)) :
    LinearIndependent ℚ (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hlast : g (Fin.last t) = 0 := by
    by_contra hne
    have hsum_mem : ∑ i : Fin t, g i.castSucc • v i ∈ Submodule.span ℚ (Set.range v) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, rfl⟩
    have hw_eq : w = (-(g (Fin.last t))⁻¹) • ∑ i : Fin t, g i.castSucc • v i := by
      have h1 : g (Fin.last t) • w = -(∑ i : Fin t, g i.castSucc • v i) :=
        eq_neg_of_add_eq_zero_right hg
      calc w = (g (Fin.last t))⁻¹ • (g (Fin.last t) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (g (Fin.last t))⁻¹ • (-(∑ i : Fin t, g i.castSucc • v i)) := by rw [h1]
        _ = (-(g (Fin.last t))⁻¹) • ∑ i : Fin t, g i.castSucc • v i := by
            rw [smul_neg, neg_smul]
    apply hw
    rw [hw_eq]
    exact Submodule.smul_mem _ _ hsum_mem
  rw [hlast, zero_smul, add_zero] at hg
  have hcast : ∀ i : Fin t, g i.castSucc = 0 :=
    Fintype.linearIndependent_iff.mp hv (fun i => g i.castSucc) hg
  intro i
  exact Fin.lastCases hlast hcast i

private noncomputable def liTuples {k : ℕ} (S : Finset (Fin (k + 1) → ℕ)) (t : ℕ) :
    Finset (Fin t → Fin (k + 1) → ℕ) :=
  letI := Classical.decPred (fun f : Fin t → Fin (k + 1) → ℕ =>
    LinearIndependent ℚ (fun i j => (f i j : ℚ)))
  (Fintype.piFinset (fun _ : Fin t => S)).filter
    (fun f => LinearIndependent ℚ (fun i j => (f i j : ℚ)))

private lemma mem_liTuples {k t : ℕ} {S : Finset (Fin (k + 1) → ℕ)}
    {f : Fin t → Fin (k + 1) → ℕ} :
    f ∈ liTuples S t ↔ (∀ i, f i ∈ S) ∧ LinearIndependent ℚ (fun i j => (f i j : ℚ)) := by
  classical
  simp [liTuples, Fintype.mem_piFinset]

private lemma card_liTuples_ge {k L : ℕ} {S : Finset (Fin (k + 1) → ℕ)}
    (hS : S ⊆ boxHead k L) :
    ∀ t : ℕ, t ≤ k + 1 → (S.card - (L + 1) ^ k) ^ t ≤ (liTuples S t).card := by
  classical
  intro t ht
  induction t with
  | zero =>
    rw [pow_zero]
    refine Finset.card_pos.mpr ⟨Fin.elim0, ?_⟩
    rw [mem_liTuples]
    refine ⟨fun i => Fin.elim0 i, Fintype.linearIndependent_iff.mpr fun g _ i => Fin.elim0 i⟩
  | succ t ih =>
    have ht_lt : t < k + 1 := by omega
    have ih' := ih (by omega)
    let good : (Fin t → Fin (k + 1) → ℕ) → Finset (Fin (k + 1) → ℕ) := fun f =>
      S.filter (fun r =>
        (fun j => (r j : ℚ)) ∉ Submodule.span ℚ (Set.range (fun i j => (f i j : ℚ))))
    have hgood : ∀ f ∈ liTuples S t, S.card - (L + 1) ^ k ≤ (good f).card := by
      intro f _
      let bad : Finset (Fin (k + 1) → ℕ) :=
        S.filter (fun r =>
          (fun j => (r j : ℚ)) ∈ Submodule.span ℚ (Set.range (fun i j => (f i j : ℚ))))
      have hbad_le : bad.card ≤ (L + 1) ^ k := by
        have hsub : bad ⊆ (boxHead k L).filter (fun r =>
            (fun j => (r j : ℚ)) ∈ Submodule.span ℚ (Set.range (fun i j => (f i j : ℚ)))) := by
          intro r hr
          rw [mem_filter] at hr ⊢
          exact ⟨hS hr.1, hr.2⟩
        exact (Finset.card_le_card hsub).trans
          (card_boxHead_mem_span_le ht_lt (fun i j => (f i j : ℚ)))
      have htot : bad.card + (good f).card = S.card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1
        ext r
        simp only [mem_union, mem_filter]
        tauto
      omega
    have hsig : (S.card - (L + 1) ^ k) ^ (t + 1) ≤ ((liTuples S t).sigma good).card := by
      rw [Finset.card_sigma, pow_succ]
      calc (S.card - (L + 1) ^ k) ^ t * (S.card - (L + 1) ^ k)
          ≤ (liTuples S t).card * (S.card - (L + 1) ^ k) :=
            Nat.mul_le_mul_right _ ih'
        _ = ∑ _f ∈ liTuples S t, (S.card - (L + 1) ^ k) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ f ∈ liTuples S t, (good f).card := Finset.sum_le_sum hgood
    refine hsig.trans ?_
    refine Finset.card_le_card_of_injOn
      (fun x : Σ _ : Fin t → Fin (k + 1) → ℕ, Fin (k + 1) → ℕ => Fin.snoc x.1 x.2) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_sigma] at hx
      rw [mem_coe, mem_liTuples]
      have hx1 := mem_liTuples.mp hx.1
      have hx2 := mem_filter.mp hx.2
      constructor
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hx2.1
        · intro j
          simpa using hx1.1 j
      · have hsnoc_eq : (fun i j => (((Fin.snoc x.1 x.2 : Fin (t + 1) → Fin (k + 1) → ℕ) i) j : ℚ)) =
            Fin.snoc (fun i j => (x.1 i j : ℚ)) (fun j => (x.2 j : ℚ)) := by
          funext i j
          refine Fin.lastCases ?_ ?_ i <;> simp
        rw [hsnoc_eq]
        exact linearIndependent_snoc hx1.2 hx2.2
    · intro x _ y _ hEq
      have h1 : x.1 = y.1 := by
        funext i
        have := congrFun hEq i.castSucc
        simpa using this
      have h2 : x.2 = y.2 := by
        have := congrFun hEq (Fin.last t)
        simpa using this
      exact Sigma.ext h1 (heq_of_eq h2)

private lemma det_ne_zero_of_linearIndependent {k : ℕ}
    (rows : Fin (k + 1) → Fin (k + 1) → ℕ)
    (hli : LinearIndependent ℚ (fun i j => (rows i j : ℚ))) :
    (Matrix.of (fun i j : Fin (k + 1) => (rows i j : ℤ))).det ≠ 0 := by
  intro hdet
  let Mℤ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of (fun i j => (rows i j : ℤ))
  let Mℚ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := Mℤ.map (Int.castRingHom ℚ)
  have hdetℚ : Mℚ.transpose.det = 0 := by
    rw [Matrix.det_transpose]
    change ((Int.castRingHom ℚ).mapMatrix Mℤ).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetℚ
  have hlin : ∑ i : Fin (k + 1), v i • (fun j => (rows i j : ℚ)) = 0 := by
    funext j
    have hj := congrFun hv_mul j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [Matrix.mulVec, dotProduct, Mℚ, Mℤ, mul_comm] using hj
  have hv0 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp hli v hlin
  exact hv_ne (funext hv0)

private def mkMat {k : ℕ} (p : Param k) (rows : Fin (k + 1) → Fin (k + 1) → ℕ)
    (lastRow : Fin (k + 1) → ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
  Matrix.of (Fin.snoc (fun i : Fin (k + 1) => fullRow p (rows i)) (fullRow p lastRow))

private lemma mkMat_mulVec_paramVec {k L : ℕ} {p : Param k}
    {rows : Fin (k + 1) → Fin (k + 1) → ℕ} {lastRow : Fin (k + 1) → ℕ}
    (hrows : ∀ i, rows i ∈ rowHead k L p) (hlast : lastRow ∈ rowHead k L p) :
    (mkMat p rows lastRow).mulVec (paramVec p) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mkMat, Matrix.of_apply, Pi.zero_apply]
  refine Fin.lastCases ?_ ?_ i
  · simpa using fullRow_dot_paramVec hlast
  · intro i'
    simpa using fullRow_dot_paramVec (hrows i')

private lemma mkMat_det_eq_zero {k L X : ℕ} {p : Param k}
    {rows : Fin (k + 1) → Fin (k + 1) → ℕ} {lastRow : Fin (k + 1) → ℕ}
    (hp : p ∈ params k X) (hrows : ∀ i, rows i ∈ rowHead k L p)
    (hlast : lastRow ∈ rowHead k L p) :
    (mkMat p rows lastRow).det = 0 := by
  have hM1 : 1 ≤ p.1 := (mem_Icc.mp (mem_sigma.mp hp).1).1
  have hne : paramVec p ≠ 0 := by
    intro h0
    have hlast0 := congrFun h0 (Fin.last (k + 1))
    simp only [paramVec, Fin.snoc_last, Pi.zero_apply] at hlast0
    omega
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨paramVec p, hne, mkMat_mulVec_paramVec hrows hlast⟩

private lemma mkMat_abs_le {k L X : ℕ} {T : ℝ} {p : Param k}
    {rows : Fin (k + 1) → Fin (k + 1) → ℕ} {lastRow : Fin (k + 1) → ℕ}
    (hp : p ∈ params k X) (hrows : ∀ i, rows i ∈ rowHead k L p)
    (hlast : lastRow ∈ rowHead k L p) (hLT : ((k + 2 : ℕ) : ℝ) * (L : ℝ) ≤ T) :
    ∀ i j : Fin (k + 2), |(mkMat p rows lastRow i j : ℝ)| ≤ T := by
  intro i j
  simp only [mkMat, Matrix.of_apply]
  refine Fin.lastCases ?_ ?_ i
  · simpa using fullRow_abs_le hp hlast hLT j
  · intro i'
    simpa using fullRow_abs_le hp (hrows i') hLT j

private noncomputable def goodMatParams (k L : ℕ) (p : Param k) :
    Finset ((Fin (k + 1) → Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ)) :=
  liTuples (rowHead k L p) (k + 1) ×ˢ rowHead k L p

private noncomputable def allMatParams (k L X : ℕ) :
    Finset (Σ _ : Param k, (Fin (k + 1) → Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ)) :=
  (params k X).sigma (fun p => goodMatParams k L p)

private lemma mkMat_injOn {k L X : ℕ} :
    Set.InjOn (fun x : Σ _ : Param k, (Fin (k + 1) → Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) =>
      mkMat x.1 x.2.1 x.2.2) (allMatParams k L X : Set _) := by
  intro x hx y hy hB
  dsimp only at hB
  rw [mem_coe, allMatParams, mem_sigma] at hx hy
  obtain ⟨hxp, hxm⟩ := hx
  obtain ⟨hyp, hym⟩ := hy
  rw [goodMatParams, mem_product] at hxm hym
  have hx_rows := (mem_liTuples.mp hxm.1).1
  have hx_li := (mem_liTuples.mp hxm.1).2
  have hx_last := hxm.2
  have hy_rows := (mem_liTuples.mp hym.1).1
  have hy_last := hym.2
  have hrows_eq : x.2.1 = y.2.1 := by
    funext i j
    have hij := congrFun (congrFun hB i.castSucc) j.castSucc
    simp only [mkMat, Matrix.of_apply, Fin.snoc_castSucc, fullRow] at hij
    exact_mod_cast hij
  have hlast_eq : x.2.2 = y.2.2 := by
    funext j
    have hj := congrFun (congrFun hB (Fin.last (k + 1))) j.castSucc
    simp only [mkMat, Matrix.of_apply, Fin.snoc_last, fullRow, Fin.snoc_castSucc] at hj
    exact_mod_cast hj
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of (fun i j => (x.2.1 i j : ℤ))
  have hC : C.det ≠ 0 := det_ne_zero_of_linearIndependent x.2.1 hx_li
  let bCol : Fin (k + 1) → ℤ := fun i => mkMat x.1 x.2.1 x.2.2 i.castSucc (Fin.last (k + 1))
  have hCx : C.mulVec (paramHead x.1) + (x.1.1 : ℤ) • bCol = 0 := by
    funext i
    have hi := congrFun (mkMat_mulVec_paramVec hx_rows hx_last) i.castSucc
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢
    rw [Fin.sum_univ_castSucc] at hi
    simpa [C, bCol, mkMat, fullRow, paramVec, mul_comm] using hi
  have hCy : C.mulVec (paramHead y.1) + (y.1.1 : ℤ) • bCol = 0 := by
    funext i
    have hi := congrFun (mkMat_mulVec_paramVec hy_rows hy_last) i.castSucc
    rw [← hB] at hi
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢
    rw [Fin.sum_univ_castSucc] at hi
    simpa [C, bCol, mkMat, fullRow, paramVec, mul_comm] using hi
  let v : Fin (k + 1) → ℤ := (y.1.1 : ℤ) • paramHead x.1 - (x.1.1 : ℤ) • paramHead y.1
  have hCv : C.mulVec v = 0 := by
    have h1 : C.mulVec (paramHead x.1) = -((x.1.1 : ℤ) • bCol) :=
      eq_neg_of_add_eq_zero_left hCx
    have h2 : C.mulVec (paramHead y.1) = -((y.1.1 : ℤ) • bCol) :=
      eq_neg_of_add_eq_zero_left hCy
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2]
    funext i
    simp
    ring
  have hv0 : v = 0 := by
    by_contra hne
    exact hC (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hCv⟩)
  have hprop : ∀ j : Fin (k + 1), (y.1.1 : ℤ) * paramHead x.1 j = (x.1.1 : ℤ) * paramHead y.1 j := by
    intro j
    have hj := congrFun hv0 j
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    linarith
  have hM_mul : y.1.1 * x.1.2.1 = x.1.1 * y.1.2.1 := by
    have h0 := hprop 0
    simp only [paramHead, Fin.cons_zero] at h0
    exact_mod_cast h0
  have hx_cop : Nat.Coprime x.1.2.1 x.1.1 :=
    (mem_filter.mp (mem_product.mp (mem_sigma.mp hxp).2).1).2
  have hy_cop : Nat.Coprime y.1.2.1 y.1.1 :=
    (mem_filter.mp (mem_product.mp (mem_sigma.mp hyp).2).1).2
  have hx_dvd_y : x.1.1 ∣ y.1.1 := by
    have hd : x.1.1 ∣ y.1.1 * x.1.2.1 := ⟨y.1.2.1, hM_mul⟩
    exact hx_cop.symm.dvd_of_dvd_mul_right hd
  have hy_dvd_x : y.1.1 ∣ x.1.1 := by
    have hd : y.1.1 ∣ x.1.1 * y.1.2.1 := ⟨x.1.2.1, hM_mul.symm⟩
    exact hy_cop.symm.dvd_of_dvd_mul_right hd
  have hM_eq : x.1.1 = y.1.1 := Nat.dvd_antisymm hx_dvd_y hy_dvd_x
  have hM_pos : 1 ≤ x.1.1 := (mem_Icc.mp (mem_sigma.mp hxp).1).1
  have hhead_eq : ∀ j : Fin (k + 1), paramHead x.1 j = paramHead y.1 j := by
    intro j
    have hj := hprop j
    rw [← hM_eq] at hj
    exact mul_left_cancel₀ (by exact_mod_cast (by omega : x.1.1 ≠ 0)) hj
  have ha0_eq : x.1.2.1 = y.1.2.1 := by
    have h0 := hhead_eq 0
    simp only [paramHead, Fin.cons_zero] at h0
    exact_mod_cast h0
  have hamid_eq : x.1.2.2 = y.1.2.2 := by
    funext j
    have hj := hhead_eq j.succ
    simp only [paramHead, Fin.cons_succ] at hj
    exact_mod_cast hj
  have hp_eq : x.1 = y.1 := Sigma.ext hM_eq (heq_of_eq (Prod.ext ha0_eq hamid_eq))
  exact Sigma.ext hp_eq (heq_of_eq (Prod.ext hrows_eq hlast_eq))

private lemma card_goodMatParams_lower {k L X : ℕ} {p : Param k}
    (hp : p ∈ params k X) (hM4 : 4 * p.1 ≤ L) :
    ((L + 1 : ℝ) ^ ((k + 1) * (k + 2))) / (2 ^ (k + 2) * (p.1 : ℝ) ^ (k + 2)) ≤
      ((goodMatParams k L p).card : ℝ) := by
  have hM1 : 1 ≤ p.1 := (mem_Icc.mp (mem_sigma.mp hp).1).1
  have hq4 : 4 ≤ (L + 1) / p.1 := (Nat.le_div_iff_mul_le (by omega : 0 < p.1)).mpr (by omega)
  have hrow_sub : rowHead k L p ⊆ boxHead k L := Finset.filter_subset _ _
  have hrow_card := card_rowHead_ge (L := L) hp
  have hdiff_nat : (L + 1) ^ (k + 1) ≤ 2 * p.1 * ((rowHead k L p).card - (L + 1) ^ k) := by
    have hlt : L + 1 < p.1 * ((L + 1) / p.1 + 1) := Nat.lt_mul_div_succ (L + 1) (by omega)
    have hq_ineq : (L + 1) / p.1 + 1 ≤ 2 * ((L + 1) / p.1 - 1) := by omega
    have hL_le : L + 1 ≤ 2 * p.1 * ((L + 1) / p.1 - 1) := by
      calc L + 1 ≤ p.1 * ((L + 1) / p.1 + 1) := le_of_lt hlt
        _ ≤ p.1 * (2 * ((L + 1) / p.1 - 1)) := Nat.mul_le_mul_left p.1 hq_ineq
        _ = 2 * p.1 * ((L + 1) / p.1 - 1) := by ring
    have hsub_le : (L + 1) ^ k * ((L + 1) / p.1 - 1) ≤ (rowHead k L p).card - (L + 1) ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_le_sub_right hrow_card _
    calc (L + 1) ^ (k + 1) = (L + 1) ^ k * (L + 1) := by rw [pow_succ]
      _ ≤ (L + 1) ^ k * (2 * p.1 * ((L + 1) / p.1 - 1)) := Nat.mul_le_mul_left _ hL_le
      _ = 2 * p.1 * ((L + 1) ^ k * ((L + 1) / p.1 - 1)) := by ring
      _ ≤ 2 * p.1 * ((rowHead k L p).card - (L + 1) ^ k) := Nat.mul_le_mul_left _ hsub_le
  have hcard_good_nat : ((rowHead k L p).card - (L + 1) ^ k) ^ (k + 2) ≤
      (goodMatParams k L p).card := by
    rw [goodMatParams, Finset.card_product, pow_succ]
    refine Nat.mul_le_mul (card_liTuples_ge hrow_sub (k + 1) le_rfl) (Nat.sub_le _ _)
  have hMpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
  have hbase : ((L + 1 : ℝ) ^ (k + 1)) / (2 * (p.1 : ℝ)) ≤
      (((rowHead k L p).card - (L + 1) ^ k : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p.1 : ℝ))]
    have hcast : ((L + 1 : ℝ) ^ (k + 1)) ≤
        (2 * (p.1 : ℝ)) * (((rowHead k L p).card - (L + 1) ^ k : ℕ) : ℝ) := by
      exact_mod_cast hdiff_nat
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hbase (k + 2)
  have hgood_real : ((((rowHead k L p).card - (L + 1) ^ k : ℕ) : ℝ)) ^ (k + 2) ≤
      ((goodMatParams k L p).card : ℝ) := by
    exact_mod_cast hcard_good_nat
  have hrew : (((L + 1 : ℝ) ^ (k + 1)) / (2 * (p.1 : ℝ))) ^ (k + 2) =
      ((L + 1 : ℝ) ^ ((k + 1) * (k + 2))) / (2 ^ (k + 2) * (p.1 : ℝ) ^ (k + 2)) := by
    rw [div_pow, ← pow_mul, mul_pow]
  rw [← hrew]
  exact hpow.trans hgood_real

private lemma card_allMatParams_lower (k L : ℕ) :
    (((L + 1 : ℝ) ^ ((k + 1) * (k + 2))) / 2 ^ (k + 2)) *
      ∑ M ∈ Icc 1 (L / 4), (Nat.totient M : ℝ) / (M : ℝ) ^ 2 ≤
      ((allMatParams k L (L / 4)).card : ℝ) := by
  rw [allMatParams, Finset.card_sigma, params, Finset.sum_sigma]
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  have hM1 : 1 ≤ M := (mem_Icc.mp hM).1
  have hMX : M ≤ L / 4 := (mem_Icc.mp hM).2
  have hM4 : 4 * M ≤ L := by omega
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  calc (((L + 1 : ℝ) ^ ((k + 1) * (k + 2))) / 2 ^ (k + 2)) *
          ((Nat.totient M : ℝ) / (M : ℝ) ^ 2)
      = ((Nat.totient M * M ^ k : ℕ) : ℝ) *
          (((L + 1 : ℝ) ^ ((k + 1) * (k + 2))) / (2 ^ (k + 2) * (M : ℝ) ^ (k + 2))) := by
        push_cast
        rw [pow_add (M : ℝ) k 2]
        field_simp [hMr]
    _ = ∑ _q ∈ paramsAt k M,
          (((L + 1 : ℝ) ^ ((k + 1) * (k + 2))) / (2 ^ (k + 2) * (M : ℝ) ^ (k + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_paramsAt k hM1]
    _ ≤ ∑ q ∈ paramsAt k M, ((goodMatParams k L ⟨M, q⟩).card : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hp : (⟨M, q⟩ : Param k) ∈ params k (L / 4) := mem_sigma.mpr ⟨hM, hq⟩
        have hle := card_goodMatParams_lower hp hM4
        dsimp only at hle
        exact hle

private lemma card_allMatParams_le_natCard {k L X : ℕ} {T : ℝ}
    (hLT : ((k + 2 : ℕ) : ℝ) * (L : ℝ) ≤ T) :
    (allMatParams k L X).card ≤
      Nat.card {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} := by
  have hfS : {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0}.Finite :=
    (OMA.R_arxiv_2506_06463_R1.finite_box (k + 2) T).subset fun _ h => h.1
  have hcard_eq : Nat.card {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} = hfS.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfS]
    exact Nat.card_coe_set_eq
      {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ | (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0}
  rw [hcard_eq]
  refine Finset.card_le_card_of_injOn (fun x => mkMat x.1 x.2.1 x.2.2) ?_ mkMat_injOn
  intro x hx
  rw [mem_coe, allMatParams, mem_sigma] at hx
  rw [mem_coe, Set.Finite.mem_toFinset]
  have hx_rows := (mem_liTuples.mp (mem_product.mp hx.2).1).1
  have hx_last := (mem_product.mp hx.2).2
  exact ⟨mkMat_abs_le hx.1 hx_rows hx_last hLT, mkMat_det_eq_zero hx.1 hx_rows hx_last⟩

private lemma log_floor_div_four_ge {n : ℕ} {T : ℝ} (hn : 2 ≤ n)
    (hT : 16 * (n : ℝ) ^ 2 ≤ T) :
    Real.log T / 2 ≤ Real.log (((⌊T / (n : ℝ)⌋₊ / 4 : ℕ) : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hL_lower : T / (n : ℝ) ≤ (⌊T / (n : ℝ)⌋₊ : ℝ) + 1 :=
    (Nat.lt_floor_add_one (T / (n : ℝ))).le
  have h4X : ⌊T / (n : ℝ)⌋₊ + 1 ≤ 4 * (⌊T / (n : ℝ)⌋₊ / 4 + 1) := by omega
  have h4X_r : (⌊T / (n : ℝ)⌋₊ : ℝ) + 1 ≤ 4 * (((⌊T / (n : ℝ)⌋₊ / 4 : ℕ) : ℝ) + 1) := by
    exact_mod_cast h4X
  have hX_lower : T / (4 * (n : ℝ)) ≤ ((⌊T / (n : ℝ)⌋₊ / 4 : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    have h1 : T ≤ (n : ℝ) * ((⌊T / (n : ℝ)⌋₊ : ℝ) + 1) := (div_le_iff₀' hn_pos).mp hL_lower
    nlinarith
  have hlog1 : Real.log (T / (4 * (n : ℝ))) ≤
      Real.log (((⌊T / (n : ℝ)⌋₊ / 4 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hX_lower
  rw [Real.log_div hT_pos.ne' (by positivity)] at hlog1
  have hlog2 : 2 * Real.log (4 * (n : ℝ)) ≤ Real.log T := by
    have hsq : Real.log ((4 * (n : ℝ)) ^ 2) = 2 * Real.log (4 * (n : ℝ)) := by
      rw [Real.log_pow]
      norm_num
    rw [← hsq]
    refine Real.log_le_log (by positivity) ?_
    linarith
  linarith

private lemma katznelson_lower_succ (k : ℕ) :
    ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        c * (T ^ ((k + 1) * (k + 2)) * Real.log T) ≤
          (Nat.card {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ //
            (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ) := by
  let n : ℕ := k + 2
  refine ⟨1 / (4 * 2 ^ n * (n : ℝ) ^ ((k + 1) * n)), 16 * (n : ℝ) ^ 2, by positivity, ?_, ?_⟩
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith
  · intro T hT
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hT_gt1 : (1 : ℝ) < T := by nlinarith
    let L : ℕ := ⌊T / (n : ℝ)⌋₊
    have hLT : ((k + 2 : ℕ) : ℝ) * (L : ℝ) ≤ T := by
      have hfl : (L : ℝ) ≤ T / (n : ℝ) := Nat.floor_le (by positivity)
      exact (le_div_iff₀' hn_pos).mp hfl
    have hL_lower : T / (n : ℝ) ≤ (L : ℝ) + 1 := (Nat.lt_floor_add_one (T / (n : ℝ))).le
    have hlog_X : Real.log T / 2 ≤ Real.log (((L / 4 : ℕ) : ℝ) + 1) :=
      log_floor_div_four_ge (by omega : 2 ≤ n) hT
    have hcard_real : ((allMatParams k L (L / 4)).card : ℝ) ≤
        (Nat.card {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ //
          (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ) := by
      exact_mod_cast card_allMatParams_le_natCard (X := L / 4) hLT
    have hall_lower : (((L + 1 : ℝ) ^ ((k + 1) * n)) / 2 ^ n) *
        ∑ M ∈ Icc 1 (L / 4), (Nat.totient M : ℝ) / (M : ℝ) ^ 2 ≤
        ((allMatParams k L (L / 4)).card : ℝ) :=
      card_allMatParams_lower k L
    have htot_lower : Real.log T / 4 ≤
        ∑ M ∈ Icc 1 (L / 4), (Nat.totient M : ℝ) / (M : ℝ) ^ 2 := by
      have h1 := half_log_le_totient_sum (L / 4)
      linarith
    have hpow_lower : T ^ ((k + 1) * n) / (n : ℝ) ^ ((k + 1) * n) ≤
        (L + 1 : ℝ) ^ ((k + 1) * n) := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hL_lower ((k + 1) * n)
    have hlog_nonneg : (0 : ℝ) ≤ Real.log T := Real.log_nonneg hT_gt1.le
    calc (1 / (4 * 2 ^ n * (n : ℝ) ^ ((k + 1) * n))) * (T ^ ((k + 1) * n) * Real.log T)
        = ((T ^ ((k + 1) * n) / (n : ℝ) ^ ((k + 1) * n)) / 2 ^ n) * (Real.log T / 4) := by
          ring
      _ ≤ (((L + 1 : ℝ) ^ ((k + 1) * n)) / 2 ^ n) * (Real.log T / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact div_le_div_of_nonneg_right hpow_lower (by positivity)
      _ ≤ (((L + 1 : ℝ) ^ ((k + 1) * n)) / 2 ^ n) *
            ∑ M ∈ Icc 1 (L / 4), (Nat.totient M : ℝ) / (M : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_left htot_lower (by positivity)
      _ ≤ ((allMatParams k L (L / 4)).card : ℝ) := hall_lower
      _ ≤ (Nat.card {B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ //
            (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ) := hcard_real

end OMA.KatznelsonLower

theorem OMA.solution : OMA.R_arxiv_2506_06463_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hexp : (k + 2) ^ 2 - (k + 2) = (k + 1) * (k + 2) := by
    have h : (k + 2) ^ 2 = (k + 1) * (k + 2) + (k + 2) := by ring
    omega
  rw [hexp]
  exact OMA.KatznelsonLower.katznelson_lower_succ k
