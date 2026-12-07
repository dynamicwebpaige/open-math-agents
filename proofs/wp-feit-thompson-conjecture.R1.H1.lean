import OMAReductions.R_wp_feit_thompson_conjecture_R1

-- Credit: @dynamicwebpaige

private lemma mul_geom_sum_eq_pow_sub_one {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (a - 1) * ∑ i ∈ Finset.range n, a ^ i = a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have h2 : a ^ k ≤ a ^ k * a := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_mul, one_mul, mul_comm a (a ^ k)]
    omega

private lemma pow_sub_one_div_eq_sum {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (a ^ n - 1) / (a - 1) = ∑ i ∈ Finset.range n, a ^ i := by
  rw [← mul_geom_sum_eq_pow_sub_one (by omega) n]
  exact Nat.mul_div_cancel_left _ (by omega)

private lemma mul_pow_sub_one_div {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (a - 1) * ((a ^ n - 1) / (a - 1)) = a ^ n - 1 := by
  rw [pow_sub_one_div_eq_sum ha n]
  exact mul_geom_sum_eq_pow_sub_one (by omega) n

private lemma pow_sub_one_div_pos {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    0 < (a ^ n - 1) / (a - 1) := by
  rw [pow_sub_one_div_eq_sum ha n]
  have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  calc
    0 < a ^ 0 := by simp
    _ ≤ ∑ i ∈ Finset.range n, a ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem

private lemma pow_sub_one_div_dvd_pow_sub_one {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (a ^ n - 1) / (a - 1) ∣ a ^ n - 1 :=
  ⟨a - 1, by rw [mul_comm, mul_pow_sub_one_div ha n]⟩

private lemma pow_two_sub_one_div {a : ℕ} (ha : 2 ≤ a) :
    (a ^ 2 - 1) / (a - 1) = a + 1 := by
  rw [pow_sub_one_div_eq_sum ha 2]
  simp [Finset.sum_range_succ]
  omega

private lemma pow_three_sub_one_div {a : ℕ} (ha : 2 ≤ a) :
    (a ^ 3 - 1) / (a - 1) = a ^ 2 + a + 1 := by
  rw [pow_sub_one_div_eq_sum ha 3]
  simp [Finset.sum_range_succ]
  ring

private lemma pow_sub_one_div_mod_base {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    ((a ^ n - 1) / (a - 1)) % a = 1 := by
  rw [pow_sub_one_div_eq_sum ha n]
  cases n with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ i ∈ Finset.range k, a ^ (i + 1) = a * ∑ i ∈ Finset.range k, a ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
    rw [hmul, pow_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma not_dvd_pow_sub_one_div_self {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    ¬ (a ∣ (a ^ n - 1) / (a - 1)) := by
  intro hd
  have h0 : ((a ^ n - 1) / (a - 1)) % a = 0 := Nat.mod_eq_zero_of_dvd hd
  have h1 := pow_sub_one_div_mod_base ha hn
  omega

private lemma add_two_lt_two_pow {q : ℕ} (hq : 3 ≤ q) : q + 2 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

private lemma pow_lt_pow_swap {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) : q ^ p < p ^ q := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set d : ℕ := q - p
  have hd_pos : 0 < d := by omega
  have hqp : q = d + p := by omega
  have hle : (q : ℝ) / (p : ℝ) ≤ Real.exp ((d : ℝ) / (p : ℝ)) := by
    have hqeq : (q : ℝ) / (p : ℝ) = (d : ℝ) / (p : ℝ) + 1 := by
      rw [hqp, Nat.cast_add, add_div, div_self hpR.ne']
    rw [hqeq]
    exact Real.add_one_le_exp _
  have hpow1 : ((q : ℝ) / (p : ℝ)) ^ p ≤ (Real.exp ((d : ℝ) / (p : ℝ))) ^ p :=
    pow_le_pow_left₀ (by positivity) hle p
  have hexp : (Real.exp ((d : ℝ) / (p : ℝ))) ^ p = (Real.exp 1) ^ d := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ hpR.ne', mul_one]
  have hlt : (Real.exp 1) ^ d < (p : ℝ) ^ d :=
    pow_lt_pow_left₀ (lt_of_lt_of_le Real.exp_one_lt_three h3p) (Real.exp_pos 1).le hd_pos.ne'
  have hdiv_lt : (q : ℝ) ^ p / (p : ℝ) ^ p < (p : ℝ) ^ d := by
    rw [← div_pow]
    exact lt_of_le_of_lt (hpow1.trans_eq hexp) hlt
  have hR : (q : ℝ) ^ p < (p : ℝ) ^ q := by
    rw [div_lt_iff₀ (pow_pos hpR p)] at hdiv_lt
    rwa [← pow_add, ← hqp] at hdiv_lt
  exact_mod_cast hR

private lemma quotient_lt_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (q ^ p - 1) / (q - 1) < (p ^ q - 1) / (p - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [pow_two_sub_one_div hq.two_le]
    have h3q : 3 ≤ q := by omega
    have h2 : q + 2 < 2 ^ q := add_two_lt_two_pow h3q
    simp only [show 2 - 1 = 1 by decide, Nat.div_one]
    omega
  · have h3p : 3 ≤ p := by have := hp.two_le; omega
    have hpow : q ^ p < p ^ q := pow_lt_pow_swap h3p hpq
    have hA := mul_pow_sub_one_div hp.two_le q
    have hB := mul_pow_sub_one_div hq.two_le p
    have hsub1 : p - 1 < q - 1 := by omega
    have hpos2 : 0 < q ^ p - 1 := by
      have : 1 < q ^ p := one_lt_pow₀ hq.one_lt hp.ne_zero
      omega
    have hsub2 : q ^ p - 1 < p ^ q - 1 := by omega
    have hmul_lt : (p - 1) * (q - 1) * ((q ^ p - 1) / (q - 1)) <
        (p - 1) * (q - 1) * ((p ^ q - 1) / (p - 1)) := by
      calc
        (p - 1) * (q - 1) * ((q ^ p - 1) / (q - 1))
            = (p - 1) * ((q - 1) * ((q ^ p - 1) / (q - 1))) := by ring
        _ = (p - 1) * (q ^ p - 1) := by rw [hB]
        _ < (q - 1) * (q ^ p - 1) := Nat.mul_lt_mul_of_pos_right hsub1 hpos2
        _ < (q - 1) * (p ^ q - 1) := Nat.mul_lt_mul_of_pos_left hsub2 (by omega)
        _ = (q - 1) * ((p - 1) * ((p ^ q - 1) / (p - 1))) := by rw [hA]
        _ = (p - 1) * (q - 1) * ((p ^ q - 1) / (p - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul_lt

private lemma three_le_and_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hdvd : (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)) :
    3 ≤ q ∧ q < p := by
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    subst hq2
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hne
      · exact h
    have h2A : 2 ∣ (p ^ 2 - 1) / (p - 1) := by
      rw [pow_two_sub_one_div hp.two_le]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    exact not_dvd_pow_sub_one_div_self (by omega) hp.one_le (h2A.trans hdvd)
  have h3q : 3 ≤ q := by have := hq.two_le; omega
  have hqp : q < p := by
    by_contra hle
    have hpq : p < q := by omega
    have hlt := quotient_lt_of_lt hp hq hpq
    have hle' := Nat.le_of_dvd (pow_sub_one_div_pos hq.two_le hp.one_le) hdvd
    omega
  exact ⟨h3q, hqp⟩

private lemma not_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)) :
    ¬ (q ∣ p - 1) := by
  intro hqp1
  have hp1 : (p : ZMod q) = 1 := by
    have h0 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqp1
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hAq : (((p ^ q - 1) / (p - 1) : ℕ) : ZMod q) = 0 := by
    rw [pow_sub_one_div_eq_sum hp.two_le q, Nat.cast_sum]
    simp [Nat.cast_pow, hp1]
  have hqA : q ∣ (p ^ q - 1) / (p - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hAq
  exact not_dvd_pow_sub_one_div_self hq.two_le hp.one_le (hqA.trans hdvd)

private lemma not_one_mod_four_and_three_mod_four {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hndvd : ¬ (q ∣ p - 1))
    (hdvd : (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)) :
    ¬ (p % 4 = 1 ∧ q % 4 = 3) := by
  rintro ⟨hp4, hq4⟩
  let A : ℕ := (p ^ q - 1) / (p - 1)
  have : Fact q.Prime := ⟨hq⟩
  have hAq_z : (A : ZMod q) = 1 := by
    have hmul := congrArg (fun n : ℕ => (n : ZMod q)) (mul_pow_sub_one_div hp.two_le q)
    simp only [Nat.cast_mul] at hmul
    have hrhs : ((p ^ q - 1 : ℕ) : ZMod q) = ((p - 1 : ℕ) : ZMod q) * 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow q p hp.pos), Nat.cast_pow, ZMod.pow_card,
        Nat.cast_sub hp.one_le, Nat.cast_one, mul_one]
    rw [hrhs] at hmul
    have hne0 : ((p - 1 : ℕ) : ZMod q) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff (p - 1) q).mp hndvd
    exact mul_left_cancel₀ hne0 hmul
  have hAq_mod : A % q = 1 % q :=
    (ZMod.natCast_eq_natCast_iff' A 1 q).mp (by simpa using hAq_z)
  have hAq_int : (A : ℤ) % (q : ℕ) = (1 : ℤ) % (q : ℕ) := by exact_mod_cast hAq_mod
  have hA4 : A % 4 = 3 := by
    have hp4_z : (p : ZMod 4) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 4).mpr (by omega)
    have hq4_z : (q : ZMod 4) = (3 : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' q 3 4).mpr (by omega)
    have hA4_z : (A : ZMod 4) = (3 : ZMod 4) := by
      rw [show A = ∑ i ∈ Finset.range q, p ^ i from pow_sub_one_div_eq_sum hp.two_le q,
        Nat.cast_sum]
      simpa [Nat.cast_pow, hp4_z] using hq4_z
    have h := (ZMod.natCast_eq_natCast_iff' A 3 4).mp hA4_z
    omega
  have hj : jacobiSym (q : ℤ) A = -1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hq4 hA4,
      jacobiSym.mod_left' hAq_int, jacobiSym.one_left]
  have hqp_z : (q : ZMod A) ^ p = 1 := by
    have hA_pow : A ∣ q ^ p - 1 := hdvd.trans (pow_sub_one_div_dvd_pow_sub_one hq.two_le p)
    have h0 : ((q ^ p - 1 : ℕ) : ZMod A) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hA_pow
    rw [Nat.cast_sub (Nat.one_le_pow p q hq.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hsq : IsSquare ((q : ℤ) : ZMod A) := by
    refine ⟨(q : ZMod A) ^ ((p + 1) / 2), ?_⟩
    rw [Int.cast_natCast, ← pow_add, ← two_mul,
      show 2 * ((p + 1) / 2) = p + 1 by omega, pow_succ, hqp_z, one_mul]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq

private lemma order_prime_dvd_sub_one {a b r : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hr : r.Prime)
    (hra : r ≠ a) (hrb : r ≠ b)
    (hrd : r ∣ (a ^ b - 1) / (a - 1)) :
    b ∣ r - 1 := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hcop : Nat.Coprime a r := (Nat.coprime_primes ha hr).mpr hra.symm
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime a hcop
  have hu_val : (u : ZMod r) = (a : ZMod r) := ZMod.coe_unitOfCoprime a hcop
  have hu_pow : u ^ b = 1 := by
    apply Units.ext
    have hr_pow : r ∣ a ^ b - 1 := hrd.trans (pow_sub_one_div_dvd_pow_sub_one ha.two_le b)
    have h0 : ((a ^ b - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_pow
    rw [Nat.cast_sub (Nat.one_le_pow b a ha.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    simpa [hu_val, Units.val_pow_eq_pow_val] using h0
  have hu_ne : u ≠ 1 := by
    intro hu1
    have ha1 : (a : ZMod r) = 1 := by
      rw [← hu_val, hu1, Units.val_one]
    have hsum : (((a ^ b - 1) / (a - 1) : ℕ) : ZMod r) = (b : ZMod r) := by
      rw [pow_sub_one_div_eq_sum ha.two_le b, Nat.cast_sum]
      simp [Nat.cast_pow, ha1]
    have h0 : (((a ^ b - 1) / (a - 1) : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    rw [hsum] at h0
    have hrb_dvd : r ∣ b := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact hrb ((Nat.prime_dvd_prime_iff_eq hr hb).mp hrb_dvd)
  have hord_dvd : orderOf u ∣ b := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = b := by
    rcases (Nat.dvd_prime hb).mp hord_dvd with h1 | hEq
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne
    · exact hEq
  have hcard : Nat.card (ZMod r)ˣ = r - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr]
  rw [← hord_eq, ← hcard]
  exact orderOf_dvd_natCard u

private lemma prime_dvd_sub_one {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h3q : 3 ≤ q) (hqp : q < p)
    (hdvd : (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))
    (hrA : r ∣ (p ^ q - 1) / (p - 1)) :
    2 * p * q ∣ r - 1 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h <;> omega
  have hA_odd : ((p ^ q - 1) / (p - 1)) % 2 = 1 := by
    have hp2 : (p : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 2).mpr (by omega)
    have hq2 : (q : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff' q 1 2).mpr (by omega)
    have hA2 : (((p ^ q - 1) / (p - 1) : ℕ) : ZMod 2) = 1 := by
      rw [pow_sub_one_div_eq_sum hp.two_le q, Nat.cast_sum]
      simpa [Nat.cast_pow, hp2] using hq2
    have h := (ZMod.natCast_eq_natCast_iff' _ 1 2).mp hA2
    omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrA
    omega
  have h2r : 2 ∣ r - 1 := by
    rcases hr.eq_two_or_odd with h | h
    · exact absurd h hr2
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  have hrp : r ≠ p := by
    rintro rfl
    exact not_dvd_pow_sub_one_div_self hp.two_le hq.one_le hrA
  have hrq : r ≠ q := by
    rintro rfl
    exact not_dvd_pow_sub_one_div_self hq.two_le hp.one_le (hrA.trans hdvd)
  have hqr : q ∣ r - 1 := order_prime_dvd_sub_one hp hq hr hrp hrq hrA
  have hpr : p ∣ r - 1 := order_prime_dvd_sub_one hq hp hr hrq hrp (hrA.trans hdvd)
  have hcop_2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2p : 2 * p ∣ r - 1 := hcop_2p.mul_dvd_of_dvd_of_dvd h2r hpr
  have hcop_2pq : Nat.Coprime (2 * p) q :=
    Nat.Coprime.mul_left
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
      ((Nat.coprime_primes hp hq).mpr (by omega))
  exact hcop_2pq.mul_dvd_of_dvd_of_dvd h2p hqr

private lemma prime_of_q_eq_three {p : ℕ} (hp : p.Prime)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ (p ^ 3 - 1) / (p - 1) → 2 * p * 3 ∣ r - 1) :
    ((p ^ 3 - 1) / (p - 1)).Prime := by
  set A : ℕ := (p ^ 3 - 1) / (p - 1)
  have hA_eq : A = p ^ 2 + p + 1 := pow_three_sub_one_div hp.two_le
  have hp2 : 2 ≤ p := hp.two_le
  have hA_gt1 : 1 < A := by nlinarith
  by_contra hnp
  have hr_prime : A.minFac.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : A.minFac ∣ A := Nat.minFac_dvd A
  have h6p : 2 * p * 3 ∣ A.minFac - 1 := hfac A.minFac hr_prime hr_dvd
  have hr_ge : 6 * p + 1 ≤ A.minFac := by
    have hr_two : 2 ≤ A.minFac := hr_prime.two_le
    have hle := Nat.le_of_dvd (by omega : 0 < A.minFac - 1) h6p
    omega
  have hsq : A.minFac ^ 2 ≤ A := Nat.minFac_sq_le_self (by omega) hnp
  nlinarith

theorem OMA.solution : OMA.R_wp_feit_thompson_conjecture_R1.H1 := by
  intro p q hp hq hne hdvd
  obtain ⟨h3q, hqp⟩ := three_le_and_lt hp hq hne hdvd
  have hndvd : ¬ (q ∣ p - 1) := not_dvd_sub_one hp hq hdvd
  have hmod4 : ¬ (p % 4 = 1 ∧ q % 4 = 3) :=
    not_one_mod_four_and_three_mod_four hp hq hndvd hdvd
  have hfac : ∀ r : ℕ, r.Prime → r ∣ (p ^ q - 1) / (p - 1) → 2 * p * q ∣ r - 1 :=
    fun r hr hrA => prime_dvd_sub_one hp hq hr h3q hqp hdvd hrA
  refine ⟨h3q, hqp, hndvd, hmod4, hfac, ?_⟩
  intro hq3
  subst hq3
  exact prime_of_q_eq_three hp hfac
