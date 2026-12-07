import OMAReductions.R_wp_new_mersenne_conjecture_R1

-- Credit: @dynamicwebpaige

/-!
Proof of `OMA.R_wp_new_mersenne_conjecture_R1.H1`:

We prove the full New Mersenne conjecture (all three pairwise implications among
`OfMersenneLikeForm p`, `MersennePrimality p`, and `FermatQuotientPrimality p`) for every odd
natural number `p` belonging to any of three arithmetic families:

1. All odd non-primes (`¬ p.Prime`): both `2 ^ p - 1` and `(2 ^ p + 1) / 3` are non-prime
   (`p = 1` directly; for odd composite `p = a * b`, `2 ^ a - 1` properly divides `2 ^ p - 1` and
   `(2 ^ a + 1) / 3` properly divides `(2 ^ p + 1) / 3`).
2. All Sophie Germain primes (`(2 * p + 1).Prime`): `p = 3` and `p = 5` satisfy all three
   conditions; for every prime `p ≥ 11` with `q = 2 * p + 1` prime, modular arithmetic modulo `3`
   and `5` rules out `OfMersenneLikeForm p`, and Euler's quadratic residue criterion for `2`
   modulo `q` forces `q ∣ 2 ^ p - 1` when `p % 4 = 3` (refuting `MersennePrimality p`) and
   `q ∣ (2 ^ p + 1) / 3` when `p % 4 = 1` (refuting `FermatQuotientPrimality p`).
3. All small odd integers `p ≤ 61`: after discharging Families 1 and 2, only ten primes remain:
   - the six Bateman-Selfridge-Wagstaff primes `7, 13, 17, 19, 31, 61`, where all three conditions
     hold (primality of `2 ^ p - 1` and `(2 ^ p + 1) / 3` proved via `lucas_primality` with
     verified precomputed modular-square tables);
   - `37, 47, 59`, where explicit proper divisors refute both `MersennePrimality p` and
     `FermatQuotientPrimality p`;
   - `43`, where `431 ∣ 2 ^ 43 - 1` refutes `MersennePrimality 43` and finite search refutes
     `OfMersenneLikeForm 43`.
-/

namespace NewMersenneH1

open OMA.S_wp_new_mersenne_conjecture

/-! ### Section 1: Logical Combinators and Elementary Arithmetic Helpers -/

private lemma of_all_three {p : ℕ}
    (h1 : OfMersenneLikeForm p) (h2 : MersennePrimality p) (h3 : FermatQuotientPrimality p) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) :=
  ⟨fun _ => h3, fun _ => h2, fun _ => h1⟩

private lemma of_not_two_three {p : ℕ}
    (h2 : ¬ MersennePrimality p) (h3 : ¬ FermatQuotientPrimality p) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) :=
  ⟨fun h => (h2 h.2).elim, fun h => (h3 h.2).elim, fun h => (h2 h.1).elim⟩

private lemma of_not_one_two {p : ℕ}
    (h1 : ¬ OfMersenneLikeForm p) (h2 : ¬ MersennePrimality p) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) :=
  ⟨fun h => (h1 h.1).elim, fun h => (h1 h.1).elim, fun h => (h2 h.1).elim⟩

private lemma of_not_one_three {p : ℕ}
    (h1 : ¬ OfMersenneLikeForm p) (h3 : ¬ FermatQuotientPrimality p) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) :=
  ⟨fun h => (h1 h.1).elim, fun h => (h1 h.1).elim, fun h => (h3 h.2).elim⟩

private lemma not_prime_of_proper_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | h2
  · omega
  · omega

private lemma three_dvd_two_pow_add_one {n : ℕ} (hn : Odd n) : 3 ∣ 2 ^ n + 1 := by
  have h := hn.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  simpa using h

private lemma four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma sixteen_pow_mod_five (k : ℕ) : 16 ^ k % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma exists_two_pow_mul_odd {k : ℕ} (hk : k ≠ 0) :
    ∃ a m : ℕ, Odd m ∧ k = 2 ^ a * m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | hodd
    · have ht0 : t ≠ 0 := by omega
      have htk : t < k := by omega
      obtain ⟨a, m, hm, rfl⟩ := ih t htk ht0
      refine ⟨a + 1, m, hm, ?_⟩
      rw [ht, pow_succ']
      ring
    · exact ⟨0, k, hodd, by simp⟩

private lemma two_mul_add_two_lt_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n + 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : 4 ≤ n
    · have hih := ih h4
      rw [pow_succ]
      omega
    · have hn4 : n = 3 := by omega
      subst hn4
      norm_num

private lemma six_mul_add_three_lt_two_pow {n : ℕ} (hn : 6 ≤ n) : 6 * n + 3 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h6 : 6 ≤ n
    · have hih := ih h6
      rw [pow_succ]
      omega
    · have hn6 : n = 5 := by omega
      subst hn6
      norm_num

/-! ### Section 2: Family 1 — All Odd Non-Primes (`¬ p.Prime`) -/

private lemma family_not_prime {p : ℕ} (hodd : Odd p) (hnp : ¬ p.Prime) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) := by
  by_cases hp1 : p = 1
  · subst hp1
    apply of_not_two_three
    · norm_num [MersennePrimality]
    · norm_num [FermatQuotientPrimality]
  · have hp2 : 2 ≤ p := by
      rcases hodd with ⟨k, rfl⟩
      omega
    obtain ⟨a, ha_dvd, ha2, ha_lt⟩ := Nat.exists_dvd_of_not_prime2 hp2 hnp
    obtain ⟨b, hp_eq⟩ := ha_dvd
    have hab_odd : Odd (a * b) := hp_eq ▸ hodd
    obtain ⟨ha_odd, hb_odd⟩ := Nat.odd_mul.mp hab_odd
    have ha3 : 3 ≤ a := by
      rcases ha_odd with ⟨k, rfl⟩
      omega
    have hb2 : 2 ≤ b := by
      by_contra hb_lt
      have hb_le : b ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le with rfl | rfl
      · simp at hp_eq; omega
      · simp at hp_eq; omega
    have hpow_a : 8 ≤ 2 ^ a := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
    have hpow_lt : 2 ^ a < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) ha_lt
    apply of_not_two_three
    · refine not_prime_of_proper_dvd (d := 2 ^ a - 1) (by omega) (by omega) ?_
      rw [hp_eq, pow_mul]
      simpa using Nat.sub_dvd_pow_sub_pow (2 ^ a) 1 b
    · refine not_prime_of_proper_dvd (d := (2 ^ a + 1) / 3) ?_ ?_ ?_
      · omega
      · have h3a := Nat.mul_div_cancel' (three_dvd_two_pow_add_one ha_odd)
        have h3p := Nat.mul_div_cancel' (three_dvd_two_pow_add_one hodd)
        omega
      · have hdvd_sum : 2 ^ a + 1 ∣ 2 ^ p + 1 := by
          rw [hp_eq, pow_mul]
          simpa using hb_odd.nat_add_dvd_pow_add_pow (x := 2 ^ a) (y := 1)
        have h3a := Nat.mul_div_cancel' (three_dvd_two_pow_add_one ha_odd)
        have h3p := Nat.mul_div_cancel' (three_dvd_two_pow_add_one hodd)
        rw [← h3a, ← h3p] at hdvd_sum
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd_sum

/-! ### Section 3: Family 2 — All Sophie Germain Primes (`(2 * p + 1).Prime`) -/

private lemma not_form_of_sophie_germain {p : ℕ} (hp : p.Prime)
    (hq : (2 * p + 1).Prime) (hp11 : 11 ≤ p) : ¬ OfMersenneLikeForm p := by
  set q := 2 * p + 1 with hq_def
  have h3_ndvd_q : ¬ 3 ∣ q := by
    intro h3
    rcases hq.eq_one_or_self_of_dvd 3 h3 with h1 | h2 <;> omega
  have h5_ndvd_q : ¬ 5 ∣ q := by
    intro h5
    rcases hq.eq_one_or_self_of_dvd 5 h5 with h1 | h2 <;> omega
  rintro ⟨k, hk | hk | hk | hk⟩
  · have hk4 : 4 ≤ k := by
      by_contra hlt
      have hle : k ≤ 3 := by omega
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    obtain ⟨a, m, hm_odd, hk_eq⟩ := exists_two_pow_mul_odd (by omega : k ≠ 0)
    have hm1 : m = 1 := by
      by_contra hm_ne
      have hm3 : 3 ≤ m := by
        rcases hm_odd with ⟨t, rfl⟩
        omega
      have ha_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hlt_exp : 2 ^ a < k := by rw [hk_eq]; nlinarith
      have hlt_pow : 2 ^ (2 ^ a) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt_exp
      have hdvd : 2 ^ (2 ^ a) + 1 ∣ p := by
        rw [hk, hk_eq, pow_mul]
        simpa using hm_odd.nat_add_dvd_pow_add_pow (x := 2 ^ (2 ^ a)) (y := 1)
      exact not_prime_of_proper_dvd (by have : 1 ≤ 2 ^ (2 ^ a) := Nat.one_le_two_pow; omega)
        (by omega) hdvd hp
    subst hm1
    simp only [mul_one] at hk_eq
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have hle : a ≤ 1 := by omega
      have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    have h4k : 4 ∣ k := by
      rw [hk_eq]
      exact ⟨2 ^ (a - 2), by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
    obtain ⟨t, ht⟩ := h4k
    have h2k_mod : 2 ^ k % 5 = 1 := by
      rw [ht, pow_mul]
      simpa using sixteen_pow_mod_five t
    have hq_mod : q % 5 = 0 := by omega
    exact h5_ndvd_q (Nat.dvd_of_mod_eq_zero hq_mod)
  · have hk4 : 4 ≤ k := by
      by_contra hlt
      have hle : k ≤ 3 := by omega
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | hodd
      · exfalso
        have ht2 : 2 ≤ t := by omega
        have hpow_t : 4 ≤ 2 ^ t := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
        have hlt_pow : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hp_sub : p = 2 ^ k - 1 := by omega
        have hdvd : 2 ^ t - 1 ∣ p := by
          rw [hp_sub, ht, ← two_mul, mul_comm 2 t, pow_mul]
          simpa using Nat.sub_dvd_pow_sub_pow (2 ^ t) 1 2
        exact not_prime_of_proper_dvd (by omega) (by omega) hdvd hp
      · exact hodd
    obtain ⟨t, rfl⟩ := hk_odd
    have hp1_mod : (p + 1) % 3 = 2 := by
      rw [hk, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_mod, four_pow_mod_three]
    have hq_mod : q % 3 = 0 := by omega
    exact h3_ndvd_q (Nat.dvd_of_mod_eq_zero hq_mod)
  · have h4k_mod : 4 ^ k % 3 = 1 := four_pow_mod_three k
    have hq_mod : q % 3 = 0 := by omega
    exact h3_ndvd_q (Nat.dvd_of_mod_eq_zero hq_mod)
  · have h4k_mod : 4 ^ k % 3 = 1 := four_pow_mod_three k
    have hq_mod : q % 3 = 0 := by omega
    exact h3_ndvd_q (Nat.dvd_of_mod_eq_zero hq_mod)

private lemma family_sophie_germain {p : ℕ} (hodd : Odd p) (hp : p.Prime)
    (hq : (2 * p + 1).Prime) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) := by
  by_cases hp11 : 11 ≤ p
  · have hnot1 : ¬ OfMersenneLikeForm p := not_form_of_sophie_germain hp hq hp11
    set q := 2 * p + 1 with hq_def
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by omega
    have hq_div : q / 2 = p := by omega
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    rcases hp_mod4 with hp1 | hp3
    · have hq_mod8 : q % 8 = 3 := by omega
      have hnot_sq : ¬ IsSquare (2 : ZMod q) := by
        rw [ZMod.exists_sq_eq_two_iff hq2]
        omega
      have hne1 : (2 : ZMod q) ^ (q / 2) ≠ 1 := by
        intro h1
        exact hnot_sq ((ZMod.euler_criterion q h2ne).mpr h1)
      have hpow_neg : (2 : ZMod q) ^ p = -1 := by
        rcases ZMod.pow_div_two_eq_neg_one_or_one q h2ne with h1 | hm1
        · exact (hne1 h1).elim
        · rwa [hq_div] at hm1
      have hcast0 : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := by
        push_cast
        rw [hpow_neg]
        ring
      have hq_dvd_add : q ∣ 2 ^ p + 1 := (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mp hcast0
      have h3p := Nat.mul_div_cancel' (three_dvd_two_pow_add_one hodd)
      rw [← h3p] at hq_dvd_add
      have hq_ndvd3 : ¬ q ∣ 3 := by
        intro h3
        have := Nat.le_of_dvd (by norm_num) h3
        omega
      have hq_dvd_quot : q ∣ (2 ^ p + 1) / 3 := (hq.dvd_mul.mp hq_dvd_add).resolve_left hq_ndvd3
      have hq_lt : q < (2 ^ p + 1) / 3 := by
        have hlt := six_mul_add_three_lt_two_pow (by omega : 6 ≤ p)
        omega
      exact of_not_one_three hnot1
        (not_prime_of_proper_dvd (by omega) hq_lt hq_dvd_quot)
    · have hq_mod8 : q % 8 = 7 := by omega
      have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq_mod8)
      have hpow_one : (2 : ZMod q) ^ p = 1 := by
        have h := (ZMod.euler_criterion q h2ne).mp hsq
        rwa [hq_div] at h
      have hcast0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_two_pow)]
        push_cast
        rw [hpow_one, sub_self]
      have hq_dvd_sub : q ∣ 2 ^ p - 1 := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mp hcast0
      have hq_lt : q < 2 ^ p - 1 := by
        have hlt := two_mul_add_two_lt_two_pow (by omega : 4 ≤ p)
        omega
      exact of_not_one_two hnot1
        (not_prime_of_proper_dvd (by omega) hq_lt hq_dvd_sub)
  · have hp_cases : p = 3 ∨ p = 5 := by
      have hp_le : p ≤ 10 := by omega
      have hpm : p % 2 = 1 := Nat.odd_iff.mp hodd
      have hdec : ∀ n ≤ 10, n % 2 = 1 → n.Prime → (2 * n + 1).Prime → n = 3 ∨ n = 5 := by decide
      exact hdec p hp_le hpm hp hq
    rcases hp_cases with rfl | rfl
    · exact of_all_three ⟨1, by norm_num⟩ (by norm_num [MersennePrimality])
        (by norm_num [FermatQuotientPrimality])
    · exact of_all_three ⟨2, by norm_num⟩ (by norm_num [MersennePrimality])
        (by norm_num [FermatQuotientPrimality])

/-! ### Section 4: Verified Lucas Primality Certificates via Modular-Square Tables -/

private def checkSqs (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, s :: rest => (s == cur) && checkSqs n (Nat.mod (Nat.mul s s) n) rest

private def mulBits (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => Nat.mod 1 n
  | s :: rest, e =>
    if Nat.mod e 2 = 1 then Nat.mod (Nat.mul (mulBits n rest (Nat.div e 2)) s) n
    else mulBits n rest (Nat.div e 2)

private def mulBitsHalf (n : ℕ) (sqs : List ℕ) (e : ℕ) : ℕ :=
  let k := Nat.div sqs.length 2
  Nat.mod (Nat.mul (mulBits n (sqs.take k) (Nat.mod e (2 ^ k)))
                   (mulBits n (sqs.drop k) (Nat.div e (2 ^ k)))) n

private lemma mulBits_eq (n a : ℕ) (sqs : List ℕ) (e : ℕ)
    (hsq : checkSqs n (a % n) sqs = true) (he : e < 2 ^ sqs.length) :
    mulBits n sqs e = a ^ e % n := by
  induction sqs generalizing a e with
  | nil =>
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [mulBits]
    rfl
  | cons s rest ih =>
    simp only [checkSqs, Bool.and_eq_true, beq_iff_eq] at hsq
    obtain ⟨hs, hrest⟩ := hsq
    have hs_eq : Nat.mod (Nat.mul s s) n = (a * a) % n := by
      change (s * s) % n = (a * a) % n
      rw [hs, ← Nat.mul_mod]
    rw [hs_eq] at hrest
    have he' : e / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ'] at he
      omega
    have hrec := ih (a * a) (e / 2) hrest he'
    simp only [mulBits]
    split_ifs with hodd
    · change (mulBits n rest (e / 2) * s) % n = a ^ e % n
      rw [hrec, hs]
      have hdecomp : e = 2 * (e / 2) + 1 := by
        change e % 2 = 1 at hodd
        omega
      conv_rhs => rw [hdecomp]
      rw [pow_add, pow_one, pow_mul, sq, ← Nat.mul_mod]
    · change mulBits n rest (e / 2) = a ^ e % n
      rw [hrec]
      have hdecomp : e = 2 * (e / 2) := by
        change ¬ (e % 2 = 1) at hodd
        omega
      conv_rhs => rw [hdecomp]
      rw [pow_mul, sq]

private lemma checkSqs_append (n a : ℕ) (sqs1 sqs2 : List ℕ)
    (h : checkSqs n (a % n) (sqs1 ++ sqs2) = true) :
    checkSqs n (a % n) sqs1 = true ∧ checkSqs n ((a ^ (2 ^ sqs1.length)) % n) sqs2 = true := by
  induction sqs1 generalizing a with
  | nil =>
    simpa [checkSqs] using h
  | cons s rest ih =>
    simp only [List.cons_append, checkSqs, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨hs, hrest⟩ := h
    have hs_eq : Nat.mod (Nat.mul s s) n = (a * a) % n := by
      change (s * s) % n = (a * a) % n
      rw [hs, ← Nat.mul_mod]
    rw [hs_eq] at hrest ⊢
    obtain ⟨h1, h2⟩ := ih (a * a) hrest
    refine ⟨⟨hs, h1⟩, ?_⟩
    have hexp : (a * a) ^ (2 ^ rest.length) = a ^ (2 ^ (s :: rest).length) := by
      rw [← sq, ← pow_mul, List.length_cons, pow_succ']
    rwa [hexp] at h2

private lemma mulBitsHalf_eq (n a : ℕ) (sqs : List ℕ) (e : ℕ)
    (hsq : checkSqs n (a % n) sqs = true) (he : e < 2 ^ sqs.length) :
    mulBitsHalf n sqs e = a ^ e % n := by
  set k := sqs.length / 2
  have hk_le : k ≤ sqs.length := Nat.div_le_self _ _
  have hsplit : sqs.take k ++ sqs.drop k = sqs := List.take_append_drop k sqs
  rw [← hsplit] at hsq
  obtain ⟨hsq1, hsq2⟩ := checkSqs_append n a (sqs.take k) (sqs.drop k) hsq
  have hlen1 : (sqs.take k).length = k := by simp [hk_le]
  have hlen2 : (sqs.drop k).length = sqs.length - k := by simp
  rw [hlen1] at hsq2
  have hlt1 : e % 2 ^ k < 2 ^ (sqs.take k).length := by
    rw [hlen1]
    exact Nat.mod_lt e (Nat.two_pow_pos k)
  have hlt2 : e / 2 ^ k < 2 ^ (sqs.drop k).length := by
    rw [hlen2, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← pow_add, Nat.sub_add_cancel hk_le]
    exact he
  have h1 := mulBits_eq n a (sqs.take k) (e % 2 ^ k) hsq1 hlt1
  have h2 := mulBits_eq n (a ^ 2 ^ k) (sqs.drop k) (e / 2 ^ k) hsq2 hlt2
  change (mulBits n (sqs.take k) (e % 2 ^ k) * mulBits n (sqs.drop k) (e / 2 ^ k)) % n = a ^ e % n
  rw [h1, h2, ← Nat.mul_mod, ← pow_mul, ← pow_add, Nat.mod_add_div]

private lemma prime_of_lucas_table (n a : ℕ) (sqs ps qs : List ℕ)
    (hn : 1 < n)
    (hsq : checkSqs n (a % n) sqs = true)
    (hlen : n - 1 < 2 ^ sqs.length)
    (hprod : ps.prod = n - 1)
    (hsub : ∀ r ∈ ps, r ∈ qs)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hpow : mulBitsHalf n sqs (n - 1) = 1)
    (hcheck : ∀ q ∈ qs, mulBitsHalf n sqs ((n - 1) / q) ≠ 1) :
    n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · have hmod : a ^ (n - 1) % n = 1 % n := by
      rw [← mulBitsHalf_eq n a sqs (n - 1) hsq hlen, hpow, Nat.mod_eq_of_lt hn]
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    simpa using hcast
  · intro q hq hqd
    rw [← hprod] at hqd
    have hq_mem : q ∈ qs := by
      clear hprod hpow hcheck
      induction ps with
      | nil =>
        simp only [List.prod_nil] at hqd
        exact absurd (Nat.le_of_dvd zero_lt_one hqd) (by have := hq.two_le; omega)
      | cons r rs ih =>
        simp only [List.prod_cons] at hqd
        rcases hq.dvd_mul.mp hqd with hqr | hqrs
        · have hr_mem : r ∈ qs := hsub r (by simp)
          have hr : r.Prime := hprime r hr_mem
          have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
          simpa [heq] using hr_mem
        · exact ih (fun x hx => hsub x (List.mem_cons_of_mem r hx)) hqrs
    have hlt : (n - 1) / q < 2 ^ sqs.length := lt_of_le_of_lt (Nat.div_le_self _ _) hlen
    have hne : a ^ ((n - 1) / q) % n ≠ 1 % n := by
      rw [← mulBitsHalf_eq n a sqs ((n - 1) / q) hsq hlt, Nat.mod_eq_of_lt hn]
      exact hcheck q hq_mem
    intro heq
    apply hne
    have hcast : ((a ^ ((n - 1) / q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using heq
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

private lemma prime_M13 : MersennePrimality 13 := by
  refine prime_of_lucas_table (2 ^ 13 - 1) 17
    [17, 289, 1611, 6965, 4123, 2804, 7247, 6508, 6594, 3008, 5200, 1509, 8174]
    [2, 3, 3, 5, 7, 13] [2, 3, 5, 7, 13]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_W13 : FermatQuotientPrimality 13 := by
  refine prime_of_lucas_table ((2 ^ 13 + 1) / 3) 3
    [3, 9, 81, 1099, 699, 2483, 1422, 1144, 587, 463, 1351, 893]
    [2, 3, 5, 7, 13] [2, 3, 5, 7, 13]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_M17 : MersennePrimality 17 := by
  refine prime_of_lucas_table (2 ^ 17 - 1) 3
    [3, 9, 81, 6561, 55433, 120036, 6266, 72527, 24357, 36103, 56585, 59837, 62, 3844, 96384,
     87260, 131068]
    [2, 3, 5, 17, 257] [2, 3, 5, 17, 257]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_W17 : FermatQuotientPrimality 17 := by
  refine prime_of_lucas_table ((2 ^ 17 + 1) / 3) 6
    [6, 36, 1296, 19358, 38148, 10076, 31583, 20359, 36055, 24702, 298, 1422, 12298, 26253,
     38175, 17320]
    [2, 5, 17, 257] [2, 5, 17, 257]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

private lemma prime_M19 : MersennePrimality 19 := by
  refine prime_of_lucas_table (2 ^ 19 - 1) 3
    [3, 9, 81, 6561, 55187, 21786, 150061, 177071, 203580, 453337, 223013, 409062, 280924,
     517388, 410371, 227519, 466990, 385302, 524284]
    [2, 3, 3, 3, 7, 19, 73] [2, 3, 7, 19, 73]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_W19 : FermatQuotientPrimality 19 := by
  refine prime_of_lucas_table ((2 ^ 19 + 1) / 3) 17
    [17, 289, 83521, 92296, 78707, 142551, 45013, 142710, 137895, 117573, 6555, 151090, 120751,
     152148, 81687, 139866, 52025, 46044]
    [2, 3, 3, 7, 19, 73] [2, 3, 7, 19, 73]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_M31 : MersennePrimality 31 := by
  refine prime_of_lucas_table (2 ^ 31 - 1) 7
    [7, 49, 2401, 5764801, 621132276, 1565515858, 254926356, 505181450, 784826772, 1992759719,
     1181505519, 714812675, 330997682, 1632702277, 1049638675, 1405977407, 118315438,
     1064954231, 954354495, 446794602, 885699688, 151543255, 511252559, 138288726, 365438676,
     2094564678, 1967570846, 826843884, 2003390340, 2053169806, 2147483640]
    [2, 3, 3, 7, 11, 31, 151, 331] [2, 3, 7, 11, 31, 151, 331]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_W31 : FermatQuotientPrimality 31 := by
  refine prime_of_lucas_table ((2 ^ 31 + 1) / 3) 5
    [5, 25, 625, 390625, 116551546, 2610648, 85705861, 302715150, 410413486, 145797741,
     564443184, 64483513, 251386396, 631592570, 616373226, 244428, 331332895, 26700047,
     236950392, 712251444, 503307277, 168061315, 136404411, 648928474, 338029829, 599284939,
     673535834, 468030674, 114143327, 267836123]
    [2, 3, 7, 11, 31, 151, 331] [2, 3, 7, 11, 31, 151, 331]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_M61 : MersennePrimality 61 := by
  refine prime_of_lucas_table (2 ^ 61 - 1) 37
    [37, 1369, 1874161, 3512479453921, 2048012909902302799, 307828676072022436,
     1530484379699738889, 1671968728696755707, 649718369440752735, 1874702330417107273,
     5986862548113618, 1820568710247692212, 404534779322076428, 649492471404925175,
     1106896147619454396, 1669740733653474757, 1267668060077347163, 1416360387298873781,
     1564471842796986341, 735250336065844589, 1488752000173493138, 1320279768446765050,
     1747983813596511721, 67869839423255989, 2164827040180914092, 1744025871715016688,
     73251981582425893, 277374673314010419, 92934223038987942, 621132062226937276,
     552523982103027780, 1810209022387899939, 559096694736811184, 711094314562858615,
     1622448854954581329, 841055254665985916, 697959595997859570, 1808678955228361916,
     1904955967673210270, 1826762296907946662, 395654014531890260, 1189103440328413580,
     1894874107849652993, 302423639519868408, 512544735919841438, 994841178892020975,
     1365841398988935179, 1389315537057605538, 1620384436148347606, 1236195944141684822,
     1927669204547316455, 1367449615347781359, 1879906979325824564, 655204990766260670,
     617443249345278015, 93335154568859392, 1979613501565108617, 1945635272481320524,
     331539492389086583, 1344516579535654772, 2305843009213693914]
    [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    [2, 3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private lemma prime_W61 : FermatQuotientPrimality 61 := by
  refine prime_of_lucas_table ((2 ^ 61 + 1) / 3) 3
    [3, 9, 81, 6561, 43046721, 1853020188851841, 278326922138872624, 129612470465534191,
     673661407182704903, 77071521785957295, 740140656456291595, 508379072910728685,
     35032781204885279, 569482379369596567, 193286671932512833, 654063334657678402,
     396505188270036185, 79279184215476856, 474855329879162027, 207634070325198396,
     539360836307181504, 655989160942801718, 25978007363033477, 130665718519921833,
     711007954941491121, 647318853587529563, 660179416047420421, 442192042885320878,
     593746611457080373, 347857581738591388, 430394534093211739, 541897123206201329,
     578033797102755877, 321280245455574973, 733695042191974293, 78129408712621825,
     337457336964691565, 317324148107941194, 673608170086360648, 523005094840586421,
     599156122311469118, 602334746447216263, 525801398486787501, 102712962955022102,
     651482276160699950, 41284465504750066, 180241978958257954, 302114765261446904,
     400035652784685053, 118570301957165841, 566839244959503407, 367772249567173000,
     99034804038943123, 148473136092852121, 744875959419964463, 580852403393071932,
     74385755223155225, 494113643466178794, 283566883690870386, 282484244572929200]
    [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    [2, 3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-! ### Section 5: Family 3 — All Small Odd `p ≤ 61` -/

private lemma not_form_43 : ¬ OfMersenneLikeForm 43 := by
  rintro ⟨k, hk | hk | hk | hk⟩
  · have hle : k ≤ 5 := by
      by_contra hgt
      have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> norm_num at hk
  · have hle : k ≤ 5 := by
      by_contra hgt
      have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> norm_num at hk
  · have hle : k ≤ 2 := by
      by_contra hgt
      have : 4 ^ 3 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> norm_num at hk
  · have hle : k ≤ 2 := by
      by_contra hgt
      have : 4 ^ 3 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> norm_num at hk

private lemma family_le_61 {p : ℕ} (hodd : Odd p) (hle : p ≤ 61) :
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
      (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p) ∧
        (MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p) := by
  by_cases hp : p.Prime
  · by_cases hsg : (2 * p + 1).Prime
    · exact family_sophie_germain hodd hp hsg
    · have hpm : p % 2 = 1 := Nat.odd_iff.mp hodd
      have hmem : p ∈ ([7, 13, 17, 19, 31, 37, 43, 47, 59, 61] : List ℕ) := by
        have hdec : ∀ n ≤ 61, n % 2 = 1 → n.Prime →
            (2 * n + 1).Prime ∨ n ∈ ([7, 13, 17, 19, 31, 37, 43, 47, 59, 61] : List ℕ) := by decide
        exact (hdec p hle hpm hp).resolve_left hsg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact of_all_three ⟨3, by norm_num⟩ (by norm_num [MersennePrimality])
          (by norm_num [FermatQuotientPrimality])
      · exact of_all_three ⟨2, by norm_num⟩ prime_M13 prime_W13
      · exact of_all_three ⟨4, by norm_num⟩ prime_M17 prime_W17
      · exact of_all_three ⟨2, by norm_num⟩ prime_M19 prime_W19
      · exact of_all_three ⟨5, by norm_num⟩ prime_M31 prime_W31
      · exact of_not_two_three
          (not_prime_of_proper_dvd (d := 223) (by norm_num) (by norm_num) (by norm_num))
          (not_prime_of_proper_dvd (d := 1777) (by norm_num) (by norm_num) (by norm_num))
      · exact of_not_one_two not_form_43
          (not_prime_of_proper_dvd (d := 431) (by norm_num) (by norm_num) (by norm_num))
      · exact of_not_two_three
          (not_prime_of_proper_dvd (d := 2351) (by norm_num) (by norm_num) (by norm_num))
          (not_prime_of_proper_dvd (d := 283) (by norm_num) (by norm_num) (by norm_num))
      · exact of_not_two_three
          (not_prime_of_proper_dvd (d := 179951) (by norm_num) (by norm_num) (by norm_num))
          (not_prime_of_proper_dvd (d := 2833) (by norm_num) (by norm_num) (by norm_num))
      · exact of_all_three ⟨3, by norm_num⟩ prime_M61 prime_W61
  · exact family_not_prime hodd hp

end NewMersenneH1

theorem OMA.solution : OMA.R_wp_new_mersenne_conjecture_R1.H1 := by
  intro p hodd hfam
  rcases hfam with hnp | hsg | hle
  · exact NewMersenneH1.family_not_prime hodd hnp
  · by_cases hp : p.Prime
    · exact NewMersenneH1.family_sophie_germain hodd hp hsg
    · exact NewMersenneH1.family_not_prime hodd hp
  · exact NewMersenneH1.family_le_61 hodd hle
