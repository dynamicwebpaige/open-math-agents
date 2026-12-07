-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2301_12484_R1

namespace OMA.Proof_arxiv_2301_12484_R1_H1

open OMA.S_arxiv_2301_12484

/-! ### Section 1: Polynomial congruence modulo X^(N + 1) -/

private def polyModEq (N : ℕ) (p q : Polynomial ℤ) : Prop :=
  ∀ t ≤ N, p.coeff t = q.coeff t

private lemma polyModEq_refl (N : ℕ) (p : Polynomial ℤ) : polyModEq N p p :=
  fun _ _ => rfl

private lemma polyModEq_symm {N : ℕ} {p q : Polynomial ℤ} (h : polyModEq N p q) :
    polyModEq N q p :=
  fun t ht => (h t ht).symm

private lemma polyModEq_trans {N : ℕ} {p q r : Polynomial ℤ}
    (h1 : polyModEq N p q) (h2 : polyModEq N q r) : polyModEq N p r :=
  fun t ht => (h1 t ht).trans (h2 t ht)

private lemma polyModEq_add {N : ℕ} {p₁ p₂ q₁ q₂ : Polynomial ℤ}
    (h1 : polyModEq N p₁ q₁) (h2 : polyModEq N p₂ q₂) :
    polyModEq N (p₁ + p₂) (q₁ + q₂) := by
  intro t ht
  simp only [Polynomial.coeff_add, h1 t ht, h2 t ht]

private lemma polyModEq_sub {N : ℕ} {p₁ p₂ q₁ q₂ : Polynomial ℤ}
    (h1 : polyModEq N p₁ q₁) (h2 : polyModEq N p₂ q₂) :
    polyModEq N (p₁ - p₂) (q₁ - q₂) := by
  intro t ht
  simp only [Polynomial.coeff_sub, h1 t ht, h2 t ht]

private lemma polyModEq_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, polyModEq N (f i) (g i)) :
    polyModEq N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro t ht
  simp only [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => h i hi t ht

private lemma polyModEq_mul {N : ℕ} {p₁ p₂ q₁ q₂ : Polynomial ℤ}
    (h1 : polyModEq N p₁ q₁) (h2 : polyModEq N p₂ q₂) :
    polyModEq N (p₁ * p₂) (q₁ * q₂) := by
  intro t ht
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma polyModEq_prod {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, polyModEq N (f i) (g i)) :
    polyModEq N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact polyModEq_refl N 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact polyModEq_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polyModEq_X_pow_mul_zero {N k : ℕ} (p : Polynomial ℤ) (hk : N < k) :
    polyModEq N (Polynomial.X ^ k * p) 0 := by
  intro t ht
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_zero]

private lemma polyModEq_one_sub_X_pow {N d : ℕ} (hd : N < d) :
    polyModEq N (1 - Polynomial.X ^ d) 1 := by
  intro t ht
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]

private lemma polyModEq_prod_one_sub_X_pow_one {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → ℕ) (hs : ∀ i ∈ s, N < f i) :
    polyModEq N (∏ i ∈ s, (1 - Polynomial.X ^ f i)) 1 := by
  have h1 : polyModEq N (∏ i ∈ s, (1 - Polynomial.X ^ f i)) (∏ _i ∈ s, (1 : Polynomial ℤ)) :=
    polyModEq_prod s _ _ fun i hi => polyModEq_one_sub_X_pow (hs i hi)
  simpa using h1

private lemma coeff_zero_prod_one_sub_X_pow {N : ℕ} :
    (∏ d ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ d : Polynomial ℤ)).coeff 0 = 1 := by
  have h : ∀ (s : Finset ℕ), (∀ d ∈ s, 0 < d) →
      (∏ d ∈ s, (1 - Polynomial.X ^ d : Polynomial ℤ)).coeff 0 = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih (fun d hd => hs d (Finset.mem_insert_of_mem hd))]
      have ha0 : 0 < a := hs a (Finset.mem_insert_self a s)
      rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
        if_neg (by omega), sub_zero, mul_one]
  exact h (Finset.Icc 1 N) fun d hd => (Finset.mem_Icc.mp hd).1

private lemma polyModEq_cancel_right {N : ℕ} {p q u : Polynomial ℤ}
    (hu : u.coeff 0 = 1) (h : polyModEq N (p * u) (q * u)) : polyModEq N p q := by
  have hdiff : polyModEq N ((p - q) * u) 0 := by
    intro t ht
    rw [sub_mul, Polynomial.coeff_sub, h t ht, sub_self, Polynomial.coeff_zero]
  have hzero : ∀ t ≤ N, (p - q).coeff t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      have h0 := hdiff t ht
      rw [Polynomial.coeff_zero, Polynomial.coeff_mul] at h0
      have hmem : (t, 0) ∈ Finset.HasAntidiagonal.antidiagonal t :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero t)
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hrest :
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal t).erase (t, 0),
            (p - q).coeff x.1 * u.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ (t, 0) := (Finset.mem_erase.mp hx).1
        have hsum : x.1 + x.2 = t :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hlt : x.1 < t := by
          by_contra hge
          apply hne
          ext <;> omega
        rw [ih x.1 hlt (by omega), zero_mul]
      rw [hrest, add_zero, hu, mul_one] at h0
      exact h0
  intro t ht
  have := hzero t ht
  rw [Polynomial.coeff_sub] at this
  omega

/-! ### Section 2: q-binomial polynomials and exact recurrences -/

private noncomputable def qbinomNat : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 => qbinomNat n (r + 1) + Polynomial.X ^ (n - r) * qbinomNat n r

private lemma qbinomNat_zero_right (n : ℕ) : qbinomNat n 0 = 1 := by
  cases n <;> rfl

private lemma qbinomNat_eq_zero_of_lt {n r : ℕ} (h : n < r) : qbinomNat n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [qbinomNat]
      rw [ih (by omega), ih (by omega)]
      ring

private lemma qbinomNat_self (n : ℕ) : qbinomNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qbinomNat, Nat.sub_self, pow_zero, one_mul]
    rw [qbinomNat_eq_zero_of_lt (by omega), zero_add, ih]

private lemma qbinomNat_pascal_two (n r : ℕ) :
    qbinomNat (n + 1) (r + 1) = qbinomNat n r + Polynomial.X ^ (r + 1) * qbinomNat n (r + 1) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [qbinomNat]
    | succ r => simp [qbinomNat]
  | succ n ih =>
    cases r with
    | zero =>
      have h0 := ih 0
      rw [qbinomNat_zero_right] at h0
      change qbinomNat (n + 1) 1 + Polynomial.X ^ (n + 1 - 0) * qbinomNat (n + 1) 0 =
        qbinomNat (n + 1) 0 + Polynomial.X ^ 1 * (qbinomNat n 1 + Polynomial.X ^ (n - 0) * qbinomNat n 0)
      rw [qbinomNat_zero_right, qbinomNat_zero_right, Nat.sub_zero, Nat.sub_zero, h0]
      ring
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih (k + 1)
        have h2 := ih k
        change qbinomNat (n + 1) (k + 2) + Polynomial.X ^ (n + 1 - (k + 1)) * qbinomNat (n + 1) (k + 1) =
          qbinomNat (n + 1) (k + 1) + Polynomial.X ^ (k + 2) * qbinomNat (n + 1) (k + 2)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        have hlhs : qbinomNat (n + 1) (k + 2) + Polynomial.X ^ (n - k) * qbinomNat (n + 1) (k + 1) =
            (qbinomNat n (k + 1) + Polynomial.X ^ (k + 2) * qbinomNat n (k + 2)) +
              Polynomial.X ^ (n - k) * (qbinomNat n k + Polynomial.X ^ (k + 1) * qbinomNat n (k + 1)) := by
          rw [h1, h2]
        have hrhs : qbinomNat (n + 1) (k + 1) + Polynomial.X ^ (k + 2) * qbinomNat (n + 1) (k + 2) =
            (qbinomNat n (k + 1) + Polynomial.X ^ (n - k) * qbinomNat n k) +
              Polynomial.X ^ (k + 2) *
                (qbinomNat n (k + 2) + Polynomial.X ^ (n - (k + 1)) * qbinomNat n (k + 1)) := by
          rfl
        have hpow1 : Polynomial.X ^ (n - k) * (Polynomial.X ^ (k + 1) : Polynomial ℤ) =
            Polynomial.X ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : Polynomial.X ^ (k + 2) * (Polynomial.X ^ (n - (k + 1)) : Polynomial ℤ) =
            Polynomial.X ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hlhs, hrhs]
        calc
          qbinomNat n (k + 1) + Polynomial.X ^ (k + 2) * qbinomNat n (k + 2) +
              Polynomial.X ^ (n - k) * (qbinomNat n k + Polynomial.X ^ (k + 1) * qbinomNat n (k + 1))
            = qbinomNat n (k + 1) + Polynomial.X ^ (n - k) * qbinomNat n k +
                Polynomial.X ^ (k + 2) * qbinomNat n (k + 2) +
                (Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1)) * qbinomNat n (k + 1) := by ring
          _ = qbinomNat n (k + 1) + Polynomial.X ^ (n - k) * qbinomNat n k +
                Polynomial.X ^ (k + 2) * qbinomNat n (k + 2) +
                (Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1))) * qbinomNat n (k + 1) := by
              rw [hpow1, hpow2]
          _ = qbinomNat n (k + 1) + Polynomial.X ^ (n - k) * qbinomNat n k +
                Polynomial.X ^ (k + 2) *
                  (qbinomNat n (k + 2) + Polynomial.X ^ (n - (k + 1)) * qbinomNat n (k + 1)) := by
              ring
      · by_cases heq : k = n
        · subst heq
          rw [qbinomNat_self (k + 2), qbinomNat_self (k + 1),
            qbinomNat_eq_zero_of_lt (by omega)]
          ring
        · rw [qbinomNat_eq_zero_of_lt (by omega), qbinomNat_eq_zero_of_lt (by omega),
            qbinomNat_eq_zero_of_lt (by omega)]
          ring

private lemma qbinomNat_symm {n r : ℕ} (h : r ≤ n) : qbinomNat n r = qbinomNat n (n - r) := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp [qbinomNat_zero_right, qbinomNat_self]
    · by_cases hrn : r = n + 1
      · subst hrn; simp [qbinomNat_zero_right, qbinomNat_self]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hk : k < n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        conv_rhs => rw [hsub, qbinomNat_pascal_two]
        change qbinomNat n (k + 1) + Polynomial.X ^ (n - k) * qbinomNat n k =
          qbinomNat n (n - (k + 1)) + Polynomial.X ^ (n - (k + 1) + 1) * qbinomNat n (n - (k + 1) + 1)
        have h1 : n - k = n - (k + 1) + 1 := by omega
        rw [ih (r := k + 1) (by omega), ih (r := k) (by omega), h1]

private lemma qbinomNat_mul_prod {n r : ℕ} (h : r ≤ n) :
    qbinomNat n r * (∏ d ∈ Finset.Icc 1 r, (1 - Polynomial.X ^ d)) =
      ∏ d ∈ Finset.Icc (n - r + 1) n, (1 - Polynomial.X ^ d) := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this
    simp [qbinomNat]
  | succ n ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have h2 : Finset.Icc (n + 1 - 0 + 1) (n + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [qbinomNat_zero_right, h1, h2]
      simp
    · by_cases hrn : r = n + 1
      · subst hrn
        rw [qbinomNat_self, one_mul, Nat.sub_self, zero_add]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hk : k + 1 ≤ n := by omega
        change (qbinomNat n (k + 1) + Polynomial.X ^ (n - k) * qbinomNat n k) *
            (∏ d ∈ Finset.Icc 1 (k + 1), (1 - Polynomial.X ^ d : Polynomial ℤ)) =
          ∏ d ∈ Finset.Icc (n + 1 - (k + 1) + 1) (n + 1), (1 - Polynomial.X ^ d : Polynomial ℤ)
        have hsplit1 :
            ∏ d ∈ Finset.Icc 1 (k + 1), (1 - Polynomial.X ^ d : Polynomial ℤ) =
              (∏ d ∈ Finset.Icc 1 k, (1 - Polynomial.X ^ d : Polynomial ℤ)) *
                (1 - Polynomial.X ^ (k + 1)) := by
          have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [this, Finset.prod_insert (by simp), mul_comm]
        rw [add_mul, ih hk]
        have hterm2 :
            Polynomial.X ^ (n - k) * qbinomNat n k *
              (∏ d ∈ Finset.Icc 1 (k + 1), (1 - Polynomial.X ^ d : Polynomial ℤ)) =
            Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1)) *
              (∏ d ∈ Finset.Icc (n - k + 1) n, (1 - Polynomial.X ^ d : Polynomial ℤ)) := by
          rw [hsplit1, ← ih (by omega)]
          ring
        rw [hterm2]
        have hsplit2 :
            ∏ d ∈ Finset.Icc (n - (k + 1) + 1) n, (1 - Polynomial.X ^ d : Polynomial ℤ) =
              (1 - Polynomial.X ^ (n - k)) *
                ∏ d ∈ Finset.Icc (n - k + 1) n, (1 - Polynomial.X ^ d : Polynomial ℤ) := by
          have hset : Finset.Icc (n - (k + 1) + 1) n = insert (n - k) (Finset.Icc (n - k + 1) n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.prod_insert (by simp)]
        have hsplit3 :
            ∏ d ∈ Finset.Icc (n + 1 - (k + 1) + 1) (n + 1), (1 - Polynomial.X ^ d : Polynomial ℤ) =
              (1 - Polynomial.X ^ (n + 1)) *
                ∏ d ∈ Finset.Icc (n - k + 1) n, (1 - Polynomial.X ^ d : Polynomial ℤ) := by
          have hset : Finset.Icc (n + 1 - (k + 1) + 1) (n + 1) =
              insert (n + 1) (Finset.Icc (n - k + 1) n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.prod_insert (by simp)]
        rw [hsplit2, hsplit3, ← add_mul]
        congr 1
        have hpow : Polynomial.X ^ (n - k) * (Polynomial.X ^ (k + 1) : Polynomial ℤ) =
            Polynomial.X ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (1 : Polynomial ℤ) - Polynomial.X ^ (n - k) +
              Polynomial.X ^ (n - k) * ((1 : Polynomial ℤ) - Polynomial.X ^ (k + 1))
            = (1 : Polynomial ℤ) - Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1) := by ring
          _ = (1 : Polynomial ℤ) - Polynomial.X ^ (n + 1) := by rw [hpow]

private noncomputable def qbinom (n : ℕ) (r : ℤ) : Polynomial ℤ :=
  if 0 ≤ r then qbinomNat n r.toNat else 0

private lemma qbinom_of_nonneg (n : ℕ) {r : ℤ} (hr : 0 ≤ r) :
    qbinom n r = qbinomNat n r.toNat := by
  simp [qbinom, hr]

private lemma qbinom_eq_zero_of_lt_zero (n : ℕ) {r : ℤ} (hr : r < 0) : qbinom n r = 0 := by
  simp [qbinom, not_le.mpr hr]

private lemma qbinom_eq_zero_of_gt (n : ℕ) {r : ℤ} (hr : (n : ℤ) < r) : qbinom n r = 0 := by
  rw [qbinom_of_nonneg n (by omega)]
  exact qbinomNat_eq_zero_of_lt (by omega)

private lemma qbinom_zero (n : ℕ) : qbinom n 0 = 1 := by
  simp [qbinom, qbinomNat_zero_right]

private lemma qbinom_self (n : ℕ) : qbinom n n = 1 := by
  rw [qbinom_of_nonneg n (Int.natCast_nonneg n)]
  simp [qbinomNat_self]

private lemma qbinom_symm (n : ℕ) (r : ℤ) : qbinom n r = qbinom n ((n : ℤ) - r) := by
  by_cases h1 : r < 0
  · rw [qbinom_eq_zero_of_lt_zero n h1, qbinom_eq_zero_of_gt n (by omega)]
  · by_cases h2 : (n : ℤ) < r
    · rw [qbinom_eq_zero_of_gt n h2, qbinom_eq_zero_of_lt_zero n (by omega)]
    · rw [qbinom_of_nonneg n (by omega), qbinom_of_nonneg n (by omega)]
      have hto : ((n : ℤ) - r).toNat = n - r.toNat := by omega
      rw [hto]
      exact qbinomNat_symm (by omega)

private lemma qbinom_pascal_one (n : ℕ) (r : ℤ) :
    qbinom (n + 1) r - qbinom n r =
      Polynomial.X ^ (((n + 1 : ℕ) : ℤ) - r).toNat * qbinom n (r - 1) := by
  by_cases h1 : r ≤ 0
  · by_cases h0 : r = 0
    · subst h0
      rw [qbinom_zero, qbinom_zero, sub_self, qbinom_eq_zero_of_lt_zero n (by omega), mul_zero]
    · rw [qbinom_eq_zero_of_lt_zero (n + 1) (by omega), qbinom_eq_zero_of_lt_zero n (by omega),
        qbinom_eq_zero_of_lt_zero n (by omega), sub_self, mul_zero]
  · by_cases h2 : ((n + 1 : ℕ) : ℤ) < r
    · rw [qbinom_eq_zero_of_gt (n + 1) h2, qbinom_eq_zero_of_gt n (by omega),
        qbinom_eq_zero_of_gt n (by omega), sub_self, mul_zero]
    · rw [qbinom_of_nonneg (n + 1) (by omega), qbinom_of_nonneg n (by omega),
        qbinom_of_nonneg n (by omega)]
      have hr : r.toNat = (r - 1).toNat + 1 := by omega
      have hexp : (((n + 1 : ℕ) : ℤ) - r).toNat = n - (r - 1).toNat := by omega
      rw [hr, hexp]
      simp only [qbinomNat]
      ring

private lemma qbinom_pascal_two (n : ℕ) (r : ℤ) :
    qbinom (n + 1) r - qbinom n (r - 1) = Polynomial.X ^ r.toNat * qbinom n r := by
  have h := qbinom_pascal_one n (((n + 1 : ℕ) : ℤ) - r)
  rw [← qbinom_symm (n + 1) r] at h
  have h1 : qbinom n (((n + 1 : ℕ) : ℤ) - r) = qbinom n (r - 1) := by
    rw [qbinom_symm n (r - 1)]
    congr 1; omega
  have h2 : qbinom n (((n + 1 : ℕ) : ℤ) - r - 1) = qbinom n r := by
    rw [qbinom_symm n r]
    congr 1; omega
  have h3 : (((n + 1 : ℕ) : ℤ) - (((n + 1 : ℕ) : ℤ) - r)).toNat = r.toNat := by
    congr 1; omega
  rw [h1, h2, h3] at h
  exact h

private lemma qbinom_four_term (k : ℕ) (r : ℤ) :
    qbinom (k + 2) r =
      qbinom (k + 1) r + qbinom (k + 1) (r - 1) -
        (1 - Polynomial.X ^ (k + 1)) * qbinom k (r - 1) := by
  by_cases h1 : r ≤ 0
  · rw [qbinom_eq_zero_of_lt_zero (k + 1) (r := r - 1) (by omega),
      qbinom_eq_zero_of_lt_zero k (r := r - 1) (by omega)]
    by_cases h0 : r = 0
    · subst h0; simp [qbinom_zero]
    · simp [qbinom_eq_zero_of_lt_zero _ (show r < 0 by omega)]
  · by_cases h2 : r = 1
    · subst h2
      have hp := qbinom_pascal_one (k + 1) 1
      have hsub : (((k + 2 : ℕ) : ℤ) - 1).toNat = k + 1 := by omega
      rw [hsub] at hp
      have hz1 : qbinom (k + 1) 0 = 1 := qbinom_zero (k + 1)
      have hz2 : qbinom k 0 = 1 := qbinom_zero k
      have hsub0 : (1 : ℤ) - 1 = 0 := by norm_num
      rw [hsub0, hz1] at hp
      rw [hsub0, hz1, hz2]
      linear_combination hp
    · by_cases h3 : ((k + 2 : ℕ) : ℤ) ≤ r
      · by_cases heq : r = ((k + 2 : ℕ) : ℤ)
        · subst heq
          have hself1 : qbinom (k + 2) ((k + 2 : ℕ) : ℤ) = 1 := qbinom_self (k + 2)
          have hself2 : qbinom (k + 1) (((k + 2 : ℕ) : ℤ) - 1) = 1 := by
            have : (((k + 2 : ℕ) : ℤ) - 1) = (k + 1 : ℕ) := by omega
            rw [this, qbinom_self (k + 1)]
          rw [hself1, hself2, qbinom_eq_zero_of_gt (k + 1) (r := ((k + 2 : ℕ) : ℤ)) (by omega),
            qbinom_eq_zero_of_gt k (r := ((k + 2 : ℕ) : ℤ) - 1) (by omega)]
          ring
        · rw [qbinom_eq_zero_of_gt (k + 2) (by omega),
            qbinom_eq_zero_of_gt (k + 1) (r := r) (by omega),
            qbinom_eq_zero_of_gt (k + 1) (r := r - 1) (by omega),
            qbinom_eq_zero_of_gt k (r := r - 1) (by omega)]
          ring
      · have hp1 := qbinom_pascal_one (k + 1) r
        have hp2 := qbinom_pascal_one k (r - 1)
        have hp3 := qbinom_pascal_two k (r - 1)
        have he1 : (((k + 2 : ℕ) : ℤ) - r).toNat = (((k + 1 : ℕ) : ℤ) - (r - 1)).toNat := by omega
        have hpow : Polynomial.X ^ (((k + 2 : ℕ) : ℤ) - r).toNat *
            (Polynomial.X ^ (r - 1).toNat : Polynomial ℤ) = Polynomial.X ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        have hstep :
            Polynomial.X ^ (((k + 2 : ℕ) : ℤ) - r).toNat * qbinom (k + 1) (r - 1) =
              qbinom (k + 1) (r - 1) - (1 - Polynomial.X ^ (k + 1)) * qbinom k (r - 1) := by
          have hmul :
              Polynomial.X ^ (((k + 2 : ℕ) : ℤ) - r).toNat * qbinom (k + 1) (r - 1) =
              Polynomial.X ^ (((k + 2 : ℕ) : ℤ) - r).toNat * qbinom k (r - 1 - 1) +
              (Polynomial.X ^ (((k + 2 : ℕ) : ℤ) - r).toNat * Polynomial.X ^ (r - 1).toNat) *
                qbinom k (r - 1) := by
            linear_combination Polynomial.X ^ (((k + 2 : ℕ) : ℤ) - r).toNat * hp3
          rw [hpow] at hmul
          rw [← he1] at hp2
          linear_combination hmul - hp2
        linear_combination hp1 + hstep

private lemma qbinom_double_step (M : ℕ) (n : ℤ) :
    qbinom (2 * M + 2) ((M : ℤ) + 1 + n) =
      (1 + Polynomial.X ^ (2 * M + 1)) * qbinom (2 * M) ((M : ℤ) + n) +
      Polynomial.X ^ ((M : ℤ) + 1 + n).toNat * qbinom (2 * M) ((M : ℤ) + 1 + n) +
      Polynomial.X ^ ((M : ℤ) + 1 - n).toNat * qbinom (2 * M) ((M : ℤ) + n - 1) := by
  have hp1 := qbinom_pascal_one (2 * M + 1) ((M : ℤ) + 1 + n)
  have hp2a := qbinom_pascal_two (2 * M) ((M : ℤ) + 1 + n)
  have hp2b := qbinom_pascal_two (2 * M) ((M : ℤ) + n)
  have ha1 : (M : ℤ) + 1 + n - 1 = (M : ℤ) + n := by omega
  have ha2 : (((2 * M + 1 + 1 : ℕ) : ℤ) - ((M : ℤ) + 1 + n)).toNat = ((M : ℤ) + 1 - n).toNat := by
    congr 1; omega
  rw [ha1, ha2] at hp1
  rw [ha1] at hp2a
  have hmid :
      Polynomial.X ^ ((M : ℤ) + 1 - n).toNat * Polynomial.X ^ ((M : ℤ) + n).toNat *
        qbinom (2 * M) ((M : ℤ) + n) =
      Polynomial.X ^ (2 * M + 1) * qbinom (2 * M) ((M : ℤ) + n) := by
    by_cases hn : -(M : ℤ) ≤ n ∧ n ≤ M
    · rw [← pow_add]
      congr 2
      omega
    · have hzero : qbinom (2 * M) ((M : ℤ) + n) = 0 := by
        by_cases hlt : n < -(M : ℤ)
        · exact qbinom_eq_zero_of_lt_zero (2 * M) (by omega)
        · exact qbinom_eq_zero_of_gt (2 * M) (by omega)
      rw [hzero, mul_zero, mul_zero]
  linear_combination hp1 + hp2a + Polynomial.X ^ ((M : ℤ) + 1 - n).toNat * hp2b + hmid

private lemma prod_comp_X_pow {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (P : ℕ) :
    (∏ i ∈ s, f i).comp (Polynomial.X ^ P) = ∏ i ∈ s, (f i).comp (Polynomial.X ^ P) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_comp, ih]

private lemma qbinom_comp_mul_prod_modEq {N₀ M P : ℕ} {c : ℤ}
    (hP : 0 < P) (h1 : (N₀ : ℤ) < (M : ℤ) + c) (h2 : (N₀ : ℤ) < (M : ℤ) - c) :
    polyModEq N₀
      ((qbinom (2 * M) ((M : ℤ) + c)).comp (Polynomial.X ^ P) *
        ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * d))) 1 := by
  set r : ℕ := ((M : ℤ) + c).toNat
  have hr_eq : (r : ℤ) = (M : ℤ) + c := Int.toNat_of_nonneg (by omega)
  have hr_gt : N₀ < r := by omega
  have hr_le : r ≤ 2 * M := by omega
  have hqb : qbinom (2 * M) ((M : ℤ) + c) = qbinomNat (2 * M) r :=
    qbinom_of_nonneg (2 * M) (by omega)
  have hprod := congrArg (fun p => p.comp (Polynomial.X ^ P)) (qbinomNat_mul_prod hr_le)
  rw [Polynomial.mul_comp, prod_comp_X_pow, prod_comp_X_pow] at hprod
  have hterm : ∀ d : ℕ,
      (1 - Polynomial.X ^ d : Polynomial ℤ).comp (Polynomial.X ^ P) =
        1 - Polynomial.X ^ (P * d) := by
    intro d
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_pow_comp, ← pow_mul]
  simp only [hterm] at hprod
  have hsplit :
      ∏ d ∈ Finset.Icc 1 r, (1 - Polynomial.X ^ (P * d) : Polynomial ℤ) =
        (∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * d))) *
        (∏ d ∈ Finset.Icc (N₀ + 1) r, (1 - Polynomial.X ^ (P * d))) := by
    rw [← Finset.prod_union]
    · congr 1
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
  have htail1 : polyModEq N₀ (∏ d ∈ Finset.Icc (N₀ + 1) r, (1 - Polynomial.X ^ (P * d))) 1 := by
    refine polyModEq_prod_one_sub_X_pow_one _ (fun d => P * d) fun d hd => ?_
    have hd1 := (Finset.mem_Icc.mp hd).1
    nlinarith
  have htail2 :
      polyModEq N₀ (∏ d ∈ Finset.Icc (2 * M - r + 1) (2 * M), (1 - Polynomial.X ^ (P * d))) 1 := by
    refine polyModEq_prod_one_sub_X_pow_one _ (fun d => P * d) fun d hd => ?_
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hgt : N₀ < 2 * M - r + 1 := by omega
    nlinarith
  rw [hqb]
  have hstep1 :
      polyModEq N₀
        ((qbinomNat (2 * M) r).comp (Polynomial.X ^ P) *
          ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * d)))
        ((qbinomNat (2 * M) r).comp (Polynomial.X ^ P) *
          (∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * d))) *
          (∏ d ∈ Finset.Icc (N₀ + 1) r, (1 - Polynomial.X ^ (P * d)))) := by
    have := polyModEq_mul (polyModEq_refl N₀
      ((qbinomNat (2 * M) r).comp (Polynomial.X ^ P) *
        ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * d)))) (polyModEq_symm htail1)
    simpa [mul_one] using this
  refine polyModEq_trans hstep1 ?_
  rw [mul_assoc, ← hsplit, hprod]
  exact htail2

private lemma qbinom_mul_prod_modEq {N₀ M : ℕ} {c : ℤ}
    (h1 : (N₀ : ℤ) < (M : ℤ) + c) (h2 : (N₀ : ℤ) < (M : ℤ) - c) :
    polyModEq N₀
      (qbinom (2 * M) ((M : ℤ) + c) * ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ d)) 1 := by
  have h := qbinom_comp_mul_prod_modEq (P := 1) (by omega) h1 h2
  simpa [pow_one, Polynomial.comp_X] using h

/-! ### Section 3: Theta exponent, signs, and Finite Jacobi Triple Product -/

private def E (D : ℕ) (sh : ℤ) (n : ℤ) : ℤ :=
  (D : ℤ) * n ^ 2 + sh * n

private lemma E_ge_sq {D : ℕ} {sh : ℤ} (hD : 2 ≤ D) (hsh1 : -((D : ℤ) - 1) ≤ sh)
    (hsh2 : sh ≤ (D : ℤ) - 1) (n : ℤ) : n ^ 2 ≤ E D sh n := by
  unfold E
  have h1 : (D - 1 : ℤ) * (n ^ 2 - n) ≥ 0 := by
    have hnn : 0 ≤ n ^ 2 - n := by
      by_cases hn : n ≤ 0 <;> nlinarith
    nlinarith
  have h2 : (D - 1 : ℤ) * (n ^ 2 + n) ≥ 0 := by
    have hnn : 0 ≤ n ^ 2 + n := by
      by_cases hn : 0 ≤ n <;> nlinarith
    nlinarith
  by_cases hn : 0 ≤ n
  · nlinarith
  · nlinarith

private lemma E_nonneg {D : ℕ} {sh : ℤ} (hD : 2 ≤ D) (hsh1 : -((D : ℤ) - 1) ≤ sh)
    (hsh2 : sh ≤ (D : ℤ) - 1) (n : ℤ) : 0 ≤ E D sh n := by
  have := E_ge_sq hD hsh1 hsh2 n
  nlinarith

private noncomputable def signInt (n : ℤ) : Polynomial ℤ :=
  if n % 2 = 0 then 1 else -1

private lemma signInt_zero : signInt 0 = 1 := by simp [signInt]

private lemma signInt_two_mul (m : ℤ) : signInt (2 * m) = 1 := by
  simp [signInt]

private lemma signInt_two_mul_add_one (m : ℤ) : signInt (2 * m + 1) = -1 := by
  unfold signInt
  rw [if_neg (by omega)]

private lemma signInt_add_one (n : ℤ) : signInt (n + 1) = -signInt n := by
  unfold signInt
  split_ifs with h1 h2
  · exfalso; omega
  · ring
  · ring
  · exfalso; omega

private lemma signInt_sub_one (n : ℤ) : signInt (n - 1) = -signInt n := by
  unfold signInt
  split_ifs with h1 h2
  · exfalso; omega
  · ring
  · ring
  · exfalso; omega

private noncomputable def jtpSum (D : ℕ) (sh : ℤ) (M : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
    signInt n * Polynomial.X ^ (E D sh n).toNat *
      (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D))

private lemma jtp_finite {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hadd : (α : ℤ) + β = 2 * D) (hsub : (α : ℤ) - β = 2 * sh) (M : ℕ) :
    (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - α))) *
    (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - β))) =
      jtpSum D sh M := by
  have hsh1 : -((D : ℤ) - 1) ≤ sh := by omega
  have hsh2 : sh ≤ (D : ℤ) - 1 := by omega
  have hEnn : ∀ n : ℤ, 0 ≤ E D sh n := E_nonneg hD hsh1 hsh2
  induction M with
  | zero =>
    simp [jtpSum, signInt_zero, E, qbinom_zero]
  | succ M ih =>
    have hprod1 :
        ∏ m ∈ Finset.Icc 1 (M + 1), (1 - Polynomial.X ^ (2 * D * m - α) : Polynomial ℤ) =
          (1 - Polynomial.X ^ (2 * D * (M + 1) - α)) *
          ∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - α)) := by
      have : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.prod_insert (by simp)]
    have hprod2 :
        ∏ m ∈ Finset.Icc 1 (M + 1), (1 - Polynomial.X ^ (2 * D * m - β) : Polynomial ℤ) =
          (1 - Polynomial.X ^ (2 * D * (M + 1) - β)) *
          ∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - β)) := by
      have : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.prod_insert (by simp)]
    rw [hprod1, hprod2]
    have hlhs :
        (1 - Polynomial.X ^ (2 * D * (M + 1) - α)) *
          (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - α))) *
          ((1 - Polynomial.X ^ (2 * D * (M + 1) - β)) *
            (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - β)))) =
        (1 - Polynomial.X ^ (2 * D * (M + 1) - α)) *
          (1 - Polynomial.X ^ (2 * D * (M + 1) - β)) * jtpSum D sh M := by
      rw [← ih]; ring
    rw [hlhs]
    -- Expand jtpSum D sh (M + 1) via qbinom_double_step
    unfold jtpSum
    have hterm_step : ∀ n : ℤ,
        signInt n * Polynomial.X ^ (E D sh n).toNat *
          (qbinom (2 * (M + 1)) (((M + 1 : ℕ) : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) =
        (1 + Polynomial.X ^ (2 * D * (2 * M + 1))) *
          (signInt n * Polynomial.X ^ (E D sh n).toNat *
            (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D))) +
        signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 + n).toNat) *
          (qbinom (2 * M) ((M : ℤ) + 1 + n)).comp (Polynomial.X ^ (2 * D)) +
        signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 - n).toNat) *
          (qbinom (2 * M) ((M : ℤ) + n - 1)).comp (Polynomial.X ^ (2 * D)) := by
      intro n
      have hds := congrArg (fun p => p.comp (Polynomial.X ^ (2 * D))) (qbinom_double_step M n)
      have harg1 : 2 * (M + 1) = 2 * M + 2 := by omega
      have harg2 : (((M + 1 : ℕ) : ℤ) + n) = (M : ℤ) + 1 + n := by push_cast; ring
      rw [harg1, harg2, hds]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp,
        Polynomial.X_pow_comp, ← pow_mul]
      rw [pow_add, pow_add]
      ring
    simp only [hterm_step, Finset.sum_add_distrib]
    -- Evaluate Sum 1
    have hsum1 :
        ∑ n ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ),
          (1 + Polynomial.X ^ (2 * D * (2 * M + 1))) *
            (signInt n * Polynomial.X ^ (E D sh n).toNat *
              (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D))) =
        (1 + Polynomial.X ^ (2 * D * (2 * M + 1))) *
          ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
            signInt n * Polynomial.X ^ (E D sh n).toNat *
              (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) := by
      rw [← Finset.mul_sum]
      congr 1
      symm
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
      · simp only [Finset.mem_Icc] at hn ⊢; omega
      · simp only [Finset.mem_Icc] at hn hnot
        have hzero : qbinom (2 * M) ((M : ℤ) + n) = 0 := by
          by_cases hlt : n < -(M : ℤ)
          · exact qbinom_eq_zero_of_lt_zero (2 * M) (by omega)
          · exact qbinom_eq_zero_of_gt (2 * M) (by omega)
        simp [hzero]
    -- Evaluate Sum 2 (reindex n' = n + 1)
    have hsum2 :
        ∑ n ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ),
          signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 + n).toNat) *
            (qbinom (2 * M) ((M : ℤ) + 1 + n)).comp (Polynomial.X ^ (2 * D)) =
        -(Polynomial.X ^ (2 * D * (M + 1) - α)) *
          ∑ n' ∈ Finset.Icc (-(M : ℤ)) M,
            signInt n' * Polynomial.X ^ (E D sh n').toNat *
              (qbinom (2 * M) ((M : ℤ) + n')).comp (Polynomial.X ^ (2 * D)) := by
      rw [Finset.mul_sum]
      have hshrink :
          ∑ n ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ),
            signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 + n).toNat) *
              (qbinom (2 * M) ((M : ℤ) + 1 + n)).comp (Polynomial.X ^ (2 * D)) =
          ∑ n ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M : ℤ) - 1),
            signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 + n).toNat) *
              (qbinom (2 * M) ((M : ℤ) + 1 + n)).comp (Polynomial.X ^ (2 * D)) := by
        symm
        refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
        · simp only [Finset.mem_Icc] at hn ⊢; omega
        · simp only [Finset.mem_Icc] at hn hnot
          have hzero : qbinom (2 * M) ((M : ℤ) + 1 + n) = 0 :=
            qbinom_eq_zero_of_gt (2 * M) (by omega)
          simp [hzero]
      rw [hshrink]
      refine Finset.sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro n' hn'
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn'
        refine ⟨n' - 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]; omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hsign : signInt (n + 1) = -signInt n := signInt_add_one n
        have harg : (M : ℤ) + 1 + n = (M : ℤ) + (n + 1) := by ring
        have hexp :
            (E D sh n).toNat + 2 * D * ((M : ℤ) + 1 + n).toNat =
              (2 * D * (M + 1) - α) + (E D sh (n + 1)).toNat := by
          have hnn1 : 0 ≤ E D sh n := hEnn n
          have hnn2 : 0 ≤ E D sh (n + 1) := hEnn (n + 1)
          have hnn3 : 0 ≤ (M : ℤ) + 1 + n := by omega
          have hnn4 : α ≤ 2 * D * (M + 1) := by nlinarith
          have hz :
              E D sh n + 2 * (D : ℤ) * ((M : ℤ) + 1 + n) =
                (2 * (D : ℤ) * ((M : ℤ) + 1) - (α : ℤ)) + E D sh (n + 1) := by
            unfold E
            have hDa : (D : ℤ) + sh = α := by omega
            nlinarith
          zify [hnn4]
          rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnn3]
          linarith
        rw [hexp, harg, pow_add, hsign]
        ring
    -- Evaluate Sum 3 (reindex n' = n - 1)
    have hsum3 :
        ∑ n ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ),
          signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 - n).toNat) *
            (qbinom (2 * M) ((M : ℤ) + n - 1)).comp (Polynomial.X ^ (2 * D)) =
        -(Polynomial.X ^ (2 * D * (M + 1) - β)) *
          ∑ n' ∈ Finset.Icc (-(M : ℤ)) M,
            signInt n' * Polynomial.X ^ (E D sh n').toNat *
              (qbinom (2 * M) ((M : ℤ) + n')).comp (Polynomial.X ^ (2 * D)) := by
      rw [Finset.mul_sum]
      have hshrink :
          ∑ n ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ),
            signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 - n).toNat) *
              (qbinom (2 * M) ((M : ℤ) + n - 1)).comp (Polynomial.X ^ (2 * D)) =
          ∑ n ∈ Finset.Icc (1 - (M : ℤ)) (M + 1 : ℕ),
            signInt n * Polynomial.X ^ ((E D sh n).toNat + 2 * D * ((M : ℤ) + 1 - n).toNat) *
              (qbinom (2 * M) ((M : ℤ) + n - 1)).comp (Polynomial.X ^ (2 * D)) := by
        symm
        refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
        · simp only [Finset.mem_Icc] at hn ⊢; omega
        · simp only [Finset.mem_Icc] at hn hnot
          have hzero : qbinom (2 * M) ((M : ℤ) + n - 1) = 0 :=
            qbinom_eq_zero_of_lt_zero (2 * M) (by omega)
          simp [hzero]
      rw [hshrink]
      refine Finset.sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro n' hn'
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn'
        refine ⟨n' + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]; omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hsign : signInt (n - 1) = -signInt n := signInt_sub_one n
        have harg : (M : ℤ) + n - 1 = (M : ℤ) + (n - 1) := by ring
        have hexp :
            (E D sh n).toNat + 2 * D * ((M : ℤ) + 1 - n).toNat =
              (2 * D * (M + 1) - β) + (E D sh (n - 1)).toNat := by
          have hnn1 : 0 ≤ E D sh n := hEnn n
          have hnn2 : 0 ≤ E D sh (n - 1) := hEnn (n - 1)
          have hnn3 : 0 ≤ (M : ℤ) + 1 - n := by omega
          have hnn4 : β ≤ 2 * D * (M + 1) := by nlinarith
          have hz :
              E D sh n + 2 * (D : ℤ) * ((M : ℤ) + 1 - n) =
                (2 * (D : ℤ) * ((M : ℤ) + 1) - (β : ℤ)) + E D sh (n - 1) := by
            unfold E
            have hDb : (D : ℤ) - sh = β := by omega
            nlinarith
          zify [hnn4]
          rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnn3]
          linarith
        rw [hexp, harg, pow_add, hsign]
        ring
    rw [hsum1, hsum2, hsum3]
    have hpow :
        Polynomial.X ^ (2 * D * (M + 1) - α) * (Polynomial.X ^ (2 * D * (M + 1) - β) : Polynomial ℤ) =
          Polynomial.X ^ (2 * D * (2 * M + 1)) := by
      rw [← pow_add]
      congr 1
      have hαle : α ≤ 2 * D * (M + 1) := by nlinarith
      have hβle : β ≤ 2 * D * (M + 1) := by nlinarith
      zify [hαle, hβle]
      linarith
    calc
      (1 - Polynomial.X ^ (2 * D * (M + 1) - α)) * (1 - Polynomial.X ^ (2 * D * (M + 1) - β)) *
          ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
            signInt n * Polynomial.X ^ (E D sh n).toNat *
              (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D))
        = (1 + Polynomial.X ^ (2 * D * (M + 1) - α) * Polynomial.X ^ (2 * D * (M + 1) - β) -
            Polynomial.X ^ (2 * D * (M + 1) - α) - Polynomial.X ^ (2 * D * (M + 1) - β)) *
          ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
            signInt n * Polynomial.X ^ (E D sh n).toNat *
              (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) := by ring
      _ = (1 + Polynomial.X ^ (2 * D * (2 * M + 1)) -
            Polynomial.X ^ (2 * D * (M + 1) - α) - Polynomial.X ^ (2 * D * (M + 1) - β)) *
          ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
            signInt n * Polynomial.X ^ (E D sh n).toNat *
              (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) := by rw [hpow]
      _ = _ := by ring

private lemma factors_add (N : ℕ) (e₁ e₂ : ℕ → ℕ) :
    factors N (fun d => e₁ d + e₂ d) = factors N e₁ * factors N e₂ := by
  unfold factors
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => pow_add _ _ _

private lemma factors_ite (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    factors N (fun d => if P d then 1 else 0) =
      ∏ d ∈ (Finset.Icc 1 N).filter P, (1 - Polynomial.X ^ d) := by
  unfold factors
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun d _ => by by_cases h : P d <;> simp [h]

private lemma prod_shift_modEq {N₀ M P r : ℕ}
    (hP : 0 < P) (hr1 : 1 ≤ r) (hr2 : r < P) (hM : N₀ + 1 ≤ M) :
    polyModEq N₀
      (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (P * m - (P - r))))
      (∏ d ∈ (Finset.Icc 1 N₀).filter (fun d => d % P = r), (1 - Polynomial.X ^ d)) := by
  have hsplit :
      ∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (P * m - (P - r)) : Polynomial ℤ) =
        (∏ m ∈ (Finset.Icc 1 M).filter (fun m => P * m - (P - r) ≤ N₀),
          (1 - Polynomial.X ^ (P * m - (P - r)))) *
        (∏ m ∈ (Finset.Icc 1 M).filter (fun m => ¬(P * m - (P - r) ≤ N₀)),
          (1 - Polynomial.X ^ (P * m - (P - r)))) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have htail :
      polyModEq N₀
        (∏ m ∈ (Finset.Icc 1 M).filter (fun m => ¬(P * m - (P - r) ≤ N₀)),
          (1 - Polynomial.X ^ (P * m - (P - r)))) 1 := by
    refine polyModEq_prod_one_sub_X_pow_one _ _ fun m hm => ?_
    have := (Finset.mem_filter.mp hm).2
    omega
  have hhead :
      ∏ m ∈ (Finset.Icc 1 M).filter (fun m => P * m - (P - r) ≤ N₀),
        (1 - Polynomial.X ^ (P * m - (P - r)) : Polynomial ℤ) =
      ∏ d ∈ (Finset.Icc 1 N₀).filter (fun d => d % P = r), (1 - Polynomial.X ^ d) := by
    refine Finset.prod_nbij (fun m => P * m - (P - r)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hpm : P * m = P * (m - 1) + P := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.mul_succ]
      have hge : P * m - (P - r) = P * (m - 1) + r := by omega
      refine ⟨⟨by omega, hm.2⟩, ?_⟩
      rw [hge, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      dsimp only at hab
      have ha1 : P ≤ P * a := by nlinarith
      have hb1 : P ≤ P * b := by nlinarith
      have hmul : P * a = P * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hP hmul
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd
      have hre : P * (d / P + 1) - (P - r) = d := by
        have hdm := Nat.div_add_mod d P
        rw [hd.2] at hdm
        have hms : P * (d / P + 1) = P * (d / P) + P := Nat.mul_succ P (d / P)
        omega
      refine ⟨d / P + 1, ?_, by dsimp only; exact hre⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hdiv : d / P ≤ N₀ := (Nat.div_le_self d P).trans hd.1.2
      exact ⟨⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hdiv (by omega))⟩, by rw [hre]; exact hd.1.2⟩
    · intro m _; rfl
  have hm := polyModEq_mul (polyModEq_refl N₀
    (∏ m ∈ (Finset.Icc 1 M).filter (fun m => P * m - (P - r) ≤ N₀),
      (1 - Polynomial.X ^ (P * m - (P - r))))) htail
  rw [mul_one] at hm
  exact polyModEq_trans hm (by rw [hhead]; exact polyModEq_refl N₀ _)

private lemma prod_dvd_modEq {N₀ P : ℕ} (hP : 0 < P) :
    polyModEq N₀
      (∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * m)))
      (∏ d ∈ (Finset.Icc 1 N₀).filter (fun d => P ∣ d), (1 - Polynomial.X ^ d)) := by
  have hsplit :
      ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (P * m) : Polynomial ℤ) =
        (∏ m ∈ (Finset.Icc 1 N₀).filter (fun m => P * m ≤ N₀), (1 - Polynomial.X ^ (P * m))) *
        (∏ m ∈ (Finset.Icc 1 N₀).filter (fun m => ¬(P * m ≤ N₀)), (1 - Polynomial.X ^ (P * m))) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have htail :
      polyModEq N₀
        (∏ m ∈ (Finset.Icc 1 N₀).filter (fun m => ¬(P * m ≤ N₀)), (1 - Polynomial.X ^ (P * m))) 1 := by
    refine polyModEq_prod_one_sub_X_pow_one _ _ fun m hm => ?_
    have := (Finset.mem_filter.mp hm).2
    omega
  have hhead :
      ∏ m ∈ (Finset.Icc 1 N₀).filter (fun m => P * m ≤ N₀), (1 - Polynomial.X ^ (P * m) : Polynomial ℤ) =
      ∏ d ∈ (Finset.Icc 1 N₀).filter (fun d => P ∣ d), (1 - Polynomial.X ^ d) := by
    refine Finset.prod_nbij (fun m => P * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by nlinarith, hm.2⟩, dvd_mul_right P m⟩
    · intro a _ b _ hab; dsimp only at hab; nlinarith
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨m, rfl⟩ := hd.2
      refine ⟨m, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, hd.1.2⟩
    · intro m _; rfl
  have hm := polyModEq_mul (polyModEq_refl N₀
    (∏ m ∈ (Finset.Icc 1 N₀).filter (fun m => P * m ≤ N₀), (1 - Polynomial.X ^ (P * m)))) htail
  rw [mul_one] at hm
  exact polyModEq_trans hm (by rw [hhead]; exact polyModEq_refl N₀ _)

private lemma jtp_modEq {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hadd : (α : ℤ) + β = 2 * D) (hsub : (α : ℤ) - β = 2 * sh) (N₀ : ℕ) :
    polyModEq N₀
      (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, signInt n * Polynomial.X ^ (E D sh n).toNat)
      (factors N₀ (fun d =>
        (if 2 * D ∣ d then 1 else 0) + (if d % (2 * D) = β then 1 else 0) +
          (if d % (2 * D) = α then 1 else 0))) := by
  have hsh1 : -((D : ℤ) - 1) ≤ sh := by omega
  have hsh2 : sh ≤ (D : ℤ) - 1 := by omega
  set M : ℕ := 2 * N₀ + 1
  have hfin := jtp_finite hD hα hβ hadd hsub M
  have hprod_eq :
      jtpSum D sh M * (∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m))) =
        (∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m))) *
        (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - α))) *
        (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - β))) := by
    rw [← hfin]; ring
  -- LHS is congruent to theta sum
  have hlhs_mod :
      polyModEq N₀
        (jtpSum D sh M * ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m)))
        (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, signInt n * Polynomial.X ^ (E D sh n).toNat) := by
    unfold jtpSum
    rw [Finset.sum_mul]
    have hsplit :
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
          signInt n * Polynomial.X ^ (E D sh n).toNat *
            (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) *
            ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m)) =
        (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
          signInt n * Polynomial.X ^ (E D sh n).toNat *
            ((qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) *
              ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m)))) +
        (∑ n ∈ Finset.Icc (-(M : ℤ)) M \ Finset.Icc (-(N₀ : ℤ)) N₀,
          Polynomial.X ^ (E D sh n).toNat *
            (signInt n * (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) *
              ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m)))) := by
      have hsubIcc : Finset.Icc (-(N₀ : ℤ)) N₀ ⊆ Finset.Icc (-(M : ℤ)) M := by
        intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      rw [← Finset.sum_sdiff hsubIcc, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => by ring
      · refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    have hcore :
        polyModEq N₀
          (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            signInt n * Polynomial.X ^ (E D sh n).toNat *
              ((qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) *
                ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m))))
          (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, signInt n * Polynomial.X ^ (E D sh n).toNat) := by
      refine polyModEq_sum _ _ _ fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hqb := qbinom_comp_mul_prod_modEq (N₀ := N₀) (M := M) (P := 2 * D) (c := n)
        (by omega) (by omega) (by omega)
      have := polyModEq_mul (polyModEq_refl N₀ (signInt n * Polynomial.X ^ (E D sh n).toNat)) hqb
      simpa [mul_one] using this
    have htail :
        polyModEq N₀
          (∑ n ∈ Finset.Icc (-(M : ℤ)) M \ Finset.Icc (-(N₀ : ℤ)) N₀,
            Polynomial.X ^ (E D sh n).toNat *
              (signInt n * (qbinom (2 * M) ((M : ℤ) + n)).comp (Polynomial.X ^ (2 * D)) *
                ∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m)))) 0 := by
      have h0 : (0 : Polynomial ℤ) =
          ∑ _n ∈ Finset.Icc (-(M : ℤ)) M \ Finset.Icc (-(N₀ : ℤ)) N₀, (0 : Polynomial ℤ) := by
        simp
      rw [h0]
      refine polyModEq_sum _ _ _ fun n hn => ?_
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
      have hsq : n ^ 2 ≤ E D sh n := E_ge_sq hD hsh1 hsh2 n
      have hgt : N₀ < (E D sh n).toNat := by
        have hnn : 0 ≤ E D sh n := E_nonneg hD hsh1 hsh2 n
        have hbig : (N₀ : ℤ) + 1 ≤ n ∨ n ≤ -((N₀ : ℤ) + 1) := by omega
        zify; rw [Int.toNat_of_nonneg hnn]
        rcases hbig with hbig | hbig <;> nlinarith
      exact polyModEq_X_pow_mul_zero _ hgt
    have := polyModEq_add hcore htail
    simpa [add_zero] using this
  -- RHS is congruent to factors
  have hrhs_mod :
      polyModEq N₀
        ((∏ m ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ (2 * D * m))) *
          (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - α))) *
          (∏ m ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (2 * D * m - β))))
        (factors N₀ (fun d =>
          (if 2 * D ∣ d then 1 else 0) + (if d % (2 * D) = β then 1 else 0) +
            (if d % (2 * D) = α then 1 else 0))) := by
    rw [factors_add, factors_add, factors_ite, factors_ite, factors_ite]
    have h1 := prod_dvd_modEq (N₀ := N₀) (P := 2 * D) (by omega)
    have h2 := prod_shift_modEq (N₀ := N₀) (M := M) (P := 2 * D) (r := β)
      (by omega) hβ (by omega) (by omega)
    have h3 := prod_shift_modEq (N₀ := N₀) (M := M) (P := 2 * D) (r := α)
      (by omega) hα (by omega) (by omega)
    have hαeq : 2 * D - β = α := by omega
    have hβeq : 2 * D - α = β := by omega
    rw [hαeq] at h2
    rw [hβeq] at h3
    exact polyModEq_mul (polyModEq_mul h1 h2) h3
  refine polyModEq_trans (polyModEq_symm hlhs_mod) ?_
  rw [hprod_eq]
  exact hrhs_mod

/-! ### Section 4: Frobenius chains G(M, N) and strip identity G(M, N) = R(M, N) -/

private def isChain (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

private def isFrob (lo hi : ℤ) (M N : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ F, p.1 < N ∧ p.2 < M ∧ lo ≤ (p.1 : ℤ) - p.2 ∧ (p.1 : ℤ) - p.2 ≤ hi) ∧ isChain F

private def frobWeight (F : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ F, (p.1 + p.2 + 1)

private noncomputable def frobSet (lo hi : ℤ) (M N : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Finset.range N ×ˢ Finset.range M).powerset).filter (isFrob lo hi M N)

private lemma mem_frobSet {lo hi : ℤ} {M N : ℕ} {F : Finset (ℕ × ℕ)} :
    F ∈ frobSet lo hi M N ↔ isFrob lo hi M N F := by
  classical
  simp only [frobSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun p hp => ?_, h⟩
    have := h.1 p hp
    exact ⟨this.1, this.2.1⟩

private noncomputable def G (lo hi : ℤ) (M N : ℕ) : Polynomial ℤ :=
  ∑ F ∈ frobSet lo hi M N, Polynomial.X ^ (frobWeight F)

private lemma G_zero_left (lo hi : ℤ) (N : ℕ) : G lo hi 0 N = 1 := by
  have hset : frobSet lo hi 0 N = {∅} := by
    ext F
    rw [mem_frobSet, Finset.mem_singleton]
    constructor
    · intro h
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      have := (h.1 p hp).2.1
      omega
    · rintro rfl
      exact ⟨fun _ hp => False.elim (Finset.notMem_empty _ hp),
        fun _ hp => False.elim (Finset.notMem_empty _ hp)⟩
  simp [G, hset, frobWeight]

private lemma G_zero_right (lo hi : ℤ) (M : ℕ) : G lo hi M 0 = 1 := by
  have hset : frobSet lo hi M 0 = {∅} := by
    ext F
    rw [mem_frobSet, Finset.mem_singleton]
    constructor
    · intro h
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      have := (h.1 p hp).1
      omega
    · rintro rfl
      exact ⟨fun _ hp => False.elim (Finset.notMem_empty _ hp),
        fun _ hp => False.elim (Finset.notMem_empty _ hp)⟩
  simp [G, hset, frobWeight]

private lemma G_upper_wall {lo hi : ℤ} {M N : ℕ}
    (hwall : (N : ℤ) - M = hi) : G lo hi M (N + 1) = G lo hi M N := by
  unfold G
  congr 1
  ext F
  simp only [mem_frobSet, isFrob]
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨fun p hp => ?_, hc⟩
    have hp' := hb p hp
    have hlt : p.1 < N := by omega
    exact ⟨hlt, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
  · rintro ⟨hb, hc⟩
    refine ⟨fun p hp => ?_, hc⟩
    have hp' := hb p hp
    exact ⟨by omega, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩

private lemma G_lower_wall {lo hi : ℤ} {M N : ℕ}
    (hwall : (N : ℤ) - M = lo) : G lo hi (M + 1) N = G lo hi M N := by
  unfold G
  congr 1
  ext F
  simp only [mem_frobSet, isFrob]
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨fun p hp => ?_, hc⟩
    have hp' := hb p hp
    have hlt : p.2 < M := by omega
    exact ⟨hp'.1, hlt, hp'.2.2.1, hp'.2.2.2⟩
  · rintro ⟨hb, hc⟩
    refine ⟨fun p hp => ?_, hc⟩
    have hp' := hb p hp
    exact ⟨hp'.1, by omega, hp'.2.2.1, hp'.2.2.2⟩

private lemma G_interior {lo hi : ℤ} {M N : ℕ}
    (hlo : lo ≤ (N : ℤ) - M) (hhi : (N : ℤ) - M ≤ hi) :
    G lo hi (M + 1) (N + 1) =
      G lo hi (M + 1) N + G lo hi M (N + 1) -
        (1 - Polynomial.X ^ (M + N + 1)) * G lo hi M N := by
  classical
  set S_all := frobSet lo hi (M + 1) (N + 1)
  set S_A := frobSet lo hi (M + 1) N
  set S_B := frobSet lo hi M (N + 1)
  set S_AB := frobSet lo hi M N
  set S_top := S_AB.image (insert (N, M))
  have hAB_sub_B : S_AB ⊆ S_B := by
    intro F hF
    rw [mem_frobSet] at hF ⊢
    exact ⟨fun p hp => ⟨by have := (hF.1 p hp).1; omega, (hF.1 p hp).2.1,
      (hF.1 p hp).2.2.1, (hF.1 p hp).2.2.2⟩, hF.2⟩
  have hpart : S_all = S_A ∪ (S_B \ S_AB) ∪ S_top := by
    ext F
    simp only [Finset.mem_union, Finset.mem_sdiff, S_all, S_A, S_B, S_AB, S_top, Finset.mem_image,
      mem_frobSet]
    constructor
    · intro hF
      by_cases hA : ∀ p ∈ F, p.1 < N
      · left; left
        exact ⟨fun p hp => ⟨hA p hp, (hF.1 p hp).2.1, (hF.1 p hp).2.2.1, (hF.1 p hp).2.2.2⟩, hF.2⟩
      · push Not at hA
        obtain ⟨p₀, hp₀F, hp₀ge⟩ := hA
        have hp₀1 : p₀.1 = N := by have := (hF.1 p₀ hp₀F).1; omega
        by_cases hB : ∀ q ∈ F, q.2 < M
        · left; right
          refine ⟨⟨fun p hp => ⟨(hF.1 p hp).1, hB p hp, (hF.1 p hp).2.2.1, (hF.1 p hp).2.2.2⟩, hF.2⟩, ?_⟩
          intro hIn
          have := (hIn.1 p₀ hp₀F).1
          omega
        · right
          push Not at hB
          obtain ⟨q₀, hq₀F, hq₀ge⟩ := hB
          have hq₀2 : q₀.2 = M := by have := (hF.1 q₀ hq₀F).2.1; omega
          have hpq : p₀ = q₀ := by
            by_contra hne
            rcases hF.2 p₀ hp₀F q₀ hq₀F hne with ⟨h1, _⟩ | ⟨_, h2⟩
            · have := (hF.1 q₀ hq₀F).1; omega
            · have := (hF.1 p₀ hp₀F).2.1; omega
          have hNM : (N, M) ∈ F := by
            have : p₀ = (N, M) := Prod.ext hp₀1 (by rw [hpq, hq₀2])
            rwa [← this]
          refine ⟨F.erase (N, M), ?_, Finset.insert_erase hNM⟩
          refine ⟨fun p hp => ?_, fun p hp q hq hne => hF.2 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hne⟩
          have hpne : p ≠ (N, M) := (Finset.mem_erase.mp hp).1
          have hpF : p ∈ F := (Finset.mem_erase.mp hp).2
          have hpbd := hF.1 p hpF
          rcases hF.2 p hpF (N, M) hNM hpne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2, hpbd.2.2.1, hpbd.2.2.2⟩
          · omega
    · rintro ((h | ⟨h, _⟩) | ⟨F', hF', rfl⟩)
      · exact ⟨fun p hp => ⟨by have := (h.1 p hp).1; omega, (h.1 p hp).2.1,
          (h.1 p hp).2.2.1, (h.1 p hp).2.2.2⟩, h.2⟩
      · exact ⟨fun p hp => ⟨(h.1 p hp).1, by have := (h.1 p hp).2.1; omega,
          (h.1 p hp).2.2.1, (h.1 p hp).2.2.2⟩, h.2⟩
      · refine ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨by omega, by omega, hlo, hhi⟩
          · have hbd := hF'.1 p hp'
            exact ⟨by omega, by omega, hbd.2.2.1, hbd.2.2.2⟩
        · rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact False.elim (hne rfl)
          · right; have hbd := hF'.1 q hq'; exact ⟨hbd.1, hbd.2.1⟩
          · left; have hbd := hF'.1 p hp'; exact ⟨hbd.1, hbd.2.1⟩
          · exact hF'.2 p hp' q hq' hne
  have hdisj1 : Disjoint S_A (S_B \ S_AB) := by
    rw [Finset.disjoint_left]
    intro F hFA hFB
    rw [Finset.mem_sdiff] at hFB
    apply hFB.2
    rw [mem_frobSet] at hFA hFB ⊢
    exact ⟨fun p hp => ⟨(hFA.1 p hp).1, (hFB.1.1 p hp).2.1,
      (hFA.1 p hp).2.2.1, (hFA.1 p hp).2.2.2⟩, hFA.2⟩
  have hdisj2 : Disjoint (S_A ∪ (S_B \ S_AB)) S_top := by
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    rw [Finset.mem_image] at hF2
    obtain ⟨F', _, rfl⟩ := hF2
    have hmem : (N, M) ∈ insert (N, M) F' := Finset.mem_insert_self _ _
    rcases Finset.mem_union.mp hF1 with hFA | hFB
    · rw [mem_frobSet] at hFA
      have := (hFA.1 (N, M) hmem).1
      omega
    · rw [Finset.mem_sdiff] at hFB
      rw [mem_frobSet] at hFB
      have := (hFB.1.1 (N, M) hmem).2.1
      omega
  have hsum_top :
      ∑ F ∈ S_top, (Polynomial.X ^ (frobWeight F) : Polynomial ℤ) =
        Polynomial.X ^ (M + N + 1) * G lo hi M N := by
    unfold G
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun F' => insert (N, M) F') ?_ ?_ ?_ ?_
    · intro F' hF'; exact Finset.mem_image_of_mem _ hF'
    · intro F₁ hF₁ F₂ hF₂ heq
      rw [Finset.mem_coe, mem_frobSet] at hF₁ hF₂
      dsimp only at heq
      have hn1 : (N, M) ∉ F₁ := fun hm => by have := (hF₁.1 (N, M) hm).1; omega
      have hn2 : (N, M) ∉ F₂ := fun hm => by have := (hF₂.1 (N, M) hm).1; omega
      have := congrArg (fun S => S.erase (N, M)) heq
      rwa [Finset.erase_insert hn1, Finset.erase_insert hn2] at this
    · intro F hF
      rw [Finset.mem_coe, Finset.mem_image] at hF
      obtain ⟨F', hF', rfl⟩ := hF
      exact ⟨F', Finset.mem_coe.mpr hF', rfl⟩
    · intro F' hF'
      rw [mem_frobSet] at hF'
      have hn : (N, M) ∉ F' := fun hm => by have := (hF'.1 (N, M) hm).1; omega
      unfold frobWeight
      rw [Finset.sum_insert hn, ← pow_add]
      congr 1
      simp only
      omega
  have hsum_sdiff :
      ∑ F ∈ S_B \ S_AB, (Polynomial.X ^ (frobWeight F) : Polynomial ℤ) =
        G lo hi M (N + 1) - G lo hi M N := by
    have := Finset.sum_sdiff hAB_sub_B (f := fun F => (Polynomial.X ^ (frobWeight F) : Polynomial ℤ))
    unfold G
    linear_combination this
  have hG_eq : G lo hi (M + 1) (N + 1) =
      ∑ F ∈ S_A, (Polynomial.X ^ (frobWeight F) : Polynomial ℤ) +
      ∑ F ∈ S_B \ S_AB, (Polynomial.X ^ (frobWeight F) : Polynomial ℤ) +
      ∑ F ∈ S_top, (Polynomial.X ^ (frobWeight F) : Polynomial ℤ) := by
    change ∑ F ∈ S_all, _ = _
    rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  rw [hG_eq, hsum_sdiff, hsum_top]
  change G lo hi (M + 1) N + (G lo hi M (N + 1) - G lo hi M N) +
    Polynomial.X ^ (M + N + 1) * G lo hi M N = _
  ring

private noncomputable def Rwin (D : ℕ) (sh : ℤ) (α : ℕ) (M N : ℕ) (K : ℤ) : Polynomial ℤ :=
  (∑ m ∈ Finset.Icc (-K) K,
    Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + N) ((M : ℤ) - m * (2 * D))) -
  (∑ m ∈ Finset.Icc (-K) K,
    Polynomial.X ^ (E D sh (2 * m + 1)).toNat * qbinom (M + N) ((M : ℤ) + m * (2 * D) + α))

private noncomputable def R (D : ℕ) (sh : ℤ) (α : ℕ) (M N : ℕ) : Polynomial ℤ :=
  Rwin D sh α M N ((M : ℤ) + N + α + 2)

private lemma Rwin_eq_R {D α : ℕ} {sh : ℤ} (hD : 1 ≤ D) {M N : ℕ} {K : ℤ}
    (hK : (M : ℤ) + N + α + 1 ≤ K) :
    Rwin D sh α M N K = R D sh α M N := by
  have hDZ : (1 : ℤ) ≤ D := by omega
  have heq : ∀ L : ℤ, (M : ℤ) + N + α + 1 ≤ L →
      Rwin D sh α M N L = Rwin D sh α M N ((M : ℤ) + N + α + 1) := by
    intro L hL
    unfold Rwin
    congr 1
    · symm
      refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · simp only [Finset.mem_Icc] at hm hnot
        have hzero : qbinom (M + N) ((M : ℤ) - m * (2 * D)) = 0 := by
          by_cases hmpos : (M : ℤ) + N + α + 1 < m
          · exact qbinom_eq_zero_of_lt_zero (M + N) (by nlinarith)
          · have hmneg : m < -((M : ℤ) + N + α + 1) := by omega
            exact qbinom_eq_zero_of_gt (M + N) (by push_cast; nlinarith)
        rw [hzero, mul_zero]
    · symm
      refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · simp only [Finset.mem_Icc] at hm hnot
        have hzero : qbinom (M + N) ((M : ℤ) + m * (2 * D) + α) = 0 := by
          by_cases hmpos : (M : ℤ) + N + α + 1 < m
          · exact qbinom_eq_zero_of_gt (M + N) (by push_cast; nlinarith)
          · have hmneg : m < -((M : ℤ) + N + α + 1) := by omega
            exact qbinom_eq_zero_of_lt_zero (M + N) (by nlinarith)
        rw [hzero, mul_zero]
  exact (heq K hK).trans (heq _ (by omega)).symm

private lemma R_zero_left {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hadd : (α : ℤ) + β = 2 * D)
    {N : ℕ} (hN : N ≤ α - 1) : R D sh α 0 N = 1 := by
  have hDZ : (2 : ℤ) ≤ D := by omega
  have hNZ : (N : ℤ) ≤ (α : ℤ) - 1 := by omega
  unfold R Rwin
  simp only [Nat.cast_zero, zero_add]
  have h1 :
      ∑ m ∈ Finset.Icc (-((N : ℤ) + α + 2)) ((N : ℤ) + α + 2),
        Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom N (0 - m * (2 * D)) = 1 := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [E, qbinom_zero]
    · intro m _ hm0
      have hzero : qbinom N (0 - m * (2 * D)) = 0 := by
        rcases lt_or_gt_of_ne hm0 with hlt | hgt
        · exact qbinom_eq_zero_of_gt N (by nlinarith)
        · exact qbinom_eq_zero_of_lt_zero N (by nlinarith)
      rw [hzero, mul_zero]
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_Icc]; omega
  have h2 :
      ∑ m ∈ Finset.Icc (-((N : ℤ) + α + 2)) ((N : ℤ) + α + 2),
        Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
          qbinom N (m * (2 * D) + α) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have hzero : qbinom N (m * (2 * D) + α) = 0 := by
      by_cases hm : 0 ≤ m
      · exact qbinom_eq_zero_of_gt N (by nlinarith)
      · exact qbinom_eq_zero_of_lt_zero N (by nlinarith)
    rw [hzero, mul_zero]
  rw [h1, h2, sub_zero]

private lemma R_zero_right {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hadd : (α : ℤ) + β = 2 * D)
    {M : ℕ} (hM : M ≤ β - 1) : R D sh α M 0 = 1 := by
  have hDZ : (2 : ℤ) ≤ D := by omega
  have hMZ : (M : ℤ) ≤ (β : ℤ) - 1 := by omega
  unfold R Rwin
  simp only [Nat.cast_zero, add_zero]
  have h1 :
      ∑ m ∈ Finset.Icc (-((M : ℤ) + α + 2)) ((M : ℤ) + α + 2),
        Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom M ((M : ℤ) - m * (2 * D)) = 1 := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [E, qbinom_self]
    · intro m _ hm0
      have hzero : qbinom M ((M : ℤ) - m * (2 * D)) = 0 := by
        rcases lt_or_gt_of_ne hm0 with hlt | hgt
        · exact qbinom_eq_zero_of_gt M (by nlinarith)
        · exact qbinom_eq_zero_of_lt_zero M (by nlinarith)
      rw [hzero, mul_zero]
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_Icc]; omega
  have h2 :
      ∑ m ∈ Finset.Icc (-((M : ℤ) + α + 2)) ((M : ℤ) + α + 2),
        Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
          qbinom M ((M : ℤ) + m * (2 * D) + α) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have hzero : qbinom M ((M : ℤ) + m * (2 * D) + α) = 0 := by
      by_cases hm : 0 ≤ m
      · exact qbinom_eq_zero_of_gt M (by nlinarith)
      · exact qbinom_eq_zero_of_lt_zero M (by nlinarith)
    rw [hzero, mul_zero]
  rw [h1, h2, sub_zero]

private lemma R_upper_wall {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hadd : (α : ℤ) + β = 2 * D) (hsub : (α : ℤ) - β = 2 * sh)
    {M N : ℕ} (hwall : (N : ℤ) - M = (α : ℤ) - 2) :
    R D sh α M (N + 1) = R D sh α M N := by
  have hsh1 : -((D : ℤ) - 1) ≤ sh := by omega
  have hsh2 : sh ≤ (D : ℤ) - 1 := by omega
  set K : ℤ := (M : ℤ) + (N + 1 : ℕ) + α + 2
  rw [← Rwin_eq_R (by omega) (K := K) (by omega),
    ← Rwin_eq_R (by omega) (K := K) (by omega)]
  unfold Rwin
  rw [sub_eq_sub_iff_sub_eq_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_sub, ← mul_sub]
  have hMN : M + (N + 1) = (M + N) + 1 := by omega
  rw [hMN, qbinom_pascal_one, qbinom_pascal_one]
  have hsymm :
      qbinom (M + N) ((M : ℤ) - m * (2 * D) - 1) =
        qbinom (M + N) ((M : ℤ) + m * (2 * D) + α - 1) := by
    rw [qbinom_symm (M + N)]
    congr 1; omega
  rw [hsymm]
  rw [← mul_assoc (Polynomial.X ^ (E D sh (2 * m)).toNat),
    ← mul_assoc (Polynomial.X ^ (E D sh (2 * m + 1)).toNat),
    ← pow_add, ← pow_add]
  by_cases hnz : 0 ≤ (M : ℤ) + m * (2 * D) + α - 1 ∧ (M : ℤ) + m * (2 * D) + α - 1 ≤ M + N
  · congr 2
    have hnn1 : 0 ≤ E D sh (2 * m) := E_nonneg hD hsh1 hsh2 (2 * m)
    have hnn2 : 0 ≤ E D sh (2 * m + 1) := E_nonneg hD hsh1 hsh2 (2 * m + 1)
    have hnn3 : 0 ≤ ((M : ℤ) + N + 1) - ((M : ℤ) - m * (2 * D)) := by omega
    have hnn4 : 0 ≤ ((M : ℤ) + N + 1) - ((M : ℤ) + m * (2 * D) + α) := by omega
    have hz :
        E D sh (2 * m) + (((M : ℤ) + N + 1) - ((M : ℤ) - m * (2 * D))) =
          E D sh (2 * m + 1) + (((M : ℤ) + N + 1) - ((M : ℤ) + m * (2 * D) + α)) := by
      unfold E
      have hDa : (D : ℤ) + sh = α := by omega
      nlinarith
    zify
    rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2,
      Int.toNat_of_nonneg hnn3, Int.toNat_of_nonneg hnn4]
    exact hz
  · have hzero : qbinom (M + N) ((M : ℤ) + m * (2 * D) + α - 1) = 0 := by
      by_cases hlt : (M : ℤ) + m * (2 * D) + α - 1 < 0
      · exact qbinom_eq_zero_of_lt_zero (M + N) hlt
      · exact qbinom_eq_zero_of_gt (M + N) (by push_cast; omega)
    rw [hzero, mul_zero, mul_zero]

private lemma R_lower_wall {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hadd : (α : ℤ) + β = 2 * D) (hsub : (α : ℤ) - β = 2 * sh)
    {M N : ℕ} (hwall : (N : ℤ) - M = 2 - (β : ℤ)) :
    R D sh α (M + 1) N = R D sh α M N := by
  have hDZ : (2 : ℤ) ≤ D := by omega
  have hsh1 : -((D : ℤ) - 1) ≤ sh := by omega
  have hsh2 : sh ≤ (D : ℤ) - 1 := by omega
  set K : ℤ := ((M + 1 : ℕ) : ℤ) + N + α + 3
  rw [← Rwin_eq_R (by omega) (K := K) (by omega),
    ← Rwin_eq_R (by omega) (K := K) (by omega)]
  unfold Rwin
  rw [sub_eq_sub_iff_sub_eq_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hstepL : ∀ m : ℤ,
      Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + 1 + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D)) -
      Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + N) ((M : ℤ) - m * (2 * D)) =
      Polynomial.X ^ ((E D sh (2 * m)).toNat + (((M + 1 : ℕ) : ℤ) - m * (2 * D)).toNat) *
        qbinom (M + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D)) := by
    intro m
    rw [← mul_sub]
    have h1 : M + 1 + N = (M + N) + 1 := by omega
    have h2 : ((M : ℤ) - m * (2 * D)) = (((M + 1 : ℕ) : ℤ) - m * (2 * D)) - 1 := by push_cast; ring
    rw [h1, h2, qbinom_pascal_two, ← mul_assoc, ← pow_add]
  have hstepR : ∀ m : ℤ,
      Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
        qbinom (M + 1 + N) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α) -
      Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
        qbinom (M + N) ((M : ℤ) + m * (2 * D) + α) =
      Polynomial.X ^ ((E D sh (2 * m + 1)).toNat + (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α).toNat) *
        qbinom (M + N) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α) := by
    intro m
    rw [← mul_sub]
    have h1 : M + 1 + N = (M + N) + 1 := by omega
    have h2 : ((M : ℤ) + m * (2 * D) + α) = (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α) - 1 := by
      push_cast; ring
    rw [h1, h2, qbinom_pascal_two, ← mul_assoc, ← pow_add]
  simp only [hstepL, hstepR]
  have htrimL :
      ∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ ((E D sh (2 * m)).toNat + (((M + 1 : ℕ) : ℤ) - m * (2 * D)).toNat) *
          qbinom (M + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D)) =
      ∑ m ∈ Finset.Icc (1 - K) K,
        Polynomial.X ^ ((E D sh (2 * m)).toNat + (((M + 1 : ℕ) : ℤ) - m * (2 * D)).toNat) *
          qbinom (M + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D)) := by
    symm
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hm hnot
      have hm_eq : m = -K := by omega
      subst hm_eq
      rw [qbinom_eq_zero_of_gt (M + N) (by push_cast [K]; nlinarith), mul_zero]
  have htrimR :
      ∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ ((E D sh (2 * m + 1)).toNat + (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α).toNat) *
          qbinom (M + N) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α) =
      ∑ m ∈ Finset.Icc (-K) (K - 1),
        Polynomial.X ^ ((E D sh (2 * m + 1)).toNat + (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α).toNat) *
          qbinom (M + N) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α) := by
    symm
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hm hnot
      have hm_eq : m = K := by omega
      subst hm_eq
      rw [qbinom_eq_zero_of_gt (M + N) (by push_cast [K]; nlinarith), mul_zero]
  rw [htrimL, htrimR]
  refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro m' hm'
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm'
    refine ⟨m' + 1, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]; omega
  · intro m _
    have hsymm :
        qbinom (M + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D)) =
          qbinom (M + N) (((M + 1 : ℕ) : ℤ) + (m - 1) * (2 * D) + α) := by
      rw [qbinom_symm (M + N)]
      congr 1; push_cast; linarith
    rw [hsymm]
    by_cases hnz : 0 ≤ ((M + 1 : ℕ) : ℤ) + (m - 1) * (2 * D) + α ∧
        ((M + 1 : ℕ) : ℤ) + (m - 1) * (2 * D) + α ≤ M + N
    · congr 2
      have hnn1 : 0 ≤ E D sh (2 * m) := E_nonneg hD hsh1 hsh2 (2 * m)
      have hnn2 : 0 ≤ E D sh (2 * (m - 1) + 1) := E_nonneg hD hsh1 hsh2 (2 * (m - 1) + 1)
      have hnn3 : 0 ≤ (M : ℤ) + 1 - m * (2 * D) := by push_cast at hnz; linarith
      have hnn4 : 0 ≤ (M : ℤ) + 1 + (m - 1) * (2 * D) + α := by push_cast at hnz; linarith
      have hz :
          E D sh (2 * m) + ((M : ℤ) + 1 - m * (2 * D)) =
            E D sh (2 * (m - 1) + 1) + ((M : ℤ) + 1 + (m - 1) * (2 * D) + α) := by
        unfold E
        have hDb : (D : ℤ) - sh = β := by omega
        nlinarith
      zify
      rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2,
        Int.toNat_of_nonneg hnn3, Int.toNat_of_nonneg hnn4]
      exact hz
    · have hzero : qbinom (M + N) (((M + 1 : ℕ) : ℤ) + (m - 1) * (2 * D) + α) = 0 := by
        by_cases hlt : ((M + 1 : ℕ) : ℤ) + (m - 1) * (2 * D) + α < 0
        · exact qbinom_eq_zero_of_lt_zero (M + N) hlt
        · exact qbinom_eq_zero_of_gt (M + N) (by push_cast; omega)
      rw [hzero, mul_zero, mul_zero]

private lemma R_interior {D α : ℕ} {sh : ℤ} (hD : 1 ≤ D) (M N : ℕ) :
    R D sh α (M + 1) (N + 1) =
      R D sh α (M + 1) N + R D sh α M (N + 1) -
        (1 - Polynomial.X ^ (M + N + 1)) * R D sh α M N := by
  set K : ℤ := ((M + 1 : ℕ) : ℤ) + (N + 1 : ℕ) + α + 2
  rw [← Rwin_eq_R hD (K := K) (by omega),
    ← Rwin_eq_R hD (K := K) (by omega),
    ← Rwin_eq_R hD (K := K) (by omega),
    ← Rwin_eq_R hD (K := K) (by omega)]
  unfold Rwin
  have h1 : M + 1 + (N + 1) = M + N + 2 := by omega
  have h2 : M + 1 + N = M + N + 1 := by omega
  have h3 : M + (N + 1) = M + N + 1 := by omega
  have heven :
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + 1 + (N + 1)) (((M + 1 : ℕ) : ℤ) - m * (2 * D))) =
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + 1 + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D))) +
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + (N + 1)) ((M : ℤ) - m * (2 * D))) -
      (1 - Polynomial.X ^ (M + N + 1)) *
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + N) ((M : ℤ) - m * (2 * D))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h4 := qbinom_four_term (M + N) (((M + 1 : ℕ) : ℤ) - m * (2 * D))
    have hr : ((M + 1 : ℕ) : ℤ) - m * (2 * D) - 1 = (M : ℤ) - m * (2 * D) := by push_cast; ring
    rw [hr] at h4
    rw [h1, h2, h3, h4]
    ring
  have hodd :
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
          qbinom (M + 1 + (N + 1)) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α)) =
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
          qbinom (M + 1 + N) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α)) +
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
          qbinom (M + (N + 1)) ((M : ℤ) + m * (2 * D) + α)) -
      (1 - Polynomial.X ^ (M + N + 1)) *
      (∑ m ∈ Finset.Icc (-K) K,
        Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
          qbinom (M + N) ((M : ℤ) + m * (2 * D) + α)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h4 := qbinom_four_term (M + N) (((M + 1 : ℕ) : ℤ) + m * (2 * D) + α)
    have hr : ((M + 1 : ℕ) : ℤ) + m * (2 * D) + α - 1 = (M : ℤ) + m * (2 * D) + α := by
      push_cast; ring
    rw [hr] at h4
    rw [h1, h2, h3, h4]
    ring
  linear_combination heven - hodd

private lemma G_eq_R {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hadd : (α : ℤ) + β = 2 * D) (hsub : (α : ℤ) - β = 2 * sh) :
    ∀ (s M N : ℕ), M + N = s →
      1 - (β : ℤ) ≤ (N : ℤ) - M → (N : ℤ) - M ≤ (α : ℤ) - 1 →
      G (2 - (β : ℤ)) ((α : ℤ) - 2) M N = R D sh α M N := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro M N hsum hlo hhi
    cases M with
    | zero =>
      rw [G_zero_left, R_zero_left hD hα hβ hadd (by omega)]
    | succ M' =>
      cases N with
      | zero =>
        rw [G_zero_right, R_zero_right hD hα hβ hadd (by omega)]
      | succ N' =>
        by_cases hu : (N' + 1 : ℤ) - (M' + 1 : ℤ) = (α : ℤ) - 1
        · rw [G_upper_wall (by omega), R_upper_wall hD hα hβ hadd hsub (by omega)]
          exact ih (M' + 1 + N') (by omega) (M' + 1) N' rfl (by omega) (by omega)
        · by_cases hl : (N' + 1 : ℤ) - (M' + 1 : ℤ) = 1 - (β : ℤ)
          · rw [G_lower_wall (by omega), R_lower_wall hD hα hβ hadd hsub (by omega)]
            exact ih (M' + (N' + 1)) (by omega) M' (N' + 1) rfl (by omega) (by omega)
          · rw [G_interior (by omega) (by omega), R_interior (by omega)]
            rw [ih (M' + 1 + N') (by omega) (M' + 1) N' rfl (by omega) (by omega),
              ih (M' + (N' + 1)) (by omega) M' (N' + 1) rfl (by omega) (by omega),
              ih (M' + N') (by omega) M' N' rfl (by omega) (by omega)]

/-! ### Section 5: Limit M → ∞ modulo X^(N₀ + 1) -/

private lemma sum_Icc_even_odd (K : ℕ) (f : ℤ → Polynomial ℤ) :
    ∑ n ∈ Finset.Icc (-(2 * K : ℤ)) (2 * K + 1), f n =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (f (2 * m) + f (2 * m + 1)) := by
  induction K with
  | zero =>
    have h1 : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    simp [h1]
  | succ K ih =>
    have hL :
        Finset.Icc (-(2 * (K + 1 : ℕ) : ℤ)) (2 * (K + 1 : ℕ) + 1) =
          insert (-(2 * (K : ℤ) + 2))
            (insert (-(2 * (K : ℤ) + 1))
              (insert (2 * (K : ℤ) + 2)
                (insert (2 * (K : ℤ) + 3)
                  (Finset.Icc (-(2 * K : ℤ)) (2 * K + 1))))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR :
        Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K + 1 : ℕ) =
          insert (-((K : ℤ) + 1)) (insert ((K : ℤ) + 1) (Finset.Icc (-(K : ℤ)) K)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hL, hR]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have ha1 : 2 * (-((K : ℤ) + 1)) = -(2 * (K : ℤ) + 2) := by ring
    have ha2 : -(2 * (K : ℤ) + 2) + 1 = -(2 * (K : ℤ) + 1) := by ring
    have ha3 : 2 * ((K : ℤ) + 1) = 2 * (K : ℤ) + 2 := by ring
    have ha4 : 2 * (K : ℤ) + 2 + 1 = 2 * (K : ℤ) + 3 := by ring
    rw [ha1, ha2, ha3, ha4]
    ring

private lemma R_mul_prod_modEq {D α β : ℕ} {sh : ℤ}
    (hD : 2 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hadd : (α : ℤ) + β = 2 * D) (hsub : (α : ℤ) - β = 2 * sh)
    (N₀ : ℕ) :
    let M : ℕ := (N₀ + 1) * (2 * D + 1) + α + 1
    polyModEq N₀
      (R D sh α M M * ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ d))
      (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, signInt n * Polynomial.X ^ (E D sh n).toNat) := by
  intro M
  have hsh1 : -((D : ℤ) - 1) ≤ sh := by omega
  have hsh2 : sh ≤ (D : ℤ) - 1 := by omega
  have hMZ : (M : ℤ) = ((N₀ : ℤ) + 1) * (2 * (D : ℤ) + 1) + (α : ℤ) + 1 := by
    push_cast [M]; ring
  set K : ℤ := (M : ℤ) + M + α + 2
  set F_all : Polynomial ℤ := ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ d)
  change polyModEq N₀ (Rwin D sh α M M K * F_all) _
  unfold Rwin
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
  have hsubIcc : Finset.Icc (-(N₀ : ℤ)) N₀ ⊆ Finset.Icc (-K) K := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢
    have hK_ge : (N₀ : ℤ) ≤ K := by nlinarith
    omega
  have heven :
      polyModEq N₀
        (∑ m ∈ Finset.Icc (-K) K,
          Polynomial.X ^ (E D sh (2 * m)).toNat * qbinom (M + M) ((M : ℤ) - m * (2 * D)) * F_all)
        (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, Polynomial.X ^ (E D sh (2 * m)).toNat) := by
    rw [← Finset.sum_sdiff hsubIcc, add_comm]
    have hcore :
        polyModEq N₀
          (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            Polynomial.X ^ (E D sh (2 * m)).toNat *
              qbinom (M + M) ((M : ℤ) - m * (2 * D)) * F_all)
          (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, Polynomial.X ^ (E D sh (2 * m)).toNat) := by
      refine polyModEq_sum _ _ _ fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      rw [mul_assoc, show M + M = 2 * M by omega,
        show (M : ℤ) - m * (2 * D) = (M : ℤ) + (-(m * (2 * D))) by ring]
      have hqb := qbinom_mul_prod_modEq (N₀ := N₀) (M := M) (c := -(m * (2 * D)))
        (by nlinarith) (by nlinarith)
      have := polyModEq_mul (polyModEq_refl N₀ (Polynomial.X ^ (E D sh (2 * m)).toNat)) hqb
      simpa [mul_one] using this
    have htail :
        polyModEq N₀
          (∑ m ∈ Finset.Icc (-K) K \ Finset.Icc (-(N₀ : ℤ)) N₀,
            Polynomial.X ^ (E D sh (2 * m)).toNat *
              qbinom (M + M) ((M : ℤ) - m * (2 * D)) * F_all) 0 := by
      have h0 : (0 : Polynomial ℤ) =
          ∑ _m ∈ Finset.Icc (-K) K \ Finset.Icc (-(N₀ : ℤ)) N₀, (0 : Polynomial ℤ) := by simp
      rw [h0]
      refine polyModEq_sum _ _ _ fun m hm => ?_
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
      rw [mul_assoc]
      have hsq : (2 * m) ^ 2 ≤ E D sh (2 * m) := E_ge_sq hD hsh1 hsh2 (2 * m)
      have hgt : N₀ < (E D sh (2 * m)).toNat := by
        have hnn : 0 ≤ E D sh (2 * m) := E_nonneg hD hsh1 hsh2 (2 * m)
        have hbig : (N₀ : ℤ) + 1 ≤ m ∨ m ≤ -((N₀ : ℤ) + 1) := by omega
        zify; rw [Int.toNat_of_nonneg hnn]
        rcases hbig with hbig | hbig <;> nlinarith
      exact polyModEq_X_pow_mul_zero _ hgt
    simpa [add_zero] using polyModEq_add hcore htail
  have hodd :
      polyModEq N₀
        (∑ m ∈ Finset.Icc (-K) K,
          Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
            qbinom (M + M) ((M : ℤ) + m * (2 * D) + α) * F_all)
        (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, Polynomial.X ^ (E D sh (2 * m + 1)).toNat) := by
    rw [← Finset.sum_sdiff hsubIcc, add_comm]
    have hcore :
        polyModEq N₀
          (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
              qbinom (M + M) ((M : ℤ) + m * (2 * D) + α) * F_all)
          (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, Polynomial.X ^ (E D sh (2 * m + 1)).toNat) := by
      refine polyModEq_sum _ _ _ fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      rw [mul_assoc, show M + M = 2 * M by omega,
        show (M : ℤ) + m * (2 * D) + α = (M : ℤ) + (m * (2 * D) + α) by ring]
      have hqb := qbinom_mul_prod_modEq (N₀ := N₀) (M := M) (c := m * (2 * D) + α)
        (by nlinarith) (by nlinarith)
      have := polyModEq_mul (polyModEq_refl N₀ (Polynomial.X ^ (E D sh (2 * m + 1)).toNat)) hqb
      simpa [mul_one] using this
    have htail :
        polyModEq N₀
          (∑ m ∈ Finset.Icc (-K) K \ Finset.Icc (-(N₀ : ℤ)) N₀,
            Polynomial.X ^ (E D sh (2 * m + 1)).toNat *
              qbinom (M + M) ((M : ℤ) + m * (2 * D) + α) * F_all) 0 := by
      have h0 : (0 : Polynomial ℤ) =
          ∑ _m ∈ Finset.Icc (-K) K \ Finset.Icc (-(N₀ : ℤ)) N₀, (0 : Polynomial ℤ) := by simp
      rw [h0]
      refine polyModEq_sum _ _ _ fun m hm => ?_
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
      rw [mul_assoc]
      have hsq : (2 * m + 1) ^ 2 ≤ E D sh (2 * m + 1) := E_ge_sq hD hsh1 hsh2 (2 * m + 1)
      have hgt : N₀ < (E D sh (2 * m + 1)).toNat := by
        have hnn : 0 ≤ E D sh (2 * m + 1) := E_nonneg hD hsh1 hsh2 (2 * m + 1)
        have hbig : (N₀ : ℤ) + 1 ≤ m ∨ m ≤ -((N₀ : ℤ) + 1) := by omega
        zify; rw [Int.toNat_of_nonneg hnn]
        rcases hbig with hbig | hbig <;> nlinarith
      exact polyModEq_X_pow_mul_zero _ hgt
    simpa [add_zero] using polyModEq_add hcore htail
  refine polyModEq_trans (polyModEq_sub heven hodd) ?_
  have hcombine :
      (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, Polynomial.X ^ (E D sh (2 * m)).toNat) -
      (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, Polynomial.X ^ (E D sh (2 * m + 1)).toNat) =
      ∑ n ∈ Finset.Icc (-(2 * N₀ : ℤ)) (2 * N₀ + 1), signInt n * Polynomial.X ^ (E D sh n).toNat := by
    rw [sum_Icc_even_odd N₀ (fun n => signInt n * Polynomial.X ^ (E D sh n).toNat)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [signInt_two_mul, signInt_two_mul_add_one]
    ring
  rw [hcombine]
  have hsub2 : Finset.Icc (-(N₀ : ℤ)) N₀ ⊆ Finset.Icc (-(2 * N₀ : ℤ)) (2 * N₀ + 1) := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  rw [← Finset.sum_sdiff hsub2, add_comm]
  have htail2 :
      polyModEq N₀
        (∑ n ∈ Finset.Icc (-(2 * N₀ : ℤ)) (2 * N₀ + 1) \ Finset.Icc (-(N₀ : ℤ)) N₀,
          signInt n * Polynomial.X ^ (E D sh n).toNat) 0 := by
    have h0 : (0 : Polynomial ℤ) =
        ∑ _n ∈ Finset.Icc (-(2 * N₀ : ℤ)) (2 * N₀ + 1) \ Finset.Icc (-(N₀ : ℤ)) N₀,
          (0 : Polynomial ℤ) := by simp
    rw [h0]
    refine polyModEq_sum _ _ _ fun n hn => ?_
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
    rw [mul_comm]
    have hsq : n ^ 2 ≤ E D sh n := E_ge_sq hD hsh1 hsh2 n
    have hgt : N₀ < (E D sh n).toNat := by
      have hnn : 0 ≤ E D sh n := E_nonneg hD hsh1 hsh2 n
      have hbig : (N₀ : ℤ) + 1 ≤ n ∨ n ≤ -((N₀ : ℤ) + 1) := by omega
      zify; rw [Int.toNat_of_nonneg hnn]
      rcases hbig with hbig | hbig <;> nlinarith
    exact polyModEq_X_pow_mul_zero _ hgt
  simpa [add_zero] using polyModEq_add (polyModEq_refl N₀ _) htail2

/-! ### Section 6: Exact level-1 bijection to Frobenius chains -/

private lemma exists_unique_one_of_sum_eq_one {m : ℕ} {k : Fin m → ℕ}
    (hk : (∑ i, k i) = 1) :
    ∃ j : Fin m, k j = 1 ∧ ∀ i : Fin m, i ≠ j → k i = 0 := by
  have hne : (∑ i, k i) ≠ 0 := by omega
  obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hjle : k j ≤ ∑ i, k i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hj1 : k j = 1 := by omega
  refine ⟨j, hj1, fun i hij => ?_⟩
  have hrest : ∑ x ∈ Finset.univ.erase j, k x = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)
    omega
  exact (Finset.sum_eq_zero_iff.mp hrest) i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)

private def bRow (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (j : Fin (ℓ + 1)) : Row ℓ :=
  if h0 : j.val = 0 then ⟨0, by omega⟩
  else if hl : j.val = ℓ then ⟨2 * ℓ - 2, by omega⟩
  else ⟨2 * j.val - 1, by have := j.isLt; omega⟩

private def bCoord (ℓ : ℕ) (j : Fin (ℓ + 1)) : ℕ :=
  if j.val = 0 ∨ j.val = ℓ then 1 else 0

private lemma bRow_bCoord_parity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin (ℓ + 1)) :
    ((bRow ℓ hℓ j).val + bCoord ℓ j) % 2 = 1 := by
  have hjlt : j.val < ℓ + 1 := j.isLt
  unfold bRow bCoord
  split_ifs <;> simp <;> omega

private lemma bCoord_le_one {ℓ : ℕ} (j : Fin (ℓ + 1)) : bCoord ℓ j ≤ 1 := by
  unfold bCoord; split_ifs <;> omega

private lemma bRow_val {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin (ℓ + 1)) :
    (bRow ℓ hℓ j).val =
      if j.val = 0 then 0 else if j.val = ℓ then 2 * ℓ - 2 else 2 * j.val - 1 := by
  unfold bRow
  by_cases h0 : j.val = 0
  · simp [h0]
  · by_cases hl : j.val = ℓ
    · have hℓ0 : ℓ ≠ 0 := by omega
      simp [hl, hℓ0]
    · simp [h0, hl]

private lemma boundary_eq_ite {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {k : Fin (ℓ + 1) → ℕ} {j : Fin (ℓ + 1)}
    (hj1 : k j = 1) (hj0 : ∀ i, i ≠ j → k i = 0) (r : Row ℓ) :
    boundary k r = if r = bRow ℓ hℓ j then 1 else 0 := by
  have hk : ∀ i : Fin (ℓ + 1), k i = if i = j then 1 else 0 := fun i => by
    split_ifs with h
    · subst h; exact hj1
    · exact hj0 i h
  have hrlt : r.val < 2 * ℓ - 1 := r.isLt
  have hjlt : j.val < ℓ + 1 := j.isLt
  have hbval := bRow_val hℓ j
  unfold boundary
  by_cases h1 : r.val = 0
  · rw [if_pos h1, hk]
    have hiff : ((0 : Fin (ℓ + 1)) = j) ↔ (r = bRow ℓ hℓ j) := by
      constructor
      · intro h0
        have hj0' : j.val = 0 := by rw [← h0]; rfl
        apply Fin.ext; rw [hbval, if_pos hj0']; exact h1
      · intro hreq
        have hrv : r.val = (bRow ℓ hℓ j).val := congrArg Fin.val hreq
        rw [hbval] at hrv
        apply Fin.ext
        change 0 = j.val
        split_ifs at hrv <;> omega
    by_cases h0 : (0 : Fin (ℓ + 1)) = j
    · rw [if_pos h0, if_pos (hiff.mp h0)]
    · rw [if_neg h0, if_neg (fun hr => h0 (hiff.mpr hr))]
  · rw [if_neg h1]
    by_cases h2 : r.val + 2 = 2 * ℓ
    · rw [if_pos h2, hk]
      have hiff : (Fin.last ℓ = j) ↔ (r = bRow ℓ hℓ j) := by
        constructor
        · intro hl
          have hjl : j.val = ℓ := by rw [← hl]; rfl
          apply Fin.ext; rw [hbval]; split_ifs <;> omega
        · intro hreq
          have hrv : r.val = (bRow ℓ hℓ j).val := congrArg Fin.val hreq
          rw [hbval] at hrv
          apply Fin.ext
          change ℓ = j.val
          split_ifs at hrv <;> omega
      by_cases hl : Fin.last ℓ = j
      · rw [if_pos hl, if_pos (hiff.mp hl)]
      · rw [if_neg hl, if_neg (fun hr => hl (hiff.mpr hr))]
    · rw [if_neg h2]
      by_cases h3 : r.val % 2 = 1
      · rw [if_pos h3, hk]
        have hiff : ((⟨(r.val + 1) / 2, by omega⟩ : Fin (ℓ + 1)) = j) ↔ (r = bRow ℓ hℓ j) := by
          constructor
          · intro hm
            have hjv : j.val = (r.val + 1) / 2 := (congrArg Fin.val hm).symm
            apply Fin.ext; rw [hbval]; split_ifs <;> omega
          · intro hreq
            have hrv : r.val = (bRow ℓ hℓ j).val := congrArg Fin.val hreq
            rw [hbval] at hrv
            apply Fin.ext
            change (r.val + 1) / 2 = j.val
            split_ifs at hrv <;> omega
        by_cases hm : (⟨(r.val + 1) / 2, by omega⟩ : Fin (ℓ + 1)) = j
        · rw [if_pos hm, if_pos (hiff.mp hm)]
        · rw [if_neg hm, if_neg (fun hr => hm (hiff.mpr hr))]
      · rw [if_neg h3]
        have hrne : r ≠ bRow ℓ hℓ j := by
          intro hreq
          have hrv : r.val = (bRow ℓ hℓ j).val := congrArg Fin.val hreq
          rw [hbval] at hrv
          split_ifs at hrv <;> omega
        rw [if_neg hrne]

private lemma path_lipschitz {ℓ : ℕ} {path : Row ℓ → ℕ}
    (hstep : ∀ r s : Row ℓ, s.val = r.val + 1 → path s = path r + 1 ∨ path r = path s + 1)
    (r₁ r₂ : Row ℓ) :
    ((path r₁ : ℤ) - path r₂).natAbs ≤ ((r₁.val : ℤ) - r₂.val).natAbs := by
  have hle : ∀ (d : ℕ) (a b : Row ℓ), b.val = a.val + d →
      ((path a : ℤ) - path b).natAbs ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro a b hab
      have hmlt : a.val + d < 2 * ℓ - 1 := by have := b.isLt; omega
      let m : Row ℓ := ⟨a.val + d, hmlt⟩
      have h1 := ih a m rfl
      have h2 := hstep m b (by simp [m]; omega)
      omega
  by_cases h : r₁.val ≤ r₂.val
  · have := hle (r₂.val - r₁.val) r₁ r₂ (by omega)
    omega
  · have := hle (r₁.val - r₂.val) r₂ r₁ (by omega)
    omega

private lemma exists_single_path {ℓ : ℕ} (r₀ : Row ℓ) (x₀ : ℕ)
    (hpar : (r₀.val + x₀) % 2 = 1) :
    ∃ path : Row ℓ → ℕ,
      (∀ r, (r.val + path r) % 2 = 1) ∧
      (∀ r s : Row ℓ, s.val = r.val + 1 → path s = path r + 1 ∨ path r = path s + 1) ∧
      path r₀ = x₀ := by
  refine ⟨fun r => x₀ + (r.val + r₀.val) % 2, ?_, ?_, ?_⟩
  · intro r; dsimp only; omega
  · intro r s hrs; dsimp only; omega
  · dsimp only; omega

private lemma exists_two_path {ℓ : ℕ} (r₁ r₂ : Row ℓ) (x₁ x₂ : ℕ)
    (hr : r₁.val < r₂.val) (hp1 : (r₁.val + x₁) % 2 = 1) (hp2 : (r₂.val + x₂) % 2 = 1)
    (hd : ((x₁ : ℤ) - x₂).natAbs ≤ r₂.val - r₁.val) :
    ∃ path : Row ℓ → ℕ,
      (∀ r, (r.val + path r) % 2 = 1) ∧
      (∀ r s : Row ℓ, s.val = r.val + 1 → path s = path r + 1 ∨ path r = path s + 1) ∧
      path r₁ = x₁ ∧ path r₂ = x₂ := by
  by_cases hx : x₁ ≤ x₂
  · refine ⟨fun r =>
        if r.val ≤ r₁.val then x₁ + (r.val + r₁.val) % 2
        else if r.val ≤ r₁.val + (x₂ - x₁) then x₁ + (r.val - r₁.val)
        else x₂ + (r.val + r₂.val) % 2, ?_, ?_, ?_, ?_⟩
    · intro r; dsimp only; split_ifs <;> omega
    · intro r s hrs; dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
  · refine ⟨fun r =>
        if r.val ≤ r₂.val - (x₁ - x₂) then x₁ + (r.val + r₁.val) % 2
        else if r.val ≤ r₂.val then x₂ + (r₂.val - r.val)
        else x₂ + (r.val + r₂.val) % 2, ?_, ?_, ?_, ?_⟩
    · intro r; dsimp only; split_ifs <;> omega
    · intro r s hrs; dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega

private lemma exists_two_of_sum_gt_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {g : ι → ℕ}
    (hle : ∀ x ∈ s, g x ≤ 1) (hgt : 1 < ∑ x ∈ s, g x) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ g x = 1 ∧ g y = 1 := by
  have hne : (∑ x ∈ s, g x) ≠ 0 := by omega
  obtain ⟨x, hx, hgxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hgx : g x = 1 := by have := hle x hx; omega
  have hrest : 0 < ∑ y ∈ s.erase x, g y := by
    have hadd := Finset.add_sum_erase s g hx
    omega
  obtain ⟨y, hy, hgyne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ y ∈ s.erase x, g y) ≠ 0)
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hys : y ∈ s := (Finset.mem_erase.mp hy).2
  have hgy : g y = 1 := by have := hle y hys; omega
  exact ⟨x, hx, y, hys, hyx.symm, hgx, hgy⟩

private lemma admissible_iff_local {ℓ n : ℕ} (hℓ : 2 ≤ ℓ)
    {k : Fin (ℓ + 1) → ℕ} {j : Fin (ℓ + 1)}
    (hk : (∑ i, k i) = 1) (hj1 : k j = 1) (hj0 : ∀ i, i ≠ j → k i = 0)
    (f : Frequencies ℓ n) :
    admissible k f ↔
      (∀ r c, r.val % 2 ≠ (c.val + 1) % 2 → (f r c).val = 0) ∧
      (∀ r c, (f r c).val ≤ 1) ∧
      (∀ r c, (f r c).val = 1 →
        ((r.val : ℤ) - (bRow ℓ hℓ j).val).natAbs < ((c.val + 2 : ℤ) - bCoord ℓ j).natAbs) ∧
      (∀ r₁ c₁ r₂ c₂, (f r₁ c₁).val = 1 → (f r₂ c₂).val = 1 → (r₁, c₁) ≠ (r₂, c₂) →
        ((r₁.val : ℤ) - r₂.val).natAbs < ((c₁.val : ℤ) - c₂.val).natAbs) := by
  have hb := boundary_eq_ite hℓ hj1 hj0
  constructor
  · rintro ⟨hpar, hpath⟩
    refine ⟨hpar, ?_, ?_, ?_⟩
    · intro r c
      by_cases hval : (f r c).val = 0
      · omega
      · have hpeq : r.val % 2 = (c.val + 1) % 2 := by
          by_contra hne; exact hval (hpar r c hne)
        obtain ⟨path, hp1, hp2, hpr⟩ := exists_single_path r (c.val + 2) (by omega)
        have hsum := hpath path hp1 hp2
        rw [hk] at hsum
        have hle : entry k f r (path r) ≤ ∑ r', entry k f r' (path r') :=
          Finset.single_le_sum (f := fun r' => entry k f r' (path r'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        have hent : entry k f r (path r) = (f r c).val := by
          rw [hpr]
          unfold entry
          have h1 : ¬(c.val + 2 ≤ 1) := by omega
          have h2 : c.val + 2 - 2 < n := by have := c.isLt; omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          have hce : (⟨c.val + 2 - 2, h2⟩ : Fin n) = c := Fin.ext (by simp)
          rw [hce]
        omega
    · intro r c hfrc
      have hpeq : r.val % 2 = (c.val + 1) % 2 := by
        by_contra hne
        have := hpar r c hne
        omega
      by_cases hreq : r = bRow ℓ hℓ j
      · subst hreq
        have := bCoord_le_one j
        omega
      · by_contra hle
        push Not at hle
        have hdist : ((c.val + 2 : ℤ) - bCoord ℓ j).natAbs ≤
            ((r.val : ℤ) - (bRow ℓ hℓ j).val).natAbs := hle
        have hpaths :
            ∃ path : Row ℓ → ℕ,
              (∀ r', (r'.val + path r') % 2 = 1) ∧
              (∀ a b : Row ℓ, b.val = a.val + 1 → path b = path a + 1 ∨ path a = path b + 1) ∧
              path r = c.val + 2 ∧ path (bRow ℓ hℓ j) = bCoord ℓ j := by
          rcases lt_or_gt_of_ne (fun h => hreq (Fin.ext h)) with hlt | hgt
          · obtain ⟨path, hp1, hp2, hpr1, hpr2⟩ :=
              exists_two_path r (bRow ℓ hℓ j) (c.val + 2) (bCoord ℓ j) hlt (by omega)
                (bRow_bCoord_parity hℓ j) (by omega)
            exact ⟨path, hp1, hp2, hpr1, hpr2⟩
          · obtain ⟨path, hp1, hp2, hpr1, hpr2⟩ :=
              exists_two_path (bRow ℓ hℓ j) r (bCoord ℓ j) (c.val + 2) hgt
                (bRow_bCoord_parity hℓ j) (by omega) (by omega)
            exact ⟨path, hp1, hp2, hpr2, hpr1⟩
        obtain ⟨path, hp1, hp2, hpr1, hpr2⟩ := hpaths
        have hsum := hpath path hp1 hp2
        rw [hk] at hsum
        have hent1 : entry k f r (path r) = 1 := by
          rw [hpr1]; unfold entry
          have h1 : ¬(c.val + 2 ≤ 1) := by omega
          have h2 : c.val + 2 - 2 < n := by have := c.isLt; omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          have hce : (⟨c.val + 2 - 2, h2⟩ : Fin n) = c := Fin.ext (by simp)
          rw [hce, hfrc]
        have hent2 : entry k f (bRow ℓ hℓ j) (path (bRow ℓ hℓ j)) = 1 := by
          rw [hpr2]; unfold entry
          rw [if_pos (bCoord_le_one j), hb, if_pos rfl]
        have hpair : entry k f r (path r) + entry k f (bRow ℓ hℓ j) (path (bRow ℓ hℓ j)) ≤
            ∑ r', entry k f r' (path r') := by
          have hsub : ({r, bRow ℓ hℓ j} : Finset (Row ℓ)) ⊆ Finset.univ := Finset.subset_univ _
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun r' => entry k f r' (path r')) hsub (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hreq] at hle2
        omega
    · intro r₁ c₁ r₂ c₂ h1 h2 hne
      have hp1 : r₁.val % 2 = (c₁.val + 1) % 2 := by
        by_contra h; have := hpar r₁ c₁ h; omega
      have hp2 : r₂.val % 2 = (c₂.val + 1) % 2 := by
        by_contra h; have := hpar r₂ c₂ h; omega
      by_cases hreq : r₁ = r₂
      · subst hreq
        have hcne : c₁ ≠ c₂ := fun hc => hne (Prod.ext rfl hc)
        have hcv : c₁.val ≠ c₂.val := fun hv => hcne (Fin.ext hv)
        omega
      · by_contra hle
        push Not at hle
        have hpaths :
            ∃ path : Row ℓ → ℕ,
              (∀ r', (r'.val + path r') % 2 = 1) ∧
              (∀ a b : Row ℓ, b.val = a.val + 1 → path b = path a + 1 ∨ path a = path b + 1) ∧
              path r₁ = c₁.val + 2 ∧ path r₂ = c₂.val + 2 := by
          rcases lt_or_gt_of_ne (fun h => hreq (Fin.ext h)) with hlt | hgt
          · obtain ⟨path, ha1, ha2, hpr1, hpr2⟩ :=
              exists_two_path r₁ r₂ (c₁.val + 2) (c₂.val + 2) hlt (by omega) (by omega) (by omega)
            exact ⟨path, ha1, ha2, hpr1, hpr2⟩
          · obtain ⟨path, ha1, ha2, hpr1, hpr2⟩ :=
              exists_two_path r₂ r₁ (c₂.val + 2) (c₁.val + 2) hgt (by omega) (by omega) (by omega)
            exact ⟨path, ha1, ha2, hpr2, hpr1⟩
        obtain ⟨path, ha1, ha2, hpr1, hpr2⟩ := hpaths
        have hsum := hpath path ha1 ha2
        rw [hk] at hsum
        have hent1 : entry k f r₁ (path r₁) = 1 := by
          rw [hpr1]; unfold entry
          have ha : ¬(c₁.val + 2 ≤ 1) := by omega
          have hb' : c₁.val + 2 - 2 < n := by have := c₁.isLt; omega
          simp only [ha, ↓reduceIte, hb', ↓reduceDIte]
          have hce : (⟨c₁.val + 2 - 2, hb'⟩ : Fin n) = c₁ := Fin.ext (by simp)
          rw [hce, h1]
        have hent2 : entry k f r₂ (path r₂) = 1 := by
          rw [hpr2]; unfold entry
          have ha : ¬(c₂.val + 2 ≤ 1) := by omega
          have hb' : c₂.val + 2 - 2 < n := by have := c₂.isLt; omega
          simp only [ha, ↓reduceIte, hb', ↓reduceDIte]
          have hce : (⟨c₂.val + 2 - 2, hb'⟩ : Fin n) = c₂ := Fin.ext (by simp)
          rw [hce, h2]
        have hpair : entry k f r₁ (path r₁) + entry k f r₂ (path r₂) ≤
            ∑ r', entry k f r' (path r') := by
          have hsub : ({r₁, r₂} : Finset (Row ℓ)) ⊆ Finset.univ := Finset.subset_univ _
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun r' => entry k f r' (path r')) hsub (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hreq] at hle2
        omega
  · rintro ⟨hpar, hle1, hbdry, hpair⟩
    refine ⟨hpar, fun path hp1 hp2 => ?_⟩
    rw [hk]
    by_contra hgt
    push Not at hgt
    have hent_le : ∀ r ∈ (Finset.univ : Finset (Row ℓ)), entry k f r (path r) ≤ 1 := by
      intro r _
      unfold entry
      split_ifs with hx1 hx2
      · rw [hb]; split_ifs <;> omega
      · exact hle1 r ⟨path r - 2, hx2⟩
      · omega
    obtain ⟨r₁, _, r₂, _, hrne, he1, he2⟩ := exists_two_of_sum_gt_one hent_le hgt
    have hlip := path_lipschitz hp2 r₁ r₂
    by_cases hx1 : path r₁ ≤ 1
    · have hr1b : r₁ = bRow ℓ hℓ j := by
        unfold entry at he1; rw [if_pos hx1, hb] at he1
        by_contra hne; rw [if_neg hne] at he1; omega
      have hpx1 : path r₁ = bCoord ℓ j := by
        have h1 : ((bRow ℓ hℓ j).val + path r₁) % 2 = 1 := by
          have := hp1 r₁; rwa [← hr1b]
        have h2 := bRow_bCoord_parity hℓ j
        have h3 := bCoord_le_one j
        omega
      by_cases hx2 : path r₂ ≤ 1
      · have hr2b : r₂ = bRow ℓ hℓ j := by
          unfold entry at he2; rw [if_pos hx2, hb] at he2
          by_contra hne; rw [if_neg hne] at he2; omega
        exact hrne (hr1b.trans hr2b.symm)
      · unfold entry at he2
        rw [if_neg hx2] at he2
        split_ifs at he2 with hlt2
        have hbd := hbdry r₂ ⟨path r₂ - 2, hlt2⟩ he2
        have hval : ((⟨path r₂ - 2, hlt2⟩ : Fin n).val : ℤ) + 2 = (path r₂ : ℤ) := by
          simp only; omega
        rw [hval] at hbd
        rw [hpx1, hr1b] at hlip
        omega
    · unfold entry at he1
      rw [if_neg hx1] at he1
      split_ifs at he1 with hlt1
      by_cases hx2 : path r₂ ≤ 1
      · have hr2b : r₂ = bRow ℓ hℓ j := by
          unfold entry at he2; rw [if_pos hx2, hb] at he2
          by_contra hne; rw [if_neg hne] at he2; omega
        have hpx2 : path r₂ = bCoord ℓ j := by
          have h1 : ((bRow ℓ hℓ j).val + path r₂) % 2 = 1 := by
            have := hp1 r₂; rwa [← hr2b]
          have h2 := bRow_bCoord_parity hℓ j
          have h3 := bCoord_le_one j
          omega
        have hbd := hbdry r₁ ⟨path r₁ - 2, hlt1⟩ he1
        have hval : ((⟨path r₁ - 2, hlt1⟩ : Fin n).val : ℤ) + 2 = (path r₁ : ℤ) := by
          simp only; omega
        rw [hval] at hbd
        rw [hpx2, hr2b] at hlip
        omega
      · unfold entry at he2
        rw [if_neg hx2] at he2
        split_ifs at he2 with hlt2
        have hpr := hpair r₁ ⟨path r₁ - 2, hlt1⟩ r₂ ⟨path r₂ - 2, hlt2⟩ he1 he2
          (fun heq => hrne (congrArg Prod.fst heq))
        simp only at hpr
        omega

private lemma bdry_iff_nonneg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin (ℓ + 1)) (r : Row ℓ) (c : ℕ)
    (hpar : r.val % 2 = (c + 1) % 2) :
    ((r.val : ℤ) - (bRow ℓ hℓ j).val).natAbs < ((c : ℤ) + 2 - bCoord ℓ j).natAbs ↔
      2 * j.val ≤ c + 1 + r.val ∧ r.val + 2 ≤ c + 1 + 2 * j.val := by
  have hrlt : r.val < 2 * ℓ - 1 := r.isLt
  have hjlt : j.val < ℓ + 1 := j.isLt
  rw [bRow_val hℓ j]
  unfold bCoord
  split_ifs <;> omega

private lemma partitionCount_eq_G_coeff {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {k : Fin (ℓ + 1) → ℕ} {j : Fin (ℓ + 1)}
    (hk : (∑ i, k i) = 1) (hj1 : k j = 1) (hj0 : ∀ i, i ≠ j → k i = 0)
    {n M : ℕ} (hnM : n ≤ M) :
    (partitionCount k n : ℤ) =
      (G (2 - ((2 * j.val + 1 : ℕ) : ℤ)) (((2 * ℓ + 1 - 2 * j.val : ℕ) : ℤ) - 2) M M).coeff n := by
  classical
  set α : ℕ := 2 * ℓ + 1 - 2 * j.val
  set β : ℕ := 2 * j.val + 1
  set lo : ℤ := 2 - (β : ℤ)
  set hi : ℤ := (α : ℤ) - 2
  have hjlt : j.val < ℓ + 1 := j.isLt
  have hGcoeff :
      (G lo hi M M).coeff n =
        (((frobSet lo hi M M).filter (fun F => frobWeight F = n)).card : ℤ) := by
    unfold G
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow, eq_comm]
    rw [Finset.sum_boole]
  rw [hGcoeff]
  congr 1
  unfold partitionCount
  -- Coordinate maps
  let toAB : Row ℓ × Fin n → ℕ × ℕ := fun rc =>
    ((rc.2.val + 1 + rc.1.val) / 2 - j.val, (rc.2.val + 1 + 2 * j.val - rc.1.val) / 2 - 1)
  let suppF : Frequencies ℓ n → Finset (ℕ × ℕ) := fun f =>
    ((Finset.univ : Finset (Row ℓ × Fin n)).filter (fun rc => (f rc.1 rc.2).val = 1)).image toAB
  refine Finset.card_bij (fun f _ => suppF f) ?_ ?_ ?_
  · -- Maps into filtered frobSet
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    obtain ⟨_, hw, hadm⟩ := hf
    have hloc := (admissible_iff_local hℓ hk hj1 hj0 f).mp hadm
    obtain ⟨hpar, hle1, hbdry, hpair⟩ := hloc
    have hcell : ∀ rc : Row ℓ × Fin n, (f rc.1 rc.2).val = 1 →
        (toAB rc).1 + (toAB rc).2 + 1 = rc.2.val + 1 ∧
        ((toAB rc).1 : ℤ) - (toAB rc).2 = (rc.1.val : ℤ) - 2 * j.val + 1 ∧
        2 * j.val ≤ rc.2.val + 1 + rc.1.val ∧
        rc.1.val + 2 ≤ rc.2.val + 1 + 2 * j.val ∧
        rc.1.val % 2 = (rc.2.val + 1) % 2 := by
      intro rc h1
      have hpe : rc.1.val % 2 = (rc.2.val + 1) % 2 := by
        by_contra hne; have := hpar rc.1 rc.2 hne; omega
      have hbd := (bdry_iff_nonneg hℓ j rc.1 rc.2.val hpe).mp (hbdry rc.1 rc.2 h1)
      have h1e : 2 * ((rc.2.val + 1 + rc.1.val) / 2) = rc.2.val + 1 + rc.1.val := by omega
      have h2e : 2 * ((rc.2.val + 1 + 2 * j.val - rc.1.val) / 2) =
          rc.2.val + 1 + 2 * j.val - rc.1.val := by omega
      refine ⟨?_, ?_, hbd.1, hbd.2, hpe⟩
      · simp only [toAB]; omega
      · simp only [toAB]; omega
    have hinj : Set.InjOn toAB
        ↑((Finset.univ : Finset (Row ℓ × Fin n)).filter (fun rc => (f rc.1 rc.2).val = 1)) := by
      intro rc₁ hrc₁ rc₂ hrc₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hrc₁ hrc₂
      have hc1 := hcell rc₁ hrc₁
      have hc2 := hcell rc₂ hrc₂
      have h1 : (toAB rc₁).1 = (toAB rc₂).1 := congrArg Prod.fst heq
      have h2 : (toAB rc₁).2 = (toAB rc₂).2 := congrArg Prod.snd heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hweight : frobWeight (suppF f) = n := by
      unfold frobWeight suppF
      rw [Finset.sum_image hinj]
      have hsum1 :
          ∑ rc ∈ (Finset.univ : Finset (Row ℓ × Fin n)).filter (fun rc => (f rc.1 rc.2).val = 1),
            ((toAB rc).1 + (toAB rc).2 + 1) =
          ∑ rc ∈ (Finset.univ : Finset (Row ℓ × Fin n)), (rc.2.val + 1) * (f rc.1 rc.2).val := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun rc _ => ?_
        split_ifs with h1
        · rw [(hcell rc h1).1, h1, mul_one]
        · have h0 : (f rc.1 rc.2).val = 0 := by have := hle1 rc.1 rc.2; omega
          rw [h0, mul_zero]
      have hsum2 :
          (∑ rc ∈ (Finset.univ : Finset (Row ℓ × Fin n)), (rc.2.val + 1) * (f rc.1 rc.2).val) =
          ∑ r : Row ℓ, ∑ c : Fin n, (c.val + 1) * (f r c).val := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
      exact (hsum1.trans hsum2).trans hw
    refine ⟨?_, hweight⟩
    rw [mem_frobSet]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨rc, hrc, rfl⟩ := hp
      have hc := hcell rc hrc
      have hrc1lt : rc.1.val < 2 * ℓ - 1 := rc.1.isLt
      have hrc2lt : rc.2.val < n := rc.2.isLt
      refine ⟨by omega, by omega, by omega, by omega⟩
    · intro p hp q hq hpq
      simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      obtain ⟨rc₁, hrc₁, rfl⟩ := hp
      obtain ⟨rc₂, hrc₂, rfl⟩ := hq
      have hrcne : rc₁ ≠ rc₂ := fun heq => hpq (congrArg toAB heq)
      have hc1 := hcell rc₁ hrc₁
      have hc2 := hcell rc₂ hrc₂
      have hpr := hpair rc₁.1 rc₁.2 rc₂.1 rc₂.2 hrc₁ hrc₂ hrcne
      omega
  · -- Injectivity of f ↦ suppF f
    intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter] at hf₁ hf₂
    have hloc1 := (admissible_iff_local hℓ hk hj1 hj0 f₁).mp hf₁.2.2
    have hloc2 := (admissible_iff_local hℓ hk hj1 hj0 f₂).mp hf₂.2.2
    have hcell_val : ∀ (f : Frequencies ℓ n),
        (∀ r c, r.val % 2 ≠ (c.val + 1) % 2 → (f r c).val = 0) →
        (∀ r c, (f r c).val = 1 →
          ((r.val : ℤ) - (bRow ℓ hℓ j).val).natAbs < ((c.val : ℤ) + 2 - bCoord ℓ j).natAbs) →
        ∀ rc : Row ℓ × Fin n, (f rc.1 rc.2).val = 1 →
          (toAB rc).1 + (toAB rc).2 + 1 = rc.2.val + 1 ∧
          ((toAB rc).1 : ℤ) - (toAB rc).2 = (rc.1.val : ℤ) - 2 * j.val + 1 := by
      intro f hpar hbdry rc h1
      have hpe : rc.1.val % 2 = (rc.2.val + 1) % 2 := by
        by_contra hne; have := hpar rc.1 rc.2 hne; omega
      have hbd := (bdry_iff_nonneg hℓ j rc.1 rc.2.val hpe).mp (hbdry rc.1 rc.2 h1)
      have h1e : 2 * ((rc.2.val + 1 + rc.1.val) / 2) = rc.2.val + 1 + rc.1.val := by omega
      have h2e : 2 * ((rc.2.val + 1 + 2 * j.val - rc.1.val) / 2) =
          rc.2.val + 1 + 2 * j.val - rc.1.val := by omega
      simp only [toAB]; constructor <;> omega
    funext r c
    apply Fin.ext
    have h1iff : (f₁ r c).val = 1 ↔ (f₂ r c).val = 1 := by
      constructor
      · intro h1
        have hmem : toAB (r, c) ∈ suppF f₁ := by
          simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(r, c), h1, rfl⟩
        rw [heq] at hmem
        simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨rc', hrc', hteq⟩ := hmem
        have hc1 := hcell_val f₁ hloc1.1 hloc1.2.2.1 (r, c) h1
        have hc2 := hcell_val f₂ hloc2.1 hloc2.2.2.1 rc' hrc'
        dsimp only at hc1
        have h1' : (toAB rc').1 = (toAB (r, c)).1 := congrArg Prod.fst hteq
        have h2' : (toAB rc').2 = (toAB (r, c)).2 := congrArg Prod.snd hteq
        have hr' : rc'.1 = r := Fin.ext (by omega)
        have hc' : rc'.2 = c := Fin.ext (by omega)
        rwa [← hr', ← hc']
      · intro h2
        have hmem : toAB (r, c) ∈ suppF f₂ := by
          simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(r, c), h2, rfl⟩
        rw [← heq] at hmem
        simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨rc', hrc', hteq⟩ := hmem
        have hc1 := hcell_val f₁ hloc1.1 hloc1.2.2.1 rc' hrc'
        have hc2 := hcell_val f₂ hloc2.1 hloc2.2.2.1 (r, c) h2
        dsimp only at hc2
        have h1' : (toAB rc').1 = (toAB (r, c)).1 := congrArg Prod.fst hteq
        have h2' : (toAB rc').2 = (toAB (r, c)).2 := congrArg Prod.snd hteq
        have hr' : rc'.1 = r := Fin.ext (by omega)
        have hc' : rc'.2 = c := Fin.ext (by omega)
        rwa [← hr', ← hc']
    have hl1 := hloc1.2.1 r c
    have hl2 := hloc2.2.1 r c
    omega
  · -- Surjectivity onto filtered frobSet
    intro F hF
    rw [Finset.mem_filter, mem_frobSet] at hF
    obtain ⟨⟨hFbd, hFchain⟩, hFw⟩ := hF
    let f : Frequencies ℓ n := fun r c =>
      if h : ∃ p ∈ F, (p.1 + 2 * j.val = r.val + p.2 + 1) ∧ (p.1 + p.2 = c.val) then
        ⟨1, by have := c.isLt; omega⟩
      else ⟨0, Nat.zero_lt_succ n⟩
    have hfval : ∀ r c, (f r c).val = 1 ↔
        ∃ p ∈ F, (p.1 + 2 * j.val = r.val + p.2 + 1) ∧ (p.1 + p.2 = c.val) := by
      intro r c
      simp only [f]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h0 => by simp at h0, fun hh => False.elim (h hh)⟩
    have hf0 : ∀ r c, (f r c).val ≤ 1 := by
      intro r c; simp only [f]; split_ifs <;> simp
    have hF_to_rc : ∀ p ∈ F, p.1 + p.2 < n ∧
        p.1 + 2 * j.val - (p.2 + 1) < 2 * ℓ - 1 ∧
        p.2 + 1 ≤ p.1 + 2 * j.val := by
      intro p hp
      have hbd := hFbd p hp
      have hple : p.1 + p.2 + 1 ≤ frobWeight F :=
        Finset.single_le_sum (f := fun q : ℕ × ℕ => q.1 + q.2 + 1) (fun _ _ => Nat.zero_le _) hp
      omega
    have hsupp : suppF f = F := by
      ext p
      simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rc, hrc, rfl⟩
        obtain ⟨q, hqF, hq1, hq2⟩ := (hfval rc.1 rc.2).mp hrc
        have hteq : toAB rc = q := by
          simp only [toAB]
          ext <;> omega
        rwa [hteq]
      · intro hpF
        have hrc := hF_to_rc p hpF
        let r : Row ℓ := ⟨p.1 + 2 * j.val - (p.2 + 1), hrc.2.1⟩
        let c : Fin n := ⟨p.1 + p.2, hrc.1⟩
        refine ⟨(r, c), ?_, ?_⟩
        · exact (hfval r c).mpr ⟨p, hpF, by simp [r]; omega, rfl⟩
        · simp only [toAB, r, c]
          ext <;> omega
    have hadm : admissible k f := by
      rw [admissible_iff_local hℓ hk hj1 hj0 f]
      refine ⟨?_, hf0, ?_, ?_⟩
      · intro r c hne
        by_contra hnz
        have h1 : (f r c).val = 1 := by have := hf0 r c; omega
        obtain ⟨p, _, hp1, hp2⟩ := (hfval r c).mp h1
        omega
      · intro r c h1
        obtain ⟨p, hpF, hp1, hp2⟩ := (hfval r c).mp h1
        have hpe : r.val % 2 = (c.val + 1) % 2 := by omega
        exact (bdry_iff_nonneg hℓ j r c.val hpe).mpr (by omega)
      · intro r₁ c₁ r₂ c₂ h1 h2 hne
        obtain ⟨p₁, hp₁F, hp1a, hp1b⟩ := (hfval r₁ c₁).mp h1
        obtain ⟨p₂, hp₂F, hp2a, hp2b⟩ := (hfval r₂ c₂).mp h2
        have hpne : p₁ ≠ p₂ := by
          intro heq; subst heq
          have hr : r₁ = r₂ := Fin.ext (by omega)
          have hc : c₁ = c₂ := Fin.ext (by omega)
          rw [hr, hc] at hne
          exact hne rfl
        rcases hFchain p₁ hp₁F p₂ hp₂F hpne with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    have hweight : (∑ r, ∑ c, (c.val + 1) * (f r c).val) = n := by
      have hprod :
          (∑ r : Row ℓ, ∑ c : Fin n, (c.val + 1) * (f r c).val) =
          ∑ rc ∈ (Finset.univ : Finset (Row ℓ × Fin n)).filter (fun rc => (f rc.1 rc.2).val = 1),
            (rc.2.val + 1) := by
        rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        dsimp only
        split_ifs with h1
        · rw [h1, mul_one]
        · have h0 : (f r c).val = 0 := by have := hf0 r c; omega
          rw [h0, mul_zero]
      have hnbij :
          (∑ rc ∈ (Finset.univ : Finset (Row ℓ × Fin n)).filter (fun rc => (f rc.1 rc.2).val = 1),
            (rc.2.val + 1)) = frobWeight F := by
        unfold frobWeight
        refine Finset.sum_nbij toAB ?_ ?_ ?_ ?_
        · intro rc hrc
          rw [← hsupp]
          exact Finset.mem_image_of_mem toAB hrc
        · intro rc₁ hrc₁ rc₂ hrc₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hrc₁ hrc₂
          obtain ⟨p₁, _, hp1a, hp1b⟩ := (hfval rc₁.1 rc₁.2).mp hrc₁
          obtain ⟨p₂, _, hp2a, hp2b⟩ := (hfval rc₂.1 rc₂.2).mp hrc₂
          have ht1 : toAB rc₁ = p₁ := by simp only [toAB]; ext <;> omega
          have ht2 : toAB rc₂ = p₂ := by simp only [toAB]; ext <;> omega
          rw [ht1, ht2] at heq
          subst heq
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro p hp
          rw [Finset.mem_coe, ← hsupp, Finset.mem_image] at hp
          obtain ⟨rc, hrc, rfl⟩ := hp
          exact ⟨rc, Finset.mem_coe.mpr hrc, rfl⟩
        · intro rc hrc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrc
          obtain ⟨p, _, hpa, hpb⟩ := (hfval rc.1 rc.2).mp hrc
          have ht : toAB rc = p := by simp only [toAB]; ext <;> omega
          rw [ht]; omega
      exact (hprod.trans hnbij).trans hFw
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hweight, hadm⟩, hsupp⟩

private lemma generatingSection_modEq_G {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {k : Fin (ℓ + 1) → ℕ} {j : Fin (ℓ + 1)}
    (hk : (∑ i, k i) = 1) (hj1 : k j = 1) (hj0 : ∀ i, i ≠ j → k i = 0)
    {N₀ M : ℕ} (hNM : N₀ ≤ M) :
    polyModEq N₀ (generatingSection k N₀)
      (G (2 - ((2 * j.val + 1 : ℕ) : ℤ)) (((2 * ℓ + 1 - 2 * j.val : ℕ) : ℤ) - 2) M M) := by
  intro t ht
  unfold generatingSection
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (N₀ + 1)) t, if_pos (Finset.mem_range.mpr (by omega))]
  exact partitionCount_eq_G_coeff hℓ hk hj1 hj0 (by omega)

end OMA.Proof_arxiv_2301_12484_R1_H1

theorem OMA.solution : OMA.R_arxiv_2301_12484_R1.H1 := by
  open OMA.S_arxiv_2301_12484 OMA.Proof_arxiv_2301_12484_R1_H1 in
  intro ℓ k hℓ hk
  obtain ⟨j, hj1, hj0⟩ := exists_unique_one_of_sum_eq_one hk
  have hjlt : j.val < ℓ + 1 := j.isLt
  let D : ℕ := ℓ + 1
  let P : ℕ := 2 * D
  let α : ℕ := 2 * ℓ + 1 - 2 * j.val
  let β : ℕ := 2 * j.val + 1
  let sh : ℤ := (ℓ : ℤ) - 2 * (j.val : ℤ)
  have hD : 2 ≤ D := by omega
  have hα : 1 ≤ α := by omega
  have hβ : 1 ≤ β := by omega
  have hadd : (α : ℤ) + β = 2 * D := by omega
  have hsub : (α : ℤ) - β = 2 * sh := by omega
  have hPeq : 2 * ℓ + 2 * ∑ i, k i = P := by omega
  let b : ℕ → ℤ := fun d =>
    (if P ∣ d then 0 else 1) - (if d % P = β % P then 1 else 0) -
      (if d % P = α % P then 1 else 0)
  refine ⟨b, ?_, ?_⟩
  · -- Periodicity of b with period 2 * ℓ + 2 * ∑ i, k i = P
    rw [hPeq]
    intro d
    simp only [b, Nat.dvd_add_self_right, Nat.add_mod_right]
  · -- Coefficient identity in every degree N₀
    intro N₀
    let F_all : Polynomial ℤ := ∏ d ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ d)
    let M : ℕ := (N₀ + 1) * (2 * D + 1) + α + 1
    let theta : Polynomial ℤ :=
      ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, signInt n * Polynomial.X ^ (E D sh n).toNat
    let e_JTP : ℕ → ℕ := fun d =>
      (if 2 * D ∣ d then 1 else 0) + (if d % (2 * D) = β then 1 else 0) +
        (if d % (2 * D) = α then 1 else 0)
    have hNM : N₀ ≤ M := by dsimp only [M]; nlinarith
    have h1 : polyModEq N₀ (generatingSection k N₀) (G (2 - (β : ℤ)) ((α : ℤ) - 2) M M) :=
      generatingSection_modEq_G hℓ hk hj1 hj0 hNM
    have h2 : G (2 - (β : ℤ)) ((α : ℤ) - 2) M M = R D sh α M M :=
      G_eq_R hD hα hβ hadd hsub (M + M) M M rfl (by omega) (by omega)
    have h3 : polyModEq N₀ (R D sh α M M * F_all) theta :=
      R_mul_prod_modEq hD hα hβ hadd hsub N₀
    have h4 : polyModEq N₀ theta (factors N₀ e_JTP) :=
      jtp_modEq hD hα hβ hadd hsub N₀
    have h5 : polyModEq N₀ (generatingSection k N₀ * F_all) (factors N₀ e_JTP) := by
      refine polyModEq_trans ?_ (polyModEq_trans h3 h4)
      rw [← h2]
      exact polyModEq_mul h1 (polyModEq_refl N₀ F_all)
    have hF_all : F_all = factors N₀ (fun _ => 1) := by
      unfold factors; simp [F_all]
    have hexp_eq :
        factors N₀ e_JTP * factors N₀ (fun d => (b d).toNat) =
          F_all * factors N₀ (fun d => (-(b d)).toNat) := by
      rw [hF_all, ← factors_add, ← factors_add]
      unfold factors
      refine Finset.prod_congr rfl fun d _ => ?_
      congr 1
      have hαm : α % P = α := Nat.mod_eq_of_lt (by omega)
      have hβm : β % P = β := Nat.mod_eq_of_lt (by omega)
      change e_JTP d + (b d).toNat = 1 + (-(b d)).toNat
      simp only [e_JTP, b, hαm, hβm]
      change (if P ∣ d then 1 else 0) + (if d % P = β then 1 else 0) +
          (if d % P = α then 1 else 0) +
          ((if P ∣ d then (0 : ℤ) else 1) - (if d % P = β then 1 else 0) -
            (if d % P = α then 1 else 0)).toNat =
        1 + (-((if P ∣ d then (0 : ℤ) else 1) - (if d % P = β then 1 else 0) -
            (if d % P = α then 1 else 0))).toNat
      by_cases hd0 : P ∣ d
      · have hmod0 : d % P = 0 := Nat.dvd_iff_mod_eq_zero.mp hd0
        have hneβ : d % P ≠ β := by omega
        have hneα : d % P ≠ α := by omega
        simp [hd0, hneβ, hneα]
      · simp only [hd0, ↓reduceIte]
        split_ifs <;> omega
    have h6 :
        polyModEq N₀
          (generatingSection k N₀ * factors N₀ (fun d => (b d).toNat) * F_all)
          (factors N₀ (fun d => (-(b d)).toNat) * F_all) := by
      have hm := polyModEq_mul h5 (polyModEq_refl N₀ (factors N₀ (fun d => (b d).toNat)))
      rw [hexp_eq] at hm
      have hl :
          generatingSection k N₀ * factors N₀ (fun d => (b d).toNat) * F_all =
            generatingSection k N₀ * F_all * factors N₀ (fun d => (b d).toNat) := by ring
      have hr :
          factors N₀ (fun d => (-(b d)).toNat) * F_all =
            F_all * factors N₀ (fun d => (-(b d)).toNat) := by ring
      rw [hl, hr]
      exact hm
    have h7 :
        polyModEq N₀
          (generatingSection k N₀ * factors N₀ (fun d => (b d).toNat))
          (factors N₀ (fun d => (-(b d)).toNat)) :=
      polyModEq_cancel_right coeff_zero_prod_one_sub_X_pow h6
    exact h7 N₀ le_rfl
