-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2611_01439_R1
import Mathlib

private lemma hasFiltration_annihilates {R : Type*} [CommRing R]
    {x : Fin 1 → R} {m : ℕ}
    {J : Fin (m + 1) → Ideal R}
    (hJstep : ∀ i : Fin m, ∃ a : R,
      J i.succ = J i.castSucc ⊔ Ideal.span {a} ∧ ∀ k, x k * a ∈ J i.castSucc) :
    ∀ (i : ℕ) (hi : i ≤ m), ∀ y ∈ J ⟨i, Nat.lt_succ_of_le hi⟩, x 0 ^ i * y ∈ J 0 := by
  intro i
  induction i with
  | zero =>
    intro _ y hy
    simpa using hy
  | succ i ih =>
    intro hi y hy
    have hilt : i < m := Nat.lt_of_succ_le hi
    let idx : Fin m := ⟨i, hilt⟩
    obtain ⟨a, ha_eq, ha_ann⟩ := hJstep idx
    have hy' : y ∈ J idx.castSucc ⊔ Ideal.span {a} := ha_eq ▸ hy
    rw [Submodule.mem_sup] at hy'
    obtain ⟨z, hz, w, hw, rfl⟩ := hy'
    rw [Ideal.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    have hxy : x 0 * (z + a * r) ∈ J idx.castSucc := by
      have h1 : x 0 * z ∈ J idx.castSucc := Ideal.mul_mem_left _ _ hz
      have h2 : x 0 * (a * r) ∈ J idx.castSucc := by
        rw [← mul_assoc]
        exact Ideal.mul_mem_right _ _ (ha_ann 0)
      rw [mul_add]
      exact (J idx.castSucc).add_mem h1 h2
    have hpow : x 0 ^ (i + 1) * (z + a * r) = x 0 ^ i * (x 0 * (z + a * r)) := by
      rw [pow_succ, mul_assoc]
    rw [hpow]
    exact ih (Nat.le_of_succ_le hi) _ hxy

theorem OMA.solution : OMA.R_arxiv_2611_01439_R1.H1 := by
  intro R _ _ _ x hdim hrad t ht
  refine ⟨OMA.R_arxiv_2611_01439_R1.hasFiltration_pow x ht, ?_⟩
  intro m hm
  rw [pow_one]
  by_contra hlt
  have hmt : m < t := Nat.lt_of_not_le hlt
  obtain ⟨J, hJ0, hJlast, hJstep⟩ := hm
  have hxpow_mem : x 0 ^ m ∈ Ideal.span {x 0 ^ t} := by
    have h1 : (1 : R) ∈ J ⟨m, Nat.lt_succ_self m⟩ := by
      change (1 : R) ∈ J (Fin.last m)
      rw [hJlast]
      exact Submodule.mem_top
    have hmem := hasFiltration_annihilates hJstep m le_rfl 1 h1
    rw [mul_one, hJ0] at hmem
    have hrange : Set.range (fun i : Fin 1 => x i ^ t) = {x 0 ^ t} := by
      ext z
      simp [Fin.exists_fin_one, eq_comm]
    rwa [hrange] at hmem
  rw [Ideal.mem_span_singleton] at hxpow_mem
  obtain ⟨r, hr⟩ := hxpow_mem
  have hzero : x 0 ^ m * (1 - x 0 ^ (t - m) * r) = 0 := by
    have htsplit : x 0 ^ m * x 0 ^ (t - m) = x 0 ^ t := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hmt)]
    calc x 0 ^ m * (1 - x 0 ^ (t - m) * r)
        = x 0 ^ m - (x 0 ^ m * x 0 ^ (t - m)) * r := by ring
      _ = x 0 ^ m - x 0 ^ t * r := by rw [htsplit]
      _ = 0 := by rw [← hr, sub_self]
  have hx0_max : x 0 ∈ IsLocalRing.maximalIdeal R := by
    rw [← hrad]
    exact Ideal.le_radical (Ideal.subset_span ⟨0, rfl⟩)
  have hterm_max : x 0 ^ (t - m) * r ∈ IsLocalRing.maximalIdeal R := by
    have hpow_max : x 0 ^ (t - m) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hx0_max (t - m))
    exact Ideal.mul_mem_right _ _ hpow_max
  have hunit : IsUnit (1 - x 0 ^ (t - m) * r) := by
    have hsum : x 0 ^ (t - m) * r + (1 - x 0 ^ (t - m) * r) = 1 := by ring
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu | hu
    · exact absurd hu ((IsLocalRing.mem_maximalIdeal _).mp hterm_max)
    · exact hu
  have hxpow_zero : x 0 ^ m = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have hmul : x 0 ^ m * (u : R) = 0 := by rwa [hu]
    calc x 0 ^ m = x 0 ^ m * (u : R) * (u⁻¹ : Rˣ) := by simp [mul_assoc]
      _ = 0 * (u⁻¹ : Rˣ) := by rw [hmul]
      _ = 0 := zero_mul _
  have hprime_eq : ∀ P : PrimeSpectrum R, P.asIdeal = IsLocalRing.maximalIdeal R := by
    intro P
    refine le_antisymm (IsLocalRing.le_maximalIdeal P.isPrime.ne_top) ?_
    rw [← hrad, P.isPrime.radical_le_iff, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    have hmem : x 0 ^ m ∈ P.asIdeal := by
      rw [hxpow_zero]
      exact P.asIdeal.zero_mem
    exact P.isPrime.mem_of_pow_mem m hmem
  have hsub : Subsingleton (PrimeSpectrum R) :=
    ⟨fun P Q => PrimeSpectrum.ext ((hprime_eq P).trans (hprime_eq Q).symm)⟩
  have hdim0 : ringKrullDim R ≤ 0 := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    change ((⨆ l : LTSeries (PrimeSpectrum R), (l.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
      ((0 : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe]
    refine iSup_le fun l => ?_
    have hlen : l.length = 0 := by
      by_contra hne
      have hpos : 0 < l.length := Nat.pos_of_ne_zero hne
      have hlt : l ⟨0, Nat.lt_succ_of_lt hpos⟩ < l ⟨1, Nat.succ_lt_succ hpos⟩ :=
        l.strictMono (show (⟨0, Nat.lt_succ_of_lt hpos⟩ : Fin (l.length + 1)) <
          ⟨1, Nat.succ_lt_succ hpos⟩ by simp [Fin.lt_def])
      exact ne_of_lt hlt (Subsingleton.elim _ _)
    simp [hlen]
  rw [hdim] at hdim0
  exact absurd hdim0 (by decide)
