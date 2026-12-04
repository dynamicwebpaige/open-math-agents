-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2611_01439
import Mathlib

namespace OMA.R_arxiv_2611_01439_R1

open OMA.S_arxiv_2611_01439 (HasFiltration)

/-- The Q-sequence conjecture in Krull dimension 1 over every 1-dimensional Noetherian local ring. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : Fin 1 → R),
    ringKrullDim R = (1 : WithBot ℕ∞) →
    (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    ∀ t : ℕ, 0 < t → IsLeast {m : ℕ | OMA.S_arxiv_2611_01439.HasFiltration x t m} (t ^ 1)

/-- The Q-sequence lower bound in Krull dimension at least 2 and exponent at least 2. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (d : ℕ) (x : Fin d → R),
    2 ≤ d →
    ringKrullDim R = (d : WithBot ℕ∞) →
    (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    ∀ t : ℕ, 2 ≤ t → ∀ m : ℕ, OMA.S_arxiv_2611_01439.HasFiltration x t m → t ^ d ≤ m

/-- Universal monomial filtration upper bound: every d-tuple in every commutative ring admits
a filtration of length t ^ d for every t > 0. -/
theorem hasFiltration_pow {R : Type*} [CommRing R] :
    ∀ {d : ℕ} (x : Fin d → R) {t : ℕ}, 0 < t → HasFiltration x t (t ^ d) := by
  intro d
  induction d with
  | zero =>
    intro x t _
    refine ⟨fun j => if j.val = 0 then ⊥ else ⊤, ?_, ?_, ?_⟩
    · simp [Set.range_eq_empty]
    · simp
    · intro i
      refine ⟨1, ?_, fun k => Fin.elim0 k⟩
      simp only [Ideal.span_singleton_one, sup_top_eq, Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
  | succ d ih =>
    intro x t ht
    let x' : Fin d → R := fun k => x k.castSucc
    let y : R := x (Fin.last d)
    obtain ⟨J, hJ0, hJlast, hJstep⟩ := ih x' ht
    choose a ha_eq ha_ann using hJstep
    let M : ℕ := t ^ d
    have hMpos : 0 < M := pow_pos ht d
    let I0 : Ideal R := Ideal.span (Set.range (fun k : Fin d => x' k ^ t))
    have hJ0_eq : J 0 = I0 := hJ0
    have hK_pow_eq : t ^ (d + 1) = M * t := pow_succ t d
    have hrange_succ :
        Ideal.span (Set.range (fun k : Fin (d + 1) => x k ^ t)) = I0 ⊔ Ideal.span {y ^ t} := by
      rw [← Ideal.span_union]
      congr 1
      ext z
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun j => Or.inl ⟨j, rfl⟩) k
        exact Or.inr rfl
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, rfl⟩
        · exact ⟨Fin.last d, rfl⟩
    let K : Fin (M * t + 1) → Ideal R := fun n =>
      if _ : n.val < M * t then
        I0 ⊔ Ideal.span {y ^ (t - n.val / M)} ⊔
          (Ideal.span {y ^ (t - 1 - n.val / M)} *
            J ⟨n.val % M, Nat.lt_succ_of_lt (Nat.mod_lt _ hMpos)⟩)
      else
        ⊤
    rw [hK_pow_eq]
    refine ⟨K, ?_, ?_, ?_⟩
    · have h0lt : 0 < M * t := Nat.mul_pos hMpos ht
      simp only [K, Fin.val_zero, h0lt, dite_true, Nat.zero_div, Nat.sub_zero, Nat.zero_mod]
      rw [hrange_succ]
      have hJ0_idx : (⟨0, Nat.lt_succ_of_lt (Nat.mod_lt 0 hMpos)⟩ : Fin (M + 1)) = 0 := rfl
      rw [hJ0_idx, hJ0_eq, sup_eq_left]
      exact Ideal.mul_le_right.trans le_sup_left
    · simp [K]
    · intro n
      have hn : n.val < M * t := n.isLt
      let r : ℕ := n.val / M
      let i : ℕ := n.val % M
      have hr : r < t := Nat.div_lt_of_lt_mul hn
      have hi : i < M := Nat.mod_lt n.val hMpos
      have hdecomp : M * r + i = n.val := Nat.div_add_mod n.val M
      let idx : Fin M := ⟨i, hi⟩
      let b : R := y ^ (t - 1 - r) * a idx
      refine ⟨b, ?_, ?_⟩
      · have hKn : K n.castSucc =
            I0 ⊔ Ideal.span {y ^ (t - r)} ⊔
              (Ideal.span {y ^ (t - 1 - r)} * J idx.castSucc) := by
          simp [K, hn, r, i, idx]
        have hstep_sup : K n.castSucc ⊔ Ideal.span {b} =
            I0 ⊔ Ideal.span {y ^ (t - r)} ⊔
              (Ideal.span {y ^ (t - 1 - r)} * J idx.succ) := by
          rw [hKn, ha_eq idx, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, sup_assoc]
        rw [hstep_sup]
        by_cases hi1 : i + 1 < M
        · have hn1 : n.val + 1 < M * t := by
            have hle : M * r + M ≤ M * t := by
              simpa [mul_add, mul_one] using Nat.mul_le_mul_left M hr
            omega
          have hdiv : (n.val + 1) / M = r := by
            have h1 : n.val + 1 = i + 1 + M * r := by omega
            rw [h1, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hi1, zero_add]
          have hmod : (n.val + 1) % M = i + 1 := by
            have h1 : n.val + 1 = i + 1 + M * r := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi1]
          simp only [K, Fin.val_succ, hn1, dite_true, hdiv, hmod]
          rfl
        · have hi_eq : i + 1 = M := by omega
          have hJsucc_top : J idx.succ = ⊤ := by
            have : idx.succ = Fin.last M := Fin.ext hi_eq
            rw [this, hJlast]
          rw [hJsucc_top, Ideal.mul_top]
          have hpow_le : Ideal.span {y ^ (t - r)} ≤ Ideal.span {y ^ (t - 1 - r)} := by
            rw [Ideal.span_singleton_le_span_singleton]
            refine ⟨y, ?_⟩
            rw [mul_comm, ← pow_succ']
            congr 1
            omega
          have hsimp_rhs :
              I0 ⊔ Ideal.span {y ^ (t - r)} ⊔ Ideal.span {y ^ (t - 1 - r)} =
                I0 ⊔ Ideal.span {y ^ (t - 1 - r)} := by
            rw [sup_assoc, sup_eq_right.mpr hpow_le]
          rw [hsimp_rhs]
          by_cases hr1 : r + 1 < t
          · have hn1_eq : n.val + 1 = M * (r + 1) := by
              calc n.val + 1 = M * r + (i + 1) := by omega
                _ = M * r + M := by rw [hi_eq]
                _ = M * (r + 1) := by ring
            have hn1 : n.val + 1 < M * t := by
              rw [hn1_eq]
              exact Nat.mul_lt_mul_of_pos_left hr1 hMpos
            have hdiv : (n.val + 1) / M = r + 1 := by
              rw [hn1_eq, Nat.mul_div_right _ hMpos]
            have hmod : (n.val + 1) % M = 0 := by
              rw [hn1_eq, Nat.mul_mod_right]
            simp only [K, Fin.val_succ, hn1, dite_true, hdiv]
            rw [show (⟨(n.val + 1) % M, Nat.lt_succ_of_lt (Nat.mod_lt (n.val + 1) hMpos)⟩ : Fin (M + 1)) = 0 by
              ext; exact hmod]
            rw [hJ0_eq, show t - (r + 1) = t - 1 - r by omega, sup_eq_left]
            exact Ideal.mul_le_right.trans le_sup_left
          · have hr_eq : r + 1 = t := by omega
            have hn1_eq : n.val + 1 = M * t := by
              calc n.val + 1 = M * r + (i + 1) := by omega
                _ = M * r + M := by rw [hi_eq]
                _ = M * (r + 1) := by ring
                _ = M * t := by rw [hr_eq]
            have hnotlt : ¬ (n.val + 1 < M * t) := by omega
            simp only [K, Fin.val_succ, hnotlt, dite_false]
            have hexp : t - 1 - r = 0 := by omega
            rw [hexp, pow_zero, Ideal.span_singleton_one, sup_top_eq]
      · intro k
        have hKn : K n.castSucc =
            I0 ⊔ Ideal.span {y ^ (t - r)} ⊔
              (Ideal.span {y ^ (t - 1 - r)} * J idx.castSucc) := by
          simp [K, hn, r, i, idx]
        rw [hKn]
        refine Fin.lastCases ?_ ?_ k
        · change y * (y ^ (t - 1 - r) * a idx) ∈ _
          have hy : y * (y ^ (t - 1 - r) * a idx) = a idx * y ^ (t - r) := by
            rw [← mul_assoc, ← pow_succ', show t - 1 - r + 1 = t - r by omega, mul_comm]
          rw [hy]
          exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
        · intro j
          change x' j * (y ^ (t - 1 - r) * a idx) ∈ _
          have hx : x' j * (y ^ (t - 1 - r) * a idx) = y ^ (t - 1 - r) * (x' j * a idx) := by ring
          rw [hx]
          exact Ideal.mem_sup_right
            (Ideal.mul_mem_mul (Ideal.subset_span rfl) (ha_ann idx j))

private lemma le_of_hasFiltration_zero_dim {R : Type*} [CommRing R] [IsLocalRing R]
    (x : Fin 0 → R) {t m : ℕ} (h : HasFiltration x t m) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨J, hJ0, hJlast, _⟩ := h
  have h0last : (0 : Fin 1) = Fin.last 0 := rfl
  have hbot : (⊥ : Ideal R) = ⊤ := by
    calc (⊥ : Ideal R) = Ideal.span (Set.range (fun i : Fin 0 => x i ^ t)) := by
            simp [Set.range_eq_empty]
      _ = J 0 := hJ0.symm
      _ = J (Fin.last 0) := by rw [h0last]
      _ = ⊤ := hJlast
  exact bot_ne_top hbot

private lemma le_of_hasFiltration_one {R : Type*} [CommRing R] [IsLocalRing R]
    {d : ℕ} (x : Fin d → R)
    (hrad : (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R)
    {m : ℕ} (h : HasFiltration x 1 m) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨J, hJ0, hJlast, _⟩ := h
  have h0last : (0 : Fin 1) = Fin.last 0 := rfl
  have hspan_top : Ideal.span (Set.range x) = ⊤ := by
    calc Ideal.span (Set.range x)
        = Ideal.span (Set.range (fun i => x i ^ 1)) := by simp
      _ = J 0 := hJ0.symm
      _ = J (Fin.last 0) := by rw [h0last]
      _ = ⊤ := hJlast
  have hmax_top : IsLocalRing.maximalIdeal R = ⊤ := by
    rw [← hrad, hspan_top, Ideal.radical_top]
  exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top hmax_top

private lemma hasFiltration_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {d : ℕ} {x : Fin d → R} {t m : ℕ}
    (h : HasFiltration x t m) : HasFiltration (f ∘ x) t m := by
  obtain ⟨J, hJ0, hJlast, hJstep⟩ := h
  refine ⟨fun i => (J i).map f, ?_, ?_, ?_⟩
  · dsimp only
    rw [hJ0, Ideal.map_span]
    congr 1
    ext z
    simp [map_pow]
  · dsimp only
    rw [hJlast, Ideal.map_top]
  · intro i
    obtain ⟨a, ha_eq, ha_ann⟩ := hJstep i
    refine ⟨f a, ?_, ?_⟩
    · dsimp only
      rw [ha_eq, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    · intro k
      change f (x k) * f a ∈ (J i.castSucc).map f
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f (ha_ann k)

private lemma countable_subring_closure {R : Type*} [CommRing R] {s : Set R}
    (hs : s.Countable) : (Subring.closure s : Set R).Countable := by
  let T : ℕ → Set R := Nat.rec (s ∪ {0, 1}) fun _ prev =>
    prev ∪
    ((fun p : R × R => p.1 + p.2) '' (prev ×ˢ prev)) ∪
    ((fun p : R × R => p.1 * p.2) '' (prev ×ˢ prev)) ∪
    ((fun a : R => -a) '' prev)
  have hT_cnt : ∀ n : ℕ, (T n).Countable := by
    intro n
    induction n with
    | zero => exact hs.union (Set.to_countable _)
    | succ n ih =>
      exact ((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union (ih.image _)
  have hT_mono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  let U : Subring R :=
    { carrier := ⋃ n : ℕ, T n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
        let n := max na nb
        refine Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨(a, b),
          ⟨hT_mono (le_max_left na nb) hna, hT_mono (le_max_right na nb) hnb⟩, rfl⟩))⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
        let n := max na nb
        refine Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨(a, b),
          ⟨hT_mono (le_max_left na nb) hna, hT_mono (le_max_right na nb) hnb⟩, rfl⟩)⟩
      neg_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩ }
  have hle : Subring.closure s ≤ U := by
    rw [Subring.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (Set.countable_iUnion hT_cnt).mono hle

private lemma homogeneousComponent_mul_of_isHomogeneous {σ R : Type*} [DecidableEq σ]
    [CommSemiring R] {p q : MvPolynomial σ R} {d k : ℕ} (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent k (p * q) =
      if d ≤ k then MvPolynomial.homogeneousComponent (k - d) p * q else 0 := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hdk : d ≤ k <;> by_cases hα : α.degree = k
  · simp only [hdk, hα, ite_true]
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hxq : MvPolynomial.coeff x.2 q = 0
    · simp [hxq]
    · have hx2 : x.2.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hq hxq
      have hsum : x.1.degree + x.2.degree = α.degree := by
        have hadd : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [← hadd, map_add]
      have hx1 : x.1.degree = k - d := by omega
      simp [hx1]
  · simp only [hdk, hα, ite_true, ite_false]
    rw [MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hx1
    · by_cases hxq : MvPolynomial.coeff x.2 q = 0
      · simp [hxq]
      · have hx2 : x.2.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact hq hxq
        have hsum : x.1.degree + x.2.degree = α.degree := by
          have hadd : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          rw [← hadd, map_add]
        exact absurd (by omega : α.degree = k) hα
    · simp
  · simp only [hdk, hα, ite_true, ite_false, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hxq : MvPolynomial.coeff x.2 q = 0
    · simp [hxq]
    · have hx2 : x.2.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hq hxq
      have hsum : x.1.degree + x.2.degree = α.degree := by
        have hadd : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [← hadd, map_add]
      omega
  · simp [hdk, hα]

private lemma isNoetherianRing_of_isAdicComplete {A : Type*} [CommRing A]
    (I : Ideal A) (hfg : I.FG) [IsNoetherianRing (A ⧸ I)] [IsAdicComplete I A] :
    IsNoetherianRing A := by
  classical
  obtain ⟨s0, hs0⟩ := hfg
  let r : ℕ := s0.card
  let m : Fin r → A := fun i => (s0.equivFin.symm i).1
  have hm_span : Ideal.span (Set.range m) = I := by
    rw [← hs0]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, m]
    constructor
    · rintro ⟨i, rfl⟩
      exact (s0.equivFin.symm i).2
    · intro hx
      exact ⟨s0.equivFin ⟨x, hx⟩, by simp⟩
  have hm_mem : ∀ i : Fin r, m i ∈ I := fun i => hm_span ▸ Ideal.subset_span ⟨i, rfl⟩
  let π : MvPolynomial (Fin r) A →+* MvPolynomial (Fin r) (A ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  let ev : MvPolynomial (Fin r) A →+* A := MvPolynomial.eval m
  have hprod_pow : ∀ (α : Fin r →₀ ℕ), (∏ i ∈ α.support, m i ^ α i) ∈ I ^ α.degree := by
    intro α
    have hdeg_eq : α.degree = ∑ i ∈ α.support, α i := by
      simp [Finsupp.degree_apply]
    rw [hdeg_eq]
    induction α.support using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hm_mem a) (α a)) ih
  have hev_pow : ∀ {n : ℕ} {F : MvPolynomial (Fin r) A},
      F.IsHomogeneous n → ev F ∈ I ^ n := by
    intro n F hF
    rw [MvPolynomial.as_sum F, map_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [MvPolynomial.eval_monomial]
    have hdeg : α.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hα)
    rw [← hdeg]
    exact Ideal.mul_mem_left _ _ (hprod_pow α)
  have hev_sub : ∀ {n : ℕ} {F1 F2 : MvPolynomial (Fin r) A},
      F1.IsHomogeneous n → F2.IsHomogeneous n → π F1 = π F2 → ev F1 - ev F2 ∈ I ^ (n + 1) := by
    intro n F1 F2 hF1 hF2 hπ
    have hF : (F1 - F2).IsHomogeneous n := hF1.sub hF2
    have hπ0 : π (F1 - F2) = 0 := by rw [map_sub, hπ, sub_self]
    rw [← map_sub, MvPolynomial.as_sum (F1 - F2), map_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [MvPolynomial.eval_monomial]
    have hdeg : α.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hα)
    have hcoeff : MvPolynomial.coeff α (F1 - F2) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h0 : MvPolynomial.coeff α (π (F1 - F2)) = 0 := by rw [hπ0, MvPolynomial.coeff_zero]
      rwa [MvPolynomial.coeff_map] at h0
    rw [pow_succ', ← hdeg]
    exact Ideal.mul_mem_mul hcoeff (hprod_pow α)
  have hex_ev : ∀ (n : ℕ) (x : A), x ∈ I ^ n →
      ∃ F : MvPolynomial (Fin r) A, F.IsHomogeneous n ∧ ev F = x := by
    intro n
    induction n with
    | zero =>
      intro x _
      exact ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C _ x, MvPolynomial.eval_C _⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        obtain ⟨F, hF, rfl⟩ := ih a ha
        rw [← hm_span, Ideal.mem_span_range_iff_exists_fun] at hb
        obtain ⟨c, rfl⟩ := hb
        let G : MvPolynomial (Fin r) A := ∑ i : Fin r, MvPolynomial.C (c i) * MvPolynomial.X i
        have hG : G.IsHomogeneous 1 := by
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
          simpa using (MvPolynomial.isHomogeneous_C (Fin r) (c i)).mul (MvPolynomial.isHomogeneous_X A i)
        have hevG : ev G = ∑ i : Fin r, c i * m i := by
          simp [G, ev, map_sum, map_mul]
        exact ⟨F * G, hF.mul hG, by rw [map_mul, hevG]⟩
      · intro a b ⟨F1, hF1, he1⟩ ⟨F2, hF2, he2⟩
        exact ⟨F1 + F2, hF1.add hF2, by rw [map_add, he1, he2]⟩
  have hex_lift : ∀ {n : ℕ} (f : MvPolynomial (Fin r) (A ⧸ I)),
      f.IsHomogeneous n → ∃ F : MvPolynomial (Fin r) A, F.IsHomogeneous n ∧ π F = f := by
    intro n f hf
    let liftCoeff : (Fin r →₀ ℕ) → A := fun α =>
      Classical.choose (Ideal.Quotient.mk_surjective (MvPolynomial.coeff α f))
    have hliftCoeff : ∀ α, Ideal.Quotient.mk I (liftCoeff α) = MvPolynomial.coeff α f := fun α =>
      Classical.choose_spec (Ideal.Quotient.mk_surjective (MvPolynomial.coeff α f))
    let F : MvPolynomial (Fin r) A := ∑ α ∈ f.support, MvPolynomial.monomial α (liftCoeff α)
    refine ⟨F, ?_, ?_⟩
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
      have hdeg : α.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact hf (MvPolynomial.mem_support_iff.mp hα)
      exact MvPolynomial.isHomogeneous_monomial (liftCoeff α) hdeg
    · simp only [F, π, map_sum, MvPolynomial.map_monomial, hliftCoeff]
      exact (MvPolynomial.as_sum f).symm
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let S : Set (MvPolynomial (Fin r) (A ⧸ I)) :=
    {f | ∃ n : ℕ, ∃ F : MvPolynomial (Fin r) A, F.IsHomogeneous n ∧ π F = f ∧ ev F ∈ J}
  have hSfg : (Ideal.span S).FG := IsNoetherian.noetherian (Ideal.span S)
  obtain ⟨T0, hT0⟩ := hSfg
  have hT0_sub : ∀ p ∈ T0, ∃ U : Finset (MvPolynomial (Fin r) (A ⧸ I)),
      (U : Set (MvPolynomial (Fin r) (A ⧸ I))) ⊆ S ∧
      p ∈ Ideal.span (U : Set (MvPolynomial (Fin r) (A ⧸ I))) := by
    intro p hp
    have hpS : p ∈ Ideal.span S := by
      rw [← hT0]
      exact Ideal.subset_span hp
    exact Submodule.mem_span_finite_of_mem_span hpS
  choose U hU_sub hU_mem using hT0_sub
  let T : Finset (MvPolynomial (Fin r) (A ⧸ I)) := T0.attach.biUnion (fun p => U p.1 p.2)
  have hT_sub : (T : Set (MvPolynomial (Fin r) (A ⧸ I))) ⊆ S := by
    intro p hp
    simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    exact hU_sub q hq hqp
  have hT_span : Ideal.span (T : Set (MvPolynomial (Fin r) (A ⧸ I))) = Ideal.span S := by
    refine le_antisymm (Ideal.span_mono hT_sub) ?_
    rw [← hT0, Ideal.span_le]
    intro p hp
    have hUle : Ideal.span (U p hp : Set (MvPolynomial (Fin r) (A ⧸ I))) ≤
        Ideal.span (T : Set (MvPolynomial (Fin r) (A ⧸ I))) := by
      refine Ideal.span_mono ?_
      intro q hq
      simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨p, hp, hq⟩
    exact hUle (hU_mem p hp)
  have hT_wit : ∀ s : T, ∃ n : ℕ, ∃ F : MvPolynomial (Fin r) A,
      F.IsHomogeneous n ∧ π F = s.1 ∧ ev F ∈ J := fun s => hT_sub s.2
  choose ds hds_wit using hT_wit
  choose Fs hFs_hom hFs_map hFs_mem using hds_wit
  let g : T → A := fun s => ev (Fs s)
  have hJ_eq : J = Ideal.span (Set.range g) := by
    refine le_antisymm ?_ ?_
    · intro x hxJ
      have hstep_ex : ∀ k : ℕ, ∀ (a : T → A),
          x - ∑ s : T, a s * g s ∈ I ^ k →
          ∃ δ : T → A,
            (∀ s : T, (ds s ≤ k → δ s ∈ I ^ (k - ds s)) ∧ (k < ds s → δ s = 0)) ∧
            x - ∑ s : T, (a s + δ s) * g s ∈ I ^ (k + 1) := by
        intro k a ha
        let rk : A := x - ∑ s : T, a s * g s
        have hrkJ : rk ∈ J := by
          refine J.sub_mem hxJ (Submodule.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (hFs_mem s))
        obtain ⟨G, hG_hom, hG_ev⟩ := hex_ev k rk ha
        have hπG_mem : π G ∈ Ideal.span (Set.range (fun s : T => s.1)) := by
          have hrangeT : Set.range (fun s : T => s.1) =
              (T : Set (MvPolynomial (Fin r) (A ⧸ I))) := Subtype.range_coe
          rw [hrangeT, hT_span]
          exact Ideal.subset_span ⟨k, G, hG_hom, rfl, hG_ev.symm ▸ hrkJ⟩
        rw [Ideal.mem_span_range_iff_exists_fun] at hπG_mem
        obtain ⟨p, hp⟩ := hπG_mem
        have hπG_hom : (π G).IsHomogeneous k := hG_hom.map (Ideal.Quotient.mk I)
        have hcomp : π G = ∑ s : T,
            if ds s ≤ k then MvPolynomial.homogeneousComponent (k - ds s) (p s) * s.1 else 0 := by
          have h1 : MvPolynomial.homogeneousComponent k (π G) = π G :=
            MvPolynomial.homogeneousComponent_eq_self hπG_hom
          rw [← h1, ← hp, map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hs_hom : s.1.IsHomogeneous (ds s) := by
            rw [← hFs_map s]
            exact (hFs_hom s).map (Ideal.Quotient.mk I)
          exact homogeneousComponent_mul_of_isHomogeneous hs_hom
        have hQ_ex : ∀ s : T, ∃ Q : MvPolynomial (Fin r) A,
            (∀ _ : ds s ≤ k, Q.IsHomogeneous (k - ds s) ∧
              π Q = MvPolynomial.homogeneousComponent (k - ds s) (p s)) ∧
            (k < ds s → Q = 0) := by
          intro s
          by_cases hle : ds s ≤ k
          · obtain ⟨Q, hQhom, hQmap⟩ := hex_lift
              (MvPolynomial.homogeneousComponent (k - ds s) (p s))
              (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
            exact ⟨Q, fun _ => ⟨hQhom, hQmap⟩, fun hlt => absurd hle (not_le.mpr hlt)⟩
          · exact ⟨0, fun h => absurd h hle, fun _ => rfl⟩
        choose Q hQ_le hQ_gt using hQ_ex
        refine ⟨fun s => ev (Q s), ?_, ?_⟩
        · intro s
          constructor
          · intro hle
            exact hev_pow (hQ_le s hle).1
          · intro hlt
            dsimp only
            rw [hQ_gt s hlt, map_zero]
        · let H : MvPolynomial (Fin r) A := ∑ s : T, Q s * Fs s
          have hH_hom : H.IsHomogeneous k := by
            refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ => ?_
            by_cases hle : ds s ≤ k
            · have hmul := (hQ_le s hle).1.mul (hFs_hom s)
              rwa [Nat.sub_add_cancel hle] at hmul
            · rw [hQ_gt s (not_le.mp hle), zero_mul]
              exact MvPolynomial.isHomogeneous_zero _ _ _
          have hπH : π H = π G := by
            rw [hcomp]
            simp only [H, map_sum, map_mul, hFs_map]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hle : ds s ≤ k
            · simp [hle, (hQ_le s hle).2]
            · simp [hle, hQ_gt s (not_le.mp hle)]
          have hdiff : ev G - ev H ∈ I ^ (k + 1) := hev_sub hG_hom hH_hom hπH.symm
          have heq : x - ∑ s : T, (a s + ev (Q s)) * g s = ev G - ev H := by
            rw [hG_ev]
            simp only [rk, H, map_sum, map_mul, g, add_mul, Finset.sum_add_distrib]
            abel
          rwa [heq]
      let seq : (k : ℕ) → {a : T → A // x - ∑ s : T, a s * g s ∈ I ^ k} :=
        Nat.rec ⟨fun _ => 0, by simp⟩ fun k prev =>
          let δ := Classical.choose (hstep_ex k prev.1 prev.2)
          ⟨fun s => prev.1 s + δ s, (Classical.choose_spec (hstep_ex k prev.1 prev.2)).2⟩
      have hseq_step : ∀ k (s : T),
          (ds s ≤ k → (seq (k + 1)).1 s - (seq k).1 s ∈ I ^ (k - ds s)) ∧
          (k < ds s → (seq (k + 1)).1 s - (seq k).1 s = 0) := by
        intro k s
        have hspec := (Classical.choose_spec (hstep_ex k (seq k).1 (seq k).2)).1 s
        have hsub : (seq (k + 1)).1 s - (seq k).1 s =
            Classical.choose (hstep_ex k (seq k).1 (seq k).2) s := by
          change ((seq k).1 s + Classical.choose (hstep_ex k (seq k).1 (seq k).2) s) - (seq k).1 s = _
          ring
        rw [hsub]
        exact hspec
      let D : ℕ := Finset.univ.sup (fun s : T => ds s)
      have hds_le_D : ∀ s : T, ds s ≤ D := fun s => Finset.le_sup (Finset.mem_univ s)
      have hlim_ex : ∀ s : T, ∃ L : A, ∀ n : ℕ, (seq (n + D)).1 s - L ∈ I ^ n := by
        intro s
        have hcauchy : ∀ {p q : ℕ}, p ≤ q →
            (seq (p + D)).1 s ≡ (seq (q + D)).1 s [SMOD (I ^ p • ⊤ : Submodule A A)] := by
          intro p q hpq
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
          induction q, hpq using Nat.le_induction with
          | base => simp
          | succ q hpq ih =>
            have h1 : (seq (q + 1 + D)).1 s - (seq (q + D)).1 s ∈ I ^ (q + D - ds s) := by
              have hle : ds s ≤ q + D := le_trans (hds_le_D s) (Nat.le_add_left D q)
              have := (hseq_step (q + D) s).1 hle
              rwa [show q + D + 1 = q + 1 + D by omega] at this
            have hpow_le : I ^ (q + D - ds s) ≤ I ^ p := by
              apply Ideal.pow_le_pow_right
              have := hds_le_D s
              omega
            have h2 : (seq (p + D)).1 s - (seq (q + 1 + D)).1 s =
                ((seq (p + D)).1 s - (seq (q + D)).1 s) -
                ((seq (q + 1 + D)).1 s - (seq (q + D)).1 s) := by ring
            rw [h2]
            exact (I ^ p).sub_mem ih (hpow_le h1)
        obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => (seq (n + D)).1 s) hcauchy
        refine ⟨L, fun n => ?_⟩
        have hn := hL n
        rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
      choose L hL using hlim_ex
      have hx_eq : x = ∑ s : T, L s * g s := by
        rw [← sub_eq_zero]
        apply IsHausdorff.haus' (I := I)
        intro n
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
        have hdecomp : x - ∑ s : T, L s * g s =
            (x - ∑ s : T, (seq (n + D)).1 s * g s) +
            ∑ s : T, ((seq (n + D)).1 s - L s) * g s := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          abel
        rw [hdecomp]
        refine (I ^ n).add_mem ?_ ?_
        · exact Ideal.pow_le_pow_right (Nat.le_add_right n D) (seq (n + D)).2
        · refine Submodule.sum_mem _ fun s _ => ?_
          exact Ideal.mul_mem_right _ _ (hL s n)
      rw [hx_eq, Ideal.mem_span_range_iff_exists_fun]
      exact ⟨L, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact hFs_mem s
  rw [hJ_eq]
  exact Submodule.fg_span (Set.finite_range g)

private lemma exists_countable_local_subring {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} (x : Fin d → R)
    (hrad : (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R)
    {t m : ℕ} (hfilt : HasFiltration x t m) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (ι : C →+* R) (xC : Fin d → C),
      (IsLocalRing.maximalIdeal C).FG ∧
      (IsLocalRing.maximalIdeal C).map ι = IsLocalRing.maximalIdeal R ∧
      (Ideal.span (Set.range xC)).radical = IsLocalRing.maximalIdeal C ∧
      HasFiltration xC t m := by
  classical
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  obtain ⟨M, hM⟩ := IsNoetherian.noetherian 𝔪
  have hM_rad : ∀ g : M, ∃ e : ℕ, ∃ w : Fin d → R, g.1 ^ e = ∑ k : Fin d, w k * x k := by
    intro g
    have hg : g.1 ∈ (Ideal.span (Set.range x)).radical := by
      rw [hrad]
      change g.1 ∈ 𝔪
      rw [← hM]
      exact Ideal.subset_span g.2
    obtain ⟨e, he⟩ := hg
    rw [Ideal.mem_span_range_iff_exists_fun] at he
    obtain ⟨w, hw⟩ := he
    exact ⟨e, w, hw.symm⟩
  choose eM wM hwM using hM_rad
  obtain ⟨J, hJ0, hJlast, hJstep⟩ := hfilt
  choose a ha_eq ha_ann using hJstep
  have hJ_span : ∀ j : Fin (m + 1),
      J j = Ideal.span (Set.range (fun k : Fin d => x k ^ t) ∪ {a i | (i : Fin m) (_ : i.val < j.val)}) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      convert hJ0 using 1
      congr 1
      ext z
      simp
    | succ j ih =>
      have hj_lt : j < m := Nat.lt_of_succ_lt_succ hj
      let idx : Fin m := ⟨j, hj_lt⟩
      change J idx.succ = _
      rw [ha_eq idx]
      have hcast : idx.castSucc = ⟨j, Nat.lt_of_succ_lt hj⟩ := rfl
      rw [hcast, ih (Nat.lt_of_succ_lt hj), ← Ideal.span_union]
      congr 1
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ((h | ⟨i, hi, rfl⟩) | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · exact Or.inr ⟨idx, Nat.lt_succ_self j, rfl⟩
      · rintro (h | ⟨i, hi, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases heq : i.val = j
          · have hi_eq : i = idx := Fin.ext heq
            exact Or.inr (congrArg a hi_eq)
          · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
  have hmem_span_split : ∀ (j : Fin (m + 1)) (z : R), z ∈ J j →
      ∃ (u : Fin d → R) (v : Fin j.val → R),
        z = (∑ k : Fin d, u k * x k ^ t) +
          ∑ l : Fin j.val, v l * a ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp j.isLt)⟩ := by
    intro j z hz
    rw [hJ_span j] at hz
    let gen : Fin d ⊕ Fin j.val → R := Sum.elim (fun k => x k ^ t)
      (fun l => a ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp j.isLt)⟩)
    have hset : Set.range (fun k : Fin d => x k ^ t) ∪ {a i | (i : Fin m) (_ : i.val < j.val)} =
        Set.range gen := by
      ext y
      simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl,
        Sum.elim_inr, gen]
      constructor
      · rintro (h | ⟨i, hi, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
      · rintro (h | ⟨l, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp j.isLt)⟩, l.isLt, rfl⟩
    rw [hset, Ideal.mem_span_range_iff_exists_fun] at hz
    obtain ⟨f, hf⟩ := hz
    refine ⟨fun k => f (Sum.inl k), fun l => f (Sum.inr l), ?_⟩
    rw [← hf, Fintype.sum_sum_type]
    simp [gen]
  have h1_mem : (1 : R) ∈ J (Fin.last m) := hJlast.symm ▸ Submodule.mem_top
  obtain ⟨c1, d1, h1_eq⟩ := hmem_span_split (Fin.last m) 1 h1_mem
  have hann_split : ∀ (i : Fin m) (k : Fin d),
      ∃ (u : Fin d → R) (v : Fin i.val → R),
        x k * a i = (∑ l : Fin d, u l * x l ^ t) +
          ∑ j : Fin i.val, v j * a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := fun i k =>
    hmem_span_split i.castSucc (x k * a i) (ha_ann i k)
  choose uAnn vAnn huvAnn using hann_split
  let S0 : Set R :=
    Set.range x ∪ (M : Set R) ∪ (⋃ g : M, Set.range (wM g)) ∪
    Set.range a ∪ Set.range c1 ∪ Set.range d1 ∪
    (⋃ i : Fin m, ⋃ k : Fin d, Set.range (uAnn i k)) ∪
    (⋃ i : Fin m, ⋃ k : Fin d, Set.range (vAnn i k))
  have hS0_cnt : S0.Countable := by
    refine (((((((Set.countable_range x).union M.countable_toSet).union
      (Set.countable_iUnion fun g => Set.countable_range (wM g))).union
      (Set.countable_range a)).union (Set.countable_range c1)).union
      (Set.countable_range d1)).union
      (Set.countable_iUnion fun i => Set.countable_iUnion fun k =>
        Set.countable_range (uAnn i k))).union
      (Set.countable_iUnion fun i => Set.countable_iUnion fun k =>
        Set.countable_range (vAnn i k))
  have hM_coeff : ∀ z : R, z ∈ 𝔪 → ∃ f : M → R, z = ∑ g : M, f g * g.1 := by
    intro z hz
    rw [← hM] at hz
    have hrange : (M : Set R) = Set.range (fun g : M => g.1) := Subtype.range_coe.symm
    rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hz
    obtain ⟨f, hf⟩ := hz
    exact ⟨f, hf.symm⟩
  let mCoeff : R → M → R := fun z =>
    if hz : z ∈ 𝔪 then Classical.choose (hM_coeff z hz) else fun _ => 0
  have hmCoeff_eq : ∀ z : R, z ∈ 𝔪 → z = ∑ g : M, mCoeff z g * g.1 := by
    intro z hz
    simp only [mCoeff, hz, dite_true]
    exact Classical.choose_spec (hM_coeff z hz)
  let rInv : R → R := fun z =>
    if hz : IsUnit z then ↑(hz.unit⁻¹) else 0
  have hrInv_mul : ∀ z : R, IsUnit z → z * rInv z = 1 := by
    intro z hz
    simp only [rInv, hz, dite_true]
    exact hz.unit.mul_inv
  let S : ℕ → Set R := Nat.rec S0 fun _ prev =>
    (Subring.closure prev : Set R) ∪
    (rInv '' (Subring.closure prev : Set R)) ∪
    (⋃ z : Subring.closure prev, Set.range (mCoeff z.1))
  have hS_cnt : ∀ n : ℕ, (S n).Countable := by
    intro n
    induction n with
    | zero => exact hS0_cnt
    | succ n ih =>
      have hcl : (Subring.closure (S n) : Set R).Countable := countable_subring_closure ih
      have _ : Countable (Subring.closure (S n)) := hcl.to_subtype
      exact (hcl.union (hcl.image rInv)).union
        (Set.countable_iUnion fun z => Set.countable_range (mCoeff z.1))
  have hS_mono : ∀ n : ℕ, (Subring.closure (S n) : Set R) ⊆ S (n + 1) := fun n =>
    Set.subset_union_left.trans Set.subset_union_left
  have hcl_mono : Monotone (fun n => Subring.closure (S n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    exact Subring.closure_mono ((Subring.subset_closure).trans (hS_mono n))
  let B : Subring R := ⨆ n : ℕ, Subring.closure (S n)
  have hB_mem_iff : ∀ z : R, z ∈ B ↔ ∃ n : ℕ, z ∈ Subring.closure (S n) := by
    intro z
    rw [Subring.mem_iSup_of_directed hcl_mono.directed_le]
  have hS0_sub_B : S0 ⊆ (B : Set R) := fun z hz =>
    (hB_mem_iff z).mpr ⟨0, Subring.subset_closure hz⟩
  have hB_cnt : (B : Set R).Countable := by
    have hB_eq : (B : Set R) = ⋃ n : ℕ, (Subring.closure (S n) : Set R) := by
      ext z
      simpa using hB_mem_iff z
    rw [hB_eq]
    exact Set.countable_iUnion fun n => countable_subring_closure (hS_cnt n)
  have _ : Countable B := hB_cnt.to_subtype
  have _ : IsLocalRing B := Subring.isLocalRing_of_unit B fun z hzB hzu => by
    obtain ⟨n, hn⟩ := (hB_mem_iff z).mp hzB
    have hinv_mem : rInv z ∈ B :=
      (hB_mem_iff _).mpr ⟨n + 1, Subring.subset_closure (Or.inl (Or.inr ⟨z, hn, rfl⟩))⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨rInv z, hinv_mem⟩, ?_⟩
    ext
    exact hrInv_mul z hzu
  have hmaxB : IsLocalRing.maximalIdeal B = 𝔪.comap B.subtype := by
    ext b
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_comap, Subring.coe_subtype,
      𝔪]
    constructor
    · intro hnu hu
      apply hnu
      obtain ⟨n, hn⟩ := (hB_mem_iff b.1).mp b.2
      have hinv_mem : rInv b.1 ∈ B :=
        (hB_mem_iff _).mpr ⟨n + 1, Subring.subset_closure (Or.inl (Or.inr ⟨b.1, hn, rfl⟩))⟩
      refine isUnit_iff_exists_inv.mpr ⟨⟨rInv b.1, hinv_mem⟩, ?_⟩
      ext
      exact hrInv_mul b.1 hu
    · intro hnu hu
      exact hnu (hu.map B.subtype)
  have hM_sub_B : ∀ g : M, g.1 ∈ B := fun g =>
    hS0_sub_B (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr g.2)))))))
  let MB : Finset B := M.attach.image (fun g => ⟨g.1, hM_sub_B g⟩)
  have hmaxB_span : Ideal.span (MB : Set B) = IsLocalRing.maximalIdeal B := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      intro b hb
      simp only [MB, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      rw [hmaxB, SetLike.mem_coe, Ideal.mem_comap, Subring.coe_subtype, ← hM]
      exact Ideal.subset_span hg
    · intro b hb
      rw [hmaxB, Ideal.mem_comap, Subring.coe_subtype] at hb
      obtain ⟨n, hn⟩ := (hB_mem_iff b.1).mp b.2
      have hcoeff_mem : ∀ g : M, mCoeff b.1 g ∈ B := fun g =>
        (hB_mem_iff _).mpr ⟨n + 1, Subring.subset_closure
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨b.1, hn⟩, ⟨g, rfl⟩⟩))⟩
      have hbeq : b = ∑ g ∈ M.attach, (⟨mCoeff b.1 g, hcoeff_mem g⟩ : B) * ⟨g.1, hM_sub_B g⟩ := by
        ext
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
        exact hmCoeff_eq b.1 hb
      rw [hbeq]
      refine Submodule.sum_mem _ fun g _ => ?_
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      simp [MB]
  have hmaxB_fg : (IsLocalRing.maximalIdeal B).FG := ⟨MB, hmaxB_span⟩
  have hx_sub_B : ∀ k : Fin d, x k ∈ B := fun k =>
    hS0_sub_B (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩)))))))
  let xB : Fin d → B := fun k => ⟨x k, hx_sub_B k⟩
  have hradB : (Ideal.span (Set.range xB)).radical = IsLocalRing.maximalIdeal B := by
    refine le_antisymm ?_ ?_
    · rw [(IsLocalRing.maximalIdeal.isMaximal B).isPrime.radical_le_iff, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [hmaxB, SetLike.mem_coe, Ideal.mem_comap, Subring.coe_subtype]
      change x k ∈ IsLocalRing.maximalIdeal R
      rw [← hrad]
      exact Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩)
    · rw [← hmaxB_span, Ideal.span_le]
      intro b hb
      simp only [MB, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      refine ⟨eM ⟨g, hg⟩, ?_⟩
      rw [Ideal.mem_span_range_iff_exists_fun]
      have hw_mem : ∀ k : Fin d, wM ⟨g, hg⟩ k ∈ B := fun k =>
        hS0_sub_B (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨⟨g, hg⟩, ⟨k, rfl⟩⟩)))))))
      refine ⟨fun k => ⟨wM ⟨g, hg⟩ k, hw_mem k⟩, ?_⟩
      ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      exact (hwM ⟨g, hg⟩).symm
  have hfiltB : HasFiltration xB t m := by
    have ha_mem : ∀ i : Fin m, a i ∈ B := fun i =>
      hS0_sub_B (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
    let aB : Fin m → B := fun i => ⟨a i, ha_mem i⟩
    let JB : Fin (m + 1) → Ideal B := fun j =>
      Ideal.span (Set.range (fun k : Fin d => xB k ^ t) ∪ {aB i | (i : Fin m) (_ : i.val < j.val)})
    refine ⟨JB, ?_, ?_, ?_⟩
    · simp [JB]
    · rw [Ideal.eq_top_iff_one]
      have hc1_mem : ∀ k : Fin d, c1 k ∈ B := fun k =>
        hS0_sub_B (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))))
      have hd1_mem : ∀ i : Fin m, d1 i ∈ B := fun i =>
        hS0_sub_B (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
      have h1B : (1 : B) = (∑ k : Fin d, (⟨c1 k, hc1_mem k⟩ : B) * xB k ^ t) +
          ∑ i : Fin m, (⟨d1 i, hd1_mem i⟩ : B) * aB i := by
        ext
        simp only [OneMemClass.coe_one, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum,
          MulMemClass.coe_mul, SubmonoidClass.coe_pow, xB, aB]
        exact h1_eq
      rw [h1B]
      refine (JB (Fin.last m)).add_mem ?_ ?_
      · refine Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ ?_
        exact Ideal.subset_span (Or.inl ⟨k, rfl⟩)
      · refine Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
        exact Ideal.subset_span (Or.inr ⟨i, i.isLt, rfl⟩)
    · intro i
      refine ⟨aB i, ?_, ?_⟩
      · simp only [JB]
        rw [← Ideal.span_union]
        congr 1
        ext z
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.val_succ,
          Fin.val_castSucc]
        constructor
        · rintro (h | ⟨l, hl, rfl⟩)
          · exact Or.inl (Or.inl h)
          · by_cases heq : l.val = i.val
            · exact Or.inr (congrArg aB (Fin.ext heq))
            · exact Or.inl (Or.inr ⟨l, by omega, rfl⟩)
        · rintro ((h | ⟨l, hl, rfl⟩) | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨l, Nat.lt_succ_of_lt hl, rfl⟩
          · exact Or.inr ⟨i, Nat.lt_succ_self i.val, rfl⟩
      · intro k
        have hu_mem : ∀ l : Fin d, uAnn i k l ∈ B := fun l =>
          hS0_sub_B (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, ⟨l, rfl⟩⟩⟩)))
        have hv_mem : ∀ j : Fin i.val, vAnn i k j ∈ B := fun j =>
          hS0_sub_B (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, ⟨j, rfl⟩⟩⟩))
        have hmulB : xB k * aB i =
            (∑ l : Fin d, (⟨uAnn i k l, hu_mem l⟩ : B) * xB l ^ t) +
            ∑ j : Fin i.val, (⟨vAnn i k j, hv_mem j⟩ : B) * aB ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
          ext
          simp only [MulMemClass.coe_mul, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum,
            SubmonoidClass.coe_pow, xB, aB]
          exact huvAnn i k
        rw [hmulB]
        refine (JB i.castSucc).add_mem ?_ ?_
        · refine Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_
          exact Ideal.subset_span (Or.inl ⟨l, rfl⟩)
        · refine Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
          exact Ideal.subset_span (Or.inr ⟨⟨j.val, Nat.lt_trans j.isLt i.isLt⟩, j.isLt, rfl⟩)
  have hmap_maxB : (IsLocalRing.maximalIdeal B).map B.subtype = 𝔪 := by
    rw [← hmaxB_span, Ideal.map_span, ← hM]
    congr 1
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      simp only [MB, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hb
      obtain ⟨g, hg, hgb⟩ := hb
      have hval : b.1 = g := congrArg Subtype.val hgb.symm
      change b.1 ∈ (M : Set R)
      rw [hval]
      exact hg
    · intro hz
      refine ⟨⟨z, hM_sub_B ⟨z, hz⟩⟩, ?_, rfl⟩
      simp only [MB, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨z, hz, rfl⟩
  have _ : Small.{0} B := Countable.toSmall B
  let C : Type := Shrink.{0} B
  let eCB : C ≃ B := (equivShrink B).symm
  let _ : CommRing C := eCB.commRing
  let fCB : C ≃+* B := eCB.ringEquiv
  have _ : Nontrivial C := fCB.symm.injective.nontrivial
  have _ : IsLocalRing C := IsLocalRing.of_surjective' fCB.symm.toRingHom fCB.symm.surjective
  let ι : C →+* R := B.subtype.comp fCB.toRingHom
  have hmaxC_map_fCB : (IsLocalRing.maximalIdeal C).map fCB.toRingHom = IsLocalRing.maximalIdeal B := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hc
      exact hc (by simpa using hu.map fCB.symm.toRingHom)
    · intro b hb
      have hmem : fCB.symm b ∈ IsLocalRing.maximalIdeal C := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
        intro hu
        exact hb (by simpa using hu.map fCB.toRingHom)
      have hmap := Ideal.mem_map_of_mem fCB.toRingHom hmem
      simpa using hmap
  have hmaxC_eq : IsLocalRing.maximalIdeal C = (IsLocalRing.maximalIdeal B).map fCB.symm.toRingHom := by
    rw [← hmaxC_map_fCB, Ideal.map_map]
    simp
  have hmaxC_fg : (IsLocalRing.maximalIdeal C).FG := hmaxC_eq ▸ hmaxB_fg.map _
  have hmap_maxC : (IsLocalRing.maximalIdeal C).map ι = 𝔪 := by
    change (IsLocalRing.maximalIdeal C).map (B.subtype.comp fCB.toRingHom) = 𝔪
    rw [← Ideal.map_map, hmaxC_map_fCB, hmap_maxB]
  let xC : Fin d → C := fun k => fCB.symm (xB k)
  have hradC : (Ideal.span (Set.range xC)).radical = IsLocalRing.maximalIdeal C := by
    rw [hmaxC_eq, ← hradB]
    have hspan_map : Ideal.span (Set.range xC) = (Ideal.span (Set.range xB)).map fCB.symm.toRingHom := by
      rw [Ideal.map_span]
      congr 1
      ext z
      simp [xC]
    rw [hspan_map]
    ext c
    constructor
    · rintro ⟨n, hcn⟩
      rw [Ideal.mem_map_iff_of_surjective fCB.symm.toRingHom fCB.symm.surjective] at hcn
      obtain ⟨b, hb, hbe⟩ := hcn
      have hpow : b = (fCB c) ^ n := by
        apply fCB.symm.injective
        change fCB.symm b = c ^ n at hbe
        rw [hbe, map_pow, fCB.symm_apply_apply]
      have hfc_rad : fCB c ∈ (Ideal.span (Set.range xB)).radical := ⟨n, hpow ▸ hb⟩
      have hmap := Ideal.mem_map_of_mem fCB.symm.toRingHom hfc_rad
      simpa using hmap
    · intro hc
      rw [Ideal.mem_map_iff_of_surjective fCB.symm.toRingHom fCB.symm.surjective] at hc
      obtain ⟨b, ⟨n, hbn⟩, rfl⟩ := hc
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact Ideal.mem_map_of_mem fCB.symm.toRingHom hbn
  have hfiltC : HasFiltration xC t m := by
    have hxC_eq : xC = fCB.symm.toRingHom ∘ xB := rfl
    rw [hxC_eq]
    exact hasFiltration_map fCB.symm.toRingHom hfiltB
  exact ⟨C, inferInstance, inferInstance, ι, xC, hmaxC_fg, hmap_maxC, hradC, hfiltC⟩

private lemma adicCompletion_of_local_hom {C : Type} [CommRing C] [IsLocalRing C]
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ι : C →+* R) (hmaxC_fg : (IsLocalRing.maximalIdeal C).FG)
    (hmap_maxC : (IsLocalRing.maximalIdeal C).map ι = IsLocalRing.maximalIdeal R)
    {d : ℕ} (xC : Fin d → C)
    (hdimR : ringKrullDim R = (d : WithBot ℕ∞))
    (hradC : (Ideal.span (Set.range xC)).radical = IsLocalRing.maximalIdeal C)
    {t m : ℕ} (hfiltC : HasFiltration xC t m) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (y : Fin d → A),
      ringKrullDim A = (d : WithBot ℕ∞) ∧
      (Ideal.span (Set.range y)).radical = IsLocalRing.maximalIdeal A ∧
      HasFiltration y t m := by
  classical
  let A : Type := AdicCompletion (IsLocalRing.maximalIdeal C) C
  have _ : IsLocalRing A := AdicCompletion.isLocalRing_of_fg hmaxC_fg
  have hmaxA : IsLocalRing.maximalIdeal A =
      (IsLocalRing.maximalIdeal C).map (algebraMap C A) :=
    AdicCompletion.maximalIdeal_eq_map_of_fg hmaxC_fg
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    AdicCompletion.isAdicComplete_of_fg hmaxC_fg
  have hmaxA_fg : (IsLocalRing.maximalIdeal A).FG := hmaxA ▸ hmaxC_fg.map _
  let _ : Field (A ⧸ IsLocalRing.maximalIdeal A) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal A)
  have _ : IsNoetherianRing A :=
    isNoetherianRing_of_isAdicComplete (IsLocalRing.maximalIdeal A) hmaxA_fg
  let y : Fin d → A := fun k => algebraMap C A (xC k)
  have hfiltA : HasFiltration y t m := hasFiltration_map (algebraMap C A) hfiltC
  have hradA : (Ideal.span (Set.range y)).radical = IsLocalRing.maximalIdeal A := by
    refine le_antisymm ?_ ?_
    · rw [(IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical_le_iff, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [hmaxA]
      refine Ideal.mem_map_of_mem _ ?_
      rw [← hradC]
      exact Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩)
    · rw [hmaxA, Ideal.map_le_iff_le_comap]
      intro c hc
      rw [← hradC] at hc
      obtain ⟨n, hn⟩ := hc
      rw [Ideal.mem_comap, Ideal.mem_radical_iff]
      refine ⟨n, ?_⟩
      rw [← map_pow]
      have hmap_span : (Ideal.span (Set.range xC)).map (algebraMap C A) = Ideal.span (Set.range y) := by
        rw [Ideal.map_span]
        congr 1
        ext z
        simp [y]
      rw [← hmap_span]
      exact Ideal.mem_map_of_mem _ hn
  have hdimA_le : (IsLocalRing.maximalIdeal A).height ≤ (d : ℕ∞) := by
    have hmin : IsLocalRing.maximalIdeal A ∈ (Ideal.span (Finset.univ.image y : Set A)).minimalPrimes := by
      have hset : (Finset.univ.image y : Set A) = Set.range y := by
        ext z
        simp
      rw [hset]
      refine ⟨⟨inferInstance, ?_⟩, ?_⟩
      · rw [← hradA]
        exact Ideal.le_radical
      · rintro P ⟨hP, hle⟩ _
        rw [← hradA, hP.radical_le_iff]
        exact hle
    calc (IsLocalRing.maximalIdeal A).height
        ≤ ((Finset.univ.image y).card : ℕ∞) :=
          Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
      _ ≤ (d : ℕ∞) := by
          norm_cast
          exact (Finset.card_image_le).trans (by simp)
  have hdimA_ge : (d : ℕ∞) ≤ (IsLocalRing.maximalIdeal A).height := by
    obtain ⟨s, hs_min, hs_card⟩ :=
      (IsLocalRing.maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
    have hs_rad : (Ideal.span (s : Set A)).radical = IsLocalRing.maximalIdeal A := by
      refine le_antisymm ?_ ?_
      · rw [(IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical_le_iff]
        exact hs_min.1.2
      · rw [Ideal.radical_eq_sInf]
        refine le_sInf fun P ⟨hPle, hPprime⟩ => ?_
        have hPmax : P ≤ IsLocalRing.maximalIdeal A :=
          IsLocalRing.le_maximalIdeal hPprime.ne_top
        exact hs_min.2 ⟨hPprime, hPle⟩ hPmax
    obtain ⟨E, hE⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hs_rad.ge hmaxA_fg
    let evE : A →+* C ⧸ (IsLocalRing.maximalIdeal C) ^ (E + 1) :=
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal C) (E + 1)).toRingHom
    have hw_ex : ∀ z ∈ s, ∃ w : C, w ∈ IsLocalRing.maximalIdeal C ∧
        evE z = Ideal.Quotient.mk ((IsLocalRing.maximalIdeal C) ^ (E + 1)) w := by
      intro z hz
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (evE z)
      refine ⟨w, ?_, hw.symm⟩
      have hz_max : z ∈ IsLocalRing.maximalIdeal A := hs_min.1.2 (Ideal.subset_span hz)
      have hker : RingHom.ker (AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal C)).toRingHom =
          IsLocalRing.maximalIdeal A := by
        rw [hmaxA, AdicCompletion.ker_evalOneₐ_eq_map _ hmaxC_fg]
      have hdiff_ker : evE (z - algebraMap C A w) = 0 := by
        rw [map_sub, ← hw]
        have hof : evE (algebraMap C A w) =
            Ideal.Quotient.mk ((IsLocalRing.maximalIdeal C) ^ (E + 1)) w :=
          AdicCompletion.evalₐ_of (IsLocalRing.maximalIdeal C) (E + 1) w
        rw [hof, sub_self]
      have hdiff_mem : z - algebraMap C A w ∈ (IsLocalRing.maximalIdeal A) ^ (E + 1) := by
        have hpow_ker := AdicCompletion.pow_smul_top_eq_ker_eval (M := C) (n := E + 1) hmaxC_fg
        have heval_eq : AdicCompletion.eval (IsLocalRing.maximalIdeal C) C (E + 1)
            (z - algebraMap C A w) = 0 := by
          have hfac := AdicCompletion.factor_evalₐ_eq_eval (I := IsLocalRing.maximalIdeal C)
            (n := E + 1) (z - algebraMap C A w) (by simp)
          rw [← hfac]
          change Ideal.Quotient.factor _ (evE (z - algebraMap C A w)) = 0
          rw [hdiff_ker, map_zero]
        have hsmul : z - algebraMap C A w ∈
            (IsLocalRing.maximalIdeal C) ^ (E + 1) • (⊤ : Submodule C A) := by
          rw [hpow_ker]
          exact heval_eq
        rw [hmaxA, ← Ideal.map_pow, ← Submodule.restrictScalars_mem C, ← Ideal.smul_top_eq_map]
        exact hsmul
      have hdiff_max : z - algebraMap C A w ∈ IsLocalRing.maximalIdeal A :=
        Ideal.pow_le_self (Nat.succ_ne_zero E) hdiff_mem
      have halg_max : algebraMap C A w ∈ IsLocalRing.maximalIdeal A := by
        have : algebraMap C A w = z - (z - algebraMap C A w) := by ring
        rw [this]
        exact (IsLocalRing.maximalIdeal A).sub_mem hz_max hdiff_max
      have hw1 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal C) w = 0 := by
        have h1 : AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal C) (algebraMap C A w) = 0 := by
          have : algebraMap C A w ∈
              RingHom.ker (AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal C)).toRingHom :=
            hker.symm ▸ halg_max
          exact this
        exact h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp hw1
    choose wC hwC_max hwC_ev using hw_ex
    let tR : Finset R := s.attach.image (fun z => ι (wC z.1 z.2))
    let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
    have htR_le_max : Ideal.span (tR : Set R) ≤ 𝔪 := by
      rw [Ideal.span_le]
      intro r hr
      simp only [tR, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      change ι (wC z hz) ∈ IsLocalRing.maximalIdeal R
      rw [← hmap_maxC]
      exact Ideal.mem_map_of_mem ι (hwC_max z hz)
    have hpow_le_sup : 𝔪 ^ E ≤ Ideal.span (tR : Set R) ⊔ 𝔪 ^ (E + 1) := by
      change (IsLocalRing.maximalIdeal R) ^ E ≤ Ideal.span (tR : Set R) ⊔ (IsLocalRing.maximalIdeal R) ^ (E + 1)
      rw [← hmap_maxC, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap]
      have hcA : algebraMap C A c ∈ (IsLocalRing.maximalIdeal A) ^ E := by
        rw [hmaxA, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hc
      have hc_span : algebraMap C A c ∈ Ideal.span (Set.range (fun z : s => z.1)) := by
        have hrange : Set.range (fun z : s => z.1) = (s : Set A) := Subtype.range_coe
        rw [hrange]
        exact hE hcA
      rw [Ideal.mem_span_range_iff_exists_fun] at hc_span
      obtain ⟨coeffA, hcoeffA⟩ := hc_span
      have hb_ex : ∀ z : s, ∃ b : C,
          evE (coeffA z) = Ideal.Quotient.mk ((IsLocalRing.maximalIdeal C) ^ (E + 1)) b := fun z =>
        let ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evE (coeffA z))
        ⟨b, hb.symm⟩
      choose bC hbC using hb_ex
      have hmod : c - ∑ z : s, bC z * wC z.1 z.2 ∈ (IsLocalRing.maximalIdeal C) ^ (E + 1) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        have h1 : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal C) ^ (E + 1)) c =
            evE (algebraMap C A c) :=
          (AdicCompletion.evalₐ_of (IsLocalRing.maximalIdeal C) (E + 1) c).symm
        rw [h1, ← hcoeffA, map_sum, map_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [map_mul, map_mul, hbC z, hwC_ev z.1 z.2]
      have himg : ι c - ∑ z : s, ι (bC z) * ι (wC z.1 z.2) ∈
          (IsLocalRing.maximalIdeal R) ^ (E + 1) := by
        rw [← hmap_maxC, ← Ideal.map_pow]
        have heq : ι c - ∑ z : s, ι (bC z) * ι (wC z.1 z.2) =
            ι (c - ∑ z : s, bC z * wC z.1 z.2) := by
          simp [map_sub, map_sum, map_mul]
        rw [heq]
        exact Ideal.mem_map_of_mem ι hmod
      have hdecomp : ι c = (∑ z : s, ι (bC z) * ι (wC z.1 z.2)) +
          (ι c - ∑ z : s, ι (bC z) * ι (wC z.1 z.2)) := by ring
      rw [hdecomp, hmap_maxC]
      refine Submodule.add_mem_sup ?_ himg
      refine Submodule.sum_mem _ fun z _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      simp only [tR, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨z.1, z.2, rfl⟩
    have hpow_le : 𝔪 ^ E ≤ Ideal.span (tR : Set R) := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
      rw [smul_eq_mul, ← pow_succ']
      exact hpow_le_sup
    have hminR : 𝔪 ∈ (Ideal.span (tR : Set R)).minimalPrimes := by
      refine ⟨⟨inferInstance, htR_le_max⟩, ?_⟩
      rintro P ⟨hP, hle⟩ _
      exact hP.le_of_pow_le (hpow_le.trans hle)
    have hheightR : 𝔪.height = (d : ℕ∞) := by
      have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [hdimR] at h1
      exact WithBot.coe_injective h1
    calc (d : ℕ∞) = 𝔪.height := hheightR.symm
      _ ≤ (tR.card : ℕ∞) := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hminR
      _ ≤ (s.card : ℕ∞) := by
          norm_cast
          exact (Finset.card_image_le).trans (by simp)
      _ = (IsLocalRing.maximalIdeal A).height := hs_card
  have hdimA : ringKrullDim A = (d : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact congrArg WithBot.some (le_antisymm hdimA_le hdimA_ge)
  exact ⟨A, inferInstance, inferInstance, inferInstance, y, hdimA, hradA, hfiltA⟩

private lemma exists_type0_of_hasFiltration {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} (x : Fin d → R)
    (hdim : ringKrullDim R = (d : WithBot ℕ∞))
    (hrad : (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R)
    {t m : ℕ} (hfilt : HasFiltration x t m) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (y : Fin d → A),
      ringKrullDim A = (d : WithBot ℕ∞) ∧
      (Ideal.span (Set.range y)).radical = IsLocalRing.maximalIdeal A ∧
      HasFiltration y t m := by
  obtain ⟨C, _, _, ι, xC, hmaxC_fg, hmap_maxC, hradC, hfiltC⟩ :=
    exists_countable_local_subring x hrad hfilt
  exact adicCompletion_of_local_hom ι hmaxC_fg hmap_maxC xC hdim hradC hfiltC

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_01439.main := by
  intro h1 h2 R _ _ _ d x hdim hrad t ht
  refine ⟨hasFiltration_pow x ht, ?_⟩
  intro m hm
  change HasFiltration x t m at hm
  match d with
  | 0 =>
    rw [pow_zero]
    exact le_of_hasFiltration_zero_dim x hm
  | 1 =>
    obtain ⟨A, _, _, _, y, hdimA, hradA, hfiltA⟩ :=
      exists_type0_of_hasFiltration x hdim hrad hm
    exact (h1 A y hdimA hradA t ht).2 hfiltA
  | d + 2 =>
    by_cases ht1 : t = 1
    · subst ht1
      rw [one_pow]
      exact le_of_hasFiltration_one x hrad hm
    · have ht2 : 2 ≤ t := by omega
      obtain ⟨A, _, _, _, y, hdimA, hradA, hfiltA⟩ :=
        exists_type0_of_hasFiltration x hdim hrad hm
      exact h2 A (d + 2) y (by omega) hdimA hradA t ht2 m hfiltA

end OMA.R_arxiv_2611_01439_R1
