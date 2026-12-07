-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2609_06822_R1
import Mathlib

namespace OMA.P_arxiv_2609_06822_R1_H1

open OMA.S_arxiv_2609_06822
open OMA.R_arxiv_2609_06822_R1
open scoped IntermediateField Polynomial

section RatFuncPlaces

open Classical

variable {K : Type} [Field K]

lemma algebraMap_poly_C (c : K) :
    algebraMap K[X] (RatFunc K) (Polynomial.C c) = RatFunc.C c :=
  RatFunc.algebraMap_C c

lemma algebraMap_poly_X :
    algebraMap K[X] (RatFunc K) Polynomial.X = RatFunc.X :=
  RatFunc.algebraMap_X

lemma X_ne_C (α : K) : (RatFunc.X : RatFunc K) ≠ RatFunc.C α := by
  intro h
  have hv := congrArg (RatFunc.inftyValuation K) h
  rw [RatFunc.inftyValuation.X] at hv
  by_cases hα : α = 0
  · subst hα
    rw [map_zero, map_zero] at hv
    exact WithZero.coe_ne_zero hv
  · rw [RatFunc.inftyValuation.C K hα] at hv
    have h10 : (1 : ℤ) = 0 := WithZero.exp_inj.mp hv
    omega

noncomputable def placeInfty (K : Type) [Field K] : Place K (RatFunc K) :=
  ⟨RatFunc.inftyValuation K,
    fun y => by
      rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, map_zero _⟩
      · refine ⟨RatFunc.X ^ (WithZero.log y), ?_⟩
        rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hy],
    fun c hc => RatFunc.inftyValuation.C K hc⟩

lemma placeInfty_apply (z : RatFunc K) :
    (placeInfty K).val z = RatFunc.inftyValuation K z := rfl

lemma placeInfty_poly {p : K[X]} (hp : p ≠ 0) :
    (placeInfty K).val (algebraMap K[X] (RatFunc K) p) = WithZero.exp (p.natDegree : ℤ) :=
  RatFunc.inftyValuation.polynomial K hp

noncomputable def mobiusEquiv (K : Type) [Field K] (α : K) : RatFunc K ≃ₐ[K] RatFunc K := by
  let u : RatFunc K := (RatFunc.X - RatFunc.C α)⁻¹
  have hsub0 : (RatFunc.X : RatFunc K) - RatFunc.C α ≠ 0 := sub_ne_zero.mpr (X_ne_C α)
  have hu_ne_C : ¬ ∃ c : K, u = RatFunc.C c := by
    rintro ⟨c, hc⟩
    have hu0 : u ≠ 0 := inv_ne_zero hsub0
    have hc0 : c ≠ 0 := fun h0 => hu0 (by rw [hc, h0, map_zero])
    have hinv : RatFunc.X - RatFunc.C α = RatFunc.C c⁻¹ := by
      have h1 := congrArg (·⁻¹) hc
      simp only [u, inv_inv, ← map_inv₀] at h1
      exact h1
    have hX : (RatFunc.X : RatFunc K) = RatFunc.C (α + c⁻¹) := by
      rw [map_add, ← hinv]
      ring
    exact X_ne_C (α + c⁻¹) hX
  have hu_tr : Transcendental K u := RatFunc.transcendental_of_ne_C u hu_ne_C
  have hu_top : K⟮u⟯ = ⊤ := by
    rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have hinv : u⁻¹ ∈ K⟮u⟯ := K⟮u⟯.inv_mem (IntermediateField.mem_adjoin_simple_self K u)
    have hX : (RatFunc.X : RatFunc K) = u⁻¹ + algebraMap K (RatFunc K) α := by
      change (RatFunc.X : RatFunc K) = ((RatFunc.X - RatFunc.C α)⁻¹)⁻¹ + RatFunc.C α
      rw [inv_inv]
      ring
    rw [hX]
    exact K⟮u⟯.add_mem hinv (K⟮u⟯.algebraMap_mem α)
  exact (RatFunc.algEquivOfTranscendental u hu_tr).trans
    ((IntermediateField.equivOfEq hu_top).trans IntermediateField.topEquiv)

lemma mobiusEquiv_X (α : K) :
    mobiusEquiv K α RatFunc.X = (RatFunc.X - RatFunc.C α)⁻¹ := by
  simp [mobiusEquiv, RatFunc.algEquivOfTranscendental_X]

lemma mobiusEquiv_symm_X (α : K) :
    (mobiusEquiv K α).symm RatFunc.X = RatFunc.C α + RatFunc.X⁻¹ := by
  apply (mobiusEquiv K α).injective
  rw [AlgEquiv.apply_symm_apply, map_add, map_inv₀, mobiusEquiv_X, inv_inv]
  have hC : mobiusEquiv K α (RatFunc.C α) = RatFunc.C α :=
    (mobiusEquiv K α).commutes α
  rw [hC]
  ring

noncomputable def placeFin (K : Type) [Field K] (α : K) : Place K (RatFunc K) :=
  ⟨(RatFunc.inftyValuation K).comap (mobiusEquiv K α).symm.toRingHom,
    fun y => by
      obtain ⟨z, hz⟩ := (placeInfty K).property.1 y
      refine ⟨mobiusEquiv K α z, ?_⟩
      change RatFunc.inftyValuation K ((mobiusEquiv K α).symm (mobiusEquiv K α z)) = y
      rw [AlgEquiv.symm_apply_apply]
      exact hz,
    fun c hc => by
      change RatFunc.inftyValuation K ((mobiusEquiv K α).symm (algebraMap K (RatFunc K) c)) = 1
      rw [(mobiusEquiv K α).symm.commutes c]
      exact RatFunc.inftyValuation.C K hc⟩

lemma placeFin_X_sub_C_self (α : K) :
    (placeFin K α).val (RatFunc.X - RatFunc.C α) = WithZero.exp (-1 : ℤ) := by
  change RatFunc.inftyValuation K ((mobiusEquiv K α).symm (RatFunc.X - RatFunc.C α)) = _
  rw [map_sub, mobiusEquiv_symm_X]
  have hC : (mobiusEquiv K α).symm (RatFunc.C α) = RatFunc.C α :=
    (mobiusEquiv K α).symm.commutes α
  rw [hC, add_sub_cancel_left, ← zpow_neg_one, RatFunc.inftyValuation.X_zpow]

lemma placeFin_X_sub_C_ne {α β : K} (h : β ≠ α) :
    (placeFin K α).val (RatFunc.X - RatFunc.C β) = 1 := by
  change RatFunc.inftyValuation K ((mobiusEquiv K α).symm (RatFunc.X - RatFunc.C β)) = 1
  rw [map_sub, mobiusEquiv_symm_X]
  have hC : (mobiusEquiv K α).symm (RatFunc.C β) = RatFunc.C β :=
    (mobiusEquiv K α).symm.commutes β
  rw [hC]
  have heq : RatFunc.C α + RatFunc.X⁻¹ - RatFunc.C β = RatFunc.C (α - β) + RatFunc.X⁻¹ := by
    rw [map_sub]; ring
  rw [heq]
  have hne : α - β ≠ 0 := sub_ne_zero.mpr h.symm
  have hlt : RatFunc.inftyValuation K RatFunc.X⁻¹ < RatFunc.inftyValuation K (RatFunc.C (α - β)) := by
    rw [← zpow_neg_one, RatFunc.inftyValuation.X_zpow, RatFunc.inftyValuation.C K hne]
    exact WithZero.exp_lt_exp.mpr (by omega)
  rw [valuation_map_add_eq_left _ hlt, RatFunc.inftyValuation.C K hne]

lemma placeFin_ne_placeInfty (α : K) : placeFin K α ≠ placeInfty K := by
  intro heq
  have hv := congrArg (fun p : Place K (RatFunc K) => p.val (RatFunc.X - RatFunc.C α)) heq
  rw [placeFin_X_sub_C_self] at hv
  have hp1 : (RatFunc.X : RatFunc K) - RatFunc.C α =
      algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C α) := by
    simp
  rw [hp1, placeInfty_poly (Polynomial.X_sub_C_ne_zero α), Polynomial.natDegree_X_sub_C] at hv
  have h1 : (-1 : ℤ) = (1 : ℕ) := WithZero.exp_inj.mp hv
  omega

lemma placeFin_injective : Function.Injective (placeFin K) := by
  intro α β heq
  by_contra hne
  have hv := congrArg (fun p : Place K (RatFunc K) => p.val (RatFunc.X - RatFunc.C β)) heq
  rw [placeFin_X_sub_C_ne (Ne.symm hne), placeFin_X_sub_C_self] at hv
  have h1 : (0 : ℤ) = -1 := WithZero.exp_inj.mp hv
  omega

lemma placeFin_poly [IsAlgClosed K] (α : K) {p : K[X]} (hp : p ≠ 0) :
    (placeFin K α).val (algebraMap K[X] (RatFunc K) p) =
      WithZero.exp (-(p.rootMultiplicity α : ℤ)) := by
  classical
  have hprod_multiset : ∀ s : Multiset K,
      (placeFin K α).val (algebraMap K[X] (RatFunc K) (s.map fun β => Polynomial.X - Polynomial.C β).prod) =
        WithZero.exp (-(s.count α : ℤ)) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      simp
    | cons β s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, ih]
      have hfac : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C β) =
          RatFunc.X - RatFunc.C β := by
        simp
      rw [hfac]
      by_cases hβα : β = α
      · subst hβα
        rw [placeFin_X_sub_C_self, Multiset.count_cons_self, ← WithZero.exp_add]
        congr 1
        omega
      · rw [placeFin_X_sub_C_ne hβα, Multiset.count_cons_of_ne (Ne.symm hβα), one_mul]
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  conv_lhs => rw [hsplit]
  rw [map_mul, map_mul, algebraMap_poly_C]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hC1 : (placeFin K α).val (RatFunc.C p.leadingCoeff) = 1 :=
    (placeFin K α).property.2 p.leadingCoeff hlc
  rw [hC1, one_mul, hprod_multiset, Polynomial.count_roots]

lemma place_eq_infty_of_one_lt_X (p : Place K (RatFunc K)) (hX : 1 < p.val RatFunc.X) :
    p = placeInfty K := by
  have hX0 : p.val RatFunc.X ≠ 0 := (zero_lt_one.trans hX).ne'
  set k : ℤ := WithZero.log (p.val RatFunc.X)
  have hk_eq : p.val RatFunc.X = WithZero.exp k := (WithZero.exp_log hX0).symm
  have hk_pos : 0 < k := by
    have hlt : WithZero.exp (0 : ℤ) < WithZero.exp k := by rwa [← hk_eq]
    exact WithZero.exp_lt_exp.mp hlt
  have hpoly : ∀ q : K[X], q ≠ 0 →
      p.val (algebraMap K[X] (RatFunc K) q) = WithZero.exp (k * (q.natDegree : ℤ)) := by
    intro q hq
    set d := q.natDegree
    have hsplit : q = Polynomial.C q.leadingCoeff * Polynomial.X ^ d +
        ∑ i ∈ Finset.range d, Polynomial.C (q.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q, Finset.sum_range_succ, add_comm]
      rfl
    have hlead : p.val (algebraMap K[X] (RatFunc K) (Polynomial.C q.leadingCoeff * Polynomial.X ^ d)) =
        WithZero.exp (k * (d : ℤ)) := by
      have hC1 : p.val (RatFunc.C q.leadingCoeff) = 1 :=
        p.property.2 q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)
      rw [map_mul, map_pow, algebraMap_poly_C, algebraMap_poly_X, map_mul, map_pow,
        hC1, one_mul, hk_eq, ← WithZero.exp_nsmul]
      simp [mul_comm]
    have hsum_lt : p.val (algebraMap K[X] (RatFunc K)
          (∑ i ∈ Finset.range d, Polynomial.C (q.coeff i) * Polynomial.X ^ i)) <
        p.val (algebraMap K[X] (RatFunc K) (Polynomial.C q.leadingCoeff * Polynomial.X ^ d)) := by
      rw [map_sum, hlead]
      have hpos : (0 : ValueGroup) < WithZero.exp (k * (d : ℤ)) := WithZero.zero_lt_coe _
      refine valuation_finset_sum_lt p.val _ _ hpos fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      rw [map_mul, map_pow, algebraMap_poly_C, algebraMap_poly_X, map_mul, map_pow]
      have hc_le : p.val (RatFunc.C (q.coeff i)) ≤ 1 := by
        by_cases h0 : q.coeff i = 0
        · simp [h0]
        · exact le_of_eq (p.property.2 _ h0)
      have hpow_lt : (p.val RatFunc.X) ^ i < WithZero.exp (k * (d : ℤ)) := by
        rw [hk_eq, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        simp only [nsmul_eq_mul]
        nlinarith
      exact lt_of_le_of_lt (mul_le_mul' hc_le le_rfl) (by simpa using hpow_lt)
    conv_lhs => rw [hsplit]
    rw [map_add, valuation_map_add_eq_left p.val hsum_lt, hlead]
  have hrat : ∀ z : RatFunc K, z ≠ 0 →
      p.val z = WithZero.exp (k * ((z.num.natDegree : ℤ) - (z.denom.natDegree : ℤ))) := by
    intro z hz
    have hnum0 : z.num ≠ 0 := RatFunc.num_ne_zero hz
    have hden0 : z.denom ≠ 0 := z.denom_ne_zero
    conv_lhs => rw [← RatFunc.num_div_denom z]
    rw [map_div₀, hpoly z.num hnum0, hpoly z.denom hden0, ← WithZero.exp_sub]
    congr 1
    ring
  obtain ⟨w, hw⟩ := p.property.1 (WithZero.exp (1 : ℤ))
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw
    exact WithZero.coe_ne_zero hw.symm
  rw [hrat w hw0] at hw
  have hk_mul : k * ((w.num.natDegree : ℤ) - (w.denom.natDegree : ℤ)) = 1 :=
    WithZero.exp_inj.mp hw
  have hk_eq1 : k = 1 := by
    set m := (w.num.natDegree : ℤ) - (w.denom.natDegree : ℤ)
    by_cases hm : m ≤ 0
    · nlinarith
    · nlinarith
  apply place_ext
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [hrat z hz, hk_eq1, one_mul, placeInfty_apply, RatFunc.inftyValuation_apply,
      RatFunc.inftyValuation_of_nonzero K hz]
    rfl

lemma place_eq_infty_or_fin [IsAlgClosed K] (p : Place K (RatFunc K)) :
    p = placeInfty K ∨ ∃ α : K, p = placeFin K α := by
  by_cases hX : 1 < p.val RatFunc.X
  · exact Or.inl (place_eq_infty_of_one_lt_X p hX)
  · right
    have hXle : p.val RatFunc.X ≤ 1 := not_lt.mp hX
    have hpoly_le : ∀ q : K[X], p.val (algebraMap K[X] (RatFunc K) q) ≤ 1 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        exact (p.val.map_add _ _).trans (max_le ih₁ ih₂)
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, algebraMap_poly_C,
          algebraMap_poly_X, map_mul, map_pow]
        have hc_le : p.val (RatFunc.C c) ≤ 1 := by
          by_cases hc : c = 0
          · simp [hc]
          · exact le_of_eq (p.property.2 c hc)
        exact mul_le_one' hc_le (pow_le_one' hXle n)
    obtain ⟨w, hw⟩ := p.property.1 (WithZero.exp (-1 : ℤ))
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hw
      exact WithZero.coe_ne_zero hw.symm
    have hw_lt : p.val w < 1 := by
      rw [hw]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have hnum0 : w.num ≠ 0 := RatFunc.num_ne_zero hw0
    have hnum_lt : p.val (algebraMap K[X] (RatFunc K) w.num) < 1 := by
      have hmul : algebraMap K[X] (RatFunc K) w.num = w * algebraMap K[X] (RatFunc K) w.denom := by
        conv_rhs => enter [1]; rw [← RatFunc.num_div_denom w]
        rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero)]
      rw [hmul, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl (hpoly_le w.denom)) (by simpa using hw_lt)
    have hsplit := (IsAlgClosed.splits w.num).eq_prod_roots
    have hC1 : p.val (RatFunc.C w.num.leadingCoeff) = 1 :=
      p.property.2 w.num.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hnum0)
    rw [hsplit, map_mul, map_mul, algebraMap_poly_C, hC1, one_mul] at hnum_lt
    have hex_root : ∀ s : Multiset K,
        p.val (algebraMap K[X] (RatFunc K) (s.map fun β => Polynomial.X - Polynomial.C β).prod) < 1 →
        ∃ α ∈ s, p.val (RatFunc.X - RatFunc.C α) < 1 := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1
        simp only [Multiset.map_zero, Multiset.prod_zero, map_one] at h1
        exact absurd h1 (lt_irrefl 1)
      | cons β s ih =>
        intro hlt
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul] at hlt
        have hfac : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C β) =
            RatFunc.X - RatFunc.C β := by
          simp
        rw [hfac] at hlt
        by_cases hβ : p.val (RatFunc.X - RatFunc.C β) < 1
        · exact ⟨β, Multiset.mem_cons_self β s, hβ⟩
        · have hβge : 1 ≤ p.val (RatFunc.X - RatFunc.C β) := not_lt.mp hβ
          have hβle : p.val (RatFunc.X - RatFunc.C β) ≤ 1 := by
            rw [← hfac]; exact hpoly_le _
          have hβeq : p.val (RatFunc.X - RatFunc.C β) = 1 := le_antisymm hβle hβge
          rw [hβeq, one_mul] at hlt
          obtain ⟨α, hαs, hαlt⟩ := ih hlt
          exact ⟨α, Multiset.mem_cons_of_mem hαs, hαlt⟩
    obtain ⟨α, -, hα_lt⟩ := hex_root w.num.roots hnum_lt
    refine ⟨α, ?_⟩
    let p' : Place K (RatFunc K) :=
      ⟨p.val.comap (mobiusEquiv K α).toRingHom,
        fun y => by
          obtain ⟨z, hz⟩ := p.property.1 y
          refine ⟨(mobiusEquiv K α).symm z, ?_⟩
          change p.val (mobiusEquiv K α ((mobiusEquiv K α).symm z)) = y
          rw [AlgEquiv.apply_symm_apply]
          exact hz,
        fun c hc => by
          change p.val (mobiusEquiv K α (algebraMap K (RatFunc K) c)) = 1
          rw [(mobiusEquiv K α).commutes c]
          exact p.property.2 c hc⟩
    have hp'_X : 1 < p'.val RatFunc.X := by
      change 1 < p.val (mobiusEquiv K α RatFunc.X)
      rw [mobiusEquiv_X, map_inv₀]
      have hne0 : p.val (RatFunc.X - RatFunc.C α) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr (X_ne_C α))
      exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hne0, hα_lt⟩
    have hp'_eq : p' = placeInfty K := place_eq_infty_of_one_lt_X p' hp'_X
    apply place_ext
    intro z
    have hv := congrArg (fun q : Place K (RatFunc K) => q.val ((mobiusEquiv K α).symm z)) hp'_eq
    change p.val (mobiusEquiv K α ((mobiusEquiv K α).symm z)) =
      (placeFin K α).val z at hv
    rwa [AlgEquiv.apply_symm_apply] at hv

lemma riemannRoch_single_infty [IsAlgClosed K] (m : ℕ) :
    riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (m : ℤ)) =
      (Polynomial.degreeLT K (m + 1)).map (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap := by
  ext z
  rw [mem_riemannRoch_iff]
  constructor
  · intro hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · have hden_roots : z.denom.roots = 0 := by
        by_contra hne
        obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
        have hden_pos : 0 < z.denom.rootMultiplicity α := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_pos.mpr hα
        have hnum_eval : z.num.eval α ≠ 0 := by
          intro h0
          have hden_eval : z.denom.eval α = 0 := (Polynomial.mem_roots z.denom_ne_zero).mp hα
          obtain ⟨a, b, hab⟩ := z.isCoprime_num_denom
          have he := congrArg (Polynomial.eval α) hab
          simp [h0, hden_eval] at he
        have hnum_mult : z.num.rootMultiplicity α = 0 :=
          Polynomial.rootMultiplicity_eq_zero hnum_eval
        have hp := hz (placeFin K α)
        rw [Finsupp.single_eq_of_ne (placeFin_ne_placeInfty α)] at hp
        conv_lhs at hp => rw [← RatFunc.num_div_denom z]
        rw [map_div₀, placeFin_poly α (RatFunc.num_ne_zero hz0),
          placeFin_poly α z.denom_ne_zero, hnum_mult, ← WithZero.exp_sub] at hp
        have hle : (0 : ℤ) - -(z.denom.rootMultiplicity α : ℤ) ≤ 0 := by
          simpa using WithZero.exp_le_exp.mp hp
        omega
      have hden_eq1 : z.denom = 1 := by
        have hsplit := (IsAlgClosed.splits z.denom).eq_prod_roots_of_monic z.monic_denom
        rw [hden_roots, Multiset.map_zero, Multiset.prod_zero] at hsplit
        exact hsplit
      have hz_eq : z = algebraMap K[X] (RatFunc K) z.num := by
        conv_lhs => rw [← RatFunc.num_div_denom z, hden_eq1, map_one, div_one]
      have hinf := hz (placeInfty K)
      rw [Finsupp.single_eq_same, hz_eq, placeInfty_poly (RatFunc.num_ne_zero hz0)] at hinf
      have hdeg_le : (z.num.natDegree : ℤ) ≤ (m : ℤ) := WithZero.exp_le_exp.mp hinf
      refine ⟨z.num, ?_, hz_eq.symm⟩
      rw [SetLike.mem_coe, Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hz0)]
      exact_mod_cast (show z.num.natDegree < m + 1 by omega)
  · rintro ⟨f, hf, rfl⟩ p
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · rcases place_eq_infty_or_fin p with rfl | ⟨α, rfl⟩
      · rw [Finsupp.single_eq_same]
        change (placeInfty K).val (algebraMap K[X] (RatFunc K) f) ≤ WithZero.exp (m : ℤ)
        rw [placeInfty_poly hf0, WithZero.exp_le_exp]
        rw [SetLike.mem_coe, Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf0] at hf
        have hlt : f.natDegree < m + 1 := by exact_mod_cast hf
        omega
      · rw [Finsupp.single_eq_of_ne (placeFin_ne_placeInfty α)]
        change (placeFin K α).val (algebraMap K[X] (RatFunc K) f) ≤ WithZero.exp (0 : ℤ)
        rw [placeFin_poly α hf0, WithZero.exp_le_exp]
        omega

lemma riemannRoch_single_infty_finrank [IsAlgClosed K] (m : ℕ) :
    Module.Finite K (riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (m : ℤ))) ∧
    Module.finrank K (riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (m : ℤ))) = m + 1 := by
  let ι : K[X] →ₗ[K] RatFunc K := (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap
  have hinj : Function.Injective ι :=
    IsFractionRing.injective K[X] (RatFunc K)
  let e := LinearEquiv.ofInjective (ι.domRestrict (Polynomial.degreeLT K (m + 1)))
    (fun a b h => Subtype.ext (hinj h))
  have hmap_eq : LinearMap.range (ι.domRestrict (Polynomial.degreeLT K (m + 1))) =
      (Polynomial.degreeLT K (m + 1)).map ι := by
    ext x
    simp [Submodule.mem_map]
  let e' : Polynomial.degreeLT K (m + 1) ≃ₗ[K]
      riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (m : ℤ)) :=
    e.trans (LinearEquiv.ofEq _ _ (hmap_eq.trans (riemannRoch_single_infty m).symm))
  have hfin : Module.Finite K (Polynomial.degreeLT K (m + 1)) := inferInstance
  have hrank : Module.finrank K (Polynomial.degreeLT K (m + 1)) = m + 1 := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K (m + 1)), Fintype.card_fin]
  exact ⟨Module.Finite.equiv e', e'.finrank_eq.symm.trans hrank⟩

lemma hasGenus_ratFunc [IsAlgClosed K] : HasGenus K (RatFunc K) 0 := by
  refine ⟨⟨placeInfty K⟩, fun p => ?_⟩
  rcases place_eq_infty_or_fin p with rfl | ⟨α, rfl⟩
  · refine ⟨0, fun m _ => ?_⟩
    have h := riemannRoch_single_infty_finrank (K := K) m
    exact ⟨h.1, by omega⟩
  · refine ⟨0, fun m _ => ?_⟩
    have hmap : riemannRoch K (RatFunc K) (Finsupp.single (placeFin K α) (m : ℤ)) =
        (riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (m : ℤ))).map
          (mobiusEquiv K α).toLinearMap := by
      ext z
      rw [mem_riemannRoch_iff]
      constructor
      · intro hz
        refine ⟨(mobiusEquiv K α).symm z, (mem_riemannRoch_iff _ _).mpr fun q => ?_,
          AlgEquiv.apply_symm_apply _ z⟩
        let q' : Place K (RatFunc K) :=
          ⟨q.val.comap (mobiusEquiv K α).symm.toRingHom,
            fun y => by
              obtain ⟨w, hw⟩ := q.property.1 y
              refine ⟨mobiusEquiv K α w, ?_⟩
              change q.val ((mobiusEquiv K α).symm (mobiusEquiv K α w)) = y
              rw [AlgEquiv.symm_apply_apply]; exact hw,
            fun c hc => by
              change q.val ((mobiusEquiv K α).symm (algebraMap K (RatFunc K) c)) = 1
              rw [(mobiusEquiv K α).symm.commutes c]
              exact q.property.2 c hc⟩
        have hq' := hz q'
        have heq_iff : q' = placeFin K α ↔ q = placeInfty K := by
          constructor
          · intro h
            apply place_ext
            intro w
            have hv := congrArg (fun r : Place K (RatFunc K) => r.val (mobiusEquiv K α w)) h
            change q.val ((mobiusEquiv K α).symm (mobiusEquiv K α w)) =
              (placeInfty K).val ((mobiusEquiv K α).symm (mobiusEquiv K α w)) at hv
            rwa [AlgEquiv.symm_apply_apply] at hv
          · intro h
            subst h
            apply place_ext
            intro w
            rfl
        have hval_eq : Finsupp.single (placeFin K α) (m : ℤ) q' =
            Finsupp.single (placeInfty K) (m : ℤ) q := by
          by_cases h : q = placeInfty K
          · rw [h, heq_iff.mpr h, Finsupp.single_eq_same, Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (fun h' => h (heq_iff.mp h'))]
        rw [hval_eq] at hq'
        exact hq'
      · rintro ⟨w, hw, rfl⟩ q
        let q' : Place K (RatFunc K) :=
          ⟨q.val.comap (mobiusEquiv K α).toRingHom,
            fun y => by
              obtain ⟨u, hu⟩ := q.property.1 y
              refine ⟨(mobiusEquiv K α).symm u, ?_⟩
              change q.val (mobiusEquiv K α ((mobiusEquiv K α).symm u)) = y
              rw [AlgEquiv.apply_symm_apply]; exact hu,
            fun c hc => by
              change q.val (mobiusEquiv K α (algebraMap K (RatFunc K) c)) = 1
              rw [(mobiusEquiv K α).commutes c]
              exact q.property.2 c hc⟩
        have hq' := (mem_riemannRoch_iff _ w).mp hw q'
        have heq_iff : q' = placeInfty K ↔ q = placeFin K α := by
          constructor
          · intro h
            apply place_ext
            intro u
            have hv := congrArg (fun r : Place K (RatFunc K) => r.val ((mobiusEquiv K α).symm u)) h
            change q.val (mobiusEquiv K α ((mobiusEquiv K α).symm u)) =
              (placeFin K α).val u at hv
            rwa [AlgEquiv.apply_symm_apply] at hv
          · intro h
            subst h
            apply place_ext
            intro u
            change RatFunc.inftyValuation K ((mobiusEquiv K α).symm (mobiusEquiv K α u)) =
              RatFunc.inftyValuation K u
            rw [AlgEquiv.symm_apply_apply]
        have hval_eq : Finsupp.single (placeInfty K) (m : ℤ) q' =
            Finsupp.single (placeFin K α) (m : ℤ) q := by
          by_cases h : q = placeFin K α
          · rw [h, heq_iff.mpr h, Finsupp.single_eq_same, Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (fun h' => h (heq_iff.mp h'))]
        rw [hval_eq] at hq'
        exact hq'
    have hinf := riemannRoch_single_infty_finrank (K := K) m
    have : Module.Finite K (riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (m : ℤ))) := hinf.1
    have hfin : Module.Finite K (riemannRoch K (RatFunc K) (Finsupp.single (placeFin K α) (m : ℤ))) := by
      rw [hmap]
      exact Module.Finite.equiv ((mobiusEquiv K α).toLinearEquiv.submoduleMap _)
    have hrank : Module.finrank K (riemannRoch K (RatFunc K) (Finsupp.single (placeFin K α) (m : ℤ))) = m + 1 := by
      rw [hmap, ← ((mobiusEquiv K α).toLinearEquiv.submoduleMap _).finrank_eq]
      exact hinf.2
    exact ⟨hfin, by omega⟩

lemma exists_divisor_poly_sq_mul [IsAlgClosed K]
    (P : K[X]) (hP0 : P ≠ 0) (r : RatFunc K) (hr0 : r ≠ 0) :
    ∃ D : Divisor K (RatFunc K),
      (∀ z : RatFunc K, z ∈ riemannRoch K (RatFunc K) D ↔
        ∃ f ∈ Polynomial.degreeLT K 5,
          z = r * (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) (P ^ 2))) ∧
      Module.finrank K (riemannRoch K (RatFunc K) D) = 5 := by
  let D_P : Divisor K (RatFunc K) :=
    Finsupp.single (placeInfty K) (4 - 2 * (P.natDegree : ℤ)) +
      ∑ α ∈ P.roots.toFinset, Finsupp.single (placeFin K α) (2 * (P.rootMultiplicity α : ℤ))
  let D_r : Divisor K (RatFunc K) :=
    Finsupp.single (placeInfty K) ((r.num.natDegree : ℤ) - (r.denom.natDegree : ℤ)) +
      ∑ α ∈ r.denom.roots.toFinset, Finsupp.single (placeFin K α) (r.denom.rootMultiplicity α : ℤ) -
      ∑ α ∈ r.num.roots.toFinset, Finsupp.single (placeFin K α) (r.num.rootMultiplicity α : ℤ)
  let D : Divisor K (RatFunc K) := D_P + D_r
  have hsum_infty : ∀ (s : Finset K) (f : K → ℤ),
      (∑ α ∈ s, Finsupp.single (placeFin K α) (f α)) (placeInfty K) = 0 := by
    intro s f
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun α _ => Finsupp.single_eq_of_ne (placeFin_ne_placeInfty α).symm
  have hsum_fin : ∀ (q : K[X]) (hq : q ≠ 0) (m : ℤ) (α : K),
      (∑ β ∈ q.roots.toFinset, Finsupp.single (placeFin K β) (m * (q.rootMultiplicity β : ℤ)))
        (placeFin K α) = m * (q.rootMultiplicity α : ℤ) := by
    intro q hq m α
    rw [Finsupp.finsetSum_apply]
    by_cases hα : α ∈ q.roots.toFinset
    · rw [Finset.sum_eq_single α]
      · exact Finsupp.single_eq_same
      · intro β _ hβα
        have hne : placeFin K α ≠ placeFin K β := fun heq => hβα (placeFin_injective heq.symm)
        exact Finsupp.single_eq_of_ne hne
      · intro h; exact absurd hα h
    · rw [Finset.sum_eq_zero]
      · have hnot : α ∉ q.roots := fun h => hα (Multiset.mem_toFinset.mpr h)
        have hmult0 : q.rootMultiplicity α = 0 := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr hnot
        simp [hmult0]
      · intro β hβ
        have hne : placeFin K α ≠ placeFin K β := fun heq => hα (placeFin_injective heq ▸ hβ)
        exact Finsupp.single_eq_of_ne hne
  have hD_val : ∀ q : Place K (RatFunc K),
      WithZero.exp (D q) * q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) =
        WithZero.exp (Finsupp.single (placeInfty K) (4 : ℤ) q) * q.val r := by
    intro q
    have hP2_0 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0
    have hrnum0 : r.num ≠ 0 := RatFunc.num_ne_zero hr0
    have hrden0 : r.denom ≠ 0 := r.denom_ne_zero
    rcases place_eq_infty_or_fin q with rfl | ⟨α, rfl⟩
    · have hDinf : D (placeInfty K) =
          (4 - 2 * (P.natDegree : ℤ)) + ((r.num.natDegree : ℤ) - (r.denom.natDegree : ℤ)) := by
        simp only [D, D_P, D_r, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
          hsum_infty, add_zero, sub_zero]
      rw [hDinf, Finsupp.single_eq_same, placeInfty_poly hP2_0, Polynomial.natDegree_pow]
      conv_rhs => rw [← RatFunc.num_div_denom r]
      rw [map_div₀, placeInfty_poly hrnum0, placeInfty_poly hrden0,
        ← WithZero.exp_add, ← WithZero.exp_sub, ← WithZero.exp_add]
      congr 1
      push_cast
      ring
    · have hDfin : D (placeFin K α) =
          2 * (P.rootMultiplicity α : ℤ) +
          ((r.denom.rootMultiplicity α : ℤ) - (r.num.rootMultiplicity α : ℤ)) := by
        have h1 := hsum_fin P hP0 2 α
        have h2 := hsum_fin r.denom hrden0 1 α
        have h3 := hsum_fin r.num hrnum0 1 α
        simp only [one_mul] at h2 h3
        simp only [D, D_P, D_r, Finsupp.add_apply, Finsupp.sub_apply,
          Finsupp.single_eq_of_ne (placeFin_ne_placeInfty α), zero_add, h1, h2, h3]
      rw [hDfin, Finsupp.single_eq_of_ne (placeFin_ne_placeInfty α), placeFin_poly α hP2_0]
      have hmult_sq : (P ^ 2).rootMultiplicity α = 2 * P.rootMultiplicity α := by
        rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hP0 hP0)]
        omega
      rw [hmult_sq]
      conv_rhs => rw [← RatFunc.num_div_denom r]
      rw [map_div₀, placeFin_poly α hrnum0, placeFin_poly α hrden0,
        ← WithZero.exp_add, ← WithZero.exp_sub, ← WithZero.exp_add]
      congr 1
      push_cast
      ring
  have hP2_ne0 : algebraMap K[X] (RatFunc K) (P ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hP0)
  let c : RatFunc K := r / algebraMap K[X] (RatFunc K) (P ^ 2)
  have hc0 : c ≠ 0 := div_ne_zero hr0 hP2_ne0
  let ψ : RatFunc K ≃ₗ[K] RatFunc K :=
    { toFun := fun w => c * w
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun a x => by simp [Algebra.smul_def]; ring
      invFun := fun w => c⁻¹ * w
      left_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] }
  have hD_map : riemannRoch K (RatFunc K) D =
      (riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (4 : ℤ))).map ψ.toLinearMap := by
    ext z
    rw [mem_riemannRoch_iff]
    constructor
    · intro hz
      refine ⟨c⁻¹ * z, (mem_riemannRoch_iff _ _).mpr fun q => ?_, ?_⟩
      · have hq := hz q
        have hP2v : q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hP2_ne0
        have hrv : q.val r ≠ 0 := (Valuation.ne_zero_iff _).mpr hr0
        have hmul := mul_le_mul' hq (le_rfl : q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) ≤ _)
        have hDv := hD_val q
        change q.val z * q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) ≤
          WithZero.exp (D q) * q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) at hmul
        rw [hDv] at hmul
        have hmul2 := mul_le_mul' (le_rfl : (q.val r)⁻¹ ≤ _) hmul
        rw [map_mul, map_inv₀, map_div₀, inv_div]
        calc q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) / q.val r * q.val z
            = (q.val r)⁻¹ * (q.val z * q.val (algebraMap K[X] (RatFunc K) (P ^ 2))) := by
              rw [div_eq_mul_inv]; ac_rfl
          _ ≤ (q.val r)⁻¹ * (WithZero.exp (Finsupp.single (placeInfty K) (4 : ℤ) q) * q.val r) := hmul2
          _ = WithZero.exp (Finsupp.single (placeInfty K) (4 : ℤ) q) := by
              rw [mul_comm _ (q.val r), ← mul_assoc, inv_mul_cancel₀ hrv, one_mul]
      · change c * (c⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    · rintro ⟨w, hw, rfl⟩ q
      have hqw := (mem_riemannRoch_iff _ w).mp hw q
      have hP2v : q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hP2_ne0
      have hmul := mul_le_mul' hqw (le_rfl : q.val r ≤ _)
      have hDv := hD_val q
      change q.val w * q.val r ≤
        WithZero.exp (Finsupp.single (placeInfty K) (4 : ℤ) q) * q.val r at hmul
      rw [← hDv] at hmul
      have hmul2 := mul_le_mul' hmul
        (le_rfl : (q.val (algebraMap K[X] (RatFunc K) (P ^ 2)))⁻¹ ≤ _)
      change q.val (c * w) ≤ WithZero.exp (D q)
      rw [map_mul, map_div₀, div_eq_mul_inv]
      calc q.val r * (q.val (algebraMap K[X] (RatFunc K) (P ^ 2)))⁻¹ * q.val w
          = q.val w * q.val r * (q.val (algebraMap K[X] (RatFunc K) (P ^ 2)))⁻¹ := by ac_rfl
        _ ≤ WithZero.exp (D q) * q.val (algebraMap K[X] (RatFunc K) (P ^ 2)) *
            (q.val (algebraMap K[X] (RatFunc K) (P ^ 2)))⁻¹ := hmul2
        _ = WithZero.exp (D q) := by
            rw [mul_assoc, mul_inv_cancel₀ hP2v, mul_one]
  have hrr4 : riemannRoch K (RatFunc K) (Finsupp.single (placeInfty K) (4 : ℤ)) =
      (Polynomial.degreeLT K 5).map (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap :=
    riemannRoch_single_infty 4
  refine ⟨D, fun z => ?_, ?_⟩
  · rw [hD_map, hrr4]
    constructor
    · rintro ⟨w, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f, hf, ?_⟩
      change c * algebraMap K[X] (RatFunc K) f =
        r * (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) (P ^ 2))
      dsimp only [c]
      ring
    · rintro ⟨f, hf, rfl⟩
      refine ⟨algebraMap K[X] (RatFunc K) f, ⟨f, hf, rfl⟩, ?_⟩
      change c * algebraMap K[X] (RatFunc K) f =
        r * (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) (P ^ 2))
      dsimp only [c]
      ring
  · rw [hD_map, ← (ψ.submoduleMap _).finrank_eq]
    exact (riemannRoch_single_infty_finrank (K := K) 4).2

end RatFuncPlaces

section ConicSpan

lemma degreeLT_five_le_span {K : Type} [Field K]
    (P L : K[X]) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ 2)
    (hL0 : L ≠ 0) (hLdeg : L.natDegree ≤ 1)
    (hcop : ∀ α : K, L.eval α = 0 → P.eval α ≠ 0)
    (hdeg0 : L.natDegree = 0 → P.natDegree = 2) :
    Polynomial.degreeLT K 5 ≤
      Submodule.span K ({P ^ 2, P * L, Polynomial.X * P * L,
        L ^ 2, Polynomial.X * L ^ 2, Polynomial.X ^ 2 * L ^ 2} : Set K[X]) := by
  let W : Submodule K K[X] :=
    Submodule.span K ({P ^ 2, P * L, Polynomial.X * P * L,
      L ^ 2, Polynomial.X * L ^ 2, Polynomial.X ^ 2 * L ^ 2} : Set K[X])
  have hP2_W : P ^ 2 ∈ W := Submodule.subset_span (by simp)
  have hPL_W : P * L ∈ W := Submodule.subset_span (by simp)
  have hXPL_W : Polynomial.X * P * L ∈ W := Submodule.subset_span (by simp)
  have hL2_W : L ^ 2 ∈ W := Submodule.subset_span (by simp)
  have hXL2_W : Polynomial.X * L ^ 2 ∈ W := Submodule.subset_span (by simp)
  have hX2L2_W : Polynomial.X ^ 2 * L ^ 2 ∈ W := Submodule.subset_span (by simp)
  rcases Nat.eq_zero_or_pos L.natDegree with hL0deg | hLpos
  · have hP2deg : P.natDegree = 2 := hdeg0 hL0deg
    have hL_eq : L = Polynomial.C (L.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hL0deg
    have hc0 : L.coeff 0 ≠ 0 := fun h => hL0 (by rw [hL_eq, h, map_zero])
    have hc0_sq : (L.coeff 0) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    have hL2_eq : L ^ 2 = Polynomial.C ((L.coeff 0) ^ 2) := by
      conv_lhs => rw [hL_eq]
      rw [← map_pow]
    have h1_W : (1 : K[X]) ∈ W := by
      have h := W.smul_mem ((L.coeff 0) ^ 2)⁻¹ hL2_W
      rw [hL2_eq, Algebra.smul_def, Polynomial.algebraMap_eq, ← map_mul,
        inv_mul_cancel₀ hc0_sq, map_one] at h
      exact h
    have hX_W : (Polynomial.X : K[X]) ∈ W := by
      have h := W.smul_mem ((L.coeff 0) ^ 2)⁻¹ hXL2_W
      rw [hL2_eq, Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc,
        mul_comm _ Polynomial.X, mul_assoc, ← map_mul, inv_mul_cancel₀ hc0_sq,
        map_one, mul_one] at h
      exact h
    have hX2_W : (Polynomial.X ^ 2 : K[X]) ∈ W := by
      have h := W.smul_mem ((L.coeff 0) ^ 2)⁻¹ hX2L2_W
      rw [hL2_eq, Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc,
        mul_comm _ (Polynomial.X ^ 2), mul_assoc, ← map_mul, inv_mul_cancel₀ hc0_sq,
        map_one, mul_one] at h
      exact h
    have hP_eq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
        Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, hP2deg]
      simp [Finset.sum_range_succ, add_assoc]
    have hp2_ne : P.coeff 2 ≠ 0 := by
      rw [← hP2deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hX3_W : (Polynomial.X ^ 3 : K[X]) ∈ W := by
      have hXPL_eq : Polynomial.X * P * L =
          (P.coeff 0 * L.coeff 0) • Polynomial.X +
          (P.coeff 1 * L.coeff 0) • Polynomial.X ^ 2 +
          (P.coeff 2 * L.coeff 0) • Polynomial.X ^ 3 := by
        conv_lhs => rw [hP_eq, hL_eq]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
        ring
      have hsub : (P.coeff 2 * L.coeff 0) • Polynomial.X ^ 3 ∈ W := by
        have h1 : (P.coeff 2 * L.coeff 0) • Polynomial.X ^ 3 =
            Polynomial.X * P * L -
            (P.coeff 0 * L.coeff 0) • Polynomial.X -
            (P.coeff 1 * L.coeff 0) • Polynomial.X ^ 2 := by
          rw [hXPL_eq]; abel
        rw [h1]
        exact W.sub_mem (W.sub_mem hXPL_W (W.smul_mem _ hX_W)) (W.smul_mem _ hX2_W)
      have h2 := W.smul_mem (P.coeff 2 * L.coeff 0)⁻¹ hsub
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hp2_ne hc0), one_smul] at h2
      exact h2
    have hX4_W : (Polynomial.X ^ 4 : K[X]) ∈ W := by
      have hP2_eq : P ^ 2 =
          (P.coeff 0 ^ 2) • (1 : K[X]) +
          (2 * P.coeff 0 * P.coeff 1) • Polynomial.X +
          (P.coeff 1 ^ 2 + 2 * P.coeff 0 * P.coeff 2) • Polynomial.X ^ 2 +
          (2 * P.coeff 1 * P.coeff 2) • Polynomial.X ^ 3 +
          (P.coeff 2 ^ 2) • Polynomial.X ^ 4 := by
        conv_lhs => rw [hP_eq]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_add, map_mul, map_pow, map_ofNat]
        ring
      have hsub : (P.coeff 2 ^ 2) • Polynomial.X ^ 4 ∈ W := by
        have h1 : (P.coeff 2 ^ 2) • Polynomial.X ^ 4 =
            P ^ 2 - (P.coeff 0 ^ 2) • (1 : K[X]) -
            (2 * P.coeff 0 * P.coeff 1) • Polynomial.X -
            (P.coeff 1 ^ 2 + 2 * P.coeff 0 * P.coeff 2) • Polynomial.X ^ 2 -
            (2 * P.coeff 1 * P.coeff 2) • Polynomial.X ^ 3 := by
          rw [hP2_eq]; abel
        rw [h1]
        exact W.sub_mem (W.sub_mem (W.sub_mem (W.sub_mem hP2_W (W.smul_mem _ h1_W))
          (W.smul_mem _ hX_W)) (W.smul_mem _ hX2_W)) (W.smul_mem _ hX3_W)
      have h2 := W.smul_mem (P.coeff 2 ^ 2)⁻¹ hsub
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hp2_ne), one_smul] at h2
      exact h2
    intro f hf
    have hf_sum : f = ∑ i ∈ Finset.range 5, f.coeff i • Polynomial.X ^ i := by
      have hdeg_lt : f.degree < (5 : ℕ) := Polynomial.mem_degreeLT.mp hf
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (n := 5) f (by
        rcases eq_or_ne f 0 with rfl | hf0
        · simp
        · rw [Polynomial.degree_eq_natDegree hf0] at hdeg_lt
          exact_mod_cast hdeg_lt)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    rw [hf_sum]
    refine W.sum_mem fun i hi => W.smul_mem _ ?_
    have hi5 : i < 5 := Finset.mem_range.mp hi
    interval_cases i
    · simpa using h1_W
    · simpa using hX_W
    · exact hX2_W
    · exact hX3_W
    · exact hX4_W
  · have hL1 : L.natDegree = 1 := by omega
    have hc1 : L.coeff 1 ≠ 0 := by
      rw [← hL1]
      exact Polynomial.leadingCoeff_ne_zero.mpr hL0
    let α : K := -(L.coeff 0) / L.coeff 1
    let Y : K[X] := Polynomial.X - Polynomial.C α
    have hL_eq : L = Polynomial.C (L.coeff 1) * Y := by
      have h1 : L = Polynomial.C (L.coeff 0) + Polynomial.C (L.coeff 1) * Polynomial.X := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow L, hL1]
        simp [Finset.sum_range_succ]
      conv_lhs => rw [h1]
      dsimp only [Y, α]
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hc1, map_neg, sub_neg_eq_add, add_comm]
    have hL_eval : L.eval α = 0 := by
      rw [hL_eq]
      simp [Y]
    have hP_eval : P.eval α ≠ 0 := hcop α hL_eval
    have hY2_W : Y ^ 2 ∈ W := by
      have hL2_eq : L ^ 2 = (L.coeff 1 ^ 2) • Y ^ 2 := by
        conv_lhs => rw [hL_eq]
        rw [mul_pow, Algebra.smul_def, Polynomial.algebraMap_eq, map_pow]
      have h := W.smul_mem (L.coeff 1 ^ 2)⁻¹ hL2_W
      rw [hL2_eq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc1), one_smul] at h
      exact h
    have hY3_W : Y ^ 3 ∈ W := by
      have hcomb : Polynomial.X * L ^ 2 - α • L ^ 2 ∈ W :=
        W.sub_mem hXL2_W (W.smul_mem α hL2_W)
      have heq : Polynomial.X * L ^ 2 - α • L ^ 2 = (L.coeff 1 ^ 2) • Y ^ 3 := by
        conv_lhs => rw [hL_eq]
        dsimp only [Y]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_pow]
        ring
      have h := W.smul_mem (L.coeff 1 ^ 2)⁻¹ hcomb
      rw [heq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc1), one_smul] at h
      exact h
    have hY4_W : Y ^ 4 ∈ W := by
      have hcomb : Polynomial.X ^ 2 * L ^ 2 - (2 * α) • (Polynomial.X * L ^ 2) +
          (α ^ 2) • L ^ 2 ∈ W :=
        W.add_mem (W.sub_mem hX2L2_W (W.smul_mem _ hXL2_W)) (W.smul_mem _ hL2_W)
      have heq : Polynomial.X ^ 2 * L ^ 2 - (2 * α) • (Polynomial.X * L ^ 2) +
          (α ^ 2) • L ^ 2 = (L.coeff 1 ^ 2) • Y ^ 4 := by
        conv_lhs => rw [hL_eq]
        dsimp only [Y]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, map_pow, map_ofNat]
        ring
      have h := W.smul_mem (L.coeff 1 ^ 2)⁻¹ hcomb
      rw [heq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc1), one_smul] at h
      exact h
    have htaylor_expand : ∀ (q : K[X]) (k : ℕ), q.natDegree < k →
        q = ∑ i ∈ Finset.range k, ((Polynomial.taylor α q).coeff i) • Y ^ i := by
      intro q k hqk
      have ht_deg : (Polynomial.taylor α q).natDegree < k := by
        rw [Polynomial.natDegree_taylor]; exact hqk
      conv_lhs => rw [← Polynomial.sum_taylor_eq q α, Polynomial.sum_def]
      rw [Finset.sum_subset
        (fun i hi => Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt ht_deg))
        (fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    have hP_taylor : P = Polynomial.C (P.eval α) +
        Polynomial.C ((Polynomial.taylor α P).coeff 1) * Y +
        Polynomial.C ((Polynomial.taylor α P).coeff 2) * Y ^ 2 := by
      have h := htaylor_expand P 3 (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add] at h
      simpa only [Algebra.smul_def, Polynomial.algebraMap_eq, pow_zero, mul_one, pow_one,
        Polynomial.taylor_coeff_zero] using h
    have hY1_W : Y ∈ W := by
      have hPL_eq : P * L =
          (P.eval α * L.coeff 1) • Y +
          ((Polynomial.taylor α P).coeff 1 * L.coeff 1) • Y ^ 2 +
          ((Polynomial.taylor α P).coeff 2 * L.coeff 1) • Y ^ 3 := by
        conv_lhs => rw [hP_taylor, hL_eq]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
        ring
      have hsub : (P.eval α * L.coeff 1) • Y ∈ W := by
        have h1 : (P.eval α * L.coeff 1) • Y =
            P * L -
            ((Polynomial.taylor α P).coeff 1 * L.coeff 1) • Y ^ 2 -
            ((Polynomial.taylor α P).coeff 2 * L.coeff 1) • Y ^ 3 := by
          rw [hPL_eq]; abel
        rw [h1]
        exact W.sub_mem (W.sub_mem hPL_W (W.smul_mem _ hY2_W)) (W.smul_mem _ hY3_W)
      have h := W.smul_mem (P.eval α * L.coeff 1)⁻¹ hsub
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hP_eval hc1), one_smul] at h
      exact h
    have hY0_W : (1 : K[X]) ∈ W := by
      set a0 := P.eval α
      set a1 := (Polynomial.taylor α P).coeff 1
      set a2 := (Polynomial.taylor α P).coeff 2
      have hP2_eq : P ^ 2 =
          (a0 ^ 2) • (1 : K[X]) +
          (2 * a0 * a1) • Y +
          (a1 ^ 2 + 2 * a0 * a2) • Y ^ 2 +
          (2 * a1 * a2) • Y ^ 3 +
          (a2 ^ 2) • Y ^ 4 := by
        conv_lhs => rw [hP_taylor]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_add, map_mul, map_pow, map_ofNat]
        ring
      have hsub : (a0 ^ 2) • (1 : K[X]) ∈ W := by
        have h1 : (a0 ^ 2) • (1 : K[X]) =
            P ^ 2 - (2 * a0 * a1) • Y - (a1 ^ 2 + 2 * a0 * a2) • Y ^ 2 -
            (2 * a1 * a2) • Y ^ 3 - (a2 ^ 2) • Y ^ 4 := by
          rw [hP2_eq]; abel
        rw [h1]
        exact W.sub_mem (W.sub_mem (W.sub_mem (W.sub_mem hP2_W (W.smul_mem _ hY1_W))
          (W.smul_mem _ hY2_W)) (W.smul_mem _ hY3_W)) (W.smul_mem _ hY4_W)
      have h := W.smul_mem (a0 ^ 2)⁻¹ hsub
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hP_eval), one_smul] at h
      exact h
    intro f hf
    have hdeg_lt : f.degree < (5 : ℕ) := Polynomial.mem_degreeLT.mp hf
    have hf_nat : f.natDegree < 5 := by
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · rw [Polynomial.degree_eq_natDegree hf0] at hdeg_lt
        exact_mod_cast hdeg_lt
    have hf_sum := htaylor_expand f 5 hf_nat
    rw [hf_sum]
    refine W.sum_mem fun i hi => W.smul_mem _ ?_
    have hi5 : i < 5 := Finset.mem_range.mp hi
    interval_cases i
    · simpa using hY0_W
    · simpa using hY1_W
    · exact hY2_W
    · exact hY3_W
    · exact hY4_W

end ConicSpan

theorem main : OMA.R_arxiv_2609_06822_R1.H1 := by
  classical
  intro K _ _ F _ _ hns S hfin hrank3 s hsS hs0 hS_adjoin hmul_le
  let φ : F ≃ₗ[K] F :=
    { toFun := fun z => s⁻¹ * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => by simp [Algebra.smul_def]; ring
      invFun := fun z => s * z
      left_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] }
  let φ₂ : F ≃ₗ[K] F :=
    { toFun := fun z => s ^ 2 * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => by simp [Algebra.smul_def]; ring
      invFun := fun z => (s ^ 2)⁻¹ * z
      left_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs0), one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs0), one_mul] }
  let S' : Submodule K F := S.map φ.toLinearMap
  have hS'_fin : Module.Finite K S' := Module.Finite.equiv (φ.submoduleMap S)
  have hS'_rank : Module.finrank K S' = Module.finrank K S :=
    (φ.submoduleMap S).finrank_eq.symm
  have h1S' : (1 : F) ∈ S' := ⟨s, hsS, inv_mul_cancel₀ hs0⟩
  have hS'_adjoin : IntermediateField.adjoin K (S' : Set F) = ⊤ := hS_adjoin
  have hS'2_map : (S' * S' : Submodule K F).map φ₂.toLinearMap = S * S := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      refine Submodule.mul_induction_on hw ?_ ?_
      · rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩
        change s ^ 2 * (s⁻¹ * a * (s⁻¹ * b)) ∈ S * S
        have heq : s ^ 2 * (s⁻¹ * a * (s⁻¹ * b)) = a * b := by field_simp [hs0]
        rw [heq]
        exact Submodule.mul_mem_mul haS hbS
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    · intro w hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro a ha b hb
        refine ⟨(s⁻¹ * a) * (s⁻¹ * b),
          Submodule.mul_mem_mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩, ?_⟩
        change s ^ 2 * (s⁻¹ * a * (s⁻¹ * b)) = a * b
        field_simp [hs0]
      · intro x y hx hy
        exact Submodule.add_mem _ hx hy
  have hS'2_rank : Module.finrank K (S' * S' : Submodule K F) =
      Module.finrank K (S * S : Submodule K F) := by
    rw [← hS'2_map]
    exact (φ₂.submoduleMap (S' * S')).finrank_eq
  obtain ⟨b, ⟨hpos, hb0⟩, hb_li, hb_span⟩ := exists_basis_with_one S' h1S'
  have hS'_rank3 : Module.finrank K S' ≤ 3 := by rw [hS'_rank]; exact hrank3
  have hmul_le' : Module.finrank K (S' * S' : Submodule K F) + 4 ≤ 3 * Module.finrank K S' := by
    rw [hS'2_rank, hS'_rank]; exact hmul_le
  have hS'2_fin : Module.Finite K (S' * S' : Submodule K F) := by
    have hsp : (S' * S' : Submodule K F) ≤
        Submodule.span K (Set.range fun p : Fin (Module.finrank K S') × Fin (Module.finrank K S') =>
          b p.1 * b p.2) := by
      intro w hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro x hx y hy
        rw [← hb_span] at hx hy
        refine Submodule.span_induction (p := fun u _ => u * y ∈ _) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          refine Submodule.span_induction (p := fun v _ => b i * v ∈ _) ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨(i, j), rfl⟩
          · rw [mul_zero]; exact zero_mem _
          · intro u v _ _ hu hv; rw [mul_add]; exact add_mem hu hv
          · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
        · rw [zero_mul]; exact zero_mem _
        · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv
        · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
      · intro x y hx hy; exact add_mem hx hy
    have : Module.Finite K (Submodule.span K
        (Set.range fun p : Fin (Module.finrank K S') × Fin (Module.finrank K S') =>
          b p.1 * b p.2)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    exact Module.Finite.of_injective (Submodule.inclusion hsp) (Submodule.inclusion_injective hsp)
  have hrank_eq3 : Module.finrank K S' = 3 := by
    by_contra hne3
    have hle2 : Module.finrank K S' ≤ 2 := by omega
    have hne1 : Module.finrank K S' ≠ 1 := by omega
    have heq2 : Module.finrank K S' = 2 := by omega
    let x : F := b ⟨1, by omega⟩
    have hx_mem : x ∈ S' := hb_span ▸ Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
    have hx_tr : Transcendental K x := by
      intro halg
      have : Algebra.IsAlgebraic K K⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
      have hbot : K⟮x⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K⟮x⟯
      have hmem : x ∈ (⊥ : IntermediateField K F) :=
        hbot ▸ IntermediateField.mem_adjoin_simple_self K x
      obtain ⟨c, hc⟩ := hmem
      have hrel := Fintype.linearIndependent_iff.mp hb_li
        (fun i => if i = ⟨0, hpos⟩ then c else if i = ⟨1, by omega⟩ then -1 else 0)
      have hsum : ∑ i : Fin (Module.finrank K S'),
          (if i = ⟨0, hpos⟩ then c else if i = ⟨1, by omega⟩ then -1 else 0) • b i = 0 := by
        have hfin2 : (Finset.univ : Finset (Fin (Module.finrank K S'))) =
            {⟨0, hpos⟩, ⟨1, by omega⟩} := by
          ext ⟨k, hk⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
          omega
        rw [hfin2, Finset.sum_pair (by simp [Fin.ext_iff])]
        simp only [Fin.mk.injEq, one_ne_zero, ↓reduceIte, hb0, neg_smul, one_smul]
        have hc' : algebraMap K F c = x := hc
        rw [Algebra.smul_def, mul_one, hc']
        exact add_neg_cancel x
      have hneg1 := hrel hsum ⟨1, by omega⟩
      simp only [Fin.mk.injEq, one_ne_zero, ↓reduceIte] at hneg1
      exact neg_ne_zero.mpr one_ne_zero hneg1
    let v : Fin 3 → (S' * S' : Submodule K F) :=
      ![⟨1, by simpa using Submodule.mul_mem_mul h1S' h1S'⟩,
        ⟨x, by simpa using Submodule.mul_mem_mul h1S' hx_mem⟩,
        ⟨x ^ 2, by rw [sq]; exact Submodule.mul_mem_mul hx_mem hx_mem⟩]
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congrArg Subtype.val hc
      rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at hval
      simp only [SetLike.val_smul, Fin.sum_univ_three, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hval
      let q : K[X] := Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 2) * Polynomial.X ^ 2
      have hq_eval : Polynomial.aeval x q = 0 := by
        simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        simpa [Algebra.smul_def] using hval
      have hq0 : q = 0 := by
        by_contra h0
        exact hx_tr ⟨q, h0, hq_eval⟩
      intro i
      fin_cases i
      · have h := congrArg (fun p : K[X] => p.coeff 0) hq0
        simpa [q] using h
      · have h := congrArg (fun p : K[X] => p.coeff 1) hq0
        simpa [q, Polynomial.coeff_X] using h
      · have h := congrArg (fun p : K[X] => p.coeff 2) hq0
        simpa [q, Polynomial.coeff_X_pow] using h
    have hcard := hv_li.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  have h1lt : 1 < Module.finrank K S' := by omega
  have h2lt : 2 < Module.finrank K S' := by omega
  let x : F := b ⟨1, h1lt⟩
  let y : F := b ⟨2, h2lt⟩
  have hx_S' : x ∈ S' := hb_span ▸ Submodule.subset_span ⟨⟨1, h1lt⟩, rfl⟩
  have hy_S' : y ∈ S' := hb_span ▸ Submodule.subset_span ⟨⟨2, h2lt⟩, rfl⟩
  have hli3 : ∀ (c0 c1 c2 : K), c0 • (1 : F) + c1 • x + c2 • y = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    intro c0 c1 c2 hsum
    let cf : Fin (Module.finrank K S') → K := fun i =>
      if i.val = 0 then c0 else if i.val = 1 then c1 else c2
    have hsum' : ∑ i : Fin (Module.finrank K S'), cf i • b i = 0 := by
      have hfin3 : (Finset.univ : Finset (Fin (Module.finrank K S'))) =
          {⟨0, hpos⟩, ⟨1, h1lt⟩, ⟨2, h2lt⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
        omega
      rw [hfin3, Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_pair (by simp [Fin.ext_iff])]
      simp only [cf, hb0, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        Nat.reduceEqDiff]
      rw [← add_assoc]
      exact hsum
    have h0 := Fintype.linearIndependent_iff.mp hb_li cf hsum'
    exact ⟨by simpa [cf] using h0 ⟨0, hpos⟩,
      by simpa [cf] using h0 ⟨1, h1lt⟩,
      by simpa [cf] using h0 ⟨2, h2lt⟩⟩
  let w6 : Fin 6 → (S' * S' : Submodule K F) :=
    ![⟨1, by simpa using Submodule.mul_mem_mul h1S' h1S'⟩,
      ⟨x, by simpa using Submodule.mul_mem_mul h1S' hx_S'⟩,
      ⟨y, by simpa using Submodule.mul_mem_mul h1S' hy_S'⟩,
      ⟨x ^ 2, by rw [sq]; exact Submodule.mul_mem_mul hx_S' hx_S'⟩,
      ⟨x * y, Submodule.mul_mem_mul hx_S' hy_S'⟩,
      ⟨y ^ 2, by rw [sq]; exact Submodule.mul_mem_mul hy_S' hy_S'⟩]
  have hw6_dep : ¬ LinearIndependent K w6 := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hw6_dep
  obtain ⟨c, hc_sum, ⟨i₀, hi₀⟩⟩ := hw6_dep
  have hval6 := congrArg Subtype.val hc_sum
  rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at hval6
  simp only [SetLike.val_smul, Fin.sum_univ_six, w6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hval6
  set f0 := c 0
  set d0 := c 1
  set e0 := c 2
  set a0 := c 3
  set b0 := c 4
  set c0 := c 5
  have hquad_ne : a0 ≠ 0 ∨ b0 ≠ 0 ∨ c0 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨ha0, hb0', hc0'⟩
    have hlin : f0 • (1 : F) + d0 • x + e0 • y = 0 := by
      simpa [ha0, hb0', hc0'] using hval6
    obtain ⟨hf0, hd0, he0⟩ := hli3 f0 d0 e0 hlin
    fin_cases i₀ <;> exact hi₀ (by assumption)
  have hex_pt : ∃ x0 y0 : K,
      a0 * x0 ^ 2 + b0 * x0 * y0 + c0 * y0 ^ 2 + d0 * x0 + e0 * y0 + f0 = 0 := by
    by_cases hc0_ne : c0 ≠ 0
    · let qy : K[X] := Polynomial.C f0 + Polynomial.C e0 * Polynomial.X +
        Polynomial.C c0 * Polynomial.X ^ 2
      have hdeg_ne : qy.degree ≠ 0 := by
        intro h0
        have hc2 : qy.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h0]; decide)
        simp only [qy, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_mul_X_pow, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
          zero_add] at hc2
        exact hc0_ne hc2
      obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_root qy hdeg_ne
      refine ⟨0, y0, ?_⟩
      simp only [qy, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] at hy0
      linear_combination hy0
    · push Not at hc0_ne
      by_cases ha0_ne : a0 ≠ 0
      · let qx : K[X] := Polynomial.C f0 + Polynomial.C d0 * Polynomial.X +
          Polynomial.C a0 * Polynomial.X ^ 2
        have hdeg_ne : qx.degree ≠ 0 := by
          intro h0
          have hc2 : qx.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h0]; decide)
          simp only [qx, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
            Polynomial.coeff_C_mul_X_pow, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
            zero_add] at hc2
          exact ha0_ne hc2
        obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root qx hdeg_ne
        refine ⟨x0, 0, ?_⟩
        simp only [qx, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] at hx0
        linear_combination hx0
      · push Not at ha0_ne
        have hb0_ne : b0 ≠ 0 := by tauto
        by_cases he0_ne : e0 ≠ 0
        · refine ⟨0, -f0 / e0, ?_⟩
          rw [ha0_ne, hc0_ne]
          field_simp [he0_ne]
          ring
        · push Not at he0_ne
          refine ⟨1, -(d0 + f0) / b0, ?_⟩
          rw [ha0_ne, hc0_ne, he0_ne]
          field_simp [hb0_ne]
          ring
  obtain ⟨x0, y0, hpt⟩ := hex_pt
  let u : F := x - algebraMap K F x0
  let v : F := y - algebraMap K F y0
  have hu_S' : u ∈ S' := by
    have h1 : algebraMap K F x0 = x0 • (1 : F) := by rw [Algebra.smul_def, mul_one]
    rw [show u = x - x0 • (1 : F) by rw [← h1]]
    exact S'.sub_mem hx_S' (S'.smul_mem x0 h1S')
  have hv_S' : v ∈ S' := by
    have h1 : algebraMap K F y0 = y0 • (1 : F) := by rw [Algebra.smul_def, mul_one]
    rw [show v = y - y0 • (1 : F) by rw [← h1]]
    exact S'.sub_mem hy_S' (S'.smul_mem y0 h1S')
  have hli_uv : ∀ (r0 r1 r2 : K), r0 • (1 : F) + r1 • u + r2 • v = 0 →
      r0 = 0 ∧ r1 = 0 ∧ r2 = 0 := by
    intro r0 r1 r2 hsum
    have hrew : (r0 - r1 * x0 - r2 * y0) • (1 : F) + r1 • x + r2 • y = 0 := by
      have h1 : r0 • (1 : F) + r1 • u + r2 • v =
          (r0 - r1 * x0 - r2 * y0) • (1 : F) + r1 • x + r2 • y := by
        dsimp only [u, v]
        simp only [Algebra.smul_def, map_sub, map_mul]
        ring
      rwa [← h1]
    obtain ⟨h0, h1, h2⟩ := hli3 _ _ _ hrew
    exact ⟨by rw [h1, h2] at h0; simp at h0; exact h0, h1, h2⟩
  have hu0 : u ≠ 0 := by
    intro h0
    have h := hli_uv 0 1 0 (by simp [h0])
    exact one_ne_zero h.2.1
  let d1 : K := 2 * a0 * x0 + b0 * y0 + d0
  let e1 : K := b0 * x0 + 2 * c0 * y0 + e0
  have hquad_uv : a0 • u ^ 2 + b0 • (u * v) + c0 • v ^ 2 + d1 • u + e1 • v = 0 := by
    have hptF : algebraMap K F (a0 * x0 ^ 2 + b0 * x0 * y0 + c0 * y0 ^ 2 + d0 * x0 + e0 * y0 + f0) = 0 := by
      rw [hpt, map_zero]
    have hx_eq : x = u + algebraMap K F x0 := by dsimp only [u]; ring
    have hy_eq : y = v + algebraMap K F y0 := by dsimp only [v]; ring
    rw [hx_eq, hy_eq] at hval6
    simp only [Algebra.smul_def, d1, e1, map_add, map_mul, map_pow, map_ofNat] at hval6 hptF ⊢
    linear_combination hval6 - hptF
  let t : F := v / u
  let P : K[X] := Polynomial.C a0 + Polynomial.C b0 * Polynomial.X + Polynomial.C c0 * Polynomial.X ^ 2
  let L : K[X] := -(Polynomial.C d1 + Polynomial.C e1 * Polynomial.X)
  have hP0 : P ≠ 0 := by
    intro h0
    have hc0' := congrArg (fun p : K[X] => p.coeff 0) h0
    have hc1' := congrArg (fun p : K[X] => p.coeff 1) h0
    have hc2' := congrArg (fun p : K[X] => p.coeff 2) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, ↓reduceIte, zero_ne_one, OfNat.ofNat_ne_zero, one_ne_zero,
      Nat.reduceEqDiff, add_zero, zero_add, Polynomial.coeff_zero] at hc0' hc1' hc2'
    tauto
  have hPdeg : P.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hLdeg : L.natDegree ≤ 1 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hPt_ne0 : Polynomial.aeval t P ≠ 0 := by
    intro h0
    have halg : IsAlgebraic K t := ⟨P, hP0, h0⟩
    have : Algebra.IsAlgebraic K K⟮t⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hbot : K⟮t⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K⟮t⟯
    have hmem : t ∈ (⊥ : IntermediateField K F) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self K t
    obtain ⟨lam, hlam⟩ := hmem
    have hv_eq : v = lam • u := by
      have htu : t * u = v := div_mul_cancel₀ v hu0
      have hlam' : algebraMap K F lam = t := hlam
      rw [← htu, ← hlam', Algebra.smul_def]
    have hcontra := hli_uv 0 lam (-1) (by rw [hv_eq]; simp)
    exact neg_ne_zero.mpr one_ne_zero hcontra.2.2
  have hPu_eq : Polynomial.aeval t P * u = Polynomial.aeval t L := by
    have hv_eq : v = t * u := (div_mul_cancel₀ v hu0).symm
    have h1 : u * (Polynomial.aeval t P * u - Polynomial.aeval t L) = 0 := by
      simp only [P, L, map_neg, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [hv_eq] at hquad_uv
      simp only [Algebra.smul_def] at hquad_uv
      linear_combination hquad_uv
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hu0)
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPu_eq
    exact mul_ne_zero hPt_ne0 hu0 hPu_eq
  have hu_eq : u = Polynomial.aeval t L / Polynomial.aeval t P :=
    eq_div_of_mul_eq hPt_ne0 (by rw [mul_comm]; exact hPu_eq)
  have hv_eq : v = Polynomial.aeval t (Polynomial.X * L) / Polynomial.aeval t P := by
    rw [map_mul, Polynomial.aeval_X, mul_div_assoc, ← hu_eq]
    exact (div_mul_cancel₀ v hu0).symm
  have ht_top : K⟮t⟯ = ⊤ := by
    rw [eq_top_iff, ← hS'_adjoin, IntermediateField.adjoin_le_iff]
    intro z hz
    have hspan_uv : S' ≤ Submodule.span K ({1, u, v} : Set F) := by
      rw [← hb_span, Submodule.span_le]
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      have hk3 : k < 3 := by omega
      interval_cases k
      · rw [hb0]; exact Submodule.subset_span (by simp)
      · have hx' : b ⟨1, hk⟩ = u + x0 • (1 : F) := by
          change x = x - algebraMap K F x0 + x0 • (1 : F)
          rw [Algebra.smul_def, mul_one]; ring
        rw [hx']
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ x0 (Submodule.subset_span (by simp)))
      · have hy' : b ⟨2, hk⟩ = v + y0 • (1 : F) := by
          change y = y - algebraMap K F y0 + y0 • (1 : F)
          rw [Algebra.smul_def, mul_one]; ring
        rw [hy']
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ y0 (Submodule.subset_span (by simp)))
    have haeval_mem : ∀ q : K[X], Polynomial.aeval t q ∈ K⟮t⟯ := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact K⟮t⟯.add_mem ih₁ ih₂
      | monomial k r =>
        rw [Polynomial.aeval_monomial]
        exact K⟮t⟯.mul_mem (K⟮t⟯.algebraMap_mem r)
          (pow_mem (IntermediateField.mem_adjoin_simple_self K t) k)
    have hu_in : u ∈ K⟮t⟯ := by rw [hu_eq]; exact K⟮t⟯.div_mem (haeval_mem L) (haeval_mem P)
    have hv_in : v ∈ K⟮t⟯ := by
      rw [hv_eq]; exact K⟮t⟯.div_mem (haeval_mem (Polynomial.X * L)) (haeval_mem P)
    refine Submodule.span_induction (p := fun w _ => w ∈ K⟮t⟯) ?_ ?_ ?_ ?_ (hspan_uv hz)
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact K⟮t⟯.one_mem
      · exact hu_in
      · exact hv_in
    · exact K⟮t⟯.zero_mem
    · intro a b _ _ ha hb; exact K⟮t⟯.add_mem ha hb
    · intro r a _ ha; rw [Algebra.smul_def]; exact K⟮t⟯.mul_mem (K⟮t⟯.algebraMap_mem r) ha
  have ht_tr : Transcendental K t := by
    intro halg
    have : Algebra.IsAlgebraic K K⟮t⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hbot : K⟮t⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K⟮t⟯
    apply hns
    intro z
    have hmem : z ∈ (⊥ : IntermediateField K F) := by rw [← hbot, ht_top]; trivial
    exact hmem
  have hcop : ∀ α : K, L.eval α = 0 → P.eval α ≠ 0 := by
    intro α hLα hPα
    have hdvdL : Polynomial.X - Polynomial.C α ∣ L := Polynomial.dvd_iff_isRoot.mpr hLα
    have hdvdP : Polynomial.X - Polynomial.C α ∣ P := Polynomial.dvd_iff_isRoot.mpr hPα
    obtain ⟨qL, hqL⟩ := hdvdL
    obtain ⟨qP, hqP⟩ := hdvdP
    have hqL0 : qL ≠ 0 := fun h => hL0 (by rw [hqL, h, mul_zero])
    have hqP0 : qP ≠ 0 := fun h => hP0 (by rw [hqP, h, mul_zero])
    have hqLdeg : qL.natDegree = 0 := by
      have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hqL0
      rw [← hqL, Polynomial.natDegree_X_sub_C] at h1
      omega
    have hqPdeg : qP.natDegree ≤ 1 := by
      have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hqP0
      rw [← hqP, Polynomial.natDegree_X_sub_C] at h1
      omega
    have hqL_eq : qL = Polynomial.C (qL.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqLdeg
    have hqL_c0 : qL.coeff 0 ≠ 0 := fun h => hqL0 (by rw [hqL_eq, h, map_zero])
    have hqP_eq : qP = Polynomial.C (qP.coeff 0) + Polynomial.C (qP.coeff 1) * Polynomial.X := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (n := 2) qP (by omega)]
      simp [Finset.sum_range_succ]
    have ht_sub_ne : t - algebraMap K F α ≠ 0 := by
      intro h0
      apply ht_tr
      refine ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, ?_⟩
      simpa using h0
    have hcancel : Polynomial.aeval t qP * u = Polynomial.aeval t qL := by
      have h1 : (t - algebraMap K F α) * (Polynomial.aeval t qP * u - Polynomial.aeval t qL) = 0 := by
        have hP' : Polynomial.aeval t P = (t - algebraMap K F α) * Polynomial.aeval t qP := by
          rw [hqP, map_mul]; simp
        have hL' : Polynomial.aeval t L = (t - algebraMap K F α) * Polynomial.aeval t qL := by
          rw [hqL, map_mul]; simp
        linear_combination hPu_eq - hP' * u + hL'
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ht_sub_ne)
    have hv_tu : t * u = v := div_mul_cancel₀ v hu0
    have hlin : (-(qL.coeff 0)) • (1 : F) + (qP.coeff 0) • u + (qP.coeff 1) • v = 0 := by
      rw [hqP_eq, hqL_eq] at hcancel
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hcancel
      simp only [Algebra.smul_def, map_neg]
      linear_combination hcancel - algebraMap K F (qP.coeff 1) * hv_tu
    have hcontra := hli_uv _ _ _ hlin
    exact neg_ne_zero.mpr hqL_c0 hcontra.1
  have hdeg0 : L.natDegree = 0 → P.natDegree = 2 := by
    intro hL0deg
    by_contra hPne2
    have hP1 : P.natDegree ≤ 1 := by omega
    have hL_eq : L = Polynomial.C (L.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hL0deg
    have hLc0 : L.coeff 0 ≠ 0 := fun h => hL0 (by rw [hL_eq, h, map_zero])
    have hP_eq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (n := 2) P (by omega)]
      simp [Finset.sum_range_succ]
    have hv_tu : t * u = v := div_mul_cancel₀ v hu0
    have hlin : (-(L.coeff 0)) • (1 : F) + (P.coeff 0) • u + (P.coeff 1) • v = 0 := by
      rw [hP_eq, hL_eq] at hPu_eq
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hPu_eq
      simp only [Algebra.smul_def, map_neg]
      linear_combination hPu_eq - algebraMap K F (P.coeff 1) * hv_tu
    have hcontra := hli_uv _ _ _ hlin
    exact neg_ne_zero.mpr hLc0 hcontra.1
  let eF : RatFunc K ≃ₐ[K] F :=
    (RatFunc.algEquivOfTranscendental t ht_tr).trans
      ((IntermediateField.equivOfEq ht_top).trans IntermediateField.topEquiv)
  have heF_poly : ∀ q : K[X], eF (algebraMap K[X] (RatFunc K) q) = Polynomial.aeval t q := by
    intro q
    simp [eF, RatFunc.algEquivOfTranscendental_algebraMap]
  have hHasGenus_F : HasGenus K F 0 :=
    transfer_hasGenus (RingEquiv.refl K) eF.symm.toRingEquiv
      (fun c => (eF.symm.commutes c)) hasGenus_ratFunc
  let r : RatFunc K := eF.symm (s ^ 2)
  have hr0 : r ≠ 0 := fun h0 => pow_ne_zero 2 hs0 (by
    have := congrArg eF h0
    simpa [r] using this)
  obtain ⟨D_rf, hD_rf_mem, hD_rf_rank⟩ := exists_divisor_poly_sq_mul P hP0 r hr0
  let p_map : Place K (RatFunc K) → Place K F := fun q =>
    ⟨q.val.comap eF.symm.toRingHom,
      fun y => by
        obtain ⟨z, hz⟩ := q.property.1 y
        refine ⟨eF z, ?_⟩
        change q.val (eF.symm (eF z)) = y
        rw [AlgEquiv.symm_apply_apply]; exact hz,
      fun c hc => by
        change q.val (eF.symm (algebraMap K F c)) = 1
        rw [eF.symm.commutes c]
        exact q.property.2 c hc⟩
  let p_inv : Place K F → Place K (RatFunc K) := fun q =>
    ⟨q.val.comap eF.toRingHom,
      fun y => by
        obtain ⟨z, hz⟩ := q.property.1 y
        refine ⟨eF.symm z, ?_⟩
        change q.val (eF (eF.symm z)) = y
        rw [AlgEquiv.apply_symm_apply]; exact hz,
      fun c hc => by
        change q.val (eF (algebraMap K (RatFunc K) c)) = 1
        rw [eF.commutes c]
        exact q.property.2 c hc⟩
  have hp_left : Function.LeftInverse p_inv p_map := fun q => by
    apply place_ext; intro z
    change q.val (eF.symm (eF z)) = q.val z
    rw [AlgEquiv.symm_apply_apply]
  have hp_right : Function.RightInverse p_inv p_map := fun q => by
    apply place_ext; intro z
    change q.val (eF (eF.symm z)) = q.val z
    rw [AlgEquiv.apply_symm_apply]
  let pEquiv : Place K (RatFunc K) ≃ Place K F := ⟨p_map, p_inv, hp_left, hp_right⟩
  let D : Divisor K F := D_rf.mapDomain pEquiv
  have hD_map : riemannRoch K F D = (riemannRoch K (RatFunc K) D_rf).map eF.toLinearMap := by
    ext z
    rw [mem_riemannRoch_iff]
    constructor
    · intro hz
      refine ⟨eF.symm z, (mem_riemannRoch_iff _ _).mpr fun q => ?_, AlgEquiv.apply_symm_apply eF z⟩
      have hq := hz (pEquiv q)
      have hDq : D (pEquiv q) = D_rf q := Finsupp.mapDomain_apply pEquiv.injective D_rf q
      rw [hDq] at hq
      exact hq
    · rintro ⟨w, hw, rfl⟩ q
      have hq := (mem_riemannRoch_iff _ w).mp hw (pEquiv.symm q)
      have hDq : D q = D_rf (pEquiv.symm q) := by
        conv_lhs => rw [← pEquiv.apply_symm_apply q]
        exact Finsupp.mapDomain_apply pEquiv.injective D_rf (pEquiv.symm q)
      rw [hDq]
      exact hq
  have hD_rank : Module.finrank K (riemannRoch K F D) = 5 := by
    rw [hD_map, ← (eF.toLinearEquiv.submoduleMap _).finrank_eq]
    exact hD_rf_rank
  have hD_le : riemannRoch K F D ≤ S * S := by
    rw [hD_map, ← hS'2_map]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (hD_rf_mem w).mp hw
    have hf_span := degreeLT_five_le_span P L hP0 hPdeg hL0 hLdeg hcop hdeg0 hf
    have hdiv_in : Polynomial.aeval t f / Polynomial.aeval t (P ^ 2) ∈ S' * S' := by
      refine Submodule.span_induction
        (p := fun q _ => Polynomial.aeval t q / Polynomial.aeval t (P ^ 2) ∈ S' * S')
        ?_ ?_ ?_ ?_ hf_span
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [div_self (by rw [map_pow]; exact pow_ne_zero 2 hPt_ne0)]
          simpa using Submodule.mul_mem_mul h1S' h1S'
        · have heq : Polynomial.aeval t (P * L) / Polynomial.aeval t (P ^ 2) = u := by
            rw [map_mul, map_pow, sq, mul_div_mul_left _ _ hPt_ne0, hu_eq]
          rw [heq]
          simpa using Submodule.mul_mem_mul h1S' hu_S'
        · have heq : Polynomial.aeval t (Polynomial.X * P * L) / Polynomial.aeval t (P ^ 2) = v := by
            rw [map_mul, map_mul, map_pow, sq, mul_comm (Polynomial.aeval t Polynomial.X) _,
              mul_assoc, mul_div_mul_left _ _ hPt_ne0, ← map_mul, hv_eq]
          rw [heq]
          simpa using Submodule.mul_mem_mul h1S' hv_S'
        · have heq : Polynomial.aeval t (L ^ 2) / Polynomial.aeval t (P ^ 2) = u * u := by
            rw [map_pow, map_pow, hu_eq]; ring
          rw [heq]
          exact Submodule.mul_mem_mul hu_S' hu_S'
        · have heq : Polynomial.aeval t (Polynomial.X * L ^ 2) / Polynomial.aeval t (P ^ 2) = u * v := by
            rw [map_mul, map_pow, map_pow, Polynomial.aeval_X, hu_eq, hv_eq,
              map_mul, Polynomial.aeval_X]
            ring
          rw [heq]
          exact Submodule.mul_mem_mul hu_S' hv_S'
        · have heq : Polynomial.aeval t (Polynomial.X ^ 2 * L ^ 2) / Polynomial.aeval t (P ^ 2) = v * v := by
            rw [map_mul, map_pow, map_pow, map_pow, Polynomial.aeval_X, hv_eq,
              map_mul, Polynomial.aeval_X]
            ring
          rw [heq]
          exact Submodule.mul_mem_mul hv_S' hv_S'
      · simp
      · intro a b _ _ ha hb
        rw [map_add, add_div]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, Polynomial.aeval_C,
          mul_div_assoc, ← Algebra.smul_def]
        exact Submodule.smul_mem _ c ha
    refine ⟨Polynomial.aeval t f / Polynomial.aeval t (P ^ 2), hdiv_in, ?_⟩
    change s ^ 2 * (Polynomial.aeval t f / Polynomial.aeval t (P ^ 2)) =
      eF (r * (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) (P ^ 2)))
    rw [map_mul, map_div₀, heF_poly f, heF_poly (P ^ 2), AlgEquiv.apply_symm_apply]
  refine ⟨0, hHasGenus_F, D, hD_le, ?_⟩
  rw [hD_rank, ← hS'_rank, hrank_eq3]

end OMA.P_arxiv_2609_06822_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_06822_R1.H1 := OMA.P_arxiv_2609_06822_R1_H1.main
