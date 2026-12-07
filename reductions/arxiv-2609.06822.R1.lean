-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2609_06822
import Mathlib

namespace OMA.R_arxiv_2609_06822_R1

open OMA.S_arxiv_2609_06822
open scoped IntermediateField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (F : Type) [Field F] [Algebra K F],
    (¬ Function.Surjective (algebraMap K F)) →
    ∀ (S : Submodule K F), Module.Finite K S →
    Module.finrank K S ≤ 3 →
    ∀ s : F, s ∈ S → s ≠ 0 →
      IntermediateField.adjoin K ((fun z : F => s⁻¹ * z) '' (S : Set F)) = ⊤ →
      Module.finrank K (S * S : Submodule K F) + 4 ≤ 3 * Module.finrank K S →
      ∃ g : ℕ, HasGenus K F g ∧
        ∃ D : Divisor K F,
          riemannRoch K F D ≤ S * S ∧
            2 * Module.finrank K S + g ≤ Module.finrank K (riemannRoch K F D) + 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (F : Type) [Field F] [Algebra K F],
    (¬ Function.Surjective (algebraMap K F)) →
    ∀ (S : Submodule K F), Module.Finite K S →
    4 ≤ Module.finrank K S →
    ∀ s : F, s ∈ S → s ≠ 0 →
      IntermediateField.adjoin K ((fun z : F => s⁻¹ * z) '' (S : Set F)) = ⊤ →
      Module.finrank K (S * S : Submodule K F) + 4 ≤ 3 * Module.finrank K S →
      ∃ g : ℕ, HasGenus K F g ∧
        ∃ D : Divisor K F,
          riemannRoch K F D ≤ S * S ∧
            2 * Module.finrank K S + g ≤ Module.finrank K (riemannRoch K F D) + 1

section BasicTransport

universe u v u' v'

lemma mem_riemannRoch_iff {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (D : Divisor K F) (x : F) :
    x ∈ riemannRoch K F D ↔
      ∀ p : Place K F, p.val x ≤ ((Multiplicative.ofAdd (D p) : Multiplicative ℤ) : ValueGroup) := by
  let M : Submodule K F :=
    { carrier := {y : F | ∀ p : Place K F,
        p.val y ≤ ((Multiplicative.ofAdd (D p) : Multiplicative ℤ) : ValueGroup)}
      add_mem' := fun {a b} ha hb p => (p.val.map_add a b).trans (max_le (ha p) (hb p))
      zero_mem' := fun p => by simp
      smul_mem' := fun c {a} ha p => by
        rw [Algebra.smul_def, map_mul]
        by_cases hc : c = 0
        · simp [hc]
        · rw [p.property.2 c hc, one_mul]
          exact ha p }
  have hEq : riemannRoch K F D = M := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun _ h => h)
    · exact fun y hy => Submodule.subset_span hy
  rw [hEq]
  rfl

lemma place_ext {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {p q : Place K F} (h : ∀ x : F, p.val x = q.val x) : p = q :=
  Subtype.ext (Valuation.ext h)

lemma isAlgClosed_of_ringEquiv {K : Type u} [Field K] [IsAlgClosed K]
    {K' : Type u'} [Field K'] (e : K ≃+* K') : IsAlgClosed K' := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have hpe : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact (Polynomial.degree_pos_of_irreducible hp).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) hpe
  refine ⟨e x, ?_⟩
  apply e.symm.injective
  rw [map_zero, ← hx]
  simp only [Polynomial.eval_map]
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, e.symm_apply_apply]
  rfl

lemma semilinear_finrank_eq {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {K' : Type u'} [Field K'] {F' : Type v'} [Field F'] [Algebra K' F']
    (eK : K ≃+* K') (eF : F ≃+* F')
    (hcomm : ∀ c : K, eF (algebraMap K F c) = algebraMap K' F' (eK c))
    (M : Submodule K F) (M' : Submodule K' F')
    (hM : ∀ x : F, x ∈ M ↔ eF x ∈ M') :
    (Module.Finite K M ↔ Module.Finite K' M') ∧ Module.finrank K M = Module.finrank K' M' := by
  let σ : K →+* K' := eK.toRingHom
  let τ : K' →+* K := eK.symm.toRingHom
  have : RingHomInvPair σ τ :=
    ⟨RingHom.ext fun c => eK.symm_apply_apply c, RingHom.ext fun c => eK.apply_symm_apply c⟩
  have : RingHomInvPair τ σ :=
    ⟨RingHom.ext fun c => eK.apply_symm_apply c, RingHom.ext fun c => eK.symm_apply_apply c⟩
  let e : M ≃ₛₗ[σ] M' :=
    { toFun := fun x => ⟨eF x.1, (hM x.1).mp x.2⟩
      invFun := fun y => ⟨eF.symm y.1, (hM (eF.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (eF.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add eF x.1 y.1)
      map_smul' := fun c x => by
        apply Subtype.ext
        change eF (c • x.1) = σ c • eF x.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm]
        rfl }
  have hfin_mp : Module.Finite K M → Module.Finite K' M' := fun _ => by
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := M)
    refine Module.Finite.iff_fg.mpr ⟨s.image (fun x : M => (e x : F')), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨x, _, rfl⟩ := hy
      exact (e x).2
    · intro y hy
      have hy' : e.symm ⟨y, hy⟩ ∈ Submodule.span K (s : Set M) := by rw [hs]; trivial
      have hmem : ∀ z ∈ Submodule.span K (s : Set M),
          (e z : F') ∈ Submodule.span K' ((s.image (fun x : M => (e x : F')) : Finset F') : Set F') := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem u hu =>
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
        | smul c u _ hu => rw [map_smulₛₗ]; exact Submodule.smul_mem _ (σ c) hu
      have hres := hmem (e.symm ⟨y, hy⟩) hy'
      simpa using hres
  have hfin_mpr : Module.Finite K' M' → Module.Finite K M := fun _ => by
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K') (M := M')
    refine Module.Finite.iff_fg.mpr ⟨s.image (fun y : M' => (e.symm y : F)), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact (e.symm y).2
    · intro x hx
      have hx' : e ⟨x, hx⟩ ∈ Submodule.span K' (s : Set M') := by rw [hs]; trivial
      have hmem : ∀ z ∈ Submodule.span K' (s : Set M'),
          (e.symm z : F) ∈ Submodule.span K ((s.image (fun y : M' => (e.symm y : F)) : Finset F) : Set F) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem u hu =>
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
        | smul c u _ hu => rw [map_smulₛₗ]; exact Submodule.smul_mem _ (τ c) hu
      have hres := hmem (e ⟨x, hx⟩) hx'
      simpa using hres
  refine ⟨⟨hfin_mp, hfin_mpr⟩, ?_⟩
  by_cases hfin : Module.Finite K M
  · have : Module.Finite K' M' := hfin_mp hfin
    let B := Module.finBasis K M
    let B' : Module.Basis (Fin (Module.finrank K M)) K' M' :=
      Module.Basis.mk
        (v := fun i => e (B i))
        (by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have h0 : ∑ j, τ (g j) • B j = 0 := by
            apply e.injective
            rw [map_zero, map_sum]
            have hterm : ∀ j, e (τ (g j) • B j) = g j • e (B j) := fun j => by
              rw [map_smulₛₗ]
              have : σ (τ (g j)) = g j := eK.apply_symm_apply (g j)
              rw [this]
            simp_rw [hterm]
            exact hg
          have hτ0 : τ (g i) = 0 := Fintype.linearIndependent_iff.mp B.linearIndependent _ h0 i
          exact eK.symm.injective (by simpa [τ] using hτ0))
        (by
          intro y _
          have hrepr := B.sum_repr (e.symm y)
          have hy : y = ∑ i, σ (B.repr (e.symm y) i) • e (B i) := by
            have := congrArg e hrepr
            simp only [e.apply_symm_apply, map_sum, map_smulₛₗ] at this
            exact this.symm
          rw [hy]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [Module.finrank_eq_card_basis B', Fintype.card_fin]
  · have hfin' : ¬ Module.Finite K' M' := fun h => hfin (hfin_mpr h)
    rw [Module.finrank_of_not_finite hfin, Module.finrank_of_not_finite hfin']

lemma transfer_hasGenus {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {K' : Type u'} [Field K'] {F' : Type v'} [Field F'] [Algebra K' F']
    (eK : K ≃+* K') (eF : F ≃+* F')
    (hcomm : ∀ c : K, eF (algebraMap K F c) = algebraMap K' F' (eK c))
    {g : ℕ} (hg : HasGenus K' F' g) : HasGenus K F g := by
  classical
  have hcomm_symm : ∀ c : K', eF.symm (algebraMap K' F' c) = algebraMap K F (eK.symm c) := by
    intro c
    apply eF.injective
    rw [eF.apply_symm_apply, hcomm, eK.apply_symm_apply]
  let eP : Place K F ≃ Place K' F' :=
    { toFun := fun p =>
        ⟨p.val.comap eF.symm.toRingHom,
          fun v => by obtain ⟨x, hx⟩ := p.property.1 v; exact ⟨eF x, by simp [hx]⟩,
          fun c hc => by
            change p.val (eF.symm (algebraMap K' F' c)) = 1
            rw [hcomm_symm]
            exact p.property.2 (eK.symm c) (by simpa using hc)⟩
      invFun := fun q =>
        ⟨q.val.comap eF.toRingHom,
          fun v => by obtain ⟨y, hy⟩ := q.property.1 v; exact ⟨eF.symm y, by simp [hy]⟩,
          fun c hc => by
            change q.val (eF (algebraMap K F c)) = 1
            rw [hcomm]
            exact q.property.2 (eK c) (by simpa using hc)⟩
      left_inv := fun p => place_ext fun x => by change p.val (eF.symm (eF x)) = p.val x; simp
      right_inv := fun q => place_ext fun y => by change q.val (eF (eF.symm y)) = q.val y; simp }
  refine ⟨⟨eP.symm (Classical.choice hg.1)⟩, fun p => ?_⟩
  obtain ⟨N, hN⟩ := hg.2 (eP p)
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨hfin, hrank⟩ := hN m hm
  have hmem : ∀ x : F, x ∈ riemannRoch K F (Finsupp.single p (m : ℤ)) ↔
      eF x ∈ riemannRoch K' F' (Finsupp.single (eP p) (m : ℤ)) := by
    intro x
    rw [mem_riemannRoch_iff, mem_riemannRoch_iff]
    constructor
    · intro hx q
      have hq := hx (eP.symm q)
      have hval : q.val (eF x) = (eP.symm q).val x := rfl
      rw [hval]
      have hsing : Finsupp.single (eP p) (m : ℤ) q = Finsupp.single p (m : ℤ) (eP.symm q) := by
        by_cases h : eP p = q
        · subst h; simp
        · have h' : p ≠ eP.symm q := fun hp => h (by rw [hp, eP.apply_symm_apply])
          simp [h, h']
      rw [hsing]
      exact hq
    · intro hx q
      have hq := hx (eP q)
      have hval : (eP q).val (eF x) = q.val x := by
        change q.val (eF.symm (eF x)) = q.val x
        simp
      rw [hval] at hq
      have hsing : Finsupp.single (eP p) (m : ℤ) (eP q) = Finsupp.single p (m : ℤ) q := by
        simp only [Finsupp.single_apply, eP.injective.eq_iff]
      rw [hsing] at hq
      exact hq
  have htr := semilinear_finrank_eq eK eF hcomm _ _ hmem
  exact ⟨htr.1.mpr hfin, by rw [htr.2]; exact hrank⟩

lemma transfer_statement_of_ringEquiv {K : Type u} [Field K] [IsAlgClosed K]
    {F : Type v} [Field F] [Algebra K F]
    {K' : Type u'} [Field K'] [IsAlgClosed K']
    {F' : Type v'} [Field F'] [Algebra K' F']
    (eK : K ≃+* K') (eF : F ≃+* F')
    (hcomm : ∀ c : K, eF (algebraMap K F c) = algebraMap K' F' (eK c))
    (S : Submodule K F) (hfin : Module.Finite K S)
    (hns : ¬ Function.Surjective (algebraMap K F))
    (s : F) (hs : s ∈ S) (hne : s ≠ 0)
    (hadj : IntermediateField.adjoin K ((fun z : F => s⁻¹ * z) '' (S : Set F)) = ⊤)
    (hrank : Module.finrank K (S * S : Submodule K F) + 4 ≤ 3 * Module.finrank K S)
    (hmain' : ∀ (S' : Submodule K' F'), Module.Finite K' S' →
      (¬ Function.Surjective (algebraMap K' F')) →
      Module.finrank K' S' = Module.finrank K S →
      ∀ s' : F', s' ∈ S' → s' ≠ 0 →
        IntermediateField.adjoin K' ((fun z : F' => s'⁻¹ * z) '' (S' : Set F')) = ⊤ →
        Module.finrank K' (S' * S' : Submodule K' F') + 4 ≤ 3 * Module.finrank K' S' →
        ∃ g : ℕ, HasGenus K' F' g ∧
          ∃ D' : Divisor K' F',
            riemannRoch K' F' D' ≤ S' * S' ∧
              2 * Module.finrank K' S' + g ≤ Module.finrank K' (riemannRoch K' F' D') + 1) :
    ∃ g : ℕ, HasGenus K F g ∧
      ∃ D : Divisor K F,
        riemannRoch K F D ≤ S * S ∧
          2 * Module.finrank K S + g ≤ Module.finrank K (riemannRoch K F D) + 1 := by
  classical
  have hcomm_symm : ∀ c : K', eF.symm (algebraMap K' F' c) = algebraMap K F (eK.symm c) := by
    intro c
    apply eF.injective
    rw [eF.apply_symm_apply, hcomm, eK.apply_symm_apply]
  let S' : Submodule K' F' :=
    { carrier := eF '' (S : Set F)
      add_mem' := fun {a b} ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ => by
        subst hxa; subst hyb
        exact ⟨x + y, S.add_mem hx hy, map_add eF x y⟩
      zero_mem' := ⟨0, S.zero_mem, map_zero eF⟩
      smul_mem' := fun c {a} ⟨x, hx, hxa⟩ => by
        subst hxa
        refine ⟨eK.symm c • x, S.smul_mem (eK.symm c) hx, ?_⟩
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, eK.apply_symm_apply] }
  have hSmem : ∀ x : F, x ∈ S ↔ eF x ∈ S' := fun x => by
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩; rwa [← eF.injective hyx]
  have hSSmem : ∀ x : F, x ∈ (S * S : Submodule K F) ↔ eF x ∈ (S' * S' : Submodule K' F') := by
    intro x
    constructor
    · intro hx
      exact Submodule.mul_induction_on hx
        (fun a ha b hb => by
          rw [map_mul]
          exact Submodule.mul_mem_mul ((hSmem a).mp ha) ((hSmem b).mp hb))
        (fun a b ha hb => by
          rw [map_add]
          exact Submodule.add_mem _ ha hb)
    · intro hx
      have hx' : eF.symm (eF x) ∈ S * S :=
        Submodule.mul_induction_on hx
          (fun a' ha' b' hb' => by
            rw [map_mul]
            exact Submodule.mul_mem_mul
              ((hSmem (eF.symm a')).mpr (by simp [ha']))
              ((hSmem (eF.symm b')).mpr (by simp [hb'])))
          (fun a' b' ha' hb' => by
            rw [map_add]
            exact Submodule.add_mem _ ha' hb')
      simpa using hx'
  have hStr := semilinear_finrank_eq eK eF hcomm S S' hSmem
  have hSStr := semilinear_finrank_eq eK eF hcomm (S * S) (S' * S') hSSmem
  have hfin' : Module.Finite K' S' := hStr.1.mp hfin
  have hns' : ¬ Function.Surjective (algebraMap K' F') := by
    intro hsurj
    apply hns
    intro y
    obtain ⟨c', hc'⟩ := hsurj (eF y)
    refine ⟨eK.symm c', ?_⟩
    apply eF.injective
    rw [hcomm, eK.apply_symm_apply, hc']
  have hadj' : IntermediateField.adjoin K' ((fun z : F' => (eF s)⁻¹ * z) '' (S' : Set F')) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    set L' := IntermediateField.adjoin K' ((fun z : F' => (eF s)⁻¹ * z) '' (S' : Set F'))
    let L : IntermediateField K F :=
      { carrier := eF ⁻¹' (L' : Set F')
        mul_mem' := fun {a b} ha hb => by show eF (a * b) ∈ L'; rw [map_mul]; exact L'.mul_mem ha hb
        one_mem' := by show eF 1 ∈ L'; rw [map_one]; exact L'.one_mem
        add_mem' := fun {a b} ha hb => by show eF (a + b) ∈ L'; rw [map_add]; exact L'.add_mem ha hb
        zero_mem' := by show eF 0 ∈ L'; rw [map_zero]; exact L'.zero_mem
        inv_mem' := fun {a} ha => by show eF a⁻¹ ∈ L'; rw [map_inv₀]; exact L'.inv_mem ha
        algebraMap_mem' := fun c => by
          show eF (algebraMap K F c) ∈ L'
          rw [hcomm]
          exact L'.algebraMap_mem (eK c) }
    have hLtop : L = ⊤ := by
      rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      show eF (s⁻¹ * z) ∈ L'
      rw [map_mul, map_inv₀]
      exact IntermediateField.subset_adjoin _ _ ⟨eF z, (hSmem z).mp hz, rfl⟩
    have hy' : eF.symm y ∈ L := by rw [hLtop]; trivial
    have hy'' : eF (eF.symm y) ∈ L' := hy'
    simpa using hy''
  have hrank' : Module.finrank K' (S' * S' : Submodule K' F') + 4 ≤ 3 * Module.finrank K' S' := by
    rw [← hSStr.2, ← hStr.2]
    exact hrank
  obtain ⟨g, hg', D', hD'le, hD'rank⟩ :=
    hmain' S' hfin' hns' hStr.2.symm (eF s) ((hSmem s).mp hs) (by simpa using hne) hadj' hrank'
  let eP : Place K F ≃ Place K' F' :=
    { toFun := fun p =>
        ⟨p.val.comap eF.symm.toRingHom,
          fun v => by obtain ⟨x, hx⟩ := p.property.1 v; exact ⟨eF x, by simp [hx]⟩,
          fun c hc => by
            change p.val (eF.symm (algebraMap K' F' c)) = 1
            rw [hcomm_symm]
            exact p.property.2 (eK.symm c) (by simpa using hc)⟩
      invFun := fun q =>
        ⟨q.val.comap eF.toRingHom,
          fun v => by obtain ⟨y, hy⟩ := q.property.1 v; exact ⟨eF.symm y, by simp [hy]⟩,
          fun c hc => by
            change q.val (eF (algebraMap K F c)) = 1
            rw [hcomm]
            exact q.property.2 (eK c) (by simpa using hc)⟩
      left_inv := fun p => place_ext fun x => by change p.val (eF.symm (eF x)) = p.val x; simp
      right_inv := fun q => place_ext fun y => by change q.val (eF (eF.symm y)) = q.val y; simp }
  let D : Divisor K F := D'.equivMapDomain eP.symm
  have hDmem : ∀ x : F, x ∈ riemannRoch K F D ↔ eF x ∈ riemannRoch K' F' D' := by
    intro x
    rw [mem_riemannRoch_iff, mem_riemannRoch_iff]
    constructor
    · intro hx q
      have hq := hx (eP.symm q)
      have hval : q.val (eF x) = (eP.symm q).val x := rfl
      have hDq : D (eP.symm q) = D' q := by
        simp [D, Finsupp.equivMapDomain_apply]
      rw [hval, ← hDq]
      exact hq
    · intro hx p
      have hp := hx (eP p)
      have hval : (eP p).val (eF x) = p.val x := by
        change p.val (eF.symm (eF x)) = p.val x
        simp
      have hDp : D p = D' (eP p) := by
        simp [D, Finsupp.equivMapDomain_apply]
      rw [hval] at hp
      rw [hDp]
      exact hp
  have hDtr := semilinear_finrank_eq eK eF hcomm (riemannRoch K F D) (riemannRoch K' F' D') hDmem
  refine ⟨g, transfer_hasGenus eK eF hcomm hg', D, ?_, ?_⟩
  · intro x hx
    exact (hSSmem x).mpr (hD'le ((hDmem x).mp hx))
  · rw [hStr.2, hDtr.2]
    exact hD'rank

lemma apply_type0_model {K : Type u} [Field K] [IsAlgClosed K]
    {F : Type v} [Field F] [Algebra K F]
    [Countable K] [Countable F]
    (h1 : H1) (h2 : H2)
    (hns : ¬ Function.Surjective (algebraMap K F))
    (S : Submodule K F) (hfin : Module.Finite K S)
    (s : F) (hs : s ∈ S) (hne : s ≠ 0)
    (hadj : IntermediateField.adjoin K ((fun z : F => s⁻¹ * z) '' (S : Set F)) = ⊤)
    (hrank : Module.finrank K (S * S : Submodule K F) + 4 ≤ 3 * Module.finrank K S) :
    ∃ g : ℕ, HasGenus K F g ∧
      ∃ D : Divisor K F,
        riemannRoch K F D ≤ S * S ∧
          2 * Module.finrank K S + g ≤ Module.finrank K (riemannRoch K F D) + 1 := by
  have : Small.{0} K := small_of_injective (Countable.exists_injective_nat K).choose_spec
  have : Small.{0} F := small_of_injective (Countable.exists_injective_nat F).choose_spec
  let eK0 : Shrink.{0} K ≃ K := (equivShrink K).symm
  let eF0 : Shrink.{0} F ≃ F := (equivShrink F).symm
  let : Field (Shrink.{0} K) := eK0.field
  let : Field (Shrink.{0} F) := eF0.field
  let eK : K ≃+* Shrink.{0} K := eK0.ringEquiv.symm
  let eF : F ≃+* Shrink.{0} F := eF0.ringEquiv.symm
  have : IsAlgClosed (Shrink.{0} K) := isAlgClosed_of_ringEquiv eK
  let : Algebra (Shrink.{0} K) (Shrink.{0} F) :=
    RingHom.toAlgebra ((eF.toRingHom.comp (algebraMap K F)).comp eK.symm.toRingHom)
  have hcomm : ∀ c : K, eF (algebraMap K F c) = algebraMap (Shrink.{0} K) (Shrink.{0} F) (eK c) := by
    intro c
    change eF (algebraMap K F c) = eF (algebraMap K F (eK.symm (eK c)))
    rw [eK.symm_apply_apply]
  refine transfer_statement_of_ringEquiv eK eF hcomm S hfin hns s hs hne hadj hrank ?_
  intro S' hfin' hns' _ s' hs' hne' hadj' hrank'
  by_cases h3 : Module.finrank (Shrink.{0} K) S' ≤ 3
  · exact h1 (Shrink.{0} K) (Shrink.{0} F) hns' S' hfin' h3 s' hs' hne' hadj' hrank'
  · exact h2 (Shrink.{0} K) (Shrink.{0} F) hns' S' hfin' (by omega) s' hs' hne' hadj' hrank'

end BasicTransport

section CountableSubfield

universe u v

lemma countable_polynomial_of_countable {R : Type u} [Semiring R] [Countable R] :
    Countable (Polynomial R) :=
  Function.Injective.countable
    (f := fun p : Polynomial R => (AddMonoidAlgebra.coeffEquiv p.toFinsupp : ℕ →₀ R))
    fun _ _ h => Polynomial.toFinsupp_injective (AddMonoidAlgebra.coeffEquiv.injective h)

lemma countable_mvPolynomial_of_countable {σ : Type*} {R : Type u}
    [Countable σ] [CommSemiring R] [Countable R] :
    Countable (MvPolynomial σ R) :=
  Function.Injective.countable
    (f := fun p : MvPolynomial σ R => (AddMonoidAlgebra.coeffEquiv p : (σ →₀ ℕ) →₀ R))
    fun _ _ h => AddMonoidAlgebra.coeffEquiv.injective h

lemma exists_countable_algClosed_subfield {K : Type u} [Field K] [IsAlgClosed K]
    (C : Set K) (hC : C.Countable) :
    ∃ K₀ : Subfield K, C ⊆ (K₀ : Set K) ∧ Countable K₀ ∧ IsAlgClosed K₀ := by
  classical
  have hstep : ∀ S : Set K, S.Countable →
      (S ∪ {0, 1} ∪ (fun p : K × K => p.1 + p.2) '' (S ×ˢ S) ∪
        (fun p : K × K => p.1 * p.2) '' (S ×ˢ S) ∪
        (fun x : K => -x) '' S ∪ (fun x : K => x⁻¹) '' S).Countable := by
    intro S hS
    refine (((((hS.union (Set.to_countable _)).union ((hS.prod hS).image _)).union
      ((hS.prod hS).image _)).union (hS.image _)).union (hS.image _))
  let Fset : ℕ → Set K := Nat.rec C (fun _ S =>
    S ∪ {0, 1} ∪ (fun p : K × K => p.1 + p.2) '' (S ×ˢ S) ∪
      (fun p : K × K => p.1 * p.2) '' (S ×ˢ S) ∪
      (fun x : K => -x) '' S ∪ (fun x : K => x⁻¹) '' S)
  have hF_cnt : ∀ n, (Fset n).Countable := by
    intro n
    induction n with
    | zero => exact hC
    | succ n ih => exact hstep _ ih
  have hF_mono : Monotone Fset := monotone_nat_of_le_succ fun n x hx =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  let L : Subfield K :=
    { carrier := ⋃ n, Fset n
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨(a, b), ⟨hF_mono (le_max_left m n) hm, hF_mono (le_max_right m n) hn⟩, rfl⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
        exact ⟨(a, b), ⟨hF_mono (le_max_left m n) hm, hF_mono (le_max_right m n) hn⟩, rfl⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inr ⟨a, hm, rfl⟩)⟩
      inv_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨a, hm, rfl⟩⟩ }
  have hL_cnt : Countable L := (Set.countable_iUnion hF_cnt).to_subtype
  have hCL : C ⊆ (L : Set K) := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  let A : Subalgebra L K := integralClosure L K
  let K₀ : Subfield K :=
    { carrier := (A : Set K)
      zero_mem' := A.zero_mem
      one_mem' := A.one_mem
      add_mem' := A.add_mem
      mul_mem' := A.mul_mem
      neg_mem' := A.neg_mem
      inv_mem' := fun {x} hx => by
        have hx' : IsIntegral L x := hx
        change IsIntegral L x⁻¹
        rw [← isAlgebraic_iff_isIntegral] at hx' ⊢
        exact hx'.inv }
  have hLK₀ : (L : Set K) ⊆ (K₀ : Set K) := fun x hx => by
    change IsIntegral L x
    have : x = algebraMap L K ⟨x, hx⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hK₀_cnt : Countable K₀ := by
    have : Countable (Polynomial L) := countable_polynomial_of_countable
    have hsub : (K₀ : Set K) ⊆ ⋃ p : {p : Polynomial L // p ≠ 0},
        {x : K | Polynomial.aeval x p.1 = 0} := by
      intro x hx
      have halg : IsAlgebraic L x := isAlgebraic_iff_isIntegral.mpr hx
      obtain ⟨p, hp0, hpx⟩ := halg
      exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpx⟩
    have hfin_roots : ∀ p : {p : Polynomial L // p ≠ 0},
        ({x : K | Polynomial.aeval x p.1 = 0}).Finite := by
      intro p
      have hmap0 : p.1.map (algebraMap L K) ≠ 0 := Polynomial.map_ne_zero p.2
      refine ((p.1.map (algebraMap L K)).roots.toFinset.finite_toSet).subset ?_
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap0,
        Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact hx
    exact ((Set.countable_iUnion fun p => (hfin_roots p).countable).mono hsub).to_subtype
  have hK₀_alg : IsAlgClosed K₀ := by
    let : Algebra L K₀ := RingHom.toAlgebra
      (L.subtype.codRestrict K₀.toSubring fun x => hLK₀ x.2)
    have : IsScalarTower L K₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hK₀_int_L : Algebra.IsIntegral L K₀ := by
      refine ⟨fun y => ?_⟩
      have hy : IsIntegral L (y : K) := y.2
      obtain ⟨q, hq_monic, hq_eval⟩ := hy
      refine ⟨q, hq_monic, ?_⟩
      apply K₀.subtype.injective
      rw [map_zero, Polynomial.hom_eval₂]
      exact hq_eval
    apply IsAlgClosed.of_exists_root
    intro p _ hp
    have hmap_deg : (p.map K₀.subtype).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible hp).ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map K₀.subtype) hmap_deg
    have hr_int_K₀ : IsIntegral K₀ r := by
      rw [← isAlgebraic_iff_isIntegral]
      refine ⟨p, hp.ne_zero, ?_⟩
      rw [Polynomial.aeval_def]
      exact (Polynomial.eval_map (f := K₀.subtype) (x := r) (p := p)).symm.trans hr
    have hr_int_L : IsIntegral L r := isIntegral_trans (R := L) (A := K₀) r hr_int_K₀
    refine ⟨⟨r, hr_int_L⟩, ?_⟩
    apply K₀.subtype.injective
    rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂]
    exact (Polynomial.eval_map (f := K₀.subtype) (x := r) (p := p)).symm.trans hr
  exact ⟨K₀, hCL.trans hLK₀, hK₀_cnt, hK₀_alg⟩

lemma exists_basis_with_one {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (S : Submodule K F) [Module.Finite K S] (h1 : (1 : F) ∈ S) :
    ∃ (b : Fin (Module.finrank K S) → F),
      (∃ hpos : 0 < Module.finrank K S, b ⟨0, hpos⟩ = 1) ∧
      LinearIndependent K b ∧ Submodule.span K (Set.range b) = S := by
  classical
  have h1ne : (⟨1, h1⟩ : S) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank K S := Module.finrank_pos_iff.mpr ⟨⟨⟨1, h1⟩, 0, h1ne⟩⟩
  let B := Module.finBasis K S
  let c : Fin (Module.finrank K S) → K := B.repr ⟨1, h1⟩
  have hsum1 : ∑ i, c i • (B i : F) = 1 := by
    have h := B.sum_repr ⟨1, h1⟩
    calc ∑ i, c i • (B i : F)
        = (↑(∑ i, c i • B i) : F) := by simp
      _ = (↑(⟨1, h1⟩ : S) : F) := congrArg Subtype.val h
      _ = 1 := rfl
  have hex : ∃ i₀, c i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (∑ i, c i • (B i : F)) = 0 := Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul]
    exact one_ne_zero (hsum1.symm.trans h0)
  obtain ⟨i₀, hi₀⟩ := hex
  let σ : Equiv.Perm (Fin (Module.finrank K S)) := Equiv.swap ⟨0, hpos⟩ i₀
  let b : Fin (Module.finrank K S) → F := fun i => if i = ⟨0, hpos⟩ then 1 else (B (σ i) : F)
  have hb0 : b ⟨0, hpos⟩ = 1 := by simp [b]
  have hBmem : ∀ j, (B j : F) ∈ Submodule.span K (Set.range b) := by
    intro j
    rcases eq_or_ne j i₀ with rfl | hj
    · have hbi₀ : (B j : F) = (c j)⁻¹ • ((1 : F) - ∑ k ∈ Finset.univ.erase j, c k • (B k : F)) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k => c k • (B k : F)) (Finset.mem_univ j)
        rw [hsum1] at hsplit
        have hsub : c j • (B j : F) = 1 - ∑ k ∈ Finset.univ.erase j, c k • (B k : F) :=
          eq_sub_of_add_eq hsplit
        rw [← hsub, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
      rw [hbi₀]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨⟨0, hpos⟩, hb0⟩
      · refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        have hkne : k ≠ j := Finset.ne_of_mem_erase hk
        have hne0 : σ.symm k ≠ ⟨0, hpos⟩ := by
          intro heq
          apply hkne
          have := congrArg σ heq
          simpa [σ] using this
        exact Submodule.subset_span ⟨σ.symm k, by simp [b, hne0]⟩
    · have hne0 : σ.symm j ≠ ⟨0, hpos⟩ := by
        intro heq
        apply hj
        have := congrArg σ heq
        simpa [σ] using this
      exact Submodule.subset_span ⟨σ.symm j, by simp [b, hne0]⟩
  have hspan : Submodule.span K (Set.range b) = S := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only [b]
      split_ifs
      · exact h1
      · exact (B (σ i)).2
    · intro x hx
      have hrepr : x = ∑ j, B.repr ⟨x, hx⟩ j • (B j : F) := by
        have h := B.sum_repr ⟨x, hx⟩
        calc x = (↑(⟨x, hx⟩ : S) : F) := rfl
          _ = (↑(∑ j, B.repr ⟨x, hx⟩ j • B j) : F) := congrArg Subtype.val h.symm
          _ = ∑ j, B.repr ⟨x, hx⟩ j • (B j : F) := by
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      rw [hrepr]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hBmem j)
  have hli : LinearIndependent K b := by
    let b' : Fin (Module.finrank K S) → S := fun i => ⟨b i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩
    have hsp' : Submodule.span K (Set.range b') = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : F) ∈ Submodule.span K (Set.range b) := hspan.symm ▸ x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      obtain ⟨f, hf⟩ := hx
      exact ⟨f, Subtype.ext (by simpa [b'] using hf)⟩
    have hli' : LinearIndependent K b' := linearIndependent_of_top_le_span_of_card_eq_finrank
      (by rw [hsp']) (Fintype.card_fin _)
    exact hli'.map' S.subtype S.ker_subtype
  exact ⟨b, ⟨hpos, hb0⟩, hli, hspan⟩

lemma linearDisjoint_of_ker_generators {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {d : ℕ} (b : Fin d → F)
    (G : Finset (MvPolynomial (Fin d) K))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin d) K)) = RingHom.ker (MvPolynomial.aeval b).toRingHom)
    (K₁ : Subfield K)
    (hGK₁ : ∀ g ∈ G, ∀ μ : Fin d →₀ ℕ, g.coeff μ ∈ K₁)
    [Algebra K₁ F] (halg : ∀ c : K₁, algebraMap K₁ F c = algebraMap K F (c : K)) :
    ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → IntermediateField.adjoin K₁ (Set.range b)),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * (f i : F) = 0 →
      ∀ i, f i = 0 := by
  classical
  let F₁ : IntermediateField K₁ F := IntermediateField.adjoin K₁ (Set.range b)
  let R₁ : Subalgebra K₁ F := Algebra.adjoin K₁ (Set.range b)
  have hR₁ : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → R₁),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * (f i : F) = 0 →
      ∀ i, f i = 0 := by
    intro m α f hα hsum i₀
    have hlift : ∀ i : Fin m, ∃ p : MvPolynomial (Fin d) K₁, MvPolynomial.aeval b p = (f i : F) := by
      intro i
      have hmem : (f i : F) ∈ AlgHom.range (MvPolynomial.aeval (R := K₁) b) := by
        rw [MvPolynomial.aeval_range]
        exact (f i).2
      exact hmem
    choose p hp using hlift
    have hker : ∑ i : Fin m, MvPolynomial.C (α i) * (p i).map K₁.subtype ∈
        RingHom.ker (MvPolynomial.aeval b).toRingHom := by
      rw [RingHom.mem_ker]
      change MvPolynomial.aeval b (∑ i, MvPolynomial.C (α i) * (p i).map K₁.subtype) = 0
      rw [map_sum]
      have hterm : ∀ i, MvPolynomial.aeval b (MvPolynomial.C (α i) * (p i).map K₁.subtype) =
          algebraMap K F (α i) * (f i : F) := by
        intro i
        rw [map_mul, MvPolynomial.aeval_C]
        have hmap : MvPolynomial.aeval b ((p i).map K₁.subtype) = MvPolynomial.aeval b (p i) := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
          congr 1
          exact RingHom.ext fun c => (halg c).symm
        rw [hmap, hp i]
      simp_rw [hterm]
      exact hsum
    rw [← hG, Submodule.mem_span_finset] at hker
    obtain ⟨q, -, hq⟩ := hker
    have hglift : ∀ g : MvPolynomial (Fin d) K, (∀ μ, g.coeff μ ∈ K₁) →
        ∃ g₀ : MvPolynomial (Fin d) K₁, g₀.map K₁.subtype = g := by
      intro g hg
      let gf : (Fin d →₀ ℕ) →₀ K₁ := Finsupp.ofSupportFinite (fun μ => (⟨g.coeff μ, hg μ⟩ : K₁)) (by
        refine g.support.finite_toSet.subset fun μ hμ => ?_
        rw [Function.mem_support] at hμ
        exact Finsupp.mem_support_iff.mpr fun h0 => hμ (Subtype.ext h0))
      refine ⟨AddMonoidAlgebra.coeffEquiv.symm gf, ?_⟩
      ext μ
      rw [MvPolynomial.coeff_map]
      change ((gf μ : K₁) : K) = g.coeff μ
      rfl
    have hG_lift : ∀ g : G, ∃ g₀ : MvPolynomial (Fin d) K₁, g₀.map K₁.subtype = g.1 :=
      fun g => hglift g.1 (hGK₁ g.1 g.2)
    choose g₀ hg₀ using hG_lift
    let U : Submodule K₁ K := Submodule.span K₁ (Set.range α)
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    let eU : (Fin m → K₁) ≃ₗ[K₁] U :=
      LinearEquiv.ofBijective (Fintype.linearCombination K₁ fun i => (⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ : U))
        ⟨by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro v hv
          have hv' : ∑ i, v i • α i = 0 := by
            have := congrArg Subtype.val hv
            simpa [Fintype.linearCombination_apply] using this
          funext i
          exact Fintype.linearIndependent_iff.mp hα v hv' i,
        fun ⟨x, hx⟩ => by
          rw [Submodule.mem_span_range_iff_exists_fun] at hx
          obtain ⟨v, hv⟩ := hx
          exact ⟨v, Subtype.ext (by simpa [Fintype.linearCombination_apply] using hv)⟩⟩
    let φU : U →ₗ[K₁] K₁ := (LinearMap.proj i₀).comp eU.symm.toLinearMap
    let φ : K →ₗ[K₁] K₁ := φU.comp (Submodule.projectionOnto U V hUV)
    have hφα : ∀ i : Fin m, φ (α i) = if i = i₀ then 1 else 0 := by
      intro i
      have hproj : Submodule.projectionOnto U V hUV (α i) =
          ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_left hUV ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
      change φU (Submodule.projectionOnto U V hUV (α i)) = _
      rw [hproj]
      let δ : Fin m → K₁ := Pi.single i (1 : K₁)
      have hev : eU δ = ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
        apply Subtype.ext
        change (↑(∑ j : Fin m, δ j • (⟨α j, Submodule.subset_span ⟨j, rfl⟩⟩ : U)) : K) = α i
        simp [δ, Pi.single_apply]
      have hsymm : eU.symm ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ = δ := by
        rw [← hev, eU.symm_apply_apply]
      change (eU.symm ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩) i₀ = _
      rw [hsymm]
      simp only [δ, Pi.single_apply]
      by_cases h : i = i₀
      · subst h; simp
      · simp [h, Ne.symm h]
    let Φ : MvPolynomial (Fin d) K →ₗ[K₁] MvPolynomial (Fin d) K₁ :=
      (AddMonoidAlgebra.coeffLinearEquiv K₁).symm.toLinearMap.comp
        ((Finsupp.mapRange.linearMap φ).comp (AddMonoidAlgebra.coeffLinearEquiv K₁).toLinearMap)
    have hΦ_coeff : ∀ (r : MvPolynomial (Fin d) K) (μ : Fin d →₀ ℕ),
        (Φ r).coeff μ = φ (r.coeff μ) := fun _ _ => rfl
    have hΦ_mul : ∀ (r : MvPolynomial (Fin d) K) (t : MvPolynomial (Fin d) K₁),
        Φ (r * t.map K₁.subtype) = Φ r * t := by
      intro r t
      apply MvPolynomial.ext
      intro μ
      rw [hΦ_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [MvPolynomial.coeff_map, hΦ_coeff]
      have hsmul : r.coeff xy.1 * K₁.subtype (t.coeff xy.2) = t.coeff xy.2 • r.coeff xy.1 := by
        change r.coeff xy.1 * ((t.coeff xy.2 : K₁) : K) = ((t.coeff xy.2 : K₁) : K) * r.coeff xy.1
        rw [mul_comm]
      rw [hsmul, φ.map_smul, smul_eq_mul, mul_comm]
    have hΦ_lhs : Φ (∑ i : Fin m, MvPolynomial.C (α i) * (p i).map K₁.subtype) = p i₀ := by
      apply MvPolynomial.ext
      intro μ
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ i : Fin m,
          (Φ (MvPolynomial.C (α i) * (p i).map K₁.subtype)).coeff μ =
            if i = i₀ then (p i₀).coeff μ else 0 := by
        intro i
        rw [hΦ_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
        have hsmul : α i * K₁.subtype ((p i).coeff μ) = (p i).coeff μ • α i := by
          change α i * (((p i).coeff μ : K₁) : K) = (((p i).coeff μ : K₁) : K) * α i
          rw [mul_comm]
        rw [hsmul, φ.map_smul, smul_eq_mul, hφα i]
        split_ifs with hi
        · subst hi; simp
        · simp
      simp_rw [hterm]
      simp
    have hΦ_rhs : Φ (∑ g ∈ G, q g • g) = ∑ g ∈ G.attach, Φ (q g.1) * g₀ g := by
      rw [← Finset.sum_attach G (fun g => q g • g), map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change Φ (q g.1 * g.1) = Φ (q g.1) * g₀ g
      rw [← hg₀ g, hΦ_mul]
    have hp_eq : p i₀ = ∑ g ∈ G.attach, Φ (q g.1) * g₀ g := by
      rw [← hΦ_lhs, ← hq, hΦ_rhs]
    apply Subtype.ext
    change (f i₀ : F) = 0
    rw [← hp i₀, hp_eq, map_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_mul]
    have hg0 : MvPolynomial.aeval b (g₀ g) = 0 := by
      have : MvPolynomial.aeval b (g₀ g) = MvPolynomial.aeval b ((g₀ g).map K₁.subtype) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        congr 1
        exact RingHom.ext fun c => halg c
      rw [this, hg₀ g]
      have hmem : g.1 ∈ RingHom.ker (MvPolynomial.aeval b).toRingHom := by
        rw [← hG]
        exact Ideal.subset_span g.2
      exact hmem
    rw [hg0, mul_zero]
  have hfrac : ∀ x : F₁, ∃ a c : R₁, c ≠ 0 ∧ (x : F) = (a : F) / (c : F) := by
    intro x
    let Q : IntermediateField K₁ F :=
      { carrier := {y : F | ∃ a c : R₁, c ≠ 0 ∧ y = (a : F) / (c : F)}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := fun {y z} ⟨a₁, c₁, hc₁, hy⟩ ⟨a₂, c₂, hc₂, hz⟩ => by
          refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
          have hc₁' : (c₁ : F) ≠ 0 := fun h => hc₁ (Subtype.ext h)
          have hc₂' : (c₂ : F) ≠ 0 := fun h => hc₂ (Subtype.ext h)
          rw [hy, hz]
          push_cast
          field_simp
        mul_mem' := fun {y z} ⟨a₁, c₁, hc₁, hy⟩ ⟨a₂, c₂, hc₂, hz⟩ => by
          refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
          rw [hy, hz]
          push_cast
          ring
        inv_mem' := fun {y} ⟨a, c, hc, hy⟩ => by
          by_cases ha : a = 0
          · refine ⟨0, 1, one_ne_zero, ?_⟩
            rw [hy, ha]; simp
          · refine ⟨c, a, ha, ?_⟩
            rw [hy, inv_div]
        algebraMap_mem' := fun r => ⟨algebraMap K₁ R₁ r, 1, one_ne_zero, by simp⟩ }
    have hF₁Q : F₁ ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨b i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩
    exact hF₁Q x.2
  intro m α f hα hsum i₀
  choose a c hc hfac using fun i => hfrac (f i)
  let D : R₁ := ∏ i : Fin m, c i
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have hDneF : (D : F) ≠ 0 := fun h => hDne (Subtype.ext h)
  let f' : Fin m → R₁ := fun i => a i * ∏ j ∈ Finset.univ.erase i, c j
  have hf'_eq : ∀ i, (f' i : F) = (D : F) * (f i : F) := by
    intro i
    rw [hfac i]
    have hci : (c i : F) ≠ 0 := fun h => hc i (Subtype.ext h)
    have hprod : (D : F) = (c i : F) * ∏ j ∈ Finset.univ.erase i, (c j : F) := by
      have h1 := (Finset.mul_prod_erase Finset.univ (fun j => c j) (Finset.mem_univ i)).symm
      exact (congrArg Subtype.val h1).trans (by simp)
    have hf'val : (f' i : F) = (a i : F) * ∏ j ∈ Finset.univ.erase i, (c j : F) := by
      simp [f']
    rw [hf'val, hprod]
    field_simp
  have hsum' : ∑ i, algebraMap K F (α i) * (f' i : F) = 0 := by
    simp_rw [hf'_eq]
    have hfacD : ∑ i, algebraMap K F (α i) * ((D : F) * (f i : F)) =
        (D : F) * ∑ i, algebraMap K F (α i) * (f i : F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfacD, hsum, mul_zero]
  have h0 := hR₁ m α f' hα hsum' i₀
  have h0F : (D : F) * (f i₀ : F) = 0 := by rw [← hf'_eq i₀, h0]; rfl
  exact Subtype.ext ((mul_eq_zero.mp h0F).resolve_left hDneF)

lemma countable_adjoin_range {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    [Countable K] {d : ℕ} (b : Fin d → F) :
    Countable (IntermediateField.adjoin K (Set.range b)) := by
  classical
  let R : Subalgebra K F := Algebra.adjoin K (Set.range b)
  have hR_cnt : Countable R := by
    have : Countable (MvPolynomial (Fin d) K) := countable_mvPolynomial_of_countable
    let φ : MvPolynomial (Fin d) K → R := fun p =>
      ⟨MvPolynomial.aeval b p, by
        change MvPolynomial.aeval b p ∈ Algebra.adjoin K (Set.range b)
        rw [← MvPolynomial.aeval_range (R := K) b]
        exact ⟨p, rfl⟩⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      have hy' : y ∈ Algebra.adjoin K (Set.range b) := hy
      rw [← MvPolynomial.aeval_range (R := K) b] at hy'
      obtain ⟨p, rfl⟩ := hy'
      exact ⟨p, rfl⟩
    exact hsurj.countable
  have hfrac : ∀ x : IntermediateField.adjoin K (Set.range b),
      ∃ ac : R × R, (x : F) = (ac.1 : F) / (ac.2 : F) := by
    intro x
    let Q : IntermediateField K F :=
      { carrier := {y : F | ∃ a c : R, c ≠ 0 ∧ y = (a : F) / (c : F)}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := fun {y z} ⟨a₁, c₁, hc₁, hy⟩ ⟨a₂, c₂, hc₂, hz⟩ => by
          refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
          have hc₁' : (c₁ : F) ≠ 0 := fun h => hc₁ (Subtype.ext h)
          have hc₂' : (c₂ : F) ≠ 0 := fun h => hc₂ (Subtype.ext h)
          rw [hy, hz]; push_cast; field_simp
        mul_mem' := fun {y z} ⟨a₁, c₁, hc₁, hy⟩ ⟨a₂, c₂, hc₂, hz⟩ => by
          refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
          rw [hy, hz]; push_cast; ring
        inv_mem' := fun {y} ⟨a, c, hc, hy⟩ => by
          by_cases ha : a = 0
          · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hy, ha]; simp
          · refine ⟨c, a, ha, ?_⟩; rw [hy, inv_div]
        algebraMap_mem' := fun r => ⟨algebraMap K R r, 1, one_ne_zero, by simp⟩ }
    have hle : IntermediateField.adjoin K (Set.range b) ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨b i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩
    obtain ⟨a, c, _, h⟩ := hle x.2
    exact ⟨(a, c), h⟩
  choose g hg using hfrac
  refine Function.Injective.countable (f := g) fun x y hxy => ?_
  apply Subtype.ext
  rw [hg x, hg y, hxy]

end CountableSubfield

section TranscendenceDegreeOne

universe u v

lemma normalize_valuation_to_place {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (v : Valuation F ValueGroup)
    (htriv : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1)
    (hnontriv : ∃ x : F, x ≠ 0 ∧ v x ≠ 1) :
    ∃ (q : Place K F) (d : ℕ), 0 < d ∧ (∀ x : F, v x = (q.val x) ^ d) ∧ ∀ x : F,
      (q.val x ≤ 1 ↔ v x ≤ 1) ∧ (q.val x < 1 ↔ v x < 1) ∧ (1 < q.val x ↔ 1 < v x) := by
  classical
  have hpos_ex : ∃ n : ℕ, 0 < n ∧ ∃ x : F, x ≠ 0 ∧ v x = WithZero.exp (n : ℤ) := by
    obtain ⟨x, hx0, hxv1⟩ := hnontriv
    have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx0
    set k : ℤ := WithZero.log (v x)
    have hkx : v x = WithZero.exp k := (WithZero.exp_log hvx0).symm
    have hk0 : k ≠ 0 := by
      intro h0
      apply hxv1
      rw [hkx, h0, WithZero.exp_zero]
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · refine ⟨(-k).toNat, by omega, x⁻¹, inv_ne_zero hx0, ?_⟩
      rw [map_inv₀, hkx, ← WithZero.exp_neg]
      congr 1
      omega
    · refine ⟨k.toNat, by omega, x, hx0, ?_⟩
      rw [hkx]
      congr 1
      omega
  let d : ℕ := Nat.find hpos_ex
  have hd_spec : 0 < d ∧ ∃ x : F, x ≠ 0 ∧ v x = WithZero.exp (d : ℤ) := Nat.find_spec hpos_ex
  have hd_pos : 0 < d := hd_spec.1
  have hd_posZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
  have hd_min : ∀ n : ℕ, 0 < n → (∃ x : F, x ≠ 0 ∧ v x = WithZero.exp (n : ℤ)) → d ≤ n :=
    fun n hn hx => Nat.find_min' hpos_ex ⟨hn, hx⟩
  obtain ⟨π, hπ0, hπv⟩ := hd_spec.2
  have hd_dvd : ∀ x : F, x ≠ 0 → (d : ℤ) ∣ WithZero.log (v x) := by
    intro x hx0
    have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx0
    set k : ℤ := WithZero.log (v x)
    set r : ℤ := k % (d : ℤ)
    set q : ℤ := k / (d : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hd_posZ)
    have hrlt : r < (d : ℤ) := Int.emod_lt_of_pos k hd_posZ
    have hdiv : (d : ℤ) * q + r = k := Int.mul_ediv_add_emod k (d : ℤ)
    by_cases hr : r = 0
    · exact ⟨q, by omega⟩
    · exfalso
      have hrpos : 0 < r.toNat := by omega
      have hle : d ≤ r.toNat := hd_min r.toNat hrpos ⟨x * π ^ (-q), mul_ne_zero hx0 (zpow_ne_zero _ hπ0), by
        have hvx : v x = WithZero.exp k := (WithZero.exp_log hvx0).symm
        rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul, hvx, ← WithZero.exp_add]
        congr 1
        simp only [zsmul_eq_mul, Int.cast_id]
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
        rw [hr_eq]
        linarith⟩
      omega
  let f : F → ValueGroup := fun x =>
    if x = 0 then 0 else WithZero.exp (WithZero.log (v x) / (d : ℤ))
  have hf_mul_d : ∀ x : F, x ≠ 0 → (d : ℤ) * (WithZero.log (v x) / (d : ℤ)) = WithZero.log (v x) :=
    fun x hx0 => Int.mul_ediv_cancel' (hd_dvd x hx0)
  have hf_le_iff : ∀ x y : F, f x ≤ f y ↔ v x ≤ v y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [f]
    · by_cases hy : y = 0
      · subst hy
        have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
        simp [f, hx, hvx0]
      · have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
        have hvy0 : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
        simp only [f, if_neg hx, if_neg hy, WithZero.exp_le_exp]
        rw [← WithZero.exp_log hvx0, ← WithZero.exp_log hvy0, WithZero.exp_le_exp]
        calc WithZero.log (v x) / (d : ℤ) ≤ WithZero.log (v y) / (d : ℤ)
            ↔ (d : ℤ) * (WithZero.log (v x) / (d : ℤ)) ≤ (d : ℤ) * (WithZero.log (v y) / (d : ℤ)) :=
              (mul_le_mul_iff_right₀ hd_posZ).symm
          _ ↔ WithZero.log (v x) ≤ WithZero.log (v y) := by rw [hf_mul_d x hx, hf_mul_d y hy]
  let qv : Valuation F ValueGroup :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by simp [f, one_ne_zero]
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [f, hx]
        · by_cases hy : y = 0
          · simp [f, hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
            have hvy0 : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
            simp only [f, if_neg hx, if_neg hy, if_neg hxy, ← WithZero.exp_add, WithZero.exp_inj]
            rw [map_mul, WithZero.log_mul hvx0 hvy0]
            exact Int.add_ediv_of_dvd_left (hd_dvd x hx)
      map_add_le_max' := fun x y => by
        rcases le_total (v x) (v y) with hxy | hyx
        · have h1 : v (x + y) ≤ v y := (v.map_add x y).trans (max_le hxy le_rfl)
          exact ((hf_le_iff (x + y) y).mpr h1).trans (le_max_right _ _)
        · have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl hyx)
          exact ((hf_le_iff (x + y) x).mpr h1).trans (le_max_left _ _) }
  have hsurj : Function.Surjective qv := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg0
    · exact ⟨0, map_zero qv⟩
    · refine ⟨π ^ (WithZero.log g), ?_⟩
      change f (π ^ (WithZero.log g)) = g
      have hne : π ^ (WithZero.log g) ≠ 0 := zpow_ne_zero _ hπ0
      conv_rhs => rw [← WithZero.exp_log hg0]
      dsimp only [f]
      rw [if_neg hne, map_zpow₀, hπv, ← WithZero.exp_zsmul, WithZero.log_exp]
      simp only [zsmul_eq_mul, Int.cast_id]
      rw [Int.mul_ediv_cancel (WithZero.log g) (ne_of_gt hd_posZ)]
  have htriv' : ∀ c : K, c ≠ 0 → qv (algebraMap K F c) = 1 := by
    intro c hc
    have hne : algebraMap K F c ≠ 0 := (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr hc
    change f (algebraMap K F c) = 1
    simp [f, hne, htriv c hc]
  refine ⟨⟨qv, hsurj, htriv'⟩, d, hd_pos, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      simp [zero_pow hd_pos.ne']
    · have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      change v x = (f x) ^ d
      simp only [f, if_neg hx, ← WithZero.exp_nsmul, nsmul_eq_mul]
      rw [hf_mul_d x hx, WithZero.exp_log hvx0]
  · have hle : qv x ≤ 1 ↔ v x ≤ 1 := by
      change f x ≤ 1 ↔ v x ≤ 1
      have h1 : f 1 = 1 := by simp [f, one_ne_zero]
      have hv1 : v 1 = 1 := map_one v
      calc f x ≤ 1 ↔ f x ≤ f 1 := by rw [h1]
        _ ↔ v x ≤ v 1 := hf_le_iff x 1
        _ ↔ v x ≤ 1 := by rw [hv1]
    have hge : 1 ≤ qv x ↔ 1 ≤ v x := by
      change 1 ≤ f x ↔ 1 ≤ v x
      have h1 : f 1 = 1 := by simp [f, one_ne_zero]
      have hv1 : v 1 = 1 := map_one v
      calc 1 ≤ f x ↔ f 1 ≤ f x := by rw [h1]
        _ ↔ v 1 ≤ v x := hf_le_iff 1 x
        _ ↔ 1 ≤ v x := by rw [hv1]
    exact ⟨hle, by rw [lt_iff_not_ge, lt_iff_not_ge, hge], by rw [lt_iff_not_ge, lt_iff_not_ge, hle]⟩

lemma exists_place_extending_polynomial_X {K₀ : Type u} [Field K₀]
    {L : Type v} [Field L] [Algebra K₀ L]
    {E : Type v} [Field E] [Algebra K₀ E] [Algebra L E] [IsScalarTower K₀ L E]
    {F : Type v} [Field F] [Algebra K₀ F] [Algebra E F] [IsScalarTower K₀ E F]
    [FiniteDimensional E F]
    (u : E) (hu : Transcendental L u)
    (hE : IntermediateField.adjoin L ({u} : Set E) = ⊤) :
    ∃ q : Place K₀ F,
      q.val (algebraMap E F u) < 1 ∧
      ∀ y : L, y ≠ 0 → q.val (algebraMap E F (algebraMap L E y)) = 1 := by
  classical
  let R : Subalgebra L E := Algebra.adjoin L ({u} : Set E)
  let ePoly : Polynomial L ≃ₐ[L] R := Polynomial.algEquivOfTranscendental L u hu
  have : IsPrincipalIdealRing R :=
    IsPrincipalIdealRing.of_surjective ePoly.toRingHom ePoly.surjective
  have : IsDedekindDomain R := IsPrincipalIdealRing.isDedekindDomain R
  have : IsFractionRing R E := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact isUnit_iff_ne_zero.mpr (fun h => nonZeroDivisors.ne_zero hx (Subtype.ext h))
    · intro z
      let Q : IntermediateField L E :=
        { carrier := {y : E | ∃ a c : R, c ≠ 0 ∧ y = (a : E) / (c : E)}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := fun {y w} ⟨a₁, c₁, hc₁, hy⟩ ⟨a₂, c₂, hc₂, hw⟩ => by
            refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            have hc₁' : (c₁ : E) ≠ 0 := fun h => hc₁ (Subtype.ext h)
            have hc₂' : (c₂ : E) ≠ 0 := fun h => hc₂ (Subtype.ext h)
            rw [hy, hw]; push_cast; field_simp
          mul_mem' := fun {y w} ⟨a₁, c₁, hc₁, hy⟩ ⟨a₂, c₂, hc₂, hw⟩ => by
            refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            rw [hy, hw]; push_cast; ring
          inv_mem' := fun {y} ⟨a, c, hc, hy⟩ => by
            by_cases ha : a = 0
            · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hy, ha]; simp
            · refine ⟨c, a, ha, ?_⟩; rw [hy, inv_div]
          algebraMap_mem' := fun r => ⟨algebraMap L R r, 1, one_ne_zero, by simp⟩ }
      have hQtop : Q = ⊤ := by
        rw [eq_top_iff, ← hE, IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact ⟨⟨u, Algebra.subset_adjoin rfl⟩, 1, one_ne_zero, by simp⟩
      have hzQ : z ∈ Q := by rw [hQtop]; trivial
      obtain ⟨a, c, hc, hzac⟩ := hzQ
      refine ⟨⟨a, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, ?_⟩
      change z * (c : E) = (a : E)
      have hc' : (c : E) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [hzac, div_mul_cancel₀ _ hc']
    · intro x y h
      exact ⟨1, by simpa using Subtype.ext h⟩
  let Lsep : IntermediateField E F := separableClosure E F
  have : FiniteDimensional E Lsep := Module.Finite.of_injective Lsep.toSubmodule.subtype Subtype.val_injective
  have : Algebra.IsSeparable E Lsep := separableClosure.isSeparable E F
  let C : Subalgebra R Lsep := integralClosure R Lsep
  have : IsDedekindDomain C := integralClosure.isDedekindDomain R E Lsep
  have : IsFractionRing C Lsep := integralClosure.isFractionRing_of_finite_extension E Lsep
  have : Algebra.IsIntegral R C := ⟨fun x => by
    obtain ⟨p, hp_monic, hp_eval⟩ := x.2
    refine ⟨p, hp_monic, Subtype.ext ?_⟩
    change C.val (Polynomial.eval₂ (algebraMap R C) x p) = 0
    have hhom := Polynomial.hom_eval₂ p (algebraMap R C) C.val.toRingHom x
    exact hhom.trans hp_eval⟩
  let uR : R := ⟨u, Algebra.subset_adjoin rfl⟩
  have huR_eq : ePoly Polynomial.X = uR := by
    apply Subtype.ext
    exact congrArg Subtype.val (Polynomial.algEquivOfTranscendental_apply_X L u hu)
  have huR_ne : uR ≠ 0 := by
    intro h
    have hX : (Polynomial.X : Polynomial L) = 0 := ePoly.injective (by rw [huR_eq, h, map_zero])
    exact Polynomial.X_ne_zero hX
  let P : Ideal R := Ideal.span {uR}
  have hP_max : P.IsMaximal := by
    have hX_max : (Ideal.span ({Polynomial.X} : Set (Polynomial L))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have hmap : Ideal.map ePoly.toRingHom (Ideal.span {Polynomial.X}) = P := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) huR_eq
    rw [← hmap]
    exact Ideal.map_isMaximal_of_equiv ePoly.toRingEquiv
  have hcomap_bot : Ideal.comap (algebraMap R C) ⊥ ≤ P := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have hx0 : x = 0 := by
      apply Subtype.ext
      have h1 : (algebraMap R Lsep x : Lsep) = 0 := congrArg Subtype.val hx
      have h2 : algebraMap E Lsep (x : E) = 0 := h1
      exact (algebraMap E Lsep).injective (by simpa using h2)
    rw [hx0]
    exact P.zero_mem
  obtain ⟨M, hM_max, hMP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hcomap_bot
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have huP : uR ∈ P := Ideal.subset_span rfl
    rw [← hMP, Ideal.mem_comap, hbot, Ideal.mem_bot] at huP
    have h1 : (algebraMap R C uR : Lsep) = 0 := congrArg Subtype.val huP
    have h2 : algebraMap E Lsep (uR : E) = 0 := h1
    exact huR_ne (Subtype.ext ((algebraMap E Lsep).injective (by simpa using h2)))
  let vM : IsDedekindDomain.HeightOneSpectrum C := ⟨M, hM_max.isPrime, hM_ne_bot⟩
  let vsep : Valuation Lsep ValueGroup := vM.valuation Lsep
  have hvsep_u : vsep (algebraMap E Lsep u) < 1 := by
    have huC : algebraMap R C uR ∈ M := by
      have : uR ∈ Ideal.comap (algebraMap R C) M := by rw [hMP]; exact Ideal.subset_span rfl
      exact this
    have heq : algebraMap C Lsep (algebraMap R C uR) = algebraMap E Lsep u := rfl
    rw [← heq]
    exact (vM.valuation_lt_one_iff_mem (K := Lsep) _).mpr huC
  have hvsep_L : ∀ y : L, y ≠ 0 → vsep (algebraMap E Lsep (algebraMap L E y)) = 1 := by
    intro y hy
    have hmem : ∀ z : L, vsep (algebraMap E Lsep (algebraMap L E z)) ≤ 1 := fun z => by
      have heq : algebraMap C Lsep (algebraMap R C (algebraMap L R z)) =
          algebraMap E Lsep (algebraMap L E z) := rfl
      rw [← heq]
      exact vM.valuation_le_one (K := Lsep) _
    have h1 := hmem y
    have h2 := hmem y⁻¹
    have hmul : algebraMap E Lsep (algebraMap L E y) * algebraMap E Lsep (algebraMap L E y⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy, map_one, map_one]
    have hprod : vsep (algebraMap E Lsep (algebraMap L E y)) *
        vsep (algebraMap E Lsep (algebraMap L E y⁻¹)) = 1 := by
      rw [← map_mul, hmul, map_one]
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have hne_y : algebraMap E Lsep (algebraMap L E y) ≠ 0 := by simp [hy]
    have hne_inv : algebraMap E Lsep (algebraMap L E y⁻¹) ≠ 0 := by simp [hy]
    have hvy0 : vsep (algebraMap E Lsep (algebraMap L E y)) ≠ 0 :=
      (Valuation.ne_zero_iff vsep).mpr hne_y
    have hv_inv0 : vsep (algebraMap E Lsep (algebraMap L E y⁻¹)) ≠ 0 :=
      (Valuation.ne_zero_iff vsep).mpr hne_inv
    set a : ℤ := WithZero.log (vsep (algebraMap E Lsep (algebraMap L E y)))
    set b : ℤ := WithZero.log (vsep (algebraMap E Lsep (algebraMap L E y⁻¹)))
    have ha : vsep (algebraMap E Lsep (algebraMap L E y)) = WithZero.exp a :=
      (WithZero.exp_log hvy0).symm
    have hb : vsep (algebraMap E Lsep (algebraMap L E y⁻¹)) = WithZero.exp b :=
      (WithZero.exp_log hv_inv0).symm
    rw [ha, hb, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at hprod
    rw [ha, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    rw [hb, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
    omega
  have : IsPurelyInseparable Lsep F := separableClosure.isPurelyInseparable E F
  have : FiniteDimensional Lsep F := Module.Finite.of_restrictScalars_finite E Lsep F
  let p : ℕ := ringExpChar Lsep
  have : ExpChar Lsep p := ringExpChar.expChar Lsep
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap Lsep F).injective p
  let B := Module.finBasis Lsep F
  have hBpow : ∀ i, ∃ n : ℕ, (B i) ^ (p ^ n) ∈ Lsep := fun i => by
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem Lsep p (B i)
    exact ⟨n, ha ▸ a.2⟩
  choose n hn using hBpow
  let N : ℕ := Finset.univ.sup n
  have hpow_sum : ∀ (s : Finset (Fin (Module.finrank Lsep F))) (g : Fin (Module.finrank Lsep F) → F),
      (∑ i ∈ s, g i) ^ (p ^ N) = ∑ i ∈ s, (g i) ^ (p ^ N) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (pow_ne_zero N (expChar_pos F p).ne')]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_expChar_pow, ih, Finset.sum_insert ha]
  have hpow_mem : ∀ x : F, x ^ (p ^ N) ∈ Lsep := by
    intro x
    have hsum : x = ∑ i, (B.repr x i : F) * B i := by
      have h := (B.sum_repr x).symm
      simpa [Algebra.smul_def] using h
    rw [hsum, hpow_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_pow]
    refine mul_mem (pow_mem (B.repr x i).2 _) ?_
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hpow_eq : (B i) ^ (p ^ N) = ((B i) ^ (p ^ n i)) ^ (p ^ (N - n i)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow_eq]
    exact pow_mem (hn i) _
  let w : Valuation F ValueGroup :=
    { toFun := fun x => vsep ⟨x ^ (p ^ N), hpow_mem x⟩
      map_zero' := by
        have h0 : (0 : F) ^ (p ^ N) = 0 := zero_pow (pow_ne_zero N (expChar_pos F p).ne')
        have : (⟨(0 : F) ^ (p ^ N), hpow_mem 0⟩ : Lsep) = 0 := Subtype.ext h0
        rw [this, map_zero]
      map_one' := by
        have : (⟨(1 : F) ^ (p ^ N), hpow_mem 1⟩ : Lsep) = 1 := Subtype.ext (one_pow _)
        rw [this, map_one]
      map_mul' := fun x y => by
        have : (⟨(x * y) ^ (p ^ N), hpow_mem (x * y)⟩ : Lsep) =
            ⟨x ^ (p ^ N), hpow_mem x⟩ * ⟨y ^ (p ^ N), hpow_mem y⟩ := Subtype.ext (mul_pow x y _)
        rw [this, map_mul]
      map_add_le_max' := fun x y => by
        have : (⟨(x + y) ^ (p ^ N), hpow_mem (x + y)⟩ : Lsep) =
            ⟨x ^ (p ^ N), hpow_mem x⟩ + ⟨y ^ (p ^ N), hpow_mem y⟩ :=
          Subtype.ext (add_pow_expChar_pow x y p N)
        rw [this]
        exact vsep.map_add _ _ }
  have hw_Lsep : ∀ z : Lsep, w (z : F) = (vsep z) ^ (p ^ N) := by
    intro z
    have : (⟨(z : F) ^ (p ^ N), hpow_mem (z : F)⟩ : Lsep) = z ^ (p ^ N) := Subtype.ext rfl
    change vsep ⟨(z : F) ^ (p ^ N), hpow_mem (z : F)⟩ = (vsep z) ^ (p ^ N)
    rw [this, map_pow]
  have hpN_pos : 0 < p ^ N := Nat.pos_of_ne_zero (pow_ne_zero N (expChar_pos F p).ne')
  have hw_u : w (algebraMap E F u) < 1 := by
    have heq : algebraMap E F u = ((algebraMap E Lsep u : Lsep) : F) := rfl
    rw [heq, hw_Lsep]
    exact pow_lt_one₀ zero_le hvsep_u hpN_pos.ne'
  have hw_L : ∀ y : L, y ≠ 0 → w (algebraMap E F (algebraMap L E y)) = 1 := by
    intro y hy
    have heq : algebraMap E F (algebraMap L E y) = ((algebraMap E Lsep (algebraMap L E y) : Lsep) : F) := rfl
    rw [heq, hw_Lsep, hvsep_L y hy, one_pow]
  have hw_K₀ : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1 := by
    intro c hc
    have heq : algebraMap K₀ F c = algebraMap E F (algebraMap L E (algebraMap K₀ L c)) := by
      rw [← IsScalarTower.algebraMap_apply K₀ L E, ← IsScalarTower.algebraMap_apply K₀ E F]
    rw [heq]
    exact hw_L (algebraMap K₀ L c) (by simpa using hc)
  have hu_ne_F : algebraMap E F u ≠ 0 := by
    intro h
    exact huR_ne (Subtype.ext ((algebraMap E F).injective (by simpa [uR] using h)))
  obtain ⟨q, -, -, -, hq⟩ := normalize_valuation_to_place w hw_K₀ ⟨algebraMap E F u, hu_ne_F, hw_u.ne⟩
  refine ⟨q, (hq _).2.1.mpr hw_u, fun y hy => ?_⟩
  have h1 := (hq (algebraMap E F (algebraMap L E y))).1.mpr (le_of_eq (hw_L y hy))
  have h2 : ¬ q.val (algebraMap E F (algebraMap L E y)) < 1 := by
    rw [(hq _).2.1, hw_L y hy]
    exact lt_irrefl 1
  exact le_antisymm h1 (not_lt.mp h2)

lemma algebraicIndependent_pair_mul_inv {L : Type*} [Field L] {E : Type*} [Field E] [Algebra L E]
    {z y : E} (hz : z ≠ 0) (hind : AlgebraicIndependent L ![z, y]) :
    AlgebraicIndependent L ![z, y * z⁻¹] := by
  classical
  rw [algebraicIndependent_iff] at hind ⊢
  intro P hPval
  by_contra hP0
  let D : ℕ := P.totalDegree
  let Q : MvPolynomial (Fin 2) L :=
    ∑ μ ∈ P.support, MvPolynomial.monomial
      (Finsupp.single 0 (μ 0 + (D - μ 1)) + Finsupp.single 1 (μ 1)) (P.coeff μ)
  have hQ0 : Q ≠ 0 := by
    obtain ⟨μ₀, hμ₀⟩ := MvPolynomial.support_nonempty.mpr hP0
    intro h0
    let ν₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (μ₀ 0 + (D - μ₀ 1)) + Finsupp.single 1 (μ₀ 1)
    have hcoeff : MvPolynomial.coeff ν₀ Q = P.coeff μ₀ := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single μ₀]
      · simp [ν₀]
      · intro μ hμ hne
        rw [if_neg]
        intro heq
        apply hne
        have h0 := Finsupp.ext_iff.mp heq 0
        have h1 := Finsupp.ext_iff.mp heq 1
        simp [ν₀] at h0 h1
        have hμ1 : μ 1 ≤ D := (Finsupp.le_degree 1 μ).trans (MvPolynomial.le_totalDegree hμ)
        have hμ01 : μ₀ 1 ≤ D := (Finsupp.le_degree 1 μ₀).trans (MvPolynomial.le_totalDegree hμ₀)
        ext i
        fin_cases i
        · change μ 0 = μ₀ 0; omega
        · exact h1
      · intro h; exact (h hμ₀).elim
    rw [h0, MvPolynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hμ₀) hcoeff.symm
  have hQv : MvPolynomial.aeval ![z, y] Q = z ^ D * MvPolynomial.aeval ![z, y * z⁻¹] P := by
    conv_rhs => rw [MvPolynomial.as_sum P, map_sum, Finset.mul_sum]
    simp only [Q, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ1 : μ 1 ≤ D := (Finsupp.le_degree 1 μ).trans (MvPolynomial.le_totalDegree hμ)
    have hprod1 : (Finsupp.single (0 : Fin 2) (μ 0 + (D - μ 1)) + Finsupp.single 1 (μ 1)).prod
        (fun i k => (![z, y] i) ^ k) = z ^ (μ 0 + (D - μ 1)) * y ^ (μ 1) := by
      rw [Finsupp.prod_add_index']
      · simp [Finsupp.prod_single_index]
      · intro _; exact pow_zero _
      · intro _ _ _; exact pow_add _ _ _
    have hprod2 : μ.prod (fun i k => (![z, y * z⁻¹] i) ^ k) = z ^ (μ 0) * (y * z⁻¹) ^ (μ 1) := by
      have hfin : μ.prod (fun i k => (![z, y * z⁻¹] i) ^ k) =
          ∏ i : Fin 2, (![z, y * z⁻¹] i) ^ (μ i) :=
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      rw [hfin, Fin.prod_univ_two]
      rfl
    rw [hprod1, hprod2, mul_pow, inv_pow]
    have hpowD : z ^ D = z ^ (D - μ 1) * z ^ (μ 1) := by
      rw [← pow_add, Nat.sub_add_cancel hμ1]
    have hzpow : z ^ (μ 1) ≠ 0 := pow_ne_zero _ hz
    rw [pow_add, hpowD]
    field_simp
  exact hQ0 (hind Q (by rw [hQv, hPval, mul_zero]))

lemma transcendental_inv_adjoin_of_pair {L : Type*} [Field L] {E : Type*} [Field E] [Algebra L E]
    {z y : E} (hind : AlgebraicIndependent L ![z, y]) :
    Transcendental (IntermediateField.adjoin L ({y} : Set E)) z⁻¹ := by
  have h1 := hind.transcendental_adjoin (s := ({1} : Set (Fin 2))) (i := (0 : Fin 2)) (by simp)
  have htr1 : Transcendental (IntermediateField.adjoin L (![z, y] '' ({1} : Set (Fin 2)))) z :=
    (IntermediateField.transcendental_adjoin_iff (F := L) (s := ![z, y] '' ({1} : Set (Fin 2)))).mpr h1
  have himg : (![z, y] '' ({1} : Set (Fin 2))) = ({y} : Set E) := by simp
  have htr : Transcendental (IntermediateField.adjoin L ({y} : Set E)) z := himg ▸ htr1
  intro halg
  exact htr (by simpa using halg.inv)

lemma exists_place_of_pair {K₀ : Type u} [Field K₀] {F₀ : Type v} [Field F₀] [Algebra K₀ F₀]
    (M₀ E : IntermediateField K₀ F₀) [FiniteDimensional E F₀]
    (hM₀E : M₀ ≤ E) {z w : F₀} (hzE : z ∈ E) (hwE : w ∈ E)
    (hz : z ≠ 0) (hw : w ≠ 0)
    (hind : AlgebraicIndependent M₀ ![z, w])
    (hE_le : ∀ x ∈ E, x ∈ IntermediateField.adjoin (IntermediateField.adjoin K₀ (insert w (M₀ : Set F₀))) ({z⁻¹} : Set F₀)) :
    ∃ q : Place K₀ F₀, 1 < q.val z ∧ q.val w = 1 := by
  classical
  let L : IntermediateField K₀ F₀ := IntermediateField.adjoin K₀ (insert w (M₀ : Set F₀))
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.insert_subset hwE hM₀E)
  have hM₀L : M₀ ≤ L := fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem w hx)
  let _ : Algebra L E := (IntermediateField.inclusion hLE).toRingHom.toAlgebra
  have : IsScalarTower K₀ L E := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : IsScalarTower L E F₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hL_eq : ∀ x : F₀, x ∈ L ↔ x ∈ IntermediateField.adjoin M₀ ({w} : Set F₀) := by
    intro x
    constructor
    · intro hx
      let N : IntermediateField M₀ F₀ := IntermediateField.adjoin M₀ ({w} : Set F₀)
      let Q : IntermediateField K₀ F₀ :=
        { carrier := (N : Set F₀)
          mul_mem' := N.mul_mem'
          one_mem' := N.one_mem'
          add_mem' := N.add_mem'
          zero_mem' := N.zero_mem'
          algebraMap_mem' := fun c => N.algebraMap_mem ⟨algebraMap K₀ F₀ c, M₀.algebraMap_mem c⟩
          inv_mem' := N.inv_mem' }
      have hle : L ≤ Q := by
        rw [IntermediateField.adjoin_le_iff]
        rintro a (ha | ha)
        · rw [ha]
          exact IntermediateField.subset_adjoin M₀ ({w} : Set F₀) rfl
        · exact N.algebraMap_mem ⟨a, ha⟩
      exact hle hx
    · intro hx
      let Q : IntermediateField M₀ F₀ :=
        { carrier := (L : Set F₀)
          mul_mem' := L.mul_mem'
          one_mem' := L.one_mem'
          add_mem' := L.add_mem'
          zero_mem' := L.zero_mem'
          algebraMap_mem' := fun a => hM₀L a.2
          inv_mem' := L.inv_mem' }
      have hle : IntermediateField.adjoin M₀ ({w} : Set F₀) ≤ Q := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        rw [Set.mem_singleton_iff.mp ha]
        exact IntermediateField.subset_adjoin K₀ (insert w (M₀ : Set F₀)) (Set.mem_insert w _)
      exact hle hx
  let eL : L ≃+* IntermediateField.adjoin M₀ ({w} : Set F₀) :=
    { toFun := fun a => ⟨a.1, (hL_eq a.1).mp a.2⟩
      invFun := fun a => ⟨a.1, (hL_eq a.1).mpr a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let zinvE : E := ⟨z⁻¹, E.inv_mem hzE⟩
  have hzinv_tr : Transcendental L zinvE := by
    have htr := transcendental_inv_adjoin_of_pair hind
    intro ⟨p, hp0, hpz⟩
    apply htr
    refine ⟨p.map eL.toRingHom, Polynomial.map_ne_zero hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hpz
    have hhom := Polynomial.hom_eval₂ p (algebraMap L E) E.val.toRingHom zinvE
    have hzero : E.val.toRingHom (Polynomial.eval₂ (algebraMap L E) zinvE p) = 0 := by
      rw [hpz, map_zero]
    rw [hzero] at hhom
    exact hhom.symm
  have hE_top : IntermediateField.adjoin L ({zinvE} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    let S : IntermediateField L E := IntermediateField.adjoin L ({zinvE} : Set E)
    let T : IntermediateField L F₀ := S.map (IsScalarTower.toAlgHom L E F₀)
    have hle : IntermediateField.adjoin L ({z⁻¹} : Set F₀) ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨zinvE, IntermediateField.subset_adjoin L ({zinvE} : Set E) rfl, rfl⟩
    obtain ⟨a', ha'S, ha'eq⟩ := hle (hE_le a.1 a.2)
    have ha_eq : a' = a := Subtype.ext ha'eq
    rwa [← ha_eq]
  obtain ⟨q, hq_u, hq_L⟩ := exists_place_extending_polynomial_X (K₀ := K₀) (L := L) (E := E) (F := F₀)
    zinvE hzinv_tr hE_top
  refine ⟨q, ?_, ?_⟩
  · have hv0 : q.val z ≠ 0 := (Valuation.ne_zero_iff q.val).mpr hz
    have hinv : q.val z⁻¹ < 1 := hq_u
    rw [map_inv₀] at hinv
    exact (inv_lt_one_iff₀.mp hinv).resolve_left (not_le.mpr (zero_lt_iff.mpr hv0))
  · exact hq_L ⟨w, IntermediateField.subset_adjoin K₀ (insert w (M₀ : Set F₀)) (Set.mem_insert w _)⟩
      (fun h => hw (congrArg Subtype.val h))

lemma exists_separating_transcendence_element_of_hasGenus {K₀ : Type u} [Field K₀] [IsAlgClosed K₀]
    {F₀ : Type v} [Field F₀] [Algebra K₀ F₀]
    (hfg : (⊤ : IntermediateField K₀ F₀).FG)
    (hns : ¬ Function.Surjective (algebraMap K₀ F₀))
    {g : ℕ} (hg : HasGenus K₀ F₀ g) :
    ∃ t : F₀, Transcendental K₀ t ∧
      FiniteDimensional K₀⟮t⟯ F₀ ∧ Algebra.IsSeparable K₀⟮t⟯ F₀ := by
  classical
  have : Algebra.EssFiniteType K₀ F₀ := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨s, hs_tb, hs_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K₀ F₀
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have : IsEmpty (∅ : Finset F₀) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
    have : Algebra.IsAlgebraic K₀ F₀ := hs_tb.isEmpty_iff_isAlgebraic.mp inferInstance
    have : Algebra.IsIntegral K₀ F₀ := Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
    exact hns (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K₀) (K := F₀)).2
  have hs_le_one : s.card ≤ 1 := by
    by_contra hgt
    have hs2 : 2 ≤ s.card := by omega
    obtain ⟨p⟩ := hg.1
    obtain ⟨N, hN⟩ := hg.2 p
    set m : ℕ := max N (g + 1)
    obtain ⟨hfin_m, hrank_m⟩ := hN m (le_max_left N (g + 1))
    have hrank_ge2 : 2 ≤ Module.finrank K₀ (riemannRoch K₀ F₀ (Finsupp.single p (m : ℤ))) := by
      have : g + 1 ≤ m := le_max_right N (g + 1)
      omega
    have hex_z : ∃ z ∈ riemannRoch K₀ F₀ (Finsupp.single p (m : ℤ)),
        z ∉ (algebraMap K₀ F₀).range := by
      by_contra hall
      push Not at hall
      have hle1 : riemannRoch K₀ F₀ (Finsupp.single p (m : ℤ)) ≤ Submodule.span K₀ ({(1 : F₀)} : Set F₀) := by
        intro x hx
        obtain ⟨c, rfl⟩ := hall x hx
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      have : Module.Finite K₀ (Submodule.span K₀ ({(1 : F₀)} : Set F₀)) :=
        Module.Finite.span_of_finite K₀ (Set.finite_singleton 1)
      have hfr1 : Module.finrank K₀ (Submodule.span K₀ ({(1 : F₀)} : Set F₀)) ≤ 1 :=
        (finrank_span_le_card ({(1 : F₀)} : Set F₀)).trans (by simp)
      have hfr_le : Module.finrank K₀ (riemannRoch K₀ F₀ (Finsupp.single p (m : ℤ))) ≤
          Module.finrank K₀ (Submodule.span K₀ ({(1 : F₀)} : Set F₀)) := Submodule.finrank_mono hle1
      omega
    obtain ⟨z, hz_rr, hz_notK⟩ := hex_z
    have hz_tr : Transcendental K₀ z := by
      intro halg
      have : Algebra.IsAlgebraic K₀ K₀⟮z⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
      have hbot : K₀⟮z⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K₀⟮z⟯
      have hz_bot : z ∈ (⊥ : IntermediateField K₀ F₀) := hbot ▸ IntermediateField.mem_adjoin_simple_self K₀ z
      exact hz_notK hz_bot
    have hz_indep : AlgebraicIndepOn K₀ id ({z} : Set F₀) :=
      (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set F₀))).mpr hz_tr
    obtain ⟨t, hzt, ht_tb⟩ := exists_isTranscendenceBasis_superset hz_indep
    have hcard_eq : Cardinal.mk t = Cardinal.mk (s : Set F₀) := by
      have h := ht_tb.lift_cardinalMk_eq hs_tb
      simpa using h
    have ht_ge2 : (2 : Cardinal) ≤ Cardinal.mk t := by
      rw [hcard_eq]
      have hcs : Cardinal.mk (s : Set F₀) = (s.card : Cardinal) := by
        simp
      rw [hcs]
      exact_mod_cast hs2
    have hex_y : ∃ y ∈ t, y ≠ z := by
      by_contra hall
      push Not at hall
      have hsub : t ⊆ {z} := fun y hy => Set.mem_singleton_iff.mpr (hall y hy)
      have hle1 : Cardinal.mk t ≤ 1 := (Cardinal.mk_le_mk_of_subset hsub).trans (by simp)
      have : (2 : Cardinal) ≤ 1 := ht_ge2.trans hle1
      norm_num at this
    obtain ⟨y, hyt, hyz⟩ := hex_y
    let E : IntermediateField K₀ F₀ := IntermediateField.adjoin K₀ t
    have : Algebra.IsAlgebraic E F₀ := by
      have hrange : Set.range ((↑) : t → F₀) = t := Subtype.range_coe
      exact show Algebra.IsAlgebraic (IntermediateField.adjoin K₀ t) F₀ from
        hrange ▸ ht_tb.isAlgebraic_field
    have : Algebra.EssFiniteType E F₀ := Algebra.EssFiniteType.of_comp K₀ E F₀
    have : FiniteDimensional E F₀ := Algebra.finite_of_essFiniteType_of_isAlgebraic
    let t0 : Set F₀ := t \ {z, y}
    let M₀ : IntermediateField K₀ F₀ := IntermediateField.adjoin K₀ t0
    have hM₀E : M₀ ≤ E :=
      IntermediateField.adjoin_le_iff.mpr fun a ha => IntermediateField.subset_adjoin _ _ ha.1
    have hzE : z ∈ E := IntermediateField.subset_adjoin _ _ (hzt rfl)
    have hyE : y ∈ E := IntermediateField.subset_adjoin _ _ hyt
    have hz_ne : z ≠ 0 := fun h => hz_notK ⟨0, by simp [h]⟩
    have hy_ne : y ≠ 0 := by
      intro h
      have hy_indep : Transcendental K₀ y := ht_tb.1.transcendental ⟨y, hyt⟩
      exact hy_indep (h ▸ isAlgebraic_zero)
    have hsub_indep : AlgebraicIndependent M₀ ![z, y] := by
      have ht_indep : AlgebraicIndependent K₀ ((↑) : t → F₀) := ht_tb.1
      let t_emb : Fin 2 ⊕ t0 → t := fun s =>
        match s with
        | Sum.inl 0 => ⟨z, hzt rfl⟩
        | Sum.inl 1 => ⟨y, hyt⟩
        | Sum.inr x => ⟨x.1, x.2.1⟩
      have hinj : Function.Injective t_emb := by
        rintro (i₁ | x₁) (i₂ | x₂) h
        · fin_cases i₁ <;> fin_cases i₂
          · rfl
          · exact (hyz (congrArg (fun a : t => a.1) h.symm)).elim
          · exact (hyz (congrArg (fun a : t => a.1) h)).elim
          · rfl
        · fin_cases i₁
          · exact (x₂.2.2 (Or.inl (congrArg (fun a : t => a.1) h.symm))).elim
          · exact (x₂.2.2 (Or.inr (congrArg (fun a : t => a.1) h.symm))).elim
        · fin_cases i₂
          · exact (x₁.2.2 (Or.inl (congrArg (fun a : t => a.1) h))).elim
          · exact (x₁.2.2 (Or.inr (congrArg (fun a : t => a.1) h))).elim
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : t => a.1) h))
      have hcomp : AlgebraicIndependent K₀ (((↑) : t → F₀) ∘ t_emb) := ht_indep.comp t_emb hinj
      have hsum := (AlgebraicIndependent.sumElim_iff (R := K₀)
        (x := fun x : t0 => x.1) (y := ![z, y])).mp (by
        convert hcomp using 1
        ext (i | x)
        · fin_cases i <;> rfl
        · rfl)
      have hrange : Set.range (fun x : t0 => x.1) = t0 := Subtype.range_coe
      have hsub_indep_alg : AlgebraicIndependent (Algebra.adjoin K₀ t0) ![z, y] :=
        hrange ▸ hsum.2
      exact (IntermediateField.algebraicIndependent_adjoin_iff (F := K₀) (s := t0)).mpr hsub_indep_alg
    obtain ⟨q₁, hq₁_z, hq₁_y⟩ := exists_place_of_pair M₀ E hM₀E hzE hyE hz_ne hy_ne hsub_indep (by
      intro x hx
      let L₁ : IntermediateField K₀ F₀ := IntermediateField.adjoin K₀ (insert y (M₀ : Set F₀))
      let N₁ : IntermediateField L₁ F₀ := IntermediateField.adjoin L₁ ({z⁻¹} : Set F₀)
      let Q₁ : IntermediateField K₀ F₀ :=
        { carrier := (N₁ : Set F₀)
          mul_mem' := N₁.mul_mem'
          one_mem' := N₁.one_mem'
          add_mem' := N₁.add_mem'
          zero_mem' := N₁.zero_mem'
          algebraMap_mem' := fun c => N₁.algebraMap_mem ⟨algebraMap K₀ F₀ c, L₁.algebraMap_mem c⟩
          inv_mem' := N₁.inv_mem' }
      have hle : E ≤ Q₁ := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw
        by_cases hwz : w = z
        · rw [hwz, ← inv_inv z]
          exact N₁.inv_mem (IntermediateField.subset_adjoin L₁ ({z⁻¹} : Set F₀) rfl)
        · by_cases hwy : w = y
          · rw [hwy]
            exact N₁.algebraMap_mem ⟨y, IntermediateField.subset_adjoin _ _ (Set.mem_insert y _)⟩
          · have hw0 : w ∈ t0 := ⟨hw, fun h => h.elim hwz hwy⟩
            exact N₁.algebraMap_mem
              ⟨w, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem y (IntermediateField.subset_adjoin _ _ hw0))⟩
      exact hle hx)
    obtain ⟨q₂, hq₂_z, hq₂_y'⟩ := exists_place_of_pair M₀ E hM₀E hzE (E.mul_mem hyE (E.inv_mem hzE))
      hz_ne (mul_ne_zero hy_ne (inv_ne_zero hz_ne))
      (algebraicIndependent_pair_mul_inv hz_ne hsub_indep) (by
      intro x hx
      let L₂ : IntermediateField K₀ F₀ := IntermediateField.adjoin K₀ (insert (y * z⁻¹) (M₀ : Set F₀))
      let N₂ : IntermediateField L₂ F₀ := IntermediateField.adjoin L₂ ({z⁻¹} : Set F₀)
      let Q₂ : IntermediateField K₀ F₀ :=
        { carrier := (N₂ : Set F₀)
          mul_mem' := N₂.mul_mem'
          one_mem' := N₂.one_mem'
          add_mem' := N₂.add_mem'
          zero_mem' := N₂.zero_mem'
          algebraMap_mem' := fun c => N₂.algebraMap_mem ⟨algebraMap K₀ F₀ c, L₂.algebraMap_mem c⟩
          inv_mem' := N₂.inv_mem' }
      have hle : E ≤ Q₂ := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw
        by_cases hwz : w = z
        · rw [hwz, ← inv_inv z]
          exact N₂.inv_mem (IntermediateField.subset_adjoin L₂ ({z⁻¹} : Set F₀) rfl)
        · by_cases hwy : w = y
          · rw [hwy]
            have hyEq : y = (y * z⁻¹) * (z⁻¹)⁻¹ := by simp [hz_ne]
            rw [hyEq]
            refine N₂.mul_mem ?_ (N₂.inv_mem (IntermediateField.subset_adjoin L₂ ({z⁻¹} : Set F₀) rfl))
            exact N₂.algebraMap_mem
              ⟨y * z⁻¹, IntermediateField.subset_adjoin _ _ (Set.mem_insert (y * z⁻¹) _)⟩
          · have hw0 : w ∈ t0 := ⟨hw, fun h => h.elim hwz hwy⟩
            exact N₂.algebraMap_mem
              ⟨w, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem (y * z⁻¹) (IntermediateField.subset_adjoin _ _ hw0))⟩
      exact hle hx)
    have hq₂_y : 1 < q₂.val y := by
      have hmul : q₂.val y = q₂.val (y * z⁻¹) * q₂.val z := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
      rw [hmul, hq₂_y', one_mul]
      exact hq₂_z
    have hq_ne : q₁ ≠ q₂ := by
      intro h
      rw [← h, hq₁_y] at hq₂_y
      exact lt_irrefl 1 hq₂_y
    have hbd : ∀ q : Place K₀ F₀, q ≠ p → q.val z ≤ 1 := by
      intro q hqp
      have h := (mem_riemannRoch_iff _ z).mp hz_rr q
      simpa [Finsupp.single_apply, hqp.symm] using h
    by_cases h1 : q₁ = p
    · have h2 : q₂ ≠ p := fun h => hq_ne (h1.trans h.symm)
      exact not_le.mpr hq₂_z (hbd q₂ h2)
    · exact not_le.mpr hq₁_z (hbd q₁ h1)
  have hs_card : s.card = 1 := le_antisymm hs_le_one (Finset.one_le_card.mpr hs_ne)
  obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp hs_card
  have ht₀_tr : Transcendental K₀ t₀ := hs_tb.1.transcendental ⟨t₀, Finset.mem_singleton_self t₀⟩
  have hEq : IntermediateField.adjoin K₀ (({t₀} : Finset F₀) : Set F₀) = K₀⟮t₀⟯ := by simp
  have hsep : Algebra.IsSeparable K₀⟮t₀⟯ F₀ := hEq ▸ hs_sep
  have : Algebra.IsAlgebraic K₀⟮t₀⟯ F₀ := by
    have hrange : Set.range ((↑) : ({t₀} : Finset F₀) → F₀) = ({t₀} : Set F₀) := by simp
    exact hrange ▸ hs_tb.isAlgebraic_field
  have : Algebra.EssFiniteType K₀⟮t₀⟯ F₀ := Algebra.EssFiniteType.of_comp K₀ K₀⟮t₀⟯ F₀
  have hfin : FiniteDimensional K₀⟮t₀⟯ F₀ := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨t₀, ht₀_tr, hfin, hsep⟩

end TranscendenceDegreeOne

section ConstantFieldExtension

lemma valuation_map_add_eq_left {F : Type*} [Field F] (v : Valuation F ValueGroup)
    {a b : F} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (v.map_add a b).trans (max_le le_rfl h.le)
  · have h1 : v a = v ((a + b) + (-b)) := by rw [add_neg_cancel_right]
    rw [h1]
    have h2 : v ((a + b) + (-b)) ≤ max (v (a + b)) (v (-b)) := v.map_add _ _
    rw [v.map_neg] at h2
    rcases max_cases (v (a + b)) (v b) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at h2; exact h2
    · rw [hm] at h2
      exfalso
      rw [← h1] at h2
      exact not_lt.mpr h2 h

lemma valuation_finset_sum_le {F : Type*} [Field F] (v : Valuation F ValueGroup)
    {ι : Type*} (s : Finset ι) (f : ι → F) :
    v (∑ i ∈ s, f i) ≤ s.sup (fun i => v (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (v.map_add _ _).trans (max_le_max_left _ ih)

lemma valuation_finset_sum_lt {F : Type*} [Field F] (v : Valuation F ValueGroup)
    {ι : Type*} (s : Finset ι) (f : ι → F) {c : ValueGroup} (hc : 0 < c)
    (h : ∀ i ∈ s, v (f i) < c) :
    v (∑ i ∈ s, f i) < c := by
  refine lt_of_le_of_lt (valuation_finset_sum_le v s f) ?_
  rw [Finset.sup_lt_iff hc]
  exact h

lemma residue_eq_const_of_trdeg_one {K₁ : Type*} [Field K₁] [IsAlgClosed K₁]
    {F₁ : Type*} [Field F₁] [Algebra K₁ F₁]
    {t : F₁} (ht_tr : Transcendental K₁ t) (ht_alg : Algebra.IsAlgebraic K₁⟮t⟯ F₁)
    (p₁ : Place K₁ F₁) (x : F₁) (hx : p₁.val x ≤ 1) :
    ∃ c : K₁, p₁.val (x - algebraMap K₁ F₁ c) < 1 := by
  classical
  obtain ⟨π, hπ⟩ := p₁.property.1 (WithZero.exp (-1 : ℤ))
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ
    exact WithZero.coe_ne_zero hπ.symm
  have hπ_lt : p₁.val π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hπ_tr : Transcendental K₁ π := by
    intro halg
    have : Algebra.IsAlgebraic K₁ K₁⟮π⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hbot : K₁⟮π⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K₁⟮π⟯
    have hmem : π ∈ (⊥ : IntermediateField K₁ F₁) := hbot ▸ IntermediateField.mem_adjoin_simple_self K₁ π
    obtain ⟨c, rfl⟩ := hmem
    have hc0 : c ≠ 0 := fun h => hπ0 (by simp [h])
    change p₁.val (algebraMap K₁ F₁ c) < 1 at hπ_lt
    rw [p₁.property.2 c hc0] at hπ_lt
    exact lt_irrefl 1 hπ_lt
  have hx_alg : IsAlgebraic K₁⟮π⟯ x := by
    by_contra hx_tr
    have hrangeπ : Set.range (fun _ : Unit => π) = ({π} : Set F₁) := by ext; simp
    have hx_tr_if : Transcendental (IntermediateField.adjoin K₁ (Set.range (fun _ : Unit => π))) x :=
      hrangeπ.symm ▸ hx_tr
    have hx_tr_alg : Transcendental (Algebra.adjoin K₁ (Set.range (fun _ : Unit => π))) x :=
      (IntermediateField.transcendental_adjoin_iff (F := K₁) (s := Set.range (fun _ : Unit => π))).mp hx_tr_if
    have hπ_ind : AlgebraicIndependent K₁ (fun _ : Unit => π) :=
      (algebraicIndependent_singleton_iff ()).mpr hπ_tr
    have hx_ind_adj : AlgebraicIndependent (Algebra.adjoin K₁ (Set.range (fun _ : Unit => π)))
        (fun _ : Unit => x) :=
      (algebraicIndependent_singleton_iff ()).mpr hx_tr_alg
    have hpair_ind : AlgebraicIndependent K₁ (Sum.elim (fun _ : Unit => x) (fun _ : Unit => π)) :=
      AlgebraicIndependent.sumElim_iff.mpr ⟨hπ_ind, hx_ind_adj⟩
    have hpair_inj : Function.Injective (Sum.elim (fun _ : Unit => x) (fun _ : Unit => π)) :=
      hpair_ind.injective
    have hx_ne_π : x ≠ π := fun h => by
      have := hpair_inj (a₁ := Sum.inl ()) (a₂ := Sum.inr ()) (by simpa using h)
      cases this
    let s2 : Set F₁ := {x, π}
    have hs2_range : Set.range (Sum.elim (fun _ : Unit => x) (fun _ : Unit => π)) = s2 := by
      ext a
      simp only [Set.mem_range, s2, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(⟨⟩ | ⟨⟩), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr (), rfl⟩
    have hs2_ind : AlgebraicIndepOn K₁ id s2 := by
      let e2 : s2 ≃ Unit ⊕ Unit :=
        (Equiv.setCongr hs2_range.symm).trans (Equiv.ofInjective _ hpair_inj).symm
      have hcomp : ((↑) : s2 → F₁) = (Sum.elim (fun _ : Unit => x) (fun _ : Unit => π)) ∘ e2 := by
        ext ⟨a, ha⟩
        exact (Equiv.apply_ofInjective_symm hpair_inj ⟨a, hs2_range.symm ▸ ha⟩).symm
      rw [AlgebraicIndepOn, hcomp]
      exact hpair_ind.comp e2 e2.injective
    obtain ⟨B, hs2B, hB_tb⟩ := exists_isTranscendenceBasis_superset hs2_ind
    have ht_ind : AlgebraicIndependent K₁ ((↑) : ({t} : Set F₁) → F₁) :=
      (algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set F₁))).mpr ht_tr
    have htb_t : IsTranscendenceBasis K₁ ((↑) : ({t} : Set F₁) → F₁) := by
      rw [ht_ind.isTranscendenceBasis_iff_isAlgebraic]
      have hrange : Set.range ((↑) : ({t} : Set F₁) → F₁) = ({t} : Set F₁) := Subtype.range_coe
      have halg_if : Algebra.IsAlgebraic (IntermediateField.adjoin K₁ (Set.range ((↑) : ({t} : Set F₁) → F₁))) F₁ :=
        hrange.symm ▸ ht_alg
      exact ⟨fun y => (IntermediateField.isAlgebraic_adjoin_iff
        (F := K₁) (s := Set.range ((↑) : ({t} : Set F₁) → F₁))).mp (halg_if.isAlgebraic y)⟩
    have hcard_eq : Cardinal.mk B = Cardinal.mk ({t} : Set F₁) := by
      have h := hB_tb.lift_cardinalMk_eq htb_t
      simpa using h
    have h2_le : (2 : Cardinal) ≤ Cardinal.mk B := by
      have hcard_s2 : Cardinal.mk s2 = 2 := by
        simp [s2, hx_ne_π]
      rw [← hcard_s2]
      exact Cardinal.mk_le_mk_of_subset hs2B
    rw [hcard_eq, Cardinal.mk_singleton] at h2_le
    norm_num at h2_le
  obtain ⟨P, hP0, hPx⟩ := hx_alg
  let Rπ : Subalgebra K₁ F₁ := Algebra.adjoin K₁ ({π} : Set F₁)
  have hfrac : ∀ y : K₁⟮π⟯, ∃ a c : Rπ, c ≠ 0 ∧ (y : F₁) = (a : F₁) / (c : F₁) := by
    intro y
    let Q : IntermediateField K₁ F₁ :=
      { carrier := {w : F₁ | ∃ a c : Rπ, c ≠ 0 ∧ w = (a : F₁) / (c : F₁)}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
          refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
          have hc₁' : (c₁ : F₁) ≠ 0 := fun h => hc₁ (Subtype.ext h)
          have hc₂' : (c₂ : F₁) ≠ 0 := fun h => hc₂ (Subtype.ext h)
          rw [hw₁, hw₂]; push_cast; field_simp
        mul_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
          refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
          rw [hw₁, hw₂]; push_cast; ring
        inv_mem' := fun {w} ⟨a, c, hc, hw⟩ => by
          by_cases ha : a = 0
          · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hw, ha]; simp
          · refine ⟨c, a, ha, ?_⟩; rw [hw, inv_div]
        algebraMap_mem' := fun r => ⟨algebraMap K₁ Rπ r, 1, one_ne_zero, by simp⟩ }
    have hle : K₁⟮π⟯ ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ⟨⟨π, Algebra.subset_adjoin rfl⟩, 1, one_ne_zero, by simp⟩
    exact hle y.2
  let n : ℕ := P.natDegree
  choose a c hc hfac using fun i : Fin (n + 1) => hfrac (P.coeff i.1)
  let D : Rπ := ∏ i : Fin (n + 1), c i
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have hDneF : (D : F₁) ≠ 0 := fun h => hDne (Subtype.ext h)
  let ePoly : Polynomial K₁ ≃ₐ[K₁] Rπ := Polynomial.algEquivOfTranscendental K₁ π hπ_tr
  let g : Fin (n + 1) → Polynomial K₁ := fun i =>
    ePoly.symm (a i * ∏ j ∈ Finset.univ.erase i, c j)
  have hg_eval : ∀ i : Fin (n + 1),
      Polynomial.aeval π (g i) = (D : F₁) * (P.coeff i.1 : F₁) := by
    intro i
    have hev : Polynomial.aeval π (g i) = ((ePoly (g i) : Rπ) : F₁) := by
      have h1 := Polynomial.algEquivOfTranscendental_apply K₁ π hπ_tr (g i)
      have h2 := congrArg Subtype.val h1
      have h3 : ((Polynomial.aeval (⟨π, Algebra.subset_adjoin rfl⟩ : Rπ) (g i) : Rπ) : F₁) =
          Polynomial.aeval π (g i) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def]
        exact Polynomial.hom_eval₂ (g i) (algebraMap K₁ Rπ) Rπ.val.toRingHom _
      exact h3.symm.trans h2.symm
    rw [hev, ePoly.apply_symm_apply]
    have hci : (c i : F₁) ≠ 0 := fun h => hc i (Subtype.ext h)
    have hprod : (D : F₁) = (c i : F₁) * ∏ j ∈ Finset.univ.erase i, (c j : F₁) := by
      have h1 := (Finset.mul_prod_erase Finset.univ (fun j => c j) (Finset.mem_univ i)).symm
      exact (congrArg Subtype.val h1).trans (by simp)
    rw [hfac i]
    have hval : ((a i * ∏ j ∈ Finset.univ.erase i, c j : Rπ) : F₁) =
        (a i : F₁) * ∏ j ∈ Finset.univ.erase i, (c j : F₁) := by simp
    rw [hval, hprod]
    field_simp
  have hsum_zero : ∑ i : Fin (n + 1), Polynomial.aeval π (g i) * x ^ i.1 = 0 := by
    simp_rw [hg_eval]
    have hfacD : ∑ i : Fin (n + 1), (D : F₁) * (P.coeff i.1 : F₁) * x ^ i.1 =
        (D : F₁) * ∑ i : Fin (n + 1), (P.coeff i.1 : F₁) * x ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfacD]
    have hPx' : ∑ i : Fin (n + 1), (P.coeff i.1 : F₁) * x ^ i.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (P.coeff k : F₁) * x ^ k)]
      have h1 := hPx
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h1
      simpa [n] using h1
    rw [hPx', mul_zero]
  have hex_nz : ∃ k : ℕ, ∃ i : Fin (n + 1), (g i).coeff k ≠ 0 := by
    have hlead : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hgn : g ⟨n, Nat.lt_succ_self n⟩ ≠ 0 := by
      intro h0
      have h1 := hg_eval ⟨n, Nat.lt_succ_self n⟩
      rw [h0, map_zero] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left hDneF
      exact hlead (Subtype.ext h2)
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hgn
    exact ⟨k, ⟨n, Nat.lt_succ_self n⟩, Polynomial.mem_support_iff.mp hk⟩
  let k₀ : ℕ := Nat.find hex_nz
  have hk₀_spec : ∃ i : Fin (n + 1), (g i).coeff k₀ ≠ 0 := Nat.find_spec hex_nz
  have hk₀_min : ∀ k < k₀, ∀ i : Fin (n + 1), (g i).coeff k = 0 := by
    intro k hk i
    by_contra hne
    exact Nat.find_min hex_nz hk ⟨i, hne⟩
  have hpoly_val_le : ∀ q : Polynomial K₁, p₁.val (Polynomial.aeval π q) ≤ 1 := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine (valuation_finset_sum_le p₁.val _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    rw [map_mul, map_pow]
    by_cases hc0 : q.coeff j = 0
    · simp [hc0]
    · rw [p₁.property.2 (q.coeff j) hc0, one_mul]
      exact pow_le_one' hπ_lt.le j
  let r : Fin (n + 1) → Polynomial K₁ := fun i =>
    ∑ j ∈ Finset.range ((g i).natDegree + 1),
      Polynomial.C ((g i).coeff (j + k₀ + 1)) * Polynomial.X ^ j
  have hg_split : ∀ i : Fin (n + 1),
      Polynomial.aeval π (g i) =
        π ^ k₀ * (algebraMap K₁ F₁ ((g i).coeff k₀) + π * Polynomial.aeval π (r i)) := by
    intro i
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hsplit : ∀ j ∈ Finset.range ((g i).natDegree + 1),
        algebraMap K₁ F₁ ((g i).coeff j) * π ^ j =
          if j < k₀ then 0 else
          if j = k₀ then π ^ k₀ * algebraMap K₁ F₁ ((g i).coeff k₀) else
          π ^ k₀ * (π * (algebraMap K₁ F₁ ((g i).coeff j) * π ^ (j - k₀ - 1))) := by
      intro j _
      split_ifs with hlt heq
      · rw [hk₀_min j hlt i, map_zero, zero_mul]
      · subst heq; ring
      · have hgt : k₀ + 1 ≤ j := by omega
        have hpow : π ^ j = π ^ k₀ * (π * π ^ (j - k₀ - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
    have hr_eval : Polynomial.aeval π (r i) =
        ∑ j ∈ Finset.range ((g i).natDegree + 1),
          algebraMap K₁ F₁ ((g i).coeff (j + k₀ + 1)) * π ^ j := by
      simp [r, map_sum, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hr_eval, Finset.mul_sum, mul_add, Finset.mul_sum]
    have hdeg : ∀ m, (g i).natDegree < m → (g i).coeff m = 0 := fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt hm
    have hsum_eq : ∑ j ∈ Finset.range ((g i).natDegree + 1),
        algebraMap K₁ F₁ ((g i).coeff j) * π ^ j =
        ∑ j ∈ Finset.range ((g i).natDegree + k₀ + 2),
          algebraMap K₁ F₁ ((g i).coeff j) * π ^ j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      have hgt : (g i).natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      rw [hdeg j hgt, map_zero, zero_mul]
    rw [hsum_eq]
    have hsplit2 : Finset.range ((g i).natDegree + k₀ + 2) =
        Finset.range (k₀ + 1) ∪ (Finset.range ((g i).natDegree + 1)).image (· + (k₀ + 1)) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hj
        by_cases h : j < k₀ + 1
        · exact Or.inl h
        · exact Or.inr ⟨j - (k₀ + 1), by omega, by omega⟩
      · rintro (h | ⟨m, hm, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (k₀ + 1))
        ((Finset.range ((g i).natDegree + 1)).image (· + (k₀ + 1))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_image] at hj1 hj2
      obtain ⟨m, _, rfl⟩ := hj2
      omega
    rw [hsplit2, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by omega)]
    congr 1
    · rw [Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range k₀, algebraMap K₁ F₁ ((g i).coeff j) * π ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hk₀_min j (Finset.mem_range.mp hj) i, map_zero, zero_mul]
      rw [hzero, zero_add, mul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : j + (k₀ + 1) = j + k₀ + 1 := by omega
      rw [hidx, pow_add, pow_succ]
      ring
  let Q : Polynomial K₁ := ∑ i : Fin (n + 1), Polynomial.C ((g i).coeff k₀) * Polynomial.X ^ i.1
  have hQ0 : Q ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hk₀_spec
    intro h0
    have hc : Q.coeff i₀.1 = (g i₀).coeff k₀ := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have : i₀.1 ≠ i.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [h0, Polynomial.coeff_zero] at hc
    exact hi₀ hc.symm
  have hQx : Polynomial.aeval x Q = -(π * ∑ i : Fin (n + 1), Polynomial.aeval π (r i) * x ^ i.1) := by
    have hsum_div : ∑ i : Fin (n + 1),
        (algebraMap K₁ F₁ ((g i).coeff k₀) + π * Polynomial.aeval π (r i)) * x ^ i.1 = 0 := by
      have hmul : π ^ k₀ * ∑ i : Fin (n + 1),
          (algebraMap K₁ F₁ ((g i).coeff k₀) + π * Polynomial.aeval π (r i)) * x ^ i.1 = 0 := by
        rw [Finset.mul_sum]
        have heq : ∑ i : Fin (n + 1),
            π ^ k₀ * ((algebraMap K₁ F₁ ((g i).coeff k₀) + π * Polynomial.aeval π (r i)) * x ^ i.1) =
            ∑ i : Fin (n + 1), Polynomial.aeval π (g i) * x ^ i.1 :=
          Finset.sum_congr rfl fun i _ => by rw [hg_split i]; ring
        rw [heq]
        exact hsum_zero
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k₀ hπ0)
    have hQev : Polynomial.aeval x Q = ∑ i : Fin (n + 1), algebraMap K₁ F₁ ((g i).coeff k₀) * x ^ i.1 := by
      simp [Q, map_sum, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hQev]
    have hsplit : ∑ i : Fin (n + 1),
        (algebraMap K₁ F₁ ((g i).coeff k₀) + π * Polynomial.aeval π (r i)) * x ^ i.1 =
        (∑ i : Fin (n + 1), algebraMap K₁ F₁ ((g i).coeff k₀) * x ^ i.1) +
        π * ∑ i : Fin (n + 1), Polynomial.aeval π (r i) * x ^ i.1 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit] at hsum_div
    exact eq_neg_of_add_eq_zero_left hsum_div
  have hQ_lt : p₁.val (Polynomial.aeval x Q) < 1 := by
    rw [hQx, Valuation.map_neg, map_mul]
    have hsum_le : p₁.val (∑ i : Fin (n + 1), Polynomial.aeval π (r i) * x ^ i.1) ≤ 1 := by
      refine (valuation_finset_sum_le p₁.val _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      rw [map_mul, map_pow]
      exact mul_le_one' (hpoly_val_le (r i)) (pow_le_one' hx i.1)
    by_cases hs0 : p₁.val (∑ i : Fin (n + 1), Polynomial.aeval π (r i) * x ^ i.1) = 0
    · rw [hs0, mul_zero]; exact zero_lt_one
    · have hne0 : p₁.val π ≠ 0 := (Valuation.ne_zero_iff p₁.val).mpr hπ0
      set a1 : ℤ := WithZero.log (p₁.val π)
      set b1 : ℤ := WithZero.log (p₁.val (∑ i : Fin (n + 1), Polynomial.aeval π (r i) * x ^ i.1))
      have ha1 : p₁.val π = WithZero.exp a1 := (WithZero.exp_log hne0).symm
      have hb1 : p₁.val (∑ i : Fin (n + 1), Polynomial.aeval π (r i) * x ^ i.1) = WithZero.exp b1 :=
        (WithZero.exp_log hs0).symm
      rw [ha1, hb1, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      rw [ha1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ_lt
      rw [hb1, ← WithZero.exp_zero, WithZero.exp_le_exp] at hsum_le
      omega
  have hsplitQ := (IsAlgClosed.splits Q).eq_prod_roots
  have hQeval_prod : Polynomial.aeval x Q =
      algebraMap K₁ F₁ Q.leadingCoeff * (Q.roots.map fun c => x - algebraMap K₁ F₁ c).prod := by
    conv_lhs => rw [hsplitQ]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    ext c
    simp
  rw [hQeval_prod, map_mul, p₁.property.2 Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ0),
    one_mul, map_multiset_prod] at hQ_lt
  by_contra hall
  push Not at hall
  have hge1 : 1 ≤ ((Q.roots.map fun c => x - algebraMap K₁ F₁ c).map p₁.val).prod := by
    refine Multiset.one_le_prod_of_one_le ?_
    intro v hv
    rw [Multiset.mem_map] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    rw [Multiset.mem_map] at hy
    obtain ⟨c, _, rfl⟩ := hy
    exact hall c
  exact not_lt.mpr hge1 hQ_lt

lemma val_sum_eq_sup_of_residue {K₁ : Type*} [Field K₁] {K : Type*} [Field K]
    {F₁ : Type*} [Field F₁] {F : Type*} [Field F]
    [Algebra K₁ K] [Algebra K₁ F₁] [Algebra K₁ F] [Algebra K F] [Algebra F₁ F]
    [IsScalarTower K₁ K F] [IsScalarTower K₁ F₁ F]
    (p₁ : Place K₁ F₁)
    (hres : ∀ x : F₁, p₁.val x ≤ 1 → ∃ c : K₁, p₁.val (x - algebraMap K₁ F₁ c) < 1)
    (w : Valuation F ValueGroup)
    (hw_K : ∀ c : K, c ≠ 0 → w (algebraMap K F c) = 1)
    (d : ℕ) (hd : 0 < d) (hw_pow : ∀ f : F₁, w (algebraMap F₁ F f) = (p₁.val f) ^ d)
    (m : ℕ) (α : Fin m → K) (f : Fin m → F₁) (hα : LinearIndependent K₁ α) :
    w (∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i)) =
      Finset.univ.sup (fun i => w (algebraMap F₁ F (f i))) := by
  classical
  have hα_ne : ∀ i : Fin m, α i ≠ 0 := fun i => hα.ne_zero i
  apply le_antisymm
  · refine (valuation_finset_sum_le w _ _).trans ?_
    refine Finset.sup_mono_fun fun i _ => ?_
    rw [map_mul, hw_K (α i) (hα_ne i), one_mul]
  · by_cases hsup0 : Finset.univ.sup (fun i => w (algebraMap F₁ F (f i))) = 0
    · rw [hsup0]; exact zero_le
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hsup0
        rw [hempty]
        rfl
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun i => w (algebraMap F₁ F (f i)))
      rw [hi₀]
      have hfi₀_val : w (algebraMap F₁ F (f i₀)) ≠ 0 := by rwa [← hi₀]
      have hfi₀_ne : f i₀ ≠ 0 := fun h => hfi₀_val (by simp [h])
      have hfi₀_neF : algebraMap F₁ F (f i₀) ≠ 0 := by simpa using hfi₀_ne
      have hrat_le : ∀ i : Fin m, p₁.val (f i / f i₀) ≤ 1 := by
        intro i
        have hw_le : w (algebraMap F₁ F (f i)) ≤ w (algebraMap F₁ F (f i₀)) := by
          rw [← hi₀]
          exact Finset.le_sup (f := fun j => w (algebraMap F₁ F (f j))) (Finset.mem_univ i)
        have hw_div : w (algebraMap F₁ F (f i / f i₀)) ≤ 1 := by
          rw [map_div₀, map_div₀]
          exact div_le_one_of_le₀ hw_le zero_le
        rw [hw_pow] at hw_div
        by_contra hgt
        push Not at hgt
        have hgt_pow : (1 : ValueGroup) < (p₁.val (f i / f i₀)) ^ d := by
          have hv0 : p₁.val (f i / f i₀) ≠ 0 := (zero_lt_one.trans hgt).ne'
          set k := WithZero.log (p₁.val (f i / f i₀))
          have hk : p₁.val (f i / f i₀) = WithZero.exp k := (WithZero.exp_log hv0).symm
          rw [hk, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt
          simp only [nsmul_eq_mul]
          nlinarith
        exact not_lt.mpr hw_div hgt_pow
      choose c hc using fun i => hres (f i / f i₀) (hrat_le i)
      have hci₀ : c i₀ = 1 := by
        have h1 := hc i₀
        rw [div_self hfi₀_ne] at h1
        by_contra hne1
        have hsub : (1 : K₁) - c i₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
        have h1' : (1 : F₁) - algebraMap K₁ F₁ (c i₀) = algebraMap K₁ F₁ (1 - c i₀) := by simp
        rw [h1', p₁.property.2 _ hsub] at h1
        exact lt_irrefl 1 h1
      have hcomb_ne : ∑ i : Fin m, c i • α i ≠ 0 := by
        intro h0
        have := Fintype.linearIndependent_iff.mp hα c h0 i₀
        rw [hci₀] at this
        exact one_ne_zero this
      have hdiv_eq : (∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i)) / algebraMap F₁ F (f i₀) =
          algebraMap K F (∑ i, c i • α i) +
            ∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i / f i₀ - algebraMap K₁ F₁ (c i)) := by
        rw [Finset.sum_div, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, map_sub, map_div₀,
          ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
        ring
      have hw_first : w (algebraMap K F (∑ i, c i • α i)) = 1 := hw_K _ hcomb_ne
      have hw_second : w (∑ i, algebraMap K F (α i) *
          algebraMap F₁ F (f i / f i₀ - algebraMap K₁ F₁ (c i))) < 1 := by
        refine valuation_finset_sum_lt w _ _ zero_lt_one fun i _ => ?_
        rw [map_mul, hw_K (α i) (hα_ne i), one_mul, hw_pow]
        exact pow_lt_one₀ zero_le (hc i) hd.ne'
      have hw_div_eq : w ((∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i)) /
          algebraMap F₁ F (f i₀)) = 1 := by
        rw [hdiv_eq, valuation_map_add_eq_left w (by rw [hw_first]; exact hw_second), hw_first]
      rw [map_div₀] at hw_div_eq
      have heq := div_eq_one_iff_eq hfi₀_val |>.mp hw_div_eq
      exact le_of_eq heq.symm

lemma gauss_valuation_exists_unique {K₁ : Type*} [Field K₁] {K : Type*} [Field K]
    {F₁ : Type*} [Field F₁] {F : Type*} [Field F]
    [Algebra K₁ K] [Algebra K₁ F₁] [Algebra K₁ F] [Algebra K F] [Algebra F₁ F]
    [IsScalarTower K₁ K F] [IsScalarTower K₁ F₁ F]
    (hld : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → F₁),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i) = 0 → ∀ i, f i = 0)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₁ F)) = ⊤)
    (hres : ∀ (p₁ : Place K₁ F₁) (x : F₁), p₁.val x ≤ 1 → ∃ c : K₁, p₁.val (x - algebraMap K₁ F₁ c) < 1) :
    ∃ p_ext : Place K₁ F₁ → Place K F,
      Function.Injective p_ext ∧
      (∀ p₁ f, (p_ext p₁).val (algebraMap F₁ F f) = p₁.val f) ∧
      (∀ p₁ m (α : Fin m → K) (f : Fin m → F₁), LinearIndependent K₁ α →
        (p_ext p₁).val (∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i)) =
          Finset.univ.sup (fun i => p₁.val (f i))) ∧
      (∀ q : Place K F,
        (∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1) ∨
        ∃ p₁ : Place K₁ F₁, q = p_ext p₁) := by
  classical
  let Rsub : Submodule K F := Submodule.span K (Set.range (algebraMap F₁ F))
  have hR_mul : ∀ {x y : F}, x ∈ Rsub → y ∈ Rsub → x * y ∈ Rsub := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun a _ => a * y ∈ Rsub) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, rfl⟩
      refine Submodule.span_induction (p := fun b _ => algebraMap F₁ F f * b ∈ Rsub) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨g, rfl⟩
        rw [← map_mul]
        exact Submodule.subset_span ⟨f * g, rfl⟩
      · rw [mul_zero]; exact Rsub.zero_mem
      · intro a b _ _ ha hb; rw [mul_add]; exact Rsub.add_mem ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Rsub.smul_mem c ha
    · rw [zero_mul]; exact Rsub.zero_mem
    · intro a b _ _ ha hb; rw [add_mul]; exact Rsub.add_mem ha hb
    · intro c a _ ha; rw [smul_mul_assoc]; exact Rsub.smul_mem c ha
  let R : Subalgebra K F :=
    { carrier := (Rsub : Set F)
      one_mem' := Submodule.subset_span ⟨1, map_one _⟩
      mul_mem' := fun hx hy => hR_mul hx hy
      zero_mem' := Rsub.zero_mem
      add_mem' := fun hx hy => Rsub.add_mem hx hy
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Rsub.smul_mem c (Submodule.subset_span ⟨1, map_one _⟩) }
  have hR_frac : IsFractionRing R F := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero hx (Subtype.ext h)
    · intro z
      let Q : IntermediateField K F :=
        { carrier := {w : F | ∃ a c : R, c ≠ 0 ∧ w = (a : F) / (c : F)}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
            refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            have hc₁' : (c₁ : F) ≠ 0 := fun h => hc₁ (Subtype.ext h)
            have hc₂' : (c₂ : F) ≠ 0 := fun h => hc₂ (Subtype.ext h)
            rw [hw₁, hw₂]; push_cast; field_simp
          mul_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
            refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            rw [hw₁, hw₂]; push_cast; ring
          inv_mem' := fun {w} ⟨a, c, hc, hw⟩ => by
            by_cases ha : a = 0
            · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hw, ha]; simp
            · refine ⟨c, a, ha, ?_⟩; rw [hw, inv_div]
          algebraMap_mem' := fun r => ⟨algebraMap K R r, 1, one_ne_zero, by simp⟩ }
      have hQtop : Q = ⊤ := by
        rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
        rintro _ ⟨f, rfl⟩
        exact ⟨⟨algebraMap F₁ F f, Submodule.subset_span ⟨f, rfl⟩⟩, 1, one_ne_zero, by simp⟩
      have hzQ : z ∈ Q := by rw [hQtop]; trivial
      obtain ⟨a, c, hc, hzac⟩ := hzQ
      refine ⟨⟨a, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, ?_⟩
      change z * (c : F) = (a : F)
      have hc' : (c : F) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [hzac, div_mul_cancel₀ _ hc']
    · intro x y h
      exact ⟨1, by simpa using Subtype.ext h⟩
  let β := Module.Basis.ofVectorSpace K₁ K
  have hβ_repr : ∀ c : K, c = (β.repr c).sum (fun i r => r • β i) := fun c => by
    have h := (β.linearCombination_repr c).symm
    rwa [Finsupp.linearCombination_apply] at h
  have hcoord_ex : ∀ z : R, ∃ g : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁,
      (z : F) = g.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) := by
    rintro ⟨z, hz⟩
    refine Submodule.span_induction (p := fun a _ =>
      ∃ g : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁,
        a = g.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, rfl⟩
      refine ⟨(β.repr 1).mapRange (fun c => algebraMap K₁ F₁ c * f) (by simp), ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp)]
      have h1 : (1 : K) = (β.repr 1).sum (fun i c => c • β i) := hβ_repr 1
      calc algebraMap F₁ F f = algebraMap K F 1 * algebraMap F₁ F f := by simp
        _ = algebraMap K F ((β.repr 1).sum (fun i c => c • β i)) * algebraMap F₁ F f := by rw [← h1]
        _ = (β.repr 1).sum (fun i c => algebraMap K F (β i) * algebraMap F₁ F (algebraMap K₁ F₁ c * f)) := by
          rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, map_mul (algebraMap K F), map_mul (algebraMap F₁ F),
            ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
          ring
    · exact ⟨0, by simp⟩
    · intro a b _ _ ⟨ga, hga⟩ ⟨gb, hgb⟩
      refine ⟨ga + gb, ?_⟩
      rw [hga, hgb, Finsupp.sum_add_index']
      · intro _; simp
      · intro _ _ _; rw [map_add, mul_add]
    · intro c a _ ⟨ga, hga⟩
      have hc_eq : c = (β.repr c).sum (fun i r => r • β i) := hβ_repr c
      have hmul_ex : ∀ (i j : Module.Basis.ofVectorSpaceIndex K₁ K) (f : F₁),
          ∃ g : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁,
            algebraMap K F (β i * β j) * algebraMap F₁ F f =
              g.sum (fun k h => algebraMap K F (β k) * algebraMap F₁ F h) := by
        intro i j f
        refine ⟨(β.repr (β i * β j)).mapRange (fun r => algebraMap K₁ F₁ r * f) (by simp), ?_⟩
        rw [Finsupp.sum_mapRange_index (by simp)]
        have hij := hβ_repr (β i * β j)
        calc algebraMap K F (β i * β j) * algebraMap F₁ F f
            = algebraMap K F ((β.repr (β i * β j)).sum fun k r => r • β k) * algebraMap F₁ F f := by
              rw [← hij]
          _ = (β.repr (β i * β j)).sum fun k r =>
              algebraMap K F (β k) * algebraMap F₁ F (algebraMap K₁ F₁ r * f) := by
            rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Algebra.smul_def, map_mul (algebraMap K F), map_mul (algebraMap F₁ F),
              ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
            ring
      have hsum_step : ∀ (s : Finset (Module.Basis.ofVectorSpaceIndex K₁ K))
          (h : Module.Basis.ofVectorSpaceIndex K₁ K → F),
          (∀ j ∈ s, ∃ g : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁,
            h j = g.sum (fun k f => algebraMap K F (β k) * algebraMap F₁ F f)) →
          ∃ g : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁,
            ∑ j ∈ s, h j = g.sum (fun k f => algebraMap K F (β k) * algebraMap F₁ F f) := by
        intro s h hh
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert a s ha ih =>
          obtain ⟨g1, hg1⟩ := hh a (Finset.mem_insert_self a s)
          obtain ⟨g2, hg2⟩ := ih fun j hj => hh j (Finset.mem_insert_of_mem hj)
          refine ⟨g1 + g2, ?_⟩
          rw [Finset.sum_insert ha, hg1, hg2, Finsupp.sum_add_index']
          · intro _; simp
          · intro _ _ _; rw [map_add, mul_add]
      rw [Algebra.smul_def, hga, Finsupp.sum, Finset.mul_sum]
      refine hsum_step _ _ fun j _ => ?_
      rw [hc_eq, Finsupp.sum, map_sum, Finset.sum_mul]
      refine hsum_step _ _ fun i _ => ?_
      obtain ⟨gij, hgij⟩ := hmul_ex i j (algebraMap K₁ F₁ (β.repr c i) * ga j)
      refine ⟨gij, ?_⟩
      rw [← hgij, Algebra.smul_def, map_mul, map_mul, map_mul,
        ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
      ring
  have hcoord_uniq : ∀ (g₁ g₂ : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁),
      g₁.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) =
        g₂.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) →
      g₁ = g₂ := by
    intro g₁ g₂ heq
    set g := g₁ - g₂
    have hsum0 : g.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) = 0 := by
      have : (g₁ - g₂).sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) =
          g₁.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) -
          g₂.sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) := by
        rw [sub_eq_add_neg, Finsupp.sum_add_index']
        · rw [sub_eq_add_neg]
          congr 1
          rw [Finsupp.sum_neg_index (by simp)]
          simp [Finsupp.sum]
        · intro _; simp
        · intro _ _ _; rw [map_add, mul_add]
      change (g₁ - g₂).sum (fun i f => algebraMap K F (β i) * algebraMap F₁ F f) = 0
      rw [this, heq, sub_self]
    let s := g.support
    let eS := s.equivFin
    have hli_s : LinearIndependent K₁ (fun k : Fin s.card => β (eS.symm k).1) :=
      β.linearIndependent.comp (fun k => (eS.symm k).1)
        (Subtype.val_injective.comp eS.symm.injective)
    have hsum_fin : ∑ k : Fin s.card,
        algebraMap K F (β (eS.symm k).1) * algebraMap F₁ F (g (eS.symm k).1) = 0 := by
      rw [← hsum0, Finsupp.sum, ← Finset.sum_coe_sort s]
      exact Fintype.sum_equiv eS.symm _ _ fun _ => rfl
    have h0 := hld s.card (fun k => β (eS.symm k).1) (fun k => g (eS.symm k).1) hli_s hsum_fin
    ext i
    by_cases hi : i ∈ s
    · have := h0 (eS ⟨i, hi⟩)
      simp only [Equiv.symm_apply_apply] at this
      exact sub_eq_zero.mp this
    · have : g i = 0 := Finsupp.notMem_support_iff.mp hi
      exact sub_eq_zero.mp this
  choose gR hgR using hcoord_ex
  have hgR_add : ∀ a b : R, gR (a + b) = gR a + gR b := by
    intro a b
    refine hcoord_uniq _ _ ?_
    rw [← hgR (a + b), Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, mul_add]),
      ← hgR a, ← hgR b]
    rfl
  have hgR_zero : gR 0 = 0 := hcoord_uniq _ _ (by rw [← hgR 0]; simp)
  have hgR_mul : ∀ (a b : R) (k : Module.Basis.ofVectorSpaceIndex K₁ K),
      gR (a * b) k = ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
        algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j) := by
    intro a b
    let S_supp : Finset (Module.Basis.ofVectorSpaceIndex K₁ K) :=
      (gR a).support.biUnion fun i => (gR b).support.biUnion fun j => (β.repr (β i * β j)).support
    let g_mul : Module.Basis.ofVectorSpaceIndex K₁ K →₀ F₁ :=
      Finsupp.ofSupportFinite
        (fun k => ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
          algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j))
        (S_supp.finite_toSet.subset fun k hk => by
          by_contra hnot
          apply Function.mem_support.mp hk
          refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
          have hnotk : k ∉ (β.repr (β i * β j)).support := fun h =>
            hnot (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, hj, h⟩⟩)
          rw [Finsupp.notMem_support_iff.mp hnotk, map_zero, zero_mul])
    have heq : gR (a * b) = g_mul := by
      refine hcoord_uniq _ _ ?_
      rw [← hgR (a * b)]
      change (a : F) * (b : F) = _
      rw [hgR a, hgR b, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hterm : ∀ i ∈ (gR a).support, ∀ j ∈ (gR b).support,
          algebraMap K F (β i) * algebraMap F₁ F (gR a i) *
            (algebraMap K F (β j) * algebraMap F₁ F (gR b j)) =
          ∑ k ∈ S_supp, algebraMap K F (β k) *
            algebraMap F₁ F (algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j)) := by
        intro i hi j hj
        have hsub : (β.repr (β i * β j)).support ⊆ S_supp := fun k hk =>
          Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, hj, hk⟩⟩
        have h1 : β i * β j = ∑ k ∈ S_supp, (β.repr (β i * β j) k) • β k := by
          rw [← Finset.sum_subset hsub (fun k _ hk => by
            rw [Finsupp.notMem_support_iff.mp hk, zero_smul])]
          exact hβ_repr (β i * β j)
        calc algebraMap K F (β i) * algebraMap F₁ F (gR a i) *
              (algebraMap K F (β j) * algebraMap F₁ F (gR b j))
            = algebraMap K F (β i * β j) * algebraMap F₁ F (gR a i * gR b j) := by
              rw [map_mul (algebraMap K F), map_mul (algebraMap F₁ F)]; ring
          _ = algebraMap K F (∑ k ∈ S_supp, (β.repr (β i * β j) k) • β k) *
              algebraMap F₁ F (gR a i * gR b j) := by rw [← h1]
          _ = ∑ k ∈ S_supp, algebraMap K F (β k) *
              algebraMap F₁ F (algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j)) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Algebra.smul_def, map_mul (algebraMap K F), map_mul (algebraMap F₁ F),
              map_mul (algebraMap F₁ F), map_mul (algebraMap F₁ F),
              ← IsScalarTower.algebraMap_apply K₁ K F,
              IsScalarTower.algebraMap_apply K₁ F₁ F]
            ring
      have hsum_eq : ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
          algebraMap K F (β i) * algebraMap F₁ F (gR a i) *
            (algebraMap K F (β j) * algebraMap F₁ F (gR b j)) =
          ∑ k ∈ S_supp, algebraMap K F (β k) * algebraMap F₁ F (g_mul k) := by
        calc _ = ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support, ∑ k ∈ S_supp,
              algebraMap K F (β k) *
                algebraMap F₁ F (algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j)) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
          _ = ∑ i ∈ (gR a).support, ∑ k ∈ S_supp, ∑ j ∈ (gR b).support,
              algebraMap K F (β k) *
                algebraMap F₁ F (algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k ∈ S_supp, ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
              algebraMap K F (β k) *
                algebraMap F₁ F (algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j)) :=
            Finset.sum_comm
          _ = ∑ k ∈ S_supp, algebraMap K F (β k) * algebraMap F₁ F (g_mul k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [g_mul, Finsupp.ofSupportFinite_coe, map_sum, Finset.mul_sum]
      rw [hsum_eq, Finsupp.sum]
      symm
      refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
      · by_contra hnot
        apply Finsupp.mem_support_iff.mp hk
        change ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
          algebraMap K₁ F₁ (β.repr (β i * β j) k) * (gR a i * gR b j) = 0
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        have hnotk : k ∉ (β.repr (β i * β j)).support := fun h =>
          hnot (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, hj, h⟩⟩)
        rw [Finsupp.notMem_support_iff.mp hnotk, map_zero, zero_mul]
      · rw [Finsupp.notMem_support_iff.mp hk, map_zero, mul_zero]
    intro k
    rw [heq]
    rfl
  have hex_ext : ∀ p₁ : Place K₁ F₁, ∃ p : Place K F,
      ∀ f : F₁, p.val (algebraMap F₁ F f) = p₁.val f := by
    intro p₁
    let vR_fun : R → ValueGroup := fun z => (gR z).support.sup (fun i => p₁.val (gR z i))
    have hvR_le : ∀ (z : R) (i : Module.Basis.ofVectorSpaceIndex K₁ K), p₁.val (gR z i) ≤ vR_fun z := by
      intro z i
      by_cases hi : i ∈ (gR z).support
      · exact Finset.le_sup (f := fun j => p₁.val (gR z j)) hi
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]; exact zero_le
    have hvR_const : ∀ (c : K) (f : F₁),
        vR_fun ⟨algebraMap K F c * algebraMap F₁ F f,
          R.mul_mem (R.algebraMap_mem c) (Submodule.subset_span ⟨f, rfl⟩)⟩ =
          if c = 0 then 0 else p₁.val f := by
      intro c f
      let z : R := ⟨algebraMap K F c * algebraMap F₁ F f,
        R.mul_mem (R.algebraMap_mem c) (Submodule.subset_span ⟨f, rfl⟩)⟩
      have hgz : gR z = (β.repr c).mapRange (fun r => algebraMap K₁ F₁ r * f) (by simp) := by
        refine hcoord_uniq _ _ ?_
        rw [← hgR z, Finsupp.sum_mapRange_index (by simp)]
        have hc_eq := hβ_repr c
        change algebraMap K F c * algebraMap F₁ F f = _
        conv_lhs => rw [hc_eq]
        rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul (algebraMap K F), map_mul (algebraMap F₁ F),
          ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
        ring
      by_cases hc0 : c = 0
      · subst hc0
        have hz0 : z = 0 := Subtype.ext (by simp [z])
        change vR_fun z = if (0 : K) = 0 then 0 else p₁.val f
        rw [if_pos rfl]
        dsimp only [vR_fun]
        rw [hz0, hgR_zero]
        simp
      · rw [if_neg hc0]
        apply le_antisymm
        · rw [show vR_fun z = (gR z).support.sup (fun i => p₁.val (gR z i)) from rfl,
            Finset.sup_le_iff]
          intro i _
          rw [hgz, Finsupp.mapRange_apply, map_mul p₁.val]
          by_cases hr0 : β.repr c i = 0
          · simp [hr0]
          · rw [p₁.property.2 _ hr0, one_mul]
        · have hne_supp : (β.repr c).support.Nonempty :=
            Finsupp.support_nonempty_iff.mpr (fun h => hc0 (β.repr.injective (h.trans (map_zero _).symm)))
          obtain ⟨i, hi⟩ := hne_supp
          have hr0 : β.repr c i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hval : p₁.val (gR z i) = p₁.val f := by
            rw [hgz, Finsupp.mapRange_apply, map_mul p₁.val, p₁.property.2 _ hr0, one_mul]
          rw [← hval]
          exact hvR_le z i
    have hvR_mul : ∀ a b : R, vR_fun (a * b) = vR_fun a * vR_fun b := by
      intro a b
      apply le_antisymm
      · rw [show vR_fun (a * b) = (gR (a * b)).support.sup (fun k => p₁.val (gR (a * b) k)) from rfl,
          Finset.sup_le_iff]
        intro k _
        rw [hgR_mul a b k]
        refine (valuation_finset_sum_le p₁.val _ _).trans ?_
        rw [Finset.sup_le_iff]
        intro i _
        refine (valuation_finset_sum_le p₁.val _ _).trans ?_
        rw [Finset.sup_le_iff]
        intro j _
        rw [map_mul p₁.val, map_mul p₁.val]
        have hc_le : p₁.val (algebraMap K₁ F₁ (β.repr (β i * β j) k)) ≤ 1 := by
          by_cases h0 : β.repr (β i * β j) k = 0
          · simp [h0]
          · rw [p₁.property.2 _ h0]
        calc p₁.val (algebraMap K₁ F₁ (β.repr (β i * β j) k)) * (p₁.val (gR a i) * p₁.val (gR b j))
            ≤ 1 * (vR_fun a * vR_fun b) :=
              mul_le_mul' hc_le (mul_le_mul' (hvR_le a i) (hvR_le b j))
          _ = vR_fun a * vR_fun b := one_mul _
      · by_cases ha0 : vR_fun a = 0
        · rw [ha0, zero_mul]; exact zero_le
        · by_cases hb0 : vR_fun b = 0
          · rw [hb0, mul_zero]; exact zero_le
          · have ha_ne : (gR a).support.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              exact ha0 (by simp [vR_fun, h])
            have hb_ne : (gR b).support.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              exact hb0 (by simp [vR_fun, h])
            obtain ⟨i₀, hi₀_mem, hi₀⟩ := Finset.exists_mem_eq_sup (gR a).support ha_ne
              (fun i => p₁.val (gR a i))
            obtain ⟨j₀, hj₀_mem, hj₀⟩ := Finset.exists_mem_eq_sup (gR b).support hb_ne
              (fun j => p₁.val (gR b j))
            set u : F₁ := gR a i₀
            set v : F₁ := gR b j₀
            have hu0 : u ≠ 0 := Finsupp.mem_support_iff.mp hi₀_mem
            have hv0 : v ≠ 0 := Finsupp.mem_support_iff.mp hj₀_mem
            have hvu_eq : vR_fun a = p₁.val u := hi₀
            have hvv_eq : vR_fun b = p₁.val v := hj₀
            have hfa_le : ∀ i ∈ (gR a).support, p₁.val (gR a i / u) ≤ 1 := fun i _ => by
              rw [map_div₀]
              exact div_le_one_of_le₀ (hvu_eq ▸ hvR_le a i) zero_le
            have hfb_le : ∀ j ∈ (gR b).support, p₁.val (gR b j / v) ≤ 1 := fun j _ => by
              rw [map_div₀]
              exact div_le_one_of_le₀ (hvv_eq ▸ hvR_le b j) zero_le
            have hex_ca : ∀ i, ∃ c : K₁, i ∈ (gR a).support → p₁.val (gR a i / u - algebraMap K₁ F₁ c) < 1 :=
              fun i => if hi : i ∈ (gR a).support then
                let ⟨c, hc⟩ := hres p₁ (gR a i / u) (hfa_le i hi); ⟨c, fun _ => hc⟩
              else ⟨0, fun h => (hi h).elim⟩
            have hex_cb : ∀ j, ∃ d : K₁, j ∈ (gR b).support → p₁.val (gR b j / v - algebraMap K₁ F₁ d) < 1 :=
              fun j => if hj : j ∈ (gR b).support then
                let ⟨d, hd⟩ := hres p₁ (gR b j / v) (hfb_le j hj); ⟨d, fun _ => hd⟩
              else ⟨0, fun h => (hj h).elim⟩
            choose ca hca using hex_ca
            choose cb hcb using hex_cb
            have hcai₀ : ca i₀ = 1 := by
              have h1 := hca i₀ hi₀_mem
              rw [div_self hu0] at h1
              by_contra hne1
              have hsub : (1 : K₁) - ca i₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
              have h1' : (1 : F₁) - algebraMap K₁ F₁ (ca i₀) = algebraMap K₁ F₁ (1 - ca i₀) := by simp
              rw [h1', p₁.property.2 _ hsub] at h1
              exact lt_irrefl 1 h1
            have hcbj₀ : cb j₀ = 1 := by
              have h1 := hcb j₀ hj₀_mem
              rw [div_self hv0] at h1
              by_contra hne1
              have hsub : (1 : K₁) - cb j₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
              have h1' : (1 : F₁) - algebraMap K₁ F₁ (cb j₀) = algebraMap K₁ F₁ (1 - cb j₀) := by simp
              rw [h1', p₁.property.2 _ hsub] at h1
              exact lt_irrefl 1 h1
            let α_a : K := ∑ i ∈ (gR a).support, ca i • β i
            let α_b : K := ∑ j ∈ (gR b).support, cb j • β j
            have hαa_ne : α_a ≠ 0 := by
              intro h0
              have hrep := congrArg (fun x => β.repr x i₀) h0
              simp only [α_a, map_zero, map_sum, map_smul, Finsupp.coe_finsetSum,
                Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                Module.Basis.repr_self] at hrep
              rw [Finset.sum_eq_single i₀] at hrep
              · simp [hcai₀] at hrep
              · intro i _ hne; simp [hne]
              · intro h; exact (h hi₀_mem).elim
            have hαb_ne : α_b ≠ 0 := by
              intro h0
              have hrep := congrArg (fun x => β.repr x j₀) h0
              simp only [α_b, map_zero, map_sum, map_smul, Finsupp.coe_finsetSum,
                Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                Module.Basis.repr_self] at hrep
              rw [Finset.sum_eq_single j₀] at hrep
              · simp [hcbj₀] at hrep
              · intro j _ hne; simp [hne]
              · intro h; exact (h hj₀_mem).elim
            have hprod_ne : α_a * α_b ≠ 0 := mul_ne_zero hαa_ne hαb_ne
            obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr
              (fun h => hprod_ne (β.repr.injective (h.trans (map_zero _).symm)))
            have hk₀_ne : β.repr (α_a * α_b) k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
            have hcoeff_prod : β.repr (α_a * α_b) k₀ =
                ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
                  β.repr (β i * β j) k₀ * (ca i * cb j) := by
              have hmul_ab : α_a * α_b =
                  ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support, (ca i * cb j) • (β i * β j) := by
                dsimp only [α_a, α_b]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul (algebraMap K₁ K)]
                ring
              rw [hmul_ab, map_sum]
              simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_sum, map_smul,
                Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
            have hsplit_k₀ : gR (a * b) k₀ / (u * v) =
                algebraMap K₁ F₁ (β.repr (α_a * α_b) k₀) +
                ∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
                  algebraMap K₁ F₁ (β.repr (β i * β j) k₀) *
                    ((gR a i / u - algebraMap K₁ F₁ (ca i)) * (gR b j / v) +
                     algebraMap K₁ F₁ (ca i) * (gR b j / v - algebraMap K₁ F₁ (cb j))) := by
              rw [hgR_mul a b k₀, hcoeff_prod, map_sum, Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul (algebraMap K₁ F₁), map_mul (algebraMap K₁ F₁)]
              have : (gR a i * gR b j) / (u * v) = (gR a i / u) * (gR b j / v) := by
                field_simp
              rw [mul_div_assoc, this]
              ring
            have hfirst : p₁.val (algebraMap K₁ F₁ (β.repr (α_a * α_b) k₀)) = 1 :=
              p₁.property.2 _ hk₀_ne
            have hsecond : p₁.val (∑ i ∈ (gR a).support, ∑ j ∈ (gR b).support,
                algebraMap K₁ F₁ (β.repr (β i * β j) k₀) *
                  ((gR a i / u - algebraMap K₁ F₁ (ca i)) * (gR b j / v) +
                   algebraMap K₁ F₁ (ca i) * (gR b j / v - algebraMap K₁ F₁ (cb j)))) < 1 := by
              refine valuation_finset_sum_lt p₁.val _ _ zero_lt_one fun i hi => ?_
              refine valuation_finset_sum_lt p₁.val _ _ zero_lt_one fun j hj => ?_
              rw [map_mul p₁.val]
              have hc1 : p₁.val (algebraMap K₁ F₁ (β.repr (β i * β j) k₀)) ≤ 1 := by
                by_cases h0 : β.repr (β i * β j) k₀ = 0
                · simp [h0]
                · rw [p₁.property.2 _ h0]
              have hterm1 : p₁.val ((gR a i / u - algebraMap K₁ F₁ (ca i)) * (gR b j / v)) < 1 := by
                rw [map_mul p₁.val]
                exact lt_of_le_of_lt (mul_le_mul' le_rfl (hfb_le j hj)) (by simpa using hca i hi)
              have hterm2 : p₁.val (algebraMap K₁ F₁ (ca i) * (gR b j / v - algebraMap K₁ F₁ (cb j))) < 1 := by
                rw [map_mul p₁.val]
                have hca_le : p₁.val (algebraMap K₁ F₁ (ca i)) ≤ 1 := by
                  by_cases h0 : ca i = 0
                  · simp [h0]
                  · rw [p₁.property.2 _ h0]
                exact lt_of_le_of_lt (mul_le_mul' hca_le le_rfl) (by simpa using hcb j hj)
              have hadd_lt : p₁.val ((gR a i / u - algebraMap K₁ F₁ (ca i)) * (gR b j / v) +
                  algebraMap K₁ F₁ (ca i) * (gR b j / v - algebraMap K₁ F₁ (cb j))) < 1 :=
                (p₁.val.map_add _ _).trans_lt (max_lt hterm1 hterm2)
              exact lt_of_le_of_lt (mul_le_mul' hc1 le_rfl) (by simpa using hadd_lt)
            have hk₀_val : p₁.val (gR (a * b) k₀ / (u * v)) = 1 := by
              rw [hsplit_k₀, valuation_map_add_eq_left p₁.val (by rw [hfirst]; exact hsecond), hfirst]
            rw [map_div₀] at hk₀_val
            have huv_val0 : p₁.val (u * v) ≠ 0 :=
              (Valuation.ne_zero_iff p₁.val).mpr (mul_ne_zero hu0 hv0)
            have hmul_eq : p₁.val (gR (a * b) k₀) = p₁.val u * p₁.val v := by
              rw [← map_mul p₁.val]
              exact (div_eq_one_iff_eq huv_val0).mp hk₀_val
            rw [hvu_eq, hvv_eq, ← hmul_eq]
            exact hvR_le (a * b) k₀
    let vR : Valuation R ValueGroup :=
      { toFun := vR_fun
        map_zero' := by simp [vR_fun, hgR_zero]
        map_one' := by
          have h := hvR_const 1 1
          have heq : (⟨algebraMap K F 1 * algebraMap F₁ F 1,
              R.mul_mem (R.algebraMap_mem 1) (Submodule.subset_span ⟨1, rfl⟩)⟩ : R) = 1 :=
            Subtype.ext (by simp)
          rw [heq, if_neg one_ne_zero, map_one] at h
          exact h
        map_mul' := hvR_mul
        map_add_le_max' := fun a b => by
          show (gR (a + b)).support.sup (fun i => p₁.val (gR (a + b) i)) ≤ max (vR_fun a) (vR_fun b)
          rw [Finset.sup_le_iff]
          intro i _
          rw [hgR_add, Finsupp.add_apply]
          exact (p₁.val.map_add _ _).trans (max_le_max (hvR_le a i) (hvR_le b i)) }
    have hS : nonZeroDivisors R ≤ vR.supp.primeCompl := by
      intro z hz
      show z ∉ vR.supp
      rw [Valuation.mem_supp_iff]
      intro h0
      have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
      have hgz0 : gR z ≠ 0 := by
        intro hg0
        apply hz0
        apply Subtype.ext
        rw [hgR z, hg0]
        simp
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hgz0
      have hpos : 0 < p₁.val (gR z i) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff p₁.val).mpr (Finsupp.mem_support_iff.mp hi))
      have hle : p₁.val (gR z i) ≤ 0 := h0 ▸ hvR_le z i
      exact not_lt.mpr hle hpos
    let vF : Valuation F ValueGroup := vR.extendToLocalization hS F
    have hvF_F₁ : ∀ f : F₁, vF (algebraMap F₁ F f) = p₁.val f := by
      intro f
      let rf : R := ⟨algebraMap K F 1 * algebraMap F₁ F f,
        R.mul_mem (R.algebraMap_mem 1) (Submodule.subset_span ⟨f, rfl⟩)⟩
      have hrf : algebraMap R F rf = algebraMap F₁ F f := by
        change algebraMap K F 1 * algebraMap F₁ F f = algebraMap F₁ F f
        simp
      rw [← hrf, Valuation.extendToLocalization_apply_map_apply]
      change vR_fun rf = p₁.val f
      rw [hvR_const 1 f, if_neg one_ne_zero]
    have hvF_K : ∀ c : K, c ≠ 0 → vF (algebraMap K F c) = 1 := by
      intro c hc
      let rc : R := ⟨algebraMap K F c * algebraMap F₁ F 1,
        R.mul_mem (R.algebraMap_mem c) (Submodule.subset_span ⟨1, rfl⟩)⟩
      have hrc : algebraMap R F rc = algebraMap K F c := by
        change algebraMap K F c * algebraMap F₁ F 1 = algebraMap K F c
        simp
      rw [← hrc, Valuation.extendToLocalization_apply_map_apply]
      change vR_fun rc = 1
      rw [hvR_const c 1, if_neg hc, map_one]
    have hvF_surj : Function.Surjective vF := by
      intro g
      obtain ⟨f, hf⟩ := p₁.property.1 g
      exact ⟨algebraMap F₁ F f, (hvF_F₁ f).trans hf⟩
    exact ⟨⟨vF, hvF_surj, hvF_K⟩, hvF_F₁⟩
  choose p_ext hp_ext using hex_ext
  have hp_gauss : ∀ p₁ m (α : Fin m → K) (f : Fin m → F₁), LinearIndependent K₁ α →
      (p_ext p₁).val (∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i)) =
        Finset.univ.sup (fun i => p₁.val (f i)) := by
    intro p₁ m α f hα
    have h := val_sum_eq_sup_of_residue p₁ (hres p₁) (p_ext p₁).val (p_ext p₁).property.2
      1 one_pos (fun x => by rw [pow_one, hp_ext p₁ x]) m α f hα
    simpa [hp_ext p₁] using h
  have hp_inj : Function.Injective p_ext := by
    intro p₁ p₂ h
    apply place_ext
    intro f
    rw [← hp_ext p₁ f, ← hp_ext p₂ f, h]
  refine ⟨p_ext, hp_inj, hp_ext, hp_gauss, fun q => ?_⟩
  by_cases htriv : ∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1
  · exact Or.inl htriv
  · right
    push Not at htriv
    obtain ⟨f₀, hf₀_ne, hf₀_v⟩ := htriv
    let v₁ : Valuation F₁ ValueGroup := q.val.comap (algebraMap F₁ F)
    have hv₁_K₁ : ∀ c : K₁, c ≠ 0 → v₁ (algebraMap K₁ F₁ c) = 1 := by
      intro c hc
      change q.val (algebraMap F₁ F (algebraMap K₁ F₁ c)) = 1
      rw [← IsScalarTower.algebraMap_apply K₁ F₁ F, IsScalarTower.algebraMap_apply K₁ K F]
      exact q.property.2 _ (by simpa using hc)
    obtain ⟨p₁, d, hd_pos, hq_pow, -⟩ := normalize_valuation_to_place v₁ hv₁_K₁ ⟨f₀, hf₀_ne, hf₀_v⟩
    have hq_gauss_R : ∀ z : R, q.val (z : F) = ((p_ext p₁).val (z : F)) ^ d := by
      intro z
      let s := (gR z).support
      let eS := s.equivFin
      have hli_s : LinearIndependent K₁ (fun k : Fin s.card => β (eS.symm k).1) :=
        β.linearIndependent.comp (fun k => (eS.symm k).1)
          (Subtype.val_injective.comp eS.symm.injective)
      have hz_sum : (z : F) = ∑ k : Fin s.card,
          algebraMap K F (β (eS.symm k).1) * algebraMap F₁ F (gR z (eS.symm k).1) := by
        rw [hgR z, Finsupp.sum, ← Finset.sum_coe_sort s]
        exact (Fintype.sum_equiv eS.symm _ _ fun _ => rfl).symm
      rw [hz_sum]
      have hq_pow' : ∀ f : F₁, q.val (algebraMap F₁ F f) = (p₁.val f) ^ d := hq_pow
      have hq_val := val_sum_eq_sup_of_residue p₁ (hres p₁) q.val q.property.2
        d hd_pos hq_pow' s.card (fun k => β (eS.symm k).1) (fun k => gR z (eS.symm k).1) hli_s
      have hp_val := hp_gauss p₁ s.card (fun k => β (eS.symm k).1) (fun k => gR z (eS.symm k).1) hli_s
      rw [hq_val, hp_val]
      simp_rw [hq_pow']
      by_cases hne : (Finset.univ : Finset (Fin s.card)).Nonempty
      · obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (fun k => p₁.val (gR z (eS.symm k).1))
        rw [hk₀]
        apply le_antisymm
        · rw [Finset.sup_le_iff]
          intro k _
          have hle : p₁.val (gR z (eS.symm k).1) ≤ p₁.val (gR z (eS.symm k₀).1) :=
            hk₀ ▸ Finset.le_sup (f := fun j => p₁.val (gR z (eS.symm j).1)) (Finset.mem_univ k)
          exact pow_le_pow_left' hle d
        · exact Finset.le_sup (f := fun k => (p₁.val (gR z (eS.symm k).1)) ^ d) (Finset.mem_univ k₀)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        simp [zero_pow hd_pos.ne']
    have hq_pow_F : ∀ x : F, q.val x = ((p_ext p₁).val x) ^ d := by
      intro x
      obtain ⟨⟨a, ⟨c, hc⟩⟩, hxc⟩ := IsLocalization.surj (nonZeroDivisors R) x
      have hc0 : (c : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero hc (Subtype.ext h)
      have hx_eq : x = (a : F) / (c : F) := eq_div_of_mul_eq hc0 hxc
      rw [hx_eq, map_div₀, map_div₀, div_pow, hq_gauss_R a, hq_gauss_R c]
    have hd_eq_one : d = 1 := by
      obtain ⟨x, hx⟩ := q.property.1 (WithZero.exp (1 : ℤ))
      have hx_ne : (p_ext p₁).val x ≠ 0 := by
        intro h0
        have := hq_pow_F x
        rw [h0, zero_pow hd_pos.ne', hx] at this
        exact WithZero.coe_ne_zero this
      have h1 := hq_pow_F x
      rw [hx, ← WithZero.exp_log hx_ne, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at h1
      have hd_dvd : (d : ℤ) ∣ 1 := ⟨WithZero.log ((p_ext p₁).val x), h1⟩
      have hd_leZ : (d : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd_dvd
      omega
    refine ⟨p₁, place_ext fun x => ?_⟩
    rw [hq_pow_F x, hd_eq_one, pow_one]

lemma span_baseChange_finrank {K₁ : Type*} [Field K₁] {K : Type*} [Field K]
    {F₁ : Type*} [Field F₁] {F : Type*} [Field F]
    [Algebra K₁ K] [Algebra K₁ F₁] [Algebra K₁ F] [Algebra K F] [Algebra F₁ F]
    [IsScalarTower K₁ K F] [IsScalarTower K₁ F₁ F]
    (hld : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → F₁),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i) = 0 → ∀ i, f i = 0)
    (V₁ : Submodule K₁ F₁) :
    (Module.Finite K (Submodule.span K (algebraMap F₁ F '' (V₁ : Set F₁))) ↔ Module.Finite K₁ V₁) ∧
    (Module.Finite K₁ V₁ →
      Module.finrank K (Submodule.span K (algebraMap F₁ F '' (V₁ : Set F₁))) = Module.finrank K₁ V₁) := by
  classical
  have hli_lift : ∀ {r : ℕ} (v : Fin r → F₁),
      LinearIndependent K₁ v → LinearIndependent K (fun i => algebraMap F₁ F (v i)) := by
    intro r v hv
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let U : Submodule K₁ K := Submodule.span K₁ (Set.range c)
    have : Module.Finite K₁ U := Module.Finite.span_of_finite K₁ (Set.finite_range c)
    let βU := Module.finBasis K₁ U
    let m := Module.finrank K₁ U
    let α : Fin m → K := fun j => (βU j : K)
    have hα_li : LinearIndependent K₁ α := βU.linearIndependent.map' U.subtype U.ker_subtype
    let f : Fin m → F₁ := fun j => ∑ i : Fin r, (βU.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • v i
    have hsum0 : ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (f j) = 0 := by
      have heq : ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (f j) =
          ∑ i : Fin r, c i • algebraMap F₁ F (v i) := by
        calc ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (f j)
            = ∑ j : Fin m, ∑ i : Fin r,
                algebraMap K F ((βU.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • α j) *
                  algebraMap F₁ F (v i) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [f, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
                ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
              ring
          _ = ∑ i : Fin r, (∑ j : Fin m,
                algebraMap K F ((βU.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • α j)) *
                algebraMap F₁ F (v i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
          _ = ∑ i : Fin r, c i • algebraMap F₁ F (v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hci : ∑ j : Fin m, (βU.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • α j = c i := by
                have h := βU.sum_repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩
                have hval := congrArg Subtype.val h
                rw [AddSubmonoidClass.coe_finsetSum] at hval
                exact hval
              rw [← map_sum, hci, Algebra.smul_def]
      rw [heq]
      exact hc
    have hf0 := hld m α f hα_li hsum0
    intro i
    have hcoeff0 : ∀ j : Fin m, βU.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ j = 0 :=
      fun j => Fintype.linearIndependent_iff.mp hv _ (hf0 j) i
    have hci := βU.sum_repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval := congrArg Subtype.val hci
    simp only [hcoeff0, zero_smul, Finset.sum_const_zero, ZeroMemClass.coe_zero] at hval
    exact hval.symm
  have hfwd : Module.Finite K₁ V₁ →
      Module.Finite K (Submodule.span K (algebraMap F₁ F '' (V₁ : Set F₁))) ∧
      Module.finrank K (Submodule.span K (algebraMap F₁ F '' (V₁ : Set F₁))) = Module.finrank K₁ V₁ := by
    intro _
    let B₁ := Module.finBasis K₁ V₁
    let r := Module.finrank K₁ V₁
    let v : Fin r → F := fun i => algebraMap F₁ F (B₁ i : F₁)
    have hv_span : Submodule.span K (Set.range v) =
        Submodule.span K (algebraMap F₁ F '' (V₁ : Set F₁)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(B₁ i : F₁), (B₁ i).2, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hx_sum : x = ∑ i : Fin r, (B₁.repr ⟨x, hx⟩ i) • (B₁ i : F₁) := by
          have h := congrArg Subtype.val (B₁.sum_repr ⟨x, hx⟩)
          rw [AddSubmonoidClass.coe_finsetSum] at h
          exact h.symm
        rw [hx_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K₁ F₁ F,
          IsScalarTower.algebraMap_apply K₁ K F, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv_li : LinearIndependent K v :=
      hli_lift (fun i => (B₁ i : F₁)) (B₁.linearIndependent.map' V₁.subtype V₁.ker_subtype)
    rw [← hv_span]
    refine ⟨Module.Finite.span_of_finite K (Set.finite_range v), ?_⟩
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  refine ⟨⟨fun hfin => ?_, fun hfin => (hfwd hfin).1⟩, fun hfin => (hfwd hfin).2⟩
  let W := Submodule.span K (algebraMap F₁ F '' (V₁ : Set F₁))
  by_contra hnotfin
  have hex_li : ∀ n : ℕ, ∃ v : Fin n → V₁, LinearIndependent K₁ v := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      have hne_top : Submodule.span K₁ (Set.range v) ≠ ⊤ := by
        intro htop
        apply hnotfin
        have : Module.Finite K₁ (Submodule.span K₁ (Set.range v)) :=
          Module.Finite.span_of_finite K₁ (Set.finite_range v)
        rw [htop] at this
        exact Module.Finite.equiv Submodule.topEquiv
      have hex_new : ∃ x : V₁, x ∉ Submodule.span K₁ (Set.range v) := by
        by_contra hall
        push Not at hall
        exact hne_top (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨x, hx⟩ := hex_new
      refine ⟨Fin.cons x v, ?_⟩
      rw [linearIndependent_finCons]
      exact ⟨hv, hx⟩
  obtain ⟨v, hv⟩ := hex_li (Module.finrank K W + 1)
  have hv_F : LinearIndependent K (fun i => algebraMap F₁ F (v i : F₁)) :=
    hli_lift (fun i => (v i : F₁)) (hv.map' V₁.subtype V₁.ker_subtype)
  let vW : Fin (Module.finrank K W + 1) → W :=
    fun i => ⟨algebraMap F₁ F (v i : F₁), Submodule.subset_span ⟨(v i : F₁), (v i).2, rfl⟩⟩
  have hvW_li : LinearIndependent K vW := LinearIndependent.of_comp W.subtype hv_F
  have hcard_le := hvW_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le
  omega

lemma baseChange_separating {K₁ : Type*} [Field K₁] {K : Type*} [Field K]
    {F₁ : Type*} [Field F₁] {F : Type*} [Field F]
    [Algebra K₁ K] [Algebra K₁ F₁] [Algebra K₁ F] [Algebra K F] [Algebra F₁ F]
    [IsScalarTower K₁ K F] [IsScalarTower K₁ F₁ F]
    (hld : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → F₁),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i) = 0 → ∀ i, f i = 0)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₁ F)) = ⊤)
    {t : F₁} (ht_tr : Transcendental K₁ t)
    [FiniteDimensional K₁⟮t⟯ F₁] [Algebra.IsSeparable K₁⟮t⟯ F₁] :
    Transcendental K (algebraMap F₁ F t) ∧
    FiniteDimensional K⟮algebraMap F₁ F t⟯ F ∧
    Algebra.IsSeparable K⟮algebraMap F₁ F t⟯ F ∧
    ∀ {n : ℕ} (B₁ : Module.Basis (Fin n) K₁⟮t⟯ F₁),
      LinearIndependent K⟮algebraMap F₁ F t⟯ (fun i : Fin n => algebraMap F₁ F (B₁ i)) ∧
      Submodule.span K⟮algebraMap F₁ F t⟯ (Set.range fun i : Fin n => algebraMap F₁ F (B₁ i)) = ⊤ := by
  classical
  let tF : F := algebraMap F₁ F t
  have ht_aeval_zero : ∀ q : Polynomial K₁, Polynomial.aeval t q = 0 → q = 0 := fun q hq => by
    by_contra h0
    exact ht_tr ⟨q, h0, hq⟩
  have htF_tr : Transcendental K tF := by
    intro ⟨p, hp0, hpt⟩
    let U : Submodule K₁ K := Submodule.span K₁ (p.support.image fun k => p.coeff k : Set K)
    have : Module.Finite K₁ U := Module.Finite.span_of_finite K₁ (Finset.finite_toSet _)
    let βU := Module.finBasis K₁ U
    let m := Module.finrank K₁ U
    let α : Fin m → K := fun j => (βU j : K)
    have hα_li : LinearIndependent K₁ α := βU.linearIndependent.map' U.subtype U.ker_subtype
    let q' : Fin m → Polynomial K₁ := fun j =>
      ∑ k ∈ p.support.attach,
        Polynomial.C (βU.repr ⟨p.coeff k.1, Submodule.subset_span (Finset.mem_image_of_mem _ k.2)⟩ j) *
          Polynomial.X ^ k.1
    have hsum0 : ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (Polynomial.aeval t (q' j)) = 0 := by
      have heq : ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (Polynomial.aeval t (q' j)) =
          Polynomial.aeval tF p := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        conv_rhs => rw [← Finset.sum_attach p.support]
        calc ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (Polynomial.aeval t (q' j))
            = ∑ j : Fin m, ∑ k ∈ p.support.attach,
                algebraMap K F ((βU.repr ⟨p.coeff k.1, Submodule.subset_span (Finset.mem_image_of_mem _ k.2)⟩ j) • α j) *
                  tF ^ k.1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [q', map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul (Polynomial.aeval t), Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
                Algebra.smul_def, map_mul (algebraMap K F), map_mul (algebraMap F₁ F), map_pow,
                ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
              ring
          _ = ∑ k ∈ p.support.attach,
                algebraMap K F (∑ j : Fin m,
                  (βU.repr ⟨p.coeff k.1, Submodule.subset_span (Finset.mem_image_of_mem _ k.2)⟩ j) • α j) *
                  tF ^ k.1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [map_sum, Finset.sum_mul]
          _ = ∑ k ∈ p.support.attach, algebraMap K F (p.coeff k.1) * tF ^ k.1 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hck : ∑ j : Fin m,
                  (βU.repr ⟨p.coeff k.1, Submodule.subset_span (Finset.mem_image_of_mem _ k.2)⟩ j) • α j =
                  p.coeff k.1 := by
                have h := congrArg Subtype.val
                  (βU.sum_repr ⟨p.coeff k.1, Submodule.subset_span (Finset.mem_image_of_mem _ k.2)⟩)
                rw [AddSubmonoidClass.coe_finsetSum] at h
                exact h
              rw [hck]
      rw [heq, hpt]
    have hf0 := hld m α (fun j => Polynomial.aeval t (q' j)) hα_li hsum0
    obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr hp0
    have hq'0 : ∀ j : Fin m, q' j = 0 := fun j => ht_aeval_zero _ (hf0 j)
    have hcoeff0 : ∀ j : Fin m,
        βU.repr ⟨p.coeff k₀, Submodule.subset_span (Finset.mem_image_of_mem _ hk₀)⟩ j = 0 := by
      intro j
      have h1 := congrArg (fun r => Polynomial.coeff r k₀) (hq'0 j)
      simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at h1
      rw [Finset.sum_eq_single ⟨k₀, hk₀⟩] at h1
      · simpa using h1
      · intro k _ hne
        have : k₀ ≠ k.1 := fun h => hne (Subtype.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    have hck₀ := congrArg Subtype.val
      (βU.sum_repr ⟨p.coeff k₀, Submodule.subset_span (Finset.mem_image_of_mem _ hk₀)⟩)
    simp only [hcoeff0, zero_smul, Finset.sum_const_zero, ZeroMemClass.coe_zero] at hck₀
    exact Polynomial.mem_support_iff.mp hk₀ hck₀.symm
  let E₁ : IntermediateField K₁ F₁ := K₁⟮t⟯
  let E : IntermediateField K F := K⟮tF⟯
  have hE₁_to_E : ∀ x : E₁, algebraMap F₁ F (x : F₁) ∈ E := by
    intro x
    let Q : IntermediateField K₁ F₁ :=
      { carrier := {y : F₁ | algebraMap F₁ F y ∈ E}
        zero_mem' := by change algebraMap F₁ F 0 ∈ E; simp
        one_mem' := by change algebraMap F₁ F 1 ∈ E; simp
        add_mem' := fun {a b} ha hb => by change algebraMap F₁ F (a + b) ∈ E; rw [map_add]; exact E.add_mem ha hb
        mul_mem' := fun {a b} ha hb => by change algebraMap F₁ F (a * b) ∈ E; rw [map_mul]; exact E.mul_mem ha hb
        inv_mem' := fun {a} ha => by change algebraMap F₁ F a⁻¹ ∈ E; rw [map_inv₀]; exact E.inv_mem ha
        algebraMap_mem' := fun c => by
          change algebraMap F₁ F (algebraMap K₁ F₁ c) ∈ E
          rw [← IsScalarTower.algebraMap_apply K₁ F₁ F, IsScalarTower.algebraMap_apply K₁ K F]
          exact E.algebraMap_mem _ }
    have hle : E₁ ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.mem_adjoin_simple_self K tF
    exact hle x.2
  let fE : E₁ →+* E :=
    { toFun := fun x => ⟨algebraMap F₁ F (x : F₁), hE₁_to_E x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let _ : Algebra E₁ E := fE.toAlgebra
  have : IsScalarTower E₁ E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let tE : E := ⟨tF, IntermediateField.mem_adjoin_simple_self K tF⟩
  have haeval_E_val : ∀ q : Polynomial K, ((Polynomial.aeval tE q : E) : F) = Polynomial.aeval tF q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rfl
  have haeval_mem_E₁ : ∀ q : Polynomial K₁, Polynomial.aeval t q ∈ E₁ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact E₁.add_mem ih₁ ih₂
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      exact E₁.mul_mem (E₁.algebraMap_mem a) (pow_mem (IntermediateField.mem_adjoin_simple_self K₁ t) k)
  let P : Subalgebra K E := Algebra.adjoin K ({tE} : Set E)
  have htE_tr : Transcendental K tE := by
    intro ⟨p, hp0, hpe⟩
    apply htF_tr
    refine ⟨p, hp0, ?_⟩
    rw [← haeval_E_val p, hpe]
    rfl
  let ePolyE : Polynomial K ≃ₐ[K] P := Polynomial.algEquivOfTranscendental K tE htE_tr
  have hePolyE_val : ∀ q : Polynomial K, (((ePolyE q : P) : E) : F) = Polynomial.aeval tF q := by
    intro q
    have h1 : ((ePolyE q : P) : E) = Polynomial.aeval tE q := by
      have h2 := congrArg Subtype.val (Polynomial.algEquivOfTranscendental_apply K tE htE_tr q)
      have h3 : ((Polynomial.aeval (⟨tE, Algebra.subset_adjoin rfl⟩ : P) q : P) : E) =
          Polynomial.aeval tE q := by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
          rfl
      exact h2.trans h3
    rw [h1, haeval_E_val]
  have : IsFractionRing P E := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero hx (Subtype.ext h)
    · intro z
      let Q : IntermediateField K E :=
        { carrier := {w : E | ∃ a c : P, c ≠ 0 ∧ w = (a : E) / (c : E)}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
            refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            have hc₁' : (c₁ : E) ≠ 0 := fun h => hc₁ (Subtype.ext h)
            have hc₂' : (c₂ : E) ≠ 0 := fun h => hc₂ (Subtype.ext h)
            rw [hw₁, hw₂]; push_cast; field_simp
          mul_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
            refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            rw [hw₁, hw₂]; push_cast; ring
          inv_mem' := fun {w} ⟨a, c, hc, hw⟩ => by
            by_cases ha : a = 0
            · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hw, ha]; simp
            · refine ⟨c, a, ha, ?_⟩; rw [hw, inv_div]
          algebraMap_mem' := fun r => ⟨algebraMap K P r, 1, one_ne_zero, by simp⟩ }
      have hQtop : Q = ⊤ := by
        rw [eq_top_iff]
        intro a _
        let T : IntermediateField K F := Q.map E.val
        have hle : E ≤ T := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact ⟨tE, ⟨⟨tE, Algebra.subset_adjoin rfl⟩, 1, one_ne_zero, by simp⟩, rfl⟩
        obtain ⟨a', ha'Q, ha'eq⟩ := hle a.2
        have : a' = a := Subtype.ext ha'eq
        rwa [← this]
      have hzQ : z ∈ Q := by rw [hQtop]; trivial
      obtain ⟨a, c, hc, hzac⟩ := hzQ
      refine ⟨⟨a, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, ?_⟩
      change z * (c : E) = (a : E)
      have hc' : (c : E) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [hzac, div_mul_cancel₀ _ hc']
    · intro x y h
      exact ⟨1, by simpa using Subtype.ext h⟩
  have hbasis_lift : ∀ {n : ℕ} (B₁ : Module.Basis (Fin n) E₁ F₁),
      LinearIndependent E (fun i : Fin n => algebraMap F₁ F (B₁ i)) ∧
      Submodule.span E (Set.range fun i : Fin n => algebraMap F₁ F (B₁ i)) = ⊤ := by
    intro n B₁
    have hB_li : LinearIndependent E (fun i : Fin n => algebraMap F₁ F (B₁ i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hfracP : ∀ i : Fin n, ∃ a d : P, d ≠ 0 ∧ c i = (a : E) / (d : E) := by
        intro i
        obtain ⟨⟨a, ⟨d, hd⟩⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors P) (c i)
        refine ⟨a, d, nonZeroDivisors.ne_zero hd, ?_⟩
        have hd0 : (d : E) ≠ 0 := fun h => nonZeroDivisors.ne_zero hd (Subtype.ext h)
        exact eq_div_of_mul_eq hd0 hcd
      choose a d hd hcfac using hfracP
      let D : P := ∏ i : Fin n, d i
      have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
      have hDneE : (D : E) ≠ 0 := fun h => hDne (Subtype.ext h)
      let p : Fin n → Polynomial K := fun i =>
        ePolyE.symm (a i * ∏ j ∈ Finset.univ.erase i, d j)
      have hp_val : ∀ i : Fin n, Polynomial.aeval tF (p i) = ((D : E) : F) * ((c i : E) : F) := by
        intro i
        rw [← hePolyE_val (p i), ePolyE.apply_symm_apply, hcfac i]
        have hdi : (d i : E) ≠ 0 := fun h => hd i (Subtype.ext h)
        have hprod : (D : E) = (d i : E) * ∏ j ∈ Finset.univ.erase i, (d j : E) := by
          have h3 := (Finset.mul_prod_erase Finset.univ (fun j => d j) (Finset.mem_univ i)).symm
          exact (congrArg Subtype.val h3).trans (by simp)
        have hprodF : ((D : E) : F) = ((d i : E) : F) * ∏ j ∈ Finset.univ.erase i, ((d j : E) : F) := by
          have := congrArg Subtype.val hprod
          simpa using this
        have hdiF : ((d i : E) : F) ≠ 0 := fun h => hdi (Subtype.ext h)
        have hvalF : (((a i * ∏ j ∈ Finset.univ.erase i, d j : P) : E) : F) =
            ((a i : E) : F) * ∏ j ∈ Finset.univ.erase i, ((d j : E) : F) := by simp
        rw [hvalF, hprodF]
        change _ = _ * (((a i : E) : F) / ((d i : E) : F))
        field_simp
      have hsum_p : ∑ i : Fin n, Polynomial.aeval tF (p i) * algebraMap F₁ F (B₁ i) = 0 := by
        simp_rw [hp_val]
        have hfacD : ∑ i : Fin n, ((D : E) : F) * ((c i : E) : F) * algebraMap F₁ F (B₁ i) =
            ((D : E) : F) * ∑ i : Fin n, c i • algebraMap F₁ F (B₁ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Algebra.smul_def]
            change ((D : E) : F) * ((c i : E) : F) * algebraMap F₁ F (B₁ i) =
              ((D : E) : F) * (((c i : E) : F) * algebraMap F₁ F (B₁ i))
            ring
        rw [hfacD, hc, mul_zero]
      let S_coeff : Finset K := Finset.univ.biUnion fun i => (p i).support.image fun k => (p i).coeff k
      let U : Submodule K₁ K := Submodule.span K₁ (S_coeff : Set K)
      have : Module.Finite K₁ U := Module.Finite.span_of_finite K₁ (Finset.finite_toSet _)
      let βU := Module.finBasis K₁ U
      let m := Module.finrank K₁ U
      let α : Fin m → K := fun j => (βU j : K)
      have hα_li : LinearIndependent K₁ α := βU.linearIndependent.map' U.subtype U.ker_subtype
      let q : Fin n → Fin m → Polynomial K₁ := fun i j =>
        ∑ k ∈ (p i).support.attach,
          Polynomial.C (βU.repr ⟨(p i).coeff k.1, Submodule.subset_span
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ k.2⟩)⟩ j) *
            Polynomial.X ^ k.1
      have hp_decomp : ∀ i : Fin n,
          Polynomial.aeval tF (p i) =
            ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (Polynomial.aeval t (q i j)) := by
        intro i
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        conv_lhs => rw [← Finset.sum_attach (p i).support]
        symm
        calc ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (Polynomial.aeval t (q i j))
            = ∑ j : Fin m, ∑ k ∈ (p i).support.attach,
                algebraMap K F ((βU.repr ⟨(p i).coeff k.1, Submodule.subset_span
                  (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ k.2⟩)⟩ j) • α j) *
                  tF ^ k.1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [q, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul (Polynomial.aeval t), Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
                Algebra.smul_def, map_mul (algebraMap K F), map_mul (algebraMap F₁ F), map_pow,
                ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
              ring
          _ = ∑ k ∈ (p i).support.attach,
                algebraMap K F (∑ j : Fin m,
                  (βU.repr ⟨(p i).coeff k.1, Submodule.subset_span
                    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ k.2⟩)⟩ j) • α j) *
                  tF ^ k.1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [map_sum, Finset.sum_mul]
          _ = ∑ k ∈ (p i).support.attach, algebraMap K F ((p i).coeff k.1) * tF ^ k.1 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hck : ∑ j : Fin m, (βU.repr ⟨(p i).coeff k.1, Submodule.subset_span
                  (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ k.2⟩)⟩ j) • α j =
                  (p i).coeff k.1 := by
                have h := congrArg Subtype.val (βU.sum_repr ⟨(p i).coeff k.1, Submodule.subset_span
                  (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ k.2⟩)⟩)
                rw [AddSubmonoidClass.coe_finsetSum] at h
                exact h
              rw [hck]
      have hsum_j : ∑ j : Fin m, algebraMap K F (α j) *
          algebraMap F₁ F (∑ i : Fin n, Polynomial.aeval t (q i j) * B₁ i) = 0 := by
        rw [← hsum_p]
        simp_rw [hp_decomp, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
      have hf0 := hld m α (fun j => ∑ i : Fin n, Polynomial.aeval t (q i j) * B₁ i) hα_li hsum_j
      have hq0 : ∀ i j, q i j = 0 := by
        intro i j
        have hsum_B : ∑ l : Fin n, (⟨Polynomial.aeval t (q l j), haeval_mem_E₁ (q l j)⟩ : E₁) • B₁ l = 0 := by
          simpa [Algebra.smul_def] using hf0 j
        have hl0 := Fintype.linearIndependent_iff.mp B₁.linearIndependent _ hsum_B i
        have hev0 : Polynomial.aeval t (q i j) = 0 := congrArg Subtype.val hl0
        exact ht_aeval_zero _ hev0
      intro i
      have hpi0 : Polynomial.aeval tF (p i) = 0 := by
        rw [hp_decomp i]
        refine Finset.sum_eq_zero fun j _ => by rw [hq0 i j, map_zero, map_zero, mul_zero]
      rw [hp_val i] at hpi0
      have hDneF : ((D : E) : F) ≠ 0 := fun h => hDneE (Subtype.ext h)
      exact Subtype.ext ((mul_eq_zero.mp hpi0).resolve_left hDneF)
    have hB_span : Submodule.span E (Set.range fun i : Fin n => algebraMap F₁ F (B₁ i)) = ⊤ := by
      let W : Submodule E F := Submodule.span E (Set.range fun i : Fin n => algebraMap F₁ F (B₁ i))
      have : Module.Finite E W := Module.Finite.span_of_finite E (Set.finite_range _)
      have hF₁_le : ∀ x : F₁, algebraMap F₁ F x ∈ W := by
        intro x
        have hx := (B₁.sum_repr x).symm
        rw [hx, map_sum]
        refine W.sum_mem fun i _ => ?_
        rw [Algebra.smul_def, map_mul]
        change algebraMap F₁ F ((B₁.repr x i : E₁) : F₁) * algebraMap F₁ F (B₁ i) ∈ W
        have hmem : algebraMap F₁ F (B₁.repr x i : F₁) = algebraMap E F (fE (B₁.repr x i)) := rfl
        rw [hmem, ← Algebra.smul_def]
        exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      have hW_mul : ∀ {x y : F}, x ∈ W → y ∈ W → x * y ∈ W := by
        intro x y hx hy
        refine Submodule.span_induction (p := fun a _ => a * y ∈ W) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          refine Submodule.span_induction (p := fun b _ => algebraMap F₁ F (B₁ i) * b ∈ W) ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨j, rfl⟩
            rw [← map_mul]
            exact hF₁_le (B₁ i * B₁ j)
          · rw [mul_zero]; exact W.zero_mem
          · intro a b _ _ ha hb; rw [mul_add]; exact W.add_mem ha hb
          · intro c a _ ha; rw [mul_smul_comm]; exact W.smul_mem c ha
        · rw [zero_mul]; exact W.zero_mem
        · intro a b _ _ ha hb; rw [add_mul]; exact W.add_mem ha hb
        · intro c a _ ha; rw [smul_mul_assoc]; exact W.smul_mem c ha
      have hW_one : (1 : F) ∈ W := by simpa using hF₁_le 1
      have hW_inv : ∀ {x : F}, x ∈ W → x⁻¹ ∈ W := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact W.zero_mem
        · let φ : W →ₗ[E] W :=
            { toFun := fun y => ⟨x * y.1, hW_mul hx y.2⟩
              map_add' := fun a b => Subtype.ext (mul_add x a.1 b.1)
              map_smul' := fun c a => Subtype.ext (mul_smul_comm c x a.1) }
          have hφ_inj : Function.Injective φ := fun a b hab =>
            Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val hab))
          have hφ_surj : Function.Surjective φ := LinearMap.surjective_of_injective hφ_inj
          obtain ⟨y, hy⟩ := hφ_surj ⟨1, hW_one⟩
          have hy_eq : y.1 = x⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
          rw [← hy_eq]
          exact y.2
      let WF : IntermediateField K F :=
        { carrier := (W : Set F)
          zero_mem' := W.zero_mem
          one_mem' := hW_one
          add_mem' := fun ha hb => W.add_mem ha hb
          mul_mem' := fun ha hb => hW_mul ha hb
          inv_mem' := fun {_} ha => hW_inv ha
          algebraMap_mem' := fun c => by
            have hc : algebraMap K F c = (⟨algebraMap K F c, E.algebraMap_mem c⟩ : E) • (1 : F) := by
              rw [Algebra.smul_def]; simp
            rw [hc]
            exact W.smul_mem _ hW_one }
      have hWF_top : WF = ⊤ := by
        rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
        rintro _ ⟨f, rfl⟩
        exact hF₁_le f
      rw [eq_top_iff]
      intro x _
      have : x ∈ WF := by rw [hWF_top]; trivial
      exact this
    exact ⟨hB_li, hB_span⟩
  let B₁ := Module.finBasis E₁ F₁
  obtain ⟨hB_li, hB_span⟩ := hbasis_lift B₁
  let B : Module.Basis (Fin (Module.finrank E₁ F₁)) E F := Module.Basis.mk hB_li (by rw [hB_span])
  have hfin_EF : FiniteDimensional E F := Module.Finite.of_basis B
  have hsep_EF : Algebra.IsSeparable E F := by
    have hgen_B : IntermediateField.adjoin E (Set.range (fun i => algebraMap F₁ F (B₁ i))) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx := (B.sum_repr x).symm
      rw [hx]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
      exact IntermediateField.subset_adjoin E _ ⟨i, by simp [B]⟩
    have hsep_adj : Algebra.IsSeparable E
        (IntermediateField.adjoin E (Set.range (fun i => algebraMap F₁ F (B₁ i)))) := by
      rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
      rintro _ ⟨i, rfl⟩
      have hsep_i : (minpoly E₁ (B₁ i)).Separable := Algebra.IsSeparable.isSeparable E₁ (B₁ i)
      have hmap_sep : ((minpoly E₁ (B₁ i)).map fE).Separable := Polynomial.Separable.map hsep_i
      have heval0 : Polynomial.aeval (algebraMap F₁ F (B₁ i)) ((minpoly E₁ (B₁ i)).map fE) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have h1 : Polynomial.eval₂ (algebraMap E₁ F₁) (B₁ i) (minpoly E₁ (B₁ i)) = 0 :=
          minpoly.aeval E₁ (B₁ i)
        have hhom := Polynomial.hom_eval₂ (minpoly E₁ (B₁ i)) (algebraMap E₁ F₁) (algebraMap F₁ F) (B₁ i)
        rw [h1, map_zero] at hhom
        have hcomp : (algebraMap E F).comp fE = (algebraMap F₁ F).comp (algebraMap E₁ F₁) :=
          RingHom.ext fun _ => rfl
        rw [hcomp]
        exact hhom.symm
      exact hmap_sep.of_dvd (minpoly.dvd E (algebraMap F₁ F (B₁ i)) heval0)
    have htop_eq : (⊤ : IntermediateField E F) =
        IntermediateField.adjoin E (Set.range (fun i => algebraMap F₁ F (B₁ i))) := hgen_B.symm
    have : Algebra.IsSeparable E (⊤ : IntermediateField E F) := htop_eq ▸ hsep_adj
    exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl E)
      (IntermediateField.topEquiv (F := E) (E := F)).toRingEquiv (RingHom.ext fun _ => rfl)
  exact ⟨htF_tr, hfin_EF, hsep_EF, fun B₁' => hbasis_lift B₁'⟩

lemma trace_baseChange_dualBasis {E₁ : Type*} [Field E₁] {F₁ : Type*} [Field F₁] [Algebra E₁ F₁]
    {E : Type*} [Field E] {F : Type*} [Field F] [Algebra E F]
    [FiniteDimensional E₁ F₁] [Algebra.IsSeparable E₁ F₁]
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (fE : E₁ →+* E) (fF : F₁ →+* F)
    (hcomm : ∀ (c : E₁) (x : F₁), fF (c • x) = fE c • fF x)
    {n : ℕ} (B₁ : Module.Basis (Fin n) E₁ F₁) (B : Module.Basis (Fin n) E F)
    (hB : ∀ i : Fin n, B i = fF (B₁ i)) :
    ∀ i : Fin n, B.traceDual i = fF (B₁.traceDual i) := by
  have htrace_eq : ∀ f : F₁, Algebra.trace E F (fF f) = fE (Algebra.trace E₁ F₁ f) := by
    intro f
    rw [Algebra.trace_eq_matrix_trace B (fF f), Algebra.trace_eq_matrix_trace B₁ f,
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := B₁.sum_repr (f * B₁ i)
    have h2 : fF f * B i = ∑ j : Fin n, fE (B₁.repr (f * B₁ i) j) • B j := by
      calc fF f * B i = fF (f * B₁ i) := by rw [hB i, map_mul]
        _ = fF (∑ j : Fin n, B₁.repr (f * B₁ i) j • B₁ j) := congrArg fF h1.symm
        _ = ∑ j : Fin n, fE (B₁.repr (f * B₁ i) j) • B j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [hcomm, hB j]
    have hrep := congrArg (fun x => B.repr x i) h2
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self] at hrep
    rw [Finset.sum_eq_single i] at hrep
    · simp only [Finsupp.single_eq_same, mul_one] at hrep
      rw [Matrix.diag_apply, Matrix.diag_apply,
        Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
        LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      exact hrep
    · intro j _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hdual_eq : B.traceDual = fun i => fF (B₁.traceDual i) := by
    rw [Module.Basis.traceDual_eq_iff]
    intro i j
    rw [Algebra.traceForm_apply, hB j, ← map_mul, htrace_eq, B₁.trace_traceDual_mul]
    split_ifs <;> simp
  intro i
  exact congrFun hdual_eq i

lemma mem_span_of_traceDual_in_span {K : Type*} [Field K] {F₁ : Type*} [Field F₁]
    {F : Type*} [Field F] [Algebra K F] [Algebra F₁ F]
    {A : Type*} [CommRing A] [IsDedekindDomain A]
    {E : Type*} [Field E] [Algebra A E] [IsFractionRing A E]
    [Algebra A F] [Algebra E F] [IsScalarTower A E F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    {n : ℕ} (B : Module.Basis (Fin n) E F)
    (hB_in_C : ∀ i : Fin n, IsIntegral A (B i))
    (hK_in_C : ∀ c : K, algebraMap K F c ∈ integralClosure A F)
    (hF₁_in_C : ∀ f : F₁, algebraMap F₁ F f ∈ integralClosure A F)
    (hA_in_span : ∀ a : A, algebraMap A F a ∈ Submodule.span K (Set.range (algebraMap F₁ F)))
    (hdual_in_F₁ : ∀ i : Fin n, ∃ g : F₁, B.traceDual i = algebraMap F₁ F g)
    (z : F)
    (hz : ∀ q : Place K F, (∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1) → q.val z ≤ 1) :
    z ∈ Submodule.span K (Set.range (algebraMap F₁ F)) := by
  classical
  let C : Subalgebra A F := integralClosure A F
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A E F
  have : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension E F
  have hC_le_span : ∀ x : F, x ∈ C → x ∈ Submodule.span K (Set.range (algebraMap F₁ F)) := by
    intro x hx
    have hle := integralClosure_le_span_dualBasis (A := A) (K := E) (L := F) B hB_in_C
    have hx_span : x ∈ Submodule.span A (Set.range B.traceDual) := hle hx
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span K (Set.range (algebraMap F₁ F)))
      ?_ ?_ ?_ ?_ hx_span
    · rintro _ ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := hdual_in_F₁ i
      rw [hg]
      exact Submodule.subset_span ⟨g, rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro a y _ hy
      rw [Algebra.smul_def]
      have ha_span := hA_in_span a
      refine Submodule.span_induction (p := fun u _ => u * y ∈ Submodule.span K (Set.range (algebraMap F₁ F)))
        ?_ ?_ ?_ ?_ ha_span
      · rintro _ ⟨f, rfl⟩
        refine Submodule.span_induction (p := fun v _ =>
          algebraMap F₁ F f * v ∈ Submodule.span K (Set.range (algebraMap F₁ F)))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨g, rfl⟩
          rw [← map_mul]; exact Submodule.subset_span ⟨f * g, rfl⟩
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
        · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  have hz_le_one : ∀ v : IsDedekindDomain.HeightOneSpectrum C, v.valuation F z ≤ 1 := by
    intro v
    have hv_triv_C : ∀ x : F, x ≠ 0 → x ∈ C → x⁻¹ ∈ C → v.valuation F x = 1 := by
      intro x hx0 hxC hxinvC
      have h1 : v.valuation F x ≤ 1 := v.valuation_le_one (K := F) ⟨x, hxC⟩
      have h2 : v.valuation F x⁻¹ ≤ 1 := v.valuation_le_one (K := F) ⟨x⁻¹, hxinvC⟩
      have hprod : v.valuation F x * v.valuation F x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      apply le_antisymm h1
      by_contra hlt
      push Not at hlt
      have hvx0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
      have hvxinv0 : v.valuation F x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx0)
      set a1 := WithZero.log (v.valuation F x)
      set b1 := WithZero.log (v.valuation F x⁻¹)
      have ha1 : v.valuation F x = WithZero.exp a1 := (WithZero.exp_log hvx0).symm
      have hb1 : v.valuation F x⁻¹ = WithZero.exp b1 := (WithZero.exp_log hvxinv0).symm
      rw [ha1, hb1, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at hprod
      rw [ha1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      rw [hb1, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
      omega
    let qv : Place K F :=
      ⟨v.valuation F, v.valuation_surjective F, fun c hc =>
        hv_triv_C (algebraMap K F c) (by simpa using hc) (hK_in_C c)
          (by rw [← map_inv₀]; exact hK_in_C c⁻¹)⟩
    exact hz qv fun f hf =>
      hv_triv_C (algebraMap F₁ F f) (by simpa using hf) (hF₁_in_C f)
        (by rw [← map_inv₀]; exact hF₁_in_C f⁻¹)
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F z hz_le_one
  rw [← hy]
  exact hC_le_span y.1 y.2

lemma integralClosure_eq_span_K {K₁ : Type*} [Field K₁] {K : Type*} [Field K]
    {F₁ : Type*} [Field F₁] {F : Type*} [Field F]
    [Algebra K₁ K] [Algebra K₁ F₁] [Algebra K₁ F] [Algebra K F] [Algebra F₁ F]
    [IsScalarTower K₁ K F] [IsScalarTower K₁ F₁ F]
    {t : F₁} (ht_tr : Transcendental K₁ t) (htF_tr : Transcendental K (algebraMap F₁ F t))
    [FiniteDimensional K₁⟮t⟯ F₁] [Algebra.IsSeparable K₁⟮t⟯ F₁]
    [FiniteDimensional K⟮algebraMap F₁ F t⟯ F] [Algebra.IsSeparable K⟮algebraMap F₁ F t⟯ F]
    {n : ℕ} (B₁ : Module.Basis (Fin n) K₁⟮t⟯ F₁)
    (hB_li : LinearIndependent K⟮algebraMap F₁ F t⟯ (fun i : Fin n => algebraMap F₁ F (B₁ i)))
    (hB_span : Submodule.span K⟮algebraMap F₁ F t⟯ (Set.range fun i : Fin n => algebraMap F₁ F (B₁ i)) = ⊤)
    (z : F)
    (hz : ∀ q : Place K F, (∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1) → q.val z ≤ 1) :
    z ∈ Submodule.span K (Set.range (algebraMap F₁ F)) := by
  classical
  let tF : F := algebraMap F₁ F t
  let E₁ : IntermediateField K₁ F₁ := K₁⟮t⟯
  let E : IntermediateField K F := K⟮tF⟯
  have ht_aeval_zero : ∀ q : Polynomial K₁, Polynomial.aeval t q = 0 → q = 0 := fun q hq => by
    by_contra h0
    exact ht_tr ⟨q, h0, hq⟩
  have hE₁_to_E : ∀ x : E₁, algebraMap F₁ F (x : F₁) ∈ E := by
    intro x
    let Q : IntermediateField K₁ F₁ :=
      { carrier := {y : F₁ | algebraMap F₁ F y ∈ E}
        zero_mem' := by change algebraMap F₁ F 0 ∈ E; simp
        one_mem' := by change algebraMap F₁ F 1 ∈ E; simp
        add_mem' := fun {a b} ha hb => by change algebraMap F₁ F (a + b) ∈ E; rw [map_add]; exact E.add_mem ha hb
        mul_mem' := fun {a b} ha hb => by change algebraMap F₁ F (a * b) ∈ E; rw [map_mul]; exact E.mul_mem ha hb
        inv_mem' := fun {a} ha => by change algebraMap F₁ F a⁻¹ ∈ E; rw [map_inv₀]; exact E.inv_mem ha
        algebraMap_mem' := fun c => by
          change algebraMap F₁ F (algebraMap K₁ F₁ c) ∈ E
          rw [← IsScalarTower.algebraMap_apply K₁ F₁ F, IsScalarTower.algebraMap_apply K₁ K F]
          exact E.algebraMap_mem _ }
    have hle : E₁ ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.mem_adjoin_simple_self K tF
    exact hle x.2
  let fE : E₁ →+* E :=
    { toFun := fun x => ⟨algebraMap F₁ F (x : F₁), hE₁_to_E x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let tE : E := ⟨tF, IntermediateField.mem_adjoin_simple_self K tF⟩
  have haeval_E_val : ∀ q : Polynomial K, ((Polynomial.aeval tE q : E) : F) = Polynomial.aeval tF q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rfl
  have haeval_mem_E₁ : ∀ q : Polynomial K₁, Polynomial.aeval t q ∈ E₁ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact E₁.add_mem ih₁ ih₂
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      exact E₁.mul_mem (E₁.algebraMap_mem a) (pow_mem (IntermediateField.mem_adjoin_simple_self K₁ t) k)
  let P : Subalgebra K E := Algebra.adjoin K ({tE} : Set E)
  have htE_tr : Transcendental K tE := by
    intro ⟨p, hp0, hpe⟩
    apply htF_tr
    refine ⟨p, hp0, ?_⟩
    rw [← haeval_E_val p, hpe]
    rfl
  let ePolyE : Polynomial K ≃ₐ[K] P := Polynomial.algEquivOfTranscendental K tE htE_tr
  have hePolyE_val : ∀ q : Polynomial K, (((ePolyE q : P) : E) : F) = Polynomial.aeval tF q := by
    intro q
    have h1 : ((ePolyE q : P) : E) = Polynomial.aeval tE q := by
      have h2 := congrArg Subtype.val (Polynomial.algEquivOfTranscendental_apply K tE htE_tr q)
      have h3 : ((Polynomial.aeval (⟨tE, Algebra.subset_adjoin rfl⟩ : P) q : P) : E) =
          Polynomial.aeval tE q := by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
          rfl
      exact h2.trans h3
    rw [h1, haeval_E_val]
  have : IsPrincipalIdealRing P :=
    IsPrincipalIdealRing.of_surjective ePolyE.toRingHom ePolyE.surjective
  have : IsDedekindDomain P := IsPrincipalIdealRing.isDedekindDomain P
  have : IsFractionRing P E := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero hx (Subtype.ext h)
    · intro z0
      let Q : IntermediateField K E :=
        { carrier := {w : E | ∃ a c : P, c ≠ 0 ∧ w = (a : E) / (c : E)}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
            refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            have hc₁' : (c₁ : E) ≠ 0 := fun h => hc₁ (Subtype.ext h)
            have hc₂' : (c₂ : E) ≠ 0 := fun h => hc₂ (Subtype.ext h)
            rw [hw₁, hw₂]; push_cast; field_simp
          mul_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
            refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
            rw [hw₁, hw₂]; push_cast; ring
          inv_mem' := fun {w} ⟨a, c, hc, hw⟩ => by
            by_cases ha : a = 0
            · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hw, ha]; simp
            · refine ⟨c, a, ha, ?_⟩; rw [hw, inv_div]
          algebraMap_mem' := fun r => ⟨algebraMap K P r, 1, one_ne_zero, by simp⟩ }
      have hQtop : Q = ⊤ := by
        rw [eq_top_iff]
        intro a _
        let T : IntermediateField K F := Q.map E.val
        have hle : E ≤ T := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact ⟨tE, ⟨⟨tE, Algebra.subset_adjoin rfl⟩, 1, one_ne_zero, by simp⟩, rfl⟩
        obtain ⟨a', ha'Q, ha'eq⟩ := hle a.2
        have : a' = a := Subtype.ext ha'eq
        rwa [← this]
      have hzQ : z0 ∈ Q := by rw [hQtop]; trivial
      obtain ⟨a, c, hc, hzac⟩ := hzQ
      refine ⟨⟨a, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, ?_⟩
      change z0 * (c : E) = (a : E)
      have hc' : (c : E) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [hzac, div_mul_cancel₀ _ hc']
    · intro x y h
      exact ⟨1, by simpa using Subtype.ext h⟩
  let B : Module.Basis (Fin n) E F := Module.Basis.mk hB_li (by rw [hB_span])
  let S_K₁ : Submonoid P :=
    { carrier := {x : P | ∃ q : Polynomial K₁, q ≠ 0 ∧ ((x : E) : F) = algebraMap F₁ F (Polynomial.aeval t q)}
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      mul_mem' := fun {x y} ⟨q₁, hq₁, hx⟩ ⟨q₂, hq₂, hy⟩ =>
        ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          change ((x : E) : F) * ((y : E) : F) = algebraMap F₁ F (Polynomial.aeval t (q₁ * q₂))
          rw [hx, hy, map_mul, map_mul]⟩ }
  have hS_K₁ : S_K₁ ≤ nonZeroDivisors P := by
    rintro x ⟨q, hq0, hx⟩
    refine mem_nonZeroDivisors_of_ne_zero fun hx0 => ?_
    have h1 : algebraMap F₁ F (Polynomial.aeval t q) = 0 := by
      rw [← hx, hx0]; rfl
    exact hq0 (ht_aeval_zero _ ((algebraMap F₁ F).injective (by simpa using h1)))
  let A : Subalgebra P E := Localization.subalgebra.ofField E S_K₁ hS_K₁
  have : IsDedekindDomain A := IsLocalization.isDedekindDomain P hS_K₁ A
  have : IsFractionRing A E := Localization.subalgebra.isFractionRing_ofField E S_K₁ hS_K₁
  let C : Subalgebra A F := integralClosure A F
  have hmap_poly : ∀ a : Polynomial K₁,
      (((ePolyE (a.map (algebraMap K₁ K)) : P) : E) : F) = algebraMap F₁ F (Polynomial.aeval t a) := by
    intro a
    rw [hePolyE_val (a.map (algebraMap K₁ K)), Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
    have hhom := Polynomial.hom_eval₂ a (algebraMap K₁ F₁) (algebraMap F₁ F) t
    have hcomp : (algebraMap K F).comp (algebraMap K₁ K) = (algebraMap F₁ F).comp (algebraMap K₁ F₁) :=
      RingHom.ext fun c => by
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K₁ K F,
          IsScalarTower.algebraMap_apply K₁ F₁ F]
    rw [hcomp]
    exact hhom.symm
  have hE₁_in_A : ∀ x : E₁, fE x ∈ A := by
    intro x
    let Q : IntermediateField K₁ F₁ :=
      { carrier := {y : F₁ | ∃ a b : Polynomial K₁, b ≠ 0 ∧
          y = Polynomial.aeval t a / Polynomial.aeval t b}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := fun {w₁ w₂} ⟨a₁, b₁, hb₁, hw₁⟩ ⟨a₂, b₂, hb₂, hw₂⟩ => by
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          have hb₁' : Polynomial.aeval t b₁ ≠ 0 := fun h => hb₁ (ht_aeval_zero _ h)
          have hb₂' : Polynomial.aeval t b₂ ≠ 0 := fun h => hb₂ (ht_aeval_zero _ h)
          rw [hw₁, hw₂, map_add, map_mul, map_mul, map_mul]; field_simp
        mul_mem' := fun {w₁ w₂} ⟨a₁, b₁, hb₁, hw₁⟩ ⟨a₂, b₂, hb₂, hw₂⟩ => by
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [hw₁, hw₂, map_mul, map_mul]; ring
        inv_mem' := fun {w} ⟨a, b, hb, hw⟩ => by
          by_cases ha : a = 0
          · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hw, ha]; simp
          · refine ⟨b, a, ha, ?_⟩; rw [hw, inv_div]
        algebraMap_mem' := fun r => ⟨Polynomial.C r, 1, one_ne_zero, by simp⟩ }
    have hle : E₁ ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    obtain ⟨a, b, hb0, hx_eq⟩ := hle x.2
    let aP : P := ePolyE (a.map (algebraMap K₁ K))
    let bP : P := ePolyE (b.map (algebraMap K₁ K))
    have hbP_mem : bP ∈ S_K₁ := ⟨b, hb0, hmap_poly b⟩
    refine ⟨aP, bP, hbP_mem, Subtype.ext ?_⟩
    change algebraMap F₁ F (x : F₁) = ((aP : E) : F) * ((bP : E) : F)⁻¹
    rw [hx_eq, map_div₀, div_eq_mul_inv, hmap_poly a, hmap_poly b]
  have hF₁_in_C : ∀ f : F₁, algebraMap F₁ F f ∈ C := by
    intro f
    have halg : IsIntegral E₁ f := Algebra.IsIntegral.isIntegral f
    obtain ⟨q, hq_monic, hq_eval⟩ := halg
    let fE_A : E₁ →+* A :=
      { toFun := fun x => ⟨fE x, hE₁_in_A x⟩
        map_one' := Subtype.ext (map_one fE)
        map_mul' := fun _ _ => Subtype.ext (map_mul fE _ _)
        map_zero' := Subtype.ext (map_zero fE)
        map_add' := fun _ _ => Subtype.ext (map_add fE _ _) }
    refine ⟨q.map fE_A, hq_monic.map fE_A, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap A F).comp fE_A = (algebraMap F₁ F).comp (algebraMap E₁ F₁) :=
      RingHom.ext fun _ => rfl
    rw [hcomp]
    have hhom := Polynomial.hom_eval₂ q (algebraMap E₁ F₁) (algebraMap F₁ F) f
    rw [hq_eval, map_zero] at hhom
    exact hhom.symm
  have hK_in_C : ∀ c : K, algebraMap K F c ∈ C := fun c => by
    have hcA : (⟨algebraMap K F c, E.algebraMap_mem c⟩ : E) ∈ A :=
      A.algebraMap_mem (algebraMap K P c)
    exact C.algebraMap_mem ⟨⟨algebraMap K F c, E.algebraMap_mem c⟩, hcA⟩
  have hA_in_span : ∀ a : A, ((a : E) : F) ∈ Submodule.span K (Set.range (algebraMap F₁ F)) := by
    rintro ⟨a, ha⟩
    obtain ⟨u, s, hs, rfl⟩ := ha
    obtain ⟨q, -, hs_eq⟩ := hs
    let pu : Polynomial K := ePolyE.symm u
    have hu_val : ((u : E) : F) = Polynomial.aeval tF pu := by
      have h1 := hePolyE_val pu
      rw [ePolyE.apply_symm_apply] at h1
      exact h1
    change ((u : E) : F) * ((s : E) : F)⁻¹ ∈ _
    rw [hu_val, hs_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
    refine Submodule.sum_mem _ fun k _ => ?_
    have heq : algebraMap K F (pu.coeff k) * tF ^ k * (algebraMap F₁ F (Polynomial.aeval t q))⁻¹ =
        (pu.coeff k) • algebraMap F₁ F (t ^ k * (Polynomial.aeval t q)⁻¹) := by
      rw [Algebra.smul_def, map_mul, map_pow, map_inv₀]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hdual_in_F₁ : ∀ i : Fin n, ∃ g : F₁, B.traceDual i = algebraMap F₁ F g := fun i =>
    ⟨B₁.traceDual i, trace_baseChange_dualBasis fE (algebraMap F₁ F)
      (fun c x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl)
      B₁ B (fun j => by simp [B]) i⟩
  exact mem_span_of_traceDual_in_span (A := A) (E := E) B
    (fun i => by
      have hBi : B i = algebraMap F₁ F (B₁ i) := by simp [B]
      rw [hBi]
      exact hF₁_in_C (B₁ i))
    hK_in_C hF₁_in_C hA_in_span hdual_in_F₁ z hz

lemma riemannRoch_baseChange {K₁ : Type*} [Field K₁] [IsAlgClosed K₁] {K : Type*} [Field K]
    {F₁ : Type*} [Field F₁] {F : Type*} [Field F]
    [Algebra K₁ K] [Algebra K₁ F₁] [Algebra K₁ F] [Algebra K F] [Algebra F₁ F]
    [IsScalarTower K₁ K F] [IsScalarTower K₁ F₁ F]
    (hld : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → F₁),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i) = 0 → ∀ i, f i = 0)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₁ F)) = ⊤)
    {t : F₁} (ht_tr : Transcendental K₁ t)
    [FiniteDimensional K₁⟮t⟯ F₁] [Algebra.IsSeparable K₁⟮t⟯ F₁]
    (p_ext : Place K₁ F₁ → Place K F)
    (hp_inj : Function.Injective p_ext)
    (hp_res : ∀ p₁ f, (p_ext p₁).val (algebraMap F₁ F f) = p₁.val f)
    (hp_gauss : ∀ p₁ m (α : Fin m → K) (f : Fin m → F₁), LinearIndependent K₁ α →
      (p_ext p₁).val (∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i)) =
        Finset.univ.sup (fun i => p₁.val (f i)))
    (hp_class : ∀ q : Place K F,
      (∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1) ∨
      ∃ p₁ : Place K₁ F₁, q = p_ext p₁)
    (D₁ : Divisor K₁ F₁) :
    riemannRoch K F (D₁.mapDomain p_ext) =
      Submodule.span K (algebraMap F₁ F '' (riemannRoch K₁ F₁ D₁ : Set F₁)) ∧
    (Module.Finite K (riemannRoch K F (D₁.mapDomain p_ext)) ↔ Module.Finite K₁ (riemannRoch K₁ F₁ D₁)) ∧
    (Module.Finite K₁ (riemannRoch K₁ F₁ D₁) →
      Module.finrank K (riemannRoch K F (D₁.mapDomain p_ext)) = Module.finrank K₁ (riemannRoch K₁ F₁ D₁)) := by
  classical
  obtain ⟨htF_tr, hfin_EF, hsep_EF, hblift⟩ := baseChange_separating hld hgen ht_tr
  let B₁ := Module.finBasis K₁⟮t⟯ F₁
  obtain ⟨hB_li, hB_span⟩ := hblift B₁
  have htriv_not_range : ∀ q : Place K F,
      (∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1) → q ∉ Set.range p_ext := by
    rintro q htriv ⟨p₁, rfl⟩
    obtain ⟨π, hπ⟩ := p₁.property.1 (WithZero.exp (-1 : ℤ))
    have hπ0 : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      exact WithZero.coe_ne_zero hπ.symm
    have h1 := htriv π hπ0
    rw [hp_res p₁ π, hπ, ← WithZero.exp_zero, WithZero.exp_inj] at h1
    omega
  have hmapD_zero : ∀ q : Place K F,
      (∀ f : F₁, f ≠ 0 → q.val (algebraMap F₁ F f) = 1) → D₁.mapDomain p_ext q = 0 := by
    intro q htriv
    rw [Finsupp.mapDomain_of_notMem_range _ _ (htriv_not_range q htriv)]
  have hEq : riemannRoch K F (D₁.mapDomain p_ext) =
      Submodule.span K (algebraMap F₁ F '' (riemannRoch K₁ F₁ D₁ : Set F₁)) := by
    apply le_antisymm
    · intro z hz
      have hz_span : z ∈ Submodule.span K (Set.range (algebraMap F₁ F)) := by
        refine integralClosure_eq_span_K ht_tr htF_tr B₁ hB_li hB_span z fun q htriv => ?_
        have hq := (mem_riemannRoch_iff _ z).mp hz q
        rw [hmapD_zero q htriv] at hq
        simpa using hq
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz_span
      obtain ⟨c, hc⟩ := hz_span
      let U : Submodule K₁ K := Submodule.span K₁ (c.support.image fun x => c x : Set K)
      have : Module.Finite K₁ U := Module.Finite.span_of_finite K₁ (Finset.finite_toSet _)
      let βU := Module.finBasis K₁ U
      let m := Module.finrank K₁ U
      let α : Fin m → K := fun j => (βU j : K)
      have hα_li : LinearIndependent K₁ α := βU.linearIndependent.map' U.subtype U.ker_subtype
      let f : Fin m → F₁ := fun j =>
        ∑ x ∈ c.support.attach,
          (βU.repr ⟨c x.1, Submodule.subset_span (Finset.mem_image_of_mem _ x.2)⟩ j) • x.1
      have hz_eq : z = ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (f j) := by
        rw [← hc]
        conv_lhs => rw [Finsupp.sum, ← Finset.sum_attach c.support]
        symm
        calc ∑ j : Fin m, algebraMap K F (α j) * algebraMap F₁ F (f j)
            = ∑ j : Fin m, ∑ x ∈ c.support.attach,
                algebraMap K F ((βU.repr ⟨c x.1, Submodule.subset_span (Finset.mem_image_of_mem _ x.2)⟩ j) • α j) *
                  algebraMap F₁ F x.1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [f, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
                ← IsScalarTower.algebraMap_apply K₁ K F, IsScalarTower.algebraMap_apply K₁ F₁ F]
              ring
          _ = ∑ x ∈ c.support.attach,
                algebraMap K F (∑ j : Fin m,
                  (βU.repr ⟨c x.1, Submodule.subset_span (Finset.mem_image_of_mem _ x.2)⟩ j) • α j) *
                  algebraMap F₁ F x.1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by rw [map_sum, Finset.sum_mul]
          _ = ∑ x ∈ c.support.attach, c x.1 • algebraMap F₁ F x.1 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hcx : ∑ j : Fin m,
                  (βU.repr ⟨c x.1, Submodule.subset_span (Finset.mem_image_of_mem _ x.2)⟩ j) • α j = c x.1 := by
                have h := congrArg Subtype.val
                  (βU.sum_repr ⟨c x.1, Submodule.subset_span (Finset.mem_image_of_mem _ x.2)⟩)
                rw [AddSubmonoidClass.coe_finsetSum] at h
                exact h
              rw [hcx, Algebra.smul_def]
      have hf_rr : ∀ j : Fin m, f j ∈ riemannRoch K₁ F₁ D₁ := by
        intro j
        rw [mem_riemannRoch_iff]
        intro p₁
        have hp_le := (mem_riemannRoch_iff _ z).mp hz (p_ext p₁)
        rw [Finsupp.mapDomain_apply hp_inj, hz_eq, hp_gauss p₁ m α f hα_li] at hp_le
        exact (Finset.le_sup (f := fun i => p₁.val (f i)) (Finset.mem_univ j)).trans hp_le
      rw [hz_eq]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f j, hf_rr j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      change algebraMap F₁ F f ∈ riemannRoch K F (D₁.mapDomain p_ext)
      rw [mem_riemannRoch_iff]
      intro q
      rcases hp_class q with htriv | ⟨p₁, rfl⟩
      · rw [hmapD_zero q htriv]
        by_cases hf0 : f = 0
        · simp [hf0]
        · rw [htriv f hf0]; simp
      · rw [hp_res p₁ f, Finsupp.mapDomain_apply hp_inj]
        exact (mem_riemannRoch_iff D₁ f).mp hf p₁
  have hfin := span_baseChange_finrank hld (riemannRoch K₁ F₁ D₁)
  rw [← hEq] at hfin
  exact ⟨hEq, hfin.1, hfin.2⟩

lemma place_eq_of_valuationSubring_eq {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F]
    {p q : Place K F} (h : p.val.valuationSubring = q.val.valuationSubring) : p = q := by
  have hle : ∀ x : F, p.val x ≤ 1 ↔ q.val x ≤ 1 := fun x => by
    change x ∈ p.val.valuationSubring ↔ x ∈ q.val.valuationSubring
    rw [h]
  have hge : ∀ x : F, 1 ≤ p.val x ↔ 1 ≤ q.val x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · have h1 := hle x⁻¹
      rw [map_inv₀, map_inv₀] at h1
      have hp0 : p.val x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hq0 : q.val x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      constructor
      · intro hp
        have hpinv : (p.val x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
        have hqinv : (q.val x)⁻¹ ≤ 1 := h1.mp hpinv
        simpa using inv_anti₀ (zero_lt_iff.mpr (inv_ne_zero hq0)) hqinv
      · intro hq
        have hqinv : (q.val x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
        have hpinv : (p.val x)⁻¹ ≤ 1 := h1.mpr hqinv
        simpa using inv_anti₀ (zero_lt_iff.mpr (inv_ne_zero hp0)) hpinv
  have heq1 : ∀ x : F, p.val x = 1 ↔ q.val x = 1 := fun x => by
    rw [le_antisymm_iff, le_antisymm_iff, hle x, hge x]
  obtain ⟨π, hπ⟩ := p.property.1 (WithZero.exp (1 : ℤ))
  obtain ⟨ϖ, hϖ⟩ := q.property.1 (WithZero.exp (1 : ℤ))
  have hπ0 : π ≠ 0 := by intro h0; rw [h0, map_zero] at hπ; exact WithZero.coe_ne_zero hπ.symm
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.coe_ne_zero hϖ.symm
  have hqπ0 : q.val π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have hpϖ0 : p.val ϖ ≠ 0 := (Valuation.ne_zero_iff _).mpr hϖ0
  set k : ℤ := WithZero.log (q.val π)
  set m : ℤ := WithZero.log (p.val ϖ)
  have hk_pos : 0 < k := by
    have hlt : 1 < q.val π := by
      rw [lt_iff_not_ge, ← hle π, ← lt_iff_not_ge, hπ]
      exact WithZero.exp_lt_exp.mpr (by omega)
    rw [← WithZero.exp_log hqπ0] at hlt
    exact WithZero.exp_lt_exp.mp hlt
  have hm_pos : 0 < m := by
    have hlt : 1 < p.val ϖ := by
      rw [lt_iff_not_ge, hle ϖ, ← lt_iff_not_ge, hϖ]
      exact WithZero.exp_lt_exp.mpr (by omega)
    rw [← WithZero.exp_log hpϖ0] at hlt
    exact WithZero.exp_lt_exp.mp hlt
  have hkm : k * m = 1 := by
    have hq_eq1 : q.val (ϖ ^ k / π) = 1 := by
      rw [map_div₀, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log hqπ0]
      have hk_eq : k • (1 : ℤ) = WithZero.log (q.val π) := by simp [k]
      rw [hk_eq, div_self WithZero.coe_ne_zero]
    have hp_eq1 : p.val (ϖ ^ k / π) = 1 := (heq1 _).mpr hq_eq1
    rw [map_div₀, map_zpow₀, ← WithZero.exp_log hpϖ0, ← WithZero.exp_zsmul, hπ,
      ← WithZero.exp_sub] at hp_eq1
    have hlin := WithZero.exp_inj.mp hp_eq1
    change k • m - 1 = 0 at hlin
    simp only [zsmul_eq_mul, Int.cast_id] at hlin
    linarith
  have hk1 : k = 1 := by nlinarith
  have hqπ : q.val π = WithZero.exp (1 : ℤ) := by
    rw [← WithZero.exp_log hqπ0, show WithZero.log (q.val π) = 1 from hk1]
  apply place_ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hpx0 : p.val x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    set a : ℤ := WithZero.log (p.val x)
    have hp_rat : p.val (x / π ^ a) = 1 := by
      rw [map_div₀, map_zpow₀, ← WithZero.exp_log hpx0, hπ, ← WithZero.exp_zsmul]
      have ha_eq : a • (1 : ℤ) = WithZero.log (p.val x) := by simp [a]
      rw [ha_eq, div_self WithZero.coe_ne_zero]
    have hq_rat : q.val (x / π ^ a) = 1 := (heq1 _).mp hp_rat
    rw [map_div₀, map_zpow₀, hqπ, ← WithZero.exp_zsmul] at hq_rat
    have hne : (WithZero.exp (a • (1 : ℤ)) : ValueGroup) ≠ 0 := WithZero.coe_ne_zero
    have hqx := (div_eq_one_iff_eq hne).mp hq_rat
    rw [hqx, ← WithZero.exp_log hpx0]
    congr 1
    simp [a]

lemma finite_places_ne_one {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F]
    {t : F} (ht_tr : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F]
    (x : F) (hx : x ≠ 0) :
    {p : Place K F | p.val x ≠ 1}.Finite := by
  classical
  have hfinite_gt_one_of_le : ∀ (u : F), Transcendental K u →
      FiniteDimensional K⟮u⟯ F → Algebra.IsSeparable K⟮u⟯ F →
      ∀ y : F, {p : Place K F | p.val u ≤ 1 ∧ 1 < p.val y}.Finite := by
    intro u hu_tr hfin_u hsep_u y
    let E : IntermediateField K F := K⟮u⟯
    let R : Subalgebra K E := Algebra.adjoin K ({(⟨u, IntermediateField.mem_adjoin_simple_self K u⟩ : E)} : Set E)
    have huE_tr : Transcendental K (⟨u, IntermediateField.mem_adjoin_simple_self K u⟩ : E) := by
      intro ⟨p, hp0, hpu⟩
      apply hu_tr
      refine ⟨p, hp0, ?_⟩
      have h1 := congrArg Subtype.val hpu
      rw [ZeroMemClass.coe_zero, Polynomial.aeval_def] at h1
      have hhom := Polynomial.hom_eval₂ p (algebraMap K E) E.val.toRingHom
        ⟨u, IntermediateField.mem_adjoin_simple_self K u⟩
      rw [Polynomial.aeval_def, ← h1]
      exact hhom.symm
    let ePoly : Polynomial K ≃ₐ[K] R := Polynomial.algEquivOfTranscendental K _ huE_tr
    have : IsPrincipalIdealRing R :=
      IsPrincipalIdealRing.of_surjective ePoly.toRingHom ePoly.surjective
    have : IsDedekindDomain R := IsPrincipalIdealRing.isDedekindDomain R
    have : IsFractionRing R E := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨a, ha⟩
        exact isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero ha (Subtype.ext h)
      · intro z
        let Q : IntermediateField K E :=
          { carrier := {w : E | ∃ a c : R, c ≠ 0 ∧ w = (a : E) / (c : E)}
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
              refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
              have hc₁' : (c₁ : E) ≠ 0 := fun h => hc₁ (Subtype.ext h)
              have hc₂' : (c₂ : E) ≠ 0 := fun h => hc₂ (Subtype.ext h)
              rw [hw₁, hw₂]; push_cast; field_simp
            mul_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
              refine ⟨a₁ * a₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
              rw [hw₁, hw₂]; push_cast; ring
            inv_mem' := fun {w} ⟨a, c, hc, hw⟩ => by
              by_cases ha : a = 0
              · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hw, ha]; simp
              · refine ⟨c, a, ha, ?_⟩; rw [hw, inv_div]
            algebraMap_mem' := fun r => ⟨algebraMap K R r, 1, one_ne_zero, by simp⟩ }
        have hQtop : Q = ⊤ := by
          rw [eq_top_iff]
          intro a _
          let T : IntermediateField K F := Q.map E.val
          have hle : E ≤ T := by
            rw [IntermediateField.adjoin_le_iff]
            intro w hw
            rw [Set.mem_singleton_iff.mp hw]
            refine ⟨⟨u, IntermediateField.mem_adjoin_simple_self K u⟩, ?_, rfl⟩
            exact ⟨⟨⟨u, IntermediateField.mem_adjoin_simple_self K u⟩, Algebra.subset_adjoin rfl⟩,
              1, one_ne_zero, by simp⟩
          obtain ⟨a', ha'Q, ha'eq⟩ := hle a.2
          have : a' = a := Subtype.ext ha'eq
          rwa [← this]
        have hzQ : z ∈ Q := by rw [hQtop]; trivial
        obtain ⟨a, c, hc, hzac⟩ := hzQ
        refine ⟨⟨a, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, ?_⟩
        change z * (c : E) = (a : E)
        have hc' : (c : E) ≠ 0 := fun h => hc (Subtype.ext h)
        rw [hzac, div_mul_cancel₀ _ hc']
      · intro a b h
        exact ⟨1, by simpa using Subtype.ext h⟩
    let C : Subalgebra R F := integralClosure R F
    have : IsDedekindDomain C := integralClosure.isDedekindDomain R E F
    have : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension E F
    have hK_in_C : ∀ c : K, algebraMap K F c ∈ C := fun c =>
      C.algebraMap_mem (algebraMap K R c)
    let toPlace : IsDedekindDomain.HeightOneSpectrum C → Place K F := fun v =>
      ⟨v.valuation F, v.valuation_surjective F, fun c hc => by
        have h1 : v.valuation F (algebraMap K F c) ≤ 1 := v.valuation_le_one (K := F) ⟨_, hK_in_C c⟩
        have h2 : v.valuation F (algebraMap K F c⁻¹) ≤ 1 := v.valuation_le_one (K := F) ⟨_, hK_in_C c⁻¹⟩
        have hprod : v.valuation F (algebraMap K F c) * v.valuation F (algebraMap K F c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
        apply le_antisymm h1
        by_contra hlt
        push Not at hlt
        have hv1 : v.valuation F (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by simpa using hc)
        have hv2 : v.valuation F (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by simpa using hc)
        set a1 := WithZero.log (v.valuation F (algebraMap K F c))
        set b1 := WithZero.log (v.valuation F (algebraMap K F c⁻¹))
        have ha1 : v.valuation F (algebraMap K F c) = WithZero.exp a1 := (WithZero.exp_log hv1).symm
        have hb1 : v.valuation F (algebraMap K F c⁻¹) = WithZero.exp b1 := (WithZero.exp_log hv2).symm
        rw [ha1, hb1, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at hprod
        rw [ha1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        rw [hb1, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
        omega⟩
    refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite C y).image toPlace).subset ?_
    rintro p ⟨hpu, hpy⟩
    have hR_le : ∀ r : E, r ∈ R → p.val (r : F) ≤ 1 := by
      intro r hr
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
      · intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact hpu
      · intro c
        by_cases hc : c = 0
        · simp [hc]
        · exact le_of_eq (p.property.2 c hc)
      · intro a b _ _ ha hb
        exact (p.val.map_add _ _).trans (max_le ha hb)
      · intro a b _ _ ha hb
        change p.val ((a : F) * (b : F)) ≤ 1
        rw [map_mul]
        exact mul_le_one' ha hb
    have hC_le : ∀ a : C, p.val (a : F) ≤ 1 := by
      intro a
      obtain ⟨q, hq_monic, hq_eval⟩ := a.2
      by_contra hgt
      push Not at hgt
      set d := q.natDegree
      have hpow_gt : ∀ i < d, p.val (algebraMap R F (q.coeff i) * (a : F) ^ i) < p.val ((a : F) ^ d) := by
        intro i hi
        rw [map_mul, map_pow, map_pow]
        have hr_le : p.val (algebraMap R F (q.coeff i)) ≤ 1 := hR_le (q.coeff i).1 (q.coeff i).2
        have ha0 : p.val (a : F) ≠ 0 := (zero_lt_one.trans hgt).ne'
        set k := WithZero.log (p.val (a : F))
        have hk : p.val (a : F) = WithZero.exp k := (WithZero.exp_log ha0).symm
        have hk_pos : 0 < k := by
          rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt
          exact hgt
        have hlt_pow : (p.val (a : F)) ^ i < (p.val (a : F)) ^ d := by
          rw [hk, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
          simp only [nsmul_eq_mul]
          nlinarith
        exact lt_of_le_of_lt (mul_le_mul' hr_le le_rfl) (by simpa using hlt_pow)
      have hsum_lt : p.val (∑ i ∈ Finset.range d, algebraMap R F (q.coeff i) * (a : F) ^ i) <
          p.val ((a : F) ^ d) := by
        have hpos : 0 < p.val ((a : F) ^ d) := by
          rw [map_pow]
          exact pow_pos (zero_lt_one.trans hgt) d
        exact valuation_finset_sum_lt p.val _ _ hpos fun i hi => hpow_gt i (Finset.mem_range.mp hi)
      have hsplit : Polynomial.eval₂ (algebraMap R F) (a : F) q =
          (a : F) ^ d + ∑ i ∈ Finset.range d, algebraMap R F (q.coeff i) * (a : F) ^ i := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq_monic.coeff_natDegree,
          map_one, one_mul, add_comm]
      rw [hsplit] at hq_eval
      have hval_eq := valuation_map_add_eq_left p.val hsum_lt
      rw [hq_eval, map_zero, map_pow] at hval_eq
      exact (pow_pos (zero_lt_one.trans hgt) d).ne' hval_eq.symm
    let M : Ideal C :=
      { carrier := {a : C | p.val (a : F) < 1}
        add_mem' := fun ha hb => (p.val.map_add _ _).trans_lt (max_lt ha hb)
        zero_mem' := by simp
        smul_mem' := fun r {a} ha => by
          change p.val ((r : F) * (a : F)) < 1
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_mul' (hC_le r) le_rfl) (by simpa using ha) }
    have hM_prime : M.IsPrime := by
      refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
      · have : p.val (1 : F) < 1 := by
          have hmem : (1 : C) ∈ M := h1 ▸ Submodule.mem_top
          exact hmem
        rw [map_one] at this
        exact lt_irrefl 1 this
      · by_contra hboth
        push Not at hboth
        have ha : 1 ≤ p.val (a : F) := not_lt.mp hboth.1
        have hb : 1 ≤ p.val (b : F) := not_lt.mp hboth.2
        have hab' : p.val ((a : F) * (b : F)) < 1 := hab
        rw [map_mul] at hab'
        have hge : 1 ≤ p.val (a : F) * p.val (b : F) := by
          simpa using mul_le_mul' ha hb
        exact not_lt.mpr hge hab'
    have hM_ne_bot : M ≠ ⊥ := by
      intro hbot
      obtain ⟨w, hw⟩ := p.property.1 (WithZero.exp (-1 : ℤ))
      have hw_lt : p.val w < 1 := by
        rw [hw, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hw0 : w ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact WithZero.coe_ne_zero hw.symm
      obtain ⟨⟨a, ⟨c, hc⟩⟩, hwc⟩ := IsLocalization.surj (nonZeroDivisors C) w
      have ha0 : a ≠ 0 := fun h => by
        rw [h, map_zero] at hwc
        exact hw0 ((mul_eq_zero.mp hwc).resolve_right
          fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0))
      have ha_lt : p.val (a : F) < 1 := by
        have h1 : p.val (a : F) = p.val w * p.val (c : F) := by
          rw [← map_mul]; exact congrArg p.val hwc.symm
        rw [h1]
        exact lt_of_le_of_lt (mul_le_mul' le_rfl (hC_le c)) (by simpa using hw_lt)
      have haM : a ∈ M := ha_lt
      rw [hbot, Ideal.mem_bot] at haM
      exact ha0 haM
    let v : IsDedekindDomain.HeightOneSpectrum C := ⟨M, hM_prime, hM_ne_bot⟩
    have hvsub_le : v.valuationSubringAtPrime F ≤ p.val.valuationSubring := by
      intro z hz
      change z ∈ Localization.subalgebra.ofField F v.asIdeal.primeCompl
        v.asIdeal.primeCompl_le_nonZeroDivisors at hz
      obtain ⟨a, s, hs, rfl⟩ := hz
      change p.val ((a : F) * (s : F)⁻¹) ≤ 1
      have hs_ge : 1 ≤ p.val (s : F) := not_lt.mp hs
      have hs_eq : p.val (s : F) = 1 := le_antisymm (hC_le s) hs_ge
      rw [map_mul, map_inv₀, hs_eq, inv_one, mul_one]
      exact hC_le a
    have hvsub_eq : (v.valuation F).valuationSubring = p.val.valuationSubring := by
      rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring v]
      refine ValuationSubring.eq_of_le_of_ne_top _ hvsub_le ?_
      intro htop
      obtain ⟨w, hw⟩ := p.property.1 (WithZero.exp (1 : ℤ))
      have hmem : w ∈ p.val.valuationSubring := by rw [htop]; trivial
      change p.val w ≤ 1 at hmem
      rw [hw, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
      omega
    have hp_eq : toPlace v = p := place_eq_of_valuationSubring_eq hvsub_eq
    refine ⟨v, ?_, hp_eq⟩
    show 1 < v.valuation F y
    have hval_eq : v.valuation F y = p.val y := by
      rw [← hp_eq]
    rw [hval_eq]
    exact hpy
  have ht_ne : t ≠ 0 := fun h => ht_tr (h ▸ isAlgebraic_zero)
  have htinv_tr : Transcendental K t⁻¹ := fun halg => ht_tr (by simpa using halg.inv)
  have hE_eq : K⟮t⁻¹⟯ = K⟮t⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro w hw; rw [Set.mem_singleton_iff.mp hw]
      exact (K⟮t⟯).inv_mem (IntermediateField.mem_adjoin_simple_self K t)
    · rw [IntermediateField.adjoin_le_iff]
      intro w hw; rw [Set.mem_singleton_iff.mp hw]
      have hmem : (t⁻¹)⁻¹ ∈ K⟮t⁻¹⟯ := (K⟮t⁻¹⟯).inv_mem (IntermediateField.mem_adjoin_simple_self K t⁻¹)
      rwa [inv_inv] at hmem
  have hfin_inv : FiniteDimensional K⟮t⁻¹⟯ F := hE_eq.symm ▸ ‹FiniteDimensional K⟮t⟯ F›
  have hsep_inv : Algebra.IsSeparable K⟮t⁻¹⟯ F := hE_eq.symm ▸ ‹Algebra.IsSeparable K⟮t⟯ F›
  have h1 := hfinite_gt_one_of_le t ht_tr ‹_› ‹_› x
  have h2 := hfinite_gt_one_of_le t ht_tr ‹_› ‹_› x⁻¹
  have h3 := hfinite_gt_one_of_le t⁻¹ htinv_tr hfin_inv hsep_inv x
  have h4 := hfinite_gt_one_of_le t⁻¹ htinv_tr hfin_inv hsep_inv x⁻¹
  refine (((h1.union h2).union h3).union h4).subset fun p hp => ?_
  have hpx_ne : p.val x ≠ 1 := hp
  have hpx_gt_or_inv : 1 < p.val x ∨ 1 < p.val x⁻¹ := by
    rcases lt_or_gt_of_ne hpx_ne with hlt | hgt
    · right
      have hv0 : p.val x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      rw [map_inv₀]
      exact (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv0, hlt⟩)
    · exact Or.inl hgt
  by_cases hpt : p.val t ≤ 1
  · rcases hpx_gt_or_inv with h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hpt, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hpt, h⟩))
  · push Not at hpt
    have hptinv : p.val t⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hpt.le
    rcases hpx_gt_or_inv with h | h
    · exact Or.inl (Or.inr ⟨hptinv, h⟩)
    · exact Or.inr ⟨hptinv, h⟩

end ConstantFieldExtension

section MainReduction

lemma countable_subfield_model {K : Type*} [Field K] [IsAlgClosed K]
    {F : Type*} [Field F] [Algebra K F]
    {K₁ : Type*} [Field K₁] [Countable K₁] [IsAlgClosed K₁]
    [Algebra K₁ K] [Algebra K₁ F] [IsScalarTower K₁ K F]
    (h1 : H1) (h2 : H2)
    (hns : ¬ Function.Surjective (algebraMap K F))
    {S' : Submodule K F} {d : ℕ} (b : Fin d → F)
    (hpos : 0 < d) (hb0 : b ⟨0, hpos⟩ = 1)
    (hb_span : Submodule.span K (Set.range b) = S')
    (hadj_b : IntermediateField.adjoin K (Set.range b) = ⊤)
    (hS'2_span : (S' * S' : Submodule K F) =
      Submodule.span K (Set.range fun p : Fin d × Fin d => b p.1 * b p.2))
    (hS'_fin : Module.Finite K S')
    (hS'2_fin : Module.Finite K (S' * S' : Submodule K F))
    (hmul_le' : Module.finrank K (S' * S' : Submodule K F) + 4 ≤ 3 * Module.finrank K S')
    (hld : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → IntermediateField.adjoin K₁ (Set.range b)),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * algebraMap (IntermediateField.adjoin K₁ (Set.range b)) F (f i) = 0 →
      ∀ i, f i = 0) :
    let F₁ : IntermediateField K₁ F := IntermediateField.adjoin K₁ (Set.range b)
    IntermediateField.adjoin K (Set.range (algebraMap F₁ F)) = ⊤ ∧
    ∃ g₁ : ℕ, HasGenus K₁ F₁ g₁ ∧
      ∃ D₁ : Divisor K₁ F₁,
        Submodule.span K (algebraMap F₁ F '' (riemannRoch K₁ F₁ D₁ : Set F₁)) ≤ S' * S' ∧
        Module.Finite K₁ (riemannRoch K₁ F₁ D₁) ∧
        2 * Module.finrank K S' + g₁ ≤ Module.finrank K₁ (riemannRoch K₁ F₁ D₁) + 1 := by
  classical
  let F₁ : IntermediateField K₁ F := IntermediateField.adjoin K₁ (Set.range b)
  have hF₁_cnt : Countable F₁ := countable_adjoin_range b
  have halg_eq : ∀ c : K₁, algebraMap K₁ F c = algebraMap K F (algebraMap K₁ K c) := fun c =>
    IsScalarTower.algebraMap_apply K₁ K F c
  have hgen : IntermediateField.adjoin K (Set.range (algebraMap F₁ F)) = ⊤ := by
    rw [eq_top_iff, ← hadj_b, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin K _
      ⟨⟨b i, IntermediateField.subset_adjoin K₁ _ ⟨i, rfl⟩⟩, rfl⟩
  let b₁ : Fin d → F₁ := fun i => ⟨b i, IntermediateField.subset_adjoin K₁ _ ⟨i, rfl⟩⟩
  let S₁ : Submodule K₁ F₁ := Submodule.span K₁ (Set.range b₁)
  have hS₁_span : Submodule.span K (algebraMap F₁ F '' (S₁ : Set F₁)) = S' := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span K₁ (Set.range b₁) := hx
      refine Submodule.span_induction (p := fun (y : F₁) _ => (y : F) ∈ S') ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨i, rfl⟩
        exact hb_span ▸ Submodule.subset_span ⟨i, rfl⟩
      · exact zero_mem _
      · intro u v _ _ hu hv; exact add_mem hu hv
      · intro c u _ hu
        rw [SetLike.val_smul, Algebra.smul_def, halg_eq c, ← Algebra.smul_def]
        exact S'.smul_mem (algebraMap K₁ K c) hu
    · rw [← hb_span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b₁ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  have hS₁_mul_span : Submodule.span K (algebraMap F₁ F '' ((S₁ * S₁ : Submodule K₁ F₁) : Set F₁)) =
      S' * S' := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro u hu v hv
        have hu' : (u : F) ∈ S' := hS₁_span ▸ Submodule.subset_span ⟨u, hu, rfl⟩
        have hv' : (v : F) ∈ S' := hS₁_span ▸ Submodule.subset_span ⟨v, hv, rfl⟩
        exact Submodule.mul_mem_mul hu' hv'
      · intro u v hu hv
        exact add_mem hu hv
    · rw [hS'2_span, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Submodule.subset_span ⟨b₁ i * b₁ j,
        Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
  have hS₁_bc := span_baseChange_finrank hld S₁
  have hS₁_fin : Module.Finite K₁ S₁ := hS₁_bc.1.mp (by rw [hS₁_span]; exact hS'_fin)
  have hS₁_rank : Module.finrank K₁ S₁ = Module.finrank K S' := by
    have h := hS₁_bc.2 hS₁_fin
    rw [hS₁_span] at h
    exact h.symm
  have hS₁2_bc := span_baseChange_finrank hld (S₁ * S₁)
  have hS₁2_fin : Module.Finite K₁ (S₁ * S₁ : Submodule K₁ F₁) :=
    hS₁2_bc.1.mp (by rw [hS₁_mul_span]; exact hS'2_fin)
  have hS₁2_rank : Module.finrank K₁ (S₁ * S₁ : Submodule K₁ F₁) =
      Module.finrank K (S' * S' : Submodule K F) := by
    have h := hS₁2_bc.2 hS₁2_fin
    rw [hS₁_mul_span] at h
    exact h.symm
  have h1S₁ : (1 : F₁) ∈ S₁ := by
    have h1eq : (1 : F₁) = b₁ ⟨0, hpos⟩ := Subtype.ext hb0.symm
    rw [h1eq]
    exact Submodule.subset_span ⟨⟨0, hpos⟩, rfl⟩
  have hS₁_adjoin : IntermediateField.adjoin K₁ ((fun z : F₁ => (1 : F₁)⁻¹ * z) '' (S₁ : Set F₁)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let T : IntermediateField K₁ F :=
      (IntermediateField.adjoin K₁ ((fun z : F₁ => (1 : F₁)⁻¹ * z) '' (S₁ : Set F₁))).map F₁.val
    have hle : F₁ ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨b₁ i, ?_, rfl⟩
      exact IntermediateField.subset_adjoin K₁ _ ⟨b₁ i, Submodule.subset_span ⟨i, rfl⟩, by simp⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    have : y = x := Subtype.ext hyx
    rwa [← this]
  have hns₁ : ¬ Function.Surjective (algebraMap K₁ F₁) := by
    intro hsurj
    apply hns
    have htop_le : (⊤ : IntermediateField K F) ≤ ⊥ := by
      rw [← hadj_b, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hsurj (b₁ i)
      refine ⟨algebraMap K₁ K c, ?_⟩
      have hval := congrArg Subtype.val hc
      exact (halg_eq c).symm.trans hval
    intro z
    exact htop_le (show z ∈ (⊤ : IntermediateField K F) from trivial)
  have hrank₁ : Module.finrank K₁ (S₁ * S₁ : Submodule K₁ F₁) + 4 ≤ 3 * Module.finrank K₁ S₁ := by
    rw [hS₁2_rank, hS₁_rank]; exact hmul_le'
  obtain ⟨g₁, hg₁, D₁, hD₁_le, hD₁_rank⟩ :=
    apply_type0_model h1 h2 hns₁ S₁ hS₁_fin 1 h1S₁ one_ne_zero hS₁_adjoin hrank₁
  have hD₁_fin : Module.Finite K₁ (riemannRoch K₁ F₁ D₁) :=
    Module.Finite.of_injective (Submodule.inclusion hD₁_le) (Submodule.inclusion_injective hD₁_le)
  have hD₁_span_le : Submodule.span K (algebraMap F₁ F '' (riemannRoch K₁ F₁ D₁ : Set F₁)) ≤ S' * S' := by
    rw [← hS₁_mul_span]
    exact Submodule.span_mono (Set.image_mono hD₁_le)
  refine ⟨hgen, g₁, hg₁, D₁, hD₁_span_le, hD₁_fin, ?_⟩
  rwa [hS₁_rank] at hD₁_rank

lemma hasGenus_at_place_of_submodel {K : Type*} [Field K] [IsAlgClosed K]
    {F : Type*} [Field F] [Algebra K F]
    {d : ℕ} (b : Fin d → F)
    {K₀ K₁ : Type*} [Field K₀] [Field K₁] [IsAlgClosed K₀] [IsAlgClosed K₁]
    [Algebra K₀ K₁] [Algebra K₀ K] [Algebra K₁ K] [IsScalarTower K₀ K₁ K]
    [Algebra K₀ F] [IsScalarTower K₀ K F]
    [Algebra K₁ F] [IsScalarTower K₁ K F]
    (hld₀ : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → IntermediateField.adjoin K₀ (Set.range b)),
      LinearIndependent K₀ α →
      ∑ i, algebraMap K F (α i) * algebraMap (IntermediateField.adjoin K₀ (Set.range b)) F (f i) = 0 →
      ∀ i, f i = 0)
    (hld₁ : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → IntermediateField.adjoin K₁ (Set.range b)),
      LinearIndependent K₁ α →
      ∑ i, algebraMap K F (α i) * algebraMap (IntermediateField.adjoin K₁ (Set.range b)) F (f i) = 0 →
      ∀ i, f i = 0)
    (hgen₁ : IntermediateField.adjoin K
      (Set.range (algebraMap (IntermediateField.adjoin K₁ (Set.range b)) F)) = ⊤)
    (t₀ : IntermediateField.adjoin K₀ (Set.range b))
    (ht₀_tr : Transcendental K₀ t₀)
    [FiniteDimensional K₀⟮t₀⟯ (IntermediateField.adjoin K₀ (Set.range b))]
    [Algebra.IsSeparable K₀⟮t₀⟯ (IntermediateField.adjoin K₀ (Set.range b))]
    {g g₁ : ℕ}
    (hg₀ : HasGenus K₀ (IntermediateField.adjoin K₀ (Set.range b)) g)
    (hg₁ : HasGenus K₁ (IntermediateField.adjoin K₁ (Set.range b)) g₁)
    (p : Place K F)
    (π : IntermediateField.adjoin K₁ (Set.range b))
    (hπ0 : π ≠ 0) (hpπ : p.val (π : F) ≠ 1) :
    ∃ N : ℕ, ∀ m ≥ N,
      let R := riemannRoch K F (Finsupp.single p (m : ℤ))
      Module.Finite K R ∧ Module.finrank K R + g = m + 1 := by
  classical
  let F₀ : IntermediateField K₀ F := IntermediateField.adjoin K₀ (Set.range b)
  let F₁ : IntermediateField K₁ F := IntermediateField.adjoin K₁ (Set.range b)
  have hF01 : ∀ x : F₀, (x : F) ∈ F₁ := by
    intro x
    let Q : IntermediateField K₀ F :=
      { carrier := (F₁ : Set F)
        zero_mem' := F₁.zero_mem
        one_mem' := F₁.one_mem
        add_mem' := F₁.add_mem
        mul_mem' := F₁.mul_mem
        inv_mem' := fun {y} hy => F₁.inv_mem hy
        algebraMap_mem' := fun c => by
          change algebraMap K₀ F c ∈ F₁
          rw [IsScalarTower.algebraMap_apply K₀ K F, IsScalarTower.algebraMap_apply K₀ K₁ K,
            ← IsScalarTower.algebraMap_apply K₁ K F]
          exact F₁.algebraMap_mem (algebraMap K₀ K₁ c) }
    have hle : F₀ ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K₁ _ ⟨i, rfl⟩
    exact hle x.2
  let iF : F₀ →+* F₁ :=
    { toFun := fun x => ⟨x.1, hF01 x⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let : Algebra F₀ F₁ := RingHom.toAlgebra iF
  let : Algebra K₀ F₁ := RingHom.toAlgebra ((algebraMap K₁ F₁).comp (algebraMap K₀ K₁))
  have : IsScalarTower K₀ K₁ F₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K₀ F₀ F₁ := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap K₁ F (algebraMap K₀ K₁ c) = algebraMap K₀ F c
    rw [IsScalarTower.algebraMap_apply K₁ K F, ← IsScalarTower.algebraMap_apply K₀ K₁ K,
      ← IsScalarTower.algebraMap_apply K₀ K F])
  have hld₀₁ : ∀ (m : ℕ) (α : Fin m → K₁) (f : Fin m → F₀),
      LinearIndependent K₀ α →
      ∑ i, algebraMap K₁ F₁ (α i) * algebraMap F₀ F₁ (f i) = 0 → ∀ i, f i = 0 := by
    intro m α f hα hsum
    have hαK : LinearIndependent K₀ (fun i => algebraMap K₁ K (α i)) := by
      rw [Fintype.linearIndependent_iff] at hα ⊢
      intro c hc
      apply hα c
      apply (algebraMap K₁ K).injective
      rw [map_zero, map_sum]
      convert hc using 2 with i
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K₀ K₁ K]
    have hsumF : ∑ i, algebraMap K F (algebraMap K₁ K (α i)) * algebraMap F₀ F (f i) = 0 := by
      have hv := congrArg Subtype.val hsum
      rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at hv
      convert hv using 2 with i
      change algebraMap K F (algebraMap K₁ K (α i)) * (f i : F) = (algebraMap K₁ F₁ (α i) : F) * (f i : F)
      rw [← IsScalarTower.algebraMap_apply K₁ K F]
      rfl
    exact hld₀ m (fun i => algebraMap K₁ K (α i)) f hαK hsumF
  have hgen₀₁ : IntermediateField.adjoin K₁ (Set.range (algebraMap F₀ F₁)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let T : IntermediateField K₁ F :=
      (IntermediateField.adjoin K₁ (Set.range (algebraMap F₀ F₁))).map F₁.val
    have hle : F₁ ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨b i, IntermediateField.subset_adjoin K₁ _ ⟨i, rfl⟩⟩, ?_, rfl⟩
      exact IntermediateField.subset_adjoin K₁ _
        ⟨⟨b i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    have : y = x := Subtype.ext hyx
    rwa [← this]
  have hres₀ : ∀ (p₀ : Place K₀ F₀) (x : F₀), p₀.val x ≤ 1 →
      ∃ c : K₀, p₀.val (x - algebraMap K₀ F₀ c) < 1 :=
    residue_eq_const_of_trdeg_one ht₀_tr (Algebra.IsAlgebraic.of_finite K₀⟮t₀⟯ F₀)
  obtain ⟨p_ext₀₁, hp_inj₀₁, hp_res₀₁, hp_gauss₀₁, hp_class₀₁⟩ :=
    gauss_valuation_exists_unique hld₀₁ hgen₀₁ hres₀
  obtain ⟨ht₁_tr, hfin₁, hsep₁, _⟩ := baseChange_separating hld₀₁ hgen₀₁ ht₀_tr
  let t₁ : F₁ := algebraMap F₀ F₁ t₀
  have hg_eq : g₁ = g := by
    obtain ⟨p₀⟩ := hg₀.1
    obtain ⟨N₀, hN₀⟩ := hg₀.2 p₀
    obtain ⟨N₁, hN₁⟩ := hg₁.2 (p_ext₀₁ p₀)
    set M := max N₀ N₁
    have h0 := hN₀ M (le_max_left N₀ N₁)
    have h1 := hN₁ M (le_max_right N₀ N₁)
    have hbc := riemannRoch_baseChange hld₀₁ hgen₀₁ ht₀_tr p_ext₀₁ hp_inj₀₁ hp_res₀₁ hp_gauss₀₁
      hp_class₀₁ (Finsupp.single p₀ (M : ℤ))
    have hmap_single : (Finsupp.single p₀ (M : ℤ)).mapDomain p_ext₀₁ =
        Finsupp.single (p_ext₀₁ p₀) (M : ℤ) := Finsupp.mapDomain_single
    rw [hmap_single] at hbc
    have hrank_eq := hbc.2.2 h0.1
    have h0r : Module.finrank K₀ (riemannRoch K₀ F₀ (Finsupp.single p₀ (M : ℤ))) + g = M + 1 := h0.2
    have h1r : Module.finrank K₁ (riemannRoch K₁ F₁ (Finsupp.single (p_ext₀₁ p₀) (M : ℤ))) + g₁ = M + 1 := h1.2
    rw [hrank_eq] at h1r
    omega
  have hres₁ : ∀ (p₁ : Place K₁ F₁) (x : F₁), p₁.val x ≤ 1 →
      ∃ c : K₁, p₁.val (x - algebraMap K₁ F₁ c) < 1 :=
    residue_eq_const_of_trdeg_one ht₁_tr (Algebra.IsAlgebraic.of_finite K₁⟮t₁⟯ F₁)
  obtain ⟨p_ext₁, hp_inj₁, hp_res₁, hp_gauss₁, hp_class₁⟩ :=
    gauss_valuation_exists_unique hld₁ hgen₁ hres₁
  have hp_in_range : ∃ p₁ : Place K₁ F₁, p = p_ext₁ p₁ := by
    rcases hp_class₁ p with htriv | hex
    · exact absurd (htriv π hπ0) hpπ
    · exact hex
  obtain ⟨p₁, rfl⟩ := hp_in_range
  obtain ⟨N, hN⟩ := hg₁.2 p₁
  refine ⟨N, fun m hm => ?_⟩
  have hm₁ := hN m hm
  have hbc := riemannRoch_baseChange hld₁ hgen₁ ht₁_tr p_ext₁ hp_inj₁ hp_res₁ hp_gauss₁
    hp_class₁ (Finsupp.single p₁ (m : ℤ))
  have hmap_single : (Finsupp.single p₁ (m : ℤ)).mapDomain p_ext₁ =
      Finsupp.single (p_ext₁ p₁) (m : ℤ) := Finsupp.mapDomain_single
  rw [hmap_single] at hbc
  refine ⟨hbc.2.1.mpr hm₁.1, ?_⟩
  rw [hbc.2.2 hm₁.1, ← hg_eq]
  exact hm₁.2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_06822.main := by
  classical
  intro h1 h2 K _ _ F _ _ hns S hfin s hsS hs0 hS_adjoin hmul_le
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
  let d : ℕ := Module.finrank K S'
  obtain ⟨b, ⟨hpos, hb0⟩, _, hb_span⟩ := exists_basis_with_one S' h1S'
  have hadj_b : IntermediateField.adjoin K (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hS'_adjoin, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [← hb_span] at hx
    refine Submodule.span_induction (p := fun y _ => y ∈ IntermediateField.adjoin K (Set.range b))
      ?_ ?_ ?_ ?_ hx
    · intro y hy; exact IntermediateField.subset_adjoin K _ hy
    · exact zero_mem _
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro c x _ hx
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) hx
  have hS'2_span : (S' * S' : Submodule K F) =
      Submodule.span K (Set.range fun p : Fin d × Fin d => b p.1 * b p.2) := by
    apply le_antisymm
    · intro w hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro x hx y hy
        rw [← hb_span] at hx hy
        refine Submodule.span_induction (p := fun u _ =>
            u * y ∈ Submodule.span K (Set.range fun p : Fin d × Fin d => b p.1 * b p.2))
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          refine Submodule.span_induction (p := fun v _ =>
              b i * v ∈ Submodule.span K (Set.range fun p : Fin d × Fin d => b p.1 * b p.2))
            ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨(i, j), rfl⟩
          · rw [mul_zero]; exact zero_mem _
          · intro u v _ _ hu hv; rw [mul_add]; exact add_mem hu hv
          · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
        · rw [zero_mul]; exact zero_mem _
        · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv
        · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
      · intro x y hx hy; exact add_mem hx hy
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Submodule.mul_mem_mul (hb_span ▸ Submodule.subset_span ⟨i, rfl⟩)
        (hb_span ▸ Submodule.subset_span ⟨j, rfl⟩)
  have hS'2_fin : Module.Finite K (S' * S' : Submodule K F) := by
    rw [hS'2_span]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  have hmul_le' : Module.finrank K (S' * S' : Submodule K F) + 4 ≤ 3 * Module.finrank K S' := by
    rw [hS'2_rank, hS'_rank]; exact hmul_le
  have hker_fg : (RingHom.ker (MvPolynomial.aeval (R := K) b).toRingHom).FG :=
    IsNoetherian.noetherian _
  obtain ⟨G, hG⟩ := hker_fg
  let C₀_fin : Finset K := G.biUnion fun g => g.support.image fun μ => g.coeff μ
  let C₀ : Set K := (C₀_fin : Set K)
  have hC₀_cnt : C₀.Countable := C₀_fin.countable_toSet
  have hGK_of_sub : ∀ (L : Subfield K), C₀ ⊆ (L : Set K) →
      ∀ g ∈ G, ∀ μ : Fin d →₀ ℕ, g.coeff μ ∈ L := by
    intro L hCL g hg μ
    by_cases hμ : μ ∈ g.support
    · exact hCL (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨μ, hμ, rfl⟩⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]
      exact L.zero_mem
  obtain ⟨K₀, hC₀K₀, hK₀_cnt, hK₀_alg⟩ := exists_countable_algClosed_subfield C₀ hC₀_cnt
  let algK₀F : Algebra K₀ F :=
    { smul := (· • ·)
      algebraMap := (algebraMap K F).comp K₀.subtype
      commutes' := fun c x => mul_comm _ _
      smul_def' := fun c x => Algebra.smul_def (c : K) x }
  have towerK₀ : IsScalarTower K₀ K F := ⟨fun c x y => mul_smul (c : K) x y⟩
  let F₀ : IntermediateField K₀ F := IntermediateField.adjoin K₀ (Set.range b)
  have hld₀ : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → F₀),
      LinearIndependent K₀ α →
      ∑ i, algebraMap K F (α i) * algebraMap F₀ F (f i) = 0 → ∀ i, f i = 0 :=
    linearDisjoint_of_ker_generators b G hG K₀ (hGK_of_sub K₀ hC₀K₀) (fun _ => rfl)
  obtain ⟨hgen₀, g, hg₀, D₀, hD₀_span_le, hD₀_fin, hD₀_rank⟩ :=
    countable_subfield_model (K₁ := K₀) h1 h2 hns b hpos hb0 hb_span hadj_b hS'2_span
      hS'_fin hS'2_fin hmul_le' hld₀
  have hfg₀ : (⊤ : IntermediateField K₀ F₀).FG := by
    have htop_eq : (⊤ : IntermediateField K₀ F₀) =
        IntermediateField.adjoin K₀ (Finset.univ.image
          (fun i : Fin d => (⟨b i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩ : F₀)) : Set F₀) := by
      symm
      rw [eq_top_iff]
      intro x _
      let T : IntermediateField K₀ F :=
        (IntermediateField.adjoin K₀ (Finset.univ.image
          (fun i : Fin d => (⟨b i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩ : F₀)) : Set F₀)).map F₀.val
      have hle : F₀ ≤ T := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨b i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩, ?_, rfl⟩
        exact IntermediateField.subset_adjoin K₀ _
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      obtain ⟨y, hy, hyx⟩ := hle x.2
      have : y = x := Subtype.ext hyx
      rwa [← this]
    rw [htop_eq]
    exact ⟨Finset.univ.image _, rfl⟩
  have hns₀ : ¬ Function.Surjective (algebraMap K₀ F₀) := by
    intro hsurj
    apply hns
    have htop_le : (⊤ : IntermediateField K F) ≤ ⊥ := by
      rw [← hadj_b, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hsurj ⟨b i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
      exact ⟨(c : K), congrArg Subtype.val hc⟩
    intro z
    exact htop_le (show z ∈ (⊤ : IntermediateField K F) from trivial)
  obtain ⟨t₀, ht₀_tr, hfin₀, hsep₀⟩ :=
    exists_separating_transcendence_element_of_hasGenus hfg₀ hns₀ hg₀
  have hres₀ : ∀ (p₀ : Place K₀ F₀) (x : F₀), p₀.val x ≤ 1 →
      ∃ c : K₀, p₀.val (x - algebraMap K₀ F₀ c) < 1 :=
    residue_eq_const_of_trdeg_one ht₀_tr (Algebra.IsAlgebraic.of_finite K₀⟮t₀⟯ F₀)
  obtain ⟨p_ext₀, hp_inj₀, hp_res₀, hp_gauss₀, hp_class₀⟩ :=
    gauss_valuation_exists_unique hld₀ hgen₀ hres₀
  obtain ⟨htF_tr, hfinF, hsepF, _⟩ := baseChange_separating hld₀ hgen₀ ht₀_tr
  have hbc₀ := riemannRoch_baseChange hld₀ hgen₀ ht₀_tr p_ext₀ hp_inj₀ hp_res₀ hp_gauss₀
    hp_class₀ D₀
  let D' : Divisor K F := D₀.mapDomain p_ext₀
  have hD'_le : riemannRoch K F D' ≤ S' * S' := by
    rw [hbc₀.1]
    exact hD₀_span_le
  have hD'_rank : Module.finrank K (riemannRoch K F D') =
      Module.finrank K₀ (riemannRoch K₀ F₀ D₀) := hbc₀.2.2 hD₀_fin
  have hfin_s2 : {p : Place K F | p.val (s ^ 2) ≠ 1}.Finite :=
    finite_places_ne_one htF_tr (s ^ 2) (pow_ne_zero 2 hs0)
  let div_s2 : Divisor K F := Finsupp.ofSupportFinite
    (fun p => WithZero.log (p.val (s ^ 2)))
    (hfin_s2.subset fun p hp => by
      intro heq
      apply hp
      change WithZero.log (p.val (s ^ 2)) = 0
      rw [heq]
      exact WithZero.log_exp (0 : ℤ))
  let D : Divisor K F := D' + div_s2
  have hD_map : riemannRoch K F D = (riemannRoch K F D').map φ₂.toLinearMap := by
    ext z
    rw [mem_riemannRoch_iff]
    constructor
    · intro hz
      refine ⟨(s ^ 2)⁻¹ * z, (mem_riemannRoch_iff D' _).mpr fun p => ?_, ?_⟩
      · have hp := hz p
        have hs2_ne0 : p.val (s ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hs0)
        have hdiv : div_s2 p = WithZero.log (p.val (s ^ 2)) := rfl
        have hexp_eq : ((Multiplicative.ofAdd (D p) : Multiplicative ℤ) : ValueGroup) =
            ((Multiplicative.ofAdd (D' p) : Multiplicative ℤ) : ValueGroup) * p.val (s ^ 2) := by
          change WithZero.exp (D' p + div_s2 p) = WithZero.exp (D' p) * p.val (s ^ 2)
          rw [WithZero.exp_add, hdiv, WithZero.exp_log hs2_ne0]
        rw [hexp_eq] at hp
        rw [map_mul, map_inv₀]
        have hmul := mul_le_mul' (le_rfl : (p.val (s ^ 2))⁻¹ ≤ (p.val (s ^ 2))⁻¹) hp
        calc (p.val (s ^ 2))⁻¹ * p.val z
            ≤ (p.val (s ^ 2))⁻¹ * (((Multiplicative.ofAdd (D' p) : Multiplicative ℤ) : ValueGroup) * p.val (s ^ 2)) := hmul
          _ = ((Multiplicative.ofAdd (D' p) : Multiplicative ℤ) : ValueGroup) := by
              rw [mul_comm _ (p.val (s ^ 2)), ← mul_assoc, inv_mul_cancel₀ hs2_ne0, one_mul]
      · change s ^ 2 * ((s ^ 2)⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs0), one_mul]
    · rintro ⟨w, hw, rfl⟩ p
      have hwp := (mem_riemannRoch_iff D' w).mp hw p
      have hs2_ne0 : p.val (s ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hs0)
      change p.val (s ^ 2 * w) ≤ WithZero.exp (D' p + div_s2 p)
      rw [map_mul, WithZero.exp_add]
      have hdiv : WithZero.exp (div_s2 p) = p.val (s ^ 2) := WithZero.exp_log hs2_ne0
      rw [hdiv, mul_comm (p.val (s ^ 2))]
      exact mul_le_mul' hwp le_rfl
  have hD_le : riemannRoch K F D ≤ S * S := by
    rw [hD_map, ← hS'2_map]
    exact Submodule.map_mono hD'_le
  have hD_rank : Module.finrank K (riemannRoch K F D) =
      Module.finrank K (riemannRoch K F D') := by
    rw [hD_map]
    exact (φ₂.submoduleMap (riemannRoch K F D')).finrank_eq.symm
  have hQ_frac : ∀ z : F, ∃ P₁ P₂ : MvPolynomial (Fin d) K,
      MvPolynomial.aeval b P₂ ≠ 0 ∧ z = MvPolynomial.aeval b P₁ / MvPolynomial.aeval b P₂ := by
    intro z
    let Q : IntermediateField K F :=
      { carrier := {w : F | ∃ P₁ P₂ : MvPolynomial (Fin d) K,
          MvPolynomial.aeval b P₂ ≠ 0 ∧ w = MvPolynomial.aeval b P₁ / MvPolynomial.aeval b P₂}
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
          refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂, by rw [map_mul]; exact mul_ne_zero hc₁ hc₂, ?_⟩
          rw [hw₁, hw₂, map_add, map_mul, map_mul, map_mul]; field_simp
        mul_mem' := fun {w₁ w₂} ⟨a₁, c₁, hc₁, hw₁⟩ ⟨a₂, c₂, hc₂, hw₂⟩ => by
          refine ⟨a₁ * a₂, c₁ * c₂, by rw [map_mul]; exact mul_ne_zero hc₁ hc₂, ?_⟩
          rw [hw₁, hw₂, map_mul, map_mul]; ring
        inv_mem' := fun {w} ⟨a, c, hc, hw⟩ => by
          by_cases ha : MvPolynomial.aeval b a = 0
          · refine ⟨0, 1, by simp, ?_⟩; rw [hw, ha]; simp
          · refine ⟨c, a, ha, ?_⟩; rw [hw, inv_div]
        algebraMap_mem' := fun r => ⟨MvPolynomial.C r, 1, by simp, by simp⟩ }
    have hQtop : Q = ⊤ := by
      rw [eq_top_iff, ← hadj_b, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
    have hzQ : z ∈ Q := by rw [hQtop]; trivial
    exact hzQ
  have hHasGenus : HasGenus K F g := by
    refine ⟨hg₀.1.map p_ext₀, fun p => ?_⟩
    obtain ⟨π, hπ⟩ := p.property.1 (WithZero.exp (-1 : ℤ))
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hπ
      exact WithZero.coe_ne_zero hπ.symm
    have hπ_ne1 : p.val π ≠ 1 := by
      intro h1
      rw [hπ] at h1
      have h0 : (-1 : ℤ) = 0 := WithZero.exp_inj.mp h1
      omega
    obtain ⟨P₁, P₂, hP₂0, hπ_eq⟩ := hQ_frac π
    let C_P_fin : Finset K :=
      (P₁.support.image fun μ => P₁.coeff μ) ∪ (P₂.support.image fun μ => P₂.coeff μ)
    let C₁ : Set K := (K₀ : Set K) ∪ (C_P_fin : Set K)
    have hC₁_cnt : C₁.Countable := (Set.countable_coe_iff.mp hK₀_cnt).union C_P_fin.countable_toSet
    obtain ⟨K₁, hC₁K₁, hK₁_cnt, hK₁_alg⟩ := exists_countable_algClosed_subfield C₁ hC₁_cnt
    have hK01 : (K₀ : Set K) ⊆ (K₁ : Set K) := Set.subset_union_left.trans hC₁K₁
    have hC₀K₁ : C₀ ⊆ (K₁ : Set K) := hC₀K₀.trans hK01
    let algK₁F : Algebra K₁ F :=
      { smul := (· • ·)
        algebraMap := (algebraMap K F).comp K₁.subtype
        commutes' := fun c x => mul_comm _ _
        smul_def' := fun c x => Algebra.smul_def (c : K) x }
    have towerK₁ : IsScalarTower K₁ K F := ⟨fun c x y => mul_smul (c : K) x y⟩
    let iK : K₀ →+* K₁ := K₀.subtype.codRestrict K₁.toSubring fun x => hK01 x.2
    let algK₀K₁ : Algebra K₀ K₁ := RingHom.toAlgebra iK
    have towerK₀K₁K : IsScalarTower K₀ K₁ K := ⟨fun c y x => mul_assoc (c : K) (y : K) x⟩
    let F₁ : IntermediateField K₁ F := IntermediateField.adjoin K₁ (Set.range b)
    have hld₁ : ∀ (m : ℕ) (α : Fin m → K) (f : Fin m → F₁),
        LinearIndependent K₁ α →
        ∑ i, algebraMap K F (α i) * algebraMap F₁ F (f i) = 0 → ∀ i, f i = 0 :=
      linearDisjoint_of_ker_generators b G hG K₁ (hGK_of_sub K₁ hC₀K₁) (fun _ => rfl)
    obtain ⟨hgen₁, g₁, hg₁, _, _, _, _⟩ :=
      countable_subfield_model (K₁ := K₁) h1 h2 hns b hpos hb0 hb_span hadj_b hS'2_span
        hS'_fin hS'2_fin hmul_le' hld₁
    have haeval_in_F₁ : ∀ P : MvPolynomial (Fin d) K,
        (∀ μ ∈ P.support, P.coeff μ ∈ K₁) → MvPolynomial.aeval b P ∈ F₁ := by
      intro P hP
      rw [P.as_sum, map_sum]
      refine _root_.sum_mem fun μ hμ => ?_
      rw [MvPolynomial.aeval_monomial]
      have hc : algebraMap K F (P.coeff μ) ∈ F₁ := by
        have h1 : algebraMap K F (P.coeff μ) = algebraMap K₁ F ⟨P.coeff μ, hP μ hμ⟩ := rfl
        rw [h1]
        exact F₁.algebraMap_mem _
      refine F₁.mul_mem hc ?_
      refine _root_.prod_mem fun i _ => ?_
      exact pow_mem (IntermediateField.subset_adjoin K₁ (Set.range b) ⟨i, rfl⟩) (μ i)
    have hP₁_in : MvPolynomial.aeval b P₁ ∈ F₁ := haeval_in_F₁ P₁ fun μ hμ =>
      hC₁K₁ (Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨μ, hμ, rfl⟩))))
    have hP₂_in : MvPolynomial.aeval b P₂ ∈ F₁ := haeval_in_F₁ P₂ fun μ hμ =>
      hC₁K₁ (Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨μ, hμ, rfl⟩))))
    have hπ_in_F₁ : π ∈ F₁ := by
      rw [hπ_eq]
      exact F₁.div_mem hP₁_in hP₂_in
    exact hasGenus_at_place_of_submodel (K₀ := K₀) (K₁ := K₁) b hld₀ hld₁ hgen₁ t₀ ht₀_tr hg₀ hg₁ p
      ⟨π, hπ_in_F₁⟩ (fun h => hπ0 (congrArg Subtype.val h)) hπ_ne1
  refine ⟨g, hHasGenus, D, hD_le, ?_⟩
  rw [hD_rank, hD'_rank, ← hS'_rank]
  exact hD₀_rank

end MainReduction

end OMA.R_arxiv_2609_06822_R1
