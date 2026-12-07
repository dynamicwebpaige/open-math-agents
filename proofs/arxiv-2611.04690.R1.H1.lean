-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2611_04690_R1
import Mathlib

namespace OMA_H1_Aux

open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2611_04690 OMA.R_arxiv_2611_04690_R1
open scoped ZeroObject

section

lemma projective_submodule_fin_fun {R : Type} [CommRing R]
    (hhered : ∀ I : Ideal R, Module.Projective R I) :
    ∀ (n : ℕ) (L : Submodule R (Fin n → R)), Module.Projective R L := by
  intro n
  induction n with
  | zero =>
    intro L
    have hsub : Subsingleton L := ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    refine Module.Projective.of_lifting_property'' fun f _ => ⟨0, ?_⟩
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro L
    let π : L →ₗ[R] R := (LinearMap.proj (R := R) (0 : Fin (n + 1))).comp L.subtype
    let I : Ideal R := LinearMap.range π
    have : Module.Projective R I := hhered I
    let π' : L →ₗ[R] I := LinearMap.rangeRestrict π
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π' LinearMap.id
      (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩)
    let K : Submodule R L := LinearMap.ker π'
    let tail : L →ₗ[R] (Fin n → R) :=
      { toFun := fun x i => x.1 i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L' : Submodule R (Fin n → R) := Submodule.map tail K
    have : Module.Projective R L' := ih L'
    let toL' : K →ₗ[R] L' :=
      { toFun := fun k => ⟨tail k.1, Submodule.mem_map_of_mem k.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htoL'_bij : Function.Bijective toL' := by
      constructor
      · intro k₁ k₂ h
        have htail : ∀ i : Fin n, k₁.1.1 i.succ = k₂.1.1 i.succ := fun i =>
          congrArg (fun v : L' => v.1 i) h
        have hk₁0 : k₁.1.1 0 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp k₁.2)
        have hk₂0 : k₂.1.1 0 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp k₂.2)
        apply Subtype.ext
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ ?_ i
        · exact hk₁0.trans hk₂0.symm
        · exact htail
      · intro ⟨v, hv⟩
        obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.mp hv
        exact ⟨⟨k, hk⟩, rfl⟩
    let eK : K ≃ₗ[R] L' := LinearEquiv.ofBijective toL' htoL'_bij
    have : Module.Projective R K := Module.Projective.of_equiv' eK.symm
    let eSplit : (K × I) ≃ₗ[R] L :=
      { toFun := fun p => p.1.1 + σ p.2
        map_add' := fun p q => by
          change (p.1.1 + q.1.1) + σ (p.2 + q.2) = (p.1.1 + σ p.2) + (q.1.1 + σ q.2)
          rw [map_add]
          abel
        map_smul' := fun r p => by
          change r • p.1.1 + σ (r • p.2) = r • (p.1.1 + σ p.2)
          rw [map_smul, smul_add]
        invFun := fun x =>
          (⟨x - σ (π' x), by
            rw [LinearMap.mem_ker, map_sub]
            have h1 : π' (σ (π' x)) = π' x := LinearMap.congr_fun hσ (π' x)
            rw [h1, sub_self]⟩, π' x)
        left_inv := fun ⟨k, y⟩ => by
          have hπk : π' k.1 = 0 := LinearMap.mem_ker.mp k.2
          have hπσ : π' (σ y) = y := LinearMap.congr_fun hσ y
          have hπ : π' (k.1 + σ y) = y := by rw [map_add, hπk, hπσ, zero_add]
          apply Prod.ext
          · apply Subtype.ext
            dsimp
            rw [hπ, add_sub_cancel_right]
          · exact hπ
        right_inv := fun x => by
          dsimp
          exact sub_add_cancel x (σ (π' x)) }
    exact Module.Projective.of_equiv' eSplit

lemma isIso_of_cofan_other_zero {C : Type*} [Category* C] [HasZeroMorphisms C]
    {I : Type*} {X : I → C} {Y : C} {incl : ∀ j, X j ⟶ Y}
    (hY : IsColimit (Cofan.mk Y incl)) (j₀ : I) (hzero : ∀ j, j ≠ j₀ → IsZero (X j)) :
    IsIso (incl j₀) := by
  classical
  let proj : Y ⟶ X j₀ :=
    hY.desc (Cofan.mk (X j₀) fun j => if h : j = j₀ then eqToHom (congrArg X h) else 0)
  refine ⟨proj, ?_, ?_⟩
  · have hfac := hY.fac (Cofan.mk (X j₀) fun j => if h : j = j₀ then eqToHom (congrArg X h) else 0) ⟨j₀⟩
    simpa [proj] using hfac
  · refine hY.hom_ext fun ⟨j⟩ => ?_
    change incl j ≫ proj ≫ incl j₀ = incl j ≫ 𝟙 Y
    rw [Category.comp_id, ← Category.assoc]
    have hfac := hY.fac (Cofan.mk (X j₀) fun j => if h : j = j₀ then eqToHom (congrArg X h) else 0) ⟨j⟩
    dsimp [proj] at hfac ⊢
    rw [hfac]
    by_cases h : j = j₀
    · subst h
      simp
    · rw [dif_neg h, zero_comp]
      exact (hzero j h).eq_of_src _ _

lemma exists_two_term_complex_for_degree {R : Type} [CommRing R]
    (hhered : ∀ I : Ideal R, Module.Projective R I)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (m : ℤ)
    (hfin : Module.Finite R (K.homology m)) :
    ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ) (φ : C ⟶ K),
      (∀ k : ℤ, k ≠ m → IsZero (C.homology k)) ∧
      IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) m).map φ) := by
  classical
  have hprev : (ComplexShape.up ℤ).prev m = m - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (m - 1) + 1 = m; omega)
  have hnext : (ComplexShape.up ℤ).next m = m + 1 :=
    (ComplexShape.up ℤ).next_eq' rfl
  let S := K.sc' (m - 1) m (m + 1)
  let Hq := LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles
  let eH : K.homology m ≅ ModuleCat.of R Hq :=
    (HomologicalComplex.homologyFunctorIso' (ModuleCat.{0} R) (ComplexShape.up ℤ)
      (m - 1) m (m + 1) hprev hnext).app K ≪≫ S.moduleCatHomologyIso
  have : Module.Finite R Hq := Module.Finite.equiv eH.toLinearEquiv
  obtain ⟨G, hG⟩ := ‹Module.Finite R Hq›
  have hlift : ∀ g : G, ∃ x : LinearMap.ker S.g.hom, Submodule.Quotient.mk x = g.1 :=
    fun g => Submodule.Quotient.mk_surjective _ g.1
  choose zSub hzSub using hlift
  let r : ℕ := G.card
  let z : Fin r → K.X m := fun k => (zSub (G.equivFin.symm k)).1
  have hz_cyc : ∀ k : Fin r, (K.d m (m + 1)).hom (z k) = 0 := fun k =>
    LinearMap.mem_ker.mp (zSub (G.equivFin.symm k)).2
  let g : (Fin r → R) →ₗ[R] K.X m :=
    { toFun := fun c => ∑ k : Fin r, c k • z k
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hg_cyc : ∀ c : Fin r → R, (K.d m (m + 1)).hom (g c) = 0 := by
    intro c
    change (K.d m (m + 1)).hom (∑ k : Fin r, c k • z k) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hz_cyc k, smul_zero]
  let gCyc : (Fin r → R) →ₗ[R] LinearMap.ker S.g.hom :=
    { toFun := fun c => ⟨g c, hg_cyc c⟩
      map_add' := fun c₁ c₂ => Subtype.ext (g.map_add c₁ c₂)
      map_smul' := fun a c => Subtype.ext (g.map_smul a c) }
  let π : (Fin r → R) →ₗ[R] Hq := (Submodule.mkQ (LinearMap.range S.moduleCatToCycles)).comp gCyc
  have hπ_surj : Function.Surjective π := by
    intro q
    have hmem : q ∈ Submodule.span R (Set.range fun k : Fin r => (G.equivFin.symm k).1) := by
      have hr : Set.range (fun k : Fin r => (G.equivFin.symm k).1) = (G : Set Hq) := by
        ext v
        simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨k, hk⟩ => hk ▸ (G.equivFin.symm k).2, fun hv => ⟨G.equivFin ⟨v, hv⟩, by simp⟩⟩
      rw [hr, hG]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    rw [← hc]
    have hsum : gCyc c = ∑ k : Fin r, c k • zSub (G.equivFin.symm k) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      rfl
    change (Submodule.mkQ _) (gCyc c) = _
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Submodule.Quotient.mk (c k • zSub (G.equivFin.symm k)) = _
    rw [Submodule.Quotient.mk_smul, hzSub]
  let L : Submodule R (Fin r → R) := LinearMap.ker π
  have : Module.Projective R L := projective_submodule_fin_fun hhered r L
  have hL_cob : ∀ l : L, g l.1 ∈ LinearMap.range (K.d (m - 1) m).hom := by
    intro l
    have h0 : π l.1 = 0 := LinearMap.mem_ker.mp l.2
    have hmem : gCyc l.1 ∈ LinearMap.range S.moduleCatToCycles :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, congrArg Subtype.val hw⟩
  let gL : L →ₗ[R] LinearMap.range (K.d (m - 1) m).hom :=
    { toFun := fun l => ⟨g l.1, hL_cob l⟩
      map_add' := fun l₁ l₂ => Subtype.ext (g.map_add l₁.1 l₂.1)
      map_smul' := fun a l => Subtype.ext (g.map_smul a l.1) }
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (LinearMap.rangeRestrict (K.d (m - 1) m).hom) gL
    (fun ⟨_, ⟨w, rfl⟩⟩ => ⟨w, rfl⟩)
  have hh_apply : ∀ l : L, K.d (m - 1) m (h l) = g l.1 := fun l =>
    congrArg Subtype.val (LinearMap.congr_fun hh l)
  let Xobj (i : ℤ) : ModuleCat.{0} R :=
    if i = m - 1 then ModuleCat.of R L else if i = m then ModuleCat.of R (Fin r → R) else 0
  have hX_prev : Xobj (m - 1) = ModuleCat.of R L := if_pos rfl
  have hX_curr : Xobj m = ModuleCat.of R (Fin r → R) := by
    dsimp [Xobj]
    rw [if_neg (by omega), if_pos rfl]
  let dMap : Xobj (m - 1) ⟶ Xobj m :=
    eqToHom hX_prev ≫ ModuleCat.ofHom L.subtype ≫ eqToHom hX_curr.symm
  let C : CochainComplex (ModuleCat.{0} R) ℤ :=
    { X := Xobj
      d := fun i j => if h : i = m - 1 ∧ j = m then
          eqToHom (congrArg Xobj h.1) ≫ dMap ≫ eqToHom (congrArg Xobj h.2.symm)
        else 0
      shape := fun i j hij => by
        have hnot : ¬ (i = m - 1 ∧ j = m) := by
          rintro ⟨hi, hj⟩
          subst i; subst j
          exact hij (by change (m - 1) + 1 = m; omega)
        exact dif_neg hnot
      d_comp_d' := fun i j k hij hjk => by
        change i + 1 = j at hij
        change j + 1 = k at hjk
        by_cases h1 : i = m - 1 ∧ j = m
        · have h2 : ¬ (j = m - 1 ∧ k = m) := by omega
          rw [dif_neg h2, comp_zero]
        · rw [dif_neg h1, zero_comp] }
  let φf (i : ℤ) : C.X i ⟶ K.X i :=
    if h1 : i = m - 1 then
      eqToHom (congrArg Xobj h1) ≫ eqToHom hX_prev ≫ ModuleCat.ofHom (Y := K.X (m - 1)) h ≫
        eqToHom (congrArg K.X h1.symm)
    else if h2 : i = m then
      eqToHom (congrArg Xobj h2) ≫ eqToHom hX_curr ≫ ModuleCat.ofHom (Y := K.X m) g ≫
        eqToHom (congrArg K.X h2.symm)
    else 0
  let φ : C ⟶ K :=
    { f := φf
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases h1 : i = m - 1
        · have hj : j = m := by omega
          subst i; subst j
          have hne : ¬ (m = m - 1) := by omega
          dsimp only [C, φf]
          rw [dif_pos rfl, dif_pos ⟨rfl, rfl⟩, dif_neg hne, dif_pos rfl]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, dMap, Category.assoc]
          have hcancel : eqToHom hX_curr.symm ≫ eqToHom hX_curr = 𝟙 (ModuleCat.of R (Fin r → R)) :=
            eqToHom_trans _ _
          rw [← Category.assoc (eqToHom hX_curr.symm), hcancel, Category.id_comp]
          have hcancel2 : eqToHom hX_prev ≫ ModuleCat.ofHom (Y := K.X (m - 1)) h ≫ K.d (m - 1) m =
              eqToHom hX_prev ≫ ModuleCat.ofHom L.subtype ≫ ModuleCat.ofHom (Y := K.X m) g := by
            congr 1
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro l
            exact hh_apply l
          simpa [Category.assoc] using hcancel2
        · by_cases h2 : i = m
          · have hj : j = m + 1 := by omega
            subst i; subst j
            have hne1 : ¬ (m = m - 1 ∧ m + 1 = m) := by omega
            have hne2 : ¬ (m + 1 = m - 1) := by omega
            have hne3 : ¬ (m + 1 = m) := by omega
            dsimp only [C, φf]
            rw [dif_neg h1, dif_pos rfl, dif_neg hne1, dif_neg hne2, dif_neg hne3, zero_comp]
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
            have hzero : ModuleCat.ofHom (Y := K.X m) g ≫ K.d m (m + 1) = 0 := by
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro c
              exact hg_cyc c
            rw [hzero, comp_zero]
          · have hne1 : ¬ (i = m - 1 ∧ j = m) := fun h => h1 h.1
            dsimp only [C, φf]
            rw [dif_neg hne1, dif_neg h1, dif_neg h2, zero_comp, zero_comp] }
  refine ⟨C, φ, ?_, ?_⟩
  · intro k hk
    by_cases hk1 : k = m - 1
    · subst k
      have hprev1 : (ComplexShape.up ℤ).prev (m - 1) = m - 2 :=
        (ComplexShape.up ℤ).prev_eq' (by change (m - 2) + 1 = m - 1; omega)
      have hnext1 : (ComplexShape.up ℤ).next (m - 1) = m :=
        (ComplexShape.up ℤ).next_eq' (by change (m - 1) + 1 = m; omega)
      let S1 := C.sc' (m - 2) (m - 1) m
      let eH1 : C.homology (m - 1) ≅
          ModuleCat.of R (LinearMap.ker S1.g.hom ⧸ LinearMap.range S1.moduleCatToCycles) :=
        (HomologicalComplex.homologyFunctorIso' (ModuleCat.{0} R) (ComplexShape.up ℤ)
          (m - 2) (m - 1) m hprev1 hnext1).app C ≪≫ S1.moduleCatHomologyIso
      refine IsZero.of_iso ?_ eH1
      rw [ModuleCat.isZero_iff_subsingleton]
      have hker_sub : Subsingleton (LinearMap.ker S1.g.hom) := by
        refine subsingleton_of_forall_eq 0 fun ⟨x, hx⟩ => ?_
        apply Subtype.ext
        change x = 0
        have hS1g : S1.g = dMap := by
          change C.d (m - 1) m = dMap
          dsimp only [C]
          rw [dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        let x' : Xobj (m - 1) := x
        have hgx : dMap x' = 0 := by
          have h1 : S1.g x = 0 := LinearMap.mem_ker.mp hx
          rw [hS1g] at h1
          exact h1
        have hsub : (eqToHom hX_prev x' : L).1 = 0 := by
          have h1 : (eqToHom hX_curr) (dMap x') = 0 := by rw [hgx, map_zero]
          have h2 : dMap ≫ eqToHom hX_curr = eqToHom hX_prev ≫ ModuleCat.ofHom L.subtype := by
            dsimp only [dMap]
            rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          have h3 := congrArg (fun ψ : Xobj (m - 1) ⟶ ModuleCat.of R (Fin r → R) => ψ x') h2
          exact h3.symm.trans h1
        have hL0 : (eqToHom hX_prev x' : L) = 0 := Subtype.ext hsub
        have hback : (eqToHom hX_prev ≫ eqToHom hX_prev.symm) x' = x' := by
          rw [eqToHom_trans, eqToHom_refl]
          rfl
        change x' = 0
        rw [← hback]
        change (eqToHom hX_prev.symm) (eqToHom hX_prev x') = 0
        rw [hL0, map_zero]
      exact Submodule.Quotient.mk_surjective _ |>.subsingleton
    · have hXk : C.X k = 0 := by
        change Xobj k = 0
        dsimp [Xobj]
        rw [if_neg hk1, if_neg hk]
      let Sk := C.sc k
      refine IsZero.of_iso ?_ Sk.moduleCatHomologyIso
      rw [ModuleCat.isZero_iff_subsingleton]
      have hsubX2 : Subsingleton Sk.X₂ := by
        have hz : IsZero Sk.X₂ := by
          change IsZero (C.X k)
          rw [hXk]
          exact isZero_zero _
        exact ModuleCat.isZero_iff_subsingleton.mp hz
      have hker_sub : Subsingleton (LinearMap.ker Sk.g.hom) :=
        ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
      exact Submodule.Quotient.mk_surjective _ |>.subsingleton
  · have eIso := HomologicalComplex.homologyFunctorIso' (ModuleCat.{0} R) (ComplexShape.up ℤ)
      (m - 1) m (m + 1) hprev hnext
    have hnat : (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) m).map φ ≫
          eIso.hom.app K =
        eIso.hom.app C ≫
          (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) (m - 1) m (m + 1) ⋙
            ShortComplex.homologyFunctor (ModuleCat.{0} R)).map φ :=
      eIso.hom.naturality φ
    have hφm : φ.f m = eqToHom hX_curr ≫ ModuleCat.ofHom (Y := K.X m) g := by
      change φf m = _
      dsimp only [φf]
      rw [dif_neg (by omega), dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    have hCd_prev : C.d (m - 1) m = dMap := by
      dsimp only [C]
      rw [dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    have hCd_next : C.d m (m + 1) = 0 := by
      dsimp only [C]
      rw [dif_neg (by omega)]
    have hiso' : IsIso ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ)
        (m - 1) m (m + 1) ⋙ ShortComplex.homologyFunctor (ModuleCat.{0} R)).map φ) := by
      refine shortComplex_isIso_homologyMap_of_cycles _ ?_ ?_
      · intro z hz
        let zK : K.X m := z
        have hzK : (K.d m (m + 1)).hom zK = 0 := hz
        obtain ⟨c, hc⟩ := hπ_surj (Submodule.Quotient.mk ⟨zK, LinearMap.mem_ker.mpr hzK⟩)
        have hsub : (Submodule.Quotient.mk (gCyc c) : Hq) = Submodule.Quotient.mk ⟨zK, LinearMap.mem_ker.mpr hzK⟩ := hc
        rw [Submodule.Quotient.eq] at hsub
        obtain ⟨w, hw⟩ := hsub
        have hw' : K.d (m - 1) m w = g c - zK := congrArg Subtype.val hw
        refine ⟨eqToHom hX_curr.symm c, ?_, w, ?_⟩
        · change C.d m (m + 1) _ = 0
          rw [hCd_next]
          rfl
        · change K.d (m - 1) m w = φ.f m (eqToHom hX_curr.symm c) - zK
          rw [hφm]
          have h1 : (eqToHom hX_curr.symm ≫ eqToHom hX_curr ≫ ModuleCat.ofHom (Y := K.X m) g) c = g c := by
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            rfl
          change K.d (m - 1) m w = (eqToHom hX_curr.symm ≫ eqToHom hX_curr ≫ ModuleCat.ofHom (Y := K.X m) g) c - zK
          rw [h1]
          exact hw'
      · intro y _ ⟨w, hw⟩
        let yC : Xobj m := y
        let c : Fin r → R := eqToHom hX_curr yC
        have hgc : g c = φ.f m yC := by
          rw [hφm]
          rfl
        have hw' : (K.d (m - 1) m).hom w = g c := hw.trans hgc.symm
        have hcL : c ∈ L := by
          rw [LinearMap.mem_ker]
          change (Submodule.Quotient.mk (gCyc c) : Hq) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨w, Subtype.ext hw'⟩
        refine ⟨eqToHom hX_prev.symm ⟨c, hcL⟩, ?_⟩
        change C.d (m - 1) m (eqToHom hX_prev.symm ⟨c, hcL⟩) = yC
        rw [hCd_prev]
        have h1 : eqToHom hX_prev.symm ≫ dMap = ModuleCat.ofHom L.subtype ≫ eqToHom hX_curr.symm := by
          dsimp only [dMap]
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        have h1' := congrArg (fun ψ : ModuleCat.of R L ⟶ Xobj m => ψ ⟨c, hcL⟩) h1
        change (eqToHom hX_prev.symm ≫ dMap) ⟨c, hcL⟩ = yC
        rw [h1']
        change (eqToHom hX_curr.symm) c = yC
        have h2 : (eqToHom hX_curr ≫ eqToHom hX_curr.symm) yC = yC := by
          rw [eqToHom_trans, eqToHom_refl]
          rfl
        exact h2
    have hEq : (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) m).map φ =
        eIso.hom.app C ≫
          (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) (m - 1) m (m + 1) ⋙
            ShortComplex.homologyFunctor (ModuleCat.{0} R)).map φ ≫
          eIso.inv.app K := by
      calc (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) m).map φ
          = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) m).map φ ≫
              eIso.hom.app K) ≫ eIso.inv.app K := by
            rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
        _ = (eIso.hom.app C ≫
              (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ)
                (m - 1) m (m + 1) ⋙ ShortComplex.homologyFunctor (ModuleCat.{0} R)).map φ) ≫
              eIso.inv.app K := by rw [hnat]
        _ = _ := Category.assoc _ _ _
    rw [hEq]
    infer_instance

end

end OMA_H1_Aux

open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2611_04690 OMA.R_arxiv_2611_04690_R1 OMA_H1_Aux in
open scoped ZeroObject in
theorem OMA.solution : OMA.R_arxiv_2611_04690_R1.H1 := by
  classical
  intro R _ _ hhered W _ X ⟨⟨b, hb⟩, hXfin⟩ hXsupp
  let _ : HasDerivedCategory (ModuleCat.{0} R) := HasDerivedCategory.standard _
  let K := DerivedCategory.Q.objPreimage X
  let eK : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have hKfin : ∀ i : ℤ, Module.Finite R (K.homology i) := by
    intro i
    have eH : K.homology i ≅ cohomology X i :=
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i).symm.app K ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).mapIso eK
    have := hXfin i
    exact Module.Finite.equiv eH.symm.toLinearEquiv
  let I := { i : ℤ // b ≤ i }
  have hex : ∀ j : I, ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ) (φ : C ⟶ K),
      (∀ k : ℤ, k ≠ j.1 → IsZero (C.homology k)) ∧
      IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) j.1).map φ) :=
    fun j => exists_two_term_complex_for_degree hhered K j.1 (hKfin j.1)
  choose C φ hC_zero hφ_iso using hex
  let Φ : (∐ C) ⟶ K := Sigma.desc φ
  have hΦ_qi : QuasiIso Φ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) k).map Φ)
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) k
    have := homologicalComplex_homologyFunctor_preservesColimitsOfShape
      (C := ModuleCat.{0} R) (J := Discrete I) k
    obtain ⟨hHC⟩ := isColimit_cofan_of_mapCocone H (isColimitOfPreserves H (coproductIsCoproduct C))
    by_cases hk : b ≤ k
    · let j₀ : I := ⟨k, hk⟩
      have hι_iso : IsIso (H.map (Sigma.ι C j₀)) :=
        isIso_of_cofan_other_zero hHC j₀ fun j hne =>
          hC_zero j k (fun heq => hne (Subtype.ext heq.symm))
      have hcomp : H.map (Sigma.ι C j₀) ≫ H.map Φ = H.map (φ j₀) := by
        rw [← H.map_comp, Sigma.ι_desc]
      have : IsIso (H.map (φ j₀)) := hφ_iso j₀
      have : IsIso (H.map (Sigma.ι C j₀) ≫ H.map Φ) := hcomp ▸ inferInstance
      exact IsIso.of_isIso_comp_left (H.map (Sigma.ι C j₀)) (H.map Φ)
    · have hlt : k < b := not_le.mp hk
      have hK0 : IsZero (H.obj K) := by
        have hzX : IsZero (cohomology X k) := (DerivedCategory.isGE_iff X b).mp hb k hlt
        exact hzX.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) k).mapIso eK.symm ≪≫
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) k).app K).symm
      have hC0 : IsZero (H.obj (∐ C)) := by
        rw [IsZero.iff_id_eq_zero]
        refine hHC.hom_ext fun ⟨j⟩ => ?_
        change H.map (Sigma.ι C j) ≫ 𝟙 (H.obj (∐ C)) = H.map (Sigma.ι C j) ≫ 0
        rw [Category.comp_id, comp_zero]
        exact (hC_zero j k (by omega)).eq_of_src _ _
      exact ⟨0, hC0.eq_of_src _ _, hK0.eq_of_src _ _⟩
  have : IsIso (DerivedCategory.Q.map Φ) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Φ)).mpr hΦ_qi
  let eTot : DerivedCategory.Q.obj (∐ C) ≅ X := asIso (DerivedCategory.Q.map Φ) ≪≫ eK
  obtain ⟨hQcolim⟩ := derived_coproduct_isColimit C
  have hXcolim : Nonempty (IsColimit (Cofan.mk X (fun j : I => DerivedCategory.Q.map (Sigma.ι C j) ≫ eTot.hom))) :=
    ⟨IsColimit.ofIsoColimit hQcolim (Cocone.ext eTot fun ⟨j⟩ => rfl)⟩
  have hQC_zero : ∀ (j : I) (k : ℤ), k ≠ j.1 → IsZero (cohomology (DerivedCategory.Q.obj (C j)) k) :=
    fun j k hne => (hC_zero j k hne).of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) k).app (C j))
  have hQC_iso : ∀ j : I, cohomology (DerivedCategory.Q.obj (C j)) j.1 ≅ cohomology X j.1 := fun j =>
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j.1).app (C j) ≪≫
      asIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) j.1).map (φ j)) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j.1).symm.app K ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} R) j.1).mapIso eK
  have hAdm : IsAdmissible (fun j : I => DerivedCategory.Q.obj (C j)) := by
    refine ⟨⟨b, fun j => (DerivedCategory.isGE_iff _ b).mpr fun k hk => hQC_zero j k (by omega)⟩, fun k => ?_⟩
    refine Set.Subsingleton.finite fun j₁ hj₁ j₂ hj₂ => Subtype.ext ?_
    have h1 : k = j₁.1 := by by_contra hne; exact hj₁ (hQC_zero j₁ k hne)
    have h2 : k = j₂.1 := by by_contra hne; exact hj₂ (hQC_zero j₂ k hne)
    exact h1.symm.trans h2
  have hBS : ∀ j : I, IsBoundedSupported W (DerivedCategory.Q.obj (C j)) := by
    intro j
    refine ⟨⟨⟨b, (DerivedCategory.isGE_iff _ b).mpr fun k hk => hQC_zero j k (by omega)⟩, fun k => ?_⟩,
      fun k => ?_, ⟨j.1, (DerivedCategory.isLE_iff _ j.1).mpr fun k hk => hQC_zero j k (by omega)⟩⟩
    · by_cases hk : k = j.1
      · subst hk
        have := hXfin j.1
        exact Module.Finite.equiv (hQC_iso j).symm.toLinearEquiv
      · have : Subsingleton (cohomology (DerivedCategory.Q.obj (C j)) k) :=
          ModuleCat.isZero_iff_subsingleton.mp (hQC_zero j k hk)
        exact ⟨⟨∅, eq_top_iff.mpr fun x _ => (Subsingleton.elim x 0).symm ▸ Submodule.zero_mem _⟩⟩
    · by_cases hk : k = j.1
      · subst hk
        rw [support_eq_of_linearEquiv (hQC_iso j).toLinearEquiv]
        exact hXsupp j.1
      · intro p hp
        have : Subsingleton (cohomology (DerivedCategory.Q.obj (C j)) k) :=
          ModuleCat.isZero_iff_subsingleton.mp (hQC_zero j k hk)
        exact absurd hp (Module.notMem_support_iff'.mpr fun m => ⟨1, p.asIdeal.primeCompl.one_mem, Subsingleton.elim _ _⟩)
  intro S hS hgen
  exact hS.2.2.2.2 I (fun j => DerivedCategory.Q.obj (C j)) (fun j => hgen _ (hBS j))
    hAdm X (fun j => DerivedCategory.Q.map (Sigma.ι C j) ≫ eTot.hom) hXcolim
