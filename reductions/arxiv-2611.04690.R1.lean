-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2611_04690
import Mathlib

namespace OMA.R_arxiv_2611_04690_R1

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_arxiv_2611_04690
open scoped TensorProduct DirectSum ChangeOfRings ZeroObject

universe u

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (∀ I : Ideal R, Module.Projective R I) →
    ∀ (W : Set (PrimeSpectrum R)),
      (∀ p q : PrimeSpectrum R, p ∈ W → p.asIdeal ≤ q.asIdeal → q ∈ W) →
      ∀ X : Derived R, IsBelowFinite X → IsSupported W X → InGeneratedSubcategory W X

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (¬ ∀ I : Ideal R, Module.Projective R I) →
    ∀ (W : Set (PrimeSpectrum R)),
      (∀ p q : PrimeSpectrum R, p ∈ W → p.asIdeal ≤ q.asIdeal → q ∈ W) →
      ∀ X : Derived R, IsBelowFinite X → IsSupported W X →
        (¬ ∃ b : ℤ, ∀ i : ℤ, b < i → IsZero (cohomology X i)) →
        InGeneratedSubcategory W X

section Coproducts

lemma shortComplex_homologyFunctor_preservesColimitsOfShape
    {C : Type*} [Category* C] [Abelian C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) := by
  have : (colim : (J ⥤ C) ⥤ C).PreservesHomology :=
    Functor.preservesHomologyOfExact colim
  constructor
  intro F
  refine preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone F) ?_
  let S : ShortComplex (J ⥤ C) := (ShortComplex.functorEquivalence J C).inverse.obj F
  let τ : ∀ j : J, (evaluation J C).obj j ⟶ colim := fun j =>
    { app := fun G => colimit.ι G j
      naturality := fun G₁ G₂ φ => by
        dsimp
        exact (colimit.ι_map φ j).symm }
  let eObj : ∀ j : J, F.obj j ≅ S.map ((evaluation J C).obj j) := fun j =>
    (((ShortComplex.functorEquivalence J C).counitIso.app F).symm).app j
  let eF : F ⋙ ShortComplex.homologyFunctor C ≅ S.homology :=
    NatIso.ofComponents
      (fun j => ShortComplex.homologyMapIso (eObj j) ≪≫ S.mapHomologyIso ((evaluation J C).obj j))
      (fun {j₁ j₂} f => by
        change ShortComplex.homologyMap (F.map f) ≫
            (ShortComplex.homologyMapIso (eObj j₂)).hom ≫
              (S.mapHomologyIso ((evaluation J C).obj j₂)).hom =
          ((ShortComplex.homologyMapIso (eObj j₁)).hom ≫
            (S.mapHomologyIso ((evaluation J C).obj j₁)).hom) ≫ S.homology.map f
        have h := ShortComplex.homologyMap_mapNatTrans (S := S) ((evaluation J C).map f)
        have hcomp : F.map f ≫ (eObj j₂).hom = (eObj j₁).hom ≫ S.mapNatTrans ((evaluation J C).map f) :=
          (((ShortComplex.functorEquivalence J C).counitIso.app F).inv).naturality f
        have hhom := congrArg (ShortComplex.homologyFunctor C).map hcomp
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hhom
        change ShortComplex.homologyMap (F.map f) ≫ (ShortComplex.homologyMapIso (eObj j₂)).hom =
          (ShortComplex.homologyMapIso (eObj j₁)).hom ≫
            ShortComplex.homologyMap (S.mapNatTrans ((evaluation J C).map f)) at hhom
        rw [h] at hhom
        calc ShortComplex.homologyMap (F.map f) ≫
              (ShortComplex.homologyMapIso (eObj j₂)).hom ≫
                (S.mapHomologyIso ((evaluation J C).obj j₂)).hom
            = (ShortComplex.homologyMap (F.map f) ≫ (ShortComplex.homologyMapIso (eObj j₂)).hom) ≫
                (S.mapHomologyIso ((evaluation J C).obj j₂)).hom := by rw [Category.assoc]
          _ = ((ShortComplex.homologyMapIso (eObj j₁)).hom ≫
                (S.mapHomologyIso ((evaluation J C).obj j₁)).hom ≫
                  ((evaluation J C).map f).app S.homology ≫
                    (S.mapHomologyIso ((evaluation J C).obj j₂)).inv) ≫
                (S.mapHomologyIso ((evaluation J C).obj j₂)).hom := by
              rw [hhom]
          _ = ((ShortComplex.homologyMapIso (eObj j₁)).hom ≫
                (S.mapHomologyIso ((evaluation J C).obj j₁)).hom) ≫ S.homology.map f := by
              rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
                ← Category.assoc]
              rfl)
  let hcolim : IsColimit ((Cocone.precompose eF.hom).obj (colimit.cocone S.homology)) :=
    (IsColimit.precomposeHomEquiv eF _).symm (colimit.isColimit S.homology)
  let ePt : (ShortComplex.colimitCocone F).pt ≅ S.map colim :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ colimMap (F.whiskerLeft ShortComplex.π₁Toπ₂) =
          colimMap (F.whiskerLeft ShortComplex.π₁Toπ₂) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ colimMap (F.whiskerLeft ShortComplex.π₂Toπ₃) =
          colimMap (F.whiskerLeft ShortComplex.π₂Toπ₃) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  let cIso : (ShortComplex.homologyFunctor C).mapCocone (ShortComplex.colimitCocone F) ≅
      (Cocone.precompose eF.hom).obj (colimit.cocone S.homology) :=
    Cocone.ext (ShortComplex.homologyMapIso ePt ≪≫ S.mapHomologyIso colim) (fun j => by
      change ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
          (ShortComplex.homologyMapIso ePt).hom ≫ (S.mapHomologyIso colim).hom =
        ((ShortComplex.homologyMapIso (eObj j)).hom ≫
          (S.mapHomologyIso ((evaluation J C).obj j)).hom) ≫ colimit.ι S.homology j
      have h := ShortComplex.homologyMap_mapNatTrans (S := S) (τ j)
      have hcomp : (ShortComplex.colimitCocone F).ι.app j ≫ ePt.hom =
          (eObj j).hom ≫ S.mapNatTrans (τ j) := by
        ext
        · change colimit.ι (F ⋙ ShortComplex.π₁) j ≫ 𝟙 _ = 𝟙 _ ≫ colimit.ι (F ⋙ ShortComplex.π₁) j
          rw [Category.comp_id, Category.id_comp]
        · change colimit.ι (F ⋙ ShortComplex.π₂) j ≫ 𝟙 _ = 𝟙 _ ≫ colimit.ι (F ⋙ ShortComplex.π₂) j
          rw [Category.comp_id, Category.id_comp]
        · change colimit.ι (F ⋙ ShortComplex.π₃) j ≫ 𝟙 _ = 𝟙 _ ≫ colimit.ι (F ⋙ ShortComplex.π₃) j
          rw [Category.comp_id, Category.id_comp]
      have hhom := congrArg (ShortComplex.homologyFunctor C).map hcomp
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hhom
      change ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
            (ShortComplex.homologyMapIso ePt).hom =
          (ShortComplex.homologyMapIso (eObj j)).hom ≫ ShortComplex.homologyMap (S.mapNatTrans (τ j)) at hhom
      rw [h] at hhom
      calc ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
            (ShortComplex.homologyMapIso ePt).hom ≫ (S.mapHomologyIso colim).hom
          = (ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
              (ShortComplex.homologyMapIso ePt).hom) ≫ (S.mapHomologyIso colim).hom := by
            rw [Category.assoc]
        _ = ((ShortComplex.homologyMapIso (eObj j)).hom ≫
              (S.mapHomologyIso ((evaluation J C).obj j)).hom ≫
                (τ j).app S.homology ≫ (S.mapHomologyIso colim).inv) ≫
              (S.mapHomologyIso colim).hom := by
            rw [hhom]
        _ = ((ShortComplex.homologyMapIso (eObj j)).hom ≫
              (S.mapHomologyIso ((evaluation J C).obj j)).hom) ≫ colimit.ι S.homology j := by
            rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
              ← Category.assoc])
  exact IsColimit.ofIsoColimit hcolim cIso.symm

lemma homologicalComplex_shortComplexFunctor_preservesColimitsOfShape
    {C : Type*} [Category* C] [Abelian C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] (n : ℤ) :
    PreservesColimitsOfShape J (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n) := by
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_⟩
  · exact isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) _) hc
  · exact isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) _) hc
  · exact isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) _) hc

lemma homologicalComplex_homologyFunctor_preservesColimitsOfShape
    {C : Type*} [Category* C] [Abelian C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] (n : ℤ) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) := by
  have := shortComplex_homologyFunctor_preservesColimitsOfShape (C := C) (J := J)
  have := homologicalComplex_shortComplexFunctor_preservesColimitsOfShape (C := C) (J := J) n
  have := comp_preservesColimitsOfShape
    (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n)
    (ShortComplex.homologyFunctor C) (J := J)
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso C (ComplexShape.up ℤ) n).symm

lemma isColimit_cofan_of_mapCocone {C D : Type*} [Category* C] [Category* D]
    {I : Type*} {X : I → C} {Y : C} {incl : ∀ j, X j ⟶ Y}
    (F : C ⥤ D) (h : IsColimit (F.mapCocone (Cofan.mk Y incl))) :
    Nonempty (IsColimit (Cofan.mk (F.obj Y) (fun j => F.map (incl j)))) := by
  let e : Discrete.functor (fun j => F.obj (X j)) ≅ Discrete.functor X ⋙ F :=
    Discrete.natIso (fun ⟨j⟩ => Iso.refl _)
  let h' : IsColimit ((Cocone.precompose e.hom).obj (F.mapCocone (Cofan.mk Y incl))) :=
    (IsColimit.precomposeHomEquiv e _).symm h
  let cIso : (Cocone.precompose e.hom).obj (F.mapCocone (Cofan.mk Y incl)) ≅
      Cofan.mk (F.obj Y) (fun j => F.map (incl j)) :=
    Cocone.ext (Iso.refl _) (fun ⟨j⟩ => by simp [e])
  exact ⟨IsColimit.ofIsoColimit h' cIso⟩

lemma sigma_ι_comp_map {C : Type*} [Category* C] {I : Type*} {K L : I → C}
    [HasCoproduct K] [HasCoproduct L] (u : ∀ j, K j ⟶ L j) (j : I) :
    Sigma.ι K j ≫ Limits.Sigma.map u = u j ≫ Sigma.ι L j := by
  simp [Limits.Sigma.map]

lemma quasiIso_sigmaMap {R : Type u} [CommRing R] {I : Type u}
    {K L : I → CochainComplex (ModuleCat.{u} R) ℤ}
    (u : ∀ j, K j ⟶ L j) (hu : ∀ j, QuasiIso (u j)) :
    QuasiIso (Limits.Sigma.map u) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := homologicalComplex_homologyFunctor_preservesColimitsOfShape
    (C := ModuleCat.{u} R) (J := Discrete I) n
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n
  have h1' : IsColimit (H.mapCocone (Cofan.mk (∐ K) (Sigma.ι K))) :=
    isColimitOfPreserves H (coproductIsCoproduct K)
  have h2' : IsColimit (H.mapCocone (Cofan.mk (∐ L) (Sigma.ι L))) :=
    isColimitOfPreserves H (coproductIsCoproduct L)
  obtain ⟨h1⟩ := isColimit_cofan_of_mapCocone H h1'
  obtain ⟨h2⟩ := isColimit_cofan_of_mapCocone H h2'
  have hnat : ∀ j : I,
      H.map (Sigma.ι K j) ≫ H.map (Limits.Sigma.map u) = H.map (u j) ≫ H.map (Sigma.ι L j) := by
    intro j
    rw [← H.map_comp, ← H.map_comp, sigma_ι_comp_map]
  have hiso : ∀ j : I, IsIso (H.map (u j)) := fun j =>
    (quasiIsoAt_iff_isIso_homologyMap (u j) n).mp ((quasiIso_iff (u j)).mp (hu j) n)
  let c : Cofan (fun j => H.obj (L j)) :=
    Cofan.mk (H.obj (∐ K)) (fun j => inv (H.map (u j)) ≫ H.map (Sigma.ι K j))
  let invMap : H.obj (∐ L) ⟶ H.obj (∐ K) := h2.desc c
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · refine h1.hom_ext fun ⟨j⟩ => ?_
    change H.map (Sigma.ι K j) ≫ (H.map (Limits.Sigma.map u) ≫ invMap) =
      H.map (Sigma.ι K j) ≫ 𝟙 _
    rw [← Category.assoc, hnat j, Category.assoc]
    have hfac : H.map (Sigma.ι L j) ≫ invMap = inv (H.map (u j)) ≫ H.map (Sigma.ι K j) :=
      h2.fac c ⟨j⟩
    rw [hfac, IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine h2.hom_ext fun ⟨j⟩ => ?_
    change H.map (Sigma.ι L j) ≫ (invMap ≫ H.map (Limits.Sigma.map u)) =
      H.map (Sigma.ι L j) ≫ 𝟙 _
    have hfac : H.map (Sigma.ι L j) ≫ invMap = inv (H.map (u j)) ≫ H.map (Sigma.ι K j) :=
      h2.fac c ⟨j⟩
    rw [← Category.assoc, hfac, Category.assoc, hnat j, IsIso.inv_hom_id_assoc, Category.comp_id]

lemma derived_coproduct_isColimit {R : Type u} [CommRing R] {I : Type u}
    (K : I → CochainComplex (ModuleCat.{u} R) ℤ) :
    letI : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
    Nonempty (IsColimit (Cofan.mk (DerivedCategory.Q.obj (∐ K))
      (fun j => DerivedCategory.Q.map (Sigma.ι K j)))) := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let descFun (s : Cocone (Discrete.functor fun j => DerivedCategory.Q.obj (K j))) :
      DerivedCategory.Q.obj (∐ K) ⟶ s.pt := by
    let L := DerivedCategory.Q.objPreimage s.pt
    let eL : DerivedCategory.Q.obj L ≅ s.pt := DerivedCategory.Q.objObjPreimageIso s.pt
    have fac : ∀ j : I, ∃ (K' : CochainComplex (ModuleCat.{u} R) ℤ) (u : K' ⟶ K j)
        (_ : IsIso (DerivedCategory.Q.map u)) (g : K' ⟶ L),
        (s.ι.app (Discrete.mk j) : DerivedCategory.Q.obj (K j) ⟶ s.pt) ≫ eL.inv =
          inv (DerivedCategory.Q.map u) ≫ DerivedCategory.Q.map g :=
      fun j => DerivedCategory.right_fac ((s.ι.app (Discrete.mk j) : DerivedCategory.Q.obj (K j) ⟶ s.pt) ≫ eL.inv)
    let K' : I → CochainComplex (ModuleCat.{u} R) ℤ := fun j => (fac j).choose
    let u : ∀ j, K' j ⟶ K j := fun j => (fac j).choose_spec.choose
    have hu_iso : ∀ j, IsIso (DerivedCategory.Q.map (u j)) := fun j =>
      (fac j).choose_spec.choose_spec.choose
    let g : ∀ j, K' j ⟶ L := fun j =>
      (fac j).choose_spec.choose_spec.choose_spec.choose
    have hu_qi : QuasiIso (Limits.Sigma.map u) :=
      quasiIso_sigmaMap u (fun j => (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := u j)).mp (hu_iso j))
    have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map u)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map u)).mpr hu_qi
    exact inv (DerivedCategory.Q.map (Limits.Sigma.map u)) ≫ DerivedCategory.Q.map (Sigma.desc g) ≫ eL.hom
  refine ⟨{
    desc := descFun
    fac := fun s ⟨j⟩ => by
      dsimp only [Cofan.mk_pt, Cofan.mk_ι_app, Discrete.functor_obj_eq_as, descFun]
      let L := DerivedCategory.Q.objPreimage s.pt
      let eL : DerivedCategory.Q.obj L ≅ s.pt := DerivedCategory.Q.objObjPreimageIso s.pt
      have fac : ∀ k : I, ∃ (K' : CochainComplex (ModuleCat.{u} R) ℤ) (u : K' ⟶ K k)
          (_ : IsIso (DerivedCategory.Q.map u)) (g : K' ⟶ L),
          (s.ι.app (Discrete.mk k) : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv =
            inv (DerivedCategory.Q.map u) ≫ DerivedCategory.Q.map g :=
        fun k => DerivedCategory.right_fac ((s.ι.app (Discrete.mk k) : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv)
      let K' : I → CochainComplex (ModuleCat.{u} R) ℤ := fun k => (fac k).choose
      let u : ∀ k, K' k ⟶ K k := fun k => (fac k).choose_spec.choose
      have hu_iso : ∀ k, IsIso (DerivedCategory.Q.map (u k)) := fun k =>
        (fac k).choose_spec.choose_spec.choose
      let g : ∀ k, K' k ⟶ L := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose
      have hfac_eq : ∀ k, (s.ι.app (Discrete.mk k) : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv =
          inv (DerivedCategory.Q.map (u k)) ≫ DerivedCategory.Q.map (g k) := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose_spec
      have hu_qi : QuasiIso (Limits.Sigma.map u) :=
        quasiIso_sigmaMap u (fun k => (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := u k)).mp (hu_iso k))
      have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map u)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map u)).mpr hu_qi
      have hcomm : DerivedCategory.Q.map (u j) ≫ DerivedCategory.Q.map (Sigma.ι K j) =
          DerivedCategory.Q.map (Sigma.ι K' j) ≫ DerivedCategory.Q.map (Limits.Sigma.map u) := by
        rw [← Functor.map_comp, ← Functor.map_comp, sigma_ι_comp_map]
      have hswap : DerivedCategory.Q.map (Sigma.ι K j) ≫ inv (DerivedCategory.Q.map (Limits.Sigma.map u)) =
          inv (DerivedCategory.Q.map (u j)) ≫ DerivedCategory.Q.map (Sigma.ι K' j) := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, hswap, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (Sigma.ι K' j)),
        ← Functor.map_comp, Sigma.ι_desc, ← Category.assoc, ← hfac_eq j, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    uniq := fun s m hm => by
      let m' : DerivedCategory.Q.obj (∐ K) ⟶ s.pt := m
      set L := DerivedCategory.Q.objPreimage s.pt
      set eL : DerivedCategory.Q.obj L ≅ s.pt := DerivedCategory.Q.objObjPreimageIso s.pt
      set fac := fun k => DerivedCategory.right_fac ((s.ι.app ⟨k⟩ : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv)
      set K' : I → CochainComplex (ModuleCat.{u} R) ℤ := fun k => (fac k).choose
      set u : ∀ k, K' k ⟶ K k := fun k => (fac k).choose_spec.choose
      have hu_iso : ∀ k, IsIso (DerivedCategory.Q.map (u k)) := fun k =>
        (fac k).choose_spec.choose_spec.choose
      set g0 : ∀ k, K' k ⟶ L := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose
      have hfac_eq : ∀ k, (s.ι.app ⟨k⟩ : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv =
          inv (DerivedCategory.Q.map (u k)) ≫ DerivedCategory.Q.map (g0 k) := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose_spec
      have hu_qi : QuasiIso (Limits.Sigma.map u) :=
        quasiIso_sigmaMap u (fun k => (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := u k)).mp (hu_iso k))
      have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map u)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map u)).mpr hu_qi
      let d : DerivedCategory.Q.obj (∐ K) ⟶ s.pt :=
        inv (DerivedCategory.Q.map (Limits.Sigma.map u)) ≫ DerivedCategory.Q.map (Sigma.desc g0) ≫ eL.hom
      have hd : ∀ j : I, DerivedCategory.Q.map (Sigma.ι K j) ≫ d = s.ι.app ⟨j⟩ := by
        intro j
        have hcomm : DerivedCategory.Q.map (u j) ≫ DerivedCategory.Q.map (Sigma.ι K j) =
            DerivedCategory.Q.map (Sigma.ι K' j) ≫ DerivedCategory.Q.map (Limits.Sigma.map u) := by
          rw [← Functor.map_comp, ← Functor.map_comp, sigma_ι_comp_map]
        have hswap : DerivedCategory.Q.map (Sigma.ι K j) ≫ inv (DerivedCategory.Q.map (Limits.Sigma.map u)) =
            inv (DerivedCategory.Q.map (u j)) ≫ DerivedCategory.Q.map (Sigma.ι K' j) := by
          rw [IsIso.comp_inv_eq, Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
        dsimp [d]
        rw [← Category.assoc, hswap, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (Sigma.ι K' j)),
          ← Functor.map_comp, Sigma.ι_desc, ← Category.assoc, ← hfac_eq j, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      let Δ : DerivedCategory.Q.obj (∐ K) ⟶ DerivedCategory.Q.obj L := (m' - d) ≫ eL.inv
      suffices hΔ : Δ = 0 by
        have hsub : m' - d = 0 := by
          rw [← Category.comp_id (m' - d), ← eL.inv_hom_id, ← Category.assoc]
          change Δ ≫ eL.hom = 0
          rw [hΔ, Limits.zero_comp]
        exact sub_eq_zero.mp hsub
      obtain ⟨L', g, t, ht, hΔ_eq⟩ := DerivedCategory.left_fac Δ
      rw [hΔ_eq]
      suffices hg : DerivedCategory.Q.map g = 0 by rw [hg, Limits.zero_comp]
      have hιg : ∀ j : I, DerivedCategory.Q.map (Sigma.ι K j ≫ g) = 0 := by
        intro j
        have h1 : DerivedCategory.Q.map (Sigma.ι K j) ≫ Δ = 0 := by
          dsimp [Δ]
          rw [← Category.assoc, Preadditive.comp_sub, hd j]
          have hmj : DerivedCategory.Q.map (Sigma.ι K j) ≫ m' = s.ι.app ⟨j⟩ := hm ⟨j⟩
          rw [hmj, sub_self, Limits.zero_comp]
        rw [hΔ_eq, ← Category.assoc, ← Functor.map_comp] at h1
        exact (cancel_mono (inv (DerivedCategory.Q.map t))).mp (by simpa using h1)
      have hpre : ∀ j : I, ∃ (M : CochainComplex (ModuleCat.{u} R) ℤ) (v : M ⟶ K j),
          QuasiIso v ∧ Nonempty (Homotopy (v ≫ Sigma.ι K j ≫ g) 0) := by
        intro j
        have hqh : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (Sigma.ι K j ≫ g)) =
            DerivedCategory.Qh.map 0 := by
          have hnat := DerivedCategory.quotientCompQhIso_hom_naturality (Sigma.ι K j ≫ g)
          rw [hιg j, Limits.comp_zero] at hnat
          have h0 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (Sigma.ι K j ≫ g)) = 0 :=
            (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app L')).mp
              (hnat.trans Limits.zero_comp.symm)
          rw [h0, Functor.map_zero]
        rw [MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
          (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))] at hqh
        obtain ⟨M_h, v_h, hv_h, hcomp⟩ := hqh
        obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective M_h
        obtain ⟨v, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective v_h
        rw [Limits.comp_zero, ← Functor.map_comp] at hcomp
        have hv_qi : QuasiIso v := by
          rw [← DerivedCategory.isIso_Q_map_iff_quasiIso (φ := v)]
          have hv_iso : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map v)) :=
            (DerivedCategory.isIso_Qh_map_iff _).mpr hv_h
          have hnat := DerivedCategory.quotientCompQhIso_hom_naturality v
          have : DerivedCategory.Q.map v =
              (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app M ≫
              DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map v) ≫
              (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (K j) := by
            rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          rw [this]
          infer_instance
        exact ⟨M, v, hv_qi, (HomotopyCategory.quotient_map_eq_zero_iff _).mp hcomp⟩
      choose M v hv_qi hhom_ne using hpre
      let h : ∀ j, Homotopy (v j ≫ Sigma.ι K j ≫ g) 0 := fun j => Classical.choice (hhom_ne j)
      have hv_sum_qi : QuasiIso (Limits.Sigma.map v) := quasiIso_sigmaMap v hv_qi
      have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map v)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map v)).mpr hv_sum_qi
      have hc' : ∀ i : ℤ, IsColimit
          ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapCocone
            (Cofan.mk (∐ M) (Sigma.ι M))) := fun i =>
        isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i)
          (coproductIsCoproduct M)
      let hc : ∀ i : ℤ, IsColimit
          (Cofan.mk ((∐ M).X i) (fun j => (Sigma.ι M j).f i)) := fun i =>
        Classical.choice (isColimit_cofan_of_mapCocone _ (hc' i))
      let H_hom : ∀ i k : ℤ, (∐ M).X i ⟶ L'.X k := fun i k =>
        (hc i).desc (Cofan.mk (L'.X k) (fun j => (h j).hom i k))
      have hH_fac : ∀ (i k : ℤ) (j : I), (Sigma.ι M j).f i ≫ H_hom i k = (h j).hom i k := by
        intro i k j
        exact (hc i).fac (Cofan.mk (L'.X k) (fun j => (h j).hom i k)) ⟨j⟩
      let H_tot : Homotopy (Limits.Sigma.map v ≫ g) 0 :=
        { hom := H_hom
          zero := fun i k hrel => by
            refine (hc i).hom_ext fun ⟨j⟩ => ?_
            change (Sigma.ι M j).f i ≫ H_hom i k = (Sigma.ι M j).f i ≫ 0
            rw [hH_fac, (h j).zero i k hrel, Limits.comp_zero]
          comm := fun i => by
            refine (hc i).hom_ext fun ⟨j⟩ => ?_
            change (Sigma.ι M j).f i ≫ (Limits.Sigma.map v ≫ g).f i =
              (Sigma.ι M j).f i ≫ (dNext i H_hom + prevD i H_hom + (0 : (∐ M) ⟶ L').f i)
            have hlhs : (Sigma.ι M j).f i ≫ (Limits.Sigma.map v ≫ g).f i =
                (v j ≫ Sigma.ι K j ≫ g).f i := by
              have hcomp : Sigma.ι M j ≫ Limits.Sigma.map v ≫ g = v j ≫ Sigma.ι K j ≫ g := by
                rw [← Category.assoc, sigma_ι_comp_map, Category.assoc]
              exact congrArg (fun φ : M j ⟶ L' => φ.f i) hcomp
            rw [hlhs, (h j).comm i]
            simp only [HomologicalComplex.zero_f_apply, add_zero, Preadditive.comp_add]
            congr 1
            · change (M j).d i ((ComplexShape.up ℤ).next i) ≫ (h j).hom ((ComplexShape.up ℤ).next i) i =
                (Sigma.ι M j).f i ≫ ((∐ M).d i ((ComplexShape.up ℤ).next i) ≫ H_hom ((ComplexShape.up ℤ).next i) i)
              calc (M j).d i ((ComplexShape.up ℤ).next i) ≫ (h j).hom ((ComplexShape.up ℤ).next i) i
                  = (M j).d i ((ComplexShape.up ℤ).next i) ≫
                      ((Sigma.ι M j).f ((ComplexShape.up ℤ).next i) ≫ H_hom ((ComplexShape.up ℤ).next i) i) :=
                    congrArg ((M j).d i ((ComplexShape.up ℤ).next i) ≫ ·) (hH_fac ((ComplexShape.up ℤ).next i) i j).symm
                _ = ((M j).d i ((ComplexShape.up ℤ).next i) ≫ (Sigma.ι M j).f ((ComplexShape.up ℤ).next i)) ≫
                      H_hom ((ComplexShape.up ℤ).next i) i := (Category.assoc _ _ _).symm
                _ = ((Sigma.ι M j).f i ≫ (∐ M).d i ((ComplexShape.up ℤ).next i)) ≫
                      H_hom ((ComplexShape.up ℤ).next i) i :=
                    congrArg (· ≫ H_hom ((ComplexShape.up ℤ).next i) i)
                      ((Sigma.ι M j).comm i ((ComplexShape.up ℤ).next i)).symm
                _ = (Sigma.ι M j).f i ≫ ((∐ M).d i ((ComplexShape.up ℤ).next i) ≫
                      H_hom ((ComplexShape.up ℤ).next i) i) := Category.assoc _ _ _
            · change (h j).hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i =
                (Sigma.ι M j).f i ≫ (H_hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i)
              calc (h j).hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i
                  = ((Sigma.ι M j).f i ≫ H_hom i ((ComplexShape.up ℤ).prev i)) ≫ L'.d ((ComplexShape.up ℤ).prev i) i :=
                    congrArg (· ≫ L'.d ((ComplexShape.up ℤ).prev i) i) (hH_fac i ((ComplexShape.up ℤ).prev i) j).symm
                _ = (Sigma.ι M j).f i ≫ (H_hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i) :=
                    Category.assoc _ _ _ }
      have hq_zero : DerivedCategory.Q.map (Limits.Sigma.map v ≫ g) = 0 := by
        have h1 : (HomotopyCategory.quotient _ _).map (Limits.Sigma.map v ≫ g) = 0 :=
          (HomotopyCategory.quotient_map_eq_zero_iff _).mpr ⟨H_tot⟩
        have hnat := DerivedCategory.quotientCompQhIso_hom_naturality (Limits.Sigma.map v ≫ g)
        rw [h1, Functor.map_zero, Limits.zero_comp] at hnat
        exact (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (∐ M))).mp
          (hnat.symm.trans Limits.comp_zero.symm)
      rw [Functor.map_comp] at hq_zero
      exact (cancel_epi (DerivedCategory.Q.map (Limits.Sigma.map v))).mp
        (hq_zero.trans Limits.comp_zero.symm)
  }⟩

lemma homologyFunctor_preservesCoproduct {R : Type u} [CommRing R] {I : Type u}
    (X : I → Derived R) (Y : Derived R) (inclusion : ∀ j, X j ⟶ Y)
    (hY : Nonempty (IsColimit (Cofan.mk Y inclusion))) (n : ℤ) :
    letI : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
    Nonempty (IsColimit (Cofan.mk (cohomology Y n)
      (fun j => (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map (inclusion j)))) := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  obtain ⟨hYc⟩ := hY
  let K : I → CochainComplex (ModuleCat.{u} R) ℤ := fun j => DerivedCategory.Q.objPreimage (X j)
  let eX : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j := fun j =>
    DerivedCategory.Q.objObjPreimageIso (X j)
  obtain ⟨hQ⟩ := derived_coproduct_isColimit K
  let eNat : Discrete.functor (fun j => DerivedCategory.Q.obj (K j)) ≅ Discrete.functor X :=
    Discrete.natIso (fun ⟨j⟩ => eX j)
  let cY' : IsColimit ((Cocone.precompose eNat.hom).obj (Cofan.mk Y inclusion)) :=
    (IsColimit.precomposeHomEquiv eNat _).symm hYc
  let ePt : DerivedCategory.Q.obj (∐ K) ≅ Y :=
    hQ.coconePointUniqueUpToIso cY'
  have hePt : ∀ j : I, DerivedCategory.Q.map (Sigma.ι K j) ≫ ePt.hom = (eX j).hom ≫ inclusion j := by
    intro j
    exact hQ.comp_coconePointUniqueUpToIso_hom cY' ⟨j⟩
  have := homologicalComplex_homologyFunctor_preservesColimitsOfShape
    (C := ModuleCat.{u} R) (J := Discrete I) n
  let H_K := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n
  obtain ⟨hH⟩ := isColimit_cofan_of_mapCocone H_K
    (isColimitOfPreserves H_K (coproductIsCoproduct K))
  let H_D := DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
  let facIso := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n
  let eHNat : Discrete.functor (fun j => cohomology (X j) n) ≅
      Discrete.functor (fun j => (K j).homology n) :=
    Discrete.natIso (fun ⟨j⟩ => H_D.mapIso (eX j).symm ≪≫ facIso.app (K j))
  let hH' : IsColimit ((Cocone.precompose eHNat.hom).obj
      (Cofan.mk ((∐ K).homology n) (fun j => H_K.map (Sigma.ι K j)))) :=
    (IsColimit.precomposeHomEquiv eHNat _).symm hH
  let cIso : Cofan.mk (cohomology Y n) (fun j => H_D.map (inclusion j)) ≅
      (Cocone.precompose eHNat.hom).obj
        (Cofan.mk ((∐ K).homology n) (fun j => H_K.map (Sigma.ι K j))) :=
    Cocone.ext (H_D.mapIso ePt.symm ≪≫ facIso.app (∐ K)) (fun ⟨j⟩ => by
      change H_D.map (inclusion j) ≫ H_D.map ePt.inv ≫ facIso.hom.app (∐ K) =
        (H_D.map (eX j).inv ≫ facIso.hom.app (K j)) ≫ H_K.map (Sigma.ι K j)
      have h1 : H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) ≫ H_D.map ePt.hom =
          H_D.map (eX j).hom ≫ H_D.map (inclusion j) := by
        rw [← H_D.map_comp, ← H_D.map_comp, hePt j]
      have h2 : H_D.map (inclusion j) ≫ H_D.map ePt.inv =
          H_D.map (eX j).inv ≫ H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) := by
        have hstep1 : H_D.map (eX j).inv ≫ H_D.map (eX j).hom = 𝟙 _ := by
          rw [← H_D.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        have hstep2 : H_D.map ePt.hom ≫ H_D.map ePt.inv = 𝟙 _ := by
          rw [← H_D.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        calc H_D.map (inclusion j) ≫ H_D.map ePt.inv
            = (H_D.map (eX j).inv ≫ H_D.map (eX j).hom) ≫ H_D.map (inclusion j) ≫ H_D.map ePt.inv := by
              rw [hstep1, Category.id_comp]
          _ = H_D.map (eX j).inv ≫ (H_D.map (eX j).hom ≫ H_D.map (inclusion j)) ≫ H_D.map ePt.inv := by
              rw [Category.assoc, Category.assoc]
          _ = H_D.map (eX j).inv ≫ (H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) ≫ H_D.map ePt.hom) ≫
                H_D.map ePt.inv := by rw [← h1]
          _ = H_D.map (eX j).inv ≫ H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) ≫
                (H_D.map ePt.hom ≫ H_D.map ePt.inv) := by rw [Category.assoc]
          _ = H_D.map (eX j).inv ≫ H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) := by
              rw [hstep2, Category.comp_id]
      rw [← Category.assoc, h2, Category.assoc, Category.assoc]
      exact congrArg (H_D.map (eX j).inv ≫ ·)
        (DerivedCategory.homologyFunctorFactors_hom_naturality (Sigma.ι K j) n))
  exact ⟨IsColimit.ofIsoColimit hH' cIso.symm⟩

end Coproducts

section ReverseDirection

lemma module_finite_of_exact {R : Type u} [CommRing R] [IsNoetherianRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hex : Function.Exact f g)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have hrf : Module.Finite R (LinearMap.range f) := Module.Finite.range f
  have hker : Module.Finite R (LinearMap.ker g) := by
    rw [LinearMap.exact_iff.mp hex]
    exact hrf
  have hrg : Module.Finite R (LinearMap.range g) := inferInstance
  have hquot : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

lemma module_support_of_exact_subset {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hex : Function.Exact f g) :
    Module.support R B ⊆ Module.support R A ∪ Module.support R C := by
  intro p
  contrapose
  simp only [Set.mem_union, not_or, and_imp, Module.notMem_support_iff']
  intro hA hC b
  obtain ⟨r, hr, hgb⟩ := hC (g b)
  rw [← map_smul, hex] at hgb
  obtain ⟨a, ha⟩ := hgb
  obtain ⟨s, hs, hsa⟩ := hA a
  refine ⟨s * r, p.asIdeal.primeCompl.mul_mem hs hr, ?_⟩
  rw [mul_smul, ← ha, ← map_smul, hsa, map_zero]

lemma module_support_directSum_subset {R : Type u} [CommRing R]
    {I : Type u} [DecidableEq I] {M : I → Type u}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] :
    Module.support R (⨁ j, M j) ⊆ ⋃ j, Module.support R (M j) := by
  classical
  intro p
  contrapose
  simp only [Set.mem_iUnion, not_exists, Module.notMem_support_iff']
  intro hM v
  have hstep : ∀ j : I, ∃ r : R, r ∉ p.asIdeal ∧ r • v j = 0 := fun j => hM j (v j)
  choose r hr hr0 using hstep
  refine ⟨∏ j ∈ v.support, r j, p.asIdeal.primeCompl.prod_mem (fun j _ => hr j), ?_⟩
  ext j
  rw [DirectSum.smul_apply, DirectSum.zero_apply]
  by_cases hj : j ∈ v.support
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem r hj
    rw [hc, mul_comm, mul_smul, hr0 j, smul_zero]
  · rw [DFinsupp.notMem_support_iff.mp hj, smul_zero]

lemma module_finite_directSum_of_finite_support {R : Type u} [CommRing R]
    {I : Type u} [DecidableEq I] {M : I → Type u}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (hfin : ∀ j, Module.Finite R (M j))
    (hsupp : {j : I | ¬ Subsingleton (M j)}.Finite) :
    Module.Finite R (⨁ j, M j) := by
  classical
  let J : Finset I := hsupp.toFinset
  let φ : (∀ j : J, M j.1) →ₗ[R] (⨁ j, M j) :=
    { toFun := fun f => ∑ j : J, DirectSum.lof R I M j.1 (f j)
      map_add' := fun f g => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨fun j => v j.1, ?_⟩
    dsimp [φ]
    symm
    calc v = ∑ j ∈ v.support, DirectSum.lof R I M j (v j) := (DirectSum.sum_support_of v).symm
      _ = ∑ j ∈ J, DirectSum.lof R I M j (v j) := by
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            rw [Set.Finite.mem_toFinset]
            intro hsub
            exact DFinsupp.mem_support_iff.mp hj (Subsingleton.elim _ 0)
          · intro j _ hj
            rw [DFinsupp.notMem_support_iff.mp hj, map_zero]
      _ = ∑ j : J, DirectSum.lof R I M j.1 (v j.1) := (Finset.sum_coe_sort J _).symm
  have : ∀ j : J, Module.Finite R (M j.1) := fun j => hfin j.1
  exact Module.Finite.of_surjective φ hsurj

lemma reverse_direction {R : Type u} [CommRing R] [IsNoetherianRing R]
    (W : Set (PrimeSpectrum R)) (X : Derived R)
    (hX : InGeneratedSubcategory W X) :
    IsBelowFinite X ∧ IsSupported W X := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let S : ObjectProperty (Derived R) := fun Z => IsBelowFinite Z ∧ IsSupported W Z
  have hS_iso : S.IsClosedUnderIsomorphisms :=
    { of_iso := fun {A B} e ⟨⟨⟨b, hb⟩, hfin⟩, hsupp⟩ => by
        refine ⟨⟨⟨b, DerivedCategory.TStructure.t.isGE_of_iso e b⟩, ?_⟩, ?_⟩
        · intro i
          have := hfin i
          exact Module.Finite.equiv
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e).toLinearEquiv
        · intro i
          have hEq := (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e).toLinearEquiv).support_eq
          rw [← hEq]
          exact hsupp i }
  have hS_zero : S.ContainsZero := by
    refine ⟨⟨0, Limits.isZero_zero _, ?_⟩⟩
    refine ⟨⟨⟨0, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff]
      intro i _
      exact (Limits.isZero_zero _).of_iso
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapZeroObject)
    · intro i
      have h0 : IsZero (cohomology (0 : Derived R) i) :=
        (Limits.isZero_zero _).of_iso
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapZeroObject)
      have : Subsingleton (cohomology (0 : Derived R) i) := ModuleCat.subsingleton_of_isZero h0
      exact inferInstance
    · intro i
      have h0 : IsZero (cohomology (0 : Derived R) i) :=
        (Limits.isZero_zero _).of_iso
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapZeroObject)
      have : Subsingleton (cohomology (0 : Derived R) i) := ModuleCat.subsingleton_of_isZero h0
      rw [Module.support_eq_empty]
      exact Set.empty_subset W
  have hS_shift : S.IsStableUnderShift ℤ := by
    refine ⟨fun n => ⟨fun Z ⟨⟨⟨b, hb⟩, hfin⟩, hsupp⟩ => ?_⟩⟩
    refine ⟨⟨⟨b - n, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff] at hb ⊢
      intro i hi
      let e : cohomology ((shiftFunctor (Derived R) n).obj Z) i ≅ cohomology Z (n + i) :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app Z
      exact (hb (n + i) (by omega)).of_iso e
    · intro i
      let e : cohomology ((shiftFunctor (Derived R) n).obj Z) i ≅ cohomology Z (n + i) :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app Z
      have := hfin (n + i)
      exact Module.Finite.equiv e.symm.toLinearEquiv
    · intro i
      let e : cohomology ((shiftFunctor (Derived R) n).obj Z) i ≅ cohomology Z (n + i) :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app Z
      rw [e.toLinearEquiv.support_eq]
      exact hsupp (n + i)
  have hS_ext : S.IsTriangulatedClosed₂ := by
    refine ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨⟨⟨b₁, hb₁⟩, hfin₁⟩, hsupp₁⟩
        ⟨⟨⟨b₃, hb₃⟩, hfin₃⟩, hsupp₃⟩ => ?_
    refine ⟨⟨⟨min b₁ b₃, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff] at hb₁ hb₃ ⊢
      intro i hi
      have h1 : Subsingleton (cohomology T.obj₁ i) :=
        ModuleCat.subsingleton_of_isZero (hb₁ i (lt_of_lt_of_le hi (min_le_left b₁ b₃)))
      have h3 : Subsingleton (cohomology T.obj₃ i) :=
        ModuleCat.subsingleton_of_isZero (hb₃ i (lt_of_lt_of_le hi (min_le_right b₁ b₃)))
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (DerivedCategory.HomologySequence.exact₂ T hT i)
      have : Subsingleton (cohomology T.obj₂ i) := subsingleton_of_forall_eq 0 fun y => by
        have hy : ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map T.mor₂) y = 0 :=
          Subsingleton.elim _ 0
        obtain ⟨x, hx⟩ := (hex y).mp hy
        rw [← hx, Subsingleton.elim x 0, map_zero]
      exact ModuleCat.isZero_of_subsingleton _
    · intro i
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (DerivedCategory.HomologySequence.exact₂ T hT i)
      have := hfin₁ i
      have := hfin₃ i
      exact module_finite_of_exact hex
    · intro i
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (DerivedCategory.HomologySequence.exact₂ T hT i)
      exact (module_support_of_exact_subset hex).trans (Set.union_subset (hsupp₁ i) (hsupp₃ i))
  have hS_tri : S.IsTriangulated := ⟨⟩
  have hS_ret : S.IsStableUnderRetracts :=
    { of_retract := fun {A B} ret ⟨⟨⟨b, hb⟩, hfin⟩, hsupp⟩ => by
        have hsurj : ∀ i : ℤ, Function.Surjective
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map ret.r).hom := by
          intro i a
          refine ⟨((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map ret.i) a, ?_⟩
          have hr := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map ret.retract
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hr
          exact congrArg (fun f : cohomology A i ⟶ cohomology A i => f a) hr
        refine ⟨⟨⟨b, ?_⟩, ?_⟩, ?_⟩
        · rw [DerivedCategory.isGE_iff] at hb ⊢
          intro i hi
          have hsubB : Subsingleton (cohomology B i) := ModuleCat.subsingleton_of_isZero (hb i hi)
          have : Subsingleton (cohomology A i) := subsingleton_of_forall_eq 0 fun a => by
            obtain ⟨y, rfl⟩ := hsurj i a
            rw [Subsingleton.elim y 0, map_zero]
          exact ModuleCat.isZero_of_subsingleton _
        · intro i
          have := hfin i
          exact Module.Finite.of_surjective _ (hsurj i)
        · intro i
          exact (Module.support_subset_of_surjective _ (hsurj i)).trans (hsupp i) }
  have hS_rel : RelativelyLocalizing S := by
    refine ⟨fun _ h => h.1, hS_iso, hS_tri, hS_ret, ?_⟩
    intro I Z hSZ ⟨⟨b, hb⟩, hfin_supp⟩ Y incl hY
    classical
    refine ⟨⟨⟨b, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff]
      intro i hi
      obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct Z Y incl hY i
      let eIso : cohomology Y i ≅ ModuleCat.of R (⨁ j : I, cohomology (Z j) i) :=
        hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit (fun j => cohomology (Z j) i))
      have : ∀ j : I, Subsingleton (cohomology (Z j) i) := fun j =>
        ModuleCat.subsingleton_of_isZero ((DerivedCategory.isGE_iff (Z j) b).mp (hb j) i hi)
      have : Subsingleton (⨁ j : I, cohomology (Z j) i) := by
        refine subsingleton_of_forall_eq 0 fun v => ?_
        ext j
        exact Subsingleton.elim _ 0
      exact (ModuleCat.isZero_of_subsingleton _).of_iso eIso
    · intro i
      obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct Z Y incl hY i
      let eIso : cohomology Y i ≅ ModuleCat.of R (⨁ j : I, cohomology (Z j) i) :=
        hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit (fun j => cohomology (Z j) i))
      have hsupp' : {j : I | ¬ Subsingleton (cohomology (Z j) i)}.Finite := by
        refine (hfin_supp i).subset ?_
        intro j hj hzero
        exact hj (ModuleCat.subsingleton_of_isZero hzero)
      have := module_finite_directSum_of_finite_support (fun j => (hSZ j).1.2 i) hsupp'
      exact Module.Finite.equiv eIso.symm.toLinearEquiv
    · intro i
      obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct Z Y incl hY i
      let eIso : cohomology Y i ≅ ModuleCat.of R (⨁ j : I, cohomology (Z j) i) :=
        hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit (fun j => cohomology (Z j) i))
      rw [eIso.toLinearEquiv.support_eq]
      exact module_support_directSum_subset.trans (Set.iUnion_subset fun j => (hSZ j).2 i)
  exact hX S hS_rel (fun Y hY => ⟨hY.1, hY.2.1⟩)

end ReverseDirection

section SubringDescent

lemma countable_subring_closure {R : Type u} [CommRing R] {s : Set R}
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

lemma exists_countable_faithfullyFlat_subring {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S0 : Set R) (hS0 : S0.Countable) :
    ∃ (R0 : Type) (_ : CommRing R0) (_ : IsNoetherianRing R0) (f : R0 →+* R),
      Function.Injective f ∧ S0 ⊆ Set.range f ∧
      (letI : Algebra R0 R := f.toAlgebra; Module.FaithfullyFlat R0 R) := by
  classical
  have hsyz_fg : ∀ (l : ℕ) (a : Fin l → R),
      ∃ G : Finset (Fin l → R),
        Submodule.span R (G : Set (Fin l → R)) =
          LinearMap.ker (Fintype.linearCombination R a) := by
    intro l a
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination R a))
    exact ⟨G, hG⟩
  choose syzGen hsyzGen using hsyz_fg
  let memWit (l : ℕ) (a : Fin l → R) (b : R) : Fin l → R :=
    if h : b ∈ Ideal.span (Set.range a) then
      Classical.choose (Ideal.mem_span_range_iff_exists_fun.mp h)
    else 0
  have hmemWit : ∀ (l : ℕ) (a : Fin l → R) (b : R),
      b ∈ Ideal.span (Set.range a) → ∑ i : Fin l, memWit l a b i * a i = b := by
    intro l a b hb
    simp only [memWit, hb, dite_true]
    exact Classical.choose_spec (Ideal.mem_span_range_iff_exists_fun.mp hb)
  let step : Set R → Set R := fun T =>
    let A := Subring.closure T
    (A : Set R) ∪
    (⋃ (l : ℕ) (a : Fin l → A), ⋃ v ∈ syzGen l (fun i => (a i : R)), Set.range v) ∪
    (⋃ (l : ℕ) (a : Fin l → A) (b : A), Set.range (memWit l (fun i => (a i : R)) (b : R)))
  let T : ℕ → Set R := Nat.rec S0 (fun _ prev => step prev)
  have hT_cnt : ∀ n : ℕ, (T n).Countable := by
    intro n
    induction n with
    | zero => exact hS0
    | succ n ih =>
      have hAcl : (Subring.closure (T n) : Set R).Countable := countable_subring_closure ih
      have : Countable (Subring.closure (T n)) := hAcl.to_subtype
      refine (hAcl.union ?_).union ?_
      · refine Set.countable_iUnion fun l => Set.countable_iUnion fun a => ?_
        exact (syzGen l (fun i => (a i : R))).countable_toSet.biUnion fun v _ => Set.countable_range v
      · refine Set.countable_iUnion fun l => Set.countable_iUnion fun a => Set.countable_iUnion fun b => ?_
        exact Set.countable_range _
  have hT_mono : ∀ n : ℕ, (Subring.closure (T n) : Set R) ⊆ T (n + 1) := fun n =>
    Set.subset_union_left.trans Set.subset_union_left
  have hcl_mono : Monotone (fun n => Subring.closure (T n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    exact Subring.closure_mono (Subring.subset_closure.trans (hT_mono n))
  let B : Subring R := ⨆ n : ℕ, Subring.closure (T n)
  have hB_mem_iff : ∀ z : R, z ∈ B ↔ ∃ n : ℕ, z ∈ Subring.closure (T n) := fun z =>
    Subring.mem_iSup_of_directed hcl_mono.directed_le
  have hS0_B : S0 ⊆ (B : Set R) := fun z hz =>
    (hB_mem_iff z).mpr ⟨0, Subring.subset_closure hz⟩
  have hB_cnt : (B : Set R).Countable := by
    have hEq : (B : Set R) = ⋃ n : ℕ, (Subring.closure (T n) : Set R) := by
      ext z; simpa using hB_mem_iff z
    rw [hEq]
    exact Set.countable_iUnion fun n => countable_subring_closure (hT_cnt n)
  have : Countable B := hB_cnt.to_subtype
  have hfin_stage : ∀ {l : ℕ} (a : Fin l → B), ∃ n : ℕ, ∀ i : Fin l, (a i : R) ∈ Subring.closure (T n) := by
    intro l a
    have h1 : ∀ i : Fin l, ∃ n : ℕ, (a i : R) ∈ Subring.closure (T n) := fun i =>
      (hB_mem_iff (a i : R)).mp (a i).2
    choose ns hns using h1
    refine ⟨Finset.univ.sup ns, fun i => hcl_mono (Finset.le_sup (Finset.mem_univ i)) (hns i)⟩
  have hB_flat : Module.Flat B R := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} {a} {x} hx => ?_
    obtain ⟨n, hn⟩ := hfin_stage a
    let aA : Fin l → Subring.closure (T n) := fun i => ⟨(a i : R), hn i⟩
    have hx_ker : x ∈ LinearMap.ker (Fintype.linearCombination R (fun i => (aA i : R))) := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      simpa [Subring.smul_def, mul_comm, aA] using hx
    rw [← hsyzGen l (fun i => (aA i : R))] at hx_ker
    let G := syzGen l (fun i => (aA i : R))
    have hrangeG : (G : Set (Fin l → R)) = Set.range (fun k : Fin G.card => (G.equivFin.symm k).1) := by
      ext v
      simp only [Finset.mem_coe, Set.mem_range]
      constructor
      · intro hv
        exact ⟨G.equivFin ⟨v, hv⟩, by simp⟩
      · rintro ⟨k, rfl⟩
        exact (G.equivFin.symm k).2
    rw [hrangeG, Submodule.mem_span_range_iff_exists_fun] at hx_ker
    obtain ⟨c, hc⟩ := hx_ker
    have hv_mem_B : ∀ (k : Fin G.card) (i : Fin l), (G.equivFin.symm k).1 i ∈ B := by
      intro k i
      refine (hB_mem_iff _).mpr ⟨n + 1, Subring.subset_closure ?_⟩
      refine Or.inl (Or.inr ?_)
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨aA,
        Set.mem_iUnion.mpr ⟨(G.equivFin.symm k).1, Set.mem_iUnion.mpr ⟨(G.equivFin.symm k).2, ⟨i, rfl⟩⟩⟩⟩⟩
    refine ⟨G.card, fun i k => ⟨(G.equivFin.symm k).1 i, hv_mem_B k i⟩, c, ?_, ?_⟩
    · intro i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [← hi]
      refine Finset.sum_congr rfl fun k _ => ?_
      change c k * (G.equivFin.symm k).1 i = (G.equivFin.symm k).1 i * c k
      rw [mul_comm]
    · intro k
      apply Subtype.ext
      have hvk : (G.equivFin.symm k).1 ∈ LinearMap.ker (Fintype.linearCombination R (fun i => (aA i : R))) := by
        rw [← hsyzGen l (fun i => (aA i : R))]
        exact Submodule.subset_span (G.equivFin.symm k).2
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hvk
      simpa [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, mul_comm, aA] using hvk
  have hB_fg_contract : ∀ {l : ℕ} (a : Fin l → B) (b : B),
      (b : R) ∈ Ideal.span (Set.range (fun i => (a i : R))) →
      b ∈ Ideal.span (Set.range a) := by
    intro l a b hb
    obtain ⟨n1, hn1⟩ := hfin_stage a
    obtain ⟨n2, hn2⟩ := (hB_mem_iff (b : R)).mp b.2
    let n := max n1 n2
    let aA : Fin l → Subring.closure (T n) := fun i =>
      ⟨(a i : R), hcl_mono (le_max_left n1 n2) (hn1 i)⟩
    let bA : Subring.closure (T n) := ⟨(b : R), hcl_mono (le_max_right n1 n2) hn2⟩
    have hwit_mem : ∀ i : Fin l, memWit l (fun j => (aA j : R)) (bA : R) i ∈ B := by
      intro i
      refine (hB_mem_iff _).mpr ⟨n + 1, Subring.subset_closure ?_⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨aA,
        Set.mem_iUnion.mpr ⟨bA, ⟨i, rfl⟩⟩⟩⟩)
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun i => ⟨memWit l (fun j => (aA j : R)) (bA : R) i, hwit_mem i⟩, ?_⟩
    apply Subtype.ext
    simpa [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, aA, bA] using hmemWit l (fun j => (aA j : R)) (bA : R) hb
  have hB_ideal_fg_contract : ∀ J : Ideal B,
      J.FG ∧ (J.map B.subtype).comap B.subtype = J := by
    intro J
    have hmap_fg : (J.map B.subtype).FG := IsNoetherian.noetherian _
    obtain ⟨G0, hG0⟩ := hmap_fg
    have hG0_sub : ∀ x ∈ G0, ∃ U : Finset B, (U : Set B) ⊆ (J : Set B) ∧
        x ∈ Ideal.span (B.subtype '' (U : Set B)) := by
      intro x hx
      have hx_mem : x ∈ Ideal.span (B.subtype '' (J : Set B)) := by
        change x ∈ J.map B.subtype
        rw [← hG0]
        exact Ideal.subset_span hx
      obtain ⟨U_R, hU_sub, hU_mem⟩ := Submodule.mem_span_finite_of_mem_span hx_mem
      have hlift : ∀ y : U_R, ∃ b : B, b ∈ J ∧ (b : R) = y.1 := fun y => hU_sub y.2
      choose lift hliftJ hliftEq using hlift
      let U : Finset B := U_R.attach.image lift
      refine ⟨U, ?_, ?_⟩
      · intro b hb
        simp only [U, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hb
        obtain ⟨y, hy, rfl⟩ := hb
        exact hliftJ ⟨y, hy⟩
      · refine Ideal.span_mono ?_ hU_mem
        intro y hy
        exact ⟨lift ⟨y, hy⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), hliftEq ⟨y, hy⟩⟩
    choose U hU_sub hU_mem using hG0_sub
    let G : Finset B := G0.attach.biUnion (fun x => U x.1 x.2)
    have hG_sub : (G : Set B) ⊆ (J : Set B) := by
      intro b hb
      simp only [G, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hb
      obtain ⟨x, hx, hbx⟩ := hb
      exact hU_sub x hx hbx
    have hG_map : Ideal.span (Set.range (fun k : Fin G.card => ((G.equivFin.symm k).1 : R))) =
        J.map B.subtype := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        exact Ideal.mem_map_of_mem B.subtype (hG_sub (G.equivFin.symm k).2)
      · rw [← hG0, Ideal.span_le]
        intro x hx
        refine Ideal.span_mono ?_ (hU_mem x hx)
        rintro _ ⟨b, hb, rfl⟩
        have hbG : b ∈ G := Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hb⟩
        exact ⟨G.equivFin ⟨b, hbG⟩, by simp⟩
    have hJ_eq_span : J = Ideal.span (Set.range (fun k : Fin G.card => (G.equivFin.symm k).1)) := by
      refine le_antisymm ?_ ?_
      · intro b hb
        apply hB_fg_contract (fun k : Fin G.card => (G.equivFin.symm k).1) b
        rw [hG_map]
        exact Ideal.mem_map_of_mem B.subtype hb
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        exact hG_sub (G.equivFin.symm k).2
    refine ⟨?_, ?_⟩
    · rw [hJ_eq_span]
      exact Submodule.fg_span (Set.finite_range _)
    · refine le_antisymm ?_ Ideal.le_comap_map
      intro b hb
      rw [Ideal.mem_comap] at hb
      rw [hJ_eq_span]
      apply hB_fg_contract (fun k : Fin G.card => (G.equivFin.symm k).1) b
      rwa [hG_map]
  have hB_noeth : IsNoetherianRing B := ⟨fun J => (hB_ideal_fg_contract J).1⟩
  have hB_ff : Module.FaithfullyFlat B R := by
    refine ⟨fun m hm htop => ?_⟩
    have hmap_top : m.map B.subtype = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : R) ∈ (m • (⊤ : Submodule B R)) := htop.symm ▸ Submodule.mem_top
      rw [Ideal.smul_top_eq_map] at h1
      exact h1
    have hm_top : m = ⊤ := by
      rw [← (hB_ideal_fg_contract m).2, hmap_top, Ideal.comap_top]
    exact hm.ne_top hm_top
  have : Small.{0} B := small_of_injective (Countable.exists_injective_nat B).choose_spec
  let e : Shrink.{0} B ≃ B := (equivShrink.{0} B).symm
  let _ : CommRing (Shrink.{0} B) := e.commRing
  let eRing : Shrink.{0} B ≃+* B := e.ringEquiv
  let f : Shrink.{0} B →+* R := B.subtype.comp eRing.toRingHom
  have hf_inj : Function.Injective f := Subtype.val_injective.comp eRing.injective
  have hR0_noeth : IsNoetherianRing (Shrink.{0} B) :=
    isNoetherianRing_of_ringEquiv B eRing.symm
  have hS0_range : S0 ⊆ Set.range f := by
    intro x hx
    exact ⟨eRing.symm ⟨x, hS0_B hx⟩, by simp [f]⟩
  have hR0_ff : letI : Algebra (Shrink.{0} B) R := f.toAlgebra
      Module.FaithfullyFlat (Shrink.{0} B) R := by
    let _ : Algebra (Shrink.{0} B) R := f.toAlgebra
    let _ : Algebra (Shrink.{0} B) B := eRing.toRingHom.toAlgebra
    have : IsScalarTower (Shrink.{0} B) B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Module.FaithfullyFlat (Shrink.{0} B) B := by
      have : Module.Flat (Shrink.{0} B) B := by
        let linEq : (Shrink.{0} B) ≃ₗ[Shrink.{0} B] B :=
          { toFun := eRing
            invFun := eRing.symm
            map_add' := map_add eRing
            map_smul' := fun r x => by
              change eRing (r * x) = eRing r * eRing x
              exact map_mul eRing r x
            left_inv := eRing.symm_apply_apply
            right_inv := eRing.apply_symm_apply }
        have : Module.Free (Shrink.{0} B) B := Module.Free.of_equiv linEq
        exact inferInstance
      refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
      refine ⟨PrimeSpectrum.comap eRing.symm.toRingHom p, ?_⟩
      ext x
      simp [PrimeSpectrum.comap, RingHom.algebraMap_toAlgebra]
    exact Module.FaithfullyFlat.trans (Shrink.{0} B) B R
  exact ⟨Shrink.{0} B, inferInstance, hR0_noeth, f, hf_inj, hS0_range, hR0_ff⟩

lemma module_finite_of_faithfullyFlat_baseChange {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] [Algebra R0 R] [Module.FaithfullyFlat R0 R]
    {M : Type} [AddCommGroup M] [Module R0 M]
    (hfin : Module.Finite R (R ⊗[R0] M)) : Module.Finite R0 M := by
  classical
  obtain ⟨S, hS⟩ := hfin
  have hrep : ∀ z : R ⊗[R0] M, ∃ F : Finset M,
      z ∈ LinearMap.range (LinearMap.baseChange R (Submodule.span R0 (F : Set M)).subtype) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, ⟨0, map_zero _⟩⟩
    | tmul r m =>
      refine ⟨{m}, ⟨r ⊗ₜ ⟨m, Submodule.subset_span (Finset.mem_singleton_self m)⟩, rfl⟩⟩
    | add x y hx hy =>
      obtain ⟨Fx, a, ha⟩ := hx
      obtain ⟨Fy, b, hb⟩ := hy
      refine ⟨Fx ∪ Fy, ?_⟩
      let ix : Submodule.span R0 (Fx : Set M) →ₗ[R0] Submodule.span R0 ((Fx ∪ Fy : Finset M) : Set M) :=
        Submodule.inclusion (Submodule.span_mono (by simp))
      let iy : Submodule.span R0 (Fy : Set M) →ₗ[R0] Submodule.span R0 ((Fx ∪ Fy : Finset M) : Set M) :=
        Submodule.inclusion (Submodule.span_mono (by simp))
      refine ⟨LinearMap.baseChange R ix a + LinearMap.baseChange R iy b, ?_⟩
      rw [map_add, ← ha, ← hb]
      congr 1
      · exact LinearMap.congr_fun (LinearMap.baseChange_comp (R := R0) (A := R) _ _).symm a
      · exact LinearMap.congr_fun (LinearMap.baseChange_comp (R := R0) (A := R) _ _).symm b
  choose F hF using hrep
  let Ftot : Finset M := S.biUnion F
  let N : Submodule R0 M := Submodule.span R0 (Ftot : Set M)
  have hsurj : Function.Surjective (LinearMap.baseChange R N.subtype) := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hS, Submodule.span_le]
    intro z hz
    obtain ⟨a, ha⟩ := hF z
    let inc : Submodule.span R0 (F z : Set M) →ₗ[R0] N :=
      Submodule.inclusion (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem F hz)))
    refine ⟨LinearMap.baseChange R inc a, ?_⟩
    calc (LinearMap.baseChange R N.subtype) ((LinearMap.baseChange R inc) a)
        = (LinearMap.baseChange R (N.subtype.comp inc)) a :=
          (LinearMap.congr_fun (LinearMap.baseChange_comp (R := R0) (A := R) inc N.subtype) a).symm
      _ = (LinearMap.baseChange R (Submodule.span R0 (F z : Set M)).subtype) a := rfl
      _ = z := ha
  have hquot_zero : Subsingleton (R ⊗[R0] (M ⧸ N)) := by
    refine subsingleton_of_forall_eq 0 fun q => ?_
    have hex : Function.Exact (LinearMap.lTensor R N.subtype) (LinearMap.lTensor R N.mkQ) :=
      Module.Flat.lTensor_exact R (LinearMap.exact_subtype_mkQ N)
    have hq_surj : Function.Surjective (LinearMap.lTensor R N.mkQ) :=
      LinearMap.lTensor_surjective R (Submodule.mkQ_surjective N)
    obtain ⟨w, rfl⟩ := hq_surj q
    obtain ⟨u, hu⟩ := hsurj w
    change LinearMap.lTensor R N.mkQ w = 0
    rw [← hu]
    exact (hex _).mpr ⟨u, rfl⟩
  have hsub_quot : Subsingleton (M ⧸ N) :=
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := R0) (B := R) (M ⧸ N)).subsingleton
  have hN_top : N = ⊤ := eq_top_iff.mpr fun m _ =>
    (Submodule.Quotient.mk_eq_zero N).mp (Subsingleton.elim (Submodule.Quotient.mk m) 0)
  exact ⟨⟨Ftot, hN_top⟩⟩

lemma mem_support_baseChange_iff {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] [Algebra R0 R] [Module.Flat R0 R]
    {M : Type} [AddCommGroup M] [Module R0 M] (p : PrimeSpectrum R) :
    p ∈ Module.support R (R ⊗[R0] M) ↔
      PrimeSpectrum.comap (algebraMap R0 R) p ∈ Module.support R0 M := by
  let q : PrimeSpectrum R0 := PrimeSpectrum.comap (algebraMap R0 R) p
  constructor
  · contrapose
    simp only [Module.notMem_support_iff']
    intro hq z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, p.asIdeal.primeCompl.one_mem, smul_zero 1⟩
    | tmul r m =>
      obtain ⟨s, hs, hsm⟩ := hq m
      refine ⟨algebraMap R0 R s, hs, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def,
        TensorProduct.smul_tmul, hsm, TensorProduct.tmul_zero]
    | add x y hx hy =>
      obtain ⟨rx, hrx, hx0⟩ := hx
      obtain ⟨ry, hry, hy0⟩ := hy
      refine ⟨rx * ry, p.asIdeal.primeCompl.mul_mem hrx hry, ?_⟩
      rw [smul_add, mul_smul rx ry y, hy0, smul_zero, add_zero, mul_comm rx ry,
        mul_smul ry rx x, hx0, smul_zero]
  · contrapose
    intro hp hq
    have hsub_loc : Subsingleton (LocalizedModule p.asIdeal.primeCompl (R ⊗[R0] M)) :=
      (Module.notMem_support_iff.mp hp)
    have : p.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
    let _ : Algebra (Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver q.asIdeal p.asIdeal
    have : IsLocalHom (algebraMap (Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact Localization.isLocalHom_localRingHom q.asIdeal p.asIdeal (algebraMap R0 R) rfl
    have : Module.FaithfullyFlat (Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    let Rp := Localization.AtPrime p.asIdeal
    let Rq := Localization.AtPrime q.asIdeal
    let Mq := LocalizedModule q.asIdeal.primeCompl M
    let T := Rp ⊗[Rq] Mq
    have hunit : ∀ s : p.asIdeal.primeCompl, IsUnit (algebraMap R (Module.End R T) s) := by
      intro s
      obtain ⟨u, hu⟩ := IsLocalization.map_units Rp s
      let invMap : Module.End R T :=
        { toFun := fun z => (↑u⁻¹ : Rp) • z
          map_add' := fun x y => smul_add _ x y
          map_smul' := fun r z => by
            dsimp
            rw [← algebraMap_smul Rp r, smul_comm, algebraMap_smul Rp r] }
      refine isUnit_iff_exists.mpr ⟨invMap, ?_, ?_⟩
      · ext z
        change s.1 • ((↑u⁻¹ : Rp) • z) = z
        rw [← algebraMap_smul Rp s.1, ← hu, ← mul_smul, Units.mul_inv, one_smul]
      · ext z
        change (↑u⁻¹ : Rp) • (s.1 • z) = z
        rw [← algebraMap_smul Rp s.1, ← hu, ← mul_smul, Units.inv_mul, one_smul]
    let g0 : (R ⊗[R0] M) →ₗ[R0] T :=
      TensorProduct.lift
        { toFun := fun r =>
            { toFun := fun m => (algebraMap R Rp r) ⊗ₜ[Rq] (LocalizedModule.mk m 1)
              map_add' := fun m₁ m₂ => by
                rw [← TensorProduct.tmul_add]
                congr 1
                rw [LocalizedModule.mk_add_mk]
                simp
              map_smul' := fun a m => by
                dsimp
                have hsmul : LocalizedModule.mk (a • m) (1 : q.asIdeal.primeCompl) =
                    (algebraMap R0 Rq a) • LocalizedModule.mk m 1 := by
                  rw [algebraMap_smul Rq a, LocalizedModule.smul'_mk]
                rw [hsmul, TensorProduct.tmul_smul, algebraMap_smul Rq a] }
          map_add' := fun r₁ r₂ => by
            ext m
            simp [map_add, TensorProduct.add_tmul]
          map_smul' := fun a r => by
            ext m
            dsimp
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R0 R Rp,
              IsScalarTower.algebraMap_apply R0 Rq Rp, ← Algebra.smul_def,
              TensorProduct.smul_tmul', algebraMap_smul Rq a] }
    let g : (R ⊗[R0] M) →ₗ[R] T :=
      { toFun := g0
        map_add' := g0.map_add
        map_smul' := fun r z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul r' m =>
            rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply]
            change (algebraMap R Rp (r * r')) ⊗ₜ[Rq] LocalizedModule.mk m 1 =
              r • ((algebraMap R Rp r') ⊗ₜ[Rq] LocalizedModule.mk m 1)
            rw [map_mul, ← algebraMap_smul Rp r, TensorProduct.smul_tmul', smul_eq_mul]
          | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
    let φ : LocalizedModule p.asIdeal.primeCompl (R ⊗[R0] M) →ₗ[R] T :=
      LocalizedModule.lift p.asIdeal.primeCompl g hunit
    have hφ_surj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top, ← top_le_iff]
      intro z _
      induction z using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
      | tmul rp mq =>
        induction rp using Localization.induction_on with
        | H rs =>
          rcases rs with ⟨r, s⟩
          induction mq using LocalizedModule.induction_on with
          | h m t =>
            have hft : algebraMap R0 R t.1 ∈ p.asIdeal.primeCompl := t.2
            let st : p.asIdeal.primeCompl := ⟨s.1 * algebraMap R0 R t.1, p.asIdeal.primeCompl.mul_mem s.2 hft⟩
            refine ⟨LocalizedModule.mk (r ⊗ₜ[R0] m) st, ?_⟩
            have hact : (algebraMap R (Module.End R T) st.1) (φ (LocalizedModule.mk (r ⊗ₜ[R0] m) st)) =
                (algebraMap R (Module.End R T) st.1) (Localization.mk r s ⊗ₜ[Rq] LocalizedModule.mk m t) := by
              have hlhs : (algebraMap R (Module.End R T) st.1) (φ (LocalizedModule.mk (r ⊗ₜ[R0] m) st)) =
                  g (r ⊗ₜ[R0] m) := by
                rw [LocalizedModule.lift_mk]
                exact congrArg (fun f : Module.End R T => f (g (r ⊗ₜ[R0] m))) (hunit st).mul_val_inv
              rw [hlhs]
              have hg_tmul : g (r ⊗ₜ[R0] m) = (algebraMap R Rp r) ⊗ₜ[Rq] (LocalizedModule.mk m 1) := rfl
              rw [hg_tmul]
              have hrhs : (algebraMap R (Module.End R T) st.1) (Localization.mk r s ⊗ₜ[Rq] LocalizedModule.mk m t) =
                  (algebraMap R Rp (s.1 * algebraMap R0 R t.1)) •
                    (Localization.mk r s ⊗ₜ[Rq] LocalizedModule.mk m t) := by
                change st.1 • (Localization.mk r s ⊗ₜ[Rq] LocalizedModule.mk m t) = _
                rw [← algebraMap_smul Rp st.1]
              rw [hrhs, map_mul, mul_smul, TensorProduct.smul_tmul',
                ← IsScalarTower.algebraMap_apply R0 R Rp,
                IsScalarTower.algebraMap_apply R0 Rq Rp,
                algebraMap_smul Rp ((algebraMap R0 Rq) t.1),
                TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
              have h1 : (algebraMap R Rp s.1) * Localization.mk r s = algebraMap R Rp r := by
                rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
                simpa [mul_comm] using (IsLocalization.mk'_mul_cancel_left (M := p.asIdeal.primeCompl) r s)
              have h2 : (algebraMap R0 Rq t.1) • LocalizedModule.mk m t = LocalizedModule.mk m 1 := by
                rw [algebraMap_smul Rq t.1, LocalizedModule.smul'_mk]
                exact (LocalizedModule.mk_eq (S := q.asIdeal.primeCompl)).mpr ⟨1, by simp [Submonoid.smul_def]⟩
              rw [h1, h2]
            have hinj := ((Module.End.isUnit_iff _).mp (hunit st)).1
            exact hinj hact
    have hT_sub : Subsingleton T := hφ_surj.subsingleton
    have hMq_sub : Subsingleton Mq :=
      (Module.FaithfullyFlat.tensorProduct_mk_injective (A := Rq) (B := Rp) Mq).subsingleton
    exact (Module.notMem_support_iff.mpr hMq_sub) hq

lemma extendScalars_preservesFiniteLimits_and_colimits {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] (f : R0 →+* R)
    (hflat : letI : Algebra R0 R := f.toAlgebra; Module.Flat R0 R) :
    (ModuleCat.extendScalars.{0, u, 0} f).Additive ∧
    PreservesFiniteLimits (ModuleCat.extendScalars.{0, u, 0} f) ∧
    PreservesFiniteColimits (ModuleCat.extendScalars.{0, u, 0} f) := by
  let _ : Algebra R0 R := f.toAlgebra
  have hadd : (ModuleCat.extendScalars.{0, u, 0} f).Additive :=
    { map_add := fun {X Y} g₁ g₂ => by
        apply ModuleCat.ExtendScalars.hom_ext
        intro x
        change (1 : R) ⊗ₜ[R0] (g₁ x + g₂ x) = (1 : R) ⊗ₜ[R0] g₁ x + (1 : R) ⊗ₜ[R0] g₂ x
        exact TensorProduct.tmul_add _ _ _ }
  have hex : ∀ S : ShortComplex (ModuleCat.{0} R0), S.Exact →
      (S.map (ModuleCat.extendScalars.{0, u, 0} f)).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact R hS
  have hfin := ((Functor.exact_tfae (ModuleCat.extendScalars.{0, u, 0} f)).out 1 3).mp hex
  exact ⟨hadd, hfin.1, hfin.2⟩

lemma extendScalars_preservesCoproduct {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] (f : R0 →+* R)
    {I : Type} (M : I → ModuleCat.{0} R0) (Y : ModuleCat.{0} R0)
    (incl : ∀ j, M j ⟶ Y) (hY : IsColimit (Cofan.mk Y incl)) :
    Nonempty (IsColimit (Cofan.mk ((ModuleCat.extendScalars.{0, u, 0} f).obj Y)
      (fun j : ULift.{u} I => (ModuleCat.extendScalars.{0, u, 0} f).map (incl j.down)))) := by
  classical
  let U := ModuleCat.uliftFunctor.{u, 0} (R := R0)
  let F0 := ModuleCat.extendScalars.{0, u, 0} f
  let Fu := ModuleCat.extendScalars.{0, u, u} f
  have hAdj : Fu ⊣ ModuleCat.restrictScalars.{u, 0, u} f :=
    ModuleCat.extendRestrictScalarsAdj.{0, 0, u} f
  have : Fu.IsLeftAdjoint := hAdj.isLeftAdjoint
  let eDir : Y ≅ ModuleCat.of R0 (⨁ j : I, M j) :=
    hY.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit M)
  have heDir : ∀ j : I, incl j ≫ eDir.hom = ModuleCat.ofHom (DirectSum.lof R0 I (fun j => M j) j) :=
    fun j => hY.comp_coconePointUniqueUpToIso_hom (ModuleCat.coproductCoconeIsColimit M) ⟨j⟩
  let hUColim : IsColimit (Cofan.mk (U.obj Y) (fun j : ULift.{u} I => U.map (incl j.down))) :=
    { desc := fun s =>
        ModuleCat.ofHom (X := U.obj Y) (Y := s.pt)
          (((DirectSum.toModule R0 I s.pt fun j =>
              (s.ι.app ⟨ULift.up j⟩).hom.comp ULift.moduleEquiv.symm.toLinearMap).comp
            eDir.hom.hom).comp ULift.moduleEquiv.toLinearMap)
      fac := fun s ⟨⟨j⟩⟩ => by
        ext ⟨m⟩
        change DirectSum.toModule R0 I s.pt
          (fun k => (s.ι.app ⟨ULift.up k⟩).hom.comp ULift.moduleEquiv.symm.toLinearMap)
          (eDir.hom (incl j m)) = s.ι.app ⟨ULift.up j⟩ (ULift.up m)
        have hj : eDir.hom (incl j m) = DirectSum.lof R0 I (fun k => M k) j m :=
          congrArg (fun φ : M j ⟶ ModuleCat.of R0 (⨁ k, M k) => φ m) (heDir j)
        rw [hj, DirectSum.toModule_lof]
        rfl
      uniq := fun s g hg => by
        ext ⟨y⟩
        have hy : y = eDir.inv (eDir.hom y) :=
          (congrArg (fun φ : Y ⟶ Y => φ y) eDir.hom_inv_id).symm
        rw [hy]
        set v : ⨁ j : I, M j := eDir.hom y
        induction v using DirectSum.induction_on with
        | zero =>
          change g.hom (ULift.up (eDir.inv 0)) =
            DirectSum.toModule R0 I s.pt _ (eDir.hom (eDir.inv 0))
          rw [map_zero, map_zero, map_zero]
          exact map_zero g.hom
        | add v₁ v₂ ih₁ ih₂ =>
          change g.hom (ULift.up (eDir.inv (v₁ + v₂))) =
            DirectSum.toModule R0 I s.pt _ (eDir.hom (eDir.inv (v₁ + v₂)))
          have hL : g.hom (ULift.up (eDir.inv (v₁ + v₂))) =
              g.hom (ULift.up (eDir.inv v₁)) + g.hom (ULift.up (eDir.inv v₂)) := by
            rw [map_add]
            exact map_add g.hom (ULift.up (eDir.inv v₁)) (ULift.up (eDir.inv v₂))
          rw [hL, map_add, map_add, map_add, ih₁, ih₂]
          rfl
        | of j m =>
          have hj : eDir.inv (DirectSum.of (fun k => M k) j m) = incl j m := by
            have h1 : ModuleCat.ofHom (DirectSum.lof R0 I (fun k => M k) j) ≫ eDir.inv = incl j := by
              rw [← heDir j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
            exact congrArg (fun φ : M j ⟶ Y => φ m) h1
          rw [hj]
          have h2 : eDir.hom (incl j m) = DirectSum.lof R0 I (fun k => M k) j m :=
            congrArg (fun φ : M j ⟶ ModuleCat.of R0 (⨁ k, M k) => φ m) (heDir j)
          change g (ULift.up (incl j m)) =
            DirectSum.toModule R0 I s.pt
              (fun k => (s.ι.app ⟨ULift.up k⟩).hom.comp ULift.moduleEquiv.symm.toLinearMap)
              (eDir.hom (incl j m))
          rw [h2, DirectSum.toModule_lof]
          exact congrArg (fun φ : U.obj (M j) ⟶ s.pt => φ (ULift.up m)) (hg ⟨ULift.up j⟩) }
  have hFuColim : IsColimit (Fu.mapCocone (Cofan.mk (U.obj Y) (fun j : ULift.{u} I => U.map (incl j.down)))) :=
    isColimitOfPreserves Fu hUColim
  let eNat : F0 ≅ U ⋙ Fu :=
    NatIso.ofComponents
      (fun A =>
        { hom := ModuleCat.ofHom (X := F0.obj A) (Y := Fu.obj (U.obj A))
            (@LinearMap.baseChange R0 R A (ULift.{u} A) _ _ ((algebraMap R R).comp f).toAlgebra _ _ _ _
              ULift.moduleEquiv.symm.toLinearMap)
          inv := ModuleCat.ofHom (X := Fu.obj (U.obj A)) (Y := F0.obj A)
            (@LinearMap.baseChange R0 R (ULift.{u} A) A _ _ ((algebraMap R R).comp f).toAlgebra _ _ _ _
              ULift.moduleEquiv.toLinearMap)
          hom_inv_id := by
            apply ModuleCat.ExtendScalars.hom_ext
            intro a
            rfl
          inv_hom_id := by
            apply ModuleCat.ExtendScalars.hom_ext
            intro ⟨a⟩
            rfl })
      (fun {A B} g => by
        apply ModuleCat.ExtendScalars.hom_ext
        intro a
        rfl)
  let eDiag : Discrete.functor (fun j : ULift.{u} I => F0.obj (M j.down)) ≅
      Discrete.functor (fun j : ULift.{u} I => U.obj (M j.down)) ⋙ Fu :=
    Discrete.natIso fun ⟨j⟩ => eNat.app (M j.down)
  have hPre : IsColimit ((Cocone.precompose eDiag.hom).obj
      (Fu.mapCocone (Cofan.mk (U.obj Y) (fun j : ULift.{u} I => U.map (incl j.down))))) :=
    (IsColimit.precomposeHomEquiv eDiag _).symm hFuColim
  refine ⟨IsColimit.ofIsoColimit hPre (Cocone.ext (eNat.app Y).symm fun ⟨j⟩ => ?_)⟩
  have hnat := eNat.hom.naturality (incl j.down)
  dsimp at hnat
  change (eNat.hom.app (M j.down) ≫ Fu.map (U.map (incl j.down))) ≫ eNat.inv.app Y = F0.map (incl j.down)
  rw [← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end SubringDescent

section Resolution

lemma shortComplex_isIso_homologyMap_of_cycles {R : Type u} [CommRing R]
    {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (φ : S₁ ⟶ S₂)
    (hsurj : ∀ z : S₂.X₂, S₂.g z = 0 →
      ∃ y : S₁.X₂, S₁.g y = 0 ∧ ∃ w : S₂.X₁, S₂.f w = φ.τ₂ y - z)
    (hinj : ∀ y : S₁.X₂, S₁.g y = 0 →
      (∃ w : S₂.X₁, S₂.f w = φ.τ₂ y) → ∃ u : S₁.X₁, S₁.f u = y) :
    IsIso (ShortComplex.homologyMap φ) := by
  let ψ : S₁.moduleCatLeftHomologyData.H ⟶ S₂.moduleCatLeftHomologyData.H :=
    S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom
  suffices hψ : IsIso ψ by
    have hEq : ShortComplex.homologyMap φ =
        S₁.moduleCatHomologyIso.hom ≫ ψ ≫ S₂.moduleCatHomologyIso.inv := by
      simp [ψ, Category.assoc]
    rw [hEq]
    infer_instance
  have hcyc_comm : ∀ (y : LinearMap.ker S₁.g.hom),
      ((S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom) y).1 =
        φ.τ₂ y.1 := by
    intro y
    have h1 : S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom ≫
        S₂.moduleCatLeftHomologyData.i = S₁.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
      rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
        ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    have h2 := congrArg (fun f : S₁.moduleCatLeftHomologyData.K ⟶ S₂.X₂ => f y) h1
    exact h2
  have hψ_mk : ∀ (y : LinearMap.ker S₁.g.hom),
      ψ (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk ⟨φ.τ₂ y.1, by
          change S₂.g.hom (φ.τ₂.hom y.1) = 0
          have hc : S₂.g.hom (φ.τ₂.hom y.1) = φ.τ₃.hom (S₁.g.hom y.1) :=
            congrArg (fun f : S₁.X₂ ⟶ S₂.X₃ => f y.1) φ.comm₂₃
          rw [hc]
          have hy : S₁.g.hom y.1 = 0 := y.2
          rw [hy, map_zero]⟩ := by
    intro y
    have hcomm : S₁.moduleCatLeftHomologyData.π ≫ ψ =
        (S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom) ≫
          S₂.moduleCatLeftHomologyData.π := by
      dsimp [ψ]
      rw [← Category.assoc, ← ShortComplex.moduleCatCyclesIso_inv_π, Category.assoc, Category.assoc,
        ← Category.assoc S₁.homologyπ, ShortComplex.homologyπ_naturality, Category.assoc,
        ShortComplex.π_moduleCatCyclesIso_hom, ← Category.assoc, ← Category.assoc]
      simp [Category.assoc]
    have hpt := congrArg (fun f : S₁.moduleCatLeftHomologyData.K ⟶ S₂.moduleCatLeftHomologyData.H => f y) hcomm
    change ψ (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom) y) at hpt
    rw [hpt]
    congr 1
    exact Subtype.ext (hcyc_comm y)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    have hsub : ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    obtain ⟨y, hyq⟩ := Submodule.Quotient.mk_surjective _ (a - b)
    rw [← hyq] at hsub ⊢
    rw [hψ_mk y] at hsub
    have hsub' : (Submodule.Quotient.mk (p := LinearMap.range S₂.moduleCatToCycles)
        ⟨φ.τ₂ y.1, by
          change S₂.g.hom (φ.τ₂.hom y.1) = 0
          have hc : S₂.g.hom (φ.τ₂.hom y.1) = φ.τ₃.hom (S₁.g.hom y.1) :=
            congrArg (fun f : S₁.X₂ ⟶ S₂.X₃ => f y.1) φ.comm₂₃
          rw [hc, LinearMap.mem_ker.mp y.2, map_zero]⟩ :
        LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) = 0 := hsub
    rw [Submodule.Quotient.mk_eq_zero] at hsub'
    obtain ⟨w, hw⟩ := hsub'
    have hw' : S₂.f w = φ.τ₂ y.1 := congrArg Subtype.val hw
    obtain ⟨u, hu⟩ := hinj y.1 (LinearMap.mem_ker.mp y.2) ⟨w, hw'⟩
    change (Submodule.Quotient.mk (p := LinearMap.range S₁.moduleCatToCycles) y :
      LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨u, Subtype.ext hu⟩
  · intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, w, hw⟩ := hsurj z (LinearMap.mem_ker.mp hz)
    refine ⟨Submodule.Quotient.mk ⟨y, LinearMap.mem_ker.mpr hy⟩, ?_⟩
    rw [hψ_mk ⟨y, LinearMap.mem_ker.mpr hy⟩]
    change (Submodule.Quotient.mk (p := LinearMap.range S₂.moduleCatToCycles)
        ⟨φ.τ₂ y, by
          change S₂.g.hom (φ.τ₂.hom y) = 0
          have hc : S₂.g.hom (φ.τ₂.hom y) = φ.τ₃.hom (S₁.g.hom y) :=
            congrArg (fun f : S₁.X₂ ⟶ S₂.X₃ => f y) φ.comm₂₃
          rw [hc, hy, map_zero]⟩ :
        LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) =
      Submodule.Quotient.mk ⟨z, hz⟩
    rw [Submodule.Quotient.eq]
    exact ⟨w, Subtype.ext hw⟩

lemma cochainComplex_quasiIso_of_cycles {R : Type u} [CommRing R]
    {P K : CochainComplex (ModuleCat.{u} R) ℤ} (f : P ⟶ K)
    (hsurj : ∀ (i : ℤ) (z : K.X i), K.d i (i + 1) z = 0 →
      ∃ y : P.X i, P.d i (i + 1) y = 0 ∧ ∃ w : K.X (i - 1), K.d (i - 1) i w = f.f i y - z)
    (hinj : ∀ (i : ℤ) (y : P.X i), P.d i (i + 1) y = 0 →
      (∃ w : K.X (i - 1), K.d (i - 1) i w = f.f i y) → ∃ u : P.X (i - 1), P.d (i - 1) i u = y) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).map f)
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (i - 1) + 1 = i; omega)
  have hnext : (ComplexShape.up ℤ).next i = i + 1 :=
    (ComplexShape.up ℤ).next_eq' rfl
  let eIso := HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) (ComplexShape.up ℤ)
    (i - 1) i (i + 1) hprev hnext
  have hnat : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).map f ≫
        eIso.hom.app K =
      eIso.hom.app P ≫
        (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.up ℤ) (i - 1) i (i + 1) ⋙
          ShortComplex.homologyFunctor (ModuleCat.{u} R)).map f :=
    eIso.hom.naturality f
  have hiso' : IsIso ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (i - 1) i (i + 1) ⋙ ShortComplex.homologyFunctor (ModuleCat.{u} R)).map f) :=
    shortComplex_isIso_homologyMap_of_cycles _ (hsurj i) (hinj i)
  have hEq : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).map f =
      eIso.hom.app P ≫
        (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.up ℤ) (i - 1) i (i + 1) ⋙
          ShortComplex.homologyFunctor (ModuleCat.{u} R)).map f ≫
        eIso.inv.app K := by
    calc (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).map f
        = ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).map f ≫
            eIso.hom.app K) ≫ eIso.inv.app K := by
          rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      _ = (eIso.hom.app P ≫
            (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.up ℤ)
              (i - 1) i (i + 1) ⋙ ShortComplex.homologyFunctor (ModuleCat.{u} R)).map f) ≫
            eIso.inv.app K := by rw [hnat]
      _ = _ := Category.assoc _ _ _
  rw [hEq]
  infer_instance

lemma free_res_stage0 {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hfin : ∀ i : ℤ, Module.Finite R (K.homology i)) (i : ℤ) :
    ∃ (r0 : ℕ) (z : Fin r0 → K.X i),
      (∀ k : Fin r0, K.d i (i + 1) (z k) = 0) ∧
      (∀ x : K.X i, K.d i (i + 1) x = 0 →
        ∃ (c : Fin r0 →₀ R) (w : K.X (i - 1)),
          K.d (i - 1) i w = Finsupp.linearCombination R z c - x) := by
  classical
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (i - 1) + 1 = i; omega)
  have hnext : (ComplexShape.up ℤ).next i = i + 1 :=
    (ComplexShape.up ℤ).next_eq' rfl
  let S := K.sc' (i - 1) i (i + 1)
  let Hq := LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles
  let eH : K.homology i ≅ ModuleCat.of R Hq :=
    (HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (i - 1) i (i + 1) hprev hnext).app K ≪≫ S.moduleCatHomologyIso
  have : Module.Finite R Hq := by
    have := hfin i
    exact Module.Finite.equiv eH.toLinearEquiv
  obtain ⟨G, hG⟩ := ‹Module.Finite R Hq›
  have hlift : ∀ g : G, ∃ x : LinearMap.ker S.g.hom, Submodule.Quotient.mk x = g.1 :=
    fun g => Submodule.Quotient.mk_surjective _ g.1
  choose zSub hzSub using hlift
  let z : Fin G.card → S.X₂ := fun k => (zSub (G.equivFin.symm k)).1
  refine ⟨G.card, z, fun k => LinearMap.mem_ker.mp (zSub (G.equivFin.symm k)).2, fun x hx => ?_⟩
  have hmem : (Submodule.Quotient.mk ⟨x, hx⟩ : Hq) ∈
      Submodule.span R (Set.range (fun k : Fin G.card => (G.equivFin.symm k).1)) := by
    have hr : Set.range (fun k : Fin G.card => (G.equivFin.symm k).1) = (G : Set Hq) := by
      ext q
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ (G.equivFin.symm k).2, fun hq => ⟨G.equivFin ⟨q, hq⟩, by simp⟩⟩
    rw [hr, hG]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨cFun, hcFun⟩ := hmem
  let c : Fin G.card →₀ R := Finsupp.equivFunOnFinite.symm cFun
  have hker_c : Finsupp.linearCombination R z c ∈ LinearMap.ker S.g.hom := by
    change S.g.hom (Finsupp.linearCombination R z c) = 0
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finset.sum_eq_zero fun k _ => by
      dsimp only
      rw [map_smul, LinearMap.mem_ker.mp (zSub (G.equivFin.symm k)).2, smul_zero]
  have hq_eq : (Submodule.Quotient.mk ⟨Finsupp.linearCombination R z c, hker_c⟩ : Hq) =
      Submodule.Quotient.mk ⟨x, hx⟩ := by
    rw [← hcFun]
    have hsum : (⟨Finsupp.linearCombination R z c, hker_c⟩ : LinearMap.ker S.g.hom) =
        ∑ k : Fin G.card, cFun k • zSub (G.equivFin.symm k) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype c (fun k a => a • z k) (fun _ => zero_smul R _)]
      rfl
    rw [hsum]
    change (Submodule.mkQ _) (∑ k : Fin G.card, cFun k • zSub (G.equivFin.symm k)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Submodule.Quotient.mk (cFun k • zSub (G.equivFin.symm k)) = _
    rw [Submodule.Quotient.mk_smul, hzSub]
  rw [Submodule.Quotient.eq] at hq_eq
  obtain ⟨w, hw⟩ := hq_eq
  exact ⟨c, w, congrArg Subtype.val hw⟩

lemma free_res_step {R : Type u} [CommRing R] [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (rk : ℤ → ℕ)
    (d : ∀ i : ℤ, (Fin (rk i) →₀ R) →ₗ[R] (Fin (rk (i + 1)) →₀ R))
    (f : ∀ i : ℤ, (Fin (rk i) →₀ R) →ₗ[R] K.X i)
    (hd2 : ∀ (i : ℤ) (x), d (i + 1) (d i x) = 0)
    (hcomm : ∀ (i : ℤ) (x), K.d i (i + 1) (f i x) = f (i + 1) (d i x)) :
    ∃ (add : ℤ → ℕ)
      (d' : ∀ i : ℤ, (Fin (rk i + add i) →₀ R) →ₗ[R] (Fin (rk (i + 1) + add (i + 1)) →₀ R))
      (f' : ∀ i : ℤ, (Fin (rk i + add i) →₀ R) →ₗ[R] K.X i),
      (∀ (i : ℤ) (x), d' (i + 1) (d' i x) = 0) ∧
      (∀ (i : ℤ) (x), K.d i (i + 1) (f' i x) = f' (i + 1) (d' i x)) ∧
      (∀ (i : ℤ) (x), d' i (Finsupp.mapDomain (Fin.castAdd (add i)) x) =
        Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (d i x)) ∧
      (∀ (i : ℤ) (x), f' i (Finsupp.mapDomain (Fin.castAdd (add i)) x) = f i x) ∧
      (∀ (i : ℤ) (y : Fin (rk (i + 1)) →₀ R), d (i + 1) y = 0 →
        (∃ w : K.X i, K.d i (i + 1) w = f (i + 1) y) →
        ∃ u : Fin (rk i + add i) →₀ R,
          d' i u = Finsupp.mapDomain (Fin.castAdd (add (i + 1))) y) := by
  classical
  let subKer (i : ℤ) : Submodule R (Fin (rk (i + 1)) →₀ R) :=
    LinearMap.ker (d (i + 1)) ⊓ (LinearMap.range (K.d i (i + 1)).hom).comap (f (i + 1))
  have hsubKer_fg : ∀ i : ℤ, ∃ G : Finset (Fin (rk (i + 1)) →₀ R),
      Submodule.span R (G : Set (Fin (rk (i + 1)) →₀ R)) = subKer i := fun i =>
    IsNoetherian.noetherian (subKer i)
  choose G hG using hsubKer_fg
  let add : ℤ → ℕ := fun i => (G i).card
  let gen (i : ℤ) (k : Fin (add i)) : Fin (rk (i + 1)) →₀ R :=
    ((G i).equivFin.symm k).1
  have hgen_mem : ∀ i k, gen i k ∈ subKer i := by
    intro i k
    rw [← hG i]
    exact Submodule.subset_span ((G i).equivFin.symm k).2
  have hgen_cyc : ∀ i k, d (i + 1) (gen i k) = 0 := fun i k => (hgen_mem i k).1
  have hgen_cob : ∀ i k, ∃ w : K.X i, K.d i (i + 1) w = f (i + 1) (gen i k) :=
    fun i k => (hgen_mem i k).2
  choose wit hwit using hgen_cob
  let d' (i : ℤ) : (Fin (rk i + add i) →₀ R) →ₗ[R] (Fin (rk (i + 1) + add (i + 1)) →₀ R) :=
    Finsupp.linearCombination R fun m : Fin (rk i + add i) =>
      Fin.addCases
        (fun k => Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (d i (Finsupp.single k 1)))
        (fun k => Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (gen i k))
        m
  let f' (i : ℤ) : (Fin (rk i + add i) →₀ R) →ₗ[R] K.X i :=
    Finsupp.linearCombination R fun m : Fin (rk i + add i) =>
      Fin.addCases
        (fun k => f i (Finsupp.single k 1))
        (fun k => wit i k)
        m
  have hd'_cast : ∀ (i : ℤ) (x : Fin (rk i) →₀ R),
      d' i (Finsupp.mapDomain (Fin.castAdd (add i)) x) =
        Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (d i x) := by
    intro i x
    have hlin : (d' i).comp (Finsupp.lmapDomain R R (Fin.castAdd (add i))) =
        (Finsupp.lmapDomain R R (Fin.castAdd (add (i + 1)))).comp (d i) := by
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      simp [d', Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact LinearMap.congr_fun hlin x
  have hf'_cast : ∀ (i : ℤ) (x : Fin (rk i) →₀ R),
      f' i (Finsupp.mapDomain (Fin.castAdd (add i)) x) = f i x := by
    intro i x
    have hlin : (f' i).comp (Finsupp.lmapDomain R R (Fin.castAdd (add i))) = f i := by
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      simp [f', Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact LinearMap.congr_fun hlin x
  refine ⟨add, d', f', ?_, ?_, hd'_cast, hf'_cast, ?_⟩
  · intro i x
    have hlin : (d' (i + 1)).comp (d' i) = 0 := by
      refine Finsupp.lhom_ext' fun m => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) m
      · rw [show d' i (Finsupp.single (Fin.castAdd (add i) k) 1) =
            Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (d i (Finsupp.single k 1)) by
          simp [d']]
        rw [hd'_cast, hd2 i _, Finsupp.mapDomain_zero]
      · rw [show d' i (Finsupp.single (Fin.natAdd (rk i) k) 1) =
            Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (gen i k) by
          simp [d']]
        rw [hd'_cast, hgen_cyc i k, Finsupp.mapDomain_zero]
    exact LinearMap.congr_fun hlin x
  · intro i x
    have hlin : (K.d i (i + 1)).hom.comp (f' i) = (f' (i + 1)).comp (d' i) := by
      refine Finsupp.lhom_ext' fun m => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) m
      · rw [show f' i (Finsupp.single (Fin.castAdd (add i) k) 1) = f i (Finsupp.single k 1) by
            simp [f'],
          show d' i (Finsupp.single (Fin.castAdd (add i) k) 1) =
            Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (d i (Finsupp.single k 1)) by
            simp [d'],
          hf'_cast]
        exact hcomm i (Finsupp.single k 1)
      · rw [show f' i (Finsupp.single (Fin.natAdd (rk i) k) 1) = wit i k by simp [f'],
          show d' i (Finsupp.single (Fin.natAdd (rk i) k) 1) =
            Finsupp.mapDomain (Fin.castAdd (add (i + 1))) (gen i k) by simp [d'],
          hf'_cast]
        exact hwit i k
    exact LinearMap.congr_fun hlin x
  · intro i y hy hcob
    have hy_mem : y ∈ subKer i := ⟨hy, hcob⟩
    rw [← hG i] at hy_mem
    have hrangeG : (G i : Set _) = Set.range (gen i) := by
      ext v
      simp only [Finset.mem_coe, Set.mem_range, gen]
      exact ⟨fun hv => ⟨(G i).equivFin ⟨v, hv⟩, by simp⟩,
        fun ⟨k, hk⟩ => hk ▸ ((G i).equivFin.symm k).2⟩
    rw [hrangeG, Submodule.mem_span_range_iff_exists_fun] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    let u : Fin (rk i + add i) →₀ R :=
      Finsupp.mapDomain (Fin.natAdd (rk i)) (Finsupp.equivFunOnFinite.symm c)
    refine ⟨u, ?_⟩
    have hlin : (d' i).comp (Finsupp.lmapDomain R R (Fin.natAdd (rk i))) =
        (Finsupp.lmapDomain R R (Fin.castAdd (add (i + 1)))).comp
          (Finsupp.linearCombination R (gen i)) := by
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      simp [d', Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hpt := LinearMap.congr_fun hlin (Finsupp.equivFunOnFinite.symm c)
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply] at hpt
    rw [hpt]
    congr 1
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm c) (fun k a => a • gen i k)
        (fun _ => zero_smul R _)]
    exact hc

lemma free_res_chain {R : Type u} [CommRing R] [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hfin : ∀ i : ℤ, Module.Finite R (K.homology i)) :
    ∃ (rk : ℕ → ℤ → ℕ)
      (d : ∀ n i, (Fin (rk n i) →₀ R) →ₗ[R] (Fin (rk n (i + 1)) →₀ R))
      (f : ∀ n i, (Fin (rk n i) →₀ R) →ₗ[R] K.X i)
      (hrk : ∀ n i, rk n i ≤ rk (n + 1) i),
      (∀ n i x, d n (i + 1) (d n i x) = 0) ∧
      (∀ n i x, K.d i (i + 1) (f n i x) = f n (i + 1) (d n i x)) ∧
      (∀ n i x, d (n + 1) i (Finsupp.mapDomain (Fin.castLE (hrk n i)) x) =
        Finsupp.mapDomain (Fin.castLE (hrk n (i + 1))) (d n i x)) ∧
      (∀ n i x, f (n + 1) i (Finsupp.mapDomain (Fin.castLE (hrk n i)) x) = f n i x) ∧
      (∀ (i : ℤ) (z : K.X i), K.d i (i + 1) z = 0 →
        ∃ (c : Fin (rk 0 i) →₀ R) (w : K.X (i - 1)),
          d 0 i c = 0 ∧ K.d (i - 1) i w = f 0 i c - z) ∧
      (∀ (n : ℕ) (i : ℤ) (y : Fin (rk n (i + 1)) →₀ R), d n (i + 1) y = 0 →
        (∃ w : K.X i, K.d i (i + 1) w = f n (i + 1) y) →
        ∃ u : Fin (rk (n + 1) i) →₀ R,
          d (n + 1) i u = Finsupp.mapDomain (Fin.castLE (hrk n (i + 1))) y) := by
  classical
  choose r0 z0 hz0_cyc hz0_surj using free_res_stage0 K hfin
  let Stage :=
    { data : (rk : ℤ → ℕ) ×
        (∀ i : ℤ, (Fin (rk i) →₀ R) →ₗ[R] (Fin (rk (i + 1)) →₀ R)) ×
        (∀ i : ℤ, (Fin (rk i) →₀ R) →ₗ[R] K.X i) //
      (∀ (i : ℤ) (x), data.2.1 (i + 1) (data.2.1 i x) = 0) ∧
      (∀ (i : ℤ) (x), K.d i (i + 1) (data.2.2 i x) = data.2.2 (i + 1) (data.2.1 i x)) }
  let s0 : Stage :=
    ⟨⟨r0, fun _ => 0, fun i => Finsupp.linearCombination R (z0 i)⟩,
      ⟨fun _ _ => by simp, fun i x => by
        simp only [LinearMap.zero_apply, map_zero, Finsupp.linearCombination_apply]
        change (K.d i (i + 1)).hom (x.sum fun k a => a • z0 i k) = 0
        rw [map_finsuppSum]
        exact Finset.sum_eq_zero fun k _ => by dsimp only; rw [map_smul, hz0_cyc i k, smul_zero]⟩⟩
  let stepEx (s : Stage) := free_res_step K s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2
  let stepFun : Stage → Stage := fun s =>
    let add := (stepEx s).choose
    let d' := (stepEx s).choose_spec.choose
    let f' := (stepEx s).choose_spec.choose_spec.choose
    let props := (stepEx s).choose_spec.choose_spec.choose_spec
    ⟨⟨fun i => s.1.1 i + add i, d', f'⟩, ⟨props.1, props.2.1⟩⟩
  let seq : ℕ → Stage := Nat.rec s0 (fun _ prev => stepFun prev)
  refine ⟨fun n i => (seq n).1.1 i, fun n => (seq n).1.2.1, fun n => (seq n).1.2.2,
    fun n i => Nat.le_add_right ((seq n).1.1 i) ((stepEx (seq n)).choose i),
    fun n => (seq n).2.1, fun n => (seq n).2.2, ?_, ?_, ?_, ?_⟩
  · intro n i x
    exact (stepEx (seq n)).choose_spec.choose_spec.choose_spec.2.2.1 i x
  · intro n i x
    exact (stepEx (seq n)).choose_spec.choose_spec.choose_spec.2.2.2.1 i x
  · intro i z hz
    obtain ⟨c, w, hw⟩ := hz0_surj i z hz
    exact ⟨c, w, rfl, hw⟩
  · intro n i y hy hcob
    exact (stepEx (seq n)).choose_spec.choose_spec.choose_spec.2.2.2.2 i y hy hcob

lemma exists_countable_free_resolution {R : Type u} [CommRing R] [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hfin : ∀ i : ℤ, Module.Finite R (K.homology i)) :
    ∃ (B : ℤ → Type) (_ : ∀ i, Countable (B i))
      (coeff : ∀ i : ℤ, B i → (B (i + 1) →₀ R)),
      (∀ (i : ℤ) (b : B i),
        Finsupp.linearCombination R (coeff (i + 1)) (coeff i b) = 0) ∧
      ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ K)
        (e : ∀ i : ℤ, P.X i ≃ₗ[R] (B i →₀ R)),
        QuasiIso f ∧
        (∀ (i : ℤ) (b : B i),
          e (i + 1) (P.d i (i + 1) ((e i).symm (Finsupp.single b (1 : R)))) = coeff i b) := by
  classical
  obtain ⟨rk, d, fSeq, hrk, hd_sq, hf_seq_comm, hd_step, hf_step, hsurj0, hkill⟩ :=
    free_res_chain K hfin
  have hrk_mono : ∀ (i : ℤ), Monotone (fun n => rk n i) := fun i =>
    monotone_nat_of_le_succ fun n => hrk n i
  let B (i : ℤ) : Type := { m : ℕ // ∃ n : ℕ, m < rk n i }
  have hB_cnt : ∀ i : ℤ, Countable (B i) := fun i => inferInstance
  let embIdx (n : ℕ) (i : ℤ) (k : Fin (rk n i)) : B i := ⟨k.1, ⟨n, k.2⟩⟩
  have hembIdx_inj : ∀ n i, Function.Injective (embIdx n i) := fun _ _ _ _ h =>
    Fin.ext (congrArg Subtype.val h)
  let emb (n : ℕ) (i : ℤ) : (Fin (rk n i) →₀ R) →ₗ[R] (B i →₀ R) :=
    Finsupp.lmapDomain R R (embIdx n i)
  have hemb_inj : ∀ n i, Function.Injective (emb n i) := fun n i =>
    Finsupp.mapDomain_injective (hembIdx_inj n i)
  have hemb_step : ∀ n i x,
      emb (n + 1) i (Finsupp.mapDomain (Fin.castLE (hrk n i)) x) = emb n i x := by
    intro n i x
    change Finsupp.mapDomain (embIdx (n + 1) i) (Finsupp.mapDomain (Fin.castLE (hrk n i)) x) =
      Finsupp.mapDomain (embIdx n i) x
    rw [← Finsupp.mapDomain_comp]
    rfl
  have hd_compat : ∀ {n m : ℕ} (hnm : n ≤ m) (i : ℤ) (k : Fin (rk n i)),
      emb m (i + 1) (d m i (Finsupp.single ⟨k.1, lt_of_lt_of_le k.2 (hrk_mono i hnm)⟩ 1)) =
        emb n (i + 1) (d n i (Finsupp.single k 1)) := by
    intro n m hnm i ⟨k, hk⟩
    induction hnm with
    | refl => rfl
    | @step m hnm ih =>
      have hcast_eq : (⟨k, lt_of_lt_of_le hk (hrk_mono i (Nat.le_succ_of_le hnm))⟩ : Fin (rk (m + 1) i)) =
          Fin.castLE (hrk m i) ⟨k, lt_of_lt_of_le hk (hrk_mono i hnm)⟩ := Fin.ext rfl
      rw [hcast_eq, ← Finsupp.mapDomain_single, hd_step m i, hemb_step]
      exact ih
  have hf_compat : ∀ {n m : ℕ} (hnm : n ≤ m) (i : ℤ) (k : Fin (rk n i)),
      fSeq m i (Finsupp.single ⟨k.1, lt_of_lt_of_le k.2 (hrk_mono i hnm)⟩ 1) =
        fSeq n i (Finsupp.single k 1) := by
    intro n m hnm i ⟨k, hk⟩
    induction hnm with
    | refl => rfl
    | @step m hnm ih =>
      have hcast_eq : (⟨k, lt_of_lt_of_le hk (hrk_mono i (Nat.le_succ_of_le hnm))⟩ : Fin (rk (m + 1) i)) =
          Fin.castLE (hrk m i) ⟨k, lt_of_lt_of_le hk (hrk_mono i hnm)⟩ := Fin.ext rfl
      rw [hcast_eq, ← Finsupp.mapDomain_single, hf_step m i]
      exact ih
  let coeff (i : ℤ) (b : B i) : B (i + 1) →₀ R :=
    let n := b.2.choose
    let hb : b.1 < rk n i := b.2.choose_spec
    emb n (i + 1) (d n i (Finsupp.single ⟨b.1, hb⟩ 1))
  let fVal (i : ℤ) (b : B i) : K.X i :=
    let n := b.2.choose
    let hb : b.1 < rk n i := b.2.choose_spec
    fSeq n i (Finsupp.single ⟨b.1, hb⟩ 1)
  let dTot (i : ℤ) : (B i →₀ R) →ₗ[R] (B (i + 1) →₀ R) := Finsupp.linearCombination R (coeff i)
  let fTot (i : ℤ) : (B i →₀ R) →ₗ[R] K.X i := Finsupp.linearCombination R (fVal i)
  have hdTot_emb : ∀ (n : ℕ) (i : ℤ) (x : Fin (rk n i) →₀ R),
      dTot i (emb n i x) = emb n (i + 1) (d n i x) := by
    intro n i x
    have hlin : (dTot i).comp (emb n i) = (emb n (i + 1)).comp (d n i) := by
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, emb, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, dTot, Finsupp.linearCombination_single, one_smul]
      let n0 := (embIdx n i k).2.choose
      let hk0 : k.1 < rk n0 i := (embIdx n i k).2.choose_spec
      have h1 := hd_compat (le_max_left n n0) i k
      have h2 := hd_compat (le_max_right n n0) i ⟨k.1, hk0⟩
      exact h2.symm.trans h1
    exact LinearMap.congr_fun hlin x
  have hfTot_emb : ∀ (n : ℕ) (i : ℤ) (x : Fin (rk n i) →₀ R),
      fTot i (emb n i x) = fSeq n i x := by
    intro n i x
    have hlin : (fTot i).comp (emb n i) = fSeq n i := by
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, emb, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, fTot, Finsupp.linearCombination_single, one_smul]
      let n0 := (embIdx n i k).2.choose
      let hk0 : k.1 < rk n0 i := (embIdx n i k).2.choose_spec
      have h1 := hf_compat (le_max_left n n0) i k
      have h2 := hf_compat (le_max_right n n0) i ⟨k.1, hk0⟩
      exact h2.symm.trans h1
    exact LinearMap.congr_fun hlin x
  have hex_stage : ∀ (i : ℤ) (x : B i →₀ R),
      ∃ (n : ℕ) (y : Fin (rk n i) →₀ R), emb n i y = x := by
    intro i x
    let n : ℕ := x.support.sup (fun b => b.2.choose)
    have hlt : ∀ b ∈ x.support, b.1 < rk n i := fun b hb =>
      lt_of_lt_of_le b.2.choose_spec (hrk_mono i (Finset.le_sup (f := fun b : B i => b.2.choose) hb))
    let y : Fin (rk n i) →₀ R :=
      ∑ b ∈ x.support.attach, Finsupp.single ⟨b.1.1, hlt b.1 b.2⟩ (x b.1)
    refine ⟨n, y, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, ← Finset.sum_attach (s := x.support)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [emb, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hd2 : ∀ (i : ℤ) (x : B i →₀ R), dTot (i + 1) (dTot i x) = 0 := by
    intro i x
    obtain ⟨n, y, rfl⟩ := hex_stage i x
    rw [hdTot_emb, hdTot_emb, hd_sq n i y, map_zero]
  have hf_comm : ∀ (i : ℤ) (x : B i →₀ R), K.d i (i + 1) (fTot i x) = fTot (i + 1) (dTot i x) := by
    intro i x
    obtain ⟨n, y, rfl⟩ := hex_stage i x
    rw [hfTot_emb, hdTot_emb, hfTot_emb, hf_seq_comm n i y]
  let P : CochainComplex (ModuleCat.{u} R) ℤ :=
    { X := fun i => ModuleCat.of R (B i →₀ R)
      d := fun i j => if h : i + 1 = j then
          ModuleCat.ofHom ((Finsupp.lmapDomain R R (fun b : B (i + 1) => h ▸ b)).comp (dTot i))
        else 0
      shape := fun i j h => dif_neg h
      d_comp_d' := fun i j k hij hjk => by
        change i + 1 = j at hij
        change j + 1 = k at hjk
        subst hij; subst hjk
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
        rw [dif_pos trivial, dif_pos trivial]
        change Finsupp.mapDomain id (dTot (i + 1) (Finsupp.mapDomain id (dTot i x))) = 0
        rw [Finsupp.mapDomain_id, Finsupp.mapDomain_id, hd2 i x] }
  let f : P ⟶ K :=
    { f := fun i => ModuleCat.ofHom (fTot i)
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
        dsimp only [P]
        rw [dif_pos rfl]
        change K.d i (i + 1) (fTot i x) = fTot (i + 1) (Finsupp.mapDomain id (dTot i x))
        rw [Finsupp.mapDomain_id]
        exact hf_comm i x }
  have hPd : ∀ (i : ℤ) (x : B i →₀ R), P.d i (i + 1) x = dTot i x := by
    intro i x
    dsimp only [P]
    rw [dif_pos rfl]
    change Finsupp.mapDomain id (dTot i x) = dTot i x
    exact Finsupp.mapDomain_id
  have hf_qi : QuasiIso f := by
    refine cochainComplex_quasiIso_of_cycles f ?_ ?_
    · intro i z hz
      obtain ⟨c, w, hc0, hw⟩ := hsurj0 i z hz
      refine ⟨emb 0 i c, ?_, w, ?_⟩
      · rw [hPd, hdTot_emb, hc0, map_zero]
      · change K.d (i - 1) i w = fTot i (emb 0 i c) - z
        rw [hfTot_emb]
        exact hw
    · have hinj_shift : ∀ (j : ℤ) (y : P.X (j + 1)), P.d (j + 1) (j + 1 + 1) y = 0 →
          (∃ w : K.X j, K.d j (j + 1) w = f.f (j + 1) y) →
          ∃ u : P.X j, P.d j (j + 1) u = y := by
        intro j y hy hcob
        rcases hcob with ⟨w, hw⟩
        obtain ⟨n, y0, rfl⟩ := hex_stage (j + 1) y
        rw [hPd, hdTot_emb] at hy
        have hy0_cyc : d n (j + 1) y0 = 0 := hemb_inj n (j + 1 + 1) (by rw [hy, map_zero])
        have hy0_cob : ∃ w : K.X j, K.d j (j + 1) w = fSeq n (j + 1) y0 := by
          refine ⟨w, ?_⟩
          change K.d j (j + 1) w = fTot (j + 1) (emb n (j + 1) y0) at hw
          rwa [hfTot_emb] at hw
        obtain ⟨u0, hu0⟩ := hkill n j y0 hy0_cyc hy0_cob
        refine ⟨emb (n + 1) j u0, ?_⟩
        rw [hPd, hdTot_emb, hu0]
        exact hemb_step n (j + 1) y0
      intro i
      generalize hj : i - 1 = j
      have hi : i = j + 1 := by omega
      subst hi
      exact hinj_shift j
  refine ⟨B, hB_cnt, coeff, fun i b => ?_, P, f, fun i => LinearEquiv.refl R (B i →₀ R), hf_qi, fun i b => ?_⟩
  · have := hd2 i (Finsupp.single b 1)
    simpa [dTot] using this
  · change P.d i (i + 1) (Finsupp.single b (1 : R)) = coeff i b
    rw [hPd]
    simp [dTot]

end Resolution

section Glue

lemma support_eq_of_linearEquiv {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : Module.support R M = Module.support R N := by
  ext p
  rw [← not_iff_not]
  simp only [Module.notMem_support_iff']
  constructor
  · intro hM n
    obtain ⟨s, hs, hsm⟩ := hM (e.symm n)
    refine ⟨s, hs, ?_⟩
    have h1 := congrArg e hsm
    rw [map_smul, LinearEquiv.apply_symm_apply, map_zero] at h1
    exact h1
  · intro hN m
    obtain ⟨s, hs, hsm⟩ := hN (e m)
    refine ⟨s, hs, ?_⟩
    apply e.injective
    rw [map_smul, map_zero]
    exact hsm

lemma mapDerivedCategory_homologyFunctorIso
    {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
    {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    Nonempty (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n ≅
      DerivedCategory.homologyFunctor C₁ n ⋙ F) := by
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  let eSC : F.mapHomologicalComplex (.up ℤ) ⋙
        HomologicalComplex.shortComplexFunctor C₂ (.up ℤ) n ≅
      HomologicalComplex.shortComplexFunctor C₁ (.up ℤ) n ⋙ F.mapShortComplex :=
    Iso.refl _
  let eHC : F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C₁ (.up ℤ) n ⋙ F :=
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (HomologicalComplex.homologyFunctorIso C₂ (.up ℤ) n) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eSC (ShortComplex.homologyFunctor C₂) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ShortComplex.homologyFunctorIso F) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HomologicalComplex.homologyFunctorIso C₁ (.up ℤ) n).symm F
  let eQ : DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n) ≅
      DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor C₁ n ⋙ F) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor C₂ n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (DerivedCategory.homologyFunctorFactors C₂ n) ≪≫
      eHC ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n).symm F ≪≫
      Functor.associator _ _ _
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor C₁ n ⋙ F))
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n)
    (DerivedCategory.homologyFunctor C₁ n ⋙ F) eQ⟩

lemma mapDerivedCategory_preservesCoproduct {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] (f : R0 →+* R)
    (hflat : letI : Algebra R0 R := f.toAlgebra; Module.Flat R0 R)
    {I : Type} (Z : I → Derived R0) (Y0 : Derived R0) (incl0 : ∀ j, Z j ⟶ Y0)
    (hY0 : Nonempty (IsColimit (Cofan.mk Y0 incl0))) :
    letI : HasDerivedCategory (ModuleCat.{0} R0) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
    have hEx := extendScalars_preservesFiniteLimits_and_colimits f hflat
    haveI := hEx.1
    haveI := hEx.2.1
    haveI := hEx.2.2
    Nonempty (IsColimit (Cofan.mk ((ModuleCat.extendScalars.{0, u, 0} f).mapDerivedCategory.obj Y0)
      (fun j : ULift.{u} I =>
        (ModuleCat.extendScalars.{0, u, 0} f).mapDerivedCategory.map (incl0 j.down)))) := by
  let _ : HasDerivedCategory (ModuleCat.{0} R0) := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  have hEx := extendScalars_preservesFiniteLimits_and_colimits f hflat
  have : (ModuleCat.extendScalars.{0, u, 0} f).Additive := hEx.1
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{0, u, 0} f) := hEx.2.1
  have : PreservesFiniteColimits (ModuleCat.extendScalars.{0, u, 0} f) := hEx.2.2
  let Fmod := ModuleCat.extendScalars.{0, u, 0} f
  let F := Fmod.mapDerivedCategory
  let K : ULift.{u} I → CochainComplex (ModuleCat.{u} R) ℤ :=
    fun j => DerivedCategory.Q.objPreimage (F.obj (Z j.down))
  let eK : ∀ j : ULift.{u} I, DerivedCategory.Q.obj (K j) ≅ F.obj (Z j.down) :=
    fun j => DerivedCategory.Q.objObjPreimageIso (F.obj (Z j.down))
  obtain ⟨hQ⟩ := derived_coproduct_isColimit K
  let eDiag : Discrete.functor (fun j : ULift.{u} I => F.obj (Z j.down)) ≅
      Discrete.functor (fun j : ULift.{u} I => DerivedCategory.Q.obj (K j)) :=
    Discrete.natIso fun ⟨j⟩ => (eK j).symm
  let inclC : ∀ j : ULift.{u} I, F.obj (Z j.down) ⟶ DerivedCategory.Q.obj (∐ K) :=
    fun j => (eK j).inv ≫ DerivedCategory.Q.map (Sigma.ι K j)
  let hC : IsColimit (Cofan.mk (DerivedCategory.Q.obj (∐ K)) inclC) :=
    IsColimit.ofIsoColimit
      ((IsColimit.precomposeHomEquiv eDiag _).symm hQ)
      (Cocone.ext (Iso.refl _) fun ⟨j⟩ => by simp [eDiag, inclC])
  let cTarget : Cofan (fun j : ULift.{u} I => F.obj (Z j.down)) :=
    Cofan.mk (F.obj Y0) (fun j => F.map (incl0 j.down))
  let ψ : DerivedCategory.Q.obj (∐ K) ⟶ F.obj Y0 := hC.desc cTarget
  have hψ_fac : ∀ j : ULift.{u} I, inclC j ≫ ψ = F.map (incl0 j.down) :=
    fun j => hC.fac cTarget ⟨j⟩
  have hψ_iso : IsIso ψ := by
    rw [DerivedCategory.isIso_iff]
    intro n
    let H_R := DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
    let H_0 := DerivedCategory.homologyFunctor (ModuleCat.{0} R0) n
    obtain ⟨hHC⟩ := homologyFunctor_preservesCoproduct (fun j : ULift.{u} I => F.obj (Z j.down))
      (DerivedCategory.Q.obj (∐ K)) inclC ⟨hC⟩ n
    obtain ⟨hHY0⟩ := homologyFunctor_preservesCoproduct Z Y0 incl0 hY0 n
    obtain ⟨hFHY0⟩ := extendScalars_preservesCoproduct f (fun j => cohomology (Z j) n)
      (cohomology Y0 n) (fun j => H_0.map (incl0 j)) hHY0
    obtain ⟨eNat⟩ := mapDerivedCategory_homologyFunctorIso Fmod n
    let eHDiag : Discrete.functor (fun j : ULift.{u} I => cohomology (F.obj (Z j.down)) n) ≅
        Discrete.functor (fun j : ULift.{u} I => Fmod.obj (cohomology (Z j.down) n)) :=
      Discrete.natIso fun ⟨j⟩ => eNat.app (Z j.down)
    let hHFY0 : IsColimit (Cofan.mk (cohomology (F.obj Y0) n)
        (fun j : ULift.{u} I => H_R.map (F.map (incl0 j.down)))) :=
      IsColimit.ofIsoColimit
        ((IsColimit.precomposeHomEquiv eHDiag _).symm hFHY0)
        (Cocone.ext (eNat.app Y0).symm fun ⟨j⟩ => by
          have hnat := eNat.hom.naturality (incl0 j.down)
          dsimp [H_R, H_0] at hnat ⊢
          change (eNat.hom.app (Z j.down) ≫ Fmod.map (H_0.map (incl0 j.down))) ≫
              eNat.inv.app Y0 = H_R.map (F.map (incl0 j.down))
          rw [← hnat, Category.assoc, Iso.hom_inv_id_app]
          exact Category.comp_id _)
    let eIso : cohomology (DerivedCategory.Q.obj (∐ K)) n ≅ cohomology (F.obj Y0) n :=
      hHC.coconePointUniqueUpToIso hHFY0
    have hEq : H_R.map ψ = eIso.hom := by
      refine hHC.hom_ext fun ⟨j⟩ => ?_
      change H_R.map (inclC j) ≫ H_R.map ψ = _
      rw [← H_R.map_comp, hψ_fac j]
      exact (hHC.comp_coconePointUniqueUpToIso_hom hHFY0 ⟨j⟩).symm
    rw [hEq]
    infer_instance
  exact ⟨IsColimit.ofIsoColimit hC (Cocone.ext (asIso ψ) fun ⟨j⟩ => hψ_fac j)⟩

lemma extendScalars_obj_linearEquiv {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] (f : R0 →+* R) (M : ModuleCat.{0} R0) :
    letI : Algebra R0 R := f.toAlgebra
    Nonempty (((ModuleCat.extendScalars.{0, u, 0} f).obj M : Type u) ≃ₗ[R] (R ⊗[R0] M)) := by
  let _ : Algebra R0 R := f.toAlgebra
  exact ⟨LinearEquiv.refl R _⟩

lemma extendScalars_free_cochain_iso {R0 : Type} {R : Type u}
    [CommRing R0] [CommRing R] (f : R0 →+* R)
    [(ModuleCat.extendScalars.{0, u, 0} f).Additive]
    (B : ℤ → Type)
    (coeff0 : ∀ i : ℤ, B i → (B (i + 1) →₀ R0))
    (coeff : ∀ i : ℤ, B i → (B (i + 1) →₀ R))
    (hcoeff : ∀ i b, Finsupp.mapRange f f.map_zero (coeff0 i b) = coeff i b)
    (P0 : CochainComplex (ModuleCat.{0} R0) ℤ)
    (hP0X : ∀ i, P0.X i = ModuleCat.of R0 (B i →₀ R0))
    (hP0d : ∀ (i : ℤ) (b : B i),
      (eqToHom (hP0X (i + 1))) (P0.d i (i + 1) ((eqToHom (hP0X i).symm) (Finsupp.single b (1 : R0)))) =
        coeff0 i b)
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : ∀ i : ℤ, P.X i ≃ₗ[R] (B i →₀ R))
    (hPd : ∀ (i : ℤ) (b : B i),
      e (i + 1) (P.d i (i + 1) ((e i).symm (Finsupp.single b (1 : R)))) = coeff i b) :
    Nonempty ((((ModuleCat.extendScalars.{0, u, 0} f).mapHomologicalComplex (.up ℤ)).obj P0) ≅ P) := by
  let Fmod := ModuleCat.extendScalars.{0, u, 0} f
  let _ : Algebra R0 R := f.toAlgebra
  let eFree (i : ℤ) : (R ⊗[R0] (B i →₀ R0)) ≃ₗ[R] (B i →₀ R) :=
    let toF : (R ⊗[R0] (B i →₀ R0)) →ₗ[R] (B i →₀ R) :=
      LinearMap.liftBaseChange R
        (Finsupp.linearCombination R0 fun b : B i => Finsupp.single b (1 : R))
    let invF : (B i →₀ R) →ₗ[R] (R ⊗[R0] (B i →₀ R0)) :=
      Finsupp.linearCombination R fun b : B i => (1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)
    LinearEquiv.ofLinearMap toF invF
      (by
        refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
        simp [toF, invF])
      (by
        apply LinearMap.ext
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul r x =>
          have hmul : r ⊗ₜ[R0] x = r • ((1 : R) ⊗ₜ[R0] x) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hmul, map_smul, map_smul]
          clear hmul
          congr 1
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add x₁ x₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
          | single b a =>
            have hs : (1 : R) ⊗ₜ[R0] Finsupp.single b a =
                f a • ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)) := by
              rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, ← TensorProduct.smul_tmul,
                Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
                smul_eq_mul, mul_one]
              rfl
            rw [hs, map_smul, map_smul]
            congr 1
            simp [toF, invF])
  have heFree_mapRange : ∀ (i : ℤ) (v : B i →₀ R0),
      eFree i ((1 : R) ⊗ₜ[R0] v) = Finsupp.mapRange f f.map_zero v := by
    intro i v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, map_add, h₁, h₂, Finsupp.mapRange_add f.map_add]
    | single b a =>
      change LinearMap.liftBaseChange R
        (Finsupp.linearCombination R0 fun b' : B i => Finsupp.single b' (1 : R))
        ((1 : R) ⊗ₜ[R0] Finsupp.single b a) = _
      rw [LinearMap.liftBaseChange_tmul, one_smul, Finsupp.linearCombination_single,
        Finsupp.mapRange_single]
      ext b'
      by_cases hb : b = b'
      · subst hb
        simp only [Finsupp.smul_apply, Finsupp.single_eq_same, Algebra.smul_def, mul_one]
        rfl
      · simp only [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hb), smul_zero]
  let eObj (M : ModuleCat.{0} R0) : (Fmod.obj M : Type u) ≃ₗ[R] (R ⊗[R0] M) := LinearEquiv.refl R _
  let baseIso (i : ℤ) : Fmod.obj (ModuleCat.of R0 (B i →₀ R0)) ≅ ModuleCat.of R (B i →₀ R) :=
    ((eObj (ModuleCat.of R0 (B i →₀ R0))).trans (eFree i)).toModuleIso
  let isoX (i : ℤ) : Fmod.obj (P0.X i) ≅ P.X i :=
    Fmod.mapIso (eqToIso (hP0X i)) ≪≫ baseIso i ≪≫ (e i).symm.toModuleIso
  refine ⟨HomologicalComplex.Hom.isoOfComponents isoX ?_⟩
  intro i j hij
  change i + 1 = j at hij
  subst hij
  change (isoX i).hom ≫ P.d i (i + 1) = Fmod.map (P0.d i (i + 1)) ≫ (isoX (i + 1)).hom
  have hgoal : Fmod.map (eqToHom (hP0X i).symm) ≫ (isoX i).hom ≫ P.d i (i + 1) =
      Fmod.map (eqToHom (hP0X i).symm) ≫ Fmod.map (P0.d i (i + 1)) ≫ (isoX (i + 1)).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z0
    have hz0 : z0 = (eObj _).symm ((eObj _) z0) := ((eObj _).symm_apply_apply z0).symm
    rw [hz0]
    clear hz0
    generalize (eObj (ModuleCat.of R0 (B i →₀ R0))) z0 = z
    clear z0
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
    | tmul r x =>
      have hmul : r ⊗ₜ[R0] x = r • ((1 : R) ⊗ₜ[R0] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hmul, map_smul, map_smul, map_smul]
      clear hmul
      congr 1
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, h₁, h₂]
      | single b a =>
        have hs : (1 : R) ⊗ₜ[R0] Finsupp.single b a =
            f a • ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)) := by
          rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
            smul_eq_mul, mul_one]
          rfl
        rw [hs, map_smul, map_smul, map_smul]
        congr 1
        apply (e (i + 1)).injective
        have hL : (e (i + 1)) ((Fmod.map (eqToHom (hP0X i).symm) ≫ (isoX i).hom ≫ P.d i (i + 1))
              ((eObj _).symm ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)))) = coeff i b := by
          have hcomp : Fmod.map (eqToHom (hP0X i).symm) ≫ (isoX i).hom ≫ P.d i (i + 1) =
              (baseIso i).hom ≫ (e i).symm.toModuleIso.hom ≫ P.d i (i + 1) := by
            simp [isoX, ← Fmod.map_comp_assoc]
          rw [hcomp]
          have hbase : (baseIso i).hom ((eObj _).symm ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0))) =
              Finsupp.single b (1 : R) := by
            change eFree i ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)) = _
            rw [heFree_mapRange, Finsupp.mapRange_single, map_one]
          change (e (i + 1)) (P.d i (i + 1) ((e i).symm
            ((baseIso i).hom ((eObj _).symm ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)))))) = _
          rw [hbase, hPd i b]
        have hR : (e (i + 1)) ((Fmod.map (eqToHom (hP0X i).symm) ≫ Fmod.map (P0.d i (i + 1)) ≫
              (isoX (i + 1)).hom) ((eObj _).symm ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)))) = coeff i b := by
          have hcomp : Fmod.map (eqToHom (hP0X i).symm) ≫ Fmod.map (P0.d i (i + 1)) ≫ (isoX (i + 1)).hom =
              Fmod.map (eqToHom (hP0X i).symm ≫ P0.d i (i + 1) ≫ eqToHom (hP0X (i + 1))) ≫
                (baseIso (i + 1)).hom ≫ (e (i + 1)).symm.toModuleIso.hom := by
            simp [isoX, Category.assoc]
          rw [hcomp]
          have hmap : Fmod.map (eqToHom (hP0X i).symm ≫ P0.d i (i + 1) ≫ eqToHom (hP0X (i + 1)))
              ((eObj _).symm ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0))) =
              (eObj (ModuleCat.of R0 (B (i + 1) →₀ R0))).symm ((1 : R) ⊗ₜ[R0] coeff0 i b) := by
            change ((1 : R) ⊗ₜ[R0] ((eqToHom (hP0X (i + 1)))
              (P0.d i (i + 1) ((eqToHom (hP0X i).symm) (Finsupp.single b (1 : R0))))) :
                R ⊗[R0] (B (i + 1) →₀ R0)) = (1 : R) ⊗ₜ[R0] coeff0 i b
            rw [hP0d i b]
          change (e (i + 1)) ((e (i + 1)).symm ((baseIso (i + 1)).hom
            (Fmod.map (eqToHom (hP0X i).symm ≫ P0.d i (i + 1) ≫ eqToHom (hP0X (i + 1)))
              ((eObj _).symm ((1 : R) ⊗ₜ[R0] Finsupp.single b (1 : R0)))))) = _
          rw [LinearEquiv.apply_symm_apply, hmap]
          change eFree (i + 1) ((1 : R) ⊗ₜ[R0] coeff0 i b) = coeff i b
          rw [heFree_mapRange, hcoeff i b]
        rw [hL, hR]
  have hiso : IsIso (Fmod.map (eqToHom (hP0X i).symm)) := inferInstance
  exact (cancel_epi (Fmod.map (eqToHom (hP0X i).symm))).mp hgoal

lemma universe_descent_forward {R : Type u} [CommRing R] [IsNoetherianRing R]
    (W : Set (PrimeSpectrum R))
    (hW : ∀ p q : PrimeSpectrum R, p ∈ W → p.asIdeal ≤ q.asIdeal → q ∈ W)
    (X : Derived R) (hfin : IsBelowFinite X) (hsupp : IsSupported W X) :
    ∃ (R0 : Type) (_ : CommRing R0) (_ : IsNoetherianRing R0)
      (W0 : Set (PrimeSpectrum R0)),
      (∀ p q : PrimeSpectrum R0, p ∈ W0 → p.asIdeal ≤ q.asIdeal → q ∈ W0) ∧
      ∃ X0 : Derived R0,
        IsBelowFinite X0 ∧ IsSupported W0 X0 ∧
        (InGeneratedSubcategory W0 X0 → InGeneratedSubcategory W X) := by
  classical
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let K := DerivedCategory.Q.objPreimage X
  let eK : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have hKfin : ∀ i : ℤ, Module.Finite R (K.homology i) := by
    intro i
    have eH : K.homology i ≅ cohomology X i :=
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).symm.app K ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso eK
    have := hfin.2 i
    exact Module.Finite.equiv eH.symm.toLinearEquiv
  obtain ⟨B, hB_cnt, coeff, hcoeff_sq, P, fRes, eP, hfRes_qi, hPd⟩ :=
    exists_countable_free_resolution K hKfin
  have : IsIso (DerivedCategory.Q.map fRes) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := fRes)).mpr hfRes_qi
  let eP_X : DerivedCategory.Q.obj P ≅ X := asIso (DerivedCategory.Q.map fRes) ≪≫ eK
  let S_mat : Set R := ⋃ (i : ℤ) (b : B i), ((coeff i b).support.image (coeff i b) : Set R)
  have hS_cnt : S_mat.Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun b => (Finset.countable_toSet _)
  obtain ⟨R0, _, _, f, hf_inj, hS_sub, hFF⟩ :=
    exists_countable_faithfullyFlat_subring S_mat hS_cnt
  let _ : Algebra R0 R := f.toAlgebra
  have : Module.FaithfullyFlat R0 R := hFF
  have hflat : Module.Flat R0 R := inferInstance
  let _ : HasDerivedCategory (ModuleCat.{0} R0) := HasDerivedCategory.standard _
  have hEx := extendScalars_preservesFiniteLimits_and_colimits f hflat
  have : (ModuleCat.extendScalars.{0, u, 0} f).Additive := hEx.1
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{0, u, 0} f) := hEx.2.1
  have : PreservesFiniteColimits (ModuleCat.extendScalars.{0, u, 0} f) := hEx.2.2
  let Fmod := ModuleCat.extendScalars.{0, u, 0} f
  let F := Fmod.mapDerivedCategory
  have hlift_val : ∀ (i : ℤ) (b : B i) (b' : B (i + 1)), ∃ r0 : R0, f r0 = coeff i b b' := by
    intro i b b'
    by_cases hmem : b' ∈ (coeff i b).support
    · have hin : coeff i b b' ∈ S_mat :=
        Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨b, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hmem)⟩⟩
      exact hS_sub hin
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact (Finsupp.notMem_support_iff.mp hmem).symm
  let coeff0 (i : ℤ) (b : B i) : B (i + 1) →₀ R0 :=
    { support := (coeff i b).support
      toFun := fun b' => if b' ∈ (coeff i b).support then (hlift_val i b b').choose else 0
      mem_support_toFun := fun b' => by
        constructor
        · intro hb'
          rw [if_pos hb']
          intro h0
          have := (hlift_val i b b').choose_spec
          rw [h0, map_zero] at this
          exact (Finsupp.mem_support_iff.mp hb') this.symm
        · intro hne
          by_contra hb'
          exact hne (if_neg hb') }
  have hcoeff_lift : ∀ (i : ℤ) (b : B i), Finsupp.mapRange f f.map_zero (coeff0 i b) = coeff i b := by
    intro i b
    ext b'
    rw [Finsupp.mapRange_apply]
    by_cases hb' : b' ∈ (coeff i b).support
    · change f (if b' ∈ (coeff i b).support then (hlift_val i b b').choose else 0) = _
      rw [if_pos hb']
      exact (hlift_val i b b').choose_spec
    · change f (if b' ∈ (coeff i b).support then (hlift_val i b b').choose else 0) = _
      rw [if_neg hb', map_zero]
      exact (Finsupp.notMem_support_iff.mp hb').symm
  have hcoeff0_sq : ∀ (i : ℤ) (b : B i),
      Finsupp.linearCombination R0 (coeff0 (i + 1)) (coeff0 i b) = 0 := by
    intro i b
    have hmap : Finsupp.mapRange f f.map_zero
        (Finsupp.linearCombination R0 (coeff0 (i + 1)) (coeff0 i b)) = 0 := by
      have hlin : ∀ (v : B (i + 1) →₀ R0),
          Finsupp.mapRange f f.map_zero (Finsupp.linearCombination R0 (coeff0 (i + 1)) v) =
            Finsupp.linearCombination R (coeff (i + 1)) (Finsupp.mapRange f f.map_zero v) := by
        intro v
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v₁ v₂ h₁ h₂ => simp [map_add, Finsupp.mapRange_add, h₁, h₂]
        | single b' r =>
          simp only [Finsupp.linearCombination_single, Finsupp.mapRange_single]
          ext b''
          simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
          rw [← hcoeff_lift (i + 1) b', Finsupp.mapRange_apply]
      rw [hlin, hcoeff_lift i b, hcoeff_sq i b]
    ext b''
    apply hf_inj
    have := congrArg (fun g : B (i + 1 + 1) →₀ R => g b'') hmap
    simpa [Finsupp.mapRange_apply] using this
  let d0 (i : ℤ) : (B i →₀ R0) →ₗ[R0] (B (i + 1) →₀ R0) := Finsupp.linearCombination R0 (coeff0 i)
  have hd0_sq : ∀ (i : ℤ) (x : B i →₀ R0), d0 (i + 1) (d0 i x) = 0 := by
    intro i x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single b r =>
      simp only [d0, Finsupp.linearCombination_single, map_smul, hcoeff0_sq i b, smul_zero]
  let P0 : CochainComplex (ModuleCat.{0} R0) ℤ :=
    { X := fun i => ModuleCat.of R0 (B i →₀ R0)
      d := fun i j => if h : i + 1 = j then
          ModuleCat.ofHom ((Finsupp.lmapDomain R0 R0 (fun b : B (i + 1) => h ▸ b)).comp (d0 i))
        else 0
      shape := fun i j h => dif_neg h
      d_comp_d' := fun i j k hij hjk => by
        change i + 1 = j at hij
        change j + 1 = k at hjk
        subst hij; subst hjk
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
        rw [dif_pos trivial, dif_pos trivial]
        change Finsupp.mapDomain id (d0 (i + 1) (Finsupp.mapDomain id (d0 i x))) = 0
        rw [Finsupp.mapDomain_id, Finsupp.mapDomain_id, hd0_sq i x] }
  obtain ⟨eP0P⟩ := extendScalars_free_cochain_iso f B coeff0 coeff hcoeff_lift
    P0 (fun _ => rfl) (fun i b => by
      dsimp only [P0]
      rw [eqToHom_refl, eqToHom_refl, dif_pos rfl]
      change Finsupp.mapDomain id (d0 i (Finsupp.single b (1 : R0))) = coeff0 i b
      rw [Finsupp.mapDomain_id]
      simp [d0]) P eP hPd
  let X0 : Derived R0 := DerivedCategory.Q.obj P0
  let eFX0 : F.obj X0 ≅ X :=
    Fmod.mapDerivedCategoryFactors.app P0 ≪≫ DerivedCategory.Q.mapIso eP0P ≪≫ eP_X
  have hcoh_equiv : ∀ (Z0 : Derived R0) (n : ℤ),
      Nonempty ((cohomology (F.obj Z0) n : Type u) ≃ₗ[R] (R ⊗[R0] cohomology Z0 n)) := by
    intro Z0 n
    obtain ⟨eNat⟩ := mapDerivedCategory_homologyFunctorIso Fmod n
    obtain ⟨eBase⟩ := extendScalars_obj_linearEquiv f (cohomology Z0 n)
    exact ⟨(eNat.app Z0).toLinearEquiv.trans eBase⟩
  let W0 : Set (PrimeSpectrum R0) :=
    { q | ∀ p : PrimeSpectrum R, PrimeSpectrum.comap f p = q → p ∈ W }
  have hW0 : ∀ q₁ q₂ : PrimeSpectrum R0, q₁ ∈ W0 → q₁.asIdeal ≤ q₂.asIdeal → q₂ ∈ W0 := by
    intro q₁ q₂ hq₁ hle p₂ hp₂
    have : Algebra.HasGoingDown R0 R := Algebra.HasGoingDown.of_flat
    have : p₂.asIdeal.LiesOver q₂.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hp₂.symm⟩
    obtain ⟨P₁, hP₁_le, hP₁_prime, hP₁_lo⟩ :=
      Ideal.exists_ideal_le_liesOver_of_le p₂.asIdeal hle
    let p₁ : PrimeSpectrum R := ⟨P₁, hP₁_prime⟩
    have hp₁ : PrimeSpectrum.comap f p₁ = q₁ := PrimeSpectrum.ext hP₁_lo.over.symm
    exact hW p₁ p₂ (hq₁ p₁ hp₁) hP₁_le
  have hreflect_bf : ∀ Z0 : Derived R0, IsBelowFinite (F.obj Z0) → IsBelowFinite Z0 := by
    intro Z0 ⟨⟨b, hb⟩, hZfin⟩
    refine ⟨⟨b, (DerivedCategory.isGE_iff Z0 b).mpr fun n hn => ?_⟩, fun n => ?_⟩
    · have hzero : IsZero (cohomology (F.obj Z0) n) := (DerivedCategory.isGE_iff (F.obj Z0) b).mp hb n hn
      obtain ⟨eH⟩ := hcoh_equiv Z0 n
      have : Subsingleton (cohomology (F.obj Z0) n) := ModuleCat.isZero_iff_subsingleton.mp hzero
      have hsubR : Subsingleton (R ⊗[R0] cohomology Z0 n) := eH.symm.injective.subsingleton
      have hsub0 : Subsingleton (cohomology Z0 n) :=
        (Module.FaithfullyFlat.tensorProduct_mk_injective (A := R0) (B := R) (cohomology Z0 n)).subsingleton
      exact ModuleCat.isZero_iff_subsingleton.mpr hsub0
    · obtain ⟨eH⟩ := hcoh_equiv Z0 n
      have : Module.Finite R (cohomology (F.obj Z0) n) := hZfin n
      have : Module.Finite R (R ⊗[R0] cohomology Z0 n) := Module.Finite.equiv eH
      exact module_finite_of_faithfullyFlat_baseChange this
  have hpres_bf : ∀ Z0 : Derived R0, IsBelowFinite Z0 → IsBelowFinite (F.obj Z0) := by
    intro Z0 ⟨⟨b, hb⟩, hZfin⟩
    refine ⟨⟨b, (DerivedCategory.isGE_iff (F.obj Z0) b).mpr fun n hn => ?_⟩, fun n => ?_⟩
    · have hzero : IsZero (cohomology Z0 n) := (DerivedCategory.isGE_iff Z0 b).mp hb n hn
      obtain ⟨eNat⟩ := mapDerivedCategory_homologyFunctorIso Fmod n
      exact (Fmod.map_isZero hzero).of_iso (eNat.app Z0)
    · obtain ⟨eH⟩ := hcoh_equiv Z0 n
      have : Module.Finite R0 (cohomology Z0 n) := hZfin n
      exact Module.Finite.equiv eH.symm
  have hFX0_bf : IsBelowFinite (F.obj X0) := by
    refine ⟨⟨hfin.1.choose, (DerivedCategory.isGE_iff (F.obj X0) _).mpr fun n hn => ?_⟩, fun n => ?_⟩
    · have hz := (DerivedCategory.isGE_iff X _).mp hfin.1.choose_spec n hn
      exact hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso eFX0)
    · have := hfin.2 n
      exact Module.Finite.equiv ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso eFX0).symm.toLinearEquiv
  have hX0_bf : IsBelowFinite X0 := hreflect_bf X0 hFX0_bf
  have hX0_supp : IsSupported W0 X0 := by
    intro n q hq p hp
    obtain ⟨eH⟩ := hcoh_equiv X0 n
    have hp_ten : p ∈ Module.support R (R ⊗[R0] cohomology X0 n) :=
      (mem_support_baseChange_iff (R0 := R0) (R := R) p).mpr (hp.symm ▸ hq)
    have eTot : (R ⊗[R0] cohomology X0 n) ≃ₗ[R] cohomology X n :=
      eH.symm.trans ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso eFX0).toLinearEquiv
    have hp_X : p ∈ Module.support R (cohomology X n) :=
      (support_eq_of_linearEquiv eTot) ▸ hp_ten
    exact hsupp n hp_X
  refine ⟨R0, inferInstance, inferInstance, W0, hW0, X0, hX0_bf, hX0_supp, ?_⟩
  intro hX0_gen S hS hgen
  let S0 : ObjectProperty (Derived R0) := fun Z0 => S (F.obj Z0)
  have hS0_rel : RelativelyLocalizing S0 := by
    obtain ⟨hS_bf, hS_iso, hS_tri, hS_ret, hS_coprod⟩ := hS
    refine ⟨fun Z0 hZ0 => hreflect_bf Z0 (hS_bf (F.obj Z0) hZ0), ?_, ?_, ?_, ?_⟩
    · exact { of_iso := fun e hZ => hS_iso.of_iso (F.mapIso e) hZ }
    · exact
        { exists_zero := ⟨0, isZero_zero _, hS_iso.of_iso F.mapZeroObject.symm
            (hS_iso.of_iso (IsZero.iso (isZero_zero _) hS_tri.exists_zero.choose_spec.1).symm
              hS_tri.exists_zero.choose_spec.2)⟩
          isStableUnderShiftBy := fun a =>
            { le_shift := fun Z0 hZ0 =>
                hS_iso.of_iso ((F.commShiftIso a).app Z0).symm (S.le_shift a (F.obj Z0) hZ0) }
          ext₂' := fun T hT h₁ h₃ => by
            have hFT : F.mapTriangle.obj T ∈ distTriang (Derived R) :=
              F.map_distinguished T hT
            have h2 := ObjectProperty.ext_of_isTriangulatedClosed₂ S _ hFT h₁ h₃
            exact ObjectProperty.le_isoClosure S0 T.obj₂ h2 }
    · exact { of_retract := fun r hY => hS_ret.of_retract (r.map F) hY }
    · intro I Z hZ hAdm Y0 incl0 hY0
      have hFAdm : IsAdmissible (fun j : ULift.{u} I => F.obj (Z j.down)) := by
        obtain ⟨⟨b, hb⟩, hAdmFin⟩ := hAdm
        refine ⟨⟨b, fun j => (DerivedCategory.isGE_iff (F.obj (Z j.down)) b).mpr fun n hn => ?_⟩, fun n => ?_⟩
        · obtain ⟨eNat⟩ := mapDerivedCategory_homologyFunctorIso Fmod n
          exact (Fmod.map_isZero ((DerivedCategory.isGE_iff (Z j.down) b).mp (hb j.down) n hn)).of_iso
            (eNat.app (Z j.down))
        · refine ((hAdmFin n).image ULift.up).subset ?_
          intro j hj
          refine ⟨j.down, ?_, rfl⟩
          intro hz
          obtain ⟨eNat⟩ := mapDerivedCategory_homologyFunctorIso Fmod n
          exact hj ((Fmod.map_isZero hz).of_iso (eNat.app (Z j.down)))
      have hFColim := mapDerivedCategory_preservesCoproduct f hflat Z Y0 incl0 hY0
      exact hS_coprod (ULift.{u} I) (fun j => F.obj (Z j.down)) (fun j => hZ j.down)
        hFAdm (F.obj Y0) (fun j => F.map (incl0 j.down)) hFColim
  have hS0_gen : ∀ Y0 : Derived R0, IsBoundedSupported W0 Y0 → S0 Y0 := by
    intro Y0 ⟨hY0_bf, hY0_supp, ⟨b, hY0_le⟩⟩
    apply hgen (F.obj Y0)
    refine ⟨hpres_bf Y0 hY0_bf, fun n p hp => ?_, ⟨b, (DerivedCategory.isLE_iff (F.obj Y0) b).mpr fun n hn => ?_⟩⟩
    · obtain ⟨eH⟩ := hcoh_equiv Y0 n
      have hp_ten : p ∈ Module.support R (R ⊗[R0] cohomology Y0 n) :=
        (support_eq_of_linearEquiv eH) ▸ hp
      have hq : PrimeSpectrum.comap f p ∈ Module.support R0 (cohomology Y0 n) :=
        (mem_support_baseChange_iff (R0 := R0) (R := R) p).mp hp_ten
      exact hY0_supp n hq p rfl
    · obtain ⟨eNat⟩ := mapDerivedCategory_homologyFunctorIso Fmod n
      exact (Fmod.map_isZero ((DerivedCategory.isLE_iff Y0 b).mp hY0_le n hn)).of_iso (eNat.app Y0)
  have hS0_X0 : S0 X0 := hX0_gen S0 hS0_rel hS0_gen
  exact hS.2.1.of_iso eFX0 hS0_X0

end Glue

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_04690.main := by
  intro h1 h2 R _ _ W hW X
  constructor
  · intro ⟨hfin, hsupp⟩
    obtain ⟨R0, _, _, W0, hW0, X0, hfin0, hsupp0, hdesc⟩ :=
      universe_descent_forward W hW X hfin hsupp
    apply hdesc
    by_cases hhered : ∀ I : Ideal R0, Module.Projective R0 I
    · exact h1 R0 hhered W0 hW0 X0 hfin0 hsupp0
    · by_cases hle : ∃ b : ℤ, ∀ i : ℤ, b < i → IsZero (cohomology X0 i)
      · obtain ⟨b, hb⟩ := hle
        let _ : HasDerivedCategory (ModuleCat.{0} R0) := HasDerivedCategory.standard _
        have hX0_le : X0.IsLE b := (DerivedCategory.isLE_iff X0 b).mpr hb
        intro S _ hgen
        exact hgen X0 ⟨hfin0, hsupp0, ⟨b, hX0_le⟩⟩
      · exact h2 R0 hhered W0 hW0 X0 hfin0 hsupp0 hle
  · exact reverse_direction W X

end OMA.R_arxiv_2611_04690_R1
