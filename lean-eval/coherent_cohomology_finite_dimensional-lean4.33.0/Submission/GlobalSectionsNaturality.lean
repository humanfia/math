import Submission.ProjectiveRestrictionComparison

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission

noncomputable section

noncomputable def globalSectionsHomologyAddEquivExtendedOfResolution
    {T : Type} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat}
    (I : InjectiveResolution F) (degree : ℕ) :
    ((Cech.sheafGlobalSectionsComplex I).homology degree : AddCommGrpCat) ≃+
      ((Cech.extendUpNat).obj
        (Cech.sheafGlobalSectionsComplex I)).homology (degree : ℤ) :=
  (Cech.extendUpNatHomologyIso
      (Cech.sheafGlobalSectionsComplex I) degree).symm
        |> Iso.addCommGroupIsoToAddEquiv

noncomputable def extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution
    {T : Type} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat}
    (I : InjectiveResolution F) (degree : ℕ) :
    (((Cech.extendUpNat).obj
      (Cech.sheafGlobalSectionsComplex I)).homology (degree : ℤ) :
        AddCommGrpCat) ≃+
      (Cech.sheafHomComplex I).homology (degree : ℤ) :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat
      (ComplexShape.up ℤ) (degree : ℤ)).mapIso
        (Cech.globalSectionsComplexIsoHomComplex I)
          |> Iso.addCommGroupIsoToAddEquiv

noncomputable def homComplexHomologyAddEquivSheafHOfResolution
    {T : Type} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat}
    (I : InjectiveResolution F) (degree : ℕ) :
    ((Cech.sheafHomComplex I).homology (degree : ℤ) : AddCommGrpCat) ≃+
      F.H degree :=
  (CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat) 0).obj
        (Cech.sheafCohomologyUnit (T := T)))
    I.cochainComplex (degree : ℤ)).trans I.extAddEquivCohomologyClass.symm

noncomputable def globalSectionsHomologyAddEquivSheafHOfResolution
    {T : Type} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat}
    (I : InjectiveResolution F) (degree : ℕ) :
    ((Cech.sheafGlobalSectionsComplex I).homology degree :
        AddCommGrpCat) ≃+ F.H degree :=
  Cech.globalSectionsHomologyAddEquivSheafHOfResolution I degree

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem globalSectionsHomologyAddEquivSheafHOfResolution_naturality
    {T : Type} [TopologicalSpace T]
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat}
    (g : F ⟶ G) (RF : InjectiveResolution F)
    (RG : InjectiveResolution G) (φ : InjectiveResolution.Hom RF RG g)
    (degree : ℕ)
    (x : (Cech.sheafGlobalSectionsComplex RF).homology degree) :
    globalSectionsHomologyAddEquivSheafHOfResolution RG degree
        (HomologicalComplex.homologyMap
          (Cech.sheafGlobalSectionsComplexMap RF φ) degree x) =
      Sheaf.H.map g degree
        (globalSectionsHomologyAddEquivSheafHOfResolution RF degree x) := by
  let globalMap := Cech.sheafGlobalSectionsComplexMap RF φ
  let homMap := Cech.sheafHomComplexMap RF φ
  have hExtension
      (y : (Cech.sheafGlobalSectionsComplex RF).homology degree) :
      globalSectionsHomologyAddEquivExtendedOfResolution RG degree
          (HomologicalComplex.homologyMap globalMap degree y) =
        HomologicalComplex.homologyMap
          ((Cech.extendUpNat).map globalMap) (degree : ℤ)
            (globalSectionsHomologyAddEquivExtendedOfResolution RF degree y) := by
    let eF := Cech.extendUpNatHomologyIso
      (Cech.sheafGlobalSectionsComplex RF) degree
    let eG := Cech.extendUpNatHomologyIso
      (Cech.sheafGlobalSectionsComplex RG) degree
    let sectionsMap := HomologicalComplex.homologyMap globalMap degree
    let extendedMap := HomologicalComplex.homologyMap
      ((Cech.extendUpNat).map globalMap) (degree : ℤ)
    have hForward : extendedMap ≫ eG.hom = eF.hom ≫ sectionsMap :=
      Cech.extendUpNatHomologyIso_naturality globalMap degree
    have hInverse : sectionsMap ≫ eG.inv = eF.inv ≫ extendedMap := by
      apply eG.comp_inv_eq.mpr
      calc
        sectionsMap = eF.inv ≫ (extendedMap ≫ eG.hom) :=
          eF.eq_inv_comp.mpr hForward.symm
        _ = (eF.inv ≫ extendedMap) ≫ eG.hom :=
          (Category.assoc _ _ _).symm
    change (ConcreteCategory.hom eG.inv)
        ((ConcreteCategory.hom sectionsMap) y) =
      (ConcreteCategory.hom extendedMap)
        ((ConcreteCategory.hom eF.inv) y)
    calc
      _ = (ConcreteCategory.hom (sectionsMap ≫ eG.inv)) y := rfl
      _ = (ConcreteCategory.hom (eF.inv ≫ extendedMap)) y :=
        congrArg (fun k => k y) hInverse
      _ = _ := rfl
  have hHomComplex
      (y : ((Cech.extendUpNat).obj
        (Cech.sheafGlobalSectionsComplex RF)).homology (degree : ℤ)) :
      extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution RG degree
          (HomologicalComplex.homologyMap
            ((Cech.extendUpNat).map globalMap) (degree : ℤ) y) =
        HomologicalComplex.homologyMap homMap (degree : ℤ)
          (extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution
            RF degree y) := by
    let eF := Cech.globalSectionsComplexIsoHomComplex RF
    let eG := Cech.globalSectionsComplexIsoHomComplex RG
    let extendedMap := HomologicalComplex.homologyMap
      ((Cech.extendUpNat).map globalMap) (degree : ℤ)
    let homologyHomMap := HomologicalComplex.homologyMap homMap (degree : ℤ)
    have hChain : (Cech.extendUpNat).map globalMap ≫ eG.hom =
        eF.hom ≫ homMap :=
      Cech.globalSectionsComplexIsoHomComplex_naturality RF φ
    have hForward : extendedMap ≫
        HomologicalComplex.homologyMap eG.hom (degree : ℤ) =
      HomologicalComplex.homologyMap eF.hom (degree : ℤ) ≫
        homologyHomMap := by
      calc
        _ = HomologicalComplex.homologyMap
            ((Cech.extendUpNat).map globalMap ≫ eG.hom) (degree : ℤ) :=
          (HomologicalComplex.homologyMap_comp _ _ (degree : ℤ)).symm
        _ = HomologicalComplex.homologyMap (eF.hom ≫ homMap)
            (degree : ℤ) :=
          congrArg (fun k => HomologicalComplex.homologyMap k (degree : ℤ))
            hChain
        _ = _ := HomologicalComplex.homologyMap_comp _ _ (degree : ℤ)
    change (ConcreteCategory.hom
        (HomologicalComplex.homologyMap eG.hom (degree : ℤ)))
          ((ConcreteCategory.hom extendedMap) y) =
      (ConcreteCategory.hom homologyHomMap)
        ((ConcreteCategory.hom
          (HomologicalComplex.homologyMap eF.hom (degree : ℤ))) y)
    calc
      _ = (ConcreteCategory.hom
          (extendedMap ≫ HomologicalComplex.homologyMap
            eG.hom (degree : ℤ))) y := rfl
      _ = (ConcreteCategory.hom
          (HomologicalComplex.homologyMap eF.hom (degree : ℤ) ≫
            homologyHomMap)) y := congrArg (fun k => k y) hForward
      _ = _ := rfl
  change homComplexHomologyAddEquivSheafHOfResolution RG degree
      (extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution RG degree
        (globalSectionsHomologyAddEquivExtendedOfResolution RG degree
          (HomologicalComplex.homologyMap
            (Cech.sheafGlobalSectionsComplexMap RF φ) degree x))) =
    Sheaf.H.map g degree
      (homComplexHomologyAddEquivSheafHOfResolution RF degree
        (extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution RF degree
          (globalSectionsHomologyAddEquivExtendedOfResolution RF degree x)))
  rw [hExtension, hHomComplex]
  exact Cech.extSheafH_naturality g RF RG φ degree _

end

end Submission

namespace Submission.ProjectiveSpace

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def localizationTwistRestrictedGlobalSectionsComplexMap
    (r : R) (d : ℤ) :
    Submission.Cech.sheafGlobalSectionsComplex
        (localizationTwistSourceResolution R N d) ⟶
      Submission.Cech.sheafGlobalSectionsComplex
        (localizationTwistMappedResolution R N r d) :=
  (NatTrans.mapHomologicalComplex
    (localizationGlobalSectionsNatTrans R N r)
    (ComplexShape.up ℕ)).app
      (localizationTwistSourceResolution R N d).cocomplex

lemma localizationTwistGlobalSectionsComplexMap_eq
    (r : R) (d : ℤ) :
    localizationTwistGlobalSectionsComplexMap R N r d =
      localizationTwistRestrictedGlobalSectionsComplexMap R N r d ≫
        Submission.Cech.sheafGlobalSectionsComplexMap
          (localizationTwistMappedResolution R N r d)
          (localizationTwistResolutionHom R N r d) := by
  rfl

noncomputable def localizationTwistRestrictionViaGlobalSectionsAddHom
    (r : R) (d : ℤ) (degree : ℕ) :
    (twist R N d).sheaf.H degree →+
      ((localizationSheafRestrictionFunctor R N r).obj
        (twist R N d).sheaf).H degree :=
  (Submission.globalSectionsHomologyAddEquivSheafHOfResolution
    (localizationTwistMappedResolution R N r d) degree).toAddMonoidHom.comp
      ((HomologicalComplex.homologyMap
        (localizationTwistRestrictedGlobalSectionsComplexMap R N r d)
          degree).hom.comp
        (globalSectionsHomologyAddEquivSheafH
          (twist R N d) degree).symm.toAddMonoidHom)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistGlobalCohomologyAddHom_factor
    (r : R) (d : ℤ) (degree : ℕ) (x : (twist R N d).sheaf.H degree) :
    localizationTwistGlobalCohomologyAddHom R N r d degree x =
      Sheaf.H.map (localizationTwistSheafRestrictionHom R N r d) degree
        (localizationTwistRestrictionViaGlobalSectionsAddHom
          R N r d degree x) := by
  let y := (globalSectionsHomologyAddEquivSheafH
    (twist R N d) degree).symm x
  let restrictedMap := localizationTwistRestrictedGlobalSectionsComplexMap
    R N r d
  let targetMap := Submission.Cech.sheafGlobalSectionsComplexMap
    (localizationTwistMappedResolution R N r d)
    (localizationTwistResolutionHom R N r d)
  have hnat := Submission.globalSectionsHomologyAddEquivSheafHOfResolution_naturality
    (localizationTwistSheafRestrictionHom R N r d)
    (localizationTwistMappedResolution R N r d)
    (localizationTwistTargetResolution R N r d)
    (localizationTwistResolutionHom R N r d) degree
    (HomologicalComplex.homologyMap restrictedMap degree y)
  change globalSectionsHomologyAddEquivSheafH
      (twist (Localization.Away r) N d) degree
        (HomologicalComplex.homologyMap
          (localizationTwistGlobalSectionsComplexMap R N r d) degree y) = _
  rw [localizationTwistGlobalSectionsComplexMap_eq]
  rw [HomologicalComplex.homologyMap_comp]
  exact hnat

end

end Submission.ProjectiveSpace
