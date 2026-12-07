import Submission.ProjectiveRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite Simplicial TensorProduct Module

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable instance localizationSheafRestrictionFunctor_additive (r : R) :
    (localizationSheafRestrictionFunctor R N r).Additive := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology U) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive :=
    Functor.additive_of_preserves_binary_products _
  change ((Opens.grothendieckTopology (scheme R N)).overPullback
      AddCommGrpCat U ⋙ E ⋙
        (Submission.AffineAcyclicity.topSheafEquiv
          (Scheme.forgetToTop.mapIso e.symm)).functor).Additive
  infer_instance

noncomputable instance localizationSheafRestrictionFunctor_preservesFiniteLimits
    (r : R) : PreservesFiniteLimits
      (localizationSheafRestrictionFunctor R N r) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology U) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology U) AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology (scheme (Localization.Away r) N))
        AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
          (Scheme.forgetToTop.mapIso e.symm)).functor
  letI : PreservesFiniteLimits (P ⋙ E) :=
    comp_preservesFiniteLimits P E
  change PreservesFiniteLimits
    (P ⋙ E ⋙ H)
  exact comp_preservesFiniteLimits (P ⋙ E) H

noncomputable instance localizationSheafRestrictionFunctor_preservesFiniteColimits
    (r : R) : PreservesFiniteColimits
      (localizationSheafRestrictionFunctor R N r) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology U) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology U) AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology (scheme (Localization.Away r) N))
        AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
          (Scheme.forgetToTop.mapIso e.symm)).functor
  letI : PreservesFiniteColimits (P ⋙ E) :=
    comp_preservesFiniteColimits P E
  change PreservesFiniteColimits
    (P ⋙ E ⋙ H)
  exact comp_preservesFiniteColimits (P ⋙ E) H

noncomputable instance localizationSheafRestrictionFunctor_preservesInjectiveObjects
    (r : R) : (localizationSheafRestrictionFunctor
      R N r).PreservesInjectiveObjects := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology U) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology U) AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology (scheme (Localization.Away r) N))
        AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
          (Scheme.forgetToTop.mapIso e.symm)).functor
  letI : (P ⋙ E).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_comp P E
  change (P ⋙ E ⋙ H).PreservesInjectiveObjects
  infer_instance

noncomputable def localizationTwistSheafRestrictionHom
    (r : R) (d : ℤ) :
    (localizationSheafRestrictionFunctor R N r).obj (twist R N d).sheaf ⟶
      (twist (Localization.Away r) N d).sheaf :=
  (localizationRestrictedTwistSheafIso R N r d).inv ≫
    (SheafOfModules.toSheaf
      (scheme (Localization.Away r) N).ringCatSheaf).map
        (localizationTwistIso R N r d).hom

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationRestrictedIntersectionSectionsIso_inv_comp
    (r : R) (d : ℤ) (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    (localizationSheafRestrictionIntersectionSectionsIso
        R N r (twist R N d).sheaf p x).inv ≫
      (localizationRestrictedTwistSheafIso R N r d).inv.hom.app
        (op (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x)) =
      (localizationRestrictedIntersectionSectionsIso R N r d p x).inv := by
  rfl

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionCechIso_twist_comp
    (r : R) (d : ℤ) :
    (localizationSheafRestrictionCechIso
        R N r (twist R N d).sheaf).hom ≫
      Submission.Cech.complexMap
        (standardOpen (Localization.Away r) N)
        (localizationRestrictedTwistSheafIso R N r d).inv =
    (localizationRestrictedCechIso R N r d).hom := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro b
  apply (Submission.Cech.cechCochainEquiv
    (standardOpen (Localization.Away r) N)
    ((twist R N d).restrict
      (localizationProjMap R N r)).sheaf.obj p).injective
  funext x
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
  erw [cechCochainEquiv_complexMap (Localization.Away r) N]
  change ConcreteCategory.hom
      ((localizationRestrictedTwistSheafIso R N r d).inv.hom.app
        (op (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x)))
      (Submission.Cech.cechCochainEquiv
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj
          (twist R N d).sheaf).obj p
        ((localizationSheafRestrictionCechXIso
          R N r (twist R N d).sheaf p).hom b) x) =
    Submission.Cech.cechCochainEquiv
      (standardOpen (Localization.Away r) N)
      ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.obj p
      ((localizationRestrictedCechXIso R N r d p).hom b) x
  rw [localizationSheafRestrictionCechXIso_hom_apply,
    localizationRestrictedCechXIso_hom_apply]
  rw [← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (localizationRestrictedIntersectionSectionsIso_inv_comp
      R N r d p x) _

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionCechHom_twist_comp
    (r : R) (d : ℤ) :
    localizationSheafRestrictionCechHom
        R N r (twist R N d).sheaf ≫
      Submission.Cech.complexMap
        (standardOpen (Localization.Away r) N)
        (localizationTwistSheafRestrictionHom R N r d) =
    geometricStandardCechRestriction R N (Localization.Away r) d := by
  rw [localizationTwistSheafRestrictionHom]
  rw [← cechComplexMap_comp]
  rw [localizationSheafRestrictionCechHom]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [localizationSheafRestrictionCechIso_twist_comp]
  rw [← Category.assoc, localizationImageStandardCechRestriction_comp]
  exact localizationRestrictedStandardCechRestriction_comp R N r d

noncomputable def localizationTwistSourceResolution (d : ℤ) :
    InjectiveResolution (twist R N d).sheaf :=
  injectiveResolution (twist R N d).sheaf

noncomputable def localizationTwistMappedResolution (r : R) (d : ℤ) :
    InjectiveResolution
      ((localizationSheafRestrictionFunctor R N r).obj
        (twist R N d).sheaf) :=
  Probe.ExtLift.mapInjectiveResolution'
    (localizationSheafRestrictionFunctor R N r)
    (localizationTwistSourceResolution R N d)

noncomputable def localizationTwistTargetResolution (r : R) (d : ℤ) :
    InjectiveResolution (twist (Localization.Away r) N d).sheaf :=
  injectiveResolution (twist (Localization.Away r) N d).sheaf

noncomputable def localizationTwistResolutionHom (r : R) (d : ℤ) :
    InjectiveResolution.Hom
      (localizationTwistMappedResolution R N r d)
      (localizationTwistTargetResolution R N r d)
      (localizationTwistSheafRestrictionHom R N r d) :=
  Probe.ExtLift.descHom
    (localizationTwistMappedResolution R N r d)
    (localizationTwistTargetResolution R N r d)
    (localizationTwistSheafRestrictionHom R N r d)

noncomputable def localizationTwistResolutionCechMap (r : R) (d : ℤ) :
    Submission.Cech.resolutionCechBicomplex
        (standardOpen R N) (localizationTwistSourceResolution R N d) ⟶
      Submission.Cech.resolutionCechBicomplex
        (standardOpen (Localization.Away r) N)
        (localizationTwistTargetResolution R N r d) := by
  let restrictedMap :=
    (NatTrans.mapHomologicalComplex
      (localizationSheafRestrictionCechNatTrans R N r)
      (ComplexShape.up ℕ)).app
        (localizationTwistSourceResolution R N d).cocomplex
  let targetMap :=
    ((Submission.Cech.sheafCechFunctor
      (standardOpen (Localization.Away r) N)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
          (localizationTwistResolutionHom R N r d).hom
  exact (HomologicalComplex₂.flipFunctor AddCommGrpCat
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
      (restrictedMap ≫ targetMap)

noncomputable def localizationTwistResolutionTotalMap (r : R) (d : ℤ) :
    Submission.Cech.resolutionCechTotal
        (standardOpen R N) (localizationTwistSourceResolution R N d) ⟶
      Submission.Cech.resolutionCechTotal
        (standardOpen (Localization.Away r) N)
        (localizationTwistTargetResolution R N r d) :=
  HomologicalComplex₂.total.map
    (localizationTwistResolutionCechMap R N r d) (ComplexShape.up ℕ)

noncomputable def localizationTwistGlobalSectionsComplexMap
    (r : R) (d : ℤ) :
    Submission.Cech.sheafGlobalSectionsComplex
        (localizationTwistSourceResolution R N d) ⟶
      Submission.Cech.sheafGlobalSectionsComplex
        (localizationTwistTargetResolution R N r d) := by
  let restrictedMap :=
    (NatTrans.mapHomologicalComplex
      (localizationGlobalSectionsNatTrans R N r)
      (ComplexShape.up ℕ)).app
        (localizationTwistSourceResolution R N d).cocomplex
  let targetMap :=
    ((preadditiveCoyoneda.obj
      (.op (Submission.Cech.sheafCohomologyUnit
        (T := scheme (Localization.Away r) N)))).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
            (localizationTwistResolutionHom R N r d).hom
  exact restrictedMap ≫ targetMap

noncomputable def localizationTwistCoefficientBicomplexMap
    (r : R) (d : ℤ) :
    Submission.Cech.coefficientCechBicomplex
        (standardOpen R N) (twist R N d).sheaf ⟶
      Submission.Cech.coefficientCechBicomplex
        (standardOpen (Localization.Away r) N)
        (twist (Localization.Away r) N d).sheaf :=
  (((CochainComplex.single₀ AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).map
      (geometricStandardCechRestriction R N (Localization.Away r) d))

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationTwistCoefficientCechSquare (r : R) (d : ℤ) :
    localizationTwistCoefficientBicomplexMap R N r d ≫
        Submission.Cech.coefficientCechToResolutionCech
          (standardOpen (Localization.Away r) N)
          (localizationTwistTargetResolution R N r d) =
      Submission.Cech.coefficientCechToResolutionCech
          (standardOpen R N) (localizationTwistSourceResolution R N d) ≫
        localizationTwistResolutionCechMap R N r d := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply HomologicalComplex.hom_ext
  intro q
  cases q with
  | zero =>
      have hflip (K : CochainComplex AddCommGrpCat.{0} ℕ) (k : ℕ) :
          ((Submission.Cech.singleFlipIso K).inv.f 0).f k = 𝟙 (K.X k) := by
        rfl
      simp [localizationTwistCoefficientBicomplexMap,
        localizationTwistResolutionCechMap,
        Submission.Cech.coefficientCechToResolutionCech]
      rw [hflip, hflip]
      let F : Sheaf (Opens.grothendieckTopology (scheme R N))
          AddCommGrpCat := (twist R N d).sheaf
      let L := localizationSheafRestrictionFunctor R N r
      let RF := localizationTwistSourceResolution R N d
      let RG := localizationTwistTargetResolution R N r d
      let g := localizationTwistSheafRestrictionHom R N r d
      let φ := localizationTwistResolutionHom R N r d
      have hι : g ≫ RG.ι.f 0 = L.map (RF.ι.f 0) ≫ φ.hom.f 0 := by
        have h :=
          (localizationTwistResolutionHom R N r d).ι_f_zero_comp_hom_f_zero.symm
        change localizationTwistSheafRestrictionHom R N r d ≫
            (localizationTwistTargetResolution R N r d).ι.f 0 =
          (localizationSheafRestrictionFunctor R N r).map
              ((localizationTwistSourceResolution R N d).ι.f 0) ≫
            (localizationTwistResolutionHom R N r d).hom.f 0 at h
        exact h
      have hchain :
          geometricStandardCechRestriction R N (Localization.Away r) d ≫
              Submission.Cech.complexMap
                (standardOpen (Localization.Away r) N) (RG.ι.f 0) =
            (localizationSheafRestrictionCechHom R N r F ≫
                Submission.Cech.complexMap
                  (standardOpen (Localization.Away r) N)
                  (L.map (RF.ι.f 0))) ≫
              Submission.Cech.complexMap
                (standardOpen (Localization.Away r) N) (φ.hom.f 0) := by
        calc
          _ = (localizationSheafRestrictionCechHom R N r F ≫
                Submission.Cech.complexMap
                  (standardOpen (Localization.Away r) N) g) ≫
              Submission.Cech.complexMap
                (standardOpen (Localization.Away r) N) (RG.ι.f 0) := by
            rw [localizationSheafRestrictionCechHom_twist_comp]
          _ = localizationSheafRestrictionCechHom R N r F ≫
              Submission.Cech.complexMap
                (standardOpen (Localization.Away r) N) (g ≫ RG.ι.f 0) := by
            rw [Category.assoc, cechComplexMap_comp]
          _ = localizationSheafRestrictionCechHom R N r F ≫
              Submission.Cech.complexMap
                (standardOpen (Localization.Away r) N)
                (L.map (RF.ι.f 0) ≫ φ.hom.f 0) := by rw [hι]
          _ = (localizationSheafRestrictionCechHom R N r F ≫
                Submission.Cech.complexMap
                  (standardOpen (Localization.Away r) N)
                  (L.map (RF.ι.f 0))) ≫
              Submission.Cech.complexMap
                (standardOpen (Localization.Away r) N) (φ.hom.f 0) := by
            rw [← cechComplexMap_comp, Category.assoc]
      have hp := HomologicalComplex.congr_hom hchain p
      simp only [HomologicalComplex.comp_f, Category.assoc] at hp
      first
        | exact hp
        | (simp only [Category.id_comp]; exact hp)
        | simpa using hp
  | succ q =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0
        ((standardCechComplex R N (twist R N d)).X p)
        (q + 1) (by omega)).eq_of_src _ _

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationGlobalSectionsToCechSquare
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat) :
    (CochainComplex.single₀ AddCommGrpCat).map
          (localizationSheafRestrictionGlobalSectionsMap R N r F) ≫
        (Submission.Cech.globalSectionsToCechNatTrans
          (standardOpen (Localization.Away r) N)).app
            ((localizationSheafRestrictionFunctor R N r).obj F) =
      (Submission.Cech.globalSectionsToCechNatTrans
          (standardOpen R N)).app F ≫
        localizationSheafRestrictionCechHom R N r F := by
  apply HomologicalComplex.Hom.ext
  funext degree
  cases degree with
  | zero =>
      apply ConcreteCategory.hom_ext
      intro a
      change (preadditiveCoyoneda.obj
        (.op (Submission.Cech.sheafCohomologyUnit
          (T := scheme R N)))).obj F at a
      apply (Submission.Cech.cechCochainEquiv
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj 0).injective
      funext x
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change Submission.Cech.cechCochainEquiv
          (standardOpen (Localization.Away r) N)
          ((localizationSheafRestrictionFunctor R N r).obj F).obj 0
          ((Submission.Cech.augmentation
            (standardOpen (Localization.Away r) N)
            ((localizationSheafRestrictionFunctor R N r).obj F).obj).f 0
              ((sheafHomEquivSectionsIso
                ((localizationSheafRestrictionFunctor R N r).obj F)).hom
                (localizationSheafRestrictionGlobalSectionsMap R N r F a))) x =
        Submission.Cech.cechCochainEquiv
          (standardOpen (Localization.Away r) N)
          ((localizationSheafRestrictionFunctor R N r).obj F).obj 0
          ((localizationSheafRestrictionCechHom R N r F).f 0
            ((Submission.Cech.augmentation (standardOpen R N) F.obj).f 0
              ((sheafHomEquivSectionsIso F).hom a))) x
      rw [Submission.Cech.augmentation_zero_components_fin]
      have hglobal := ConcreteCategory.congr_hom
        (localizationSheafRestrictionGlobalSectionsMap_comp_homEquivSections
          R N r F) a
      simp only [ConcreteCategory.comp_apply] at hglobal
      rw [hglobal]
      rw [localizationSheafRestrictionCechHom]
      rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
      let a₀ : F.obj.obj (op ⊤) := (sheafHomEquivSectionsIso F).hom a
      let b := (Submission.Cech.augmentation (standardOpen R N) F.obj).f 0
        (show ((CochainComplex.single₀ AddCommGrpCat).obj
          (F.obj.obj (op ⊤))).X 0 from a₀)
      change _ = Submission.Cech.cechCochainEquiv
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj 0
        ((localizationSheafRestrictionCechXIso R N r F 0).hom
          ((localizationImageStandardCechRestriction R N r F).f 0 b)) x
      rw [localizationSheafRestrictionCechXIso_hom_apply]
      change _ = ConcreteCategory.hom
        (localizationSheafRestrictionIntersectionSectionsIso
          R N r F 0 x).inv
        (Submission.Cech.cechCochainEquiv
          (localizationStandardRestrictedOpen R N r) F.obj 0
          (Submission.Cech.finCoverRestrict
            (standardOpen R N) (localizationStandardRestrictedOpen R N r)
            (localizationStandardRestrictedOpen_le R N r) F.obj 0 b) x)
      rw [Submission.Cech.finCoverRestrict_components]
      dsimp only [b]
      rw [Submission.Cech.augmentation_zero_components_fin]
      rw [← ConcreteCategory.comp_apply]
      rw [localizationSheafRestrictionSectionsIso_inv_naturality]
      rw [ConcreteCategory.comp_apply]
      dsimp only [localizationSheafRestrictionIntersectionSectionsIso,
        Iso.trans_inv, Iso.symm_inv]
      simp only [Functor.mapIso_hom, ConcreteCategory.comp_apply]
      apply congrArg (ConcreteCategory.hom
        (localizationSheafRestrictionSectionsIso R N r F
          (Submission.Cech.cechIntersection
            (standardOpen (Localization.Away r) N) x)).inv)
      dsimp only [a₀]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      apply ConcreteCategory.congr_hom
      erw [← F.obj.map_comp, ← F.obj.map_comp, ← F.obj.map_comp]
      congr 1
  | succ degree =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 _ (degree + 1) (by omega)).eq_of_src _ _

noncomputable def localizationTwistGlobalSectionsBicomplexMap
    (r : R) (d : ℤ) :
    Submission.Cech.globalSectionsBicomplex
        (localizationTwistSourceResolution R N d) ⟶
      Submission.Cech.globalSectionsBicomplex
        (localizationTwistTargetResolution R N r d) :=
  (CochainComplex.single₀ (CochainComplex AddCommGrpCat ℕ)).map
    (localizationTwistGlobalSectionsComplexMap R N r d)

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationTwistGlobalSectionsCechSquare (r : R) (d : ℤ) :
    localizationTwistGlobalSectionsBicomplexMap R N r d ≫
        Submission.Cech.globalSectionsToResolutionCech
          (standardOpen (Localization.Away r) N)
          (localizationTwistTargetResolution R N r d) =
      Submission.Cech.globalSectionsToResolutionCech
          (standardOpen R N) (localizationTwistSourceResolution R N d) ≫
        localizationTwistResolutionCechMap R N r d := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply HomologicalComplex.hom_ext
  intro q
  cases p with
  | zero =>
      simp [localizationTwistGlobalSectionsBicomplexMap,
        localizationTwistGlobalSectionsComplexMap,
        Submission.Cech.globalSectionsToResolutionCech,
        Submission.Cech.globalSectionsToResolutionCechCore,
        localizationTwistResolutionCechMap]
      have hflip (K : CochainComplex AddCommGrpCat.{0} ℕ) (k : ℕ) :
          ((Submission.Cech.singleFlipIso K).hom.f 0).f k = 𝟙 (K.X k) := by
        rfl
      rw [hflip, hflip]
      let Fq : Sheaf (Opens.grothendieckTopology (scheme R N))
          AddCommGrpCat :=
        (localizationTwistSourceResolution R N d).cocomplex.X q
      let Gq : Sheaf (Opens.grothendieckTopology
          (scheme (Localization.Away r) N)) AddCommGrpCat :=
        (localizationTwistTargetResolution R N r d).cocomplex.X q
      let φq : (localizationSheafRestrictionFunctor R N r).obj Fq ⟶ Gq :=
        (localizationTwistResolutionHom R N r d).hom.f q
      change (localizationGlobalSectionsNatTrans R N r).app Fq ≫
            (preadditiveCoyoneda.obj
              (.op (Submission.Cech.sheafCohomologyUnit
                (T := scheme (Localization.Away r) N)))).map φq ≫
              ((Submission.Cech.globalSectionsToCechNatTrans
                (standardOpen (Localization.Away r) N)).app Gq).f 0 =
        ((Submission.Cech.globalSectionsToCechNatTrans
            (standardOpen R N)).app Fq).f 0 ≫
          ((localizationSheafRestrictionCechNatTrans R N r).app Fq).f 0 ≫
            ((Submission.Cech.sheafCechFunctor
              (standardOpen (Localization.Away r) N)).map φq).f 0
      slice_lhs 2 3 =>
        exact HomologicalComplex.congr_hom
          ((Submission.Cech.globalSectionsToCechNatTrans
            (standardOpen (Localization.Away r) N)).naturality
              φq) 0
      rw [HomologicalComplex.comp_f]
      rw [← Category.assoc]
      have hcross := HomologicalComplex.congr_hom
        (localizationGlobalSectionsToCechSquare R N r Fq) 0
      simp only [HomologicalComplex.comp_f,
        CochainComplex.single₀_map_f_zero] at hcross
      slice_lhs 1 2 =>
        exact hcross
      rw [Category.assoc]
      rfl
  | succ p =>
      exact ((HomologicalComplex.eval AddCommGrpCat
        (ComplexShape.up ℕ) q).map_isZero
          (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℕ) 0
              (Submission.Cech.sheafGlobalSectionsComplex
                (localizationTwistSourceResolution R N d))
              (p + 1) (by omega))).eq_of_src _ _

noncomputable def localizationTwistCoefficientTotalMap (r : R) (d : ℤ) :=
  HomologicalComplex₂.total.map
    (localizationTwistCoefficientBicomplexMap R N r d) (ComplexShape.up ℕ)

noncomputable def localizationTwistGlobalSectionsBicomplexTotalMap
    (r : R) (d : ℤ) :=
  HomologicalComplex₂.total.map
    (localizationTwistGlobalSectionsBicomplexMap R N r d) (ComplexShape.up ℕ)

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationTwistCechToResolutionTotal_square
    [IsNoetherianRing R] (r : R) (d : ℤ) :
    geometricStandardCechRestriction R N (Localization.Away r) d ≫
        Submission.Cech.cechToResolutionTotal
          (twist (Localization.Away r) N d)
          (standardOpen (Localization.Away r) N) =
      Submission.Cech.cechToResolutionTotal
          (twist R N d) (standardOpen R N) ≫
        localizationTwistResolutionTotalMap R N r d := by
  have hTotal : localizationTwistCoefficientTotalMap R N r d ≫
        HomologicalComplex₂.total.map
          (Submission.Cech.coefficientCechToResolutionCech
            (standardOpen (Localization.Away r) N)
            (localizationTwistTargetResolution R N r d))
          (ComplexShape.up ℕ) =
      HomologicalComplex₂.total.map
          (Submission.Cech.coefficientCechToResolutionCech
            (standardOpen R N) (localizationTwistSourceResolution R N d))
          (ComplexShape.up ℕ) ≫
        localizationTwistResolutionTotalMap R N r d := by
    dsimp [localizationTwistCoefficientTotalMap,
      localizationTwistResolutionTotalMap]
    calc
      _ = HomologicalComplex₂.total.map
          (localizationTwistCoefficientBicomplexMap R N r d ≫
            Submission.Cech.coefficientCechToResolutionCech
              (standardOpen (Localization.Away r) N)
              (localizationTwistTargetResolution R N r d))
            (ComplexShape.up ℕ) :=
        (HomologicalComplex₂.total.map_comp _ _ (ComplexShape.up ℕ)).symm
      _ = HomologicalComplex₂.total.map
          (Submission.Cech.coefficientCechToResolutionCech
              (standardOpen R N) (localizationTwistSourceResolution R N d) ≫
            localizationTwistResolutionCechMap R N r d)
            (ComplexShape.up ℕ) := congrArg
        (fun k => HomologicalComplex₂.total.map k (ComplexShape.up ℕ))
        (localizationTwistCoefficientCechSquare R N r d)
      _ = _ := HomologicalComplex₂.total.map_comp _ _ (ComplexShape.up ℕ)
  have hRight : geometricStandardCechRestriction R N
        (Localization.Away r) d ≫
      (Submission.Cech.rightTotalIso
        (standardCechComplex (Localization.Away r) N
          (twist (Localization.Away r) N d))).inv =
    (Submission.Cech.rightTotalIso
      (standardCechComplex R N (twist R N d))).inv ≫
        localizationTwistCoefficientTotalMap R N r d := by
    simpa only [localizationTwistCoefficientTotalMap,
      localizationTwistCoefficientBicomplexMap] using
        Submission.Cech.rightTotalIso_inv_naturality
          (geometricStandardCechRestriction R N (Localization.Away r) d)
  change geometricStandardCechRestriction R N (Localization.Away r) d ≫
        (Submission.Cech.rightTotalIso
          (standardCechComplex (Localization.Away r) N
            (twist (Localization.Away r) N d))).inv ≫
          HomologicalComplex₂.total.map
            (Submission.Cech.coefficientCechToResolutionCech
              (standardOpen (Localization.Away r) N)
              (localizationTwistTargetResolution R N r d))
            (ComplexShape.up ℕ) =
    (Submission.Cech.rightTotalIso
      (standardCechComplex R N (twist R N d))).inv ≫
      HomologicalComplex₂.total.map
        (Submission.Cech.coefficientCechToResolutionCech
          (standardOpen R N) (localizationTwistSourceResolution R N d))
        (ComplexShape.up ℕ) ≫ localizationTwistResolutionTotalMap R N r d
  rw [← Category.assoc, hRight, Category.assoc, hTotal, ← Category.assoc]

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationTwistGlobalSectionsToResolutionTotal_square
    (r : R) (d : ℤ) :
    localizationTwistGlobalSectionsComplexMap R N r d ≫
        Submission.Cech.globalSectionsToResolutionTotal
          (twist (Localization.Away r) N d)
          (standardOpen (Localization.Away r) N) =
      Submission.Cech.globalSectionsToResolutionTotal
          (twist R N d) (standardOpen R N) ≫
        localizationTwistResolutionTotalMap R N r d := by
  have hTotal : localizationTwistGlobalSectionsBicomplexTotalMap R N r d ≫
        HomologicalComplex₂.total.map
          (Submission.Cech.globalSectionsToResolutionCech
            (standardOpen (Localization.Away r) N)
            (localizationTwistTargetResolution R N r d))
          (ComplexShape.up ℕ) =
      HomologicalComplex₂.total.map
          (Submission.Cech.globalSectionsToResolutionCech
            (standardOpen R N) (localizationTwistSourceResolution R N d))
          (ComplexShape.up ℕ) ≫
        localizationTwistResolutionTotalMap R N r d := by
    dsimp [localizationTwistGlobalSectionsBicomplexTotalMap,
      localizationTwistResolutionTotalMap]
    calc
      _ = HomologicalComplex₂.total.map
          (localizationTwistGlobalSectionsBicomplexMap R N r d ≫
            Submission.Cech.globalSectionsToResolutionCech
              (standardOpen (Localization.Away r) N)
              (localizationTwistTargetResolution R N r d))
            (ComplexShape.up ℕ) :=
        (HomologicalComplex₂.total.map_comp _ _ (ComplexShape.up ℕ)).symm
      _ = HomologicalComplex₂.total.map
          (Submission.Cech.globalSectionsToResolutionCech
              (standardOpen R N) (localizationTwistSourceResolution R N d) ≫
            localizationTwistResolutionCechMap R N r d)
            (ComplexShape.up ℕ) := congrArg
        (fun k => HomologicalComplex₂.total.map k (ComplexShape.up ℕ))
        (localizationTwistGlobalSectionsCechSquare R N r d)
      _ = _ := HomologicalComplex₂.total.map_comp _ _ (ComplexShape.up ℕ)
  have hLeft : localizationTwistGlobalSectionsComplexMap R N r d ≫
      (Submission.Cech.leftTotalIso
        (Submission.Cech.sheafGlobalSectionsComplex
          (localizationTwistTargetResolution R N r d))).inv =
    (Submission.Cech.leftTotalIso
      (Submission.Cech.sheafGlobalSectionsComplex
        (localizationTwistSourceResolution R N d))).inv ≫
      localizationTwistGlobalSectionsBicomplexTotalMap R N r d := by
    simpa only [localizationTwistGlobalSectionsBicomplexTotalMap,
      localizationTwistGlobalSectionsBicomplexMap] using
        Submission.Cech.leftTotalIso_inv_naturality
          (localizationTwistGlobalSectionsComplexMap R N r d)
  change localizationTwistGlobalSectionsComplexMap R N r d ≫
      (Submission.Cech.leftTotalIso
        (Submission.Cech.sheafGlobalSectionsComplex
          (localizationTwistTargetResolution R N r d))).inv ≫
        HomologicalComplex₂.total.map
          (Submission.Cech.globalSectionsToResolutionCech
            (standardOpen (Localization.Away r) N)
            (localizationTwistTargetResolution R N r d))
          (ComplexShape.up ℕ) =
    (Submission.Cech.leftTotalIso
      (Submission.Cech.sheafGlobalSectionsComplex
        (localizationTwistSourceResolution R N d))).inv ≫
      HomologicalComplex₂.total.map
        (Submission.Cech.globalSectionsToResolutionCech
          (standardOpen R N) (localizationTwistSourceResolution R N d))
        (ComplexShape.up ℕ) ≫ localizationTwistResolutionTotalMap R N r d
  rw [← Category.assoc, hLeft, Category.assoc, hTotal, ← Category.assoc]

noncomputable def globalSectionsHomologyAddEquivSheafH
    {X : Scheme.{0}} (M : X.Modules) (degree : ℕ) :
    ((Submission.Cech.sheafGlobalSectionsComplex
      (injectiveResolution M.sheaf)).homology degree : AddCommGrpCat) ≃+
        M.sheaf.H degree :=
  Submission.Cech.globalSectionsHomologyAddEquivSheafHOfResolution
    (injectiveResolution M.sheaf) degree

noncomputable def localizationTwistGlobalCohomologyAddHom
    (r : R) (d : ℤ) (degree : ℕ) :
    (twist R N d).sheaf.H degree →+
      (twist (Localization.Away r) N d).sheaf.H degree :=
  (globalSectionsHomologyAddEquivSheafH
    (twist (Localization.Away r) N d) degree).toAddMonoidHom.comp
      ((HomologicalComplex.homologyMap
        (localizationTwistGlobalSectionsComplexMap R N r d) degree).hom.comp
          (globalSectionsHomologyAddEquivSheafH
            (twist R N d) degree).symm.toAddMonoidHom)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem geometricStandardCechRestriction_to_globalCohomology
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (standardCechComplex R N (twist R N d)).homology degree) :
    standardCechAddEquivSheafH (Localization.Away r) N
        (twist (Localization.Away r) N d) degree
        (HomologicalComplex.homologyMap
          (geometricStandardCechRestriction R N (Localization.Away r) d)
          degree x) =
      localizationTwistGlobalCohomologyAddHom R N r d degree
        (standardCechAddEquivSheafH R N (twist R N d) degree x) := by
  let columnR := Submission.Cech.cechHomologyAddEquivResolutionTotal
    (twist R N d) (standardOpen R N)
      (standardIntersectionsAffine R N) degree
  let columnA := Submission.Cech.cechHomologyAddEquivResolutionTotal
    (twist (Localization.Away r) N d)
      (standardOpen (Localization.Away r) N)
      (standardIntersectionsAffine (Localization.Away r) N) degree
  let rowR := Submission.Cech.resolutionTotalHomologyAddEquivGlobalSections
    (twist R N d) (standardOpen R N) (iSup_standardOpen R N) degree
  let rowA := Submission.Cech.resolutionTotalHomologyAddEquivGlobalSections
    (twist (Localization.Away r) N d)
      (standardOpen (Localization.Away r) N)
      (iSup_standardOpen (Localization.Away r) N) degree
  let totalMap := HomologicalComplex.homologyMap
    (localizationTwistResolutionTotalMap R N r d) degree
  let globalMap := HomologicalComplex.homologyMap
    (localizationTwistGlobalSectionsComplexMap R N r d) degree
  have hColumn : columnA
      (HomologicalComplex.homologyMap
        (geometricStandardCechRestriction R N (Localization.Away r) d)
        degree x) = totalMap (columnR x) := by
    change HomologicalComplex.homologyMap
        (Submission.Cech.cechToResolutionTotal
          (twist (Localization.Away r) N d)
          (standardOpen (Localization.Away r) N)) degree
        (HomologicalComplex.homologyMap
          (geometricStandardCechRestriction R N (Localization.Away r) d)
          degree x) =
      HomologicalComplex.homologyMap
        (localizationTwistResolutionTotalMap R N r d) degree
        (HomologicalComplex.homologyMap
          (Submission.Cech.cechToResolutionTotal
            (twist R N d) (standardOpen R N)) degree x)
    have h := congrArg
      (fun k => HomologicalComplex.homologyMap k degree)
      (localizationTwistCechToResolutionTotal_square R N r d)
    rw [HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp] at h
    exact ConcreteCategory.congr_hom h x
  have hRow (y : (Submission.Cech.resolutionCechTotal
      (standardOpen R N)
      (localizationTwistSourceResolution R N d)).homology degree) :
      rowA (totalMap y) = globalMap (rowR y) := by
    let rowMapR := HomologicalComplex.homologyMap
      (Submission.Cech.globalSectionsToResolutionTotal
        (twist R N d) (standardOpen R N)) degree
    let rowMapA := HomologicalComplex.homologyMap
      (Submission.Cech.globalSectionsToResolutionTotal
        (twist (Localization.Away r) N d)
        (standardOpen (Localization.Away r) N)) degree
    have hForward : globalMap ≫ rowMapA = rowMapR ≫ totalMap := by
      dsimp [globalMap, rowMapA, rowMapR, totalMap]
      calc
        _ = HomologicalComplex.homologyMap
            (localizationTwistGlobalSectionsComplexMap R N r d ≫
              Submission.Cech.globalSectionsToResolutionTotal
                (twist (Localization.Away r) N d)
                (standardOpen (Localization.Away r) N)) degree :=
          (HomologicalComplex.homologyMap_comp _ _ degree).symm
        _ = HomologicalComplex.homologyMap
            (Submission.Cech.globalSectionsToResolutionTotal
                (twist R N d) (standardOpen R N) ≫
              localizationTwistResolutionTotalMap R N r d) degree :=
          congrArg (fun k => HomologicalComplex.homologyMap k degree)
            (localizationTwistGlobalSectionsToResolutionTotal_square R N r d)
        _ = _ := HomologicalComplex.homologyMap_comp _ _ degree
    letI : QuasiIso (Submission.Cech.globalSectionsToResolutionTotal
        (twist R N d) (standardOpen R N)) :=
      Submission.Cech.globalSectionsToTotal_quasiIso
        (standardOpen R N) (iSup_standardOpen R N)
        (localizationTwistSourceResolution R N d)
    letI : QuasiIso (Submission.Cech.globalSectionsToResolutionTotal
        (twist (Localization.Away r) N d)
        (standardOpen (Localization.Away r) N)) :=
      Submission.Cech.globalSectionsToTotal_quasiIso
        (standardOpen (Localization.Away r) N)
        (iSup_standardOpen (Localization.Away r) N)
        (localizationTwistTargetResolution R N r d)
    letI : IsIso rowMapR := by dsimp [rowMapR]; infer_instance
    letI : IsIso rowMapA := by dsimp [rowMapA]; infer_instance
    change (ConcreteCategory.hom (asIso rowMapA).inv)
        ((ConcreteCategory.hom totalMap) y) =
      (ConcreteCategory.hom globalMap)
        ((ConcreteCategory.hom (asIso rowMapR).inv) y)
    have hInverse : totalMap ≫ (asIso rowMapA).inv =
        (asIso rowMapR).inv ≫ globalMap := by
      apply (asIso rowMapA).comp_inv_eq.mpr
      calc
        totalMap = (asIso rowMapR).inv ≫
            (globalMap ≫ (asIso rowMapA).hom) :=
          (asIso rowMapR).eq_inv_comp.mpr hForward.symm
        _ = ((asIso rowMapR).inv ≫ globalMap) ≫
            (asIso rowMapA).hom := (Category.assoc _ _ _).symm
    calc
      _ = (ConcreteCategory.hom
          (totalMap ≫ (asIso rowMapA).inv)) y := rfl
      _ = (ConcreteCategory.hom
          ((asIso rowMapR).inv ≫ globalMap)) y :=
        congrArg (fun k => k y) hInverse
      _ = _ := rfl
  change globalSectionsHomologyAddEquivSheafH
      (twist (Localization.Away r) N d) degree
      (rowA (columnA
        (HomologicalComplex.homologyMap
          (geometricStandardCechRestriction R N (Localization.Away r) d)
          degree x))) =
    globalSectionsHomologyAddEquivSheafH
      (twist (Localization.Away r) N d) degree
      (globalMap ((globalSectionsHomologyAddEquivSheafH
        (twist R N d) degree).symm
          (globalSectionsHomologyAddEquivSheafH
            (twist R N d) degree (rowR (columnR x)))))
  rw [hColumn, hRow]
  rw [AddEquiv.symm_apply_apply]

noncomputable def localizationTwistDerivedRestrictionAddHom
    (r : R) (d : ℤ) (degree : ℕ) :
    (twist R N d).sheaf.H degree →+
      (twist (Localization.Away r) N d).sheaf.H degree :=
  (localizationTwistOverCohomologyAddEquiv
    R N r d degree).symm.toAddMonoidHom.comp
      (Submission.CohomologyRestriction.restrictionFromGlobalAddHom
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        (twist R N d).sheaf degree)

end

end Submission.ProjectiveSpace
