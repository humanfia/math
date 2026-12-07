import Submission.HigherDirectImageRestrictionScalar

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{0}}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma nestedModuleRestrictIso_hom_app
    {S : Scheme.{0}} (N : S.Modules)
    {A B : S.Opens} (h : B ≤ A) (T : (B : Scheme).Opens) :
    (nestedModuleRestrictIso N h).hom.app T =
      N.presheaf.map
        (eqToHom (show B.ι ''ᵁ T =
          A.ι ''ᵁ (S.homOfLE h ''ᵁ T) by
            simpa only [Scheme.homOfLE_ι] using
              Scheme.Hom.comp_image (S.homOfLE h) A.ι T)).op := by
  change
    ((Scheme.Modules.restrictFunctorComp
      (S.homOfLE h) A.ι).inv.app N).app T ≫
      ((Scheme.Modules.restrictFunctorCongr
        (show S.homOfLE h ≫ A.ι = B.ι by
          rw [Scheme.homOfLE_ι])).hom.app N).app T = _
  have h₁ := Scheme.Modules.restrictFunctorComp_inv_app_app
    (f := S.homOfLE h) (g := A.ι) (U := T) N
  have h₂ := Scheme.Modules.restrictFunctorCongr_hom_app_app
    (f := S.homOfLE h ≫ A.ι) (g := B.ι)
    (show S.homOfLE h ≫ A.ι = B.ι by
      rw [Scheme.homOfLE_ι]) (U := T) N
  rw [h₁, h₂]
  calc
    _ = N.presheaf.map (_ ≫ _) := (N.presheaf.map_comp _ _).symm
    _ = _ := congrArg N.presheaf.map (Subsingleton.elim _ _)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma restrictMorphismPreimageIso_hom_app
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    (V : (U : Scheme).Opens)
    (T : ((f ∣_ U) ⁻¹ᵁ V : Scheme).Opens) :
    (restrictMorphismPreimageIso f M U V).hom.app T =
      M.presheaf.map
        (eqToHom (show
          (f ⁻¹ᵁ U).ι ''ᵁ (((f ∣_ U) ⁻¹ᵁ V).ι ''ᵁ T) =
            (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι ''ᵁ
              ((morphismRestrictPreimageIso f U V).hom ''ᵁ T) by
          rw [← Scheme.Hom.comp_image, ← Scheme.Hom.comp_image]
          simp only [morphismRestrictPreimageIso_hom_ι])).op := by
  change
    ((Scheme.Modules.restrictFunctorComp
      (morphismRestrictPreimageIso f U V).hom
      (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).inv.app M).app T ≫
      ((Scheme.Modules.restrictFunctorCongr
        (morphismRestrictPreimageIso_hom_ι f U V)).hom.app M).app T ≫
      ((Scheme.Modules.restrictFunctorComp
        ((f ∣_ U) ⁻¹ᵁ V).ι (f ⁻¹ᵁ U).ι).hom.app M).app T = _
  rw [Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app]
  rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma restrictMorphismPreimageTargetIso_hom_app
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    {V W : (U : Scheme).Opens} (h : W ≤ V)
    (T : ((f ∣_ U) ⁻¹ᵁ W : Scheme).Opens) :
    (restrictMorphismPreimageTargetIso f M U h).hom.app T =
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M).presheaf.map
        (eqToHom (show
          ((f ∣_ U) ⁻¹ᵁ W).ι ''ᵁ T =
            ((f ∣_ U) ⁻¹ᵁ V).ι ''ᵁ
              ((f ⁻¹ᵁ U : Scheme).homOfLE
                ((f ∣_ U).preimage_mono h) ''ᵁ T) by
          simpa only [Scheme.homOfLE_ι] using
            Scheme.Hom.comp_image
              ((f ⁻¹ᵁ U : Scheme).homOfLE
                ((f ∣_ U).preimage_mono h))
              ((f ∣_ U) ⁻¹ᵁ V).ι T)).op := by
  exact nestedModuleRestrictIso_hom_app
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
    ((f ∣_ U).preimage_mono h) T

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma restrictMorphismPreimageSourceIso_hom_app
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    {V W : (U : Scheme).Opens} (h : W ≤ V)
    (T : ((f ∣_ U) ⁻¹ᵁ W : Scheme).Opens) :
    (restrictMorphismPreimageSourceIso f M U h).hom.app T =
      M.presheaf.map
        (eqToHom (show
          (f ⁻¹ᵁ (U.ι ''ᵁ W)).ι ''ᵁ
              ((morphismRestrictPreimageIso f U W).hom ''ᵁ T) =
            (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι ''ᵁ
              ((morphismRestrictPreimageIso f U V).hom ''ᵁ
                ((f ⁻¹ᵁ U : Scheme).homOfLE
                  ((f ∣_ U).preimage_mono h) ''ᵁ T)) by
          let kZ := (f ⁻¹ᵁ U : Scheme).homOfLE
            ((f ∣_ U).preimage_mono h)
          let kD := X.homOfLE (f.preimage_mono (U.ι.image_mono h))
          let eV := morphismRestrictPreimageIso f U V
          let eW := morphismRestrictPreimageIso f U W
          have hkD : kD ≫ (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι =
              (f ⁻¹ᵁ (U.ι ''ᵁ W)).ι := by
            rw [Scheme.homOfLE_ι]
          have hcomp :
              eW.hom ≫ (f ⁻¹ᵁ (U.ι ''ᵁ W)).ι =
                kZ ≫ eV.hom ≫ (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι := by
            rw [← hkD]
            simpa only [Category.assoc] using congrArg
              (fun q => q ≫ (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι)
              (morphismRestrictPreimageIso_hom_naturality f U h).symm
          apply TopologicalSpace.Opens.ext
          simp only [Scheme.Hom.coe_image, Set.image_image]
          refine congrArg
            (fun q : (TopCat.of ((f ∣_ U) ⁻¹ᵁ W : Scheme)) →
                TopCat.of X =>
              q '' (T : Set (TopCat.of ((f ∣_ U) ⁻¹ᵁ W : Scheme)))) ?_
          funext x
          exact congrArg (fun q => q.base x) hcomp)).op := by
  let kD := X.homOfLE (f.preimage_mono (U.ι.image_mono h))
  let kZ := (f ⁻¹ᵁ U : Scheme).homOfLE ((f ∣_ U).preimage_mono h)
  let eV := morphismRestrictPreimageIso f U V
  let eW := morphismRestrictPreimageIso f U W
  let DV := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let MV := (Scheme.Modules.restrictFunctor DV.ι).obj M
  change
    ((Scheme.Modules.restrictFunctorComp kZ eV.hom).inv.app MV).app T ≫
      ((Scheme.Modules.restrictFunctorCongr
        (morphismRestrictPreimageIso_hom_naturality f U h)).hom.app MV).app T ≫
      ((Scheme.Modules.restrictFunctorComp eW.hom kD).hom.app MV).app T ≫
      ((Scheme.Modules.restrictFunctor eW.hom).map
        (nestedModuleRestrictIso M
          (f.preimage_mono (U.ι.image_mono h))).hom).app T = _
  rw [Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    restrictFunctor_map_app,
    nestedModuleRestrictIso_hom_app]
  rw [Scheme.Modules.restrict_map M DV.ι,
    Scheme.Modules.restrict_map M DV.ι,
    Scheme.Modules.restrict_map M DV.ι]
  repeat rw [← M.presheaf.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem restrictMorphismPreimageIso_restrict
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    {V W : (U : Scheme).Opens} (h : W ≤ V) :
    let P := f ⁻¹ᵁ U
    let kZ := (P : Scheme).homOfLE ((f ∣_ U).preimage_mono h)
    (Scheme.Modules.restrictFunctor kZ).map
          (restrictMorphismPreimageIso f M U V).hom ≫
        (restrictMorphismPreimageTargetIso f M U h).hom =
      (restrictMorphismPreimageSourceIso f M U h).hom ≫
        (restrictMorphismPreimageIso f M U W).hom := by
  dsimp only
  apply Scheme.Modules.hom_ext
  intro T
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    restrictFunctor_map_app,
    restrictMorphismPreimageIso_hom_app,
    restrictMorphismPreimageTargetIso_hom_app,
    restrictMorphismPreimageSourceIso_hom_app,
    restrictMorphismPreimageIso_hom_app]
  rw [Scheme.Modules.restrict_map M (f ⁻¹ᵁ U).ι]
  rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

noncomputable def overCohomologyRestrictAddEquiv
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) :
    (M.sheaf.over (f ⁻¹ᵁ (U.ι ''ᵁ V))).H n ≃+
      (((Scheme.Modules.restrictFunctor
        (f ⁻¹ᵁ U).ι).obj M).sheaf.over ((f ∣_ U) ⁻¹ᵁ V)).H n :=
  (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
      (f ⁻¹ᵁ (U.ι ''ᵁ V))
      (M.sheaf.over (f ⁻¹ᵁ (U.ι ''ᵁ V))) n).trans <|
    (Submission.AffineAcyclicity.sheafHCongr
      (Submission.AffineAcyclicity.overSheafEquivRestrict
        (f ⁻¹ᵁ (U.ι ''ᵁ V)) M) n).trans <|
    (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
      (Scheme.forgetToTop.mapIso
        (morphismRestrictPreimageIso f U V).symm)
      ((Scheme.Modules.restrictFunctor
        (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf n).trans <|
    (Submission.AffineAcyclicity.sheafHCongr
      (restrictMorphismPreimageSheafIso f M U V) n).trans <|
    (Submission.AffineAcyclicity.sheafHCongr
      (Submission.AffineAcyclicity.overSheafEquivRestrict
        ((f ∣_ U) ⁻¹ᵁ V)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)) n).symm.trans <|
    (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
      ((f ∣_ U) ⁻¹ᵁ V)
      (((Scheme.Modules.restrictFunctor
        (f ⁻¹ᵁ U).ι).obj M).sheaf.over ((f ∣_ U) ⁻¹ᵁ V)) n).symm

noncomputable def cohomologyRestrictMiddleAddEquiv
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) :
    ((Scheme.Modules.restrictFunctor
      (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf.H n ≃+
      ((Scheme.Modules.restrictFunctor ((f ∣_ U) ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)).sheaf.H n :=
  (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso
      (morphismRestrictPreimageIso f U V).symm)
    ((Scheme.Modules.restrictFunctor
      (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf n).trans <|
    Submission.AffineAcyclicity.sheafHCongr
      (restrictMorphismPreimageSheafIso f M U V) n

noncomputable def moduleOverCohomologyAddEquiv
    {S : Scheme.{0}} (N : S.Modules) (n : ℕ) (A : S.Opens) :
    (N.sheaf.over A).H n ≃+
      ((Scheme.Modules.restrictFunctor A.ι).obj N).sheaf.H n :=
  (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
      A (N.sheaf.over A) n).trans <|
    Submission.AffineAcyclicity.sheafHCongr
      (Submission.AffineAcyclicity.overSheafEquivRestrict A N) n

noncomputable def moduleCohomologyRestrictionAddHom
    {S : Scheme.{0}} (N : S.Modules) (n : ℕ)
    {A B : S.Opens} (h : B ≤ A) :
    ((Scheme.Modules.restrictFunctor A.ι).obj N).sheaf.H n →+
      ((Scheme.Modules.restrictFunctor B.ι).obj N).sheaf.H n :=
  (moduleOverCohomologyAddEquiv N n B).toAddMonoidHom.comp <|
    (Submission.CohomologyRestriction.restrictionAddHom
      (homOfLE h) N.sheaf n).comp <|
    (moduleOverCohomologyAddEquiv N n A).symm.toAddMonoidHom

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem cohomologyPresheafRestrictTop_extMk_of_resolution
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens) (V : (U : Scheme).Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj
          (yoneda.obj (f ⁻¹ᵁ (U.ι ''ᵁ V)) ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
        (Scheme.forgetToTop.mapIso
          (morphismRestrictPreimageIso f U V).symm)
        ((Scheme.Modules.restrictFunctor
          (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf (k + 1)
        (hPrimeRestrictAddEquiv M (k + 1)
          (f ⁻¹ᵁ (U.ι ''ᵁ V))
          (I.extMk a (k + 2) rfl ha)) =
      (cohomologyPresheafRestrictTopResolution f M I U V).extMk
        (cohomologyPresheafRestrictTopRepresentative f M I U V k a)
        (k + 2) rfl
        (cohomologyPresheafRestrictTopRepresentative_cocycle
          f M I U V k a ha) := by
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let H := Scheme.forgetToTop.mapIso
    (morphismRestrictPreimageIso f U V).symm
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let IW := hPrimeRestrictTargetResolution M I W
  let b := hPrimeRestrictTargetRepresentative M I W k a
  have h₀ := hPrimeRestrictAddEquiv_extMk_of_resolution M I W k a ha
  have hb := hPrimeRestrictTargetRepresentative_cocycle M I W k a ha
  have h₁ :=
    Submission.AffineAcyclicity.topSheafCohomologyAddEquiv_extMk_of_resolution
      H MW.sheaf IW k b hb
  calc
    _ = Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
        H MW.sheaf (k + 1)
        (IW.extMk b (k + 2) rfl hb) := by
          exact congrArg
            (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
              H MW.sheaf (k + 1)) h₀
    _ = _ := h₁

end Submission.HigherDirectImage
