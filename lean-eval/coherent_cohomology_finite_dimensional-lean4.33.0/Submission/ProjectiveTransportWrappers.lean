import Submission.ProjectiveCohomologyTransport

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def localizationOverResolution
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) :
    InjectiveResolution (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
  Submission.Probe.ExtLift.mapInjectiveResolution'
    ((Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) I

noncomputable def localizationOpenResolution
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) :
    InjectiveResolution
      ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact Submission.Probe.ExtLift.mapInjectiveResolution' (P ⋙ E) I

noncomputable def localizationStagedTopResolution
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) :
    InjectiveResolution ((localizationSheafRestrictionFunctor R N r).obj F) :=
  Submission.Probe.ExtLift.mapInjectiveResolution'
    (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso
        (localizationProjIsoPrincipalOpen R N r).symm)).functor
    (localizationOpenResolution R N r F I)

noncomputable def localizationStagedOpenResolution
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) :
    InjectiveResolution
      ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F) :=
  Submission.Probe.ExtLift.mapInjectiveResolution'
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafEquivOver.functor
    (localizationOverResolution R N r F I)

noncomputable def localizationStagedTopHom
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (scheme (Localization.Away r) N)) AddCommGrpCat)
    (degree : ℕ)
    (f : A ⟶ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.X degree) :
    A ⟶ (localizationStagedTopResolution R N r F I).cocomplex.X degree := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat ⥤ Sheaf
      (Opens.grothendieckTopology (scheme (Localization.Away r) N))
      AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)).functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  letI : H.Additive := Submission.AffineAcyclicity.topSheafEquiv_additive _
  exact f ≫ (Submission.Probe.ExtLift.mapInjectiveResolutionCompHom
    (P ⋙ E) H I).hom.f degree

noncomputable def localizationStagedOpenHom
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) AddCommGrpCat)
    (degree : ℕ)
    (f : A ⟶ (localizationOpenResolution R N r F I).cocomplex.X degree) :
    A ⟶ (localizationStagedOpenResolution R N r F I).cocomplex.X degree := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact f ≫ (Submission.Probe.ExtLift.mapInjectiveResolutionCompHom
    P E I).hom.f degree

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationStagedTopHom_cocycle
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (scheme (Localization.Away r) N)) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.X (k + 1))
    (hf : f ≫ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.d
        (k + 1) (k + 2) = 0) :
    localizationStagedTopHom R N r F I A (k + 1) f ≫
        (localizationStagedTopResolution R N r F I).cocomplex.d
          (k + 1) (k + 2) = 0 := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat ⥤ Sheaf
      (Opens.grothendieckTopology (scheme (Localization.Away r) N))
      AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)).functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  letI : H.Additive := Submission.AffineAcyclicity.topSheafEquiv_additive _
  exact (Submission.Probe.ExtLift.mapInjectiveResolutionCompCocycle
    (P ⋙ E) H I A k f hf).2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationStagedOpenHom_cocycle
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (localizationOpenResolution R N r F I).cocomplex.X (k + 1))
    (hf : f ≫ (localizationOpenResolution R N r F I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    localizationStagedOpenHom R N r F I A (k + 1) f ≫
        (localizationStagedOpenResolution R N r F I).cocomplex.d
          (k + 1) (k + 2) = 0 := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact (Submission.Probe.ExtLift.mapInjectiveResolutionCompCocycle
    P E I A k f hf).2

noncomputable def localizationTopSheafHomAddEquiv
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat) :
    ((constantSheaf (Opens.grothendieckTopology
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F) ≃+
      (Submission.Cech.sheafCohomologyUnit
        (T := scheme (Localization.Away r) N) ⟶
          (localizationSheafRestrictionFunctor R N r).obj F) :=
  Submission.AffineAcyclicity.topSheafHomAddEquiv
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F)

noncomputable def localizationTopSheafCohomologyAddEquiv
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (degree : ℕ) :
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F).H degree ≃+
      ((localizationSheafRestrictionFunctor R N r).obj F).H degree :=
  Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F) degree

noncomputable def localizationOpenImmersionHomAddEquiv
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat) :
    ((constantSheaf ((Opens.grothendieckTopology (scheme R N)).over
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
          F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) ≃+
      ((constantSheaf (Opens.grothendieckTopology
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) AddCommGrpCat).obj
          (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
            (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F) :=
  Submission.AffineAcyclicity.openImmersionHomAddEquiv
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
    (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))

noncomputable def localizationOpenImmersionCohomologyAddEquiv
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (degree : ℕ) :
    (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree ≃+
      ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F).H degree :=
  Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
    (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) degree

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationTopSheafCohomologyAddEquiv_symm_extMk_of_resolution
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) (k : ℕ)
    (f : Submission.Cech.sheafCohomologyUnit
        (T := scheme (Localization.Away r) N) ⟶
      (localizationStagedTopResolution R N r F I).cocomplex.X (k + 1))
    (hf : f ≫ (localizationStagedTopResolution R N r F I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    (localizationTopSheafCohomologyAddEquiv R N r F (k + 1)).symm
        ((localizationStagedTopResolution R N r F I).extMk
          f (k + 2) rfl hf) =
      (localizationOpenResolution R N r F I).extMk
        ((localizationTopSheafHomAddEquiv R N r
          (I.cocomplex.X (k + 1))).symm f)
        (k + 2) rfl (by
          exact Submission.Probe.ExtLift.symm_cocycle
            (Submission.AffineAcyclicity.topSheafEquiv
              (Scheme.forgetToTop.mapIso
                (localizationProjIsoPrincipalOpen R N r).symm)).functor _ _
            (Submission.AffineAcyclicity.topSheafHomAddEquiv
              (Scheme.forgetToTop.mapIso
                (localizationProjIsoPrincipalOpen R N r).symm))
            (fun a g =>
              Submission.AffineAcyclicity.topSheafHomAddEquiv_naturality
                (Scheme.forgetToTop.mapIso
                  (localizationProjIsoPrincipalOpen R N r).symm) a g)
            (localizationOpenResolution R N r F I) k f hf) := by
  exact Submission.AffineAcyclicity.topSheafCohomologyAddEquiv_symm_extMk_of_resolution
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F)
    (localizationOpenResolution R N r F I) k f hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationOpenImmersionCohomologyAddEquiv_symm_extMk_of_resolution
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) (k : ℕ)
    (f : (constantSheaf (Opens.grothendieckTopology
        (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) AddCommGrpCat).obj
          (AddCommGrpCat.of (ULift ℤ)) ⟶
      (localizationStagedOpenResolution R N r F I).cocomplex.X (k + 1))
    (hf : f ≫ (localizationStagedOpenResolution R N r F I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    (localizationOpenImmersionCohomologyAddEquiv R N r F (k + 1)).symm
        ((localizationStagedOpenResolution R N r F I).extMk
          f (k + 2) rfl hf) =
      (localizationOverResolution R N r F I).extMk
        ((localizationOpenImmersionHomAddEquiv R N r
          (I.cocomplex.X (k + 1))).symm f)
        (k + 2) rfl (by
          exact Submission.Probe.ExtLift.symm_cocycle
            (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafEquivOver.functor _ _
            (Submission.AffineAcyclicity.openImmersionHomAddEquiv
              (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
            (fun a g =>
              Submission.AffineAcyclicity.openImmersionHomAddEquiv_naturality
                (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) a g)
            (localizationOverResolution R N r F I) k f hf) := by
  exact Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_symm_extMk_of_resolution
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
    (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
    (localizationOverResolution R N r F I) k f hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationMapResolution_extMk_eq_staged
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (scheme (Localization.Away r) N)) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.X (k + 1))
    (hf : f ≫ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.d
        (k + 1) (k + 2) = 0) :
    (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).extMk
        f (k + 2) rfl hf =
      (localizationStagedTopResolution R N r F I).extMk
        f (k + 2) rfl hf := by
  exact localizationMapResolution_extMk_eq_top R N r F I A k f hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationOpenResolution_extMk_eq_staged
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (localizationOpenResolution R N r F I).cocomplex.X (k + 1))
    (hf : f ≫ (localizationOpenResolution R N r F I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    (localizationOpenResolution R N r F I).extMk f (k + 2) rfl hf =
      (localizationStagedOpenResolution R N r F I).extMk
        f (k + 2) rfl hf := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact Submission.Probe.ExtLift.mapInjectiveResolutionComp_extMk P E I A k f hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationMapResolution_extMk_eq_staged_hom
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (scheme (Localization.Away r) N)) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.X (k + 1))
    (hf : f ≫ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.d
        (k + 1) (k + 2) = 0) :
    (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).extMk
        f (k + 2) rfl hf =
      (localizationStagedTopResolution R N r F I).extMk
        (localizationStagedTopHom R N r F I A (k + 1) f)
        (k + 2) rfl (localizationStagedTopHom_cocycle
          R N r F I A k f hf) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat ⥤ Sheaf
      (Opens.grothendieckTopology (scheme (Localization.Away r) N))
      AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)).functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  letI : H.Additive := Submission.AffineAcyclicity.topSheafEquiv_additive _
  exact Submission.Probe.ExtLift.mapInjectiveResolutionComp_extMk_hom
    (P ⋙ E) H I A k f hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationOpenResolution_extMk_eq_staged_hom
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F)
    (A : Sheaf (Opens.grothendieckTopology
      (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (localizationOpenResolution R N r F I).cocomplex.X (k + 1))
    (hf : f ≫ (localizationOpenResolution R N r F I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    (localizationOpenResolution R N r F I).extMk f (k + 2) rfl hf =
      (localizationStagedOpenResolution R N r F I).extMk
        (localizationStagedOpenHom R N r F I A (k + 1) f)
        (k + 2) rfl (localizationStagedOpenHom_cocycle
          R N r F I A k f hf) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology (↥U)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact Submission.Probe.ExtLift.mapInjectiveResolutionComp_extMk_hom
    P E I A k f hf

end
end Submission.ProjectiveSpace
