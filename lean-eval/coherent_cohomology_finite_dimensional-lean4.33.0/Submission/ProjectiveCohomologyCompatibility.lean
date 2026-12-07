import Submission.ProjectiveTransportWrappers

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

noncomputable def localizationRestrictionCohomologyAddEquiv
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (degree : ℕ) :
    ((localizationSheafRestrictionFunctor R N r).obj F).H degree ≃+
      (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree :=
  (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj F)
    degree).symm.trans
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        (F.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) degree).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationGlobalSectionsExtAddHom_eq_restriction
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (degree : ℕ) (x : F.H degree) :
    localizationRestrictionCohomologyAddEquiv R N r F degree
        (localizationGlobalSectionsExtAddHom R N r F degree x) =
      Submission.CohomologyRestriction.restrictionFromGlobalAddHom
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) F degree x := by
  cases degree with
  | zero =>
      simp only [localizationRestrictionCohomologyAddEquiv,
        localizationGlobalSectionsExtAddHom,
        Submission.CohomologyRestriction.restrictionFromGlobalAddHom,
        Submission.CohomologyRestriction.topOverAddEquiv,
        AddEquiv.trans_apply, AddMonoidHom.coe_comp, Function.comp_apply]
      apply CategoryTheory.Abelian.Ext.addEquiv₀.injective
      simp [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv,
        Submission.AffineAcyclicity.topSheafCohomologyAddEquiv,
        Submission.Probe.ExtLift.extAddEquiv,
        Submission.Probe.ExtLift.extAddEquivZero,
        Submission.ExtRestriction.map,
        Submission.ExtRestriction.mapZero,
        Submission.CohomologyRestriction.restrictionAddHom]
      congr 1
      simp [Submission.SheafCohomology.hPrimeAddEquivOver,
        Submission.SheafCohomology.hPrimeTopAddEquivH,
        Submission.SheafCohomology.extPrecompIso,
        Submission.Probe.ExtLift.extAddEquiv,
        Submission.Probe.ExtLift.extAddEquivZero,
        Submission.Probe.ExtLift.addEquivZero_mkZero]
      repeat erw [Submission.Probe.ExtLift.addEquivZero_mkZero]
      erw [Submission.ExtRestriction.addEquivZero_precomp]
      exact localizationGlobalSectionsExtMap_transport_eq_restriction
        R N r F (CategoryTheory.Abelian.Ext.addEquiv₀ x)
  | succ k =>
      let I := injectiveResolution F
      let p := Submission.Probe.ExtLift.positiveRepresentative
        (Submission.Cech.sheafCohomologyUnit (T := scheme R N)) I k x
      rw [← p.extMk_eq]
      rw [localizationGlobalSectionsExtAddHom_extMk]
      simp only [localizationRestrictionCohomologyAddEquiv,
        Submission.CohomologyRestriction.restrictionFromGlobalAddHom,
        AddEquiv.trans_apply, AddMonoidHom.coe_comp, Function.comp_apply]
      rw [localizationMapResolution_extMk_eq_staged]
      change (localizationOpenImmersionCohomologyAddEquiv
          R N r F (k + 1)).symm
        ((localizationTopSheafCohomologyAddEquiv
          R N r F (k + 1)).symm
            ((localizationStagedTopResolution R N r F
              (injectiveResolution F)).extMk _ (k + 2) rfl _)) = _
      rw [localizationTopSheafCohomologyAddEquiv_symm_extMk_of_resolution]
      rw [localizationOpenResolution_extMk_eq_staged]
      rw [localizationOpenImmersionCohomologyAddEquiv_symm_extMk_of_resolution]
      erw [Submission.CohomologyRestriction.topOverAddEquiv_extMk_of_resolution]
      simp only [Submission.CohomologyRestriction.restrictionAddHom]
      rw [Submission.ExtRestriction.map_succ_extMk]
      congr 1
      exact localizationGlobalSectionsExtMap_transport_eq_restriction
        R N r (I.cocomplex.X (k + 1)) p.f

end

end Submission.ProjectiveSpace
