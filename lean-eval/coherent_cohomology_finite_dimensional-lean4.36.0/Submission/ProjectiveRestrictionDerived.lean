import Submission.GlobalSectionsNaturality

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def localizationSheafRestrictionCohomologyAddEquiv
    (r : R) (d : ℤ) (degree : ℕ) :
    ((localizationSheafRestrictionFunctor R N r).obj
      (twist R N d).sheaf).H degree ≃+
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree :=
  (Submission.AffineAcyclicity.sheafHCongr
    (localizationRestrictedTwistSheafIso R N r d).symm degree).trans
      (localizationRestrictedCohomologyAddEquiv R N r d degree)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistOverCohomologyAddEquiv_map_restrictionHom
    (r : R) (d : ℤ) (degree : ℕ)
    (y : ((localizationSheafRestrictionFunctor R N r).obj
      (twist R N d).sheaf).H degree) :
    localizationTwistOverCohomologyAddEquiv R N r d degree
        (Sheaf.H.map (localizationTwistSheafRestrictionHom R N r d)
          degree y) =
      localizationSheafRestrictionCohomologyAddEquiv R N r d degree y := by
  simp [localizationTwistOverCohomologyAddEquiv,
    localizationTwistSheafRestrictionHom,
    localizationSheafRestrictionCohomologyAddEquiv,
    localizationRestrictedCohomologyAddEquiv,
    Submission.AffineAcyclicity.sheafHCongr]
  apply congrArg (fun z =>
    (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) degree).symm z)
  apply (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj
      (twist R N d).sheaf) degree).injective
  erw [Submission.AffineAcyclicity.topSheafCohomologyAddEquiv_naturality
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    (Submission.AffineAcyclicity.overSheafEquivRestrict
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) (twist R N d)).inv]
  erw [(Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((twist R N d).restrict
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι).sheaf
    degree).apply_symm_apply]
  erw [(Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj
      (twist R N d).sheaf) degree).apply_symm_apply]
  simp only [← Sheaf.H.map_comp_apply]
  simp [localizationRestrictedTwistSheafIso]
  have h1 := Sheaf.H.map_comp_apply
    ((Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso (localizationProjIsoPrincipalOpen R N r)).symm).functor.map
        (Submission.AffineAcyclicity.overSheafEquivRestrict
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) (twist R N d)).hom)
    ((Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso (localizationProjIsoPrincipalOpen R N r)).symm).functor.map
        (Submission.AffineAcyclicity.overSheafEquivRestrict
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) (twist R N d)).inv) y
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id] at h1
  exact h1.symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistGlobalCohomologyAddHom_eq_restriction_of_via
    (r : R) (d : ℤ) (degree : ℕ)
    (h : ∀ x : (twist R N d).sheaf.H degree,
      localizationSheafRestrictionCohomologyAddEquiv R N r d degree
          (localizationTwistRestrictionViaGlobalSectionsAddHom
            R N r d degree x) =
        Submission.CohomologyRestriction.restrictionFromGlobalAddHom
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
          (twist R N d).sheaf degree x) :
    localizationTwistGlobalCohomologyAddHom R N r d degree =
      localizationTwistDerivedRestrictionAddHom R N r d degree := by
  ext x
  apply (localizationTwistOverCohomologyAddEquiv
    R N r d degree).injective
  rw [localizationTwistGlobalCohomologyAddHom_factor]
  rw [localizationTwistOverCohomologyAddEquiv_map_restrictionHom]
  rw [h]
  simp [localizationTwistDerivedRestrictionAddHom]

end

end Submission.ProjectiveSpace
