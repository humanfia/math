import Submission.CohomologyTransportResolution

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem localizationGlobalSectionsExtAddHom_extMk
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (k : ℕ)
    (f : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶
      (injectiveResolution F).cocomplex.X (k + 1))
    (hf : f ≫ (injectiveResolution F).cocomplex.d (k + 1) (k + 2) = 0) :
    localizationGlobalSectionsExtAddHom R N r F (k + 1)
        ((injectiveResolution F).extMk f (k + 2) rfl hf) =
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        (localizationSheafRestrictionFunctor R N r)
        (injectiveResolution F)).extMk
          (localizationGlobalSectionsExtMap R N r F (k + 1) f)
          (k + 2) rfl (by
            exact Submission.ExtRestriction.mapped_cocycle
              (injectiveResolution F)
              (Submission.Probe.ExtLift.mapInjectiveResolution'
                (localizationSheafRestrictionFunctor R N r)
                (injectiveResolution F)) _ _
              (localizationGlobalSectionsExtMap R N r F)
              (localizationGlobalSectionsExtMap_naturality R N r F)
              k f hf) := by
  exact Submission.ExtRestriction.map_succ_extMk
    (injectiveResolution F)
    (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) (injectiveResolution F))
    _ _ (localizationGlobalSectionsExtMapZero R N r F)
    (localizationGlobalSectionsExtMap R N r F)
    (localizationGlobalSectionsExtMap_naturality R N r F) k f hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationMapResolution_extMk_eq_top
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (I : InjectiveResolution F) (A : Sheaf
      (Opens.grothendieckTopology (scheme (Localization.Away r) N)) AddCommGrpCat)
    (k : ℕ)
    (f : A ⟶ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.X (k + 1))
    (hf : f ≫ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).cocomplex.d
        (k + 1) (k + 2) = 0) :
    (Submission.Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) I).extMk
        f (k + 2) rfl hf =
      let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
      let P := (Opens.grothendieckTopology (scheme R N)).overPullback
        AddCommGrpCat U
      let E := U.sheafEquivOver.functor
      let H := (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)).functor
      (Submission.Probe.ExtLift.mapInjectiveResolution' H
        (Submission.Probe.ExtLift.mapInjectiveResolution' (P ⋙ E) I)).extMk
          f (k + 2) rfl hf := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let P : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat ⥤
      Sheaf ((Opens.grothendieckTopology (scheme R N)).over U) AddCommGrpCat :=
    (Opens.grothendieckTopology (scheme R N)).overPullback AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology (scheme R N)).over U)
      AddCommGrpCat ⥤ Sheaf (Opens.grothendieckTopology U) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let H : Sheaf (Opens.grothendieckTopology U) AddCommGrpCat ⥤ Sheaf
      (Opens.grothendieckTopology (scheme (Localization.Away r) N))
      AddCommGrpCat := (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)).functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact Submission.Probe.ExtLift.mapInjectiveResolutionComp_extMk
    (P ⋙ E) H I A k f hf

end

end Submission.ProjectiveSpace
