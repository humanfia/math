import Submission.ProjectiveRestrictionDerived

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def localizationGlobalSectionsExtMapZero
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) :
    (Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶ F) →+
      (Submission.Cech.sheafCohomologyUnit
        (T := scheme (Localization.Away r) N) ⟶
          (localizationSheafRestrictionFunctor R N r).obj F) :=
  (localizationSheafRestrictionGlobalSectionsMap R N r F).hom

noncomputable def localizationGlobalSectionsExtMap
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) (degree : ℕ) :
    (Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶
      (injectiveResolution F).cocomplex.X degree) →+
    (Submission.Cech.sheafCohomologyUnit
        (T := scheme (Localization.Away r) N) ⟶
      (Probe.ExtLift.mapInjectiveResolution'
        (localizationSheafRestrictionFunctor R N r)
          (injectiveResolution F)).cocomplex.X degree) :=
  (localizationSheafRestrictionGlobalSectionsMap R N r
    ((injectiveResolution F).cocomplex.X degree)).hom

theorem localizationGlobalSectionsExtMap_naturality
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) {i j : ℕ}
    (p : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶
      (injectiveResolution F).cocomplex.X i) :
    localizationGlobalSectionsExtMap R N r F i p ≫
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)).cocomplex.d i j =
      localizationGlobalSectionsExtMap R N r F j
        (p ≫ (injectiveResolution F).cocomplex.d i j) := by
  change localizationSheafRestrictionGlobalSectionsMap R N r
      ((injectiveResolution F).cocomplex.X i) p ≫
        (localizationSheafRestrictionFunctor R N r).map
          ((injectiveResolution F).cocomplex.d i j) =
    localizationSheafRestrictionGlobalSectionsMap R N r
      ((injectiveResolution F).cocomplex.X j)
        (p ≫ (injectiveResolution F).cocomplex.d i j)
  have h := ConcreteCategory.congr_hom
    (localizationSheafRestrictionGlobalSectionsMap_naturality R N r
      ((injectiveResolution F).cocomplex.d i j)) p
  change localizationSheafRestrictionGlobalSectionsMap R N r
      ((injectiveResolution F).cocomplex.X i) p ≫
        (localizationSheafRestrictionFunctor R N r).map
          ((injectiveResolution F).cocomplex.d i j) =
    localizationSheafRestrictionGlobalSectionsMap R N r
      ((injectiveResolution F).cocomplex.X j)
        (p ≫ (injectiveResolution F).cocomplex.d i j) at h
  exact h

noncomputable def localizationGlobalSectionsExtAddHom
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) (degree : ℕ) :
    F.H degree →+
      ((localizationSheafRestrictionFunctor R N r).obj F).H degree :=
  ExtRestriction.map (injectiveResolution F)
    (Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) (injectiveResolution F))
    (Submission.Cech.sheafCohomologyUnit (T := scheme R N))
    (Submission.Cech.sheafCohomologyUnit
      (T := scheme (Localization.Away r) N))
    (localizationGlobalSectionsExtMapZero R N r F)
    (localizationGlobalSectionsExtMap R N r F)
    (localizationGlobalSectionsExtMap_naturality R N r F) degree

end

end Submission.ProjectiveSpace
