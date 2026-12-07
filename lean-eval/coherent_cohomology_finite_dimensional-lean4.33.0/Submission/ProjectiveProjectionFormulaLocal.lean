import Submission.ProjectiveProjectionFormula

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormulaLocal

noncomputable section

open AlgebraicGeometry.ProjectiveSpectrum

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def chartMap (j : Fin (N + 1)) :
    (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j : Scheme) ⟶
      (Submission.ProjectiveSpace.standardOpen R N j : Scheme) :=
  i ∣_ Submission.ProjectiveSpace.standardOpen R N j

@[reassoc]
lemma chartMap_ι (j : Fin (N + 1)) :
    chartMap R N i j ≫
        (Submission.ProjectiveSpace.standardOpen R N j).ι =
      (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j).ι ≫ i :=
  morphismRestrict_ι _ _

noncomputable def pullbackRestrictIso
    (d : ℤ) (j : Fin (N + 1)) :
    (Scheme.Modules.pullback (chartMap R N i j)).obj
        ((Submission.ProjectiveSpace.twist R N d).restrict
          (Submission.ProjectiveSpace.standardOpen R N j).ι) ≅
      ((Scheme.Modules.pullback i).obj
        (Submission.ProjectiveSpace.twist R N d)).restrict
          (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j).ι :=
  (Scheme.Modules.pullback (chartMap R N i j)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (Submission.ProjectiveSpace.standardOpen R N j).ι).app
          (Submission.ProjectiveSpace.twist R N d)) ≪≫
    (Scheme.Modules.pullbackComp
      (chartMap R N i j)
      (Submission.ProjectiveSpace.standardOpen R N j).ι).app
        (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.pullbackCongr (chartMap_ι R N i j)).app
      (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.pullbackComp
      (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j).ι
      i).symm.app
        (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback
      (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j).ι).symm.app
        ((Scheme.Modules.pullback i).obj
          (Submission.ProjectiveSpace.twist R N d))

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def pullbackTwistRestrictFreeIso
    (d : ℤ) (j : Fin (N + 1)) :
    SheafOfModules.free PUnit ≅
      ((Scheme.Modules.pullback i).obj
        (Submission.ProjectiveSpace.twist R N d)).restrict
          (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j).ι :=
  (Submission.ProjectiveTwistBaseChange.pullbackFreeIso
      (chartMap R N i j)).symm ≪≫
    (Scheme.Modules.pullback (chartMap R N i j)).mapIso
      (Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
        R N d j) ≪≫
    pullbackRestrictIso R N i d j

noncomputable def pullbackTwistSectionsIso
    (d : ℤ) (j : Fin (N + 1))
    (U : (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j : Scheme).Opens) :
    (SheafOfModules.free PUnit).val.obj (.op U) ≅
      (((Scheme.Modules.pullback i).obj
        (Submission.ProjectiveSpace.twist R N d)).restrict
          (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j).ι).val.obj (.op U) where
  hom := (pullbackTwistRestrictFreeIso R N i d j).hom.val.app (.op U)
  inv := (pullbackTwistRestrictFreeIso R N i d j).inv.val.app (.op U)
  hom_inv_id := by
    exact congrArg (fun f => f.val.app (.op U))
      (pullbackTwistRestrictFreeIso R N i d j).hom_inv_id
  inv_hom_id := by
    exact congrArg (fun f => f.val.app (.op U))
      (pullbackTwistRestrictFreeIso R N i d j).inv_hom_id

end

end Submission.ProjectiveProjectionFormulaLocal
