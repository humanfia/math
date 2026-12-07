import Submission.Noetherian
import Submission.ProjectiveProjectionFormulaLocal

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProjectiveTwistPullbackCoherence

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable [IsClosedImmersion i]

private noncomputable def restrictFreeIsoToOver
    (M : X.Modules) (W : X.Opens)
    (e : SheafOfModules.free PUnit ≅
      (Scheme.Modules.restrictFunctor W.ι).obj M) :
    SheafOfModules.free PUnit ≅ M.over W := by
  let E := Scheme.Modules.overEquiv W
  letI : PreservesColimitsOfSize.{0, 0} E.inverse := inferInstance
  exact
    SheafOfModules.mapFreeIso E.inverse PUnit
        (W.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm ≪≫
      E.inverse.mapIso e ≪≫
      E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv W).app M).symm ≪≫
      (E.unitIso.app (M.over W)).symm

private noncomputable abbrev pullbackTwist (d : ℤ) : X.Modules :=
  (Scheme.Modules.pullback i).obj
    (Submission.ProjectiveSpace.twist R N d)

private noncomputable def localFreeIso (d : ℤ) (j : Fin (N + 1)) :
    SheafOfModules.free PUnit ≅
      (pullbackTwist R N i d).over
        (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j) :=
  restrictFreeIsoToOver
    (pullbackTwist R N i d)
    (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j)
    (Submission.ProjectiveProjectionFormulaLocal.pullbackTwistRestrictFreeIso
      R N i d j)

/-- On the preimage of a standard projective chart, a pulled-back twist is
free of rank one. -/
noncomputable def standardOpenFreeIso (d : ℤ) (j : Fin (N + 1)) :
    SheafOfModules.free PUnit ≅
      ((Scheme.Modules.pullback i).obj
        (Submission.ProjectiveSpace.twist R N d)).over
          (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j) :=
  localFreeIso R N i d j

/-- The standard-chart trivialization restricted to a smaller open. -/
noncomputable def standardOpenFreeIsoOfLE
    (d : ℤ) (j : Fin (N + 1)) (W : X.Opens)
    (hW : W ≤ i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j) :
    SheafOfModules.free PUnit ≅
      ((Scheme.Modules.pullback i).obj
        (Submission.ProjectiveSpace.twist R N d)).over W := by
  let V := i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j
  let f : W ⟶ V := homOfLE hW
  let F := SheafOfModules.overMap X.ringCatSheaf f
  exact
    SheafOfModules.mapFreeIso F PUnit
        (SheafOfModules.overMapUnitIso
          (R := X.ringCatSheaf) f).symm ≪≫
      F.mapIso (standardOpenFreeIso R N i d j) ≪≫
      (SheafOfModules.overFunctorMap X.ringCatSheaf f).app
        ((Scheme.Modules.pullback i).obj
          (Submission.ProjectiveSpace.twist R N d))

omit [IsNoetherianRing R] [IsClosedImmersion i] in
/-- The preimages of the standard projective charts cover the source. -/
theorem iSup_preimage_standardOpen :
    ⨆ j : Fin (N + 1),
      i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j = ⊤ := by
  exact i.iSup_preimage_eq_top
    (Submission.ProjectiveSpace.iSup_standardOpen R N)

omit [IsNoetherianRing R] [IsClosedImmersion i] in
/-- Every source point lies in a standard chart on which the pulled-back twist
is free of rank one. -/
theorem exists_mem_standardOpen (x : X) :
    ∃ j : Fin (N + 1),
      x ∈ i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j := by
  have hx : x ∈
      (⨆ j : Fin (N + 1),
        i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j :
        X.Opens) := by
    rw [iSup_preimage_standardOpen R N i]
    trivial
  exact Opens.mem_iSup.mp hx

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
private noncomputable def localGeneratorsData (d : ℤ) :
    (pullbackTwist R N i d).LocalGeneratorsData where
  I := Fin (N + 1)
  X j := i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j
  coversTop := by
    rw [Opens.coversTop_iff]
    exact TopologicalSpace.IsOpenCover.mk
      (i.iSup_preimage_eq_top
        (Submission.ProjectiveSpace.iSup_standardOpen R N))
  generators j :=
    { I := PUnit
      s := ((pullbackTwist R N i d).over
        (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j)).freeHomEquiv
          (localFreeIso R N i d j).hom
      epi := by
        rw [Equiv.symm_apply_apply]
        infer_instance }

set_option synthInstance.maxHeartbeats 500000 in
private noncomputable instance localGeneratorsData_isFiniteType (d : ℤ) :
    (localGeneratorsData R N i d).IsFiniteType where
  isFiniteType j := by
    exact SheafOfModules.GeneratingSections.IsFiniteType.mk (finite := by
      change Finite PUnit
      infer_instance)

private noncomputable instance pullbackTwist_isFiniteType (d : ℤ) :
    (pullbackTwist R N i d).IsFiniteType where
  exists_localGeneratorsData :=
    ⟨localGeneratorsData R N i d, inferInstance⟩

private noncomputable instance localGeneratorsData_isLocallyFreeData (d : ℤ) :
    (localGeneratorsData R N i d).IsLocallyFreeData where
  isIso j := by
    change IsIso
      (((pullbackTwist R N i d).over
        (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j)).freeHomEquiv.symm
          (((pullbackTwist R N i d).over
            (i ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N j)).freeHomEquiv
              (localFreeIso R N i d j).hom))
    rw [Equiv.symm_apply_apply]
    infer_instance

private noncomputable instance pullbackTwist_isLocallyFree (d : ℤ) :
    (pullbackTwist R N i d).IsLocallyFree :=
  SheafOfModules.LocalGeneratorsData.isLocallyFree
    (localGeneratorsData R N i d)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem isFinitePresentation (d : ℤ) :
    (pullbackTwist R N i d).IsFinitePresentation := by
  letI : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian i
  exact Submission.isFinitePresentation_of_isFiniteType_of_isQuasicoherent
    (pullbackTwist R N i d)

end

end Submission.ProjectiveTwistPullbackCoherence
