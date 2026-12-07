import Submission.Noetherian
import Submission.ProjectiveSpace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def twistLocalFreeIso (d : ℤ) (i : Fin (N + 1)) :
    SheafOfModules.free PUnit ≅
      (twist R N d).over (standardOpen R N i) :=
  Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit
        ((scheme R N).ringCatSheaf.over (standardOpen R N i))) ≪≫
    ((SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N i)).mapIso
        (Submission.ProjectiveTwist.zeroSheafIso
          (homogeneousPieces R N))).symm ≪≫
    (Submission.ProjectiveTwist.trivializeOverIso
      (homogeneousPieces R N) d (coordinate R N i)
        (coordinate_mem R N i)).symm

noncomputable def twistLocalGeneratorsData (d : ℤ) :
    (twist R N d).LocalGeneratorsData where
  I := Fin (N + 1)
  X := standardOpen R N
  coversTop := (Opens.coversTop_iff (scheme R N) (U := standardOpen R N)).2
    (IsOpenCover.mk (iSup_standardOpen R N))
  generators i :=
    { I := PUnit
      s := ((twist R N d).over (standardOpen R N i)).freeHomEquiv
        (twistLocalFreeIso R N d i).hom
      epi := by
        rw [Equiv.symm_apply_apply]
        infer_instance }

set_option synthInstance.maxHeartbeats 500000 in
noncomputable instance twistLocalGeneratorsData_isFiniteType (d : ℤ) :
    (twistLocalGeneratorsData R N d).IsFiniteType where
  isFiniteType i := by
    exact SheafOfModules.GeneratingSections.IsFiniteType.mk (finite := by
      change Finite PUnit
      infer_instance)

noncomputable instance twist_isFiniteType (d : ℤ) :
    (twist R N d).IsFiniteType where
  exists_localGeneratorsData := ⟨twistLocalGeneratorsData R N d, inferInstance⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable instance twistLocalGeneratorsData_isLocallyFreeData (d : ℤ) :
    (twistLocalGeneratorsData R N d).IsLocallyFreeData where
  isIso i := by
    change Fin (N + 1) at i
    change IsIso (((twist R N d).over (standardOpen R N i)).freeHomEquiv.symm
      (((twist R N d).over (standardOpen R N i)).freeHomEquiv
        (twistLocalFreeIso R N d i).hom))
    rw [Equiv.symm_apply_apply]
    infer_instance

noncomputable instance twist_isLocallyFree (d : ℤ) :
    (twist R N d).IsLocallyFree :=
  SheafOfModules.LocalGeneratorsData.isLocallyFree
    (twistLocalGeneratorsData R N d)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable instance twist_isFinitePresentation
    [IsNoetherianRing R] (d : ℤ) :
    (twist R N d).IsFinitePresentation :=
  isFinitePresentation_of_isFiniteType_of_isQuasicoherent (twist R N d)

variable {ι : Type} [Finite ι]

local instance overFunctor_isLeftAdjoint (i : Fin (N + 1)) :
    (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N i)).IsLeftAdjoint :=
  (SheafOfModules.overPushforwardOverAdj
    (R := (scheme R N).ringCatSheaf) (standardOpen R N i)).isLeftAdjoint

noncomputable abbrev twistSum (d : ι → ℤ) : (scheme R N).Modules :=
  ∐ fun j => twist R N (d j)

noncomputable def twistSumLocalFreeIso (d : ι → ℤ) (i : Fin (N + 1)) :
    SheafOfModules.free ι ≅
      (twistSum R N d).over (standardOpen R N i) :=
  (Limits.Sigma.mapIso (fun _ : ι =>
    Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit
        ((scheme R N).ringCatSheaf.over (standardOpen R N i))))).symm ≪≫
  Limits.Sigma.mapIso (fun j => twistLocalFreeIso R N (d j) i) ≪≫
  (PreservesCoproduct.iso
    (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N i))
    (fun j => twist R N (d j))).symm

noncomputable def twistSumLocalGeneratorsData (d : ι → ℤ) :
    (twistSum R N d).LocalGeneratorsData where
  I := Fin (N + 1)
  X := standardOpen R N
  coversTop := (Opens.coversTop_iff (scheme R N) (U := standardOpen R N)).2
    (IsOpenCover.mk (iSup_standardOpen R N))
  generators i :=
    { I := ι
      s := ((twistSum R N d).over (standardOpen R N i)).freeHomEquiv
        (twistSumLocalFreeIso R N d i).hom
      epi := by
        rw [Equiv.symm_apply_apply]
        infer_instance }

set_option synthInstance.maxHeartbeats 500000 in
noncomputable instance twistSumLocalGeneratorsData_isFiniteType
    (d : ι → ℤ) :
    (twistSumLocalGeneratorsData R N d).IsFiniteType where
  isFiniteType i := by
    exact SheafOfModules.GeneratingSections.IsFiniteType.mk (finite := by
      change Finite ι
      infer_instance)

noncomputable instance twistSum_isFiniteType (d : ι → ℤ) :
    (∐ fun j : ι => twist R N (d j)).IsFiniteType where
  exists_localGeneratorsData :=
    ⟨twistSumLocalGeneratorsData R N d, inferInstance⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable instance twistSumLocalGeneratorsData_isLocallyFreeData
    (d : ι → ℤ) :
    (twistSumLocalGeneratorsData R N d).IsLocallyFreeData where
  isIso i := by
    change Fin (N + 1) at i
    change IsIso (((twistSum R N d).over (standardOpen R N i)).freeHomEquiv.symm
      (((twistSum R N d).over (standardOpen R N i)).freeHomEquiv
        (twistSumLocalFreeIso R N d i).hom))
    rw [Equiv.symm_apply_apply]
    infer_instance

noncomputable instance twistSum_isLocallyFree (d : ι → ℤ) :
    (∐ fun j : ι => twist R N (d j)).IsLocallyFree :=
  SheafOfModules.LocalGeneratorsData.isLocallyFree
    (twistSumLocalGeneratorsData R N d)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable instance twistSum_isFinitePresentation
    [IsNoetherianRing R] (d : ι → ℤ) :
    (∐ fun j : ι => twist R N (d j)).IsFinitePresentation :=
  isFinitePresentation_of_isFiniteType_of_isQuasicoherent (twistSum R N d)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem coherent_kernel_sum_twists [IsNoetherianRing R]
    (d : ι → ℤ) (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (f : twistSum R N d ⟶ M) :
    (kernel f).IsFinitePresentation :=
  Submission.Coherence.isFinitePresentation_kernel f

end

end Submission.ProjectiveSpace
