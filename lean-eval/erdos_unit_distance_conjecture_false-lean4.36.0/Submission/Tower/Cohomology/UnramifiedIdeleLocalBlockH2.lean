import Submission.External.CFT.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlock
import Submission.Tower.Cohomology.LocalUnramifiedUnitH2
import Submission.Tower.Cohomology.InducedModuleCohomology

/-!
# Degree-two vanishing for an unramified finite-place idèle block

This file transports local unramified integer-unit vanishing across the
canonical decomposition-group equivalence, applies Shapiro to the induced
global block, and finally transports the result to the actual integral tensor
subgroup occurring in the relative idèle decomposition.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open scoped NumberField ValuativeRel NNReal
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

set_option linter.style.haveILetI false

noncomputable section

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The chosen decomposition-group representation has zero degree-two
cohomology at an unramified finite place. -/
theorem
    chosenFinitePlaceDecompositionGroupIntegerUnits_hTwo_isZero_of_unramified
    (w0 : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w0) :
    letI := chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w0
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction
        (ChosenFinitePlaceDecompositionGroup (K := K) (L := L) w0)
        (ChosenFinitePlaceLocalizedIntegerUnits (K := K) (L := L) w0)) 2) := by
  let k := ChosenFinitePlaceBaseCompletion (K := K) w0
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w0
  let H := ChosenFinitePlaceDecompositionGroup (K := K) (L := L) w0
  let eLocal := decompositionGroupEquivAlgebraicLocalizationAut
    (HeightOneSpectrum.adicAbv K w0)
    (RayClass.adicAbv_isNontrivial w0)
    (chosenFinitePlaceExtension (L := L) w0)
  letI : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension k E := by
    simpa [k, E, ChosenFinitePlaceIsUnramified] using hunram
  letI : MulDistribMulAction (Gal(E/k)) 𝒪[E]ˣ :=
    galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure k E
  letI : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w0
  let M := Rep.ofMulDistribMulAction H 𝒪[E]ˣ
  let U := Rep.ofMulDistribMulAction (Gal(E/k)) 𝒪[E]ˣ
  let eV := (AddEquiv.refl (Additive 𝒪[E]ˣ)).toIntLinearEquiv
    (modM := M.hV2) (modM₂ := U.hV2)
  let eH : groupCohomology M 2 ≅ groupCohomology U 2 := by
    apply groupCohomology.mapIso eLocal eV
    intro h
    apply DFunLike.ext _ _
    intro x
    change Additive.ofMul
        ((chosenFinitePlaceDecompositionGroupIntegerUnitsAction
          (K := K) (L := L) w0).smul h x.toMul) =
      Additive.ofMul
        ((galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
          k E).smul (eLocal h) x.toMul)
    exact congrArg Additive.ofMul
      (chosenFinitePlaceDecompositionGroupIntegerUnitsAction_smul_eq_pullback
        (K := K) (L := L) w0 h x.toMul)
  have hlocal : IsZero (groupCohomology U 2) :=
    localIntegerUnits_hTwo_isZero_of_unramified_classFormationAction k E
  exact hlocal.of_iso eH

/-- Shapiro transfers the chosen local vanishing to its induced global
finite-place block. -/
theorem
    chosenFinitePlaceInducedIntegerUnits_hTwo_isZero_of_unramified
    (w0 : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w0) :
    letI := chosenFinitePlaceInducedIntegerUnitsAction
      (K := K) (L := L) w0
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (ChosenFinitePlaceInducedIntegerUnits (K := K) (L := L) w0)) 2) := by
  let H := ChosenFinitePlaceDecompositionGroup (K := K) (L := L) w0
  let B := ChosenFinitePlaceLocalizedIntegerUnits (K := K) (L := L) w0
  letI : MulDistribMulAction H B :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w0
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (ChosenFinitePlaceInducedIntegerUnits (K := K) (L := L) w0) :=
    chosenFinitePlaceInducedIntegerUnitsAction (K := K) (L := L) w0
  exact induced_hTwo_isZero H
    (chosenFinitePlaceDecompositionGroupIntegerUnits_hTwo_isZero_of_unramified
      w0 hunram)

/-- The actual integral tensor-unit subgroup at an unramified finite place
has zero degree-two cohomology for the full relative Galois action. -/
theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroup_hTwo_isZero_of_unramified
    (w0 : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w0) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w0
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w0)) 2) := by
  let X := relativeLocalTensorDecompositionIntegralUnitSubgroup
    (K := K) (L := L) w0
  let Y := ChosenFinitePlaceInducedIntegerUnits (K := K) (L := L) w0
  letI : MulDistribMulAction (L ≃ₐ[K] L) X :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w0
  letI : MulDistribMulAction (L ≃ₐ[K] L) Y :=
    chosenFinitePlaceInducedIntegerUnitsAction (K := K) (L := L) w0
  let TX := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) X
  let TY := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Y
  let eMul :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
      (K := K) (L := L) w0
  let eLin := (MulEquiv.toAdditive eMul).toIntLinearEquiv
    (modM := TX.hV2) (modM₂ := TY.hV2)
  let eRep : TX ≅ TY := by
    apply Rep.mkIso
    apply Representation.Equiv.mk eLin
    intro tau
    apply DFunLike.ext _ _
    intro x
    change Additive.ofMul
        (eMul ((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
          (K := K) (L := L) w0).smul tau x.toMul)) =
      Additive.ofMul
        ((chosenFinitePlaceInducedIntegerUnitsAction
          (K := K) (L := L) w0).smul tau (eMul x.toMul))
    exact congrArg Additive.ofMul
      (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
        (K := K) (L := L) w0 tau x.toMul)
  have hY : IsZero (groupCohomology TY 2) :=
    chosenFinitePlaceInducedIntegerUnits_hTwo_isZero_of_unramified w0 hunram
  exact hY.of_iso (groupCohomologyIsoOfRepIso eRep 2)

end

end Submission.Tower.Cohomology
