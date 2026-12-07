import Submission.Tower.Cohomology.InducedModuleCohomology
import Submission.Tower.Cohomology.ProductMultiplicativeH2
import Submission.Tower.IsEverywhereUnramifiedExtras
import Submission.External.CFT.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.LocalBlocks

/-!
# Degree-two primitives at complex infinite places

At a complex infinite place, the decomposition group of a chosen place above it
is trivial.  The local factor therefore has vanishing degree-two cohomology.
Shapiro and the local tensor decomposition transport this vanishing to the
actual tensor-unit factor used in a relative idèle.  For a totally complex base
field, the unrestricted factors for `S = ∅` consequently admit coordinatewise
degree-two primitives.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain
open LocalClassFieldTheory
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

noncomputable section

variable {K L : Type}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- If the decomposition group of a chosen absolute-value extension is
subsingleton, then the corresponding full local tensor-unit module has
vanishing degree-two group cohomology. -/
theorem localTensorUnits_hTwo_isZero_of_subsingleton_decompositionGroup
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    [Subsingleton (absoluteValueDecompositionGroup K w.1)] :
    letI := localTensorUnitsAction (K := K) (L := L) vK
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (LocalTensorAlgebra (L := L) vK)ˣ) 2) := by
  let H := absoluteValueDecompositionGroup K w.1
  let B := (LocalizedCompletion vK w)ˣ
  letI : MulDistribMulAction H B :=
    decompositionGroupLocalUnitsAction vK hvK w
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (LocalPlaceBlock vK hvK w) :=
    inducedMulDistribMulAction H
  have hlocal : IsZero
      (groupCohomology (Rep.ofMulDistribMulAction H B) 2) := by
    simpa using
      (isZero_groupCohomology_succ_of_subsingleton
        (Rep.ofMulDistribMulAction H B) 1)
  have hinduced : IsZero
      (groupCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock vK hvK w)) 2) :=
    induced_hTwo_isZero H hlocal
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' => AbsoluteValue.completionAlgebra vK w'.1 w'.2
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (LocalTensorAlgebra (L := L) vK)ˣ :=
    localTensorUnitsAction vK
  let X := (LocalTensorAlgebra (L := L) vK)ˣ
  let Y := LocalPlaceBlock vK hvK w
  let TX := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) X
  let TY := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Y
  let eMul := localTensorUnitsEquivLocalPlaceBlock vK hvK w
  let eLin := (MulEquiv.toAdditive eMul).toIntLinearEquiv
    (modM := TX.hV2) (modM₂ := TY.hV2)
  let eRep : TX ≅ TY := by
    apply Rep.mkIso
    apply Representation.Equiv.mk eLin
    intro tau
    apply DFunLike.ext _ _
    intro x
    change Additive.ofMul
        (eMul ((localTensorUnitsAction
          (K := K) (L := L) vK).smul tau x.toMul)) =
      Additive.ofMul
        ((inducedMulDistribMulAction H).smul tau (eMul x.toMul))
    exact congrArg Additive.ofMul
      (localTensorUnitsEquivLocalPlaceBlock_smul
        vK hvK w tau x.toMul)
  exact hinduced.of_iso (groupCohomologyIsoOfRepIso eRep 2)

/-- If the chosen infinite place above `v` is unramified, then its
decomposition group is trivial and the raw absolute-value local tensor-unit
module has vanishing `H²`. -/
theorem unramifiedInfinitePlaceLocalTensorUnits_hTwo_isZero
    [NumberField K] [NumberField L]
    (v : InfinitePlace K)
    (hwUnram : (chosenInfinitePlaceAbove (L := L) v).IsUnramified K) :
    letI := localTensorUnitsAction (K := K) (L := L) v.1
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (LocalTensorAlgebra (L := L) v.1)ˣ) 2) := by
  let w := chosenInfinitePlaceAbove (L := L) v
  let hw := chosenInfinitePlaceAbove_comap (L := L) v
  let u := infinitePlaceAbsoluteValueExtension v w hw
  have hcard :
      Nat.card (absoluteValueDecompositionGroup K u.1) = 1 := by
    change Nat.card (absoluteValueDecompositionGroup K w.1) = 1
    rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
      InfinitePlace.card_stabilizer, if_pos hwUnram]
  letI : Subsingleton (absoluteValueDecompositionGroup K u.1) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  exact localTensorUnits_hTwo_isZero_of_subsingleton_decompositionGroup
    v.1 v.isNontrivial u

/-- A complex infinite place has a trivial decomposition group, so the raw
absolute-value local tensor-unit module has vanishing `H²`. -/
theorem complexInfinitePlaceLocalTensorUnits_hTwo_isZero
    [NumberField K] [NumberField L]
    (v : InfinitePlace K) (hv : ¬ v.IsReal) :
    letI := localTensorUnitsAction (K := K) (L := L) v.1
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (LocalTensorAlgebra (L := L) v.1)ˣ) 2) := by
  let w := chosenInfinitePlaceAbove (L := L) v
  let hw := chosenInfinitePlaceAbove_comap (L := L) v
  have hvComplex : v.IsComplex :=
    InfinitePlace.not_isReal_iff_isComplex.mp hv
  have hwUnram : w.IsUnramified K := by
    apply InfinitePlace.isUnramified_iff.mpr
    right
    rw [hw]
    exact hvComplex
  exact unramifiedInfinitePlaceLocalTensorUnits_hTwo_isZero v hwUnram

/-- The actual completion tensor-unit factor attached to an unramified
infinite place has vanishing degree-two group cohomology. -/
theorem unramifiedInfinitePlaceTensorUnits_hTwo_isZero
    [NumberField K] [NumberField L]
    (v : InfinitePlace K)
    (hwUnram : (chosenInfinitePlaceAbove (L := L) v).IsUnramified K) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := v.Completion)
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (v.Completion ⊗[K] L)ˣ) 2) := by
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (v.Completion ⊗[K] L)ˣ :=
    scalarTensorUnitsAction (K := K) (L := L) (A := v.Completion)
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (LocalTensorAlgebra (L := L) v.1)ˣ :=
    localTensorUnitsAction v.1
  let X := (v.Completion ⊗[K] L)ˣ
  let Y := (LocalTensorAlgebra (L := L) v.1)ˣ
  let TX := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) X
  let TY := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Y
  let eMul := infinitePlaceLocalTensorUnitsEquiv (K := K) (L := L) v
  let eLin := (MulEquiv.toAdditive eMul).toIntLinearEquiv
    (modM := TX.hV2) (modM₂ := TY.hV2)
  let eRep : TX ≅ TY := by
    apply Rep.mkIso
    apply Representation.Equiv.mk eLin
    intro tau
    apply DFunLike.ext _ _
    intro x
    change Additive.ofMul
        (eMul ((scalarTensorUnitsAction
          (K := K) (L := L) (A := v.Completion)).smul tau x.toMul)) =
      Additive.ofMul
        ((localTensorUnitsAction
          (K := K) (L := L) v.1).smul tau (eMul x.toMul))
    exact congrArg Additive.ofMul
      (infinitePlaceLocalTensorUnitsEquiv_smul
        (K := K) (L := L) v tau x.toMul)
  have hY : IsZero (groupCohomology TY 2) :=
    unramifiedInfinitePlaceLocalTensorUnits_hTwo_isZero v hwUnram
  exact hY.of_iso (groupCohomologyIsoOfRepIso eRep 2)

/-- The actual completion tensor-unit factor attached to a complex infinite
place has vanishing degree-two group cohomology. -/
theorem complexInfinitePlaceTensorUnits_hTwo_isZero
    [NumberField K] [NumberField L]
    (v : InfinitePlace K) (hv : ¬ v.IsReal) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := v.Completion)
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (v.Completion ⊗[K] L)ˣ) 2) := by
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (v.Completion ⊗[K] L)ˣ :=
    scalarTensorUnitsAction (K := K) (L := L) (A := v.Completion)
  letI : MulDistribMulAction (L ≃ₐ[K] L)
      (LocalTensorAlgebra (L := L) v.1)ˣ :=
    localTensorUnitsAction v.1
  let X := (v.Completion ⊗[K] L)ˣ
  let Y := (LocalTensorAlgebra (L := L) v.1)ˣ
  let TX := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) X
  let TY := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Y
  let eMul := infinitePlaceLocalTensorUnitsEquiv (K := K) (L := L) v
  let eLin := (MulEquiv.toAdditive eMul).toIntLinearEquiv
    (modM := TX.hV2) (modM₂ := TY.hV2)
  let eRep : TX ≅ TY := by
    apply Rep.mkIso
    apply Representation.Equiv.mk eLin
    intro tau
    apply DFunLike.ext _ _
    intro x
    change Additive.ofMul
        (eMul ((scalarTensorUnitsAction
          (K := K) (L := L) (A := v.Completion)).smul tau x.toMul)) =
      Additive.ofMul
        ((localTensorUnitsAction
          (K := K) (L := L) v.1).smul tau (eMul x.toMul))
    exact congrArg Additive.ofMul
      (infinitePlaceLocalTensorUnitsEquiv_smul
        (K := K) (L := L) v tau x.toMul)
  have hY : IsZero (groupCohomology TY 2) :=
    complexInfinitePlaceLocalTensorUnits_hTwo_isZero v hv
  exact hY.of_iso (groupCohomologyIsoOfRepIso eRep 2)

/-- If every infinite place of the base is complex, every two-cocycle in the
unrestricted factor product for `S = ∅` has a coordinatewise primitive. -/
theorem relativeUnrestrictedEmptyPlaceFactors_isMulCoboundary₂_of_totallyComplex
    [NumberField K] [NumberField L]
    (hComplex : ∀ v : InfinitePlace K, ¬ v.IsReal) :
    letI := relativeUnrestrictedSPlaceFactorsAction
      (K := K) (L := L) ∅
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        RelativeUnrestrictedSPlaceFactors (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI componentAction :
      ∀ i : RelativeUnrestrictedSPlaceIndex (K := K) ∅,
        MulDistribMulAction (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactor
            (K := K) (L := L) ∅ i) :=
    fun i => by
      cases i with
      | inl v =>
          exact scalarTensorUnitsAction
            (K := K) (L := L) (A := v.Completion)
      | inr v =>
          exact scalarTensorUnitsAction
            (K := K) (L := L) (A := v.1.adicCompletion K)
  letI := relativeUnrestrictedSPlaceFactorsAction
    (K := K) (L := L) ∅
  intro c hc
  exact isMulCoboundary₂_pi_of_hTwo_isZero
    (RelativeUnrestrictedSPlaceFactor (K := K) (L := L) ∅)
    c hc (fun i => by
      cases i with
      | inl v =>
          exact complexInfinitePlaceTensorUnits_hTwo_isZero v (hComplex v)
      | inr v =>
          exact (Finset.notMem_empty v.1 v.2).elim)

omit [FiniteDimensional K L] in
/-- In an everywhere-unramified extension, the chosen place above every
infinite base place is unramified.  At a real base place this is the
real-lifts-real clause; at a complex base place it is automatic. -/
theorem chosenInfinitePlaceIsUnramified_of_everywhereUnramified
    [NumberField K] [NumberField L]
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (v : InfinitePlace K) :
    (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
  let w := chosenInfinitePlaceAbove (L := L) v
  let hw := chosenInfinitePlaceAbove_comap (L := L) v
  apply InfinitePlace.isUnramified_iff.mpr
  by_cases hv : v.IsReal
  · left
    exact hunram.real_lifts_real v hv w hw
  · right
    rw [hw]
    exact InfinitePlace.not_isReal_iff_isComplex.mp hv

/-- In an everywhere-unramified extension, every two-cocycle in the
unrestricted factor product for `S = ∅` has a coordinatewise primitive. -/
theorem
    relativeUnrestrictedEmptyPlaceFactors_isMulCoboundary₂_of_everywhereUnramified
    [NumberField K] [NumberField L]
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeUnrestrictedSPlaceFactorsAction
      (K := K) (L := L) ∅
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        RelativeUnrestrictedSPlaceFactors (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI componentAction :
      ∀ i : RelativeUnrestrictedSPlaceIndex (K := K) ∅,
        MulDistribMulAction (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactor
            (K := K) (L := L) ∅ i) :=
    fun i => by
      cases i with
      | inl v =>
          exact scalarTensorUnitsAction
            (K := K) (L := L) (A := v.Completion)
      | inr v =>
          exact scalarTensorUnitsAction
            (K := K) (L := L) (A := v.1.adicCompletion K)
  letI := relativeUnrestrictedSPlaceFactorsAction
    (K := K) (L := L) ∅
  intro c hc
  exact isMulCoboundary₂_pi_of_hTwo_isZero
    (RelativeUnrestrictedSPlaceFactor (K := K) (L := L) ∅)
    c hc (fun i => by
      cases i with
      | inl v =>
          exact unramifiedInfinitePlaceTensorUnits_hTwo_isZero v
            (chosenInfinitePlaceIsUnramified_of_everywhereUnramified
              hunram v)
      | inr v =>
          exact (Finset.notMem_empty v.1 v.2).elim)

end

end Submission.Tower.Cohomology
