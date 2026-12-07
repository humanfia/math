import Submission.Obl.hs304_reduced_stage_chain.NativeFlattenNaturality
import Submission.Obl.hs304_reduced_stage_chain.NeutralImageRange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance flattenInclusionFurther {j : ℕ} (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  furtherNativeSupportTriangulated _ _ _

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (s : Bool) (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

/-- Flattening retains the actual support inclusion into `W`. -/
def nativeSupportFlattenInclusionComparison : DualityFunctor.CompatibleIso
    ((nativeSupportFlattenFunctor T hT s W U m).toDualityFunctor.comp
      (nativeNested T hT (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) (le_refl _) Set.inter_subset_left) m).toDualityFunctor)
    (SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
      (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)).toDualityFunctor := by
  let F := (nativeSupportFlattenFunctor T hT s W U m).toDualityFunctor
  let I := nativeNested T hT (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) (le_refl _) Set.inter_subset_left) m
  let J := nativeInclusion T hT s W m
  let c₁ := comparisonAssociator F I.toDualityFunctor J.toDualityFunctor
  let c₂ := comparisonPrecompose F (nativeNestedComparison T hT
    (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) (le_refl _) Set.inter_subset_left) m)
  let c₃ := nativeSupportFlattenComparison T hT W U m s
  exact cancelComparison J.toDualityFunctor (nativeProp (2 * j + 3) s W).fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ c₃))

/-- The boundary's neighboring inclusion becomes the actual inclusion of
the direct intersection in degree `m+1`. -/
def nativeSupportNeighborFlattenInclusionComparison : DualityFunctor.CompatibleIso
    ((nativeSupportNeighborFlattenFunctor T hT W U m s).toDualityFunctor.comp
      (nativeNested T hT (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) (le_refl _) Set.inter_subset_left) (m + 1)).toDualityFunctor)
    ((neighborFunctor
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m))
      (nativeDuality_exact T hT s W m)
      (SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))).toDualityFunctor.comp
      (nativeNeighborFunctor T hT s W m).toDualityFunctor) := by
  let hD := degreeDuality_exact T m (TestSpace.sphere (2 * j + 3))
  let hW := nativeDuality_exact T hT s W m
  let hP := Verdier.coverRestricted_isExact (nativeDuality T hT s W m) hW
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
  let I := SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
  let K := nativeInclusion T hT s W m
  let A := (nativeSupportNeighborFlattenFunctor T hT W U m s).toDualityFunctor
  let N := (nativeNested T hT (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) (le_refl _) Set.inter_subset_left) (m + 1)).toDualityFunctor
  let ni := (neighborFunctor hP hW I).toDualityFunctor
  let nb := (nativeNeighborFunctor T hT s W m).toDualityFunctor
  let J := nativeInclusion T hT s W (m + 1)
  let c₁ := comparisonAssociator A N J.toDualityFunctor
  let c₂ := comparisonPrecompose A (nativeNestedComparison T hT
    (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) (le_refl _) Set.inter_subset_left) (m + 1))
  let c₃ := nativeSupportNeighborFlattenComparison T hT W U m s
  let c₄ := comparisonSymm (neighborCompositeIso hP hW hD I K)
  let c₅ := comparisonPrecompose ni (comparisonSymm (nativeNeighborComparison T hT s W m))
  let c₆ := comparisonSymm (comparisonAssociator ni nb J.toDualityFunctor)
  exact cancelComparison J.toDualityFunctor (nativeProp (2 * j + 3) s W).fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃
      (comparisonTrans c₄ (comparisonTrans c₅ c₆)))))

/-- The old integral equivalence has the composite actual exact functor
as its forward native class map. -/
theorem nativeSupportNeighborFlattenWittEquivalence_apply
    (x : WittGroup (neighborDuality
      (SupportDuality.restrictedDuality (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m)))) :
    nativeSupportNeighborFlattenWittEquivalence T hT s W U m x =
      nativeMapWittGroup (nativeSupportNeighborFlattenFunctor T hT W U m s) x := by
  let hP := Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
    (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
    (furtherNativeSupport_dual T hT s W U m)
  let F := neighborFunctor hP (nativeDuality_exact T hT s (W ∩ U) m)
    (nativeSupportFlattenFunctor T hT s W U m)
  let G := nativeNeighborFunctor T hT s (W ∩ U) m
  exact (DFunLike.congr_fun (nativeMap_composition
    (neighborDuality_exact _ hP)
    (neighborDuality_exact _ (nativeDuality_exact T hT s (W ∩ U) m))
    (nativeDuality_exact T hT s (W ∩ U) (m + 1)) F G (composeExact F G)
    { iso := Iso.refl _, coherent := by intro X; simp [composeExact, DualityFunctor.comp] }) x).symm

end
end Submission.Obl.hs304_reduced_stage_chain
