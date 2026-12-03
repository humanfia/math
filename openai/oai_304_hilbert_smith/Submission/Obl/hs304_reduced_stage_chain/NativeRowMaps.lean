import Submission.Obl.hs304_reduced_stage_chain.NativeSupportRows
import Submission.Obl.hs304_reduced_stage_chain.Region
import Submission.Obl.hs304_reduced_stage_chain.SupportedPresentation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

theorem nativeFurtherInclusion_apply (s : Bool)
    (x : WittGroup (nativeFurtherDuality T hT W U m s)) :
    nativeMapWittGroup (nativeFurtherInclusion T hT W U m s) x =
      nativeMapWittGroup (nativeNested T hT
        (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W)
          le_rfl Set.inter_subset_left) m)
        (nativeSupportFlattenWittEquivalence T hT s W U m x) :=
  DFunLike.congr_fun (nativeMap_composition
    (nativeFurther_exact T hT W U m s) (nativeDuality_exact T hT s (W ∩ U) m)
    (nativeDuality_exact T hT s W m)
    (nativeSupportFlattenFunctor T hT s W U m)
    (nativeNested T hT
      (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W)
        le_rfl Set.inter_subset_left) m)
    (nativeFurtherInclusion T hT W U m s)
    { iso := (nativeSupportFlattenInclusionComparison T hT s W U m).iso
      coherent := (nativeSupportFlattenInclusionComparison T hT s W U m).coherent }) x

abbrev directBoundaryTrue (R : NativeLocalizationRows T hT W U m) :=
  (nativeSupportNeighborFlattenWittEquivalence T hT true W U m).toAddMonoidHom.comp R.deltaTrue

abbrev directBoundaryFalse (R : NativeLocalizationRows T hT W U m) :=
  (nativeSupportNeighborFlattenWittEquivalence T hT false W U m).toAddMonoidHom.comp R.deltaFalse

theorem directBoundaryTrue_exactQ (R : NativeLocalizationRows T hT W U m) :
    Function.Exact (nativeMapWittGroup (nativeSupportProjection T hT W U m true))
      (directBoundaryTrue T hT W U m R) :=
  Function.Exact.comp_injective (nativeSupportNeighborFlattenWittEquivalence T hT true W U m)
    R.exactTrueQ
    (nativeSupportNeighborFlattenWittEquivalence T hT true W U m).injective
    (nativeSupportNeighborFlattenWittEquivalence T hT true W U m).map_zero

theorem directBoundaryFalse_exactQ (R : NativeLocalizationRows T hT W U m) :
    Function.Exact (nativeMapWittGroup (nativeSupportProjection T hT W U m false))
      (directBoundaryFalse T hT W U m R) :=
  Function.Exact.comp_injective (nativeSupportNeighborFlattenWittEquivalence T hT false W U m)
    R.exactFalseQ
    (nativeSupportNeighborFlattenWittEquivalence T hT false W U m).injective
    (nativeSupportNeighborFlattenWittEquivalence T hT false W U m).map_zero

theorem directBoundary_natural (R : NativeLocalizationRows T hT W U m)
    (x : WittGroup (nativeSupportQuotientDuality T hT W U m true)) :
    (supportedNativeComparison T hT (W ∩ U) (m + 1)).map
        (directBoundaryTrue T hT W U m R x) =
      directBoundaryFalse T hT W U m R
        (nativeMapWittGroup (nativeSupportQuotientComparison T hT W U m) x) :=
  ((nativeSupportNeighborFlattenComparisonEquiv T hT W U m).comm (R.deltaTrue x)).trans
    (congrArg (nativeSupportNeighborFlattenWittEquivalence T hT false W U m) (R.natural x))

theorem nativeProjection_natural (x : nativeWitt T hT true W m) :
    nativeMapWittGroup (nativeSupportQuotientComparison T hT W U m)
        (nativeMapWittGroup (nativeSupportProjection T hT W U m true) x) =
      nativeMapWittGroup (nativeSupportProjection T hT W U m false)
        ((supportedNativeComparison T hT W m).map x) :=
  nativeMap_commutingSquare
    (nativeDuality_exact T hT true W m)
    (Verdier.nativeQuotientDuality_isExact _ _ (nativeDuality_exact T hT true W m) _)
    (nativeDuality_exact T hT false W m)
    (Verdier.nativeQuotientDuality_isExact _ _ (nativeDuality_exact T hT false W m) _)
    (nativeSupportProjection T hT W U m true) (nativeSupportQuotientComparison T hT W U m)
    (supportedNativeFunctor T hT W m) (nativeSupportProjection T hT W U m false)
    (Verdier.nativeQuotientMapComparison
      (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) false W U)
      (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
      (furtherNativeSupport_dual T hT true W U m)
      (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
      (furtherNativeSupport_dual T hT false W U m)
      (supportedNativeFunctor T hT W m) (fun _ h => h)) x

theorem supportedNativeAugmentation_eq : supportedNativeAugmentation T hT W m =
    nativeMapWittGroup (nativeAugmentation T hT false W m) :=
  (nativeMapWittGroup_composeExact (nativeInclusion T hT false W m)
    (degreePush T m (X := TestSpace.sphere (2 * j + 3)) (Y := TestSpace.point)
      (toPoint (2 * j + 3)))).symm

theorem supportedNativeSourceAugmentation_apply (x : nativeWitt T hT true W m) :
    supportedNativeAugmentation T hT W m ((supportedNativeComparison T hT W m).map x) =
      nativeMapWittGroup (nativeAugmentation T hT true W m) x :=
  (DFunLike.congr_fun (supportedNativeAugmentation_eq T hT W m)
    ((supportedNativeComparison T hT W m).map x)).trans
      (augmentation_nested T hT
        (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m x)

end
end Submission.Obl.hs304_reduced_stage_chain
