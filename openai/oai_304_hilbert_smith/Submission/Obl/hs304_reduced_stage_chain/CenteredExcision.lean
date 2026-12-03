import Submission.Obl.hs304_reduced_stage_chain.NativeCenteredRows
import Submission.Obl.hs304_reduced_stage_chain.DirectCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304ReducedExcisionInputs Submission.Lib.HS304CharacterLattice

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T) (hRC : RegionContraction T)

include hRC

/-- The actual boundary identifies the quotient of a centered larger
region with the original augmentation kernels of its overlap. -/
def centeredBoundaryReducedComparisonEquiv
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)
    (hW : CenteredPositive (2 * j + 3) W)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W ∩ U)
    (R : NativeLocalizationRows T hT W U m) :
    ComparisonEquiv (nativeComparison (nativeSupportQuotientComparison T hT W U m))
      (supportedNativeReducedComparison T hT (W ∩ U) (m + 1)) := by
  let cQ := nativeComparison (nativeSupportQuotientComparison T hT W U m)
  let cI := supportedNativeComparison T hT (W ∩ U) (m + 1)
  let a := supportedNativeAugmentation T hT (W ∩ U) (m + 1)
  exact boundaryReducedComparisonEquiv cQ cI a
    (nativeMapWittGroup (nativeFurtherInclusion T hT W U m true))
    (nativeMapWittGroup (nativeSupportProjection T hT W U m true))
    (directBoundaryTrue T hT W U m R)
    (nativeMapWittGroup (nativeFurtherInclusion T hT W U m false))
    (nativeMapWittGroup (nativeSupportProjection T hT W U m false))
    (directBoundaryFalse T hT W U m R)
    (centeredFurther_surjective T hT hRC true W U m hW p hp)
    (centeredFurther_surjective T hT hRC false W U m hW p hp)
    R.exactTrueK R.exactFalseK
    (directBoundaryTrue_exactQ T hT W U m R) (directBoundaryFalse_exactQ T hT W U m R)
    (exact_of_pointwise_right _
      (nativeMapWittGroup (nativeAugmentation T hT true (W ∩ U) (m + 1))) (a.comp cI.map)
      (centeredBoundary_augmentation_exact T hT hRC true W U m hW p hp R.deltaTrue R.rangeTrue)
      (supportedNativeSourceAugmentation_apply T hT (W ∩ U) (m + 1)))
    (exact_of_pointwise_right _
      (nativeMapWittGroup (nativeAugmentation T hT false (W ∩ U) (m + 1))) a
      (centeredBoundary_augmentation_exact T hT hRC false W U m hW p hp R.deltaFalse R.rangeFalse)
      (DFunLike.congr_fun (supportedNativeAugmentation_eq T hT (W ∩ U) (m + 1))))
    (directBoundary_natural T hT W U m R)

/-- Quotienting by the centered point summand identifies the actual
quotient with the original reduced comparison of `W`. -/
def centeredPointReducedComparisonEquiv
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)
    (hI : CenteredPositive (2 * j + 3) (W ∩ U))
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W ∩ U)
    (R : NativeLocalizationRows T hT W U m) :
    ComparisonEquiv (supportedNativeReducedComparison T hT W m)
      (nativeComparison (nativeSupportQuotientComparison T hT W U m)) := by
  let c := supportedNativeComparison T hT W m
  let a := supportedNativeAugmentation T hT W m
  let s₁ := nativeMapWittGroup (nativePointSection T hT true W p hp.1 m)
  let s₂ := nativeMapWittGroup (nativePointSection T hT false W p hp.1 m)
  exact reducedLocalizationComparisonEquiv_of_pointComposite c a s₁ s₂
    (nativeMapWittGroup (nativeSupportProjection T hT W U m true))
    (nativeMapWittGroup (nativeSupportProjection T hT W U m false))
    (nativeMapWittGroup (nativeSupportQuotientComparison T hT W U m))
    (nested_pointSection T hT
      (nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)) m p hp.1 hp.1)
    (bijective_of_pointwise_eq (a.comp s₂)
      ((nativeMapWittGroup (nativeAugmentation T hT false W m)).comp s₂)
      (fun x => DFunLike.congr_fun (supportedNativeAugmentation_eq T hT W m) (s₂ x))
      (augmentation_pointSection_bijective T hT false W p hp.1 m))
    (centeredPoint_exact T hT hRC true W U m hI p hp R.exactTrueK)
    (centeredPoint_exact T hT hRC false W U m hI p hp R.exactFalseK)
    (centeredProjection_surjective T hT hRC true W U m hI p hp R.deltaTrue R.exactTrueQ R.rangeTrue)
    (centeredProjection_surjective T hT hRC false W U m hI p hp R.deltaFalse R.exactFalseQ R.rangeFalse)
    (nativeProjection_natural T hT W U m)

/-- Reduced excision for the actual native comparisons of a cover by
two centered regions, with the next neighboring degree on the overlap. -/
def centeredNativeExcision (rows : LocalizationRows) (cofinality : NativeOpenCoverCofinality)
    (doubling : DenseDoubling)
    (U V W : TopologicalSpace.Opens (TestSpace.sphere (2 * j + 3)).top)
    (hcover : U ⊔ V = W)
    (hU : CenteredPositive (2 * j + 3) (U : Set _))
    (hV : CenteredPositive (2 * j + 3) (V : Set _))
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ (V : Set _) ∩ U) (m : ℕ) :
    DenseSquare (supportedNativeReducedComparison T hT ((V : Set _) ∩ U) (m + 1))
      (supportedNativeReducedComparison T hT W m) := by
  let RV := Classical.choice (nativeLocalizationRows_of_rows T hT V U m rows)
  let RW := Classical.choice (nativeLocalizationRows_of_rows T hT W U m rows)
  have hUW : U ≤ W := le_sup_left.trans (le_of_eq hcover)
  have hVW : V ≤ W := le_sup_right.trans (le_of_eq hcover)
  have hWU : (W : Set (TestSpace.sphere (2 * j + 3)).top) ∩
      (U : Set (TestSpace.sphere (2 * j + 3)).top) = U := Set.inter_eq_right.mpr hUW
  have hIW : CenteredPositive (2 * j + 3) ((W : Set _) ∩ U) :=
    Eq.mpr (congrArg (CenteredPositive (2 * j + 3)) hWU) hU
  exact transportDenseSquare
    (centeredBoundaryReducedComparisonEquiv T hT hRC V U m hV p hp RV)
    (centeredPointReducedComparisonEquiv T hT hRC W U m hIW p ⟨hVW hp.1, hp.2⟩ RW).symm
    (directNativeCoverDenseSquare_of_cover T hT cofinality doubling U V W hcover m)

end
end Submission.Obl.hs304_reduced_stage_chain
