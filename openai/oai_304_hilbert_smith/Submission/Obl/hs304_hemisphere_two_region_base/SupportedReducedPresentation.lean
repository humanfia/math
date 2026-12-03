-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/SupportedReducedPresentation.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.SupportedPresentation

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 200000

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SupportedWittStages
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- The presentation bridge commutes with the original specified degree push,
so it identifies the native and frozen reduced groups integrally. -/
def supportedNativeReducedComparisonEquiv (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    ComparisonEquiv (supportedNativeReducedComparison T hT W m)
      (Submission.Lib.HS304SupportedWittStages.reduce
        (supportedComparison T (2 * j + 3) m W) (augmentation T (2 * j + 3) m W)) :=
  (supportedNativeComparisonEquiv T hT W m).reduce
    (supportedNativeAugmentation T hT W m) (augmentation T (2 * j + 3) m W)
    (fun x => DFunLike.congr_fun (nativePresentationEquiv_augmentation
      (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
      (nativeProp (2 * j + 3) false W) (nativeProp_dual T hT false W m)
      (nativeMapWittGroup (degreePush T m (X := TestSpace.sphere (2 * j + 3))
        (Y := TestSpace.point)
        (ContinuousMap.const (TestSpace.sphere (2 * j + 3)).top
          (⟨0, rfl⟩ : TestSpace.point.top))))) x)

/-- In particular the ordered degree-`k` hemisphere stage has exactly the
new frozen reduced-stage presentation and augmentation. -/
def supportedNativeStageEquiv (k : ℕ) :
    ComparisonEquiv
      (supportedNativeReducedComparison T hT (stage (2 * j + 3) k) k)
      (reducedStage T (2 * j + 3) k) :=
  supportedNativeReducedComparisonEquiv T hT (stage (2 * j + 3) k) k

end
end Submission.Obl.hs304_hemisphere_two_region_base
