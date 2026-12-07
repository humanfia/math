import Submission.Obl.hs304_reduced_stage_chain.NeighborRestriction
import Submission.Obl.hs304_reduced_stage_chain.SupportedCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance neighborTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

/-- The native neighboring boundary duality is integrally equivalent to
its literal degree-`m+1` supported sphere presentation. -/
def nativeNeighborFunctor :
    ExactDualityFunctor (neighborDuality (nativeDuality T hT s W m)
      (nativeDuality_exact T hT s W m)) (nativeDuality T hT s W (m + 1)) :=
  restrictedNeighborFunctor (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (degreeDuality_exact T m _) (nativeProp (2 * j + 3) s W)
    (nativeProp_dual T hT s W m) (nativeProp_dual T hT s W (m + 1))

/-- The equivalence retains the actual ambient class map of the neighboring inclusion. -/
def nativeNeighborComparison : DualityFunctor.CompatibleIso
    ((nativeNeighborFunctor T hT s W m).toDualityFunctor.comp
      (nativeInclusion T hT s W (m + 1)).toDualityFunctor)
    (neighborFunctor (nativeDuality_exact T hT s W m) (degreeDuality_exact T m _)
      (nativeInclusion T hT s W m)).toDualityFunctor :=
  restrictedNeighborComparison (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (degreeDuality_exact T m _) (nativeProp (2 * j + 3) s W)
    (nativeProp_dual T hT s W m) (nativeProp_dual T hT s W (m + 1))

/-- The forward integral equivalence is the original exact native class map. -/
def nativeNeighborWittEquivalence :
    WittGroup (neighborDuality (nativeDuality T hT s W m) (nativeDuality_exact T hT s W m)) ≃+
      nativeWitt T hT s W (m + 1) :=
  restrictedNeighborWittEquivalence (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (degreeDuality_exact T m _) (nativeProp (2 * j + 3) s W)
    (nativeProp_dual T hT s W m) (nativeProp_dual T hT s W (m + 1))

end
end Submission.Obl.hs304_reduced_stage_chain
