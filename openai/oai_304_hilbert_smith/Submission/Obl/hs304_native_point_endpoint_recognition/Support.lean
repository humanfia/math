import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_compact_source_germ_calculus.Support

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_point_endpoint_recognition

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance supportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance supportTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance supportSemialgebraicIso (n : ℕ) : (semialgebraicObjects n).IsClosedUnderIsomorphisms := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- A zero test object is native in either category and has empty compact support. -/
theorem sphere_supported_of_isZero (n : ℕ) (s : Bool)
    (Y : Set (TestSpace.sphere n).top) (Z : TestCategory (TestSpace.sphere n).top)
    (hZ : IsZero Z) : sphereObjects n s Z.obj ∧ CompactSupportIn Y Z.obj := by
  have hz : IsZero Z.obj := (testInclusion (TestSpace.sphere n).top).map_isZero hZ
  refine ⟨?_, ∅, isCompact_empty, Set.empty_subset Y, ?_⟩
  · cases s
    · exact Z.property
    · exact (semialgebraicObjects n).prop_of_iso ((isZero_zero _).iso hz)
        ((semialgebraicGenerators n).le_triangEnvelope _ (Or.inl rfl))
  · intro x _ r
    exact Submission.Obl.hs304_compact_source_germ_calculus.stalkZero_of_isZero hz x r

end
end Submission.Obl.hs304_native_point_endpoint_recognition
