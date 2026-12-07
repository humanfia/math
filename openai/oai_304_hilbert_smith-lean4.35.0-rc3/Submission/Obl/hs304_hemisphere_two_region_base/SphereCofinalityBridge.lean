-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/SphereCofinalityBridge.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.AmbientCoreSupport
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory
import Submission.Lib.HS304SemialgebraicWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance cofinalDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cofinalTestsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance cofinalTestsIso (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- Match the frozen cohomology support to the accepted derived-stalk
support before using its categorical closure. -/
theorem compactSupportIn_eq_derived (X : TopCat.{0}) (W : Set X) :
    CompactSupportIn W = Submission.Obl.hs304_open_core_image_duality.compactSupportIn X W := by
  funext A
  exact propext (Submission.Obl.hs304_open_core_image_duality.compactSupportIn_iff_cohomology
    X W A).symm

local instance cofinalSupportTriangulated (X : TopCat.{0}) (W : Set X) :
    (CompactSupportIn W).IsTriangulated := by
  rw [compactSupportIn_eq_derived]
  exact Submission.Obl.hs304_open_core_image_duality.compactSupportIn_triangulated X W

local instance cofinalSupportRetracts (X : TopCat.{0}) (W : Set X) :
    (CompactSupportIn W).IsStableUnderRetracts := by
  rw [compactSupportIn_eq_derived]
  exact Submission.Obl.hs304_open_core_image_duality.compactSupportIn_retracts X W

local instance cofinalSphereObjectsTriangulated (d : ℕ) (s : Bool) :
    (sphereObjects d s).IsTriangulated := by
  cases s
  · exact testObjects_triangulated _
  · letI : (semialgebraicGenerators d).Nonempty := ⟨0, Or.inl rfl⟩
    change (semialgebraicGenerators d).triangEnvelope.IsTriangulated
    infer_instance

local instance cofinalSphereObjectsIso (d : ℕ) (s : Bool) :
    (sphereObjects d s).IsClosedUnderIsomorphisms := by
  cases s <;> dsimp [sphereObjects, semialgebraicObjects, testObjects] <;> infer_instance

local instance cofinalSphereSupportTriangulated (d : ℕ) (s : Bool)
    (W : TopologicalSpace.Opens (TestSpace.sphere d).top) :
    (sphereSupport d s W).IsTriangulated := by
  change ((CompactSupportIn (W : Set (TestSpace.sphere d).top)).inverseImage (sphereObjects d s).ι).IsTriangulated
  infer_instance

local instance cofinalSphereSupportIso (d : ℕ) (s : Bool)
    (W : TopologicalSpace.Opens (TestSpace.sphere d).top) :
    (sphereSupport d s W).IsClosedUnderIsomorphisms := by
  change ((CompactSupportIn (W : Set (TestSpace.sphere d).top)).inverseImage (sphereObjects d s).ι).IsClosedUnderIsomorphisms
  infer_instance

private theorem cofinalSphereObjects_le (d : ℕ) (s : Bool) :
    sphereObjects d s ≤ testObjects (TestSpace.sphere d).top := by
  cases s
  · exact le_rfl
  · exact semialgebraicObjects_le d

/-- The compact-core carrier used for the supported native Witt groups. -/
abbrev cofinalCoreObjects (d : ℕ) (s : Bool) (W : Set (TestSpace.sphere d).top) :
    ObjectProperty (TestCategory (TestSpace.sphere d).top) :=
  coreSupportObjects (sphereObjects d s) (testObjects (TestSpace.sphere d).top)
    (CompactSupportIn W)

local instance cofinalCoreObjectsTriangulated (d : ℕ) (s : Bool)
    (W : Set (TestSpace.sphere d).top) : (cofinalCoreObjects d s W).IsTriangulated :=
  coreSupportObjects_triangulated _ _ _

/-- The unchanged ambient cohomology support inside that carrier. -/
abbrev cofinalCoreFurther (d : ℕ) (s : Bool) (W U : Set (TestSpace.sphere d).top) :
    ObjectProperty (cofinalCoreObjects d s W).FullSubcategory :=
  coreFurtherSupport (sphereObjects d s) (testObjects (TestSpace.sphere d).top)
    (CompactSupportIn W) (CompactSupportIn U)

local instance cofinalCoreFurtherTriangulated (d : ℕ) (s : Bool)
    (W U : Set (TestSpace.sphere d).top) : (cofinalCoreFurther d s W U).IsTriangulated :=
  coreFurtherSupport_triangulated _ _ _ _

/-- The supplied open-cover cofinality applies to the literal core-based
native support categories, with no change to the compact support convention. -/
theorem sphereCoreCoverCofinal (cofinality : NativeOpenCoverCofinality)
    (d : ℕ) (s : Bool) (U V W : TopologicalSpace.Opens (TestSpace.sphere d).top)
    (hcover : U ⊔ V = W) :
    CoverCofinal (cofinalCoreObjects d s (W : Set (TestSpace.sphere d).top)).FullSubcategory
      (cofinalCoreFurther d s W U) (cofinalCoreFurther d s W V) := by
  exact coverCofinal_coreSupport (sphereObjects d s) (testObjects (TestSpace.sphere d).top)
    (CompactSupportIn (W : Set (TestSpace.sphere d).top)) (cofinalSphereObjects_le d s)
    (CompactSupportIn (U : Set (TestSpace.sphere d).top)) (CompactSupportIn (V : Set (TestSpace.sphere d).top))
    (cofinality d s U V W hcover)

end
end Submission.Obl.hs304_hemisphere_two_region_base
