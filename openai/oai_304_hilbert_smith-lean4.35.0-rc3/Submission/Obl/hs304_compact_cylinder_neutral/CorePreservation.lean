import Submission.Obl.hs304_compact_cylinder_neutral.ProperBaseChange
import Submission.Obl.hs304_compact_cylinder_neutral.PrismSquare

/-! Cylinder inverse image preserves the literal compact-source thick core.
The prism membership and generator reduction are from x0743; proper base
change supplies their previously missing geometric comparison. -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance corePreservationDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y
local instance corePreservationTriangulated (Y : TopCat.{0}) :
    (testObjects Y).IsTriangulated := testObjects_triangulated Y
local instance corePreservationIsoClosed (Y : TopCat.{0}) :
    (testObjects Y).IsClosedUnderIsomorphisms := by dsimp [testObjects]; infer_instance
local instance corePreservationCylinderAdditive (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) : (ambientCylinder X Z e).Additive := by
  dsimp [ambientCylinder]
  infer_instance

/-- Actual inverse image along the cylinder projection preserves the
fixed compact-source category, for any specified homeomorphic model. -/
theorem cylinderCore_preserves (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top) :
    testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e) := by
  apply cylinderCore_preserves_of_generators X Z e
  intro A hA
  rcases hA with rfl | ⟨N, K, hK, f, ⟨v⟩⟩
  · exact (testObjects Z.top).prop_of_isZero
      ((ambientCylinder X Z e).map_isZero (isZero_zero _))
  · let Y := TopCat.of ↥K.space
    letI : CompactSpace Y := isCompact_iff_compactSpace.mp (polyhedron_isCompact N K hK)
    letI : T2Space X.top := testSpace_t2 X
    letI : T2Space Z.top := testSpace_t2 Z
    let g := cylinderPrismMap e (TopCat.ofHom f)
    have hf : IsProperMap (TopCat.ofHom f) := f.continuous.isProperMap
    have hg : IsProperMap g := cylinderPrismMap_isProper e (TopCat.ofHom f)
    let bc := properDerivedBaseChangeIsoOfIsPullback (K := ℝ) (TopCat.ofHom f) g
      (intervalProjection Y) (TopCat.ofHom (cylinderProjection e))
      (cylinderPrism_isPullback e (TopCat.ofHom f)) hf.isClosedMap
      (fun _ => hf.isCompact_preimage isCompact_singleton) hg.isClosedMap
      (fun _ => hg.isCompact_preimage isCompact_singleton)
    let w := (ambientCylinder X Z e).mapIso v ≪≫ bc.app (realConstantComplex Y) ≪≫
      (derivedPush g).mapIso (derivedConstantPullbackIso (intervalProjection Y))
    exact (testObjects Z.top).prop_of_iso w.symm
      (derivedPush_testObjects g _ (intervalPolyhedronConstant_mem_test N K hK))

end
end Submission.Obl.hs304_compact_cylinder_neutral
