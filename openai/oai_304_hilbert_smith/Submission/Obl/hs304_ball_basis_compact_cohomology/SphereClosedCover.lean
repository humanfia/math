/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 6659a03,
Submission/Obl/hs304_local_ball_dual_interior_constant/ClosedCover.lean.
The source's accepted o172/o167/library APIs remain imports. Hemisphere geometry
is imported from CylinderHemisphere, which preserves its LeanPool attribution.
-/
import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover
import Submission.Lib.HS304DerivedSheaves

/-!
The accepted closed-cover sequence supplies Mayer-Vietoris triangles of actual
bounded-below sheaves and their derived direct images.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance SphereClosedCoverDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance SphereClosedCoverCommShift {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance SphereClosedCoverTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

/-- The actual short-exact-sequence triangle of the constant coefficients on a
binary closed cover. -/
def closedCoverTriangle {X : TopCat.{0}} (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = Set.univ) :
    Triangle (Ambient X) :=
  singleTrianglePlus (closedCoverSheafComplex_shortExact A B hA hB hcover)

theorem closedCoverTriangle_distinguished {X : TopCat.{0}} (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = Set.univ) :
    closedCoverTriangle A B hA hB hcover ∈ distTriang (Ambient X) :=
  singleTrianglePlus_distinguished (closedCoverSheafComplex_shortExact A B hA hB hcover)

/-- The same Mayer-Vietoris triangle after the actual derived direct image. -/
def derivedClosedCoverTriangle {X Y : TopCat.{0}} (f : X ⟶ Y) (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = Set.univ) :
    Triangle (Ambient Y) :=
  (derivedPush f).mapTriangle.obj (closedCoverTriangle A B hA hB hcover)

theorem derivedClosedCoverTriangle_distinguished {X Y : TopCat.{0}}
    (f : X ⟶ Y) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) :
    derivedClosedCoverTriangle f A B hA hB hcover ∈ distTriang (Ambient Y) :=
  Functor.map_distinguished (derivedPush f) _
    (closedCoverTriangle_distinguished A B hA hB hcover)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
