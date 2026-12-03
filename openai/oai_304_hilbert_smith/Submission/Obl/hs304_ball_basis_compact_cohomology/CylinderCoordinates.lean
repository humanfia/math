import Submission.Obl.hs304_ball_basis_compact_cohomology.ConvexCohomology
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.BallGeometry

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_closed_ball_constant_positive_acyclic

noncomputable section

local instance cylinderCoordinatesDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cylinderCoordinatesPointSubsingleton : Subsingleton TestSpace.point.top :=
  ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩

/-- Product coordinates for a closed ball times the closed unit interval. -/
def ballCylinderCoordinates (n : ℕ) :
    (TestSpace.closedBall n).top × unitInterval → (Fin (n + 1) → ℝ) := fun x =>
  Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ) ((x.2 : ℝ), ballCoordinates n x.1)

theorem ballCylinderCoordinates_isEmbedding (n : ℕ) :
    Topology.IsEmbedding (ballCylinderCoordinates n) :=
  (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).toHomeomorph.isEmbedding.comp
    ((Topology.IsEmbedding.subtypeVal.prodMap (ballCoordinates_isEmbedding n)).comp
      (Homeomorph.prodComm (TestSpace.closedBall n).top unitInterval).isEmbedding)

theorem ballCylinderCoordinates_image_convex (n : ℕ) :
    Convex ℝ (ballCylinderCoordinates n '' Set.univ) := by
  let e := Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)
  have heq : ballCylinderCoordinates n '' Set.univ =
      e '' (Set.Icc (0 : ℝ) 1 ×ˢ (ballCoordinates n '' Set.univ)) := by
    ext z
    constructor
    · rintro ⟨⟨b, t⟩, _, rfl⟩
      exact ⟨((t : ℝ), ballCoordinates n b), ⟨t.property, ⟨b, Set.mem_univ _, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, ⟨b, _, rfl⟩⟩, rfl⟩
      exact ⟨(b, ⟨t, ht⟩), Set.mem_univ _, rfl⟩
  rw [heq]
  exact ((convex_Icc (0 : ℝ) 1).prod (ballCoordinates_image_univ_convex n)).linear_image
    e.toLinearMap

theorem ballCylinder_univ_isCompact (n : ℕ) :
    IsCompact (Set.univ : Set ((TestSpace.closedBall n).top × unitInterval)) := by
  letI : CompactSpace (TestSpace.closedBall n).top :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  exact isCompact_univ

theorem ball_preconnected (n : ℕ) : PreconnectedSpace (TestSpace.closedBall n).top :=
  isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected

theorem ballCylinder_preconnected (n : ℕ) :
    PreconnectedSpace ((TestSpace.closedBall n).top × unitInterval) := by
  letI := ball_preconnected n
  infer_instance

/-- Every disk-times-interval model has actual constant cohomology only in degree zero. -/
theorem ballCylinder_cohomology_isZero (n : ℕ) (q : ℤ) (hq : q ≠ 0) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TopCat.of ((TestSpace.closedBall n).top × unitInterval)))).obj
        (realConstantComplex (TopCat.of ((TestSpace.closedBall n).top × unitInterval)))) q) :=
  compactConvex_cohomology_isZero _ (ballCylinderCoordinates n)
    (ballCylinderCoordinates_isEmbedding n) (ballCylinder_univ_isCompact n)
    (ballCylinderCoordinates_image_convex n) q hq

theorem ball_cohomology_isZero (n : ℕ) (q : ℤ) (hq : q ≠ 0) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.closedBall n).top)).obj
        (realConstantComplex (TestSpace.closedBall n).top)) q) :=
  compactConvex_cohomology_isZero _ (ballCoordinates n)
    (ballCoordinates_isEmbedding n) (closedBall_univ_isCompact n)
    (ballCoordinates_image_univ_convex n) q hq

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder
