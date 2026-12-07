-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/BoundaryGeometry.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.PointSections
import Mathlib.Analysis.Convex.Strict.Extreme

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt

local instance boundaryGeometryBallT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- Removing a boundary point from the ambient closed ball preserves convexity. -/
theorem boundary_puncture_convex (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {z.val}) := by
  have hz0 : z.val ≠ 0 := by
    intro h
    simpa [h] using hz
  letI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨z.val, 0, hz0⟩⟩
  have he : z.val ∈ Set.extremePoints ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rwa [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  exact ((convex_closedBall _ _).mem_extremePoints_iff_convex_sdiff.mp he).2

/-- The nested subtype used by the literal ball puncture is its ambient set difference. -/
def ballPunctureHomeomorph (n : ℕ) (z : (TestSpace.closedBall n).top) :
    puncturedOpen (TestSpace.closedBall n).top z ≃ₜ
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {z.val}) where
  toFun x := ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The literal punctured closed ball at a boundary point is contractible. -/
theorem boundary_puncture_contractible (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContractibleSpace (puncturedOpen (TestSpace.closedBall n).top z) := by
  have hz0 : z.val ≠ 0 := by
    intro h
    simpa [h] using hz
  letI : ContractibleSpace
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {z.val}) :=
    (boundary_puncture_convex n z hz).contractibleSpace
      ⟨0, Metric.mem_closedBall_self (by norm_num), by simpa [eq_comm] using hz0⟩
  exact (ballPunctureHomeomorph n z).contractibleSpace

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
