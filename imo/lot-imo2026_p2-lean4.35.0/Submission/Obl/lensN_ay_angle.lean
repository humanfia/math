import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lensN_ay_angle`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensN_ay_angle`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensN_ay_angle/`
belong to this obligation.
-/

theorem Submission.lensN_ay_angle : ∀ (A B C K L O M N Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O Y = dist O A → Y ≠ L → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → ¬ Collinear ℝ ({A, K, L} : Set Plane) → EuclideanGeometry.angle A Y L = Real.pi - EuclideanGeometry.angle A K L → Y ≠ N → EuclideanGeometry.angle A Y N = Real.pi - EuclideanGeometry.angle A K L := by
  intro A B C K L O M N Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hYord _ _ hchi hYN
  -- The distance equality is equality in the triangle inequality for `Y, N, L`,
  -- so `N` lies on the segment `[Y, L]`, i.e. `Wbtw ℝ Y N L`.
  have hW : Wbtw ℝ Y N L := by
    rw [← dist_add_dist_eq_iff]
    rw [dist_comm Y N, dist_comm N L, dist_comm Y L]
    linarith
  -- Inserting a point of the ray `Y N` beyond `N` (namely `L`) does not change the angle at `Y`.
  calc
    EuclideanGeometry.angle A Y N = EuclideanGeometry.angle A Y L :=
      hW.angle_eq_right A (Ne.symm hYN)
    _ = Real.pi - EuclideanGeometry.angle A K L := hchi
