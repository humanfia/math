import Mathlib
import ChallengeDeps
import Submission.Obl.lensM_inside
import Submission.Lib.PowPoint
set_option linter.unusedVariables false

/-!
# `Submission.pow_M`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.pow_M`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/pow_M/`
belong to this obligation.
-/

theorem Submission.pow_M : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → ∃ X : Plane, dist O X = dist O A ∧ X ≠ K ∧ Collinear ℝ ({M, K, X} : Set Plane) ∧ dist K X = dist K M + dist M X ∧ dist M K * dist M X = dist O A ^ 2 - dist O M ^ 2 := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne E2 E3
  -- The sign: `M` is strictly inside the circumcircle of `AKL` (reused o025).
  have hins : dist O M < dist O A :=
    Submission.lensM_inside A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne E2 E3
  -- `K` is not `M` (otherwise `dist O K = dist O M < dist O A`, contradicting `hO`).
  have hOK : dist O K = dist O A := hO.1.symm
  have hKM : K ≠ M := by
    rintro rfl
    rw [hOK] at hins
    exact lt_irrefl _ hins
  -- The power-of-a-point construction of lib.
  exact Submission.Lib.PowPoint.exists_pow_point (R := dist O A) rfl hOK hKM hins.le
