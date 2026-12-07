import Mathlib
import ChallengeDeps
import Submission.Obl.tc_keq_leq
import Submission.Obl.lam_sine
import Submission.Obl.lam_core
import Submission.Obl.tc_chi_kelim
import Submission.Obl.tc_chi_lelim
set_option linter.unusedVariables false

/-!
# `Submission.tc_cot_lambda`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tc_cot_lambda`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tc_cot_lambda/`
belong to this obligation.
-/

theorem Submission.tc_cot_lambda : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → Real.cos (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) = Real.sin (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle B A K) * Real.cos (EuclideanGeometry.angle A C B) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  exact Submission.lam_core A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
    (Submission.lam_sine A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3)
    (Submission.tc_chi_kelim A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3)
    (Submission.tc_chi_lelim A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3)
