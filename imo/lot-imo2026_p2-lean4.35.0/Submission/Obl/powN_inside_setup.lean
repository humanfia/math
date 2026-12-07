import Mathlib
import ChallengeDeps
import Submission.Obl.powN_angle_order
import Submission.Obl.lensN_noncollinear
import Submission.Obl.powN_inside_setup.angle_sum
import Submission.Obl.powN_inside_setup.opposite_side
set_option linter.unusedVariables false

/-!
# `Submission.powN_inside_setup`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.powN_inside_setup`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/powN_inside_setup/`
belong to this obligation.

The three conjuncts are supplied by:

* (i) `¬ Collinear {A, K, L}`: lib, `Submission.lensN_noncollinear` (o070);
* (ii) `(affineSpan {A, L}).SOppSide N K`: `Submission.Obl.powN_inside_setup.sOppSide_AL`
  (`Submission/Obl/powN_inside_setup/opposite_side.lean`);
* (iii) `∠ANL + ∠AKL > π`: `Submission.Obl.powN_inside_setup.angle_sum_gt`
  (`Submission/Obl/powN_inside_setup/angle_sum.lean`).
-/

theorem Submission.powN_inside_setup : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → EuclideanGeometry.angle K B L < EuclideanGeometry.angle A K L → ¬ Collinear ℝ ({A, K, L} : Set Plane) ∧ (affineSpan ℝ ({A, L} : Set Plane)).SOppSide N K ∧ EuclideanGeometry.angle A N L + EuclideanGeometry.angle A K L > Real.pi := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa hangleeq hO hne hE2 hE3 hlt
  refine ⟨?_, ?_, ?_⟩
  · exact Submission.lensN_noncollinear A B C M N K L O hABC hM hN hK hL hKa hLa hO
  · exact Submission.Obl.powN_inside_setup.sOppSide_AL A B C K L M N hABC hM hN hK hL hKa hLa
  · exact Submission.Obl.powN_inside_setup.angle_sum_gt A B C K L M N hABC hM hN hK hL hKa
      hLa hangleeq hE2 hE3 hlt
