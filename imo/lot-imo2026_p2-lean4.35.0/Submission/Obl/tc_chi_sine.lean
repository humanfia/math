import Mathlib
import ChallengeDeps
import Submission.Obl.lam_sine
import Submission.Obl.chi_cot_angle
set_option linter.unusedVariables false

/-!
# `Submission.tc_chi_sine`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tc_chi_sine`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tc_chi_sine/`
belong to this obligation.
-/

theorem Submission.tc_chi_sine : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (dist A K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K) = dist A B * Real.sin (EuclideanGeometry.angle K B A) ∧ dist A L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) ∧ dist A C * Real.sin (EuclideanGeometry.angle A C B) = dist A B * Real.sin (EuclideanGeometry.angle A B C) ∧ EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K + EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C + EuclideanGeometry.angle A C B = Real.pi ∧ dist A L * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A K L) = (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A K L)) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  -- the sine-rule and angle data `D` (o040 `lam_sine`): conjuncts 1-5
  have hD := Submission.lam_sine A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1,
    -- the cotangent formula for `chi = angle AKL` (conjunct 6)
    Submission.chi_cot_angle A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3⟩
