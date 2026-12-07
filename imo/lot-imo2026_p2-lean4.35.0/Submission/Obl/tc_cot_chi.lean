import Mathlib
import ChallengeDeps
import Submission.Obl.tc_chi_sine
import Submission.Obl.tc_chi_kelim
import Submission.Obl.tc_chi_lelim
import Submission.Obl.tc_chi_core
set_option linter.unusedVariables false

/-!
# `Submission.tc_cot_chi`

The glue of the split of `o021`.  The four children of the split are:

* `Submission.tc_chi_sine`  -- the sine-rule and angle data `D` of the configuration;
* `Submission.tc_chi_kelim` -- the K-equation with `cot (angle L C K)` eliminated;
* `Submission.tc_chi_lelim` -- the L-equation with `cot (angle K B L)` eliminated;
* `Submission.tc_chi_core`  -- the algebraic core, which from `D`, the two elimination
  relations and the hypotheses of the obligation derives the frozen conclusion.

The glue only applies them: every child is used, nothing else is assumed.
-/

theorem Submission.tc_cot_chi : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → Real.cos (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) = Real.sin (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle C A L) * Real.cos (EuclideanGeometry.angle A B C) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  have hD := Submission.tc_chi_sine A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  have hKelim := Submission.tc_chi_kelim A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  have hLelim := Submission.tc_chi_lelim A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  exact Submission.tc_chi_core A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hKelim hLelim
