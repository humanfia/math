import Mathlib
import ChallengeDeps
import Submission.Lib.PowPoint
import Submission.Obl.powN_angle_order
import Submission.Obl.powN_inside_setup
import Submission.Obl.powN_circle_criterion
set_option linter.unusedVariables false

/-!
# `Submission.pow_N`

Prove the theorem at the end of this file and keep its statement as
it is. Put helper declarations in `namespace Submission.Obl.pow_N`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/pow_N/`
belong to this obligation.

The proof is the assembly of three children and one lib lemma:

* `Submission.powN_angle_order` : `∠ K B L < ∠ A K L` in the configuration;
* `Submission.powN_inside_setup` : non-collinearity of `A K L`, the fact that
  `N` and `K` are on opposite sides of the line `A L`, and
  `∠ A N L + ∠ A K L > π`;
* `Submission.powN_circle_criterion` : a point seeing the chord `A L` from the
  opposite side of `K` under an angle larger than `π - ∠ A K L` is strictly
  inside the circumcircle, i.e. `dist O N < dist O A`;
* `Submission.Lib.PowPoint.exists_pow_point` (lib, contributed from `o010`) :
  the second intersection `Y` of the line `N L` with the circle, on the ray
  opposite to `N L`, with `N L * N Y = R ^ 2 - O N ^ 2`.

Nothing but applications is left to this file.
-/

theorem Submission.pow_N : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → ∃ Y : Plane, dist O Y = dist O A ∧ Y ≠ L ∧ Collinear ℝ ({N, L, Y} : Set Plane) ∧ dist L Y = dist L N + dist N Y ∧ dist N L * dist N Y = dist O A ^ 2 - dist O N ^ 2 := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  have hz : EuclideanGeometry.angle K B L < EuclideanGeometry.angle A K L :=
    Submission.powN_angle_order A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  obtain ⟨hncol, hside, hang⟩ :=
    Submission.powN_inside_setup A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hz
  have hin : dist O N < dist O A :=
    Submission.powN_circle_criterion A K L N O hncol hO.1 hO.2 hside hang
  have hLN : L ≠ N := by
    intro h
    rw [← h] at hin
    linarith [hO.2]
  exact Submission.Lib.PowPoint.exists_pow_point (O := O) (A := A) (K := L) (M := N)
    (R := dist O A) rfl hO.2.symm hLN hin.le
