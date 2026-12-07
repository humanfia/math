import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
set_option linter.unusedVariables false

/-!
# `o030` helper: the angle sum `∠ANL + ∠AKL > π`

Under the frozen hypotheses (`hlt` included) this proves the third conjunct of
`Submission.powN_inside_setup`.  The only geometry is
`∠ANL = π - ∠LNC` (midpoint `N`) and `∠LNC = ∠KBL` (`Submission.iso_angle_conv`).
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.powN_inside_setup

/-- If `N` is the midpoint of `A C`, then `∠ A N L = π - ∠ L N C`. -/
lemma angle_ANL_eq_pi_sub (A C N L : Plane) (hN : N = midpoint ℝ A C) :
    EuclideanGeometry.angle A N L = Real.pi - EuclideanGeometry.angle L N C := by
  have h1 : N - C = (2 : ℝ)⁻¹ • (A - C) :=
    Submission.Obl.iso_side_order.midpoint_sub_left hN
  have h2 : N - A = (2 : ℝ)⁻¹ • (C - A) :=
    Submission.Obl.iso_side_order.midpoint_sub_right hN
  have hAN : A - N = N - C := by
    rw [show A - N = -(N - A) by abel, h2, h1]
    module
  have hANC : A - N = -(C - N) := by rw [neg_sub]; exact hAN
  show InnerProductGeometry.angle (A - N) (L - N)
      = Real.pi - InnerProductGeometry.angle (L - N) (C - N)
  rw [hANC, InnerProductGeometry.angle_neg_left]
  rw [InnerProductGeometry.angle_comm]

/-- **Third conjunct of o030.** -/
lemma angle_sum_gt (A B C K L M N : Plane)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K) (hL : InsideTriangle B N C L)
    (hKa : InsideAngle L B A K) (hLa : InsideAngle A C K L)
    (hangleeq : EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L)
    (hE2 : 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L)
      = dist A C * Real.sin (EuclideanGeometry.angle K B L))
    (hE3 : 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K)
      = dist A B * Real.sin (EuclideanGeometry.angle L C K))
    (hlt : EuclideanGeometry.angle K B L < EuclideanGeometry.angle A K L) :
    EuclideanGeometry.angle A N L + EuclideanGeometry.angle A K L > Real.pi := by
  have hconv :=
    Submission.iso_angle_conv A B C K L M N hABC hM hN hK hL hKa hLa hangleeq hE2 hE3
  have h1 := angle_ANL_eq_pi_sub A C N L hN
  linarith [hconv.1, h1]

end Submission.Obl.powN_inside_setup
