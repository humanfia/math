import Submission.Obl.iharm_three_point_second_variation.Test
import Submission.Lib.IHarmThreePointHessian

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section
open Filter
open scoped Topology
open Submission.Lib.IHarmThreePoint
open Submission.Lib.IHarmCalculus

namespace Submission.Obl.iharm_three_point_second_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma test_hessian_without_affine {B : E → ℝ} (P : E) (z v : Fin 3 → E)
    (hB : ContDiffAt ℝ 2 B (midpointMap z)) (hz : separationMap z ≠ 0) :
    fderiv ℝ (fderiv ℝ (test B P)) z v v =
      fderiv ℝ (fderiv ℝ (threePointTest B midpointMap separationMap mismatchMap)) z v v := (by
  have h := fderiv2_sub_affine (φ := test B P) (affineMap P) 0 z v v
    (test_contDiffAt P z hB hz)
  have heq : (fun y => test B P y - affineMap P y - 0) =
      threePointTest B midpointMap separationMap mismatchMap := by
    funext y
    simp only [test, sub_zero, add_sub_cancel_left]
  rw [heq] at h
  exact h.symm
  )
lemma hessian_explicitDirection {B : E → ℝ} (P : E) (z : Fin 3 → E)
    (hB : ContDiffAt ℝ 2 B (midpointMap z)) (hz : separationMap z ≠ 0) :
    fderiv ℝ (fderiv ℝ (test B P)) z (explicitDirection B P z) (explicitDirection B P z) =
      secondVar B P (midpointMap z) (mismatchMap z) ‖separationMap z‖ := (by
  let r := ‖separationMap z‖
  let e := r⁻¹ • separationMap z
  let σ := explicitDirection B P z
  have hr : 0 < r := norm_pos_iff.2 hz
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  have hsep : separationMap z = r • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hs := separation_explicitDirection B P z
  rw [radialSlope_eq] at hs
  have hc := midpoint_explicitDirection B P z
  rw [centerVelocity_eq] at hc
  have hh : mismatchMap (explicitDirection B P z) = hVel B (midpointMap z) r :=
    mismatch_explicitDirection B P z
  refine (test_hessian_without_affine P z σ hB hz).trans ?_
  refine (Submission.Lib.IHarmThreePointHessian.hessian_threePointTest
    midpointMap separationMap mismatchMap z σ e r
    (slope B (midpointMap z) (mismatchMap z) r) hB he hr hsep hs).trans ?_
  dsimp only [σ, r] at hh ⊢
  simp only [hc, hh, secondVar]
  generalize midpointMap z = c, mismatchMap z = h, ‖separationMap z‖ = t
  generalize slope B c h t = a, cVel B P c h t = w, hVel B c t = k
  simp only [penaltyVar, weightVar, flatR, flatnessRadial, flatR']
  ring
  )

lemma test_calculus {B : E → ℝ} (P : E) (z : Fin 3 → E)
    (hB : ContDiffAt ℝ 2 B (midpointMap z)) (hz : separationMap z ≠ 0) :
    ContDiffAt ℝ 2 (test B P) z ∧
      fderiv ℝ (fderiv ℝ (test B P)) z
        (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) •
          (InnerProductSpace.toDual ℝ E).symm
            (fderiv ℝ (fun y => test B P (Function.update z j y)) (z j)))
        (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) •
          (InnerProductSpace.toDual ℝ E).symm
            (fderiv ℝ (fun y => test B P (Function.update z j y)) (z j))) =
      secondVar B P (midpointMap z) (mismatchMap z) ‖separationMap z‖ := by
  refine ⟨test_contDiffAt P z hB hz, ?_⟩
  rw [prescribedDirection_eq P z (hB.differentiableAt (by norm_num)) hz]
  exact hessian_explicitDirection P z hB hz

end Submission.Obl.iharm_three_point_second_variation
