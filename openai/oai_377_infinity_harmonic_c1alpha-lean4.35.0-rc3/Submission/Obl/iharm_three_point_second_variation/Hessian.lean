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
      fderiv ℝ (fderiv ℝ (threePointTest B midpointMap separationMap mismatchMap)) z v v := by
  have heq : test B P = fun y =>
      threePointTest B midpointMap separationMap mismatchMap y - (-affineMap P) y - 0 := by
    funext y
    simp only [test, neg_apply, sub_neg_eq_add, sub_zero]
    ring
  rw [heq]
  exact fderiv2_sub_affine (-affineMap P) 0 z v v
    (threePointTest_contDiffAt midpointMap separationMap mismatchMap z hB hz)

/-- The exact second variation after passing to the midpoint and displacement coordinates. -/
lemma hessian_explicitDirection {B : E → ℝ} (P : E) (z : Fin 3 → E)
    (hB : ContDiffAt ℝ 2 B (midpointMap z)) (hz : separationMap z ≠ 0) :
    fderiv ℝ (fderiv ℝ (test B P)) z (explicitDirection B P z) (explicitDirection B P z) =
      secondVar B P (midpointMap z) (mismatchMap z) ‖separationMap z‖ := by
  let r := ‖separationMap z‖
  let c := midpointMap z
  let h := mismatchMap z
  let a := slope B c h r
  let w := cVel B P c h r
  let k := hVel B c r
  let e := r⁻¹ • separationMap z
  let σ := explicitDirection B P z
  have hr : 0 < r := norm_pos_iff.2 hz
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  have hsep : separationMap z = r • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hσsep : separationMap σ = (2 * a) • e := separation_explicitDirection B P z
  have hσc : midpointMap σ = w := by
    rw [midpoint_explicitDirection, centerVelocity_eq]
  have hσh : mismatchMap σ = k := mismatch_explicitDirection B P z
  rw [test_hessian_without_affine P z σ hB hz,
    Submission.Lib.IHarmThreePointHessian.hessian_threePointTest
      midpointMap separationMap mismatchMap z σ e r a hB he hr hsep hσsep,
    hσc, hσh]
  change _ = penaltyVar h k r (2 * a) + weightVar B c w r a
  simp only [penaltyVar, weightVar, flatR, flatnessRadial, flatR']
  ring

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
