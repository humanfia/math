import Submission.Obl.iharm_three_point_second_variation.Coordinates
import Submission.Lib.IHarmThreePoint
import Submission.Obl.iharm_three_point_second_variation.Defs

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section
open Filter
open scoped Topology
open Submission.Lib.IHarmThreePoint
open Submission.Lib.IHarmCalculus
open Submission.Obl.iharm_semiconvex_contact_jets

namespace Submission.Obl.iharm_three_point_second_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine plus localized three point test in linear coordinates. -/
def test (B : E → ℝ) (P : E) (z : Fin 3 → E) : ℝ :=
  affineMap P z + threePointTest B midpointMap separationMap mismatchMap z

lemma test_contDiffAt {B : E → ℝ} (P : E) (z : Fin 3 → E)
    (hB : ContDiffAt ℝ 2 B (midpointMap z)) (hz : separationMap z ≠ 0) :
    ContDiffAt ℝ 2 (test B P) z :=(by
  have aux (A : (Fin 3 → E) →L[ℝ] ℝ) (C S H : (Fin 3 → E) →L[ℝ] E)
      (hb : ContDiffAt ℝ 2 B (C z)) (hs : S z ≠ 0) :
      ContDiffAt ℝ 2 (fun x => A x + threePointTest B C S H x) z := by
    have ha : ContDiffAt ℝ 2 A z := A.contDiff.contDiffAt
    have ht := threePointTest_contDiffAt (B := B) C S H z hb hs
    exact ha.add ht
  unfold test
  exact aux (affineMap P) midpointMap separationMap mismatchMap hB hz
  )
def radialSlope (B : E → ℝ) (z : Fin 3 → E) : ℝ :=
  B (midpointMap z) * (1 - 3 * Real.sqrt ‖separationMap z‖ / 16) -
    2 * ‖mismatchMap z‖ ^ 2 / ‖separationMap z‖ ^ 3

lemma fderiv_test_apply {B : E → ℝ} (P : E) (z v : Fin 3 → E)
    (hB : DifferentiableAt ℝ B (midpointMap z)) (hz : separationMap z ≠ 0) :
    fderiv ℝ (test B P) z v = affineMap P v +
      flatnessRadial ‖separationMap z‖ * fderiv ℝ B (midpointMap z) (midpointMap v) +
      radialSlope B z * (inner ℝ (separationMap z) (separationMap v) / ‖separationMap z‖) +
      2 * inner ℝ (mismatchMap z) (mismatchMap v) / ‖separationMap z‖ ^ 2 := (by
  have aux (A : (Fin 3 → E) →L[ℝ] ℝ) (C S H : (Fin 3 → E) →L[ℝ] E)
      (hb : DifferentiableAt ℝ B (C z)) (hs : S z ≠ 0) :
      fderiv ℝ (fun x => A x + threePointTest B C S H x) z v =
        A v + flatnessRadial ‖S z‖ * fderiv ℝ B (C z) (C v) +
          (B (C z) * (1 - 3 * Real.sqrt ‖S z‖ / 16) - 2 * ‖H z‖ ^ 2 / ‖S z‖ ^ 3) *
            (inner ℝ (S z) (S v) / ‖S z‖) +
          2 * inner ℝ (H z) (H v) / ‖S z‖ ^ 2 := by
    have hn := hasFDerivAt_norm_clm S z hs
    have hr := (hasDerivAt_flatnessRadial (norm_pos_iff.2 hs)).comp_hasFDerivAt z hn
    have hc := hb.hasFDerivAt.comp z C.hasFDerivAt
    have hq := hasFDerivAt_quadratic_div_square H.hasFDerivAt hn (norm_ne_zero_iff.2 hs)
    have ht : DifferentiableAt ℝ (threePointTest B C S H) z := by
      unfold threePointTest
      exact ((hc.mul hr).add hq).differentiableAt
    rw [fderiv_fun_add A.differentiableAt ht, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.fderiv, fderiv_threePointTest_apply (B := B) C S H z v hb hs]
    simp only [add_assoc]
  unfold test radialSlope
  exact aux (affineMap P) midpointMap separationMap mismatchMap hB hz
  )

variable [FiniteDimensional ℝ E]

/-- The localizer gradient, represented as a vector. -/
def localizerGradient (B : E → ℝ) (z : Fin 3 → E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ B (midpointMap z))

/-- Average of the first two velocities in the prescribed direction. -/
def centerVelocity (B : E → ℝ) (P : E) (z : Fin 3 → E) : E :=
  P + (flatnessRadial ‖separationMap z‖ / 2) • localizerGradient B z -
    (‖separationMap z‖ ^ 2)⁻¹ • mismatchMap z

/-- The velocities prescribed by the sum rule. -/
def explicitDirection (B : E → ℝ) (P : E) (z : Fin 3 → E) : Fin 3 → E :=
  ![centerVelocity B P z + (radialSlope B z / ‖separationMap z‖) • separationMap z,
    centerVelocity B P z - (radialSlope B z / ‖separationMap z‖) • separationMap z,
    P - (‖separationMap z‖ ^ 2)⁻¹ • mismatchMap z]

lemma partial_test_eq_inner {B : E → ℝ} (P : E) (z : Fin 3 → E)
    (hB : DifferentiableAt ℝ B (midpointMap z)) (hz : separationMap z ≠ 0)
    (j : Fin 3) :
    fderiv ℝ (fun y => test B P (Function.update z j y)) (z j) =
      innerSL ℝ ((if j = 2 then (-2 : ℝ) else 1) • explicitDirection B P z j) := by
  have ht : DifferentiableAt ℝ (test B P) z := by
    have h1 := (hasFDerivAt_norm_clm separationMap z hz)
    have h2 := ((hasDerivAt_flatnessRadial (norm_pos_iff.2 hz)).comp_hasFDerivAt z h1)
    exact (affineMap P).differentiableAt.add
      (((hB.hasFDerivAt.comp z (midpointMap (E := E)).hasFDerivAt).mul h2).add
        (hasFDerivAt_quadratic_div_square (mismatchMap (E := E)).hasFDerivAt h1
          (norm_ne_zero_iff.2 hz))).differentiableAt
  rw [fderiv_update_eq_comp ht j]
  ext u
  rw [ContinuousLinearMap.comp_apply, fderiv_test_apply P z _ hB hz]
  simp only [innerSL_apply_apply, real_inner_smul_left]
  have hg : inner ℝ (localizerGradient B z) u = fderiv ℝ B (midpointMap z) u :=
    InnerProductSpace.toDual_symm_apply
  fin_cases j <;>
    simp [coordinateInclusion, midpointMap, separationMap, mismatchMap, coordinateMap,
      affineMap, explicitDirection, centerVelocity, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, map_smul, hg, div_eq_mul_inv] <;> ring

lemma prescribedDirection_eq {B : E → ℝ} (P : E) (z : Fin 3 → E)
    (hB : DifferentiableAt ℝ B (midpointMap z)) (hz : separationMap z ≠ 0) :
    (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) •
      (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun y => test B P (Function.update z j y)) (z j))) =
      explicitDirection B P z := by
  funext j
  rw [partial_test_eq_inner P z hB hz j]
  have hr (x : E) : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ x) = x :=
    (InnerProductSpace.toDual ℝ E).symm_apply_apply x
  rw [hr, smul_smul]
  split_ifs <;> norm_num

lemma midpoint_explicitDirection (B : E → ℝ) (P : E) (z : Fin 3 → E) :
    midpointMap (explicitDirection B P z) = centerVelocity B P z := by
  simp only [midpointMap_apply, explicitDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  module

lemma separation_explicitDirection (B : E → ℝ) (P : E) (z : Fin 3 → E) :
    separationMap (explicitDirection B P z) =
      (2 * radialSlope B z) • (‖separationMap z‖⁻¹ • separationMap z) := by
  simp only [separationMap_apply, explicitDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_eq_mul_inv]
  module

lemma mismatch_explicitDirection (B : E → ℝ) (P : E) (z : Fin 3 → E) :
    mismatchMap (explicitDirection B P z) =
      -(flatnessRadial ‖separationMap z‖ / 2) • localizerGradient B z := by
  change explicitDirection B P z 2 - midpointMap (explicitDirection B P z) = _
  rw [midpoint_explicitDirection]
  simp [explicitDirection, centerVelocity]

omit [FiniteDimensional ℝ E] in
lemma radialSlope_eq (B : E → ℝ) (z : Fin 3 → E) :
    radialSlope B z = slope B (midpointMap z) (mismatchMap z) ‖separationMap z‖ := rfl

lemma centerVelocity_eq (B : E → ℝ) (P : E) (z : Fin 3 → E) :
    centerVelocity B P z =
      cVel B P (midpointMap z) (mismatchMap z) ‖separationMap z‖ := by
  simp only [centerVelocity, cVel, flatR, flatnessRadial, localizerGradient, grad,
    one_div]

end Submission.Obl.iharm_three_point_second_variation
