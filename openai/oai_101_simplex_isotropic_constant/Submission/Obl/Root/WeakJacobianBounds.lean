import Submission.Obl.Root.WeakHessian
import Submission.Obl.Root.JacobianLipschitz

open MeasureTheory Set Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma derivative_quadratic_lower_of_strongly_monotone {F : E → E} {c : ℝ}
    (hmono : ∀ x y, c*‖x-y‖^2 ≤ inner ℝ (F x-F y) (x-y))
    {x : E} {D : E →L[ℝ] E} (hD : HasFDerivAt F D x) (v : E) :
    c*‖v‖^2 ≤ inner ℝ (D v) v := by
  have hm : ∀ x y, 0 ≤ inner ℝ ((F x-c•x)-(F y-c•y)) (x-y) := by
    intro x y
    have he : (F x-c•x)-(F y-c•y) = F x-F y-c•(x-y) := by module
    rw [he,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hmono x y)
  have hh := WeakHessian.derivative_quadratic_nonneg_of_monotone hm
    (hD.sub ((hasFDerivAt_id x).const_smul c)) v
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,sub_nonneg] using hh

variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma coordinateJacobian_isHermitian {φ : X → ℝ} (hφ : Differentiable ℝ φ)
    {x : X} (hx : DifferentiableAt ℝ (gradient φ) x) :
    (coordinateJacobian (gradient φ) x).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymmetric.mpr
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (coordinateJacobian (gradient φ) x)).IsSymmetric
  rw [← fderiv_eq_coordinateJacobian]
  exact WeakHessian.derivative_gradient_symmetric hφ hx.hasFDerivAt

lemma scalar_le_coordinateJacobian {φ : X → ℝ} (hφ : Differentiable ℝ φ)
    {c : ℝ} (hmono : ∀ x y, c*‖x-y‖^2 ≤ inner ℝ (gradient φ x-gradient φ y) (x-y))
    {x : X} (hx : DifferentiableAt ℝ (gradient φ) x) :
    c • (1 : Mat) ≤ coordinateJacobian (gradient φ) x := by
  apply Matrix.le_iff.mpr
  apply Matrix.isPositive_toEuclideanLin_iff.mp
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (coordinateJacobian (gradient φ) x-c•1)).IsPositive
  rw [map_sub,map_smul,map_one,← fderiv_eq_coordinateJacobian]
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro v w
    have hs := WeakHessian.derivative_gradient_symmetric hφ hx.hasFDerivAt v w
    change inner ℝ (fderiv ℝ (gradient φ) x v) w = inner ℝ v (fderiv ℝ (gradient φ) x w) at hs
    change inner ℝ (fderiv ℝ (gradient φ) x v-c•v) w =
      inner ℝ v (fderiv ℝ (gradient φ) x w-c•w)
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,inner_smul_right] using congrArg (fun a => a-c*inner ℝ v w) hs
  · intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (derivative_quadratic_lower_of_strongly_monotone hmono hx.hasFDerivAt v)

lemma coordinateJacobian_le_scalar {φ : X → ℝ} (hφ : Differentiable ℝ φ)
    {K : NNReal} (hLip : LipschitzWith K (gradient φ))
    {x : X} (hx : DifferentiableAt ℝ (gradient φ) x) :
    coordinateJacobian (gradient φ) x ≤ (K:ℝ) • (1 : Mat) := by
  apply Matrix.le_iff.mpr
  apply Matrix.isPositive_toEuclideanLin_iff.mp
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) ((K:ℝ)•1-coordinateJacobian (gradient φ) x)).IsPositive
  rw [map_sub,map_smul,map_one,← fderiv_eq_coordinateJacobian]
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro v w
    have hs := WeakHessian.derivative_gradient_symmetric hφ hx.hasFDerivAt v w
    change inner ℝ (fderiv ℝ (gradient φ) x v) w = inner ℝ v (fderiv ℝ (gradient φ) x w) at hs
    change inner ℝ ((K:ℝ)•v-fderiv ℝ (gradient φ) x v) w =
      inner ℝ v ((K:ℝ)•w-fderiv ℝ (gradient φ) x w)
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,inner_smul_right] using congrArg (fun a => (K:ℝ)*inner ℝ v w-a) hs
  · intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    apply sub_nonneg.mpr
    have hn := (fderiv ℝ (gradient φ) x).le_opNorm v
    have hb := hx.hasFDerivAt.le_of_lipschitz hLip
    calc
      inner ℝ (fderiv ℝ (gradient φ) x v) v ≤ ‖fderiv ℝ (gradient φ) x v‖*‖v‖ := real_inner_le_norm _ _
      _ ≤ (K:ℝ)*‖v‖^2 := by nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg v),
        mul_le_mul_of_nonneg_right hn (norm_nonneg v)]

lemma measurable_coordinateJacobian_entry (F : X → X) (i j : Fin m) :
    Measurable (fun x => coordinateJacobian F x i j) := by
  have hc : Continuous (fun A : X →L[ℝ] X => (A (PiLp.single 2 j 1)) i) := by fun_prop
  exact hc.measurable.comp (measurable_fderiv ℝ F)

set_option synthInstance.maxHeartbeats 200000 in
lemma stronglyMeasurable_coordinateJacobian (F : X → X) :
    StronglyMeasurable (coordinateJacobian F) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hc : Continuous (e.symm : (X →L[ℝ] X) → Mat) :=
    e.symm.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous
  have hh := hc.comp_stronglyMeasurable (measurable_fderiv ℝ F).stronglyMeasurable
  convert! hh using 1

end Submission.Obl.Root
