-- Adapted from this LOT tree, o070/x0171 at deb4397, HarmonicPenalty.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, HarmonicPenalty.lean.
-- Adapted from this LOT tree, o060/x0156 at ee79f44, HarmonicPenalty.lean.
-- Adapted from this LOT tree, o060/x0157 at 4cedf9a, HarmonicPenalty.lean.
import Mathlib

/-! A proper harmonic penalty with a uniformly bounded gradient and Hessian. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V]

def height (x : V) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)


theorem height_pos (x : V) : 0 < height x := by unfold height; positivity

theorem height_sq (x : V) : height x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_height (x : V) : 1 ≤ height x := by
  nlinarith [height_sq x, height_pos x, sq_nonneg ‖x‖]

theorem norm_le_height (x : V) : ‖x‖ ≤ height x := by
  nlinarith [height_sq x, height_pos x, norm_nonneg x]

variable [InnerProductSpace ℝ V]

def force (x : V) : V := (height x)⁻¹ • x

theorem smooth_height {n : WithTop ℕ∞} : ContDiff ℝ n (height (V := V)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

theorem norm_force (x : V) : ‖force x‖ ≤ 1 := by
  rw [force, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (height_pos x).le),
    ← div_eq_inv_mul, div_le_one (height_pos _)]
  exact norm_le_height x

theorem force_eq_zero {x : V} : force x = 0 ↔ x = 0 := by
  simp [force, (height_pos x).ne']

theorem height_derivative (x : V) :
    HasFDerivAt height (innerSL ℝ (force x)) x := by
  have h := (HasFDerivAt.const_add 1 (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt
    (by dsimp; positivity)
  have he : innerSL ℝ (force x) = (1 / (2 * height x)) • (2 • innerSL ℝ x) := by
    ext y
    simp [force, innerSL_apply_apply]
    ring
  rw [he]
  exact h

theorem force_derivative (x : V) :
    HasFDerivAt force
      ((height x)⁻¹ • (ContinuousLinearMap.id ℝ V -
        (innerSL ℝ (force x)).smulRight (force x))) x := by
  have h := ((hasDerivAt_inv (height_pos x).ne').comp_hasFDerivAt x
    (height_derivative x)).smul (hasFDerivAt_id x)
  let a := (height x)⁻¹
  have he : a • (ContinuousLinearMap.id ℝ V - (innerSL ℝ (force x)).smulRight (force x)) =
      a • ContinuousLinearMap.id ℝ V + ((-((height x) ^ 2)⁻¹) •
        innerSL ℝ (force x)).smulRight x := by
    ext y
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_sub]
    change a • y - a • (⟪force x, y⟫ • (a • x)) =
      a • y + (-((height x)^2)⁻¹ * ⟪force x, y⟫) • x
    simp only [a, smul_smul]
    module
  rw [show (height x)⁻¹ = a from rfl, he]
  exact h

theorem force_derivative_zero :
    fderiv ℝ (force : V → V) 0 = ContinuousLinearMap.id ℝ V := by
  rw [(force_derivative (0 : V)).fderiv]
  simp [force, height]

theorem norm_force_derivative (x : V) : ‖fderiv ℝ force x‖ ≤ 2 := by
  rw [(force_derivative x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have h₁ : |⟪force x,v⟫| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_force x) (norm_nonneg v))
  have h₂ : ‖⟪force x,v⟫ • force x‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (by simpa using mul_le_mul_of_nonneg_left (norm_force x) (abs_nonneg ⟪force x,v⟫) :
      |⟪force x,v⟫| * ‖force x‖ ≤ |⟪force x,v⟫|).trans h₁
  have h₃ : (height x)⁻¹ ≤ 1 := (inv_le_one₀ (height_pos x)).mpr (one_le_height x)
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    norm_smul_of_nonneg (inv_nonneg.mpr (height_pos x).le)]
  calc
    _ ≤ 1 * ‖v - ⟪force x,v⟫ • force x‖ := by gcongr
    _ ≤ 2 * ‖v‖ := by linarith [norm_sub_le v (⟪force x,v⟫ • force x)]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty
