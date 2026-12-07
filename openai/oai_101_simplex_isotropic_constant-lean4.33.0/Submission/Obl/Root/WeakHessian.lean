import Submission.Obl.Root.FenchelBasic

/-! Symmetry and positivity at individual differentiability points of a convex
gradient, without a C2 hypothesis. -/

open Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Firm nonexpansiveness passes to every pointwise derivative. -/
theorem derivative_firm {F : E → E}
    (hfirm : ∀ x y, ‖F x-F y‖^2 ≤ inner ℝ (F x-F y) (x-y))
    {x : E} {D : E →L[ℝ] E} (hD : HasFDerivAt F D x) (v : E) :
    ‖D v‖^2 ≤ inner ℝ (D v) v := by
  have hp : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hD' : HasFDerivAt F D (x+(0:ℝ)•v) := by simpa using hD
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (F (x+t•v)-F x))
      (𝓝[>] (0:ℝ)) (𝓝 (D v)) := by
    simpa only [Function.comp_apply,zero_add,zero_smul,add_zero] using
      (hD'.comp_hasDerivAt 0 hp).tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto (hlim.norm.pow 2) (hlim.inner tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  have hh := hfirm (x+t•v) x
  rw [add_sub_cancel_left,inner_smul_right] at hh
  calc
    ‖t⁻¹ • (F (x+t•v)-F x)‖^2 = t⁻¹^2 * ‖F (x+t•v)-F x‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    _ ≤ t⁻¹^2 * (t*inner ℝ (F (x+t•v)-F x) v) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = inner ℝ (t⁻¹ • (F (x+t•v)-F x)) v := by
      rw [real_inner_smul_left]
      field_simp

/-- The inverse of a symmetric firmly nonexpansive linear isomorphism minus
the identity is positive. -/
theorem inverse_sub_id_positive (D : E ≃L[ℝ] E)
    (hs : (D : E →L[ℝ] E).IsSymmetric)
    (hf : ∀ v, ‖D v‖^2 ≤ inner ℝ (D v) v) :
    ((D.symm : E →L[ℝ] E)-ContinuousLinearMap.id ℝ E).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro v w
    have hh := hs (D.symm v) (D.symm w)
    change inner ℝ (D (D.symm v)) (D.symm w) = inner ℝ (D.symm v) (D (D.symm w)) at hh
    simp only [D.apply_symm_apply] at hh
    change inner ℝ (D.symm v-v) w = inner ℝ v (D.symm w-w)
    rw [inner_sub_left,inner_sub_right,hh]
  · intro v
    have hh := hf (D.symm v)
    simp only [D.apply_symm_apply] at hh
    simp only [sub_apply,ContinuousLinearMap.id_apply,inner_sub_left,real_inner_self_eq_norm_sq]
    rw [real_inner_comm] at hh
    exact sub_nonneg.mpr hh

theorem derivative_gradient_symmetric {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    {x : E} {D : E →L[ℝ] E} (hD : HasFDerivAt (gradient φ) D x) : D.IsSymmetric := by
  have hfirst (y) : HasFDerivAt φ (innerSL ℝ (gradient φ y)) y :=
    (hφ y).hasGradientAt.hasFDerivAt
  have hsecond : HasFDerivAt (fun y => innerSL ℝ (gradient φ y)) ((innerSL ℝ).comp D) x :=
    (innerSL ℝ).hasFDerivAt.comp x hD
  intro v w
  have hh := second_derivative_symmetric hfirst hsecond v w
  change inner ℝ (D v) w = inner ℝ (D w) v at hh
  exact hh.trans (real_inner_comm v (D w))

theorem derivative_quadratic_nonneg_of_monotone {F : E → E}
    (hmono : ∀ x y, 0 ≤ inner ℝ (F x-F y) (x-y))
    {x : E} {D : E →L[ℝ] E} (hD : HasFDerivAt F D x) (v : E) :
    0 ≤ inner ℝ (D v) v := by
  have hm : Monotone (fun t : ℝ => inner ℝ (F (x+t•v)) v) := by
    intro s t hst
    rcases lt_or_eq_of_le hst with hst|rfl
    · have hh := hmono (x+t•v) (x+s•v)
      have he : (x+t•v)-(x+s•v) = (t-s)•v := by module
      rw [he, inner_smul_right, inner_sub_left] at hh
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hst)).mp hh)
    · exact le_rfl
  have hp : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hD' : HasFDerivAt F D (x+(0:ℝ)•v) := by simpa using hD
  have hh := (hD'.comp_hasDerivAt 0 hp).inner ℝ (hasDerivAt_const (0:ℝ) v)
  have hd : HasDerivAt (fun t : ℝ => inner ℝ (F (x+t•v)) v) (inner ℝ (D v) v) 0 := by
    simpa only [Function.comp_def, inner_zero_right, zero_add] using hh
  exact hd.nonneg_of_monotone hm

/-- A pointwise derivative of a differentiable convex gradient is positive. -/
theorem derivative_gradient_positive {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hc : ConvexOn ℝ univ φ) {x : E} {D : E →L[ℝ] E}
    (hD : HasFDerivAt (gradient φ) D x) : D.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff D).mpr
  refine ⟨derivative_gradient_symmetric hφ hD, ?_⟩
  apply derivative_quadratic_nonneg_of_monotone _ hD
  intro y z
  have h1 := convex_gradient_tangent hc (hφ y) z
  have h2 := convex_gradient_tangent hc (hφ z) y
  have he : z-y = -(y-z) := by abel
  rw [he,inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

end Submission.Obl.Root.WeakHessian
