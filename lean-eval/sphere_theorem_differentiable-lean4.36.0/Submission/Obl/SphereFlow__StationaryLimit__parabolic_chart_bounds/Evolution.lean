import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Directional

/-! Differentiating the conformal scalar equation in a smooth local frame. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fieldD_exp_neg_two (X : V → V) {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) :
    fieldD X (fun y => Real.exp (-2 * f y)) x =
      -2 * Real.exp (-2 * f x) * fieldD X f x := by
  have he : HasDerivAt (fun r : ℝ => Real.exp (-2 * r))
      (Real.exp (-2 * f x) * (-2)) (f x) := by
    convert! (((hasDerivAt_id (f x)).const_mul (-2)).exp) using 1 <;> simp
  rw [fieldD_comp X hf he]
  ring

/-- The derivative of the scalar right-hand side. -/
theorem fieldD_conformal_rhs {Ω : Set V} (hΩ : IsOpen Ω)
    (W : V → V) {X Y Z : V → V} {f K : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hK : ContDiffOn ℝ ∞ K Ω) {x : V} (hx : x ∈ Ω) (k : ℝ) :
    fieldD W (fun y => k + Real.exp (-2 * f y) * (frameL X Y Z f y - K y)) x =
      Real.exp (-2 * f x) * (fieldD W (frameL X Y Z f) x - fieldD W K x) -
        2 * Real.exp (-2 * f x) * fieldD W f x * (frameL X Y Z f x - K x) := by
  have hf' := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hK' := (hK.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hL' := ((contDiffOn_frameL hΩ hX hY hZ hf).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hA : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * f y)) Ω :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf)
  have hA' := (hA.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  rw [fieldD_add W (differentiableAt_const k) (hA'.fun_mul (hL'.fun_sub hK')),
    fieldD_const, zero_add, fieldD_mul W hA' (hL'.fun_sub hK'),
    fieldD_sub W hL' hK', fieldD_exp_neg_two W hf']
  ring

/-- Evolution of the squared frame gradient. The two commutators on the
right are spatial operators of order at most two, as expressed by
`fieldD_comm_square`. No bounds are presumed by this identity. -/
theorem frame_gradient_evolution {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f K : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hK : ContDiffOn ℝ ∞ K Ω) {x : V} (hx : x ∈ Ω) (k : ℝ)
    (hflow : fieldD T f =ᶠ[𝓝 x]
      fun y => k + Real.exp (-2 * f y) * (frameL X Y Z f y - K y))
    (hTX : fieldD T (fieldD X f) x = fieldD X (fieldD T f) x)
    (hTY : fieldD T (fieldD Y f) x = fieldD Y (fieldD T f) x) :
    fieldD T (fun y => (fieldD X f y) ^ 2 + (fieldD Y f y) ^ 2) x -
      Real.exp (-2 * f x) * frameL X Y Z
        (fun y => (fieldD X f y) ^ 2 + (fieldD Y f y) ^ 2) x =
      2 * Real.exp (-2 * f x) *
        (fieldD X f x * (fieldD X (frameL X Y Z f) x - frameL X Y Z (fieldD X f) x) +
         fieldD Y f x * (fieldD Y (frameL X Y Z f) x - frameL X Y Z (fieldD Y f) x)) -
      4 * Real.exp (-2 * f x) * ((fieldD X f x) ^ 2 + (fieldD Y f x) ^ 2) *
        (frameL X Y Z f x - K x) -
      2 * Real.exp (-2 * f x) *
        (fieldD X f x * fieldD X K x + fieldD Y f x * fieldD Y K x) -
      2 * Real.exp (-2 * f x) *
        ((fieldD X (fieldD X f) x) ^ 2 + (fieldD Y (fieldD X f) x) ^ 2 +
         (fieldD X (fieldD Y f) x) ^ 2 + (fieldD Y (fieldD Y f) x) ^ 2) := by
  have hpX := contDiffOn_fieldD hΩ hX hf
  have hpY := contDiffOn_fieldD hΩ hY hf
  have hpX' := (hpX.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hpY' := (hpY.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hXeq : fieldD X (fieldD T f) x =
      Real.exp (-2 * f x) * (fieldD X (frameL X Y Z f) x - fieldD X K x) -
        2 * Real.exp (-2 * f x) * fieldD X f x * (frameL X Y Z f x - K x) := by
    rw [fieldD_congr hflow]
    exact fieldD_conformal_rhs hΩ X hX hY hZ hf hK hx k
  have hYeq : fieldD Y (fieldD T f) x =
      Real.exp (-2 * f x) * (fieldD Y (frameL X Y Z f) x - fieldD Y K x) -
        2 * Real.exp (-2 * f x) * fieldD Y f x * (frameL X Y Z f x - K x) := by
    rw [fieldD_congr hflow]
    exact fieldD_conformal_rhs hΩ Y hX hY hZ hf hK hx k
  have hqX : ContDiffOn ℝ ∞ (fun y => (fieldD X f y) ^ 2) Ω := by
    simpa only [Pi.pow_apply] using hpX.pow 2
  have hqY : ContDiffOn ℝ ∞ (fun y => (fieldD Y f y) ^ 2) Ω := by
    simpa only [Pi.pow_apply] using hpY.pow 2
  rw [fieldD_add T
      ((hqX.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      ((hqY.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
    fieldD_sq T hpX', fieldD_sq T hpY',
    frameL_add hΩ hX hY hqX hqY hx,
    frameL_sq hΩ hX hY hpX hx, frameL_sq hΩ hX hY hpY hx,
    hTX, hTY, hXeq, hYeq]
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
