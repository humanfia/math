import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Directional
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Weight

/-! Weighted evolution at a critical point of the Bernstein quantity. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The critical-point relation eliminates the mixed gradient term. The
identity is multiplied by `φ(f(x))`, so it does not require division. -/
theorem weighted_evolution_at_critical {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f q : V → ℝ} {φ φ' : ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hφf : ContDiffOn ℝ ∞ (fun y => φ (f y)) Ω)
    (hφ : ∀ y ∈ Ω, HasDerivAt φ (φ' (f y)) (f y))
    {x : V} (hx : x ∈ Ω) {φ'' : ℝ} (hφ' : HasDerivAt φ' φ'' (f x))
    (hcritX : fieldD X (fun y => φ (f y) * q y) x = 0)
    (hcritY : fieldD Y (fun y => φ (f y) * q y) x = 0) (a : ℝ) :
    φ (f x) * (fieldD T (fun y => φ (f y) * q y) x -
      a * frameL X Y Z (fun y => φ (f y) * q y) x) =
      φ (f x) ^ 2 * (fieldD T q x - a * frameL X Y Z q x) +
      φ (f x) * φ' (f x) * q x * (fieldD T f x - a * frameL X Y Z f x) +
      a * (2 * φ' (f x) ^ 2 - φ (f x) * φ'') * q x * frameG X Y f f x := by
  have hf' := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hq' := (hq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hφf' := (hφf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  rw [fieldD_mul X hφf' hq', fieldD_comp X hf' (hφ x hx)] at hcritX
  rw [fieldD_mul Y hφf' hq', fieldD_comp Y hf' (hφ x hx)] at hcritY
  rw [fieldD_mul T hφf' hq', fieldD_comp T hf' (hφ x hx),
    frameL_mul hΩ hX hY hφf hq hx, frameL_comp hΩ hX hY hf hφ hx hφ']
  simp only [frameG, fieldD_comp X hf' (hφ x hx), fieldD_comp Y hf' (hφ x hx)]
  linear_combination (-2 * a * φ' (f x) * fieldD X f x) * hcritX +
    (-2 * a * φ' (f x) * fieldD Y f x) * hcritY

/-- The Bernstein weight is smooth after composition on a region where the
positive gap is bounded away from zero pointwise. -/
theorem contDiffOn_bernsteinWeight_comp {Ω : Set V} {f : V → ℝ} {A : ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hgap : ∀ y ∈ Ω, f y < A) :
    ContDiffOn ℝ ∞ (fun y => bernsteinWeight A (f y)) Ω := by
  unfold bernsteinWeight
  exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf)).div
    (contDiffOn_const.sub hf) (fun y hy => (sub_pos.mpr (hgap y hy)).ne')

/-- The coefficient of the gradient square for the conformal flow is exactly
`4-4/(A-f)`. This is the term used by the two-dimensional Hessian inequality. -/
theorem conformal_weighted_evolution_at_critical {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f q : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (A : ℝ) (hgap : ∀ y ∈ Ω, f y < A) {x : V} (hx : x ∈ Ω) (k K : ℝ)
    (hflow : fieldD T f x = k + Real.exp (-2 * f x) * (frameL X Y Z f x - K))
    (hcritX : fieldD X (fun y => bernsteinWeight A (f y) * q y) x = 0)
    (hcritY : fieldD Y (fun y => bernsteinWeight A (f y) * q y) x = 0) :
    bernsteinWeight A (f x) *
        (fieldD T (fun y => bernsteinWeight A (f y) * q y) x -
          Real.exp (-2 * f x) * frameL X Y Z (fun y => bernsteinWeight A (f y) * q y) x) =
      bernsteinWeight A (f x) ^ 2 *
          (fieldD T q x - Real.exp (-2 * f x) * frameL X Y Z q x) +
      bernsteinWeight A (f x) ^ 2 * bernsteinLogDeriv A (f x) * q x *
          (k - Real.exp (-2 * f x) * K) +
      Real.exp (-2 * f x) * bernsteinWeight A (f x) ^ 2 *
          (4 - 4 * (A - f x)⁻¹) * q x * frameG X Y f f x := by
  have h := weighted_evolution_at_critical (Z := Z) hΩ T hX hY hf hq
    (contDiffOn_bernsteinWeight_comp hf hgap)
    (fun y hy => hasDerivAt_bernsteinWeight (hgap y hy).ne) hx
    (hasDerivAt_bernsteinWeight_deriv (hgap x hx).ne) hcritX hcritY (Real.exp (-2 * f x))
  rw [h, hflow]
  unfold bernsteinLogDeriv
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
