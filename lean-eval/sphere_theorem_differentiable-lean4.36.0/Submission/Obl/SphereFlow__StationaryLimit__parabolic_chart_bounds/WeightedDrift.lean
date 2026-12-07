import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Weighted
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.BernsteinAlgebra

/-! Weighted gradient identities retaining the drift needed for localization. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The weighted evolution identity away from a critical point. Its last
term records the drift that must be controlled when using a spatial cutoff. -/
theorem weighted_evolution_with_drift {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f q : V → ℝ} {φ φ' : ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hφf : ContDiffOn ℝ ∞ (fun y => φ (f y)) Ω)
    (hφ : ∀ y ∈ Ω, HasDerivAt φ (φ' (f y)) (f y))
    {x : V} (hx : x ∈ Ω) {φ'' : ℝ} (hφ' : HasDerivAt φ' φ'' (f x)) (a : ℝ) :
    φ (f x) * (fieldD T (fun y => φ (f y) * q y) x -
      a * frameL X Y Z (fun y => φ (f y) * q y) x) =
      φ (f x) ^ 2 * (fieldD T q x - a * frameL X Y Z q x) +
      φ (f x) * φ' (f x) * q x * (fieldD T f x - a * frameL X Y Z f x) +
      a * (2 * φ' (f x) ^ 2 - φ (f x) * φ'') * q x * frameG X Y f f x -
      2 * a * φ' (f x) * frameG X Y f (fun y => φ (f y) * q y) x := by
  have hf' := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hq' := (hq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hφf' := (hφf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  rw [fieldD_mul T hφf' hq', fieldD_comp T hf' (hφ x hx),
    frameL_mul hΩ hX hY hφf hq hx, frameL_comp hΩ hX hY hf hφ hx hφ']
  simp only [frameG, fieldD_mul X hφf' hq', fieldD_mul Y hφf' hq',
    fieldD_comp X hf' (hφ x hx), fieldD_comp Y hf' (hφ x hx)]
  ring

theorem conformal_weighted_evolution_with_drift {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f q : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (A : ℝ) (hgap : ∀ y ∈ Ω, f y < A) {x : V} (hx : x ∈ Ω) (k K : ℝ)
    (hflow : fieldD T f x = k + Real.exp (-2 * f x) * (frameL X Y Z f x - K)) :
    bernsteinWeight A (f x) *
        (fieldD T (fun y => bernsteinWeight A (f y) * q y) x -
          Real.exp (-2 * f x) * frameL X Y Z (fun y => bernsteinWeight A (f y) * q y) x) =
      bernsteinWeight A (f x) ^ 2 *
          (fieldD T q x - Real.exp (-2 * f x) * frameL X Y Z q x) +
      bernsteinWeight A (f x) ^ 2 * bernsteinLogDeriv A (f x) * q x *
          (k - Real.exp (-2 * f x) * K) +
      Real.exp (-2 * f x) * bernsteinWeight A (f x) ^ 2 *
          (4 - 4 * (A - f x)⁻¹) * q x * frameG X Y f f x -
      2 * Real.exp (-2 * f x) * bernsteinWeight A (f x) * bernsteinLogDeriv A (f x) *
        frameG X Y f (fun y => bernsteinWeight A (f y) * q y) x := by
  have h := weighted_evolution_with_drift (Z := Z) hΩ T hX hY hf hq
    (contDiffOn_bernsteinWeight_comp hf hgap)
    (fun y hy => hasDerivAt_bernsteinWeight (hgap y hy).ne) hx
    (hasDerivAt_bernsteinWeight_deriv (hgap x hx).ne) (Real.exp (-2 * f x))
  rw [h, hflow]
  unfold bernsteinLogDeriv
  ring

/-- Antisymmetry of the two mixed frame derivatives cancels in the gradient
pairing with the weighted gradient square. No commuting frame is required. -/
theorem weighted_gradient_residual {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y : V → V} {f : V → ℝ} {φ : ℝ → ℝ} {l : ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x : V} (hx : x ∈ Ω)
    (hφ : HasDerivAt φ (φ (f x) * l) (f x)) :
    let p := fieldD X f x
    let q := fieldD Y f x
    let h00 := fieldD X (fieldD X f) x
    let h01 := (fieldD X (fieldD Y f) x + fieldD Y (fieldD X f) x) / 2
    let h11 := fieldD Y (fieldD Y f) x
    frameG X Y f (fun y => φ (f y) * ((fieldD X f y) ^ 2 + (fieldD Y f y) ^ 2)) x =
      2 * φ (f x) *
        (p * (h00 * p + h01 * q + (l / 2) * (p ^ 2 + q ^ 2) * p) +
          q * (h01 * p + h11 * q + (l / 2) * (p ^ 2 + q ^ 2) * q)) := by
  have hf' := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hφf' : DifferentiableAt ℝ (fun y => φ (f y)) x :=
    (hφ.comp_hasFDerivAt x hf'.hasFDerivAt).differentiableAt
  have hp := ((contDiffOn_fieldD hΩ hX hf).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hq := ((contDiffOn_fieldD hΩ hY hf).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hp2 : DifferentiableAt ℝ (fun y => fieldD X f y ^ 2) x := hp.pow 2
  have hq2 : DifferentiableAt ℝ (fun y => fieldD Y f y ^ 2) x := hq.pow 2
  have hpq : DifferentiableAt ℝ (fun y => (fieldD X f y) ^ 2 + (fieldD Y f y) ^ 2) x :=
    (hp.pow 2).fun_add (hq.pow 2)
  dsimp only
  simp only [frameG, fieldD_mul X hφf' hpq, fieldD_mul Y hφf' hpq,
    fieldD_comp X hf' hφ, fieldD_comp Y hf' hφ,
    fieldD_add X hp2 hq2, fieldD_add Y hp2 hq2,
    fieldD_sq X hp, fieldD_sq X hq, fieldD_sq Y hp, fieldD_sq Y hq]
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
