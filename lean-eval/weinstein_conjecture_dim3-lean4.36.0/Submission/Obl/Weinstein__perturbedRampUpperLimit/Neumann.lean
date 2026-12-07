import Mathlib

/-! # The scalar Neumann problem for a single nonzero spatial frequency -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Neumann

open Real
open scoped ContDiff Interval

/-- The solution of the inhomogeneous first order equation with zero initial value. -/
private def primitive (a k : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  exp (k * t) * ∫ s in a..t, exp (-(k * s)) * f s

private theorem primitive_deriv (a k : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive a k f) (k * primitive a k f t + f t) t := by
  have hg : Continuous (fun s => exp (-(k*s)) * f s) := by fun_prop
  have h₁ := ((hasDerivAt_id t).const_mul k).exp
  have h₂ := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable a t) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  apply (h₁.mul h₂).congr_deriv
  simp only [primitive, id_eq, mul_one]
  rw [← mul_assoc (exp (k*t)), ← Real.exp_add]
  simp
  ring

private theorem primitive_smooth (a k : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive a k f) := by
  have hg : ContDiff ℝ ∞ (fun s => exp (-(k*s)) * f s) := by fun_prop
  have hd (t : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hg.continuous.intervalIntegrable a t) hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuous.continuousAt
  have hI : ContDiff ℝ ∞ (fun t => ∫ s in a..t, exp (-(k*s)) * f s) :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by
      rw [funext fun t => (hd t).deriv]
      exact hg⟩
  unfold primitive
  fun_prop

/-- Solve χ″ − k²χ = f with derivative zero at both ends of a finite interval. -/
theorem solve {a b k : ℝ} (hab : a < b) (hk : k ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ χ z : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ z ∧ z a = 0 ∧ z b = 0 ∧
      (∀ t, HasDerivAt χ (z t) t) ∧ ∀ t, HasDerivAt z (k^2 * χ t + f t) t := by
  let y := primitive a k f
  let u := primitive a (-k) y
  have hy := primitive_smooth a k hf
  have hu := primitive_smooth a (-k) hy
  let v (t : ℝ) := -k * u t + y t
  have hv : ContDiff ℝ ∞ v := (hu.const_smul (-k)).add hy
  have du (t : ℝ) : HasDerivAt u (v t) t := primitive_deriv a (-k) hy.continuous t
  have dv (t : ℝ) : HasDerivAt v (k^2 * u t + f t) t := by
    apply (((du t).const_mul (-k)).add (primitive_deriv a k hf.continuous t)).congr_deriv
    dsimp only [v,y]
    ring
  let C := v b / (k * sinh (k*(b-a)))
  have hden : k * sinh (k*(b-a)) ≠ 0 := mul_ne_zero hk
    (Real.sinh_ne_zero.mpr (mul_ne_zero hk (sub_ne_zero.mpr hab.ne')) )
  let χ (t : ℝ) := u t - C * cosh (k*(t-a))
  let z (t : ℝ) := v t - C * (k * sinh (k*(t-a)))
  have darg (t : ℝ) : HasDerivAt (fun s => k*(s-a)) k t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).sub_const a).const_mul k
  refine ⟨χ,z,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [χ]; fun_prop
  · dsimp only [z]; fun_prop
  · simp [z,v,u,y,primitive]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ (v b) hden).symm
  · intro t
    apply ((du t).sub (((darg t).cosh).const_mul C)).congr_deriv
    dsimp only [z]
    ring
  · intro t
    apply ((dv t).sub ((((darg t).sinh).const_mul k).const_mul C)).congr_deriv
    dsimp only [χ]
    ring

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Neumann
