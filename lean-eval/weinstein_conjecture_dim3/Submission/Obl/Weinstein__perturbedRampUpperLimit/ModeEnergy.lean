import Submission.Obl.Weinstein__perturbedRampUpperLimit.Neumann

/-! # Energy of the Neumann correction to a time-dependent connection -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Neumann

open MeasureTheory
open scoped Interval ContDiff

/-- Differentiating the mode equation and testing against its time derivative
bounds the entire energy of that derivative by the kinetic energy of the source.
The derivative vanishes on both boundary slices. -/
theorem velocity_energy {a b k : ℝ} (hab : a ≤ b) {Y χ z : ℝ → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hχ : ContDiff ℝ ∞ χ) (hz : ContDiff ℝ ∞ z)
    (ha : z a = 0) (hb : z b = 0) (dχ : ∀ t, HasDerivAt χ (z t) t)
    (dz : ∀ t, HasDerivAt z (k^2*χ t-k*Y t) t) :
    (∫ t in a..b, (deriv z t)^2 + (k*z t)^2) ≤ ∫ t in a..b, (deriv Y t)^2 := by
  let d (t : ℝ) := k^2*χ t-k*Y t
  let d₂ (t : ℝ) := k^2*z t-k*deriv Y t
  have dz' : deriv z = d := funext fun t => (dz t).deriv
  have hY' := hY.continuous_deriv (by simp)
  have hd : Continuous d := (continuous_const.mul hχ.continuous).sub (continuous_const.mul hY.continuous)
  have hd₂ : Continuous d₂ := (continuous_const.mul hz.continuous).sub (continuous_const.mul hY')
  have dd (t : ℝ) : HasDerivAt d (d₂ t) t := ((dχ t).const_mul (k^2)).sub
    (((hY.differentiable (by simp) t).hasDerivAt).const_mul k)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => dz t) (fun t _ => dd t) (hd.intervalIntegrable a b) (hd₂.intervalIntegrable a b)
  change (∫ t in a..b, z t * d₂ t) = z b * d b - z a * d a - ∫ t in a..b, d t * d t at parts
  rw [ha,hb,zero_mul,zero_mul,sub_zero,zero_sub] at parts
  have eqn : (fun t => z t * d₂ t) = fun t => (k*z t)^2-(k*z t)*deriv Y t := by
    funext t
    dsimp only [d₂]
    ring
  have hK : Continuous (fun t => k*z t) := continuous_const.mul hz.continuous
  rw [eqn,intervalIntegral.integral_sub (f := fun t => (k*z t)^2) (g := fun t => k*z t*deriv Y t) ((hK.pow 2).intervalIntegrable a b)
    ((hK.mul hY').intervalIntegrable a b)] at parts
  have est : (∫ t in a..b, (k*z t)*deriv Y t) ≤
      ∫ t in a..b, ((k*z t)^2+(deriv Y t)^2)/2 := by
    apply intervalIntegral.integral_mono_on hab ((hK.mul hY').intervalIntegrable a b)
      ((((hK.pow 2).add (hY'.pow 2)).div_const 2).intervalIntegrable a b)
    intro t _
    change k*z t*deriv Y t ≤ ((k*z t)^2+(deriv Y t)^2)/2
    nlinarith only [sq_nonneg (k*z t-deriv Y t)]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (f := fun t => (k*z t)^2) (g := fun t => (deriv Y t)^2)
    ((hK.pow 2).intervalIntegrable a b) ((hY'.pow 2).intervalIntegrable a b)] at est
  rw [dz',intervalIntegral.integral_add (f := fun t => (d t)^2) (g := fun t => (k*z t)^2) ((hd.pow 2).intervalIntegrable a b)
    ((hK.pow 2).intervalIntegrable a b)]
  simp only [← sq] at parts
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => sq_nonneg (d t))
  linarith only [parts,est,hnn]

/-- All modes, including the kernel. A kernel coefficient contributes zero to
the scalar gauge correction. -/
theorem solve_velocity {a b : ℝ} (hab : a < b) (k : ℝ) {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) :
    ∃ χ z : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ z ∧ z a = 0 ∧ z b = 0 ∧
      (∀ t, HasDerivAt χ (z t) t) ∧ (∀ t, HasDerivAt z (k^2*χ t-k*Y t) t) ∧
      (k = 0 → χ = 0 ∧ z = 0) ∧
      (∫ t in a..b, (deriv z t)^2+(k*z t)^2) ≤ ∫ t in a..b, (deriv Y t)^2 := by
  by_cases hk : k = 0
  · subst k
    refine ⟨0,0,contDiff_const,contDiff_const,rfl,rfl,?_,?_,fun _ => ⟨rfl,rfl⟩,?_⟩
    · intro t
      exact hasDerivAt_const t 0
    · intro t
      rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul,sub_zero]
      exact hasDerivAt_const t (0:ℝ)
    · simpa using intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg (deriv Y t))
  · obtain ⟨χ,z,hχ,hz,ha,hb,dχ,dz⟩ := solve hab hk ((hY.const_smul k).neg)
    have dz' (t) : HasDerivAt z (k^2*χ t-k*Y t) t := by
      simpa only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg] using dz t
    exact ⟨χ,z,hχ,hz,ha,hb,dχ,dz',fun h => (hk h).elim,velocity_energy hab.le hY hχ hz ha hb dχ dz'⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Neumann
