import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

open Set Filter Topology Function
open scoped Real

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- Repeated monomial semiconjugacy identifies the values over every
root-of-unity rotation whose order divides a power of the degree. -/
theorem exterior_scaling_iterate {q : ℂ → ℝ} {d : ℕ} {D R : ℝ}
    (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hq : ∀ w : ℂ, R < ‖w‖ → q (w ^ d) = D * q w)
    {w : ℂ} (hw : R < ‖w‖) (n : ℕ) :
    q (w ^ (d ^ n)) = D ^ n * q w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, hq, ih, pow_succ]
    · ring
    · rw [norm_pow]
      exact hw.trans_le (le_self_pow₀ (hR.trans hw.le) (by positivity))

/-- The roots of unity of orders `d^n` approximate every point of the
unit circle when `d >= 2`. The explicit sequence uses rounded angles. -/
theorem exists_power_roots_tendsto {d : ℕ} (hd : 2 ≤ d) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ v : ℕ → ℂ, (∀ n, v n ^ (d ^ n) = 1) ∧
      (∀ n, ‖v n‖ = 1) ∧ Tendsto v atTop (𝓝 u) := by
  let t : ℝ := u.arg + 2 * Real.pi
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
  let a : ℝ := t / (2 * Real.pi)
  have ha : 0 ≤ a := div_nonneg ht (by positivity)
  let k : ℕ → ℕ := fun n => ⌊a * (d : ℝ) ^ n⌋₊
  let v : ℕ → ℂ := fun n =>
    Complex.exp (((2 * Real.pi * (k n : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) * Complex.I)
  have hd0 : d ≠ 0 := by omega
  have hdp (n : ℕ) : ((d : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by exact_mod_cast hd0)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro n
    dsimp [v]
    rw [← Complex.exp_nat_mul]
    push_cast
    have he : (d : ℂ) ^ n *
        (2 * (Real.pi : ℂ) * (k n : ℂ) / (d : ℂ) ^ n * Complex.I) =
        (k n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp
    rw [he, Complex.exp_nat_mul]
    simp
  · intro n
    change ‖Complex.exp (((2 * Real.pi * (k n : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) *
      Complex.I)‖ = 1
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, Real.exp_zero]
  · have htend : Tendsto (fun n : ℕ => (k n : ℝ) / (d : ℝ) ^ n) atTop (𝓝 a) :=
      (tendsto_nat_floor_mul_div_atTop ha).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hd : (1 : ℝ) < d))
    have htend' : Tendsto (fun n : ℕ => 2 * Real.pi * (k n : ℝ) / (d : ℝ) ^ n)
        atTop (𝓝 t) := by
      have hh := htend.const_mul (2 * Real.pi)
      simpa [a, mul_div_assoc, mul_div_cancel₀, Real.pi_ne_zero] using hh
    have he : Complex.exp ((t : ℂ) * Complex.I) = u := by
      dsimp [t]
      push_cast
      rw [add_mul, Complex.exp_add]
      simp only [Complex.exp_two_pi_mul_I, mul_one]
      simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
    simpa only [v, he, Function.comp_def] using
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.tendsto t).comp htend').mul_const Complex.I))

/-- A continuous scalar function with a nonzero monomial scaling factor
on an invariant exterior is radial there. This uses the functional
equation on all forward iterates, not just on a bounded annulus. -/
theorem exterior_scaling_radial {q : ℂ → ℝ} {d : ℕ} {D R : ℝ}
    (hd : 2 ≤ d) (hD : D ≠ 0) (hR : 1 ≤ R)
    (hc : ContinuousOn q {w : ℂ | R < ‖w‖})
    (hq : ∀ w : ℂ, R < ‖w‖ → q (w ^ d) = D * q w)
    {w u : ℂ} (hw : R < ‖w‖) (hu : ‖u‖ = 1) : q (u * w) = q w := by
  obtain ⟨v, hv, hvn, hvt⟩ := exists_power_roots_tendsto hd hu
  have hvals (n : ℕ) : q (v n * w) = q w := by
    have hvw : R < ‖v n * w‖ := by simpa [norm_mul, hvn n] using hw
    have h₁ := exterior_scaling_iterate (by omega : 1 ≤ d) hR hq hvw n
    have h₂ := exterior_scaling_iterate (by omega : 1 ≤ d) hR hq hw n
    rw [mul_pow, hv n, one_mul, h₂] at h₁
    exact (mul_left_cancel₀ (pow_ne_zero n hD) h₁).symm
  have huw : R < ‖u * w‖ := by simpa [norm_mul, hu] using hw
  have hqa : ContinuousAt q (u * w) :=
    hc.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds huw)
  have hqt := hqa.tendsto.comp (hvt.mul_const w)
  exact tendsto_nhds_unique hqt (by simpa only [Function.comp_def, hvals] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => q w) atTop (𝓝 (q w))))

/-- Equal radii give equal values under the hypotheses of exterior scaling. -/
theorem exterior_scaling_eq_of_norm_eq {q : ℂ → ℝ} {d : ℕ} {D R : ℝ}
    (hd : 2 ≤ d) (hD : D ≠ 0) (hR : 1 ≤ R)
    (hc : ContinuousOn q {w : ℂ | R < ‖w‖})
    (hq : ∀ w : ℂ, R < ‖w‖ → q (w ^ d) = D * q w)
    {w v : ℂ} (hw : R < ‖w‖) (hv : ‖v‖ = ‖w‖) : q v = q w := by
  have hwn : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hR.trans hw.le))
  have hu : ‖v / w‖ = 1 := by rw [norm_div, hv, div_self (norm_ne_zero_iff.mpr hwn)]
  simpa only [div_mul_cancel₀ _ hwn] using exterior_scaling_radial hd hD hR hc hq hw hu

end Submission.Obl.exterior_parametrization_saturation_bound
