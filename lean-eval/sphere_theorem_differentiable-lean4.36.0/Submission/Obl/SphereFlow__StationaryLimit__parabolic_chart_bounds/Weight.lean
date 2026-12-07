import Mathlib

/-! The positive scalar weight used in the surface gradient estimate. -/

open Set

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

noncomputable def bernsteinWeight (A u : ℝ) : ℝ := Real.exp (-2 * u) / (A - u)

/-- Logarithmic derivative of the Bernstein weight. -/
noncomputable def bernsteinLogDeriv (A u : ℝ) : ℝ := -2 + (A - u)⁻¹

theorem bernsteinWeight_pos {A u : ℝ} (hu : u < A) : 0 < bernsteinWeight A u :=
  div_pos (Real.exp_pos _) (sub_pos.mpr hu)

theorem hasDerivAt_bernsteinWeight {A u : ℝ} (hu : u ≠ A) :
    HasDerivAt (bernsteinWeight A)
      (bernsteinWeight A u * bernsteinLogDeriv A u) u := by
  have hd : A - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have h1 : HasDerivAt (fun v : ℝ => Real.exp (-2 * v)) (Real.exp (-2 * u) * (-2)) u := by
    convert! (((hasDerivAt_id u).const_mul (-2)).exp) using 1 <;> simp
  have h2 : HasDerivAt (fun v : ℝ => A - v) (-1) u := by
    convert! (hasDerivAt_const u A).sub (hasDerivAt_id u) using 1 <;> simp
  convert! h1.div h2 hd using 1
  unfold bernsteinWeight bernsteinLogDeriv
  field_simp
  <;> ring

theorem hasDerivAt_bernsteinLogDeriv {A u : ℝ} (hu : u ≠ A) :
    HasDerivAt (bernsteinLogDeriv A) ((A - u)⁻¹ ^ 2) u := by
  have hd : A - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have h2 : HasDerivAt (fun v : ℝ => A - v) (-1) u := by
    convert! (hasDerivAt_const u A).sub (hasDerivAt_id u) using 1 <;> simp
  convert! (h2.inv hd).const_add (-2) using 1
  field_simp

theorem hasDerivAt_bernsteinWeight_deriv {A u : ℝ} (hu : u ≠ A) :
    HasDerivAt (fun v => bernsteinWeight A v * bernsteinLogDeriv A v)
      (bernsteinWeight A u * (bernsteinLogDeriv A u ^ 2 + (A - u)⁻¹ ^ 2)) u := by
  convert! (hasDerivAt_bernsteinWeight hu).mul (hasDerivAt_bernsteinLogDeriv hu) using 1
  · ring

/-- The logarithmic derivatives leave a negative coefficient in the
surface square completion. -/
theorem bernstein_log_coefficient (A u : ℝ) :
    bernsteinLogDeriv A u ^ 2 / 2 + 2 * bernsteinLogDeriv A u + 2 - (A - u)⁻¹ ^ 2 =
      -((A - u)⁻¹ ^ 2 / 2) := by
  unfold bernsteinLogDeriv
  ring

/-- Uniform upper and lower bounds for the weight and for the reciprocal gap,
using only the scalar C0 bound. -/
theorem bernsteinWeight_bounds {C u : ℝ} (hC : 0 ≤ C) (hu : |u| ≤ C) :
    Real.exp (-2 * C) / (2 * C + 1) ≤ bernsteinWeight (C + 1) u ∧
      bernsteinWeight (C + 1) u ≤ Real.exp (2 * C) ∧
      (2 * C + 1)⁻¹ ≤ (C + 1 - u)⁻¹ ∧ (C + 1 - u)⁻¹ ≤ 1 := by
  obtain ⟨hulo, huhi⟩ := abs_le.mp hu
  have hgap : 1 ≤ C + 1 - u := by linarith
  have hgap' : C + 1 - u ≤ 2 * C + 1 := by linarith
  have hgp : 0 < C + 1 - u := lt_of_lt_of_le zero_lt_one hgap
  have hcp : 0 < 2 * C + 1 := by positivity
  have hlo : Real.exp (-2 * C) ≤ Real.exp (-2 * u) :=
    Real.exp_le_exp.mpr (by linarith)
  have hhi : Real.exp (-2 * u) ≤ Real.exp (2 * C) :=
    Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bernsteinWeight
    exact div_le_div₀ (Real.exp_pos _).le hlo hgp hgap'
  · unfold bernsteinWeight
    exact (div_le_self (Real.exp_pos _).le hgap).trans hhi
  · exact inv_anti₀ hgp hgap'
  · simpa using inv_anti₀ zero_lt_one hgap

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
