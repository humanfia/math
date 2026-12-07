import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.BoundaryFlux

open Set MeasureTheory
open scoped Interval

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma norm_horizontal_slice_le (z : ℂ) {s : ℝ} (hs : s ∈ uIcc 0 z.re) :
    ‖(s : ℂ) + (z.im : ℂ) * Complex.I‖ ≤ ‖z‖ := by
  have ha : |s| ≤ |z.re| := by
    rcases le_total 0 z.re with hx | hx
    · rw [uIcc_of_le hx] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg hx]
      exact hs.2
    · rw [uIcc_of_ge hx] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos hx]
      linarith [hs.1]
  have hs2 : s ^ 2 ≤ z.re ^ 2 := (sq_le_sq).mpr ha
  rw [norm_real_add_real_I, Complex.norm_def, Complex.normSq_apply]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- A concrete area-form primitive, with differential `rho dx wedge dy`. -/
noncomputable def areaPrimitive (ρ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ s in (0 : ℝ)..z.re, ρ ((s : ℂ) + (z.im : ℂ) * Complex.I)

/-- A quadratic density error gives a cubic error for the coefficient of its
area primitive. -/
theorem areaPrimitive_cubic_error {ρ : ℂ → ℝ} (hρ : Continuous ρ)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (herr : ∀ w : ℂ, ‖w‖ ≤ r → |ρ w - 1| ≤ C * r ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ r) : |areaPrimitive ρ z - z.re| ≤ C * r ^ 3 := by
  have hc : Continuous (fun s : ℝ => ρ ((s : ℂ) + (z.im : ℂ) * Complex.I)) := by fun_prop
  have he : areaPrimitive ρ z - z.re =
      ∫ s in (0 : ℝ)..z.re, ρ ((s : ℂ) + (z.im : ℂ) * Complex.I) - 1 := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
    simp [areaPrimitive]
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := z.re) (C := C * r ^ 2)
    (f := fun s => ρ ((s : ℂ) + (z.im : ℂ) * Complex.I) - 1) (fun s hs => by
      rw [Real.norm_eq_abs]
      exact herr _ ((norm_horizontal_slice_le z (uIoc_subset_uIcc hs)).trans hz))
  rw [Real.norm_eq_abs, sub_zero] at h
  calc
    _ ≤ C * r ^ 2 * |z.re| := h
    _ ≤ C * r ^ 2 * r := mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm z).trans hz) (by positivity)
    _ = C * r ^ 3 := by ring

lemma areaPrimitive_hasDerivAt_horizontal {ρ : ℂ → ℝ} (hρ : Continuous ρ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => areaPrimitive ρ ((s : ℂ) + (y : ℂ) * Complex.I))
      (ρ ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hc : Continuous (fun s : ℝ => ρ ((s : ℂ) + (y : ℂ) * Complex.I)) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa [areaPrimitive] using h

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
