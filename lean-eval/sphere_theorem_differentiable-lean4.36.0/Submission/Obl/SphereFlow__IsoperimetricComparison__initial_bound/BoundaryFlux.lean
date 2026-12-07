import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Planar

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- Replacing `x*dy` by a nearby area primitive incurs only its uniform
coefficient error times the curve length. -/
theorem boundary_flux_estimate {f f' : ℝ → ℂ} {P : ℝ → ℝ} {B : ℝ}
    (hf' : Continuous f') (hf : ∀ t, HasDerivAt f (f' t) t)
    (hp : Function.Periodic f (2 * Real.pi)) (hreg : ∀ t, f' t ≠ 0)
    (hP : Continuous P) (hB : 0 ≤ B)
    (herr : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |P t - (f t).re| ≤ B) :
    4 * Real.pi * |∫ t in (0 : ℝ)..(2 * Real.pi), P t * (f' t).im| ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) ^ 2 +
        4 * Real.pi * B * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hxc := Complex.continuous_re.comp hfc
  have hyc := Complex.continuous_im.comp hf'
  have hiP := (hP.mul hyc).intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi)
  have hix := (hxc.mul hyc).intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi)
  have herrc := ((hP.sub hxc).mul hyc).abs
  have hierr := herrc.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi)
  have hbnd := (hf'.norm.const_mul B).intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi)
  have hab : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have herrint : |∫ t in (0 : ℝ)..(2 * Real.pi), (P t - (f t).re) * (f' t).im| ≤
      B * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), |(P t - (f t).re) * (f' t).im| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), B * ‖f' t‖ := by
        apply intervalIntegral.integral_mono_on hab hierr hbnd
        intro t ht
        change |(P t - (f t).re) * (f' t).im| ≤ B * ‖f' t‖
        rw [abs_mul]
        exact mul_le_mul (herr t ht) (Complex.abs_im_le_norm _) (abs_nonneg _) hB
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi), P t * (f' t).im) =
      signedBoundaryArea f f' +
        (∫ t in (0 : ℝ)..(2 * Real.pi), (P t - (f t).re) * (f' t).im) := by
    rw [signedBoundaryArea_eq_integral_re_im hfc hf' hf (by simpa using hp 0)]
    simp_rw [sub_mul]
    erw [intervalIntegral.integral_sub hiP hix]
    simp only [Pi.mul_apply, Function.comp_def]
    ring
  have htriangle : |∫ t in (0 : ℝ)..(2 * Real.pi), P t * (f' t).im| ≤
      |signedBoundaryArea f f'| + B * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add le_rfl herrint)
  have hiso := signedBoundaryArea_isoperimetric hf' hf hp hreg
  have hh := mul_le_mul_of_nonneg_left htriangle (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
  nlinarith

/-- A quadratic metric error and a cubic primitive error give the fourth-order
perimeter remainder required by the Rosenau comparison. -/
lemma flux_estimate_of_quadratic_errors {B L l r C D A : ℝ}
    (hL : 0 ≤ L) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hflux : 4 * Real.pi * |B| ≤ l ^ 2 + C * r ^ 3 * l)
    (hmetric : (1 - D * r ^ 2) * l ^ 2 ≤ L ^ 2)
    (hsmall : D * r ^ 2 ≤ 1 / 2) (hradius : r ≤ A * L) :
    4 * Real.pi * |B| ≤ L ^ 2 + (2 * D * A ^ 2 + 2 * C * A ^ 3) * L ^ 4 := by
  have hl2 : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg l]
  have hl1 : l ≤ 2 * L := by nlinarith
  have hlsharp : l ^ 2 ≤ L ^ 2 + 2 * D * r ^ 2 * L ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ D * r ^ 2 by positivity)
    nlinarith
  calc
    4 * Real.pi * |B| ≤ l ^ 2 + C * r ^ 3 * l := hflux
    _ ≤ (L ^ 2 + 2 * D * r ^ 2 * L ^ 2) + C * r ^ 3 * (2 * L) := by
      gcongr
    _ ≤ (L ^ 2 + 2 * D * (A * L) ^ 2 * L ^ 2) + C * (A * L) ^ 3 * (2 * L) := by
      gcongr
    _ = L ^ 2 + (2 * D * A ^ 2 + 2 * C * A ^ 3) * L ^ 4 := by ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
