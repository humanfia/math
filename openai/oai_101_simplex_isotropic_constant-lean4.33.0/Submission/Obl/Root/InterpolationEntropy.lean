import Submission.Obl.Root.HomotopyPotential

open MeasureTheory Set

namespace Submission.Obl.Root.InterpolationEntropy

open Submission.Obl.Entropy__smooth_approximation
open ExponentialInterpolation HomotopyPotential

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Exponential entropy above a lower endpoint is bounded by that endpoint's mass and entropy. -/
theorem entropy_bound_of_le {a w : ℝ} (haw : a ≤ w) :
    |w| * Real.exp (-w) ≤ (|a| + 1) * Real.exp (-a) := by
  have ht : 0 ≤ w - a := sub_nonneg.mpr haw
  have hexp : Real.exp (-(w - a)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  have hprod : Real.exp (w - a) * Real.exp (-(w - a)) = 1 := by
    rw [← Real.exp_add]
    simp
  have htprod : (w - a) * Real.exp (-(w - a)) ≤ 1 := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w - a))
      (Real.exp_pos (-(w - a))).le
    rw [hprod] at he
    nlinarith [Real.exp_pos (-(w - a))]
  have habs : |w| ≤ |a| + (w - a) := by
    have h := abs_add_le a (w - a)
    simpa only [add_sub_cancel, abs_of_nonneg ht] using h
  have hh := mul_le_mul_of_nonneg_right habs (Real.exp_pos (-(w - a))).le
  have ha := mul_le_mul_of_nonneg_left hexp (abs_nonneg a)
  have hfinal : |w| * Real.exp (-(w - a)) ≤ |a| + 1 := by nlinarith
  have heq : Real.exp (-w) = Real.exp (-a) * Real.exp (-(w - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left hfinal (Real.exp_pos (-a)).le]

theorem integrable_interpolated_entropy {U V : E → ℝ}
    (hUc : Continuous U) (hVc : Continuous V)
    (hU : Integrable (fun x => Real.exp (-U x)) volume)
    (hV : Integrable (fun x => Real.exp (-V x)) volume)
    (hUe : Integrable (fun x => Real.exp (-U x) * Real.log (Real.exp (-U x))) volume)
    (hVe : Integrable (fun x => Real.exp (-V x) * Real.log (Real.exp (-V x))) volume)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => interpolatedDensity U V θ x * Real.log (interpolatedDensity U V θ x))
      volume := by
  have hB : Integrable (fun x => (|U x| + 1) * Real.exp (-U x) +
      (|V x| + 1) * Real.exp (-V x)) volume := by
    have heq : (fun x => (|U x| + 1) * Real.exp (-U x) + (|V x| + 1) * Real.exp (-V x)) =
        fun x => (‖Real.exp (-U x) * Real.log (Real.exp (-U x))‖ + Real.exp (-U x)) +
          (‖Real.exp (-V x) * Real.log (Real.exp (-V x))‖ + Real.exp (-V x)) := by
      ext x
      simp only [Real.log_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
      ring
    rw [heq]
    exact (hUe.norm.add hU).add (hVe.norm.add hV)
  apply hB.mono' (by
    have hc : Continuous (fun x => interpolatedDensity U V θ x *
        Real.log (interpolatedDensity U V θ x)) := by
      simp only [interpolatedDensity, Real.log_exp]
      fun_prop
    exact hc.aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul]
  simp only [interpolatedDensity, Real.log_exp, abs_of_pos (Real.exp_pos _), abs_neg]
  have hlow : min (U x) (V x) ≤ (1 - θ) * U x + θ * V x := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (U x) (V x)) (sub_nonneg.mpr hθ.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (U x) (V x)) hθ.1
    nlinarith
  have h := entropy_bound_of_le hlow
  rcases le_total (U x) (V x) with huv | hvu
  · rw [min_eq_left huv] at h
    nlinarith [mul_nonneg (show 0 ≤ |V x| + 1 by positivity) (Real.exp_pos (-V x)).le]
  · rw [min_eq_right hvu] at h
    nlinarith [mul_nonneg (show 0 ≤ |U x| + 1 by positivity) (Real.exp_pos (-U x)).le]

theorem integrable_interpolated_moments {U V : E → ℝ}
    (hUc : Continuous U) (hVc : Continuous V)
    (hU : Integrable (fun x => Real.exp (-U x)) volume)
    (hV : Integrable (fun x => Real.exp (-V x)) volume)
    (hU2 : Integrable (fun x => Real.exp (-U x) * ‖x‖ ^ 2) volume)
    (hV2 : Integrable (fun x => Real.exp (-V x) * ‖x‖ ^ 2) volume)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Integrable (interpolatedDensity U V θ) volume ∧
      Integrable (fun x => interpolatedDensity U V θ x * ‖x‖ ^ 2) volume := by
  have hc : Continuous (interpolatedDensity U V θ) := by
    unfold interpolatedDensity
    fun_prop
  constructor
  · apply (hU.add hV).mono' hc.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < interpolatedDensity U V θ x from Real.exp_pos _)]
    exact interpolatedDensity_le_sum U V hθ x
  · apply (hU2.add hV2).mono' (hc.mul (continuous_norm.pow 2)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖interpolatedDensity U V θ x * ‖x‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ interpolatedDensity U V θ x * ‖x‖ ^ 2 from
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have h := mul_le_mul_of_nonneg_right (interpolatedDensity_le_sum U V hθ x) (sq_nonneg ‖x‖)
    simpa only [add_mul, Pi.add_apply] using h

/-- Every normalized member of the Gaussian interpolation satisfies the full regularity condition. -/
theorem regular_normalizedPotential {V : E → ℝ} (hV : Regular V)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : Regular (normalizedPotential V θ) := by
  obtain ⟨hVs, hVi, hVm, hV2, hVe⟩ := hV
  have hG := gaussian_endpoint_moments m
  have hGc : Continuous (fun x : E => ‖x‖ ^ 2 / 2) := by fun_prop
  have hGe : Integrable (fun x : E => Real.exp (-(‖x‖ ^ 2 / 2)) *
      Real.log (Real.exp (-(‖x‖ ^ 2 / 2)))) volume := by
    have heq : (fun x : E => Real.exp (-(‖x‖ ^ 2 / 2)) *
        Real.log (Real.exp (-(‖x‖ ^ 2 / 2)))) =
        fun x => (-1 / 2 : ℝ) * (Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖ ^ 2) := by
      ext x
      rw [Real.log_exp]
      ring
    rw [heq]
    exact hG.2.const_mul _
  obtain ⟨hi, hi2⟩ := integrable_interpolated_moments hGc hVs.1.continuous hG.1 hVi hG.2 hV2 hθ
  have hie := integrable_interpolated_entropy hGc hVs.1.continuous hG.1 hVi hGe hVe hθ
  exact normalized_regular (smoothPotential_potential hVs hθ) hi hi2 hie

end Submission.Obl.Root.InterpolationEntropy
