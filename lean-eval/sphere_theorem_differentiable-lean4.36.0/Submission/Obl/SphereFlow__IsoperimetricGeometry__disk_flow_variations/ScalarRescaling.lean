import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

lemma hasDerivAt_deriv_rescale {f : ℝ → ℝ} {f₂ a b : ℝ}
    (h₂ : HasDerivAt (deriv f) f₂ 0) :
    HasDerivAt (deriv (fun r => a * f (b * r))) (a * b ^ 2 * f₂) 0 := by
  have he : deriv (fun r => a * f (b * r)) = fun r => a * b * deriv f (b * r) := by
    funext r
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [smul_eq_mul]
    ring
  rw [he]
  have hd := (h₂.comp_of_eq 0 ((hasDerivAt_id 0).const_mul b) (by simp)).const_mul (a * b)
  apply hd.congr_deriv
  ring

lemma hasDerivAt_area_normalized {f : ℝ → ℝ} {L k : ℝ}
    (hk : 0 < k) (h : HasDerivAt f L 0) :
    HasDerivAt (fun r => k * f ((Real.sqrt k)⁻¹ * r) / (4 * Real.pi))
      (Real.sqrt k * L / (4 * Real.pi)) 0 := by
  have hs := (Real.sqrt_pos.mpr hk).ne'
  have hsq := Real.sq_sqrt hk.le
  have hd := ((h.comp_of_eq 0 ((hasDerivAt_id 0).const_mul (Real.sqrt k)⁻¹)
    (by simp)).const_mul k).div_const (4 * Real.pi)
  apply hd.congr_deriv
  field_simp
  rw [hsq]
  ring

lemma hasDerivAt_length_normalized {f : ℝ → ℝ} {J k : ℝ}
    (hk : 0 < k) (h : HasDerivAt f J 0) :
    HasDerivAt (fun r => Real.sqrt k * f ((Real.sqrt k)⁻¹ * r) / (4 * Real.pi))
      (J / (4 * Real.pi)) 0 := by
  have hs := (Real.sqrt_pos.mpr hk).ne'
  have hd := ((h.comp_of_eq 0 ((hasDerivAt_id 0).const_mul (Real.sqrt k)⁻¹)
    (by simp)).const_mul (Real.sqrt k)).div_const (4 * Real.pi)
  apply hd.congr_deriv
  field_simp

lemma hasDerivAt_deriv_area_normalized {f : ℝ → ℝ} {J k : ℝ}
    (hk : 0 < k) (h₂ : HasDerivAt (deriv f) J 0) :
    HasDerivAt (deriv (fun r => k * f ((Real.sqrt k)⁻¹ * r) / (4 * Real.pi)))
      (J / (4 * Real.pi)) 0 := by
  have hs := (Real.sqrt_pos.mpr hk).ne'
  have hsq := Real.sq_sqrt hk.le
  have hd := hasDerivAt_deriv_rescale (a := k / (4 * Real.pi)) (b := (Real.sqrt k)⁻¹) h₂
  have he : (fun r => k * f ((Real.sqrt k)⁻¹ * r) / (4 * Real.pi)) =
      (fun r => k / (4 * Real.pi) * f ((Real.sqrt k)⁻¹ * r)) := by funext r; ring
  rw [he]
  apply hd.congr_deriv
  rw [inv_pow, hsq]
  field_simp

lemma hasDerivAt_deriv_length_normalized {f : ℝ → ℝ} {B k : ℝ}
    (hk : 0 < k) (h₂ : HasDerivAt (deriv f) (-B) 0) :
    HasDerivAt (deriv (fun r => Real.sqrt k * f ((Real.sqrt k)⁻¹ * r) / (4 * Real.pi)))
      (-(B / (4 * Real.pi * Real.sqrt k))) 0 := by
  have hs := (Real.sqrt_pos.mpr hk).ne'
  have hd := hasDerivAt_deriv_rescale (a := Real.sqrt k / (4 * Real.pi))
    (b := (Real.sqrt k)⁻¹) h₂
  have he : (fun r => Real.sqrt k * f ((Real.sqrt k)⁻¹ * r) / (4 * Real.pi)) =
      (fun r => Real.sqrt k / (4 * Real.pi) * f ((Real.sqrt k)⁻¹ * r)) := by funext r; ring
  rw [he]
  apply hd.congr_deriv
  field_simp

lemma hasDerivAt_area_time_normalized {f : ℝ → ℝ} {J k t : ℝ}
    (h : HasDerivAt f (2 * k * f t - 4 * Real.pi + 2 * J) t) :
    HasDerivAt (fun s => k * f s / (4 * Real.pi))
      (k * (2 * (k * f t / (4 * Real.pi)) - 1 + 2 * (J / (4 * Real.pi)))) t := by
  apply ((h.const_mul k).div_const (4 * Real.pi)).congr_deriv
  field_simp

lemma hasDerivAt_length_time_normalized {f : ℝ → ℝ} {B k t : ℝ}
    (hk : 0 < k) (h : HasDerivAt f (k * f t - B) t) :
    HasDerivAt (fun s => Real.sqrt k * f s / (4 * Real.pi))
      (k * (Real.sqrt k * f t / (4 * Real.pi) - B / (4 * Real.pi * Real.sqrt k))) t := by
  have hs := (Real.sqrt_pos.mpr hk).ne'
  have hsq := Real.sq_sqrt hk.le
  apply ((h.const_mul (Real.sqrt k)).div_const (4 * Real.pi)).congr_deriv
  field_simp
  ring_nf
  rw [hsq]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
