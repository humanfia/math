import Submission.Obl.SphereFlow__surface_rounding.Complex.EuclidLiouville
import LeanPool.JacobianDiffgeo.ProjectiveLine.Charts

open scoped Topology ContDiff
open Complex Filter InnerProductSpace Laplacian

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-- Inversion of the target coordinate preserves the round conformal factor. -/
theorem sphPot_inv_formula {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z)
    (hφ0 : φ z ≠ 0) :
    sphPot (fun ζ => (φ ζ)⁻¹) z = sphPot φ z := by
  have hd : deriv (fun ζ => (φ ζ)⁻¹) z = -deriv φ z / (φ z)^2 :=
    (hφ.hasDerivAt.inv hφ0).deriv
  unfold sphPot
  rw [hd, norm_div, norm_neg, norm_pow, norm_inv]
  congr 1
  have hn : ‖φ z‖ ≠ 0 := norm_ne_zero_iff.mpr hφ0
  field_simp
  ring

/-- The round potential transforms by the logarithmic derivative under a change of coordinate. -/
theorem sphPot_comp_formula {φ τ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ (τ z))
    (hτ : DifferentiableAt ℂ τ z) (hφ' : deriv φ (τ z) ≠ 0) (hτ' : deriv τ z ≠ 0) :
    sphPot (fun ζ => φ (τ ζ)) z = sphPot φ (τ z) + Real.log ‖deriv τ z‖ := by
  unfold sphPot
  have hd : deriv (fun ζ => φ (τ ζ)) z = deriv φ (τ z) * deriv τ z :=
    (hφ.hasDerivAt.comp z hτ.hasDerivAt).deriv
  rw [hd, norm_mul]
  have heq : 2 * (‖deriv φ (τ z)‖ * ‖deriv τ z‖) / (1 + ‖φ (τ z)‖ ^ 2) =
      (2 * ‖deriv φ (τ z)‖ / (1 + ‖φ (τ z)‖ ^ 2)) * ‖deriv τ z‖ := by ring
  rw [heq, Real.log_mul]
  · exact div_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hφ')) (by positivity)
  · exact norm_ne_zero_iff.mpr hτ'

theorem sphPot_congr_nhds {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    sphPot φ z = sphPot ψ z := by
  unfold sphPot
  rw [h.deriv_eq, h.self_of_nhds]

/-- The two standard sphere coordinates give the same potential wherever both are valid. -/
theorem sphPot_target_chart_eq {F : ℂ → OnePoint ℂ} {z : ℂ}
    {e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ))
    (hz : F z ∈ e.source) (hz' : F z ∈ e'.source)
    (hF : DifferentiableAt ℂ (fun ζ => e (F ζ)) z)
    (hF' : DifferentiableAt ℂ (fun ζ => e' (F ζ)) z) :
    sphPot (fun ζ => e (F ζ)) z = sphPot (fun ζ => e' (F ζ)) z := by
  rw [RS.P1.atlas_eq] at he he'
  have hinv : (fun ζ => RS.P1.invChart (F ζ)) =
      (fun ζ => (RS.P1.coeChart (F ζ))⁻¹) := by
    funext ζ
    induction F ζ using OnePoint.rec with
    | infty => simp
    | coe w => simp
  have hn (hp : F z ∈ RS.P1.coeChart.source)
      (hp' : F z ∈ RS.P1.invChart.source) : RS.P1.coeChart (F z) ≠ 0 := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hp
    rw [← hw] at hp' ⊢
    simpa using hp'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · rfl
  · rw [hinv]
    exact (sphPot_inv_formula hF (hn hz hz')).symm
  · rw [hinv]
    exact sphPot_inv_formula hF' (hn hz' hz)
  · rfl

end Submission.Obl.SphereFlow__surface_rounding.Complex

namespace Submission.Obl.SphereFlow__surface_rounding.Complex
open scoped ComplexConjugate

/-- Conjugating both coordinates leaves the round potential unchanged. -/
theorem sphPot_conj_conj_formula (φ : ℂ → ℂ) (z : ℂ) :
    sphPot (fun ζ => conj (φ (conj ζ))) z = sphPot φ (conj z) := by
  have hd : deriv (fun ζ => conj (φ (conj ζ))) z = conj (deriv φ (conj z)) :=
    congrFun deriv_conj_conj z
  simp only [sphPot, hd, Complex.norm_conj]

/-- Changing the sign of the target coordinate preserves the potential. -/
theorem sphPot_neg_formula (φ : ℂ → ℂ) (z : ℂ) :
    sphPot (fun ζ => -φ ζ) z = sphPot φ z := by
  simp only [sphPot, deriv.fun_neg, norm_neg]

end Submission.Obl.SphereFlow__surface_rounding.Complex

namespace Submission.Obl.SphereFlow__surface_rounding.Complex
open scoped ComplexConjugate

/-- The antipodal target map paired with a conjugate source chart preserves the potential. -/
theorem sphPot_antipodal_conj {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ (conj z)) (hφ0 : φ (conj z) ≠ 0) :
    sphPot (fun ζ => -(conj (φ (conj ζ)))⁻¹) z = sphPot φ (conj z) := by
  rw [sphPot_neg_formula]
  have hc : DifferentiableAt ℂ (fun ζ => conj (φ (conj ζ))) z := by
    simpa only [starRingEnd_self_apply, Function.comp_def] using hφ.conj_conj
  rw [sphPot_inv_formula hc (by simpa using hφ0), sphPot_conj_conj_formula]

end Submission.Obl.SphereFlow__surface_rounding.Complex
