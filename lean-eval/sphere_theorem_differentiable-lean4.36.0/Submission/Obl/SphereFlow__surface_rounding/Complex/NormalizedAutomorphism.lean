import Submission.Obl.SphereFlow__surface_rounding.Complex.LinearSphereMap
import Submission.Obl.SphereFlow__surface_rounding.Complex.HolomorphicCharts
import LeanPool.JacobianDiffgeo.ProjectiveLine.Charts

open Set Filter

open scoped Manifold ContDiff Topology OnePoint

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-- A biholomorphic automorphism of the Riemann sphere fixing zero and infinity is a scaling. -/
theorem sphere_automorphism_fixing_zero_infty (F : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hFi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm)
    (hF0 : F ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hFinf : F (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z : ℂ, F (z : OnePoint ℂ) = ((a * z : ℂ) : OnePoint ℂ) := by
  have hcoe : RS.P1.coeChart ∈ atlas ℂ (OnePoint ℂ) := by simp
  have hinv : RS.P1.invChart ∈ atlas ℂ (OnePoint ℂ) := by simp
  have hfinite (z : ℂ) : F (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
    intro h
    exact OnePoint.coe_ne_infty z (F.injective (h.trans hFinf.symm))
  let G : ℂ → ℂ := fun z => RS.P1.coeChart (F (z : OnePoint ℂ))
  have hG0 : G 0 = 0 := by simp [G, hF0]
  have hG : Differentiable ℂ G := by
    intro z
    have h := analyticAt_in_charts hF hcoe hcoe
      (x := (z : OnePoint ℂ)) (by simp) (hfinite z)
    simpa only [RS.P1.coeChart_apply_coe, RS.P1.coeChart_symm_apply] using h.differentiableAt
  let H : ℂ → ℂ := fun w => RS.P1.invChart (F (RS.P1.invChart.symm w))
  have hH : AnalyticAt ℂ H 0 := by
    have h := analyticAt_in_charts hF hinv hinv (x := (∞ : OnePoint ℂ))
      (by simp) (by simp [hFinf])
    simpa only [RS.P1.invChart_apply_infty] using h
  have hH' : deriv H 0 ≠ 0 := by
    have h := deriv_in_charts_ne_zero F hF hFi hinv hinv (x := (∞ : OnePoint ℂ))
      (by simp) (by simp [hFinf])
    simpa only [RS.P1.invChart_apply_infty] using h
  have hHfun : H = (fun w => (G w⁻¹)⁻¹) := by
    funext w
    by_cases hw : w = 0
    · subst w
      simp [H, G, hFinf, hF0]
    · rw [show H w = RS.P1.invChart (F ((w⁻¹ : ℂ) : OnePoint ℂ)) by
        simp only [H, RS.P1.invChart_symm_apply, RS.P1.inversion_coe hw]]
      change RS.P1.invChart (F ((w⁻¹ : ℂ) : OnePoint ℂ)) =
        (RS.P1.coeChart (F ((w⁻¹ : ℂ) : OnePoint ℂ)))⁻¹
      induction F ((w⁻¹ : ℂ) : OnePoint ℂ) using OnePoint.rec with
      | infty => simp
      | coe v => simp
  have hlin : ∀ z, G z = (deriv H 0)⁻¹ * z := by
    apply linear_of_inversion_chart hG hG0
    · rw [← hHfun]
      exact hH.differentiableAt.hasDerivAt
    · exact hH'
  refine ⟨(deriv H 0)⁻¹, inv_ne_zero hH', fun z => ?_⟩
  calc
    F (z : OnePoint ℂ) = ((G z : ℂ) : OnePoint ℂ) :=
      (RS.P1.coeChart.left_inv (hfinite z)).symm
    _ = (((deriv H 0)⁻¹ * z : ℂ) : OnePoint ℂ) := congrArg (fun t : ℂ => (t : OnePoint ℂ)) (hlin z)

end Submission.Obl.SphereFlow__surface_rounding.Complex
