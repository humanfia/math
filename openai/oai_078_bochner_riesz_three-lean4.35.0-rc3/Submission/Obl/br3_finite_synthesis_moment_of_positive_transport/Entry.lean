import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.RootAnalysis
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.TotalCoherence

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory
open br3_restricted_root_packet_bounds (capSet volume_capSet)

/-- The normalized pairing of one source atom with one test gains the ratio of
their velocity scales. Only support and zeroth-order amplitude bounds enter. -/
theorem norm_atom_pairing_le
    (Φ : ℝ → Plane → Plane → ℝ) (lam cr ct : ℝ) {s ρ R Bη Bψ : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (V X V₀ X₀ : Plane) (η ψ : Plane → ℂ)
    (hsupp : ∀ v, η v ≠ 0 → ‖v‖ ≤ R)
    (hη : ∀ v, ‖η v‖ ≤ Bη) (hψ : ∀ v, ‖ψ v‖ ≤ Bψ) :
    ‖(ρ⁻¹ : ℂ) * ∫ v,
      Complex.exp (Complex.I * ((lam * Φ ct X₀ v : ℝ) : ℂ)) *
        ψ (ρ⁻¹ • (v - V₀)) * modelAtom Φ lam cr s V X η v‖ ≤
      (4 * R ^ 2 * Bη * Bψ) * (s / ρ) := by
  let U : Plane →ₗᵢ[ℝ] Plane := (LinearIsometryEquiv.refl ℝ Plane).toLinearIsometry
  let S := capSet U V (R * s) (R * s)
  let F : Plane → ℂ := fun v =>
    Complex.exp (Complex.I * ((lam * Φ ct X₀ v : ℝ) : ℂ)) *
      ψ (ρ⁻¹ • (v - V₀)) * modelAtom Φ lam cr s V X η v
  have hBη : 0 ≤ Bη := (norm_nonneg (η 0)).trans (hη 0)
  have hBψ : 0 ≤ Bψ := (norm_nonneg (ψ 0)).trans (hψ 0)
  have hSvol : volume S = ENNReal.ofReal (2 * (R * s)) * ENNReal.ofReal (2 * (R * s)) :=
    volume_capSet U V (R * s) (R * s)
  have hSt : volume S < ⊤ := by rw [hSvol]; finiteness
  have hSreal : (volume S).toReal = 4 * R ^ 2 * s ^ 2 := by
    rw [hSvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hzero : ∀ v ∉ S, F v = 0 := by
    intro v hv
    have hfar : R * s < ‖v - V‖ := by
      by_contra hn
      apply hv
      have hn' : ‖v - V‖ ≤ R * s := le_of_not_gt hn
      exact ⟨(PiLp.norm_apply_le (v - V) 0).trans hn',
        (PiLp.norm_apply_le (v - V) 1).trans hn'⟩
    dsimp only [F]
    rw [modelAtom_eq_zero_of_far hs hsupp hfar, mul_zero]
  have hbound (v : Plane) : ‖F v‖ ≤ s⁻¹ * Bη * Bψ := by
    have hexp : ‖Complex.exp (-(Complex.I * ((lam * Φ cr X v : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    dsimp only [F, modelAtom]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal,
      hexp, one_mul, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
    calc
      _ ≤ Bψ * (s⁻¹ * Bη) :=
        mul_le_mul (hψ _) (mul_le_mul_of_nonneg_left (hη _) (by positivity))
          (by positivity) hBψ
      _ = _ := by ring
  have hint : ‖∫ v, F v‖ ≤ (s⁻¹ * Bη * Bψ) * (volume S).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact norm_setIntegral_le_of_norm_le_const hSt (fun v _ => hbound v)
  change ‖(ρ⁻¹ : ℂ) * ∫ v, F v‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  calc
    _ ≤ ρ⁻¹ * ((s⁻¹ * Bη * Bψ) * (volume S).toReal) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by rw [hSreal]; field_simp

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
