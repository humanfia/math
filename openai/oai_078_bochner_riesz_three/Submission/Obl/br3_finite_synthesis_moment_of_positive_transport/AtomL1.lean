import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Entry
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.StripGeometry

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory
open br3_restricted_root_packet_bounds (capSet volume_capSet)

/-- A point in the nonzero support of an atom lies in its velocity ball. -/
theorem norm_sub_le_of_modelAtom_ne_zero {Φ : ℝ → Plane → Plane → ℝ}
    {lam c s : ℝ} (hs : 0 < s) {V X : Plane} {η : Plane → ℂ} {R : ℝ}
    (hsupp : ∀ v, η v ≠ 0 → ‖v‖ ≤ R) {v : Plane}
    (hne : modelAtom Φ lam c s V X η v ≠ 0) : ‖v - V‖ ≤ R * s := by
  by_contra hfar
  exact hne (modelAtom_eq_zero_of_far hs hsupp (lt_of_not_ge hfar))

/-- The physical `L¹` size of a normalized source atom is proportional to its
velocity scale. This supplies the atom-size hypothesis of strip synthesis. -/
theorem integral_norm_modelAtom_le (Φ : ℝ → Plane → Plane → ℝ) (lam c : ℝ)
    {s R B : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (V X : Plane) (η : Plane → ℂ)
    (hsupp : ∀ v, η v ≠ 0 → ‖v‖ ≤ R) (hη : ∀ v, ‖η v‖ ≤ B) :
    (∫ v, ‖modelAtom Φ lam c s V X η v‖) ≤ (4 * R ^ 2 * B) * s := by
  let U : Plane →ₗᵢ[ℝ] Plane := (LinearIsometryEquiv.refl ℝ Plane).toLinearIsometry
  let S := capSet U V (R * s) (R * s)
  have hSvol : volume S = ENNReal.ofReal (2 * (R * s)) * ENNReal.ofReal (2 * (R * s)) :=
    volume_capSet U V (R * s) (R * s)
  have hSt : volume S < ⊤ := by rw [hSvol]; finiteness
  have hSreal : (volume S).toReal = 4 * R ^ 2 * s ^ 2 := by
    rw [hSvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hzero : ∀ v ∉ S, ‖modelAtom Φ lam c s V X η v‖ = 0 := by
    intro v hv
    have ha : modelAtom Φ lam c s V X η v = 0 := by
      by_contra hne
      apply hv
      have hnear := norm_sub_le_of_modelAtom_ne_zero hs hsupp hne
      exact ⟨(PiLp.norm_apply_le (v - V) 0).trans hnear,
        (PiLp.norm_apply_le (v - V) 1).trans hnear⟩
    rw [ha, norm_zero]
  have hbound (v : Plane) : ‖modelAtom Φ lam c s V X η v‖ ≤ s⁻¹ * B := by
    have hexp : ‖Complex.exp (-(Complex.I * ((lam * Φ c X v : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [modelAtom, norm_mul, norm_mul, hexp, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (hη _) (by positivity)
  have hint : ‖∫ v, ‖modelAtom Φ lam c s V X η v‖‖ ≤ (s⁻¹ * B) * (volume S).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply norm_setIntegral_le_of_norm_le_const hSt
    intro v _
    simpa only [norm_norm] using hbound v
  calc
    _ ≤ ‖∫ v, ‖modelAtom Φ lam c s V X η v‖‖ := Real.le_norm_self _
    _ ≤ (s⁻¹ * B) * (volume S).toReal := hint
    _ = _ := by rw [hSreal]; field_simp

/-- Model windows provide the residual support condition of the strip kernel. -/
theorem modelAtom_strip_residual_le
    (Φ : ℝ → Plane → Plane → ℝ) (lam c : ℝ) {s W R : ℝ}
    (hs : 0 < s) (hW : 0 ≤ W) (U : Plane →ₗᵢ[ℝ] Plane)
    (v₀ V V' X X' v v' : Plane) (η η' : Plane → ℂ)
    (hη : ∀ v, η v ≠ 0 → ‖v‖ ≤ R) (hη' : ∀ v, η' v ≠ 0 → ‖v‖ ≤ R)
    (hV : |(U (V - v₀)) 1| ≤ W * s) (hV' : |(U (V' - v₀)) 1| ≤ W * s)
    (hv : modelAtom Φ lam c s V X η v ≠ 0)
    (hv' : modelAtom Φ lam c s V' X' η' v' ≠ 0) :
    ‖v - v' - (((U (V - v₀)) 0 - (U (V' - v₀)) 0) • frameTangent U)‖ ≤
      (2 * R + 2 * W) * s :=
  strip_support_residual_le U v₀ V V' v v' hs.le hW hV hV'
    (norm_sub_le_of_modelAtom_ne_zero hs hη hv) (norm_sub_le_of_modelAtom_ne_zero hs hη' hv')

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
