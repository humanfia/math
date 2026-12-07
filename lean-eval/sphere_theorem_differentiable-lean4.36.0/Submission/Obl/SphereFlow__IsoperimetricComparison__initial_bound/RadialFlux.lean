import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.RadialStokes
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.BoundaryFlux

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- Signed area with a density, evaluated on the radial filling of a loop. -/
noncomputable def radialFlux (ρ : ℂ → ℝ) (f f' : ℝ → ℂ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
    ρ (s • f t) * (s * (star (f t) * f' t).im)

lemma radialFlux_one (f f' : ℝ → ℂ) :
    radialFlux (fun _ => 1) f f' = signedBoundaryArea f f' := by
  simp only [radialFlux, one_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, signedBoundaryArea]
  norm_num [integral_id]

lemma continuous_radialFlux_integrand {ρ : ℂ → ℝ} {f f' : ℝ → ℂ}
    (hρ : Continuous ρ) (hf : Continuous f) (hf' : Continuous f') :
    Continuous (fun p : ℝ × ℝ => ρ (p.1 • f p.2) *
      (p.1 * (star (f p.2) * f' p.2).im)) := by fun_prop

lemma radialFlux_sub {ρ σ : ℂ → ℝ} {f f' : ℝ → ℂ}
    (hρ : Continuous ρ) (hσ : Continuous σ) (hf : Continuous f) (hf' : Continuous f') :
    radialFlux (fun z => ρ z - σ z) f f' = radialFlux ρ f f' - radialFlux σ f f' := by
  have hcρ := continuous_radialFlux_integrand hρ hf hf'
  have hcσ := continuous_radialFlux_integrand hσ hf hf'
  have hi (η : ℂ → ℝ) (hc : Continuous η) :
      Continuous (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi),
        η (s • f t) * (s * (star (f t) * f' t).im)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => η (s • f t) * (s * (star (f t) * f' t).im))
      (continuous_radialFlux_integrand hc hf hf') 0 (2 * Real.pi)
  unfold radialFlux
  rw [← intervalIntegral.integral_sub ((hi ρ hρ).intervalIntegrable 0 1)
    ((hi σ hσ).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro s _
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub
    ((hcρ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hcσ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

/-- A quadratic density error yields a cubic-radius times length error for
radial flux. The loop need not be simple. -/
theorem radialFlux_error {ρ : ℂ → ℝ} {f f' : ℝ → ℂ}
    (hρ : Continuous ρ) (hf : Continuous f) (hf' : Continuous f')
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hsize : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖f t‖ ≤ R)
    (herr : ∀ z, ‖z‖ ≤ R → |ρ z - 1| ≤ C * R ^ 2) :
    |radialFlux ρ f f' - signedBoundaryArea f f'| ≤
      C * R ^ 3 * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) := by
  rw [← radialFlux_one, ← radialFlux_sub hρ continuous_const hf hf']
  unfold radialFlux
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
      ‖(ρ (s • f t) - 1) * (s * (star (f t) * f' t).im)‖ ≤
        C * R ^ 3 * ‖f' t‖ := by
    have hz : ‖s • f t‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc
        s * ‖f t‖ ≤ 1 * R := mul_le_mul hs.2 (hsize t ht) (norm_nonneg _) (by norm_num)
        _ = R := one_mul _
    have hc : |(star (f t) * f' t).im| ≤ R * ‖f' t‖ := calc
      _ ≤ ‖star (f t) * f' t‖ := Complex.abs_im_le_norm _
      _ = ‖f t‖ * ‖f' t‖ := by simp only [norm_mul, norm_star]
      _ ≤ R * ‖f' t‖ := mul_le_mul_of_nonneg_right (hsize t ht) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1]
    calc
      _ ≤ (C * R ^ 2) * (1 * (R * ‖f' t‖)) := by
        exact mul_le_mul (herr _ hz)
          (mul_le_mul hs.2 hc (abs_nonneg _) (by norm_num))
          (mul_nonneg hs.1 (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  have hint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖∫ t in (0 : ℝ)..(2 * Real.pi),
        (ρ (s • f t) - 1) * (s * (star (f t) * f' t).im)‖ ≤
      C * R ^ 3 * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), C * R ^ 3 * ‖f' t‖ :=
        intervalIntegral.norm_integral_le_of_norm_le (by positivity)
          (Filter.Eventually.of_forall (fun t ht => hbound s hs t ⟨ht.1.le, ht.2⟩))
          ((hf'.norm.const_mul _).intervalIntegrable _ _)
      _ = _ := intervalIntegral.integral_const_mul _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (f := fun s => ∫ t in (0 : ℝ)..(2 * Real.pi),
      (ρ (s • f t) - 1) * (s * (star (f t) * f' t).im))
    (fun s hs => hint s (by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      exact ⟨hs.1.le, hs.2⟩))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

/-- Sharp planar isoperimetry survives a quadratic density error. -/
theorem radialFlux_isoperimetric {ρ : ℂ → ℝ} {f f' : ℝ → ℂ}
    (hρ : Continuous ρ) (hf' : Continuous f') (hf : ∀ t, HasDerivAt f (f' t) t)
    (hp : Function.Periodic f (2 * Real.pi)) (hreg : ∀ t, f' t ≠ 0)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hsize : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖f t‖ ≤ R)
    (herr : ∀ z, ‖z‖ ≤ R → |ρ z - 1| ≤ C * R ^ 2) :
    4 * Real.pi * |radialFlux ρ f f'| ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) ^ 2 +
        (4 * Real.pi * C) * R ^ 3 * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖f' t‖) := by
  have hc := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have he := radialFlux_error hρ hc hf' hC hR hsize herr
  have ht := abs_add_le (signedBoundaryArea f f')
    (radialFlux ρ f f' - signedBoundaryArea f f')
  have hi := signedBoundaryArea_isoperimetric hf' hf hp hreg
  have hπ : 0 ≤ 4 * Real.pi := by positivity
  have he' := mul_le_mul_of_nonneg_left he hπ
  have ht' := mul_le_mul_of_nonneg_left ht hπ
  rw [add_sub_cancel] at ht'
  nlinarith

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
