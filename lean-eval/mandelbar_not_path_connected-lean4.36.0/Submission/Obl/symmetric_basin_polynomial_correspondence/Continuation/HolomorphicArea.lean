import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.JacobianDiffgeo.Abel.AreaPairing
import Submission.LeanPool.JacobianDiffgeo.PlanarStokes.AnnulusResidue

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- Closed annuli are convenient for change of variables and Stokes; their
boundary circles have area zero. -/
def closedAnnulus (r R : ℝ) : Set ℂ := closedBall 0 R \ ball 0 r

theorem isCompact_closedAnnulus (r R : ℝ) : IsCompact (closedAnnulus r R) :=
  (isCompact_closedBall 0 R).diff isOpen_ball

theorem closedAnnulus_norm {r R : ℝ} {z : ℂ} :
    z ∈ closedAnnulus r R ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
  simp only [closedAnnulus, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
  exact and_comm

theorem volume_real_closedBall_complex (R : ℝ) (hR : 0 ≤ R) :
    volume.real (closedBall (0 : ℂ) R) = π * R ^ 2 := by
  rw [measureReal_def, Complex.volume_closedBall]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, mul_comm]

theorem volume_real_ball_complex (R : ℝ) (hR : 0 ≤ R) :
    volume.real (ball (0 : ℂ) R) = π * R ^ 2 := by
  rw [measureReal_def, Complex.volume_ball]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, mul_comm]

/-- The complex derivative squared is the real Jacobian, so univalence
turns its integral into image area. -/
theorem integral_norm_deriv_sq_eq_image_area {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℂ} (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (hi : InjOn f s) :
    (∫ z in s, ‖deriv f z‖ ^ 2) = volume.real (f '' s) := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
    hs (fun z hz => ((hf z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hi
    (fun _ : ℂ => (1 : ℝ))
  have hdet (z : ℂ) (hz : z ∈ s) : |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
    rw [RS.Abel.det_fderiv_eq_normSq_deriv (hf z hz),
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  have he : (∫ z in s, |(fderiv ℝ f z).det| • (1 : ℝ)) =
      ∫ z in s, ‖deriv f z‖ ^ 2 :=
    setIntegral_congr_fun hs (fun z hz => by
      simp only [smul_eq_mul, mul_one, hdet z hz])
  rw [he] at hcov
  simpa only [integral_const, measureReal_restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul, mul_one] using hcov.symm

/-- A bounded image gives an elementary upper bound on the derivative's
area integral. -/
theorem integral_norm_deriv_sq_le_ball_area {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℂ} (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (hi : InjOn f s)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ z ∈ s, ‖f z‖ ≤ R) :
    (∫ z in s, ‖deriv f z‖ ^ 2) ≤ π * R ^ 2 := by
  rw [integral_norm_deriv_sq_eq_image_area hs hf hi,
    ← volume_real_closedBall_complex R hR]
  apply measureReal_mono (h₂ := (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)
  rintro _ ⟨z, hz, rfl⟩
  exact mem_closedBall_zero_iff.mpr (hbound z hz)

/-- Multiplication by the conjugate coordinate produces the integrand in
the planar Stokes formula. -/
theorem wirtingerDbar_conj_mul {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    RS.wirtingerDbar (fun w => (starRingEnd ℂ) w * f w) z = f z := by
  change RS.wirtingerDbar (fun w => Complex.conjCLE w * f w) z = f z
  rw [RS.wirtingerDbar_mul_of_differentiableAt
    Complex.conjCLE.differentiableAt hf]
  have hc : RS.wirtingerDbar Complex.conjCLE z = 1 := by
    have he : fderiv ℝ Complex.conjCLE z = Complex.conjCLE.toContinuousLinearMap :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [RS.wirtingerDbar, he]
    simp
  rw [hc, one_mul]

/-- On a centered circle, conjugation is a scalar times inversion. -/
theorem conj_eq_radius_sq_mul_inv {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) : (starRingEnd ℂ) z = (R : ℂ) ^ 2 * z⁻¹ := by
  have hn : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
  have hzne : z ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    linarith
  apply (mul_right_cancel₀ hzne)
  rw [mul_assoc, inv_mul_cancel₀ hzne, mul_one, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hn, Complex.ofReal_pow]

/-- Boundary integration of a holomorphic function against the conjugate
coordinate is a direct Cauchy formula. -/
theorem circleIntegral_conj_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    (∮ z in C(0, R), (starRingEnd ℂ) z * f z) =
      2 * (π : ℂ) * I * (R : ℂ) ^ 2 * f 0 := by
  have he : (∮ z in C(0, R), (starRingEnd ℂ) z * f z) =
      (R : ℂ) ^ 2 * (∮ z in C(0, R), z⁻¹ * f z) := by
    rw [← circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr hR.le
    intro z hz
    dsimp only
    rw [conj_eq_radius_sq_mul_inv hR hz]
    ring
  rw [he]
  have hd : DiffContOnCl ℂ f (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hR.ne']
    exact hf.differentiableOn
  have hc := hd.circleIntegral_sub_inv_smul (mem_ball_self hR)
  simp only [sub_zero, smul_eq_mul] at hc
  rw [hc]
  ring

/-- The area mean value identity on an annulus follows directly from
Stokes and Cauchy's formula, with no polar-coordinate integration. -/
theorem integral_holomorphic_closedAnnulus {f : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    (∫ z in closedAnnulus r R, f z) = (π * (R ^ 2 - r ^ 2) : ℝ) * f 0 := by
  have hR : 0 < R := hr.trans_le hrR
  have hu : ContDiffOn ℝ 1 (fun z => (starRingEnd ℂ) z * f z) (closedAnnulus r R) := by
    intro z hz
    exact (Complex.conjCLE.contDiff.contDiffAt.mul
      (((hf z hz.1).contDiffAt).restrict_scalars ℝ)).contDiffWithinAt
  have hd := RS.circleIntegral_sub_circleIntegral_eq_two_mul_I_mul_integral_wirtingerDbar
    hr hrR hu
  have hfd : ∀ z ∈ closedAnnulus r R,
      RS.wirtingerDbar (fun z => (starRingEnd ℂ) z * f z) z = f z :=
    fun z hz => wirtingerDbar_conj_mul (hf z hz.1).differentiableAt
  change _ = 2 * I * ∫ z in closedAnnulus r R, _ at hd
  rw [setIntegral_congr_fun (isCompact_closedAnnulus r R).measurableSet hfd,
    circleIntegral_conj_mul hR hf,
    circleIntegral_conj_mul hr (hf.mono (closedBall_subset_closedBall hrR))] at hd
  have hn : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  apply (mul_left_cancel₀ hn)
  rw [← hd]
  push_cast
  ring

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
