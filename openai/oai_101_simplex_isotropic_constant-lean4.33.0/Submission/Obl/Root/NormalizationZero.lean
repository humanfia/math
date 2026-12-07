import Submission.Obl.Root.NormalizationBounds
import Submission.Lib.GaussianTransport.GaussianMatrixInverse

/-! Quantitative compactness of zeros in Proposition 2.3, given the transport bounds. -/

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.NormalizationBounds

open Submission.Lib.GaussianTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive matrix bounded by `c I` has square bounded by `c` times itself. -/
lemma sq_le_scalar_mul {J : Matrix ι ι ℝ} (hJ : J.PosSemidef)
    {c : ℝ} (hc : J ≤ c • (1 : Matrix ι ι ℝ)) : J ^ 2 ≤ c • J := by
  have h := (cfc_le_iff (fun a : ℝ => a ^ 2) (fun a : ℝ => c * a) J
    (by fun_prop) (by fun_prop) hJ.isHermitian.isSelfAdjoint).mpr ?_
  · simpa only [cfc_pow_id J 2 hJ.isHermitian.isSelfAdjoint,
      cfc_const_mul_id c J hJ.isHermitian.isSelfAdjoint] using h
  · intro a ha
    have hac := (le_algebraMap_iff_spectrum_le hJ.isHermitian.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hc) a ha
    rw [hJ.isHermitian.spectrum_real_eq_range_eigenvalues] at ha
    obtain ⟨i, rfl⟩ := ha
    nlinarith [hJ.eigenvalues_nonneg i]

/-- Spectral upper bounds control the trace energy pointwise. -/
lemma trace_sq_le_scalar_mul {J : Matrix ι ι ℝ} (hJ : J.PosSemidef)
    {c : ℝ} (hc : J ≤ c • (1 : Matrix ι ι ℝ)) : (J ^ 2).trace ≤ c * J.trace := by
  have h := (Matrix.tracePositiveLinearMap ι ℝ ℝ).monotone (sq_le_scalar_mul hJ hc)
  change (J ^ 2).trace ≤ (c • J).trace at h
  simpa only [Matrix.trace_smul, smul_eq_mul] using h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A bounded positive field has finite trace energy, with the linear trace bound. -/
theorem integral_trace_sq_le {J : α → Matrix ι ι ℝ}
    (hJ : ∀ᵐ x ∂μ, (J x).PosSemidef) (hJi : Integrable J μ)
    {c : ℝ} (hc : ∀ᵐ x ∂μ, J x ≤ c • (1 : Matrix ι ι ℝ)) :
    Integrable (fun x => ((J x) ^ 2).trace) μ ∧
    (∫ x, ((J x) ^ 2).trace ∂μ) ≤ c * (∫ x, J x ∂μ).trace := by
  let tr : Matrix ι ι ℝ →L[ℝ] ℝ := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have ht : Integrable (fun x => (J x).trace) μ := tr.integrable_comp hJi
  have hm : AEStronglyMeasurable (fun x => ((J x)^2).trace) μ := by
    exact tr.continuous.comp_aestronglyMeasurable
      (hJi.aestronglyMeasurable.pow 2)
  have hb : ∀ᵐ x ∂μ, ‖((J x)^2).trace‖ ≤ c * (J x).trace := by
    filter_upwards [hJ, hc] with x hx hcx
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.pow 2).trace_nonneg]
    exact trace_sq_le_scalar_mul hx hcx
  have hi := (ht.const_mul c).mono' hm hb
  refine ⟨hi, ?_⟩
  calc
    (∫ x, ((J x)^2).trace ∂μ) ≤ ∫ x, c * (J x).trace ∂μ :=
      integral_mono_ae hi (ht.const_mul c) (by
        filter_upwards [hJ, hc] with x hx hcx
        exact trace_sq_le_scalar_mul hx hcx)
    _ = c * (∫ x, J x ∂μ).trace := by
      rw [integral_const_mul]
      congr 1
      exact tr.integral_comp_comm hJi

/-- A positive Jacobian floor is a spectral lower bound on its hazard parameter. -/
lemma parameter_spectrum_lower {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {l : ℝ} (hl : 0 < l) (hJ : l • (1 : Matrix ι ι ℝ) ≤ cfc gaussianHazard A) :
    ∀ a ∈ spectrum ℝ A, inverseGaussianHazard l ≤ a := by
  intro a ha
  have hqa : l ≤ gaussianHazard a :=
    (algebraMap_le_cfc_iff gaussianHazard l A
      contDiff_gaussianHazard.continuous.continuousOn hA.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hJ) a ha
  have h := strictMonoOn_inverseGaussianHazard.monotoneOn hl (gaussianHazard_pos a) hqa
  simpa only [inverseGaussianHazard_gaussianHazard] using h

variable [IsProbabilityMeasure μ]

/-- The mean-zero parameter condition controls the expected Jacobian trace. -/
theorem trace_mean_jacobian_le {A : α → Matrix ι ι ℝ}
    (hA : ∀ᵐ x ∂μ, (A x).IsHermitian) (hAi : Integrable A μ)
    (hJi : Integrable (fun x => cfc gaussianHazard (A x)) μ)
    (hmean : (∫ x, A x ∂μ) = 0) {l : ℝ} (hl : 0 < l)
    (hJfloor : ∀ᵐ x ∂μ, l • (1 : Matrix ι ι ℝ) ≤ cfc gaussianHazard (A x)) :
    (∫ x, cfc gaussianHazard (A x) ∂μ).trace ≤
      (Fintype.card ι : ℝ) * gaussianGap (inverseGaussianHazard l) := by
  have h := integral_gaussianHazard_le_of_mean_zero hA hAi hJi hmean
    (show ∀ᵐ x ∂μ, ∀ a ∈ spectrum ℝ (A x), inverseGaussianHazard l ≤ a from by
      filter_upwards [hA, hJfloor] with x hx hjx
      exact parameter_spectrum_lower hx hl hjx)
  have ht := (Matrix.tracePositiveLinearMap ι ℝ ℝ).monotone h
  change (∫ x, cfc gaussianHazard (A x) ∂μ).trace ≤
    ((gaussianHazard (inverseGaussianHazard l) - inverseGaussianHazard l) •
      (1 : Matrix ι ι ℝ)).trace at ht
  simpa only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm, gaussianGap] using ht

/-- Both normalization bounds follow from the covariance comparison, contraction,
first-chaos projection and Poincare inputs of Proposition 2.3. -/
theorem normalization_zero_bounds {A : α → Matrix ι ι ℝ}
    (hA : ∀ᵐ x ∂μ, (A x).IsHermitian) (hAi : Integrable A μ)
    (hJi : Integrable (fun x => cfc gaussianHazard (A x)) μ)
    (hmean : (∫ x, A x ∂μ) = 0)
    {C P : Matrix ι ι ℝ} (hP : P.PosDef)
    {cmin cmax dmin dmax B : ℝ}
    (hcmin : 0 < cmin) (hcmax : 0 < cmax)
    (hdmin : 0 < dmin) (hdmax : 0 ≤ dmax) (hB : 0 ≤ B)
    (hCmin : cmin • (1 : Matrix ι ι ℝ) ≤ C)
    (hCmax : C ≤ cmax • (1 : Matrix ι ι ℝ))
    (hprojection : (∫ x, cfc gaussianHazard (A x) ∂μ) ^ 2 ≤ P * C * P)
    (hcontractionLower : ∀ r : ℝ, 0 < r → r • (1 : Matrix ι ι ℝ) ≤ P →
      ∀ᵐ x ∂μ, (dmin * r) • (1 : Matrix ι ι ℝ) ≤ cfc gaussianHazard (A x))
    (hcontractionUpper : ∀ᵐ x ∂μ,
      cfc gaussianHazard (A x) ≤ (dmax * ‖P‖) • (1 : Matrix ι ι ℝ))
    (hpoincare : (P * C * P).trace ≤ B * ∫ x, ((cfc gaussianHazard (A x)) ^ 2).trace ∂μ) :
    let l := gaussianHazard 0 / Real.sqrt cmax
    let a := inverseGaussianHazard (dmin * l)
    let u := (B * dmax * ((Fintype.card ι : ℝ) * gaussianGap a)) / cmin
    l • (1 : Matrix ι ι ℝ) ≤ P ∧ ‖P‖ ≤ u ∧ ‖P⁻¹‖ ≤ l⁻¹ := by
  dsimp only
  let l := gaussianHazard 0 / Real.sqrt cmax
  let a := inverseGaussianHazard (dmin * l)
  let M := (Fintype.card ι : ℝ) * gaussianGap a
  have hl : 0 < l := div_pos (gaussianHazard_pos 0) (Real.sqrt_pos.mpr hcmax)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (gaussianGap_pos a).le
  have hfloor : l • (1 : Matrix ι ι ℝ) ≤ P :=
    covariance_floor hP hcmax (gaussianHazard_pos 0).le hCmax
      ((integral_gaussianHazard_sq_ge_of_mean_zero hA hAi hJi hmean).trans hprojection)
  have hJfloor := hcontractionLower l hl hfloor
  have htr : (∫ x, cfc gaussianHazard (A x) ∂μ).trace ≤ M :=
    trace_mean_jacobian_le hA hAi hJi hmean (mul_pos hdmin hl) hJfloor
  have hsq := (integral_trace_sq_le (by
    filter_upwards [hA] with x hx
    exact (posDef_cfc_gaussianHazard hx).posSemidef) hJi hcontractionUpper).2
  have htrace : (P * C * P).trace ≤ (B * dmax * M) * ‖P‖ := calc
    (P * C * P).trace ≤ B * ∫ x, ((cfc gaussianHazard (A x)) ^ 2).trace ∂μ := hpoincare
    _ ≤ B * ((dmax * ‖P‖) * (∫ x, cfc gaussianHazard (A x) ∂μ).trace) :=
      mul_le_mul_of_nonneg_left hsq hB
    _ ≤ B * ((dmax * ‖P‖) * M) := by gcongr
    _ = (B * dmax * M) * ‖P‖ := by ring
  exact ⟨hfloor, covariance_ceiling hP.isHermitian hcmin
    (mul_nonneg (mul_nonneg hB hdmax) hM) hCmin htrace,
    norm_inv_le_of_scalar_le hP hl hfloor⟩

end Submission.Obl.Root.NormalizationBounds
