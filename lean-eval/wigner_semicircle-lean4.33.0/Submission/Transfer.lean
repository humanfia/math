import Submission.WeakConvergence

open LeanEval.Analysis.WignerSemicircleProblem
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace Submission.Transfer

noncomputable def originalESDProbability {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ProbabilityMeasure ℝ :=
  if nPos : 0 < n then
    ⟨(empiricalSpectralMeasureHerm (wignerMatrix_isHermitian X n ω)).map
        (fun x : ℝ => x / Real.sqrt n),
      IsProbabilityMeasure.mk
        (Helpers.rescaled_empiricalSpectralMeasureHerm_apply_univ
          (wignerMatrix_isHermitian X n ω) nPos)⟩
  else Moments.semicircleProbability

theorem coe_originalESDProbability_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (nPos : 0 < n) (ω : Ω) :
    (originalESDProbability X n ω : Measure ℝ) =
      (empiricalSpectralMeasureHerm (wignerMatrix_isHermitian X n ω)).map
        (fun x : ℝ => x / Real.sqrt n) := by
  simp [originalESDProbability, nPos]

theorem abs_integral_originalESD_sub_adaptiveESD_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (nPos : 0 < n) (ω : Ω)
    (f : ℝ → ℝ) {lipschitzConstant : ℝ≥0}
    (fLipschitz : LipschitzWith lipschitzConstant f) :
    |(∫ x, f x ∂(originalESDProbability X n ω : Measure ℝ)) -
        ∫ x, f x ∂(Moments.adaptiveESDProbability μ X n ω : Measure ℝ)| ≤
      (lipschitzConstant : ℝ) *
        Real.sqrt (WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
          (Helpers.adaptiveNormalizedWignerMatrix μ X n ω)) / n := by
  rw [coe_originalESDProbability_of_pos X nPos,
    Moments.coe_adaptiveESDProbability_of_pos μ X nPos]
  unfold Helpers.adaptiveNormalizedESD
  rw [
    Helpers.integral_rescaled_empiricalSpectralMeasureHerm
      (wignerMatrix_isHermitian X n ω) f fLipschitz.continuous,
    Helpers.integral_rescaled_empiricalSpectralMeasureHerm
      (Helpers.adaptiveNormalizedWignerMatrix_isHermitian μ X n ω)
      f fLipschitz.continuous]
  exact WeakConvergence.abs_average_eigenvalue_test_sub_le
    (wignerMatrix_isHermitian X n ω)
    (Helpers.adaptiveNormalizedWignerMatrix_isHermitian μ X n ω)
    nPos f fLipschitz

theorem tendsto_integral_originalESD_sub_adaptiveESD_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (distanceLimit : Tendsto
      (fun n => WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
        (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) / (n : ℝ) ^ 2)
      atTop (𝓝 0))
    (f : ℝ → ℝ) {lipschitzConstant : ℝ≥0}
    (fLipschitz : LipschitzWith lipschitzConstant f) :
    Tendsto
      (fun n =>
        (∫ x, f x ∂(originalESDProbability X n ω : Measure ℝ)) -
          ∫ x, f x ∂(Moments.adaptiveESDProbability μ X n ω : Measure ℝ))
      atTop (𝓝 0) := by
  have boundLimit : Tendsto
      (fun n => (lipschitzConstant : ℝ) *
        Real.sqrt (WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
          (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa using distanceLimit.sqrt.const_mul (lipschitzConstant : ℝ)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero'
  · filter_upwards [] with n
    exact abs_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n nPos
    have distanceNonneg : 0 ≤
        WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
          (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) := by
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      |(∫ x, f x ∂(originalESDProbability X n ω : Measure ℝ)) -
          ∫ x, f x ∂(Moments.adaptiveESDProbability μ X n ω : Measure ℝ)| ≤
          (lipschitzConstant : ℝ) *
            Real.sqrt (WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
              (Helpers.adaptiveNormalizedWignerMatrix μ X n ω)) / n :=
        abs_integral_originalESD_sub_adaptiveESD_le
          μ X nPos ω f fLipschitz
      _ = (lipschitzConstant : ℝ) *
          Real.sqrt (WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
            (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) / (n : ℝ) ^ 2) := by
        rw [Real.sqrt_div distanceNonneg, Real.sqrt_sq_eq_abs,
          abs_of_pos (by exact_mod_cast nPos : (0 : ℝ) < n)]
        ring
  · exact boundLimit

theorem tendsto_originalESDProbability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length)))
    (distanceLimit : Tendsto
      (fun n => WeakConvergence.matrixSquaredDistance (wignerMatrix X n ω)
        (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) / (n : ℝ) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => originalESDProbability X n ω)
      atTop (𝓝 Moments.semicircleProbability) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f fBounded fLipschitz
  obtain ⟨lipschitzConstant, fLipschitz⟩ := fLipschitz
  have differenceLimit :=
    tendsto_integral_originalESD_sub_adaptiveESD_zero
      μ X ω distanceLimit f fLipschitz
  have adaptiveLimit :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp
      (WeakConvergence.tendsto_adaptiveESDProbability μ X ω momentLimits))
      f fBounded ⟨lipschitzConstant, fLipschitz⟩
  simpa only [sub_add_cancel, zero_add] using differenceLimit.add adaptiveLimit

theorem ae_tendsto_originalESDProbability
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => originalESDProbability X n ω)
      atTop (𝓝 Moments.semicircleProbability) := by
  filter_upwards [Concentration.ae_tendsto_all_adaptiveRandomMoments h,
    WeakConvergence.ae_tendsto_original_adaptive_matrixSquaredDistance_zero h]
      with ω momentLimits distanceLimit
  exact tendsto_originalESDProbability μ X ω momentLimits distanceLimit

end Submission.Transfer
