import Submission.Obl.Root.StrictLogDet

open MeasureTheory Filter Topology

namespace Submission.Obl.Root

noncomputable def logDetGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℝ) : ℝ :=
  (A⁻¹ * (C - A)).trace - Real.log C.det + Real.log A.det

lemma continuous_frobSq {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (frobSq : Matrix ι κ ℝ → ℝ) := by
  unfold frobSq
  fun_prop

/-- Vanishing integrated log-determinant gap forces strong matrix `L²` convergence. -/
theorem integral_frobSq_tendsto_zero_of_logDetGap
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {l : Filter α} {A : Ω → Matrix ι ι ℝ}
    {C : α → Ω → Matrix ι ι ℝ} {M N : ℝ}
    (hA : ∀ x, (A x).PosDef) (hC : ∀ n x, (C n x).PosDef)
    (hAm : AEStronglyMeasurable A μ) (hCm : ∀ n, AEStronglyMeasurable (C n) μ)
    (htrace : ∀ x, (A x).trace ≤ N)
    (hrelative : ∀ n x, ((A x)⁻¹ * C n x).trace ≤ M)
    (hint : ∀ n, Integrable (fun x => logDetGap (A x) (C n x)) μ)
    (hlim : Tendsto (fun n => ∫ x, logDetGap (A x) (C n x) ∂μ) l (𝓝 0)) :
    (∀ n, Integrable (fun x => frobSq (C n x - A x)) μ) ∧
      Tendsto (fun n => ∫ x, frobSq (C n x - A x) ∂μ) l (𝓝 0) := by
  let K : ℝ := 4 * (1 + M) * N ^ 2
  have hbound (n : α) (x : Ω) : frobSq (C n x - A x) ≤ K * logDetGap (A x) (C n x) :=
    log_det_tangent_gap_controls_frob_uniform (hA x) (hC n x) (htrace x) (hrelative n x)
  have hi (n : α) : Integrable (fun x => frobSq (C n x - A x)) μ := by
    apply ((hint n).const_mul K).mono'
      (continuous_frobSq.comp_aestronglyMeasurable ((hCm n).sub hAm))
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (frobSq_nonneg _)]
      exact hbound n x
  refine ⟨hi, squeeze_zero (g := fun n => K * ∫ x, logDetGap (A x) (C n x) ∂μ)
    (fun n => integral_nonneg fun x => frobSq_nonneg _) ?_ ?_⟩
  · intro n
    calc
      _ ≤ ∫ x, K * logDetGap (A x) (C n x) ∂μ :=
        integral_mono (hi n) ((hint n).const_mul K) (hbound n)
      _ = K * ∫ x, logDetGap (A x) (C n x) ∂μ := integral_const_mul _ _
  · simpa using hlim.const_mul K

/-- Weak convergence tested against `A⁻¹`, together with convergence of log determinants,
upgrades to strong `L²` convergence under uniform trace bounds. -/
theorem integral_frobSq_tendsto_zero_of_weak_logdet
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {l : Filter α} {A : Ω → Matrix ι ι ℝ}
    {C : α → Ω → Matrix ι ι ℝ} {M N : ℝ}
    (hA : ∀ x, (A x).PosDef) (hC : ∀ n x, (C n x).PosDef)
    (hAm : AEStronglyMeasurable A μ) (hCm : ∀ n, AEStronglyMeasurable (C n) μ)
    (htrace : ∀ x, (A x).trace ≤ N)
    (hrelative : ∀ n x, ((A x)⁻¹ * C n x).trace ≤ M)
    (hlin : ∀ n, Integrable (fun x => ((A x)⁻¹ * (C n x - A x)).trace) μ)
    (hlogA : Integrable (fun x => Real.log (A x).det) μ)
    (hlogC : ∀ n, Integrable (fun x => Real.log (C n x).det) μ)
    (hweak : Tendsto (fun n => ∫ x, ((A x)⁻¹ * (C n x - A x)).trace ∂μ) l (𝓝 0))
    (hlog : Tendsto (fun n => ∫ x, Real.log (C n x).det ∂μ)
      l (𝓝 (∫ x, Real.log (A x).det ∂μ))) :
    (∀ n, Integrable (fun x => frobSq (C n x - A x)) μ) ∧
      Tendsto (fun n => ∫ x, frobSq (C n x - A x) ∂μ) l (𝓝 0) := by
  apply integral_frobSq_tendsto_zero_of_logDetGap hA hC hAm hCm htrace hrelative
  · exact fun n => ((hlin n).sub (hlogC n)).add hlogA
  have heq (n : α) : (∫ x, logDetGap (A x) (C n x) ∂μ) =
      (∫ x, ((A x)⁻¹ * (C n x - A x)).trace ∂μ) -
        (∫ x, Real.log (C n x).det ∂μ) + ∫ x, Real.log (A x).det ∂μ := by
    simp only [logDetGap]
    have hi := integral_add ((hlin n).sub (hlogC n)) hlogA
    simp only [Pi.sub_apply] at hi
    rw [hi, integral_sub (hlin n) (hlogC n)]
  simp_rw [heq]
  simpa using (hweak.sub hlog).add_const (∫ x, Real.log (A x).det ∂μ)

end Submission.Obl.Root
