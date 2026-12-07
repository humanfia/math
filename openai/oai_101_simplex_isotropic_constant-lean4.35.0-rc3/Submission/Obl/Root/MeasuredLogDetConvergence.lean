import Submission.Obl.Root.LogDetConvergence

/-! Almost-everywhere form of x0024's strict log-determinant convergence estimate. -/

open MeasureTheory Filter Topology

namespace Submission.Obl.Root.MeasuredLogDetConvergence

/-- Weak matrix pairing and convergence of integrated log determinants imply
strong matrix L2 convergence. Every matrix inequality may hold only a.e. -/
theorem integral_frobSq_tendsto_zero_of_weak_logdet
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {l : Filter α} {A : Ω → Matrix ι ι ℝ}
    {C : α → Ω → Matrix ι ι ℝ} {M N : ℝ}
    (hA : ∀ᵐ x ∂μ, (A x).PosDef) (hC : ∀ n, ∀ᵐ x ∂μ, (C n x).PosDef)
    (hAm : AEStronglyMeasurable A μ) (hCm : ∀ n, AEStronglyMeasurable (C n) μ)
    (htrace : ∀ᵐ x ∂μ, (A x).trace ≤ N)
    (hrelative : ∀ n, ∀ᵐ x ∂μ, ((A x)⁻¹*C n x).trace ≤ M)
    (hlin : ∀ n, Integrable (fun x => ((A x)⁻¹*(C n x-A x)).trace) μ)
    (hlogA : Integrable (fun x => Real.log (A x).det) μ)
    (hlogC : ∀ n, Integrable (fun x => Real.log (C n x).det) μ)
    (hweak : Tendsto (fun n => ∫ x, ((A x)⁻¹*(C n x-A x)).trace ∂μ) l (𝓝 0))
    (hlog : Tendsto (fun n => ∫ x, Real.log (C n x).det ∂μ)
      l (𝓝 (∫ x, Real.log (A x).det ∂μ))) :
    (∀ n, Integrable (fun x => frobSq (C n x-A x)) μ) ∧
      Tendsto (fun n => ∫ x, frobSq (C n x-A x) ∂μ) l (𝓝 0) := by
  let K : ℝ := 4*(1+M)*N^2
  have hint (n) : Integrable (fun x => logDetGap (A x) (C n x)) μ :=
    ((hlin n).sub (hlogC n)).add hlogA
  have heq (n) : (∫ x, logDetGap (A x) (C n x) ∂μ)=
      (∫ x, ((A x)⁻¹*(C n x-A x)).trace ∂μ)-
        (∫ x, Real.log (C n x).det ∂μ)+∫ x, Real.log (A x).det ∂μ := by
    simp only [logDetGap]
    have hi := integral_add ((hlin n).sub (hlogC n)) hlogA
    simp only [Pi.sub_apply] at hi
    rw [hi,integral_sub (hlin n) (hlogC n)]
  have hlim : Tendsto (fun n => ∫ x, logDetGap (A x) (C n x) ∂μ) l (𝓝 0) := by
    simp_rw [heq]
    simpa using (hweak.sub hlog).add_const (∫ x, Real.log (A x).det ∂μ)
  have hbound (n) : ∀ᵐ x ∂μ, frobSq (C n x-A x) ≤ K*logDetGap (A x) (C n x) := by
    filter_upwards [hA,hC n,htrace,hrelative n] with x hAx hCx ht hr
    exact log_det_tangent_gap_controls_frob_uniform hAx hCx ht hr
  have hi (n) : Integrable (fun x => frobSq (C n x-A x)) μ := by
    apply ((hint n).const_mul K).mono'
      (continuous_frobSq.comp_aestronglyMeasurable ((hCm n).sub hAm))
    filter_upwards [hbound n] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (frobSq_nonneg _)]
  refine ⟨hi,squeeze_zero (g := fun n => K*∫ x, logDetGap (A x) (C n x) ∂μ)
    (fun n => integral_nonneg fun x => frobSq_nonneg _) ?_ ?_⟩
  · intro n
    calc
      _ ≤ ∫ x, K*logDetGap (A x) (C n x) ∂μ :=
        integral_mono_ae (hi n) ((hint n).const_mul K) (hbound n)
      _ = _ := integral_const_mul _ _
  · simpa using hlim.const_mul K

end Submission.Obl.Root.MeasuredLogDetConvergence
