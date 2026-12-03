import Submission.Obl.Root.LogDetConvergence

open MeasureTheory Filter Topology

namespace Submission.Obl.Root

/-- A nonnegative compact cutoff transfers the log-determinant gap estimate to
any measurable set on which the cutoff is one. -/
theorem local_frobSq_limit_of_cutoff_gap
    {E α ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {l : Filter α} {A : E → Matrix ι ι ℝ} {C : α → E → Matrix ι ι ℝ}
    {η : E → ℝ} {S : Set E} {M N : ℝ}
    (hA : ∀ x, (A x).PosDef) (hC : ∀ n x, (C n x).PosDef)
    (hAc : Continuous A) (hCc : ∀ n, Continuous (C n))
    (hgapc : ∀ n, Continuous (fun x => logDetGap (A x) (C n x)))
    (htrace : ∀ x, (A x).trace ≤ N)
    (hrelative : ∀ n x, ((A x)⁻¹ * C n x).trace ≤ M)
    (hη : Continuous η) (hηc : HasCompactSupport η) (hη0 : ∀ x, 0 ≤ η x)
    (hηone : ∀ x ∈ S, η x = 1) (hS : MeasurableSet S)
    (hlim : Tendsto (fun n => ∫ x, η x * logDetGap (A x) (C n x) ∂μ) l (𝓝 0)) :
    (∀ n, IntegrableOn (fun x => frobSq (C n x - A x)) S μ) ∧
      Tendsto (fun n => ∫ x in S, frobSq (C n x - A x) ∂μ) l (𝓝 0) := by
  let K : ℝ := 4 * (1 + M) * N ^ 2
  have hi (n) : Integrable (fun x => η x * frobSq (C n x - A x)) μ :=
    (hη.mul (continuous_frobSq.comp ((hCc n).sub hAc))).integrable_of_hasCompactSupport
      hηc.mul_right
  have hig (n) : Integrable (fun x => η x * logDetGap (A x) (C n x)) μ :=
    (hη.mul (hgapc n)).integrable_of_hasCompactSupport hηc.mul_right
  have hSae : ∀ᵐ x ∂μ.restrict S, η x = 1 :=
    (ae_restrict_mem hS).mono (fun x hx => hηone x hx)
  have hiS (n) : IntegrableOn (fun x => frobSq (C n x - A x)) S μ := by
    apply (hi n).restrict.congr
    filter_upwards [hSae] with x hx
    rw [hx, one_mul]
  have hupper (n) : (∫ x in S, frobSq (C n x - A x) ∂μ) ≤
      K * ∫ x, η x * logDetGap (A x) (C n x) ∂μ := by
    calc
      _ = ∫ x in S, η x * frobSq (C n x - A x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hSae] with x hx
        rw [hx, one_mul]
      _ ≤ ∫ x, η x * frobSq (C n x - A x) ∂μ :=
        setIntegral_le_integral (hi n)
          (Filter.Eventually.of_forall fun x => mul_nonneg (hη0 x) (frobSq_nonneg _))
      _ ≤ ∫ x, K * (η x * logDetGap (A x) (C n x)) ∂μ := by
        apply integral_mono (hi n) ((hig n).const_mul K)
        intro x
        have h := mul_le_mul_of_nonneg_left
          (log_det_tangent_gap_controls_frob_uniform (hA x) (hC n x) (htrace x) (hrelative n x))
          (hη0 x)
        change η x * frobSq (C n x - A x) ≤ η x * (K * logDetGap (A x) (C n x)) at h
        calc
          _ ≤ η x * (K * logDetGap (A x) (C n x)) := h
          _ = K * (η x * logDetGap (A x) (C n x)) := by ring
      _ = _ := integral_const_mul _ _
  refine ⟨hiS, squeeze_zero (fun n => integral_nonneg fun x => frobSq_nonneg _) hupper ?_⟩
  simpa using hlim.const_mul K

end Submission.Obl.Root
