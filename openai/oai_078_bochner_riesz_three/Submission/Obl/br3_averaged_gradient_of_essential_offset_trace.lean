import Mathlib
import ChallengeDeps
import Submission.Obl.br3_affine_subsequence_of_averaged_gradient.Selection
set_option linter.unusedVariables false

/-!
# `Submission.br3_averaged_gradient_of_essential_offset_trace`

Positive dilations preserve null sets and carry bounded cone pieces into
small offset balls. Fubini converts the essential offset estimate into a
bound for the averaged gradient error.
-/

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Topology NNReal ENNReal

namespace Submission.Obl.br3_averaged_gradient_of_essential_offset_trace

/-- Positive dilation pulls an essential offset estimate back to a bounded
piece of a measurable cone. -/
theorem ae_dilate_cone {m : ℕ} {C : Set (Fin m → ℝ)} (hC : MeasurableSet C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ ξ ∈ C, t • ξ ∈ C)
    {R δ h : ℝ} (hh : 0 < h) (hRδ : h * R < δ)
    {p : (Fin m → ℝ) → Prop}
    (hp : ∀ᵐ η ∂volume.restrict (C ∩ ball 0 δ), p η) :
    ∀ᵐ ξ ∂volume.restrict (C ∩ closedBall 0 R), p (h • ξ) := by
  have hp' := (quasiMeasurePreserving_smul
    (volume : Measure (Fin m → ℝ)) hh.ne').ae (ae_imp_of_ae_restrict hp)
  rw [ae_restrict_iff' (hC.inter measurableSet_closedBall)]
  filter_upwards [hp'] with ξ hξ hξD
  apply hξ
  refine ⟨hcone h hh.le ξ hξD.1, ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξD.2) hh.le).trans_lt hRδ

end Submission.Obl.br3_averaged_gradient_of_essential_offset_trace

theorem Submission.br3_averaged_gradient_of_essential_offset_trace : ∀ m:ℕ,∀ C:Set (Fin m → ℝ),MeasurableSet C → (∀ t:ℝ,0 ≤ t → ∀ ξ ∈ C,t • ξ ∈ C) → ∀ (K:NNReal) (f:(Fin m → ℝ) → ℝ),LipschitzWith K f → ∀ (W:Set (ℝ × ℝ)) (P:(ℝ × ℝ) → Fin m → ℝ),Continuous P → ∀ d:Fin m → ℝ,(∀ α,0 ≤ d α) → ∀ A:Fin m → (ℝ × ℝ) → ℝ,(∀ α,Measurable (A α)) → (∀ α q,0 ≤ A α q ∧ A α q ≤ d α) → (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∀ ε:ℝ,0 < ε → ∃ δ:ℝ,0 < δ ∧ (∀ᵐ η ∂MeasureTheory.volume.restrict (C ∩ Metric.ball 0 δ),(∫ q in Q,∑ α:Fin m,|(fderiv ℝ f (P q+η)) (Pi.single α 1)-A α q|) ≤ ε)) → (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∀ R:ℝ,0 < R → Filter.Tendsto (fun h:ℝ => ∫ q in Q,∫ ξ in C ∩ Metric.closedBall 0 R,∑ α:Fin m,|(fderiv ℝ f (P q+h • ξ)) (Pi.single α 1)-A α q|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0:ℝ))) := by
  intro m C hC hcone K f hf W P hP d hd A hA hbound htrace Q hQ hQW R hR
  let D : Set (Fin m → ℝ) := C ∩ closedBall 0 R
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa using hQ.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict D) := ⟨by
    simpa using (measure_mono (show D ⊆ closedBall 0 R from inter_subset_right)).trans_lt
      measure_closedBall_lt_top⟩
  let B : ℝ := ∑ α : Fin m, ((K : ℝ) + |d α|)
  let E := Submission.Obl.br3_affine_subsequence_of_averaged_gradient.gradientError f P A
  have hE_nonneg (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) : 0 ≤ E h q ξ :=
    Submission.Obl.br3_affine_subsequence_of_averaged_gradient.gradientError_nonneg f P A h q ξ
  have hE_int (h : ℝ) : Integrable (Function.uncurry (E h))
      ((volume.restrict Q).prod (volume.restrict D)) := by
    refine (integrable_const B).mono'
      (Submission.Obl.br3_affine_subsequence_of_averaged_gradient.gradientError_measurable
        f hP hA h).aestronglyMeasurable ?_
    filter_upwards [] with z
    change ‖E h z.1 z.2‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (hE_nonneg h z.1 z.2)]
    exact Submission.Obl.br3_affine_subsequence_of_averaged_gradient.gradientError_le
      hf P hbound h z.1 z.2
  change Tendsto (fun h : ℝ => ∫ q in Q, ∫ ξ in D, E h q ξ)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let v : ℝ := volume.real D
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hv1 : 0 < v + 1 := by positivity
  have hε' : 0 < ε / (v + 1) := div_pos hε hv1
  obtain ⟨δ, hδ, hδtrace⟩ := htrace Q hQ hQW (ε / (v + 1)) hε'
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < δ / R :=
    (eventually_lt_nhds (div_pos hδ hR)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hpos
  have hpos' : 0 < h := hpos
  have hRδ : h * R < δ := (lt_div_iff₀ hR).mp hh
  have hPull := Submission.Obl.br3_averaged_gradient_of_essential_offset_trace.ae_dilate_cone
    hC hcone hpos' hRδ hδtrace
  change ∀ᵐ ξ ∂volume.restrict D, (∫ q in Q, E h q ξ) ≤ ε / (v + 1) at hPull
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun q => integral_nonneg (hE_nonneg h q))]
  rw [integral_integral_swap (hE_int h)]
  calc
    (∫ ξ in D, ∫ q in Q, E h q ξ) ≤ ∫ _ξ in D, ε / (v + 1) :=
      integral_mono_of_nonneg (Eventually.of_forall fun ξ => integral_nonneg fun q =>
        hE_nonneg h q ξ) (integrable_const _) hPull
    _ = ε / (v + 1) * v := by simp [v, smul_eq_mul, mul_comm]
    _ < ε / (v + 1) * (v + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
    _ = ε := div_mul_cancel₀ ε hv1.ne'
