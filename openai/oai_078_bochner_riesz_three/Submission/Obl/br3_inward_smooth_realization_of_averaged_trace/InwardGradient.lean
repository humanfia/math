import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.Approximants
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.ScaledKernel
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.GradientError

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Set Filter Topology

/-- At a fixed scale, the translated normalized kernel only sees a fixed bounded cone piece. -/
theorem inwardKernel_support {n : ℕ} {c : Fin n → ℝ} {E : Finset (Fin n × Fin n)}
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hball : Metric.ball (Pi.single (Fin.last n) (1 : ℝ)) r ⊆ cone c E)
    (l : ℕ) (ξ : Space n)
    (hξ : (inwardKernel r hr l).normed volume
      (inwardScale l • (Pi.single (Fin.last n) 1 - ξ)) ≠ 0) :
    ξ ∈ cone c E ∩ Metric.closedBall 0 2 := by
  let e : Space n := Pi.single (Fin.last n) 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have ht := inwardScale_pos l
  have hy : inwardScale l • (e - ξ) ∈
      Function.support ((inwardKernel (n := n) r hr l).normed volume) := hξ
  rw [(inwardKernel r hr l).support_normed_eq, Metric.mem_ball, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hy
  change inwardScale l * ‖e - ξ‖ < inwardScale l * r / 4 at hy
  have hdist : ‖ξ - e‖ < r / 4 := by
    rw [norm_sub_rev]
    by_contra hn
    have hp := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ht.le
    nlinarith only [hy, hp]
  refine ⟨hball ?_, ?_⟩
  · apply Metric.mem_ball.mpr
    exact hdist.trans (by linarith)
  · apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    have hb : ‖ξ‖ ≤ ‖ξ - e‖ + 1 := by
      simpa only [sub_add_cancel, he] using norm_add_le (ξ - e) e
    linarith

/-- The canonical inward smoothing's coordinate error is controlled by the averaged error. -/
theorem inward_component_error_le_average {n : ℕ} {c : Fin n → ℝ}
    {E : Finset (Fin n × Fin n)} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hball : Metric.ball (Pi.single (Fin.last n) (1 : ℝ)) r ⊆ cone c E)
    {K : NNReal} {f : Space n → ℝ} (hf : LipschitzWith K f)
    {A : Fin (n + 1) → (ℝ × ℝ) → ℝ} {d : Fin (n + 1) → ℝ}
    (hAm : ∀ α, Measurable (A α)) (hA : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (l : ℕ) (q : ℝ × ℝ) (α : Fin (n + 1)) :
    |fderiv ℝ (inwardApproximation r hr f l) (plane c q) (Pi.single α 1) - A α q| ≤
      ((r / 4) ^ (n + 1))⁻¹ *
        ∫ ξ in cone c E ∩ Metric.closedBall 0 2,
          gradientError f A (plane c) (inwardScale l) q ξ := by
  let φ := inwardKernel (n := n) r hr l
  let t := inwardScale l
  let e : Space n := Pi.single (Fin.last n) 1
  let S := cone c E ∩ Metric.closedBall (0 : Space n) 2
  let F : Space n → ℝ := fun z => fderiv ℝ f z (Pi.single α 1)
  have hF : Measurable F := measurable_fderiv_apply_const ℝ f (Pi.single α 1)
  have hFb (x : Space n) : ‖F x‖ ≤ (K : ℝ) := by
    simpa only [F, Pi.norm_single, norm_one, mul_one] using
      ((fderiv ℝ f x).le_opNorm (Pi.single α 1)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hS : MeasurableSet S := (isClosed_cone c E).measurableSet.inter measurableSet_closedBall
  have hSlt : volume S < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right)
    (isCompact_closedBall (0 : Space n) 2).measure_lt_top
  have hsumI := integrableOn_gradientError hf hAm hA (continuous_plane c).measurable hSlt t q
  have hsingleI : IntegrableOn (fun ξ => |F (plane c q + t • ξ) - A α q|) S := by
    have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSlt.ne
    apply (integrable_const ((K : ℝ) + d α)).mono'
    · have hm : Measurable (fun ξ : Space n => plane c q + t • ξ) := by fun_prop
      exact ((hF.comp hm).sub measurable_const).abs.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_abs]
        exact componentError_bound hf hA _ q α
  have hk (ξ : Space n) : t ^ Module.finrank ℝ (Space n) *
      φ.normed volume (t • (e - ξ)) ≤ ((r / 4) ^ (n + 1))⁻¹ := by
    have hb := scaled_normed_bump_bound φ (inwardScale_pos l) (div_pos hr (by norm_num : (0 : ℝ) < 8))
      (show φ.rIn = inwardScale l * (r / 8) by dsimp [φ, inwardKernel]; ring)
      (t • (e - ξ))
    convert hb using 1 <;> simp [Space, t] <;> congr 2 <;> ring
  have hs (ξ : Space n) : φ.normed volume (t • (e - ξ)) ≠ 0 → ξ ∈ S :=
    inwardKernel_support hr hr1 hball l ξ
  have hpoint := abs_smooth_shift_sub_le φ hF hFb (plane c q) e (inwardScale_pos l) (A α q)
    hS (by positivity : 0 ≤ ((r / 4) ^ (n + 1))⁻¹) hk hs hsingleI
  have hder : fderiv ℝ (inwardApproximation r hr f l) (plane c q) (Pi.single α 1) =
      smooth φ F (plane c q + t • e) := by
    change fderiv ℝ (fun z => smooth φ f (z + t • e)) (plane c q) (Pi.single α 1) = _
    rw [fderiv_comp_add_right]
    exact fderiv_smooth_eq φ hf _ _
  rw [hder]
  apply hpoint.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono hsingleI hsumI
  intro ξ
  change |fderiv ℝ f (plane c q + t • ξ) (Pi.single α 1) - A α q| ≤
    ∑ β : Fin (n + 1), |fderiv ℝ f (plane c q + t • ξ) (Pi.single β 1) - A β q|
  exact Finset.single_le_sum (fun β (_ : β ∈ Finset.univ) => abs_nonneg
    (fderiv ℝ f (plane c q + t • ξ) (Pi.single β 1) - A β q)) (Finset.mem_univ α)

/-- Averaged ambient convergence supplies plane-gradient convergence for this same field. -/
theorem tendsto_inward_gradient_of_average {n : ℕ} {c : Fin n → ℝ}
    {E : Finset (Fin n × Fin n)} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hball : Metric.ball (Pi.single (Fin.last n) (1 : ℝ)) r ⊆ cone c E)
    {K : NNReal} {f : Space n → ℝ} (hf : LipschitzWith K f)
    {A : Fin (n + 1) → (ℝ × ℝ) → ℝ} {d : Fin (n + 1) → ℝ}
    (hAm : ∀ α, Measurable (A α)) (hA : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (havg : Tendsto (fun h : ℝ => ∫ q in Q,
      ∫ ξ in cone c E ∩ Metric.closedBall 0 2, gradientError f A (plane c) h q ξ)
      (𝓝[>] 0) (𝓝 0)) (α : Fin (n + 1)) :
    Tendsto (fun l => ∫ q in Q,
      |fderiv ℝ (inwardApproximation r hr f l) (plane c q) (Pi.single α 1) - A α q|)
      atTop (𝓝 0) := by
  let B := ((r / 4) ^ (n + 1))⁻¹
  let S := cone c E ∩ Metric.closedBall (0 : Space n) 2
  have hSlt : volume S < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right)
    (isCompact_closedBall (0 : Space n) 2).measure_lt_top
  have ht0 : Tendsto inwardScale atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall inwardScale_pos⟩
  have hright : Tendsto (fun l => B * ∫ q in Q,
      ∫ ξ in S, gradientError f A (plane c) (inwardScale l) q ξ) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (havg.comp ht0)
  apply squeeze_zero (fun l => integral_nonneg fun q => abs_nonneg _) _ hright
  intro l
  calc
    _ ≤ ∫ q in Q, B * ∫ ξ in S, gradientError f A (plane c) (inwardScale l) q ξ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => abs_nonneg _)
        ((integrableOn_integral_gradientError hf hAm hA (continuous_plane c).measurable
          hSlt hQ.measure_lt_top (inwardScale l)).const_mul B)
      exact Filter.Eventually.of_forall fun q =>
        inward_component_error_le_average hr hr1 hball hf hAm hA l q α
    _ = _ := integral_const_mul _ _

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
