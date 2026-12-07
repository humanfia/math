import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCoordinateJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricBounds

/-! Zeroth-order bounds on the metric in fixed coordinates. -/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

variable (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
    (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
    (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))


set_option synthInstance.maxHeartbeats 80000 in
include hsm in
/-- Uniform comparison with the initial metric gives a bound on the coordinate
bilinear form on every compact subset of a chart. -/
theorem bounded_normalized_chartMetricForm (hT : 0 < T)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      (4 * (T - t))⁻¹ * (g t).inner x v v ≤ C * (g 0).inner x v v)
    (x : M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target) :
    EndpointJet.Bounded T K (fun t z => (4 * (T - t))⁻¹ • chartMetricForm (g t) x z) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hc : ContinuousOn (chartMetricForm (g 0) x) K :=
    (chartMetricForm_contDiffOn T g hsm ⟨le_rfl, hT⟩ x).continuousOn.mono hKU
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => ‖chartMetricForm (g 0) x z‖) hc.norm
  simp only [norm_norm] at hD
  refine ⟨C * |D|, mul_nonneg hC (abs_nonneg D), ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht z hz
  let p := (4 * (T - t))⁻¹ • chartMetricForm (g t) x z
  apply norm_bilinear_le_of_quadratic_bound p
  · intro u v
    change (4 * (T - t))⁻¹ * (g t).inner _ (frameMap I x _ u) (frameMap I x _ v) =
      (4 * (T - t))⁻¹ * (g t).inner _ (frameMap I x _ v) (frameMap I x _ u)
    rw [(g t).symm]
  · intro u
    change 0 ≤ (4 * (T - t))⁻¹ * (g t).inner _ (frameMap I x _ u) (frameMap I x _ u)
    exact mul_nonneg (inv_nonneg.mpr (by linarith [ht.2]))
      (((g t).toCore _).re_inner_nonneg _)
  · positivity
  · intro u
    have hn : ‖chartMetricForm (g 0) x z‖ ≤ |D| := (hD z hz).trans (le_abs_self D)
    calc
      p u u ≤ C * chartMetricForm (g 0) x z u u := hupper t ⟨ht.1.le, ht.2⟩ _ _
      _ ≤ C * (‖chartMetricForm (g 0) x z‖ * ‖u‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((chartMetricForm (g 0) x z).le_opNorm₂ u u)) hC
      _ ≤ C * (|D| * ‖u‖ * ‖u‖) := by gcongr
      _ = (C * |D|) * ‖u‖ ^ 2 := by ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
