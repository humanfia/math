import Mathlib
import Submission.Vendor.LeanPool.RellichKondrachov.Geometry.Manifold.Riemannian.ChartLocalLipschitzForward

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold
open scoped Manifold ContDiff Topology NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T3Space M]

/-- A metric segment has locally Lipschitz chart coordinates, including one-sided
neighborhoods of its endpoints. No differentiability of the segment is assumed. -/
theorem metric_segment_lipschitz_in_chart
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < δ ∧
      (∀ t ∈ Icc a b ∩ Metric.ball t₀ δ, γ t ∈ (chartAt H (γ t₀)).source) ∧
      LipschitzOnWith C (fun t => extChartAt I (γ t₀) (γ t)) (Icc a b ∩ Metric.ball t₀ δ) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := .ofRiemannianMetric I M
  letI : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  obtain ⟨C, _hC, r, hr, hchart⟩ :=
    RellichKondrachov.Geometry.Manifold.Riemannian.lipschitzOnWith_extChartAt_ofRiemannianMetric
      I (γ t₀)
  obtain ⟨ρ, hρ, hsource⟩ := setOfPred_riemannianEDist_lt_subset_nhds I
    (chart_source_mem_nhds H (γ t₀))
  have hδ : 0 < ((min r ρ : ℝ≥0) : ℝ) := by exact_mod_cast lt_min hr hρ
  have hnear : ∀ t ∈ Icc a b ∩ Metric.ball t₀ (min r ρ : ℝ≥0),
      riemannianEDist I (γ t₀) (γ t) < (min r ρ : ℝ≥0) := by
    intro t ht
    rw [hseg t₀ ht₀ t ht.1]
    have ht' : |t₀ - t| < ((min r ρ : ℝ≥0) : ℝ) := by
      simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using ht.2
    simpa only [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_lt_ofReal_iff hδ).mpr ht'
  have hγlip : LipschitzOnWith 1 γ (Icc a b) := by
    intro s hs t ht
    rw [IsRiemannianManifold.out (I := I), hseg s hs t ht]
    simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, le_refl]
  refine ⟨C, min r ρ, hδ, ?_, ?_⟩
  · intro t ht
    apply hsource
    exact (hnear t ht).trans_le (by exact_mod_cast min_le_right r ρ)
  · have hmaps : MapsTo γ (Icc a b ∩ Metric.ball t₀ (min r ρ : ℝ≥0))
        {y | riemannianEDist I (γ t₀) y < (r : ℝ≥0∞)} := by
      intro t ht
      exact (hnear t ht).trans_le (by exact_mod_cast min_le_left r ρ)
    simpa only [mul_one, NNReal.coe_min, Function.comp_def] using
      hchart.comp (hγlip.mono inter_subset_left) hmaps

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
