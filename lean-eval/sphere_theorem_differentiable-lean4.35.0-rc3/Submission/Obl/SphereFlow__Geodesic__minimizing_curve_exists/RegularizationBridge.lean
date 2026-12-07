import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalManifoldRegularity
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.GlobalManifoldRegularity
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Reduction

open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The continuous metric segment has a global smooth unit-speed representative for the
explicit weakly smooth metric in the frozen theorem. -/
theorem regularize_metric_segment
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    {L : ℝ} {γ : ℝ → M} (hL : 0 < L) (hγ : Continuous γ)
    (hd : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      metricEDist h (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ EqOn c γ (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, h.inner (c t)
        (mfderiv 𝓘(ℝ, ℝ) I c t 1) (mfderiv 𝓘(ℝ, ℝ) I c t 1) = 1 := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨h.inner, Submission.SphereFlow.metric_regularity h hh, fun _ _ _ => rfl⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    continuousBundle_of_weak h hh
  letI : MetricSpace M := metricSpaceOfRiemannian I M
  letI : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hd' : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      dist (γ s) (γ t) = |s - t| := by
    intro s hs t ht
    change (metricEDist h (γ s) (γ t)).toReal = _
    rw [hd s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)]
  apply exists_global_unit_of_local h hL
  intro τ hτ
  obtain ⟨a, b, ha, hab, hb, hτab, hn, c, hc, heq, hunit⟩ :=
    ManifoldChart.exists_local_smooth_unit_representative (I := I) hL hγ hd' hτ
  refine ⟨a, b, ha, hab, hb, hτab, hn, c, hc, heq, ?_⟩
  exact hunit

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
