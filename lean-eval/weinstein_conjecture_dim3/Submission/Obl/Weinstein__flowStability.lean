import Submission.Lib.IntegralCurveStability

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Filter Topology
open scoped ContDiff Manifold

namespace Submission.Weinstein

theorem flowStability (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    (X : SmoothVectorField I (M := M)) (V : ℕ → SmoothVectorField I (M := M))
    (φ : Flow ℝ M) (ψ : ℕ → Flow ℝ M)
    (hφ : ∀ x : M, IsMIntegralCurve (fun t ↦ φ t x) X)
    (hψ : ∀ (n : ℕ) (x : M), IsMIntegralCurve (fun t ↦ ψ n t x) (V n))
    (hV : Tendsto (fun n ↦ Lib.ReebDynamics.sectionMap I M (V n)) atTop
      (𝓝 (Lib.ReebDynamics.sectionMap I M X)))
    (p : ℕ → ℝ × M) (q : ℝ × M) (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n ↦ ψ n (p n).1 (p n).2) atTop (𝓝 (φ q.1 q.2)) := by
  apply Lib.IntegralCurveStability.integralCurve_tendsto_of_sectionMap_tendsto hV
    (fun n ↦ hψ n (p n).2) (hφ q.2) _ (continuous_fst.continuousAt.tendsto.comp hp)
  simpa only [Flow.map_zero_apply, Function.comp_def] using (continuous_snd.tendsto q).comp hp

end Submission.Weinstein
