import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PartialChart
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskChart

open Set Filter Bundle VectorField CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (SurfaceFrame frameConnection contMDiffOn_frameConnection_apply frameConnection_curvature partialChartField contMDiffOn_partialChartField partialChartField_commute fderiv_comp_partialChart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem disk_connection_curl
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (hdim : Module.finrank ℝ E = 2) (hmet : IsMetricCompatible cov)
    (φ : PartialDiffeomorph (modelWithCornersSelf ℝ (ℝ × ℝ)) I (ℝ × ℝ) M ∞)
    (s : SurfaceFrame (I := I) φ.target) {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    let P := partialChartField φ ((1, 0) : ℝ × ℝ)
    let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
    fderiv ℝ ((fun x => frameConnection cov s x (Q x)) ∘ φ) p (1, 0) -
      fderiv ℝ ((fun x => frameConnection cov s x (P x)) ∘ φ) p (0, 1) =
      inner ℝ (curv cov P Q s.first (φ p)) (s.second (φ p)) := by
  intro P Q
  have hP := contMDiffOn_partialChartField φ ((1, 0) : ℝ × ℝ)
  have hQ := contMDiffOn_partialChartField φ ((0, 1) : ℝ × ℝ)
  have hωP := contMDiffOn_frameConnection_apply cov φ.open_target s hP
  have hωQ := contMDiffOn_frameConnection_apply cov φ.open_target s hQ
  have hx := φ.map_source hp
  rw [fderiv_comp_partialChart φ hp
    ((hωQ.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)),
    fderiv_comp_partialChart φ hp
      ((hωP.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp))]
  have h := frameConnection_curvature cov hdim hmet φ.open_target s hP hQ hx
  rw [partialChartField_commute φ _ _ hx] at h
  simpa only [frameConnection, map_zero, inner_zero_left, sub_zero] using h

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
