/- Adapted from this workspace's o113/x0269, commit 71317c141f8133f7d9c01c6ca76bb1125fede697. -/
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricJet
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Chart

/-!
# Quadratic normal coordinates for the actual manifold metric

Apply the metric-jet construction to the metric in an existing chart. The
resulting map is injective into the manifold on an open neighborhood, and the
pulled-back coordinate metric has vanishing first derivatives at its center.
-/

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

noncomputable local instance SurfaceCoordinates_local_1 : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance SurfaceCoordinates_local_2 : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance SurfaceCoordinates_local_3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance SurfaceCoordinates_local_4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Every point has a regular quadratic chart correction whose pullback
metric coefficients have zero first derivative. -/
theorem exists_normal_chart_metric (x₀ : M) :
    ∃ (Ψ : E → E) (U : Set E),
      ContDiff ℝ (∞ : ℕ∞ω) Ψ ∧ Ψ 0 = 0 ∧
      HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E) 0 ∧
      IsOpen U ∧ (0 : E) ∈ U ∧
      (∀ z ∈ U, extChartAt I x₀ x₀ + Ψ z ∈ (extChartAt I x₀).target) ∧
      InjOn (fun z => (extChartAt I x₀).symm (extChartAt I x₀ x₀ + Ψ z)) U ∧
      (∀ z ∈ U, Function.Injective (fderiv ℝ Ψ z)) ∧
      ∀ a b, HasFDerivAt
        (fun z => Gc I x₀ (extChartAt I x₀ x₀ + Ψ z)
          (fderiv ℝ Ψ z a) (fderiv ℝ Ψ z b)) (0 : E →L[ℝ] ℝ) 0 := by
  let φ := extChartAt I x₀
  let G : E → E →L[ℝ] E →L[ℝ] ℝ := fun z => Gc I x₀ (φ x₀ + z)
  have hx : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have hG : DifferentiableAt ℝ G 0 := by
    have hbase : DifferentiableAt ℝ (Gc I x₀) (φ x₀ + 0) := by
      simpa only [add_zero] using (Gc_differentiableAt (I := I) (x₀ := x₀) hx)
    exact hbase.comp 0
      ((differentiableAt_const (φ x₀)).add differentiableAt_id)
  have hinv : (G 0).IsInvertible := by
    simpa only [G, add_zero, Gc, φ, extChartAt_to_inv] using
      Submission.Obl.SphereFlow__connection_regularity.metricInCoordinates_isInvertible
        (trivializationAt E (TangentSpace I : M → Type _) x₀)
        (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hsym : ∀ᶠ z in 𝓝 (0 : E), ∀ a b, G z a b = G z b a := by
    exact Eventually.of_forall fun z a b => by
      simp only [G, Gc_apply]
      exact real_inner_comm _ _
  have htarget : {z : E | φ x₀ + z ∈ φ.target} ∈ 𝓝 (0 : E) := by
    exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by
        change φ.target ∈ 𝓝 (φ x₀ + (0 : E))
        rw [add_zero]
        exact (isOpen_extChartAt_target x₀).mem_nhds hx)
  obtain ⟨Ψ, U, hΨ, hΨ0, hD, hUo, hU0, hΨi, hΨU, hDi, hmetric⟩ :=
    exists_metric_normal_coordinates hG hinv hsym htarget
  refine ⟨Ψ, U, hΨ, hΨ0, hD, hUo, hU0, hΨU, ?_, hDi, hmetric⟩
  intro a ha b hb hab
  apply hΨi ha hb
  exact add_left_cancel (φ.symm.injOn (hΨU ha) (hΨU hb) hab)

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
