/- Adapted from same-tree o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorNormGeometry

/-! A fixed coordinate basis orthonormal at one chosen point. -/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_orthonormal_basis_of_posDef {n : ℕ} (hn : Module.finrank ℝ E = n)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGs : ∀ v w, G v w = G w v)
    (hGp : ∀ v, v ≠ 0 → 0 < G v v) :
    ∃ b : Module.Basis (Fin n) ℝ E, ∀ i j, G (b i) (b j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hn G hGs hGp
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hh := congrArg (G (e j)) ha
    simpa [map_sum, map_smul, he] using hh
  let b := basisOfLinearIndependentOfCardEqFinrank' e hli (by simp [hn])
  have hb : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  exact ⟨b, by simpa only [hb] using he⟩

variable [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

lemma exists_chart_orthonormal_basis {n : ℕ} (hn : Module.finrank ℝ E = n)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    ∃ b : Module.Basis (Fin n) ℝ E, ∀ i j, chartMetricForm g x z (b i) (b j) = if i = j then 1 else 0 := by
  have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := mem_source_of_mem_target hz
  apply exists_orthonormal_basis_of_posDef hn (bil (chartMetricForm g x z))
  · intro u v
    exact g.symm _ _ _
  · intro v hv
    apply g.pos _
    rw [← frameEquiv_apply (I := I) x _ hq]
    simpa only [map_zero] using (frameEquiv (I := I) x _ hq).injective.ne hv

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
