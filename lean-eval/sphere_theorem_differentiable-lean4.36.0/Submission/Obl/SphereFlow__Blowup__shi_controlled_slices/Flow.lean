import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Intrinsic
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.NormalizedCoordinates

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Shi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The test-field hypotheses supply the classical flow used by the curvature estimates. -/
theorem flow_of_tests
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ)
    (hg : MetricTests g (Ico 0 T)) (hD : ConnectionTests g D (Ico 0 T))
    (hev : RicciTests g D (Ico 0 T)) :
    ∃ R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, Shi.Flow T g D R := by
  obtain ⟨R, hR⟩ := exists_flow_curvature g D (Ico 0 T) hg hD
  refine ⟨R, ?_⟩
  exact
    { sm := metric_contMDiffOn_of_tests g (Ico 0 T) hg
      cs := fun t ht => connection_slice_of_tests g D (Ico 0 T) hg hD ht
      tor := fun t ht => (hD t ht).1
      met := fun t ht => (hD t ht).2
      curv := hR
      ev := fun t ht x v => ricci_derivative_of_tests g D (Ico 0 T) hev R hR ht x v v }

/-- Coordinates can be chosen orthonormal for the metric at any given point and time. -/
theorem exists_normal_coordinates
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (t : ℝ) (q : M) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ i j, gco b g q i j (t, extChartAt I q q) = if i = j then 1 else 0 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I q)
  have he : ∀ i j, metricAt (g t) q (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    change inner ℝ (e i) (e j) = _
    exact orthonormal_iff_ite.mp e.orthonormal i j
  refine ⟨normalizedCoordinateBasis (I := I) (metricAt (g t) q) q e he, ?_⟩
  intro i j
  rw [gco_eq_frame _ g q t (mem_chart_source H q), frameBasis_apply, frameBasis_apply,
    normalizedCoordinateBasis_frame (I := I) (metricAt (g t) q) q e he i,
    normalizedCoordinateBasis_frame (I := I) (metricAt (g t) q) q e he j]
  exact he i j

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
