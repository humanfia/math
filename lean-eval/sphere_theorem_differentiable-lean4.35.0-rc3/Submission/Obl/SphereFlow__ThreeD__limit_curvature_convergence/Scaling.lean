import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Coordinates
import Submission.Obl.SphereFlow__normalize_curvature
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Metric

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence

open Submission.Obl.SphereFlow__normalize_curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma pairing_smooth (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : MetricSmooth g) {X Y : (x : M) → TangentSpace I x}
    (hX : FieldSmooth X) (hY : FieldSmooth Y) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => g.inner x (X x) (Y x)) := by
  intro x
  have hh : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (g.inner y (X y) (Y y))) x :=
    (hg x).clm_bundle_apply₂ (hX x) (hY x)
  simp only [contMDiffAt_totalSpace] at hh
  exact hh.2

lemma rescale_smooth (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : MetricSmooth g) (a : ℝ) (ha : 0 < a) :
    MetricSmooth (rescaleMetric g (fun _ => a) (fun _ => ha)) := by
  apply Submission.SphereFlow.metric_regularity
  intro X Y hX hY
  exact contMDiff_const.mul (pairing_smooth g hg hX hY)

lemma rescale_compatible (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : MetricSmooth g) (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) c) (a : ℝ) (ha : 0 < a) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (rescaleMetric g (fun _ => a) (fun _ => ha))) c := by
  intro X Y hX hY x v
  change mvfderiv I (fun y => a * g.inner y (X y) (Y y)) x v =
    a * g.inner x (c X x v) (Y x) + a * g.inner x (X x) (c Y x v)
  have hdg := ((pairing_smooth g hg hX hY) x).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_mul mdifferentiableAt_const hdg, mvfderiv_const]
  simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
  have hm : mvfderiv I (fun y => g.inner y (X y) (Y y)) x v =
      g.inner x (c X x v) (Y x) + g.inner x (X x) (c Y x v) := hmet X Y hX hY x v
  rw [hm]
  ring

end Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
