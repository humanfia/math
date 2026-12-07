/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Smooth

/-!
# From metric coefficients to the frozen test-field chart jets

A coordinate metric is a continuous bilinear form on the fixed model space.
Bounds on its jets give the exact test-field pairing bounds required by the
convergence reduction, after restricting to a compact ball in the chart.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

/-- The metric pulled back to the fixed coordinate frame, as a bilinear map. -/
noncomputable def chartMetricForm
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (g.inner ((extChartAt I x).symm z)
        (frameMap I x ((extChartAt I x).symm z) u)).comp
          (frameMap I x ((extChartAt I x).symm z))
      map_add' := by
        intro u v
        ext w
        change g.inner _ (frameMap I x _ (u + v)) (frameMap I x _ w) =
          g.inner _ (frameMap I x _ u) (frameMap I x _ w) +
          g.inner _ (frameMap I x _ v) (frameMap I x _ w)
        rw [map_add, map_add, add_apply]
      map_smul' := by
        intro a u
        ext w
        change g.inner _ (frameMap I x _ (a • u)) (frameMap I x _ w) =
          a • g.inner _ (frameMap I x _ u) (frameMap I x _ w)
        simp only [map_smul, smul_apply, RingHom.id_apply] }

/-- The coordinates of a vector field in the fixed tangent trivialization. -/
noncomputable def chartVector (X : (y : M) → TangentSpace I y) (x : M) (z : E) : E :=
  ((trivializationAt E (TangentSpace I : M → Type _) x)
    ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2

lemma chartVector_contDiffOn (X : (y : M) → TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => Bundle.TotalSpace.mk' E y (X y))) (x : M) :
    ContDiffOn ℝ ∞ (chartVector X x) (extChartAt I x).target := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hcoords : ContMDiffOn I (modelWithCornersSelf ℝ E) ∞
      (fun y => (e ⟨y, X y⟩).2) e.baseSet := by
    intro y hy
    exact (e.contMDiffWithinAt_section e.baseSet hy).mp (hX y).contMDiffWithinAt
  apply contMDiffOn_iff_contDiffOn.mp
  apply hcoords.comp (contMDiffOn_extChartAt_symm x)
  intro z hz
  have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  exact mem_baseSet_of_mem_chart hq

lemma frameMap_chartVector (X : (y : M) → TangentSpace I y) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    frameMap I x ((extChartAt I x).symm z) (chartVector X x z) =
      X ((extChartAt I x).symm z) := by
  have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  have hb := mem_baseSet_of_mem_chart (I := I) hq
  simp only [frameMap, chartVector, Trivialization.symmL_apply _ hb,
    Trivialization.symm_apply_apply_mk _ hb]

lemma chartMetricForm_chartVectors
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (X Y : (y : M) → TangentSpace I y) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    chartMetricForm g x z (chartVector X x z) (chartVector Y x z) =
      g.inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
        (Y ((extChartAt I x).symm z)) := by
  change g.inner _ (frameMap I x _ (chartVector X x z))
    (frameMap I x _ (chartVector Y x z)) = _
  rw [frameMap_chartVector X x hz, frameMap_chartVector Y x hz]


end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
