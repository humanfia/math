-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/Riemann.lean, DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/Ricci.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.CurvatureOperator.Defs
import Submission.DG.Geometry.Curvature.CurvatureOperator.Sections
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Curvature.Riemann.Defs
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Geometry.Curvature.Riemann.Ricci

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/Riemann.lean ======
section

open DifferentialGeometry.Geometry.Curvature



noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def chartRiemannLin (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun v := {
    toFun := fun w => {
      toFun := fun u =>
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                    chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)
      map_add' := fun u₁ u₂ => by
        classical
        have hrepr : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (u₁ + u₂) =
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u₁ + (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u₂ := map_add _ _ _
        simp only [hrepr]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [show ((((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u₁) i + ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u₂) i) *
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u₁) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) +
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u₂) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
        exact add_smul _ _ _
      map_smul' := fun c u => by
        classical
        have hrepr : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (c • u) =
            c • (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u := map_smul _ _ _
        simp only [hrepr]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [show (c * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
              c * (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
        exact mul_smul _ _ _
    }
    map_add' := fun w₁ w₂ => by
      classical
      ext u
      have hrepr : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (w₁ + w₂) =
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₁ + (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₂ := map_add _ _ _
      change (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (w₁ + w₂)) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
          (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₁) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) +
          (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₂) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
      simp only [hrepr]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [show (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₁) k + ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₂) k) *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₁) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) +
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w₂) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
      exact add_smul _ _ _
    map_smul' := fun c w => by
      classical
      ext u
      have hrepr : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (c • w) =
          c • (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w := map_smul _ _ _
      change (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (c • w)) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
          c • (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
      simp only [hrepr]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
              (c * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k) *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
            c * (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
      exact mul_smul _ _ _
  }
  map_add' := fun v₁ v₂ => by
    classical
    ext w u
    have hrepr : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂) =
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₁ + (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₂ := map_add _ _ _
    change (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂)) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
        (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₁) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) +
        (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₂) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
    simp only [hrepr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [show (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₁) j + ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₂) j) *
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
            chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
          (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₁) j *
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) +
          (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₂) j *
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
    exact add_smul _ _ _
  map_smul' := fun c v => by
    classical
    ext w u
    have hrepr : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (c • v) =
        c • (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v := map_smul _ _ _
    change (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (c • v)) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
        c • (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
    simp only [hrepr]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * (c * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j) *
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
            chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
          c * (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) j *
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
    exact mul_smul _ _ _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRiemannLin_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannLin (I := I) g x v w u =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) := rfl

def chartRiemannCLM (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let outer : TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I
    x :=
    { toFun := fun v =>
        let mid : TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
          { toFun := fun w =>
              LinearMap.toContinuousLinearMap (chartRiemannLin (I := I) g x v w)
            map_add' := fun w₁ w₂ => by
              ext u; change chartRiemannLin (I := I) g x v (w₁ + w₂) u = _
              rw [map_add]; rfl
            map_smul' := fun c w => by
              ext u; change chartRiemannLin (I := I) g x v (c • w) u = _
              rw [map_smul]; rfl }
        LinearMap.toContinuousLinearMap mid
      map_add' := fun v₁ v₂ => by
        ext w u
        change chartRiemannLin (I := I) g x (v₁ + v₂) w u = _
        rw [map_add]; rfl
      map_smul' := fun c v => by
        ext w u
        change chartRiemannLin (I := I) g x (c • v) w u = _
        rw [map_smul]; rfl }
  LinearMap.toContinuousLinearMap outer

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem chartRiemannCLM_apply_eq_chartRiemannLin
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v w u = chartRiemannLin (I := I) g x v w u := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRiemannCLM_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v w u =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) :=
  chartRiemannLin_apply (I := I) g x v w u

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chart_riemann_clm_model_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : E) :
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x
        (chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm v)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm w)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x).symm u)) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v j *
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l := by
  rw [chartRiemannCLM_apply]
  simp only [map_sum, map_smul, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_repr,
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma repr_basis_eq_kron (x : M) (a b' : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) a)) b' =
      (if a = b' then (1 : ℝ) else 0) :=
  Module.Basis.repr_self_apply _ _ _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRiemannCLM_basis_apply (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    chartRiemannCLM (I := I) g x
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g x i j k l (extChartAt I x x) •
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) := by
  classical
  rw [chartRiemannCLM_apply]
  have hkron :
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ∑ k' : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              (((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i)) i' *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)) j' *
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)) k' *
                  chartRiemannTensor (I := I) g x i' j' k' l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) =
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ∑ k' : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((if i = i' then (1 : ℝ) else 0) *
                  (if j = j' then (1 : ℝ) else 0) *
                  (if k = k' then (1 : ℝ) else 0) *
                  chartRiemannTensor (I := I) g x i' j' k' l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [repr_basis_eq_kron x, repr_basis_eq_kron x, repr_basis_eq_kron x]
  rw [hkron]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl (fun l _ => ?_)
        simp
      · intro k' _ hk_ne
        refine Finset.sum_eq_zero (fun l _ => ?_)
        have hkk' : ¬ k = k' := fun h => hk_ne h.symm
        simp only [hkk', ite_false, mul_zero, zero_mul, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · intro j' _ hj_ne
      refine Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l _ => ?_))
      have hjj' : ¬ j = j' := fun h => hj_ne h.symm
      simp only [hjj', ite_false, mul_zero, zero_mul, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · intro i' _ hi_ne
    refine Finset.sum_eq_zero (fun j' _ =>
      Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l _ => ?_)))
    have hii' : ¬ i = i' := fun h => hi_ne h.symm
    simp only [hii', ite_false, zero_mul, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRiemannCLM_repr_basis (g : SmoothRiemannianMetric I M) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
        (chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i))) l =
      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x) := by
  classical
  rw [chartRiemannCLM_basis_apply]
  rw [map_sum]
  rw [Finsupp.coe_finsetSum]
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single l]
  · rw [LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self_apply, smul_eq_mul, ite_eq_left rfl, mul_one]
  · intro l' _ hl_ne
    rw [LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self_apply, smul_eq_mul]
    have h_neg : ¬ l' = l := hl_ne
    rw [ite_eq_right h_neg, mul_zero]
  · intro hl; exact absurd (Finset.mem_univ _) hl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannCLM_antisymm_jk (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v w u = - chartRiemannCLM (I := I) g x w v u := by
  classical
  rw [chartRiemannCLM_apply, chartRiemannCLM_apply]
  have key : ∀ i j k l : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
          chartRiemannTensor (I := I) g x i k j l (extChartAt I x x)) •
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) =
      -(((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
          chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) := by
    intro i j k l
    rw [show chartRiemannTensor (I := I) g x i k j l (extChartAt I x x) =
          - chartRiemannTensor (I := I) g x i j k l (extChartAt I x x) from
        chartRiemannTensor_antisymm_jk (I := I) g x i k j l _]
    rw [show ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
            -chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
          -((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
    rw [neg_smul]
  have hRHS_to_neg_LHS :
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) =
      -(∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) := by
    have step1 : ∀ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
        -(∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) := by
      intro i
      rw [Finset.sum_comm
        (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
        (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
        (f := fun j k =>
          ∑ l : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
                (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))]
      rw [show ∑ k : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v k *
                      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) =
            ∑ j : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                      chartRiemannTensor (I := I) g x i k j l (extChartAt I x x)) •
                    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) from by
        rw [Finset.sum_comm]]
      rw [show ∑ j : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                      chartRiemannTensor (I := I) g x i k j l (extChartAt I x x)) •
                    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) =
            ∑ j : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  -(((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) from by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        refine Finset.sum_congr rfl (fun k _ => ?_)
        refine Finset.sum_congr rfl (fun l _ => ?_)
        exact key i j k l]
      simp only [Finset.sum_neg_distrib]
    rw [show (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v k *
                      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
          ∑ i : Fin (Module.finrank ℝ E),
            -(∑ j : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u i *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v j *
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
                      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact step1 i]
    simp only [Finset.sum_neg_distrib]
  rw [hRHS_to_neg_LHS]
  abel

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannCLM_basis_antisymm_jk (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    chartRiemannCLM (I := I) g x
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) =
      - chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) :=
  chartRiemannCLM_antisymm_jk (I := I) g x
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannCLM_diag (g : SmoothRiemannianMetric I M) (x : M)
    (v u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v v u = 0 := by
  have h : chartRiemannCLM (I := I) g x v v u = -chartRiemannCLM (I := I) g x v v u :=
    chartRiemannCLM_antisymm_jk (I := I) g x v v u
  set a := chartRiemannCLM (I := I) g x v v u with ha_def
  have h_add : a + a = 0 := by
    nth_rewrite 1 [h]
    rw [neg_add_cancel]
  have h_two_smul : (2 : ℝ) • a = a + a := by
    rw [show (2 : ℝ) = 1 + 1 from by norm_num, add_smul, one_smul]
  have h_smul_zero : (2 : ℝ) • a = 0 := h_two_smul.trans h_add
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h_smul_zero).resolve_left htwo

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemannOp_chartBasis_eq_riemannSec (g : SmoothRiemannianMetric I M) (x : M)
    {X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hX : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (X i)))
    (hXx : ∀ i, X i x = (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannOp (cov := LeviCivita (I := I) g) x
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) =
      riemannSec (LeviCivita (I := I) g) (X j) (X k) (X i) x := by
  rw [show ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j : TangentSpace I x) = X j x from (hXx j).symm,
      show ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k : TangentSpace I x) = X k x from (hXx k).symm,
      show ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i : TangentSpace I x) = X i x from (hXx i).symm]
  exact riemannOp_apply_smooth (cov := LeviCivita (I := I) g) (hX j) (hX k) (hX i)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem riemannSec_chartBasis_swap (g : SmoothRiemannianMetric I M) (x : M)
    (X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannSec (LeviCivita (I := I) g) (X j) (X k) (X i) x =
      - riemannSec (LeviCivita (I := I) g) (X k) (X j) (X i) x :=
  riemannSec_swap (cov := LeviCivita (I := I) g) (X j) (X k) (X i) x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem riemannSec_chartBasis_diag (g : SmoothRiemannianMetric I M) (x : M)
    (X : Π b : M, TangentSpace I b) (Z : Π b : M, TangentSpace I b) :
    riemannSec (LeviCivita (I := I) g) X X Z x = 0 :=
  riemannSec_self_eq_zero (cov := LeviCivita (I := I) g) X Z x

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemannOp_basis_antisymm_jk (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannOp (cov := LeviCivita (I := I) g) x
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) =
      - riemannOp (cov := LeviCivita (I := I) g) x
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j)
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i) :=
  riemannOp_swap (cov := LeviCivita (I := I) g) x
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) i)

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/Riemann.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/Ricci.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

noncomputable local instance tangentEndomorphismNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tangentEndomorphismNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tangentBilinearEndomorphismNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tangentBilinearEndomorphismNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tangentTrilinearEndomorphismNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tangentTrilinearEndomorphismNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.toNormedSpace

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def chartRiemannBasisIdentity (g : SmoothRiemannianMetric I M) (x : M) : Prop :=
  ∀ i j k l : Fin (Module.finrank ℝ E),
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
        (riemannOp (cov := LeviCivita (I := I) g) x
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))) l =
      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartRiemannBasisIdentity_iff (g : SmoothRiemannianMetric I M) (x : M) :
    chartRiemannBasisIdentity (I := I) g x ↔
      ∀ i j k : Fin (Module.finrank ℝ E),
        riemannOp (cov := LeviCivita (I := I) g) x
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) =
          chartRiemannCLM (I := I) g x
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) := by
  classical
  constructor
  · intro h i j k
    apply (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr.injective
    ext l
    rw [h i j k]
    rw [chartRiemannCLM_repr_basis (I := I) g x i j k l]
  · intro h i j k l
    rw [h i j k]
    rw [chartRiemannCLM_repr_basis (I := I) g x i j k l]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemannOp_eq_chartRiemannCLM_apply_of_basis_identity
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : chartRiemannBasisIdentity (I := I) g x)
    (v w u : TangentSpace I x) :
    riemannOp (cov := LeviCivita (I := I) g) x v w u =
      chartRiemannCLM (I := I) g x v w u := by
  classical
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x with hb_def
  have hbasis := (chartRiemannBasisIdentity_iff (I := I) g x).mp h
  have hv : v = ∑ j : Fin (Module.finrank ℝ E), b.repr v j • b j :=
    (Module.Basis.sum_repr b v).symm
  have hw : w = ∑ k : Fin (Module.finrank ℝ E), b.repr w k • b k :=
    (Module.Basis.sum_repr b w).symm
  have hu : u = ∑ i : Fin (Module.finrank ℝ E), b.repr u i • b i :=
    (Module.Basis.sum_repr b u).symm
  have hLHS : riemannOp (cov := LeviCivita (I := I) g) x v w u =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ∑ i : Fin (Module.finrank ℝ E),
          (b.repr v j * b.repr w k * b.repr u i) •
            riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) (b i) := by
    have h1 : riemannOp (cov := LeviCivita (I := I) g) x v =
        ∑ j : Fin (Module.finrank ℝ E),
          b.repr v j • riemannOp (cov := LeviCivita (I := I) g) x (b j) := by
      conv_lhs => rw [hv]
      set f : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
          riemannOp (cov := LeviCivita (I := I) g) x with hf_def
      change f (∑ j : Fin (Module.finrank ℝ E), b.repr v j • b j) =
          ∑ j : Fin (Module.finrank ℝ E), b.repr v j • f (b j)
      rw [map_sum f]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact f.map_smul (b.repr v j) (b j)
    have h2 : riemannOp (cov := LeviCivita (I := I) g) x v w =
        ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          (b.repr v j * b.repr w k) •
            riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) := by
      rw [h1, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_smul : (b.repr v j • riemannOp (cov := LeviCivita (I := I) g) x (b j)) w =
          b.repr v j • riemannOp (cov := LeviCivita (I := I) g) x (b j) w := rfl
      rw [h_smul]
      have h_inner : riemannOp (cov := LeviCivita (I := I) g) x (b j) w =
          ∑ k : Fin (Module.finrank ℝ E),
            b.repr w k • riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) := by
        conv_lhs => rw [hw]
        set f : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
          riemannOp (cov := LeviCivita (I := I) g) x (b j) with hf_def
        change f (∑ k : Fin (Module.finrank ℝ E), b.repr w k • b k) =
            ∑ k : Fin (Module.finrank ℝ E), b.repr w k • f (b k)
        rw [map_sum f]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact f.map_smul (b.repr w k) (b k)
      rw [h_inner, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    rw [h2]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_smul :
        ((b.repr v j * b.repr w k) •
            riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k)) u =
        (b.repr v j * b.repr w k) •
            riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) u := rfl
    rw [h_smul]
    have h_inner : riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) u =
        ∑ i : Fin (Module.finrank ℝ E),
          b.repr u i • riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) (b i) := by
      conv_lhs => rw [hu]
      set f : TangentSpace I x →L[ℝ] TangentSpace I x :=
        riemannOp (cov := LeviCivita (I := I) g) x (b j) (b k) with hf_def
      change f (∑ i : Fin (Module.finrank ℝ E), b.repr u i • b i) =
          ∑ i : Fin (Module.finrank ℝ E), b.repr u i • f (b i)
      rw [map_sum f]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact f.map_smul (b.repr u i) (b i)
    rw [h_inner, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hRHS : chartRiemannCLM (I := I) g x v w u =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ∑ i : Fin (Module.finrank ℝ E),
          (b.repr v j * b.repr w k * b.repr u i) •
            chartRiemannCLM (I := I) g x (b j) (b k) (b i) := by
    have h1 : chartRiemannCLM (I := I) g x v =
        ∑ j : Fin (Module.finrank ℝ E),
          b.repr v j • chartRiemannCLM (I := I) g x (b j) := by
      conv_lhs => rw [hv]
      set f : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
          chartRiemannCLM (I := I) g x with hf_def
      change f (∑ j : Fin (Module.finrank ℝ E), b.repr v j • b j) =
          ∑ j : Fin (Module.finrank ℝ E), b.repr v j • f (b j)
      rw [map_sum f]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact f.map_smul (b.repr v j) (b j)
    have h2 : chartRiemannCLM (I := I) g x v w =
        ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          (b.repr v j * b.repr w k) • chartRiemannCLM (I := I) g x (b j) (b k) := by
      rw [h1, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_smul : (b.repr v j • chartRiemannCLM (I := I) g x (b j)) w =
          b.repr v j • chartRiemannCLM (I := I) g x (b j) w := rfl
      rw [h_smul]
      have h_inner : chartRiemannCLM (I := I) g x (b j) w =
          ∑ k : Fin (Module.finrank ℝ E),
            b.repr w k • chartRiemannCLM (I := I) g x (b j) (b k) := by
        conv_lhs => rw [hw]
        set f : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
          chartRiemannCLM (I := I) g x (b j) with hf_def
        change f (∑ k : Fin (Module.finrank ℝ E), b.repr w k • b k) =
            ∑ k : Fin (Module.finrank ℝ E), b.repr w k • f (b k)
        rw [map_sum f]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact f.map_smul (b.repr w k) (b k)
      rw [h_inner, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    rw [h2, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_smul : ((b.repr v j * b.repr w k) • chartRiemannCLM (I := I) g x (b j) (b k)) u =
        (b.repr v j * b.repr w k) • chartRiemannCLM (I := I) g x (b j) (b k) u := rfl
    rw [h_smul]
    have h_inner : chartRiemannCLM (I := I) g x (b j) (b k) u =
        ∑ i : Fin (Module.finrank ℝ E),
          b.repr u i • chartRiemannCLM (I := I) g x (b j) (b k) (b i) := by
      conv_lhs => rw [hu]
      set f : TangentSpace I x →L[ℝ] TangentSpace I x :=
        chartRiemannCLM (I := I) g x (b j) (b k) with hf_def
      change f (∑ i : Fin (Module.finrank ℝ E), b.repr u i • b i) =
          ∑ i : Fin (Module.finrank ℝ E), b.repr u i • f (b i)
      rw [map_sum f]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact f.map_smul (b.repr u i) (b i)
    rw [h_inner, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbasis i j k]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_eq_chartRicciSwap_of_basis_identity
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : chartRiemannBasisIdentity (I := I) g x)
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) k *
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) i *
            chartRicciTensor (I := I) g x i k (extChartAt I x x) := by
  classical
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x with hb_def
  rw [ricciTensor_apply_basisSum]
  have hrewrite_term : ∀ t : Fin (Module.finrank ℝ E),
      (b.repr (riemannOp (cov := LeviCivita (I := I) g) x (b t) v w)) t =
        (b.repr (chartRiemannCLM (I := I) g x (b t) v w)) t := by
    intro t
    rw [riemannOp_eq_chartRiemannCLM_apply_of_basis_identity (I := I) g x h (b t) v w]
  have h_chart_term : ∀ t : Fin (Module.finrank ℝ E),
      (b.repr (chartRiemannCLM (I := I) g x (b t) v w)) t =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (b.repr w) i * (b.repr v) k *
              chartRiemannTensor (I := I) g x i t k t (extChartAt I x x) := by
    intro t
    rw [chartRiemannCLM_apply]
    rw [map_sum]; rw [Finsupp.coe_finsetSum]; rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; rw [Finsupp.coe_finsetSum]; rw [Finset.sum_apply]
    have h_smul_repr : ∀ (c : ℝ) (l : Fin (Module.finrank ℝ E)),
        ((b.repr (c • (b l : TangentSpace I x))) t : ℝ) =
          c * (if l = t then (1 : ℝ) else 0) := by
      intro c l
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [Module.Basis.repr_self_apply]
    rw [Finset.sum_eq_single t]
    · rw [map_sum]; rw [Finsupp.coe_finsetSum]; rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum]; rw [Finsupp.coe_finsetSum]; rw [Finset.sum_apply]
      rw [Finset.sum_eq_single t]
      · rw [h_smul_repr]
        rw [ite_eq_left rfl, mul_one]
        rw [show ((b.repr (b t)) t : ℝ) = 1 by
          rw [Module.Basis.repr_self_apply]; rw [ite_eq_left rfl]]
        ring
      · intro l _ hl_ne
        rw [h_smul_repr]
        rw [ite_eq_right hl_ne, mul_zero]
      · intro hl
        exact absurd (Finset.mem_univ t) hl
    · intro j _ hj_ne
      rw [map_sum]; rw [Finsupp.coe_finsetSum]; rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [map_sum]; rw [Finsupp.coe_finsetSum]; rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [h_smul_repr]
      have htj : ¬ (t = j) := fun h => hj_ne h.symm
      rw [show ((b.repr (b t)) j : ℝ) = 0 by
        rw [Module.Basis.repr_self_apply]; rw [ite_eq_right htj]]
      ring
    · intro hj
      exact absurd (Finset.mem_univ t) hj
  have h_combined : ∀ t : Fin (Module.finrank ℝ E),
      (b.repr (riemannOp (cov := LeviCivita (I := I) g) x (b t) v w)) t =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (b.repr w) i * (b.repr v) k *
              chartRiemannTensor (I := I) g x i t k t (extChartAt I x x) := by
    intro t
    rw [hrewrite_term t, h_chart_term t]
  rw [Finset.sum_congr rfl (fun t _ => h_combined t)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chartRicciTensor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciFun_eq_ricciTensor_swap_of_basis_identity
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : chartRiemannBasisIdentity (I := I) g x)
    (v w : TangentSpace I x) :
    ricciFun (I := I) g x v w = ricciTensor (I := I) g x w v := by
  classical
  rw [ricciFun_apply, ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I) g x h]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciFun_eq_ricciTensor_of_basis_identity
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : chartRiemannBasisIdentity (I := I) g x)
    (v w : TangentSpace I x) :
    ricciFun (I := I) g x v w = ricciTensor (I := I) g x v w := by
  classical
  rw [ricciFun_eq_ricciTensor_swap_of_basis_identity (I := I) g x h v w]
  exact ricciTensor_symm (I := I) g x w v

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartBridge/Curvature/Ricci.lean ======
