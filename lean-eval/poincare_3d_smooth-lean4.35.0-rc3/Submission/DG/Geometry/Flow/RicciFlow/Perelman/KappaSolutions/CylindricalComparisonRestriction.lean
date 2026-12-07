-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardComparisonTimeJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ShrinkingCylinderTimeChange.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderBackgroundJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderTimeErrorJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardForwardMixedJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardForwardJetControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardNeckWitness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardMetricComparisonNecks.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylindricalComparisonRestriction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardForwardNeck
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderOpenCovariantJets
import Submission.DG.Geometry.Metric.Pullback.CovariantDerivative
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Self
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Scaling
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PullbackTowerBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardForwardUniformJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedDomainEmbedding
import Submission.DG.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenTensorJets

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardComparisonTimeJets.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance backwardComparisonC1
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval) : IsManifold I3 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance backwardComparisonSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private local instance backwardComparisonBufferSigma (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel (spatialNeckBuffer epsilon).isOpen)

private theorem ancientMetricTensor_contDiffOn
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x : F.M) :
    ContDiffOn ℝ ∞ (fun t => metricTensorField (F.S.base.metric t) x) (Icc a b) := by
  classical
  have hslab : Icc (a - 1) b ⊆ ancientTimeInterval.carrier := fun _ ht => ht.2.trans hb
  have hreg : Ioo (a - 1) b ⊆ ancientTimeInterval.regular := fun _ ht => ht.2.trans_le hb
  obtain ⟨V, _hV, hxV, _hVt, hgram⟩ :=
    solution_chartGram_contDiffOn_closed F.S F.isSolution (a := a - 1) (c := a) (b := b)
      (by linarith) hab hslab hreg x
  have hx : x ∈ (trivializationAt ThreeSpace (TangentSpace I3) x).baseSet :=
    mem_baseSet_trivializationAt ThreeSpace (TangentSpace I3) x
  let basis := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I3) x hx
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ ThreeSpace)) :
      ContDiffOn ℝ ∞
        (fun t => component0S (I := I3) basis (metricTensorField (F.S.base.metric t) x) slots)
        (Icc a b) := by
    have hm := (hgram (slots 0) (slots 1)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hxV⟩)
    apply hm.congr
    intro t _ht
    change (F.S.base.metric t).inner x (basis (slots 0)) (basis (slots 1)) =
      chartGramOnE (I := I3) (F.S.base.metric t) x (slots 0) (slots 1) (extChartAt I3 x x)
    dsimp only [basis]
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    simp only [chartGramOnE, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      (extChartAt I3 x).left_inv (mem_extChartAt_source x)]
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ slots, component0S (I := I3) basis (metricTensorField (F.S.base.metric t) x) slots •
        tensor0SBasis (I := I3) basis 2 slots) (Icc a b) :=
    ContDiffOn.sum fun slots _ => (hc slots).smul_const _
  simpa only [← tensor0SBasis_repr, Module.Basis.sum_repr] using hsum


theorem backwardMetricComparison_hasDerivWithinAt
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℝ) (htau : 0 < tau) (epsilon : ℝ)
    {f : spatialNeckBuffer epsilon → F.M} {order : ℕ} {eta : ℝ}
    (C : MetricComparisonOn
      (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
      (backwardScaledMetric F.S tau htau) f univ (Icc (1 : ℝ) 3) order eta)
    (q : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
    (x : spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun r => C.jet q r x v) (C.jet (q + 1) theta x v)
      (Icc (1 : ℝ) 3) theta := by
  let w : Fin 2 → TangentSpace I3 (f x) :=
    fun j => mfderiv SpatialNeckCylinderModel I3 f x (v j)
  have hsource0 : ContDiffOn ℝ ∞
      (fun t => (F.S.base.metric t).inner (f x) (w 0) (w 1)) (Icc (-3 * tau) (-tau)) := by
    have hh := (tensor0SEvalCLM (I := I3) (x := f x) w).contDiff.comp_contDiffOn
      (ancientMetricTensor_contDiffOn F (by linarith : -3 * tau < -tau)
        (neg_nonpos.mpr htau.le) (f x))
    change ContDiffOn ℝ ∞ (fun t => metricTensorField (F.S.base.metric t) (f x) w)
      (Icc (-3 * tau) (-tau)) at hh
    simpa only [metricTensorField_apply] using hh
  have hmap : MapsTo (fun t : ℝ => -tau * t) (Icc (1 : ℝ) 3) (Icc (-3 * tau) (-tau)) := by
    intro t ht
    have hlo := mul_le_mul_of_nonneg_left ht.2 htau.le
    have hhi := mul_le_mul_of_nonneg_left ht.1 htau.le
    constructor <;> nlinarith
  have hsource : ContDiffOn ℝ ∞
      (fun t => (backwardScaledMetric F.S tau htau t).inner (f x) (w 0) (w 1))
      (Icc (1 : ℝ) 3) := by
    simp only [backwardScaledMetric, scaleMetric_inner]
    exact contDiffOn_const.mul (hsource0.comp (contDiffOn_const.mul contDiffOn_id) hmap)
  let horizontal := (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
    (x : SpatialNeckCylinder).1 (v 0).1 (v 1).1
  let axial := (v 0).2 * (v 1).2
  have hlimit : ContDiffOn ℝ ∞
      (fun t => (strongNeckBackgroundMetric epsilon (1 - t)).inner x (v 0) (v 1))
      (Icc (1 : ℝ) 3) := by
    have hlinear : ContDiffOn ℝ ∞ (fun t : ℝ => 2 * t * horizontal + axial) (Icc (1 : ℝ) 3) :=
      ((contDiffOn_const.mul contDiffOn_id).mul contDiffOn_const).add contDiffOn_const
    apply hlinear.congr
    intro t ht
    rw [strongNeckBackgroundMetric_of_nonpos epsilon (1 - t) (sub_nonpos.mpr ht.1),
      SmoothRiemannianMetric.restrictOpen_inner]
    erw [scalarOneShrinkingCylinderMetric_inner]
    dsimp only [horizontal, axial]
    ring
  let g (b : ℕ) (t : ℝ) := iteratedDerivWithin b
    (fun r => (backwardScaledMetric F.S tau htau r).inner (f x) (w 0) (w 1) -
      (strongNeckBackgroundMetric epsilon (1 - r)).inner x (v 0) (v 1)) (Icc (1 : ℝ) 3) t
  have htimes : UniqueDiffOn ℝ (Icc (1 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  have hg (b : ℕ) (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 3) :
      HasDerivWithinAt (g b) (g (b + 1) t) (Icc (1 : ℝ) 3) t := by
    have hb : (b : WithTop ℕ∞) < ∞ :=
      WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top b)
    have hd := ((hsource.sub hlimit).differentiableOn_iteratedDerivWithin hb htimes t ht).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hd
    exact hd
  have hzero (t : ℝ) (_ht : t ∈ Icc (1 : ℝ) 3) : C.jet 0 t x v = g 0 t := by
    rw [C.jet_zero, C.pullback_eq t x (mem_univ x)]
    simp only [g, iteratedDerivWithin_zero, w]
  have heq := derivWithin_tower_eq_of_genuine htimes
    (fun b t => C.jet b t x v) g (fun b t ht => C.jet_succ b t ht x (mem_univ x) v) hg hzero
  have hd := (hg q theta htheta).congr_deriv (heq (q + 1) theta htheta).symm
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun t ht => heq q t ht))
    (heq q theta htheta)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardComparisonTimeJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ShrinkingCylinderTimeChange.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

private local instance cylinderTimeChangeSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩


theorem shrinkingCylinder_scaled_time_error_inner
    (a : ℝ) (ha : 0 < a) (s : ℝ) (hs : s ≤ 0)
    (x : SpatialNeckCylinder) (v w : TangentSpace SpatialNeckCylinderModel x) :
    (scaleMetric a ha (scalarOneShrinkingCylinderMetric (s / a)
      ((div_nonpos_of_nonpos_of_nonneg hs ha.le).trans_lt zero_lt_one))).inner x v w -
      (scalarOneShrinkingCylinderMetric s (hs.trans_lt zero_lt_one)).inner x v w =
        (a - 1) * doubleSphereCylinderMetric.inner x v w := by
  rcases x with ⟨y, z⟩
  rcases v with ⟨v, r⟩
  rcases w with ⟨w, t⟩
  erw [scaleMetric_inner, scalarOneShrinkingCylinderMetric_inner,
    scalarOneShrinkingCylinderMetric_inner, doubleSphereCylinderMetric_inner]
  field_simp [ha.ne']
  ring


theorem shrinkingCylinder_backward_forward_reference_equivalent
    (theta s : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 0) :
    MetricUniformEquivalentOn (I := SpatialNeckCylinderModel) univ
      (scalarOneShrinkingCylinderMetric (1 - theta) (by linarith [htheta.1]))
      (scalarOneShrinkingCylinderMetric s (hs.2.trans_lt zero_lt_one)) 3 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨y, z⟩ _ ⟨v, r⟩
  have hround : 0 ≤ (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v v := by
    by_cases hv : v = 0
    · subst v
      exact (map_zero ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y 0)).ge
    · exact ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).pos y v hv).le
  have hlo : 2 * (1 - (1 - theta)) ≤ 3 * (2 * (1 - s)) := by
    linarith [htheta.2, hs.2]
  have hhi : 2 * (1 - s) ≤ 3 * (2 * (1 - (1 - theta))) := by
    linarith [htheta.1, hs.1]
  have hlo' := mul_le_mul_of_nonneg_right hlo hround
  have hhi' := mul_le_mul_of_nonneg_right hhi hround
  erw [scalarOneShrinkingCylinderMetric_inner, scalarOneShrinkingCylinderMetric_inner]
  constructor <;> nlinarith [sq_nonneg r]


theorem shrinkingCylinder_backward_forward_tensor_norm_le
    (theta s : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 0)
    (x : SpatialNeckCylinder) (r : ℕ) (T : Tensor0SSpace r SpatialNeckCylinderModel x) :
    Real.sqrt (normSq0S (scalarOneShrinkingCylinderMetric s (hs.2.trans_lt zero_lt_one)) x r T) ≤
      Real.sqrt ((3 : ℝ) ^ r) *
        Real.sqrt (normSq0S (scalarOneShrinkingCylinderMetric (1 - theta)
          (by linarith [htheta.1])) x r T) := by
  have heq := shrinkingCylinder_backward_forward_reference_equivalent theta s htheta hs
  exact sqrt_normSq0S_le_of_metric_equiv _ _ x r (by norm_num) (heq.2 x (mem_univ x)) T


theorem strongNeckBackground_scaled_time_error_inner
    (epsilon a : ℝ) (ha : 0 < a) (s : ℝ) (hs : s ≤ 0)
    (x : spatialNeckBuffer epsilon) (v w : TangentSpace SpatialNeckCylinderModel x) :
    (scaleMetric a ha (strongNeckBackgroundMetric epsilon (s / a))).inner x v w -
      (strongNeckBackgroundMetric epsilon s).inner x v w =
        (a - 1) * (strongNeckBackgroundMetric epsilon 0).inner x v w := by
  have hsa : s / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs ha.le
  have hmodel := shrinkingCylinder_scaled_time_error_inner a ha s hs
    (x : SpatialNeckCylinder) v w
  erw [scaleMetric_inner] at hmodel
  rw [scaleMetric_inner, strongNeckBackgroundMetric_of_nonpos epsilon (s / a) hsa,
    strongNeckBackgroundMetric_of_nonpos epsilon s hs,
    strongNeckBackgroundMetric_of_nonpos epsilon 0 le_rfl,
    scalarOneShrinkingCylinderMetric_zero]
  simpa only [SmoothRiemannianMetric.restrictOpen_inner] using hmodel


theorem strongNeckBackground_time_error_hasDerivWithinAt
    (epsilon a : ℝ) (ha : 0 < a) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0)
    (x : spatialNeckBuffer epsilon) (v w : TangentSpace SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun t =>
      (scaleMetric a ha (strongNeckBackgroundMetric epsilon (t / a))).inner x v w -
        (strongNeckBackgroundMetric epsilon t).inner x v w) 0 (Icc (-1 : ℝ) 0) s := by
  exact (hasDerivWithinAt_const s (Icc (-1 : ℝ) 0)
    ((a - 1) * (strongNeckBackgroundMetric epsilon 0).inner x v w)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht =>
      strongNeckBackground_scaled_time_error_inner epsilon a ha t ht.2 x v w)
    (strongNeckBackground_scaled_time_error_inner epsilon a ha s hs.2 x v w)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ShrinkingCylinderTimeChange.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderBackgroundJets.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff


theorem strongNeckBackground_tensor02CovDeriv_eq
    (epsilon s t : ℝ)
    (A : Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2) (a : ℕ) :
    tensor02CovDeriv A (strongNeckBackgroundMetric epsilon s) a =
      tensor02CovDeriv A (strongNeckBackgroundMetric epsilon t) a := by
  exact shrinkingCylinder_open_tensor02CovDeriv_eq (min s 0) (min t 0)
    ((min_le_right s 0).trans_lt zero_lt_one)
    ((min_le_right t 0).trans_lt zero_lt_one) (spatialNeckBuffer epsilon) A a


theorem strongNeckBackground_backward_forward_covNorm_le
    (epsilon theta s : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 0)
    (A : Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (a : ℕ) (x : spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a A
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤
      Real.sqrt ((3 : ℝ) ^ (a + 2)) * tensor02CovDerivNormWith a A
        (strongNeckBackgroundMetric epsilon (1 - theta))
        (strongNeckBackgroundMetric epsilon (1 - theta)) x := by
  have htheta' : 1 - theta ≤ 0 := sub_nonpos.mpr htheta.1
  have hpoint := (shrinkingCylinder_backward_forward_reference_equivalent
    theta s htheta hs).2 (x : SpatialNeckCylinder) (mem_univ _)
  have hpoint' : ∀ v : TangentSpace SpatialNeckCylinderModel x,
      (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric epsilon (1 - theta)).inner x v v ≤
        (strongNeckBackgroundMetric epsilon s).inner x v v ∧
      (strongNeckBackgroundMetric epsilon s).inner x v v ≤
        3 * (strongNeckBackgroundMetric epsilon (1 - theta)).inner x v v := by
    intro v
    simpa only [strongNeckBackgroundMetric_of_nonpos epsilon s hs.2,
      strongNeckBackgroundMetric_of_nonpos epsilon (1 - theta) htheta',
      SmoothRiemannianMetric.restrictOpen_inner] using hpoint v
  rw [tensor02CovDerivNormWith, tensor02CovDerivNormWith,
    strongNeckBackground_tensor02CovDeriv_eq epsilon s (1 - theta)]
  exact sqrt_normSq0S_le_of_metric_equiv _ _ x (a + 2) (by norm_num) hpoint' _


theorem strongNeckBackground_metric_tensor_parallel
    (epsilon s : ℝ) (a : ℕ) :
    tensor02CovDeriv (metricTensorField (strongNeckBackgroundMetric epsilon 0))
      (strongNeckBackgroundMetric epsilon s) (a + 1) = 0 := by
  rw [strongNeckBackground_tensor02CovDeriv_eq epsilon s 0, tensor02_cov_deriv_eq_cov_deriv_of_field,
    ← metricCovDeriv_eq_covDerivOfField]
  exact covDeriv_self_succ _ a

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderBackgroundJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderTimeErrorJets.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

private local instance cylinderErrorC1 (epsilon : ℝ) :
    IsManifold SpatialNeckCylinderModel 1 (spatialNeckBuffer epsilon) :=
  IsManifold.of_le (n := ∞) (by decide)

def cylinderTimeErrorJet (epsilon c : ℝ) (q : ℕ) (_s : ℝ) :
    Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2 :=
  if q = 0 then (c - 1) • metricTensorField (strongNeckBackgroundMetric epsilon 0) else 0

theorem cylinderTimeErrorJet_zero (epsilon c : ℝ) (hc : 0 < c)
    (s : ℝ) (hs : s ≤ 0) (x : spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    cylinderTimeErrorJet epsilon c 0 s x v =
      (scaleMetric c hc (strongNeckBackgroundMetric epsilon (s / c))).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1) := by
  rw [strongNeckBackground_scaled_time_error_inner epsilon c hc s hs]
  change (c - 1) * metricTensorField (strongNeckBackgroundMetric epsilon 0) x v = _
  rw [metricTensorField_apply]

theorem cylinderTimeErrorJet_succ (epsilon c s : ℝ) (q : ℕ) :
    cylinderTimeErrorJet epsilon c (q + 1) s = 0 := by
  simp only [cylinderTimeErrorJet, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]

theorem cylinderTimeErrorJet_hasDerivWithinAt (epsilon c : ℝ)
    (q : ℕ) (s : ℝ) (times : Set ℝ) (x : spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun t => cylinderTimeErrorJet epsilon c q t x v)
      (cylinderTimeErrorJet epsilon c (q + 1) s x v) times s := by
  rw [cylinderTimeErrorJet_succ]
  exact hasDerivWithinAt_const s times (cylinderTimeErrorJet epsilon c q s x v)

theorem cylinderTimeErrorJet_spatial_succ (epsilon c s : ℝ) (q a : ℕ) :
    tensor02CovDeriv (cylinderTimeErrorJet epsilon c q s)
      (strongNeckBackgroundMetric epsilon s) (a + 1) = 0 := by
  by_cases hq : q = 0
  · rw [cylinderTimeErrorJet, ite_eq_left hq,
      tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_smul,
      ← tensor02_cov_deriv_eq_cov_deriv_of_field,
      strongNeckBackground_metric_tensor_parallel, smul_zero]
  · rw [cylinderTimeErrorJet, ite_eq_right hq,
      tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_zero_tensor]

theorem cylinderTimeErrorJet_covNorm_le (epsilon c s : ℝ)
    (hs : s ∈ Icc (-1 : ℝ) 0) (q a : ℕ) (x : spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a (cylinderTimeErrorJet epsilon c q s)
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤
      |c - 1| * (3 * Real.sqrt 3) := by
  cases a with
  | zero =>
    by_cases hq : q = 0
    · have hpoint := (shrinkingCylinder_backward_forward_reference_equivalent
        1 s (by norm_num) hs).2 (x : SpatialNeckCylinder) (mem_univ _)
      have hpair : ∀ v : TangentSpace SpatialNeckCylinderModel x,
          (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric epsilon 0).inner x v v ≤
            (strongNeckBackgroundMetric epsilon s).inner x v v ∧
          (strongNeckBackgroundMetric epsilon s).inner x v v ≤
            3 * (strongNeckBackgroundMetric epsilon 0).inner x v v := by
        intro v
        simpa only [sub_self, strongNeckBackgroundMetric_of_nonpos epsilon 0 le_rfl,
          strongNeckBackgroundMetric_of_nonpos epsilon s hs.2,
          SmoothRiemannianMetric.restrictOpen_inner] using hpoint v
      have hn := covNorm0_le (strongNeckBackgroundMetric epsilon 0)
        (strongNeckBackgroundMetric epsilon s) x (C := 3) (by norm_num) hpair
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
      rw [hdim] at hn
      change Real.sqrt (normSq0S (strongNeckBackgroundMetric epsilon s) x 2
        (metricTensorField (strongNeckBackgroundMetric epsilon 0) x)) ≤ 3 * Real.sqrt 3 at hn
      rw [cylinderTimeErrorJet, ite_eq_left hq]
      change Real.sqrt (normSq0S (strongNeckBackgroundMetric epsilon s) x 2
        ((c - 1) • metricTensorField (strongNeckBackgroundMetric epsilon 0) x)) ≤ _
      rw [sqrt_normSq0S_smul]
      exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    · rw [cylinderTimeErrorJet, ite_eq_right hq, tensor02CovDerivNormWith,
        tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_zero_tensor]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
        MetricFiberData.inner, map_zero, Real.sqrt_zero]
      positivity
  | succ a =>
    rw [tensor02CovDerivNormWith, cylinderTimeErrorJet_spatial_succ]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
      MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

section ReferencePerturbation

theorem strongNeckBackground_covNorm_le_zero
    (ε v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0)
    (A : Tensor0SField (I := SpatialNeckCylinderModel) (M := spatialNeckBuffer ε) ∞ 2)
    (r : ℕ) (x : spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r A (strongNeckBackgroundMetric ε v)
      (strongNeckBackgroundMetric ε v) x ≤
      Real.sqrt ((3 : ℝ) ^ (r + 2)) * tensor02CovDerivNormWith r A
        (strongNeckBackgroundMetric ε 0) (strongNeckBackgroundMetric ε 0) x := by
  simpa only [sub_self] using strongNeckBackground_backward_forward_covNorm_le ε 1 v
    (by norm_num) hv A r x

theorem strongNeckBackground_metric_tensor_parallel_at
    (ε u v : ℝ) (r : ℕ) :
    tensor02CovDeriv (metricTensorField (strongNeckBackgroundMetric ε u))
      (strongNeckBackgroundMetric ε v) (r + 1) = 0 := by
  rw [strongNeckBackground_tensor02CovDeriv_eq ε v u,
    tensor02_cov_deriv_eq_cov_deriv_of_field, ← metricCovDeriv_eq_covDerivOfField]
  exact covDeriv_self_succ _ r

theorem strongNeckBackground_time_difference_tensor
    (ε u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
    metricTensorField (strongNeckBackgroundMetric ε u) -
      metricTensorField (strongNeckBackgroundMetric ε v) =
    (v - u) • (metricTensorField (strongNeckBackgroundMetric ε (-1)) -
      metricTensorField (strongNeckBackgroundMetric ε 0)) := by
  ext x w
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    metricTensorField_apply]
  rw [strongNeckBackgroundMetric_of_nonpos ε u hu,
    strongNeckBackgroundMetric_of_nonpos ε v hv,
    strongNeckBackgroundMetric_of_nonpos ε (-1) (by norm_num),
    strongNeckBackgroundMetric_of_nonpos ε 0 le_rfl]
  simp only [SmoothRiemannianMetric.restrictOpen_inner]
  have h (t : ℝ) (ht : t < 1) := scalarOneShrinkingCylinderMetric_inner t ht x.1.1 x.1.2
    (w 0).1 (w 1).1 (w 0).2 (w 1).2
  have heq (t : ℝ) (ht : t < 1) :
      (scalarOneShrinkingCylinderMetric t ht).inner x.1 (w 0) (w 1) =
        2 * (1 - t) * (Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          x.1.1 (w 0).1 (w 1).1 + (w 0).2 * (w 1).2 := h t ht
  change (scalarOneShrinkingCylinderMetric u _).inner x.1 (w 0) (w 1) -
    (scalarOneShrinkingCylinderMetric v _).inner x.1 (w 0) (w 1) = _
  simp only [heq]
  ring

theorem strongNeckBackground_time_difference_covNorm_le
    (ε u v : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (r : ℕ) (x : spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r
      (metricTensorField (strongNeckBackgroundMetric ε u) -
        metricTensorField (strongNeckBackgroundMetric ε v))
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
      |u - v| * (6 * Real.sqrt 3) := by
  cases r with
  | zero =>
    rw [strongNeckBackground_time_difference_tensor ε u v hu.2 hv.2,
      tensor02CovDerivNormWith_smul, abs_sub_comm v u]
    have hmetric (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
        tensor02CovDerivNormWith 0 (metricTensorField (strongNeckBackgroundMetric ε t))
          (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
          3 * Real.sqrt 3 := by
      have h := (shrinkingCylinder_backward_forward_reference_equivalent (1 - t) v
        (by constructor <;> linarith [ht.1, ht.2]) hv).2 x.1 (mem_univ _)
      have heq : ∀ V : TangentSpace SpatialNeckCylinderModel x,
          (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric ε t).inner x V V ≤
              (strongNeckBackgroundMetric ε v).inner x V V ∧
            (strongNeckBackgroundMetric ε v).inner x V V ≤
              3 * (strongNeckBackgroundMetric ε t).inner x V V := by
        intro V
        simpa only [sub_sub_cancel, strongNeckBackgroundMetric_of_nonpos ε t ht.2,
          strongNeckBackgroundMetric_of_nonpos ε v hv.2,
          SmoothRiemannianMetric.restrictOpen_inner] using h V
      have hb := covNorm0_le (strongNeckBackgroundMetric ε t)
        (strongNeckBackgroundMetric ε v) x (by norm_num : (1 : ℝ) ≤ 3) heq
      change Real.sqrt (normSq0S (strongNeckBackgroundMetric ε v) x 2
        (metricTensorField (strongNeckBackgroundMetric ε t) x)) ≤ 3 * Real.sqrt 3
      simpa only [metricCovDerivNorm, metricCovDeriv, Nat.rec_zero,
        show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by simp,
        Nat.cast_ofNat] using hb
    have hn0 := hmetric 0 (by norm_num)
    have hn1 := hmetric (-1) (by norm_num)
    have hsub : tensor02CovDerivNormWith 0
        (metricTensorField (strongNeckBackgroundMetric ε (-1)) -
          metricTensorField (strongNeckBackgroundMetric ε 0))
        (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
          6 * Real.sqrt 3 := by
      have htri := _root_.DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le
        (strongNeckBackgroundMetric ε v) x 2
        (metricTensorField (strongNeckBackgroundMetric ε (-1)) x)
        (-metricTensorField (strongNeckBackgroundMetric ε 0) x)
      simp only [_root_.DifferentialGeometry.Tensor0SBundle.normSq0S_neg] at htri
      change Real.sqrt (normSq0S (strongNeckBackgroundMetric ε v) x 2
        (metricTensorField (strongNeckBackgroundMetric ε (-1)) x -
          metricTensorField (strongNeckBackgroundMetric ε 0) x)) ≤ _
      rw [sub_eq_add_neg]
      change Real.sqrt (normSq0S (strongNeckBackgroundMetric ε v) x 2
        (metricTensorField (strongNeckBackgroundMetric ε 0) x)) ≤ 3 * Real.sqrt 3 at hn0
      change Real.sqrt (normSq0S (strongNeckBackgroundMetric ε v) x 2
        (metricTensorField (strongNeckBackgroundMetric ε (-1)) x)) ≤ 3 * Real.sqrt 3 at hn1
      exact htri.trans (by linarith)
    exact mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
  | succ r =>
    rw [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
      covDerivOfField_sub, ← tensor02_cov_deriv_eq_cov_deriv_of_field,
      ← tensor02_cov_deriv_eq_cov_deriv_of_field,
      strongNeckBackground_metric_tensor_parallel_at,
      strongNeckBackground_metric_tensor_parallel_at, sub_self]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
      MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

theorem strongNeckBackground_metric_tensor_covNorm_le
    (ε u v : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (r : ℕ) (x : spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r (metricTensorField (strongNeckBackgroundMetric ε u))
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
        3 * Real.sqrt 3 := by
  cases r with
  | zero =>
    have h := (shrinkingCylinder_backward_forward_reference_equivalent (1 - u) v
      (by constructor <;> linarith [hu.1, hu.2]) hv).2 x.1 (mem_univ _)
    have heq : ∀ V : TangentSpace SpatialNeckCylinderModel x,
        (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric ε u).inner x V V ≤
            (strongNeckBackgroundMetric ε v).inner x V V ∧
          (strongNeckBackgroundMetric ε v).inner x V V ≤
            3 * (strongNeckBackgroundMetric ε u).inner x V V := by
      intro V
      simpa only [sub_sub_cancel, strongNeckBackgroundMetric_of_nonpos ε u hu.2,
        strongNeckBackgroundMetric_of_nonpos ε v hv.2,
        SmoothRiemannianMetric.restrictOpen_inner] using h V
    have hb := covNorm0_le (strongNeckBackgroundMetric ε u)
      (strongNeckBackgroundMetric ε v) x (by norm_num : (1 : ℝ) ≤ 3) heq
    change Real.sqrt (normSq0S (strongNeckBackgroundMetric ε v) x 2
      (metricTensorField (strongNeckBackgroundMetric ε u) x)) ≤ 3 * Real.sqrt 3
    simpa only [metricCovDerivNorm, metricCovDeriv, Nat.rec_zero,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by simp,
      Nat.cast_ofNat] using hb
  | succ r =>
    rw [tensor02CovDerivNormWith, strongNeckBackground_metric_tensor_parallel_at]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
      MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

theorem strongNeckBackground_scale_time_error_covNorm_le
    (ε c u v : ℝ) (hc : 0 < c) (hu : u ∈ Icc (-1 : ℝ) 0)
    (hv : v ∈ Icc (-1 : ℝ) 0) (r : ℕ) (x : spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r
      (metricTensorField (scaleMetric c hc (strongNeckBackgroundMetric ε u)) -
        metricTensorField (strongNeckBackgroundMetric ε v))
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
      (|c - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
  let gV := strongNeckBackgroundMetric ε v
  let A := metricTensorField (strongNeckBackgroundMetric ε u)
  let B := metricTensorField gV
  have heq : metricTensorField (scaleMetric c hc (strongNeckBackgroundMetric ε u)) - B =
      (c - 1) • A + (A - B) := by
    ext y w
    simp only [metricTensorField_apply, scaleMetric_inner, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply,
      Tensor0SSpace.smul_apply, smul_eq_mul]
    dsimp [A, B, gV]
    simp only [metricTensorField_apply]
    ring
  have htri : tensor02CovDerivNormWith r ((c - 1) • A + (A - B)) gV gV x ≤
      tensor02CovDerivNormWith r ((c - 1) • A) gV gV x +
        tensor02CovDerivNormWith r (A - B) gV gV x := by
    simp only [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
      covDerivOfField_add, ContMDiffSection.coe_add, Pi.add_apply]
    exact _root_.DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le gV x (r + 2) _ _
  rw [heq]
  have hfirst : tensor02CovDerivNormWith r ((c - 1) • A) gV gV x ≤
      |c - 1| * (3 * Real.sqrt 3) := by
    rw [tensor02CovDerivNormWith_smul]
    exact mul_le_mul_of_nonneg_left
      (strongNeckBackground_metric_tensor_covNorm_le ε u v hu hv r x) (abs_nonneg _)
  have hsecond := strongNeckBackground_time_difference_covNorm_le ε u v hu hv r x
  exact htri.trans ((add_le_add hfirst hsecond).trans_eq (by ring))

def shrinkingCylinderTimeJet (ε : ℝ) (b : ℕ) (v : ℝ) :
    Tensor0SField (I := SpatialNeckCylinderModel) (M := spatialNeckBuffer ε) ∞ 2 :=
  if b = 0 then metricTensorField (strongNeckBackgroundMetric ε v)
  else if b = 1 then metricTensorField (strongNeckBackgroundMetric ε 0) -
    metricTensorField (strongNeckBackgroundMetric ε (-1)) else 0

theorem shrinkingCylinderTimeJet_hasDerivWithinAt (ε : ℝ) (b : ℕ)
    {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) (x : spatialNeckBuffer ε) :
    ∀ w : Fin 2 → TangentSpace SpatialNeckCylinderModel x,
      HasDerivWithinAt (fun u => shrinkingCylinderTimeJet ε b u x w)
        (shrinkingCylinderTimeJet ε (b + 1) v x w) (Icc (-1 : ℝ) 0) v := by
  intro w
  by_cases hb0 : b = 0
  · subst b
    let A := metricTensorField (strongNeckBackgroundMetric ε 0) x w
    let B := metricTensorField (strongNeckBackgroundMetric ε (-1)) x w
    have hd : HasDerivAt (fun u : ℝ => A + u • (A - B)) (A - B) v := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id v).smul_const (A - B)).const_add A
    have heq (u : ℝ) (hu : u ≤ 0) :
        metricTensorField (strongNeckBackgroundMetric ε u) x w = A + u • (A - B) := by
      have hh := congrArg (fun T : Tensor0SField (I := SpatialNeckCylinderModel)
        (M := spatialNeckBuffer ε) ∞ 2 => T x w)
          (strongNeckBackground_time_difference_tensor ε u 0 hu le_rfl)
      change metricTensorField (strongNeckBackgroundMetric ε u) x w - A =
        (0 - u) • (B - A) at hh
      have hmul : (0 - u) • (B - A) = u • (A - B) := by module
      rw [hmul] at hh
      exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
    have hpoint : shrinkingCylinderTimeJet ε 0 v x w = A + v • (A - B) := by
      simp only [shrinkingCylinderTimeJet]
      exact heq v hv.2
    have hfun : ∀ᶠ u in 𝓝[Icc (-1 : ℝ) 0] v,
        shrinkingCylinderTimeJet ε 0 u x w = A + u • (A - B) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact heq u hu.2
    have hnext : shrinkingCylinderTimeJet ε (0 + 1) v x w = A - B := by
      simp only [shrinkingCylinderTimeJet, Nat.zero_add, one_ne_zero, ite_false, ite_true]
      rfl
    rw [hnext]
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hfun hpoint
  · have hnext : shrinkingCylinderTimeJet ε (b + 1) v = 0 := by
      simp only [shrinkingCylinderTimeJet, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false]
      rw [ite_eq_right (by omega)]
    rw [hnext]
    change HasDerivWithinAt _ (0 : ℝ) (Icc (-1 : ℝ) 0) v
    by_cases hb1 : b = 1
    · simpa only [shrinkingCylinderTimeJet, hb1, one_ne_zero, ite_false, ite_true,
        ContMDiffSection.coe_zero,
        Pi.zero_apply, zero_apply] using
        hasDerivWithinAt_const v (Icc (-1 : ℝ) 0)
          ((metricTensorField (strongNeckBackgroundMetric ε 0) -
            metricTensorField (strongNeckBackgroundMetric ε (-1))) x w)
    · simpa only [shrinkingCylinderTimeJet, ite_eq_right hb0, ite_eq_right hb1, ContMDiffSection.coe_zero,
        Pi.zero_apply, zero_apply] using
        hasDerivWithinAt_const v (Icc (-1 : ℝ) 0)
          (0 : ℝ)

theorem shrinkingCylinderTimeJet_scale_time_error_covNorm_le
    (ε c u v : ℝ) (hc : 0 < c) (hu : u ∈ Icc (-1 : ℝ) 0)
    (hv : v ∈ Icc (-1 : ℝ) 0) (b r : ℕ) (x : spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r
      ((c * c⁻¹ ^ b) • shrinkingCylinderTimeJet ε b u - shrinkingCylinderTimeJet ε b v)
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
      (|c - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
  by_cases hb0 : b = 0
  · subst b
    have heq : (c * c⁻¹ ^ 0) • shrinkingCylinderTimeJet ε 0 u =
        metricTensorField (scaleMetric c hc (strongNeckBackgroundMetric ε u)) := by
      ext y w
      simp only [shrinkingCylinderTimeJet, ite_true, pow_zero, mul_one,
        ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
        metricTensorField_apply, scaleMetric_inner]
    rw [heq]
    exact strongNeckBackground_scale_time_error_covNorm_le ε c u v hc hu hv r x
  · have heq : (c * c⁻¹ ^ b) • shrinkingCylinderTimeJet ε b u -
        shrinkingCylinderTimeJet ε b v = 0 := by
      by_cases hb1 : b = 1
      · subst b
        simp only [shrinkingCylinderTimeJet, one_ne_zero, ite_false, ite_true,
          pow_one, mul_inv_cancel₀ hc.ne', one_smul, sub_self]
      · simp only [shrinkingCylinderTimeJet, ite_eq_right hb0, ite_eq_right hb1, smul_zero, sub_self]
    rw [heq, tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
      covDerivOfField_zero_tensor]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
      MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

end ReferencePerturbation

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderTimeErrorJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardForwardMixedJets.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

private theorem bufferedJetNorm_add_le (epsilon : ℝ)
    (gCov gNorm : SmoothRiemannianMetric SpatialNeckCylinderModel (spatialNeckBuffer epsilon))
    (A B : Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (a : ℕ) (x : spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a (A + B) gCov gNorm x ≤
      tensor02CovDerivNormWith a A gCov gNorm x +
        tensor02CovDerivNormWith a B gCov gNorm x := by
  simp only [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_add,
    ContMDiffSection.coe_add, Pi.add_apply]
  exact DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le gNorm x (a + 2) _ _


def backwardForwardErrorJet (epsilon c : ℝ)
    (J : ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2) (q : ℕ) (s : ℝ) :
    Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2 :=
  (c * (-c⁻¹) ^ q) • J q (1 - s / c) + cylinderTimeErrorJet epsilon c q s


theorem backwardForwardErrorJet_zero (epsilon c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (G : ℝ → SmoothRiemannianMetric SpatialNeckCylinderModel (spatialNeckBuffer epsilon))
    (J : ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (hJ : ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
      J 0 theta x v = (G theta).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    backwardForwardErrorJet epsilon c J 0 s x v =
      (scaleMetric c (lt_of_lt_of_le (by norm_num) hc) (G (1 - s / c))).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1) := by
  have htheta := backwardForward_time_mapsTo hc hs
  have htime : 1 - (1 - s / c) = s / c := by ring
  simp only [backwardForwardErrorJet, pow_zero, mul_one, ContMDiffSection.coe_add,
    Pi.add_apply, add_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [hJ _ htheta, htime,
    cylinderTimeErrorJet_zero epsilon c (lt_of_lt_of_le (by norm_num) hc) s hs.2,
    scaleMetric_inner, scaleMetric_inner]
  ring


theorem backwardForwardErrorJet_hasDerivWithinAt
    (epsilon c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (J : ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (hJ : ∀ q theta, theta ∈ Icc (1 : ℝ) 3 → ∀ (x : spatialNeckBuffer epsilon)
      (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x),
      HasDerivWithinAt (fun r => J q r x v) (J (q + 1) theta x v) (Icc (1 : ℝ) 3) theta)
    (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun r => backwardForwardErrorJet epsilon c J q r x v)
      (backwardForwardErrorJet epsilon c J (q + 1) s x v) (Icc (-1 : ℝ) 0) s := by
  have hmain := backwardForward_time_jet_derivative (fun b r => J b r x v) c
    (backwardForward_time_mapsTo hc) (fun b r hr => hJ b r hr x v) q s hs
  have herr := cylinderTimeErrorJet_hasDerivWithinAt epsilon c q s (Icc (-1 : ℝ) 0) x v
  simpa only [backwardForwardErrorJet, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
    smul_apply, smul_eq_mul, Pi.add_def] using hmain.add herr


theorem backwardForwardErrorJet_covNorm_le
    (epsilon c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (J : ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (a q : ℕ) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a (backwardForwardErrorJet epsilon c J q s)
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤
      (|c * (-c⁻¹) ^ q| * Real.sqrt ((3 : ℝ) ^ (a + 2))) *
        tensor02CovDerivNormWith a (J q (1 - s / c))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c)))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c))) x +
        |c - 1| * (3 * Real.sqrt 3) := by
  have hmodel := cylinderTimeErrorJet_covNorm_le epsilon c s hs q a x
  have hreference := strongNeckBackground_backward_forward_covNorm_le epsilon
    (1 - s / c) s (backwardForward_time_mapsTo hc hs) hs (J q (1 - s / c)) a x
  have hsum := bufferedJetNorm_add_le epsilon (strongNeckBackgroundMetric epsilon s)
    (strongNeckBackgroundMetric epsilon s) ((c * (-c⁻¹) ^ q) • J q (1 - s / c))
    (cylinderTimeErrorJet epsilon c q s) a x
  rw [tensor02CovDerivNormWith_smul] at hsum
  have hscale := mul_le_mul_of_nonneg_left hreference (abs_nonneg (c * (-c⁻¹) ^ q))
  exact hsum.trans ((add_le_add hscale hmodel).trans_eq (by ring))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardForwardMixedJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardForwardJetControl.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology


theorem backwardForwardErrorJet_control
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (J : ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (hcoeff : ∀ q ≤ Nat.ceil epsilon⁻¹, |c * (-c⁻¹) ^ q| ≤ 2)
    (hmodel : |c - 1| * (3 * Real.sqrt 3) ≤ epsilon / 4)
    (hclose : ∀ a q : ℕ, a + 2 * q ≤ Nat.ceil epsilon⁻¹ →
      ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x ∈ spatialNeckClosedCore epsilon,
        tensor02CovDerivNormWith a (J q theta)
          (strongNeckBackgroundMetric epsilon (1 - theta))
          (strongNeckBackgroundMetric epsilon (1 - theta)) x ≤
            epsilon / (8 * max 1 (Real.sqrt ((3 : ℝ) ^ (Nat.ceil epsilon⁻¹ + 2))))) :
    StrongNeckJetControl epsilon (backwardForwardErrorJet epsilon c J) := by
  let K : ℝ := max 1 (Real.sqrt ((3 : ℝ) ^ (Nat.ceil epsilon⁻¹ + 2)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbudget : (2 * K) * (epsilon / (8 * K)) = epsilon / 4 := by
    field_simp [hK.ne']
    ring
  refine ⟨epsilon / 2, by positivity, by linarith, ?_⟩
  intro a q haq s hs x hx
  have hao : a ≤ Nat.ceil epsilon⁻¹ := by omega
  have hqo : q ≤ Nat.ceil epsilon⁻¹ := by omega
  have hrank : Real.sqrt ((3 : ℝ) ^ (a + 2)) ≤ K :=
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (Nat.add_le_add_right hao 2))).trans (le_max_right _ _)
  have hfactor : |c * (-c⁻¹) ^ q| * Real.sqrt ((3 : ℝ) ^ (a + 2)) ≤ 2 * K :=
    mul_le_mul (hcoeff q hqo) hrank (Real.sqrt_nonneg _) (by norm_num)
  have herror := hclose a q haq (1 - s / c) (backwardForward_time_mapsTo hc hs) x hx
  have hfirst :
      (|c * (-c⁻¹) ^ q| * Real.sqrt ((3 : ℝ) ^ (a + 2))) *
        tensor02CovDerivNormWith a (J q (1 - s / c))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c)))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c))) x ≤ epsilon / 4 := by
    apply (mul_le_mul hfactor herror (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hK.le)).trans_eq
    exact hbudget
  exact (backwardForwardErrorJet_covNorm_le epsilon c hc J a q s hs x).trans
    ((add_le_add hfirst hmodel).trans_eq (by ring))


theorem backwardForwardErrorJet_eventually_control
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (J : ℕ → ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (1 : ℝ)))
    (hconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      ∀ a q : ℕ, a + 2 * q ≤ Nat.ceil epsilon⁻¹ →
      ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x ∈ spatialNeckClosedCore epsilon,
        tensor02CovDerivNormWith a (J i q theta)
          (strongNeckBackgroundMetric epsilon (1 - theta))
          (strongNeckBackgroundMetric epsilon (1 - theta)) x ≤ eta) :
    ∀ᶠ i in atTop,
      StrongNeckJetControl epsilon (backwardForwardErrorJet epsilon (c i) (J i)) := by
  let order := Nat.ceil epsilon⁻¹
  let K : ℝ := max 1 (Real.sqrt ((3 : ℝ) ^ (order + 2)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ c i :=
    ((tendsto_order.1 hc).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcoeff (q : ℕ) : ∀ᶠ i in atTop, |c i * (-(c i)⁻¹) ^ q| ≤ 2 := by
    have hlim : Tendsto (fun i => |c i * (-(c i)⁻¹) ^ q|) atTop (𝓝 (1 : ℝ)) := by
      simpa only [abs_pow, abs_neg, abs_one, one_pow] using
        (backwardForward_jet_coefficient_tendsto hc q).abs
    exact ((tendsto_order.1 hlim).2 2 (by norm_num)).mono fun _ hi => hi.le
  have hcoeffs : ∀ᶠ i in atTop,
      ∀ q ∈ Finset.range (order + 1), |c i * (-(c i)⁻¹) ^ q| ≤ 2 :=
    (eventually_all_finset (Finset.range (order + 1))).2 (fun q _hq => hcoeff q)
  have hmodelLimit : Tendsto (fun i => |c i - 1| * (3 * Real.sqrt 3)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hc.sub_const 1).abs.mul_const (3 * Real.sqrt 3))
  have hmodel : ∀ᶠ i in atTop, |c i - 1| * (3 * Real.sqrt 3) ≤ epsilon / 4 :=
    ((tendsto_order.1 hmodelLimit).2 (epsilon / 4) (by positivity)).mono fun _ hi => hi.le
  have heta : 0 < epsilon / (8 * K) := div_pos hepsilon (mul_pos (by norm_num) hK)
  filter_upwards [hhalf, hcoeffs, hmodel, hconv (epsilon / (8 * K)) heta]
    with i hhalf_i hcoeff_i hmodel_i hconv_i
  apply backwardForwardErrorJet_control epsilon hepsilon (c i) hhalf_i (J i) ?_ hmodel_i hconv_i
  intro q hq
  exact hcoeff_i q (Finset.mem_range.mpr (by dsimp only [order]; omega))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardForwardJetControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardNeckWitness.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood.FiniteHorn
open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance backwardWitnessC1
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval) : IsManifold I3 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem backwardNeck_normalizedMetric_inner
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℝ) (htau : 0 < tau) (q : F.M) (hQ : 0 < F.S.scalar (-tau) q)
    {epsilon : ℝ} {f : C(spatialNeckBuffer epsilon, F.M)}
    (hf : IsSmoothEmbedding SpatialNeckCylinderModel I3 ∞ f)
    (s : ℝ) (x : spatialNeckBuffer epsilon)
    (v w : TangentSpace SpatialNeckCylinderModel x) :
    (strongNeckNormalizedMetric F.S q (-tau) hQ hf s).inner x v w =
      (scaleMetric (tau * F.S.scalar (-tau) q) (mul_pos htau hQ)
        (immersionInducedMetric (backwardScaledMetric F.S tau htau
          (1 - s / (tau * F.S.scalar (-tau) q))) hf.isImmersion)).inner x v w := by
  rw [strongNeckNormalizedMetric_inner, scaleMetric_inner, immersionInducedMetric_inner]
  have hmetric := congrArg (fun g : SmoothRiemannianMetric I3 F.M =>
      g.inner (f x) (mfderiv SpatialNeckCylinderModel I3 f x v)
        (mfderiv SpatialNeckCylinderModel I3 f x w))
    (backwardForwardNeck_metric_eq F.S tau (F.S.scalar (-tau) q) htau hQ s)
  simpa only [rescaledMetric, scaleMetric_inner, parabolicTime, div_eq_mul_inv, mul_comm] using hmetric


theorem backwardComparison_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (tau : ℝ) (htau : 0 < tau) (q : F.M) (yStar : SpatialNeckSphere)
    (f : C(spatialNeckBuffer epsilon, F.M))
    (hf : IsSmoothEmbedding SpatialNeckCylinderModel I3 ∞ f)
    (hmarked : f (spatialNeckCentralPoint epsilon hepsilon yStar) = q)
    (hfactor : (1 : ℝ) / 2 ≤ tau * F.S.scalar (-tau) q)
    (J : ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (hzero : ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
      J 0 theta x v = (backwardScaledMetric F.S tau htau theta).inner (f x)
        (mfderiv SpatialNeckCylinderModel I3 f x (v 0))
        (mfderiv SpatialNeckCylinderModel I3 f x (v 1)) -
          (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1))
    (hderiv : ∀ b theta, theta ∈ Icc (1 : ℝ) 3 → ∀ (x : spatialNeckBuffer epsilon)
      (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x),
      HasDerivWithinAt (fun r => J b r x v) (J (b + 1) theta x v) (Icc (1 : ℝ) 3) theta)
    (hclose : StrongNeckJetControl epsilon
      (backwardForwardErrorJet epsilon (tau * F.S.scalar (-tau) q) J)) :
    ∃ W : StrongNeckWitness F.S yStar q (-tau) epsilon, W.embedding = f := by
  have hQ : 0 < F.S.scalar (-tau) q := by
    by_contra hnonpos
    have hn := mul_nonpos_of_nonneg_of_nonpos htau.le (le_of_not_gt hnonpos)
    linarith
  let G (theta : ℝ) := immersionInducedMetric (backwardScaledMetric F.S tau htau theta)
    hf.isImmersion
  have hG : ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
      J 0 theta x v = (G theta).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1) := by
    intro theta htheta x v
    rw [immersionInducedMetric_inner]
    exact hzero theta htheta x v
  let W : StrongNeckWitness F.S yStar q (-tau) epsilon := {
    dimension_three := by simp [ThreeSpace]
    isSolution := F.isSolution
    epsilon_pos := hepsilon
    epsilon_lt_one := hepsilon_one
    scalar_pos := hQ
    time_window := by
      intro t ht
      change t ≤ 0
      exact ht.2.trans (neg_nonpos.mpr htau.le)
    embedding := f
    smooth_embedding := hf
    marked := hmarked
    jet := backwardForwardErrorJet epsilon (tau * F.S.scalar (-tau) q) J
    jet_zero := by
      intro s hs x v
      have hjet := backwardForwardErrorJet_zero epsilon (tau * F.S.scalar (-tau) q)
        hfactor G J hG s hs x v
      have hmetric := backwardNeck_normalizedMetric_inner F tau htau q hQ hf s x (v 0) (v 1)
      exact hjet.trans (congrArg (fun r : ℝ =>
        r - (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1)) hmetric.symm)
    jet_succ := backwardForwardErrorJet_hasDerivWithinAt epsilon
      (tau * F.S.scalar (-tau) q) hfactor J hderiv
    closeness := hclose }
  exact ⟨W, rfl⟩


theorem backwardComparison_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (yStar : SpatialNeckSphere)
    (f : ℕ → C(spatialNeckBuffer epsilon, F.M))
    (J : ℕ → ℕ → ℝ → Tensor0SField (I := SpatialNeckCylinderModel)
      (M := spatialNeckBuffer epsilon) (n := ∞) 2)
    (hfactor : Tendsto (fun i => tau i * F.S.scalar (-tau i) (q i)) atTop (𝓝 (1 : ℝ)))
    (hdata : ∀ᶠ i in atTop,
      IsSmoothEmbedding SpatialNeckCylinderModel I3 ∞ (f i) ∧
      f i (spatialNeckCentralPoint epsilon hepsilon yStar) = q i ∧
      (∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
        J i 0 theta x v = (backwardScaledMetric F.S (tau i) (htau i) theta).inner (f i x)
          (mfderiv SpatialNeckCylinderModel I3 (f i) x (v 0))
          (mfderiv SpatialNeckCylinderModel I3 (f i) x (v 1)) -
            (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1)) ∧
      (∀ b theta, theta ∈ Icc (1 : ℝ) 3 → ∀ (x : spatialNeckBuffer epsilon)
        (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x),
        HasDerivWithinAt (fun r => J i b r x v) (J i (b + 1) theta x v)
          (Icc (1 : ℝ) 3) theta))
    (hconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      ∀ a b : ℕ, a + 2 * b ≤ Nat.ceil epsilon⁻¹ →
      ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x ∈ spatialNeckClosedCore epsilon,
        tensor02CovDerivNormWith a (J i b theta)
          (strongNeckBackgroundMetric epsilon (1 - theta))
          (strongNeckBackgroundMetric epsilon (1 - theta)) x ≤ eta) :
    ∀ᶠ i in atTop, ∃ W : StrongNeckWitness F.S yStar (q i) (-tau i) epsilon,
      W.embedding = f i := by
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ tau i * F.S.scalar (-tau i) (q i) :=
    ((tendsto_order.1 hfactor).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcontrol := backwardForwardErrorJet_eventually_control epsilon hepsilon J hfactor hconv
  filter_upwards [hdata, hhalf, hcontrol] with i hi hhalf_i hcontrol_i
  exact backwardComparison_strongNeckWitness F epsilon hepsilon hepsilon_one (tau i) (htau i)
    (q i) yStar (f i) hi.1 hi.2.1 hhalf_i (J i) hi.2.2.1 hi.2.2.2 hcontrol_i

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardNeckWitness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardMetricComparisonNecks.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance backwardComparisonNeckC1
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval) : IsManifold I3 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance backwardComparisonNeckLimitC1
    (L : PointedRiemannianManifold.{u, 0, 0} (I := I3)) : IsManifold I3 1 L.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance backwardComparisonNeckBufferSigma (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel (spatialNeckBuffer epsilon).isOpen)


theorem backwardMetricComparisons_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (yStar : SpatialNeckSphere)
    (f : ℕ → C(spatialNeckBuffer epsilon, F.M))
    (hfactor : Tendsto (fun i => tau i * F.S.scalar (-tau i) (q i)) atTop (𝓝 (1 : ℝ)))
    (hmaps : ∀ᶠ i in atTop, IsSmoothEmbedding SpatialNeckCylinderModel I3 ∞ (f i) ∧
      f i (spatialNeckCentralPoint epsilon hepsilon yStar) = q i)
    (hcomparison : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (MetricComparisonOn
        (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
        (backwardScaledMetric F.S (tau i) (htau i)) (f i) univ
        (Icc (1 : ℝ) 3) (Nat.ceil epsilon⁻¹) eta)) :
    ∀ᶠ i in atTop, ∃ W : StrongNeckWitness F.S yStar (q i) (-tau i) epsilon,
      W.embedding = f i := by
  let c (i : ℕ) := tau i * F.S.scalar (-tau i) (q i)
  let order := Nat.ceil epsilon⁻¹
  let K : ℝ := max 1 (Real.sqrt ((3 : ℝ) ^ (order + 2)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ c i :=
    ((tendsto_order.1 hfactor).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcoeff (b : ℕ) : ∀ᶠ i in atTop, |c i * (-(c i)⁻¹) ^ b| ≤ 2 := by
    have hlim : Tendsto (fun i => |c i * (-(c i)⁻¹) ^ b|) atTop (𝓝 (1 : ℝ)) := by
      simpa only [abs_pow, abs_neg, abs_one, one_pow] using
        (backwardForward_jet_coefficient_tendsto hfactor b).abs
    exact ((tendsto_order.1 hlim).2 2 (by norm_num)).mono fun _ hi => hi.le
  have hcoeffs : ∀ᶠ i in atTop,
      ∀ b ∈ Finset.range (order + 1), |c i * (-(c i)⁻¹) ^ b| ≤ 2 :=
    (eventually_all_finset (Finset.range (order + 1))).2 (fun b _hb => hcoeff b)
  have hmodelLimit : Tendsto (fun i => |c i - 1| * (3 * Real.sqrt 3)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hfactor.sub_const 1).abs.mul_const (3 * Real.sqrt 3))
  have hmodel : ∀ᶠ i in atTop, |c i - 1| * (3 * Real.sqrt 3) ≤ epsilon / 4 :=
    ((tendsto_order.1 hmodelLimit).2 (epsilon / 4) (by positivity)).mono fun _ hi => hi.le
  have heta : 0 < epsilon / (8 * K) := div_pos hepsilon (mul_pos (by norm_num) hK)
  filter_upwards [hmaps, hhalf, hcoeffs, hmodel, hcomparison (epsilon / (8 * K)) heta]
    with i hmaps_i hhalf_i hcoeff_i hmodel_i hcomparison_i
  obtain ⟨C⟩ := hcomparison_i
  have hclose : StrongNeckJetControl epsilon (backwardForwardErrorJet epsilon (c i) C.jet) := by
    apply backwardForwardErrorJet_control epsilon hepsilon (c i) hhalf_i C.jet ?_ hmodel_i ?_
    · intro b hb
      exact hcoeff_i b (Finset.mem_range.mpr (by dsimp only [order]; omega))
    · intro a b hab theta htheta x _hx
      exact C.close a b hab theta htheta x (mem_univ x)
  apply backwardComparison_strongNeckWitness F epsilon hepsilon hepsilon_one
    (tau i) (htau i) (q i) yStar (f i) hmaps_i.1 hmaps_i.2 hhalf_i C.jet ?_ ?_ hclose
  · intro theta _htheta x v
    exact (C.jet_zero theta x v).trans
      (congrArg (fun r : ℝ => r - (strongNeckBackgroundMetric epsilon (1 - theta)).inner
        x (v 0) (v 1)) (C.pullback_eq theta x (mem_univ x) v))
  · exact backwardMetricComparison_hasDerivWithinAt F (tau i) (htau i) epsilon C


theorem canonicalBackwardMetricComparisons_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I3) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I3) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hscalar : metricScalarAt L.metric L.basepoint = 1)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (yStar : SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (hcomparison : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (MetricComparisonOn
        (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i)))
        (fun x : spatialNeckBuffer epsilon => Phi.map i (e (x : SpatialNeckCylinder))) univ
        (Icc (1 : ℝ) 3) (Nat.ceil epsilon⁻¹) eta)) :
    ∀ᶠ i in atTop,
      ∃ W : StrongNeckWitness F.S yStar (q (phi i)) (-tau (phi i)) epsilon,
        ∀ x : spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : SpatialNeckCylinder)) := by
  classical
  let U := spatialNeckBuffer epsilon
  let Kbuffer : Set SpatialNeckCylinder :=
    (univ : Set SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  obtain ⟨i0, hi0⟩ := Phi.source_subset (hbuffer.image e.continuous)
  have hsource : ∀ᶠ i in atTop, e '' (U : Set SpatialNeckCylinder) ⊆ Phi.source i :=
    eventually_atTop.2 ⟨i0, fun i hi => (image_mono hUbuffer).trans (hi0 i hi)⟩
  let f (i : ℕ) : C(U, F.M) :=
    if hU : e '' (U : Set SpatialNeckCylinder) ⊆ Phi.source i then
      pointedDomainEmbedding Phi e U i hU
    else ContinuousMap.const U (q (phi i))
  have hmaps : ∀ᶠ i in atTop, IsSmoothEmbedding SpatialNeckCylinderModel I3 ∞ (f i) ∧
      ∀ x : U, f i x = Phi.map i (e (x : SpatialNeckCylinder)) := by
    filter_upwards [hsource] with i hi
    dsimp only [f]
    rw [dite_eq_left hi]
    exact ⟨pointedMaps_restrict_isSmoothEmbedding Phi e U i hi, fun _ => rfl⟩
  have hcomparison_f : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (MetricComparisonOn
        (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (f i) univ
        (Icc (1 : ℝ) 3) (Nat.ceil epsilon⁻¹) eta) := by
    intro eta heta
    filter_upwards [hcomparison eta heta, hmaps] with i hi hmaps_i
    have hfeq : (f i : U → F.M) = fun x : U => Phi.map i (e (x : SpatialNeckCylinder)) :=
      funext hmaps_i.2
    rw [hfeq]
    exact hi
  have hfactor := backwardScalarFactor_tendsto_one F tau htau q Phi C hcanonical hscalar
  have hgood : ∀ᶠ i in atTop, IsSmoothEmbedding SpatialNeckCylinderModel I3 ∞ (f i) ∧
      f i (spatialNeckCentralPoint epsilon hepsilon yStar) = q (phi i) := by
    filter_upwards [hmaps] with i hi
    refine ⟨hi.1, ?_⟩
    rw [hi.2]
    change Phi.map i (e (yStar, 0)) = q (phi i)
    rw [hmarked]
    exact Phi.basepoint_map i
  have hwitness := backwardMetricComparisons_eventually_strongNeckWitness F epsilon
    hepsilon hepsilon_one (fun i => tau (phi i)) (fun i => htau (phi i))
    (fun i => q (phi i)) yStar f hfactor hgood hcomparison_f
  filter_upwards [hwitness, hmaps] with i hi hmaps_i
  obtain ⟨W, hW⟩ := hi
  refine ⟨W, ?_⟩
  intro x
  exact (congrArg (fun g => g x) hW).trans (hmaps_i.2 x)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardMetricComparisonNecks.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylindricalComparisonRestriction.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance comparisonRestrictionSourceC1
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval) : IsManifold I3 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance comparisonRestrictionLimitC1
    (L : PointedRiemannianManifold.{u, 0, 0} (I := I3)) : IsManifold I3 1 L.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance comparisonRestrictionBufferSigma (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel (spatialNeckBuffer epsilon).isOpen)

private def restrictedCylinderTensor
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)}
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (epsilon : ℝ) (A : Tensor0SField (I := I3) (M := L.M) (n := ∞) 2) :
    Tensor0SField (I := SpatialNeckCylinderModel) (M := spatialNeckBuffer epsilon) (n := ∞) 2 :=
  restrictOpen0S (I := SpatialNeckCylinderModel) 2 (V := spatialNeckBuffer epsilon)
    (pullbackTensor02FieldCross e A)

private theorem restrictedCylinderTensor_apply
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)}
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (epsilon : ℝ) (A : Tensor0SField (I := I3) (M := L.M) (n := ∞) 2)
    (x : spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    restrictedCylinderTensor e epsilon A x v = A (e x)
      (fun j => mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) (v j)) :=
  (restrictOpenTensor02Field_apply (spatialNeckBuffer epsilon)
    (pullbackTensor02FieldCross e A) x v).trans
      (pullbackTensor02FieldCross_apply e A (x : SpatialNeckCylinder) v)

private theorem restrictedCylinderTensor_norm
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)}
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (epsilon : ℝ) (A : Tensor0SField (I := I3) (M := L.M) (n := ∞) 2)
    (g : SmoothRiemannianMetric I3 L.M) (a : ℕ) (x : spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a (restrictedCylinderTensor e epsilon A)
        ((DifferentialGeometry.Diffeomorph.pullbackMetricCross g e).restrictOpen
          (spatialNeckBuffer epsilon))
        ((DifferentialGeometry.Diffeomorph.pullbackMetricCross g e).restrictOpen
          (spatialNeckBuffer epsilon)) x =
      tensor02CovDerivNormWith a A g g (e x) := by
  unfold restrictedCylinderTensor
  rw [tensor02CovDerivNormWith_restrictOpen0S,
    tensor02CovDerivNormWith_pullbackTensor02FieldCross]


def backwardMetricComparisonCylindricalRestriction
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := I3)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I3) (backwardSliceSequence F tau htau q) L phi)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (epsilon : ℝ) (i : ℕ) {h : ℝ → SmoothRiemannianMetric I3 L.M}
    {K : Set L.M} {order : ℕ} {eta : ℝ}
    (C : MetricComparisonOn h (backwardScaledMetric F.S (tau (phi i)) (htau (phi i)))
      (Phi.map i) K (Icc (1 : ℝ) 3) order eta)
    (hsource : e '' (spatialNeckBuffer epsilon : Set SpatialNeckCylinder) ⊆ Phi.source i)
    (hK : ∀ x : spatialNeckBuffer epsilon, e (x : SpatialNeckCylinder) ∈ K)
    (hmetric : ∀ theta ∈ Icc (1 : ℝ) 3,
      strongNeckBackgroundMetric epsilon (1 - theta) =
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e).restrictOpen
          (spatialNeckBuffer epsilon)) :
    MetricComparisonOn (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
      (backwardScaledMetric F.S (tau (phi i)) (htau (phi i)))
      (fun x : spatialNeckBuffer epsilon => Phi.map i (e (x : SpatialNeckCylinder)))
      univ (Icc (1 : ℝ) 3) order eta := by
  let U := spatialNeckBuffer epsilon
  let pb (theta : ℝ) := restrictedCylinderTensor e epsilon (C.pullback theta)
  let J (b : ℕ) (theta : ℝ) :=
    if b = 0 then pb theta - metricTensorField (strongNeckBackgroundMetric epsilon (1 - theta))
    else restrictedCylinderTensor e epsilon (C.jet b theta)
  have hzero (theta : ℝ) (x : U) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
      J 0 theta x v = pb theta x v -
        (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1) := by
    change (pb theta x - metricTensorField
      (strongNeckBackgroundMetric epsilon (1 - theta)) x) v = _
    rw [Tensor0SSpace.sub_apply, metricTensorField_apply]
  have hinner (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) (x : U)
      (v w : TangentSpace SpatialNeckCylinderModel x) :
      (strongNeckBackgroundMetric epsilon (1 - theta)).inner x v w =
        (h theta).inner (e x)
          (mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) v)
          (mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) w) := by
    rw [hmetric theta htheta]
    exact (SmoothRiemannianMetric.restrictOpen_inner
      (DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e) U x v w).trans
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
          (h theta) e (x : SpatialNeckCylinder) v w)
  have hJvalue (b : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
      (x : U) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
      J b theta x v = C.jet b theta (e x)
        (fun j => mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) (v j)) := by
    by_cases hb : b = 0
    · subst b
      rw [hzero, C.jet_zero, hinner theta htheta]
      exact congrArg (fun r : ℝ => r - (h theta).inner (e x)
        (mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) (v 0))
        (mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) (v 1)))
          (restrictedCylinderTensor_apply e epsilon (C.pullback theta) x v)
    · simp only [J, ite_eq_right hb, restrictedCylinderTensor_apply]
  have hJfield (b : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      J b theta = restrictedCylinderTensor e epsilon (C.jet b theta) := by
    apply ContMDiffSection.ext
    intro x
    apply tensor0SSpace_ext 2 x
    intro v
    exact (hJvalue b theta htheta x v).trans
      (restrictedCylinderTensor_apply e epsilon (C.jet b theta) x v).symm
  have hd (x : U) (v : TangentSpace SpatialNeckCylinderModel x) :
      mfderiv SpatialNeckCylinderModel I3
          (fun z : U => Phi.map i (e (z : SpatialNeckCylinder))) x v =
        mfderiv I3 I3 (Phi.map i) (e x)
          (mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) v) := by
    have he := e.mdifferentiable (by decide) (x : SpatialNeckCylinder)
    have hval : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
        (Subtype.val : U → SpatialNeckCylinder) x :=
      (contMDiff_subtype_val (I := SpatialNeckCylinderModel) (U := U) (n := ∞)).mdifferentiable
        (by decide) x
    have hmap : MDifferentiableAt I3 I3 (Phi.map i) (e x) :=
      (Phi.partialDiffeomorph i).mdifferentiableAt (by decide) (hsource ⟨x, x.property, rfl⟩)
    have hcomp := mfderiv_comp x hmap (he.comp x hval)
    rw [mfderiv_comp x he hval, mfderiv_subtype_val] at hcomp
    exact DFunLike.congr_fun hcomp v
  refine {
    pullback := pb
    pullback_eq := ?_
    jet := J
    jet_zero := hzero
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }
  · intro theta x _hx v
    rw [hd x (v 0), hd x (v 1)]
    exact (restrictedCylinderTensor_apply e epsilon (C.pullback theta) x v).trans
      (C.pullback_eq theta (e x) (hK x) _)
  · intro b theta htheta x _hx v
    rw [hJvalue (b + 1) theta htheta, C.jet_succ b theta htheta (e x) (hK x)]
    exact derivWithin_congr (fun t ht => (hJvalue b t ht x v).symm)
      (hJvalue b theta htheta x v).symm
  · intro theta htheta x _hx v
    rw [hinner theta htheta]
    simpa only [pb, restrictedCylinderTensor_apply] using
      C.equivalence theta htheta (e x) (hK x)
        (mfderiv SpatialNeckCylinderModel I3 e (x : SpatialNeckCylinder) v)
  · intro a b hab theta htheta x _hx
    rw [hJfield b theta htheta, hmetric theta htheta]
    exact (restrictedCylinderTensor_norm e epsilon (C.jet b theta) (h theta) a x).le.trans
      (C.close a b hab theta htheta (e x) (hK x))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylindricalComparisonRestriction.lean ======
