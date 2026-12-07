-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Toponogov/BoundedCrossAngle.lean, DifferentialGeometry/Geometry/Metric/RayDistance.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/RayComparisonAngle.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCylinderDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCylinderRayAngle.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckRays.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SeparatedRayCylinderBranch.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonAngle
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Metric.Quotient
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderCoverScalarNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderAxialDistance
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderReferenceModel
import Submission.DG.Geometry.Metric.DistancePullback
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBusemannOutward
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckOutwardSubsequence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckOutwardAngle
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckCoreSize
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EscapingSpatialNeckCenters
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderBranch

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/BoundedCrossAngle.lean ======
section


open Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem tendsto_comparisonAngle_zero_of_bounded_cross_distance
    {q : ℝ≥0 → ℝ} (hnonneg : ∀ s, 0 ≤ q s) {D : ℝ}
    (hbound : ∀ s, q s ≤ D) :
    Tendsto (fun s : ℝ≥0 => comparisonAngle s s (q s)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun s : ℝ≥0 => (s : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hu : Tendsto (fun s : ℝ≥0 => D / (s : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  have hq : Tendsto (fun s : ℝ≥0 => q s / (s : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun s => div_nonneg (hnonneg s) s.coe_nonneg)
      (fun s => div_le_div_of_nonneg_right (hbound s) s.coe_nonneg) hu
  have hlim := tendsto_comparisonAngle (a0 := (1 : ℝ)) (b0 := (1 : ℝ))
    tendsto_const_nhds tendsto_const_nhds hq zero_lt_one zero_lt_one
  have hz : comparisonAngle 1 1 0 = 0 := by
    simpa only [sub_self, abs_zero] using comparisonAngle_abs_sub zero_lt_one zero_lt_one
  rw [hz] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s hs
  have hp : (0 : ℝ) < s := hs
  simpa only [inv_mul_cancel₀ hp.ne', ← div_eq_mul_inv, mul_comm] using
    comparisonAngle_scale s s (q s) (inv_pos.mpr hp)

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/BoundedCrossAngle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RayDistance.lean ======
section


set_option autoImplicit false

open scoped NNReal

namespace DifferentialGeometry.Geometry.Metric

theorem dist_rays_le_of_near_common_point
    {X : Type*} [PseudoMetricSpace X] {c d : ℝ≥0 → X} {p z : X}
    (hc : Isometry c) (hd : Isometry d) (hc0 : c 0 = p) (hd0 : d 0 = p)
    (r s t : ℝ≥0) {D : ℝ} (hr : dist p z = r)
    (hs : dist (c s) z ≤ D) (ht : dist (d t) z ≤ D) :
    dist (c r) (d r) ≤ 4 * D := by
  have hcs : dist (c s) p = (s : ℝ) := by
    rw [← hc0, hc.dist_eq, NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
  have hdt : dist (d t) p = (t : ℝ) := by
    rw [← hd0, hd.dist_eq, NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
  have hsr : |(s : ℝ) - r| ≤ D := by
    have hh := (abs_dist_sub_le (c s) z p).trans hs
    simpa only [hcs, dist_comm z p, hr] using hh
  have htr : |(t : ℝ) - r| ≤ D := by
    have hh := (abs_dist_sub_le (d t) z p).trans ht
    simpa only [hdt, dist_comm z p, hr] using hh
  have hcrs : dist (c r) (c s) ≤ D := by
    simpa only [hc.dist_eq, NNReal.dist_eq, abs_sub_comm] using hsr
  have hdtr : dist (d t) (d r) ≤ D := by
    simpa only [hd.dist_eq, NNReal.dist_eq] using htr
  have hzdt : dist z (d t) ≤ D := by simpa only [dist_comm] using ht
  calc
    dist (c r) (d r) ≤ dist (c r) z + dist z (d r) := dist_triangle _ _ _
    _ ≤ (dist (c r) (c s) + dist (c s) z) + (dist z (d t) + dist (d t) (d r)) :=
      add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
    _ ≤ 4 * D := by linarith

end DifferentialGeometry.Geometry.Metric
end
-- ====== end DifferentialGeometry/Geometry/Metric/RayDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RayComparisonAngle.lean ======
section


set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem tendsto_comparisonAngle_zero_of_rays_near_common_points
    {X ι : Type*} [PseudoMetricSpace X] {f : Filter ι}
    {c d : ℝ≥0 → X} {p : X}
    (hc : Isometry c) (hd : Isometry d) (hc0 : c 0 = p) (hd0 : d 0 = p)
    (r : ι → ℝ≥0) (z : ι → X) (D : ι → ℝ)
    (hr : ∀ᶠ i in f, 0 < r i) (hz : ∀ᶠ i in f, dist p (z i) = r i)
    (hcross : ∀ᶠ i in f, ∃ s t : ℝ≥0,
      dist (c s) (z i) ≤ D i ∧ dist (d t) (z i) ≤ D i)
    (hthin : Tendsto (fun i => D i / (r i : ℝ)) f (𝓝 0)) :
    Tendsto (fun i => comparisonAngle (r i) (r i) (dist (c (r i)) (d (r i))))
      f (𝓝 0) := by
  have hbound : ∀ᶠ i in f, dist (c (r i)) (d (r i)) ≤ 4 * D i := by
    filter_upwards [hz, hcross] with i hzi hci
    obtain ⟨s, t, hs, ht⟩ := hci
    exact Geometry.Metric.dist_rays_le_of_near_common_point hc hd hc0 hd0
      (r i) s t hzi hs ht
  have hupper : Tendsto (fun i => 4 * (D i / (r i : ℝ))) f (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hthin
  have hratio : Tendsto (fun i => dist (c (r i)) (d (r i)) / (r i : ℝ)) f (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => div_nonneg dist_nonneg (r i).coe_nonneg)
      (hbound.mono fun i hi => by
        have hh := div_le_div_of_nonneg_right hi (r i).coe_nonneg
        simpa only [mul_div_assoc] using hh) hupper
  have hangle := tendsto_comparisonAngle (a0 := (1 : ℝ)) (b0 := (1 : ℝ))
    tendsto_const_nhds tendsto_const_nhds hratio zero_lt_one zero_lt_one
  have heq : ∀ᶠ i in f,
      comparisonAngle 1 1 (dist (c (r i)) (d (r i)) / (r i : ℝ)) =
        comparisonAngle (r i) (r i) (dist (c (r i)) (d (r i))) := by
    filter_upwards [hr] with i hri
    have hrpos : 0 < (r i : ℝ) := hri
    simpa only [inv_mul_cancel₀ hrpos.ne', ← div_eq_mul_inv, mul_comm] using
      comparisonAngle_scale (r i) (r i) (dist (c (r i)) (d (r i)))
        (inv_pos.mpr hrpos)
  have hzero : comparisonAngle 1 1 0 = 0 := by
    simpa only [sub_self, abs_zero] using comparisonAngle_abs_sub zero_lt_one zero_lt_one
  change Tendsto (fun i => comparisonAngle 1 1 (dist (c (r i)) (d (r i)) / (r i : ℝ)))
    f (𝓝 (comparisonAngle 1 1 0)) at hangle
  rw [hzero] at hangle
  exact hangle.congr' heq

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RayComparisonAngle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCylinderDistance.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
private local instance sphereTwoDimension :
    Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩
private local instance sphereTwoC1 : IsManifold I2 1 (Sphere 2) :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance cylinderC1 : IsManifold IC 1 Cylinder :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance sphereTwoConnected : ConnectedSpace (Sphere 2) := by
  apply Subtype.connectedSpace
  apply isConnected_sphere
  · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
  · norm_num

variable {P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval}
private local instance sourceC1 : IsManifold I3 1 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem ShrinkingCylinderCover.projection_eq_diagonal (C : ShrinkingCylinderCover P)
    (hdiag : C.DiagonalModel) (z : Cylinder) :
    C.projection (cylinderDiagonalDiffeomorph z) = C.projection z := by
  have hd := (hdiag.2 cylinderDiagonalDiffeomorph.toHomeomorph).mpr (Or.inr rfl)
  exact congrFun hd z

theorem ShrinkingCylinderCover.projection_edist_le_of_scalar_at_base_one
    (C : ShrinkingCylinderCover P) (hbase : PointedFlowScalarAtBase P 1) (z w : Cylinder) :
    riemannianEDistOf (P.S.base.metric 0) (C.projection z) (C.projection w) ≤
      riemannianEDistOf (cylinderReference.metric 0) z w := by
  have hmetric : ∀ q : Cylinder, ∀ v : TangentSpace IC q,
      (P.S.base.metric 0).inner (C.projection q)
        (mfderiv IC I3 C.projection q v) (mfderiv IC I3 C.projection q v) ≤
      (1 : ℝ) * (cylinderReference.metric 0).inner q v v := by
    rintro ⟨y, s⟩ ⟨v, a⟩
    have hh := C.projection_metric 0 le_rfl y s v v a a
    rw [C.extinctionTime_eq_one_of_scalar_at_base_one hbase] at hh
    rw [one_mul]
    have hcanon : (cylinderReference.metric 0).inner (y, s) (v, a) (v, a) =
        2 * (roundMetric (E := ThreeSpace) (n := 2)).inner y v v + a * a := by
      change (cylinderMetric (scaleMetric (max (2 * (1 - 0)) 1) _
        (roundMetric (E := ThreeSpace) (n := 2)))).inner (y, s) (v, a) (v, a) = _
      erw [cylinderMetric_inner, scaleMetric_inner]
      norm_num
    rw [hcanon]
    simp only [sub_zero, mul_one] at hh
    with_unfolding_all exact hh.le
  have hh := edistOf_le_of_quad_of_localDiffeomorph (cylinderReference.metric 0)
    (P.S.base.metric 0) C.projection C.projection_local zero_lt_one hmetric z w
  simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using hh

theorem exists_diagonal_projection_distance_upper_constant :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
      (C : ShrinkingCylinderCover P), C.DiagonalModel → PointedFlowScalarAtBase P 1 →
      ∀ z w : Cylinder,
        (riemannianEDistOf (P.S.base.metric 0) (C.projection z) (C.projection w)).toReal ≤
          abs (|z.2| - |w.2|) + D := by
  obtain ⟨D, hD, hbound⟩ := exists_cylinderReference_axial_distance_error
  refine ⟨D, hD, ?_⟩
  intro P C hdiag hbase z w
  have hup (a b : Cylinder) :
      (riemannianEDistOf (P.S.base.metric 0) (C.projection a) (C.projection b)).toReal ≤
        |a.2 - b.2| + D := by
    have hfin : riemannianEDistOf (cylinderReference.metric 0) a b ≠ ⊤ :=
      riemannianEDistOf_ne_top (cylinderReference.metric 0) a b
    have hle := ENNReal.toReal_mono hfin
      (C.projection_edist_le_of_scalar_at_base_one hbase a b)
    have herr := (abs_le.mp (hbound cylinderReference a b)).2
    linarith
  rcases le_total 0 z.2 with hz | hz <;> rcases le_total 0 w.2 with hw | hw
  · simpa only [abs_of_nonneg hz, abs_of_nonneg hw] using hup z w
  · have hh := hup z (cylinderDiagonalDiffeomorph w)
    rw [C.projection_eq_diagonal hdiag w] at hh
    change _ ≤ |z.2 - -w.2| + D at hh
    simpa only [abs_of_nonneg hz, abs_of_nonpos hw] using hh
  · have hh := hup (cylinderDiagonalDiffeomorph z) w
    rw [C.projection_eq_diagonal hdiag z] at hh
    change _ ≤ |-z.2 - w.2| + D at hh
    simpa only [abs_of_nonpos hz, abs_of_nonneg hw] using hh
  · simpa only [abs_of_nonpos hz, abs_of_nonpos hw, neg_sub_neg, abs_sub_comm] using hup z w

theorem ShrinkingCylinderCover.abs_height_eq_of_projection_eq_diagonal
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel) {z w : Cylinder}
    (heq : C.projection z = C.projection w) : |z.2| = |w.2| := by
  obtain ⟨e, he⟩ := hdiag.1
  have hquot : CylinderDiagonalQuotient.proj z = CylinderDiagonalQuotient.proj w := by
    apply e.injective
    exact (he z).trans (heq.trans (he w).symm)
  rcases (CylinderDiagonalQuotient.proj_eq_iff z w).mp hquot with hw | hw
  · rw [hw]
  · rw [hw]
    exact (abs_neg z.2).symm

theorem ShrinkingCylinderCover.abs_height_sub_le_projection_distance
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (z w : Cylinder) :
    abs (|z.2| - |w.2|) ≤
      (riemannianEDistOf (P.S.base.metric 0) (C.projection z) (C.projection w)).toReal := by
  have hpull : localPullMetric (P.S.base.metric 0) C.projection C.projection_local =
      cylinderReference.metric 0 := by
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, s⟩ ⟨v, a⟩ ⟨u, b⟩
    apply (localPullMetric_inner (P.S.base.metric 0) C.projection C.projection_local
      (y, s) (v, a) (u, b)).trans
    have hh := C.projection_metric 0 le_rfl y s v u a b
    rw [C.extinctionTime_eq_one_of_scalar_at_base_one hbase] at hh
    have hcanon : (cylinderReference.metric 0).inner (y, s) (v, a) (u, b) =
        2 * (roundMetric (E := ThreeSpace) (n := 2)).inner y v u + a * b := by
      change (cylinderMetric (scaleMetric (max (2 * (1 - 0)) 1) _
        (roundMetric (E := ThreeSpace) (n := 2)))).inner (y, s) (v, a) (u, b) = _
      erw [cylinderMetric_inner, scaleMetric_inner]
      norm_num
    rw [hcanon]
    simp only [sub_zero, mul_one] at hh
    with_unfolding_all exact hh
  have hlower : ENNReal.ofReal (abs (|z.2| - |w.2|)) ≤
      riemannianEDistOf (P.S.base.metric 0) (C.projection z) (C.projection w) := by
    apply le_edistOf_of_coveringMap_localPullMetric (cylinderReference.metric 0)
      (P.S.base.metric 0) C.projection_local C.projection_covering hpull z (C.projection w)
    intro q hq
    have hheight : |q.2| = |w.2| := C.abs_height_eq_of_projection_eq_diagonal hdiag hq
    calc
      ENNReal.ofReal (abs (|z.2| - |w.2|)) =
          ENNReal.ofReal (abs (|z.2| - |q.2|)) := by rw [hheight]
      _ ≤ ENNReal.ofReal |z.2 - q.2| := ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le _ _)
      _ ≤ riemannianEDistOf (cylinderReference.metric 0) z q :=
        cylinderReference.height_edist_le z q
  have hfin : riemannianEDistOf (P.S.base.metric 0) (C.projection z) (C.projection w) ≠ ⊤ :=
    ne_top_of_le_ne_top (riemannianEDistOf_ne_top (cylinderReference.metric 0) z w)
      (C.projection_edist_le_of_scalar_at_base_one hbase z w)
  have hh := ENNReal.toReal_mono hfin hlower
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using hh

theorem ShrinkingCylinderCover.exists_nonnegative_height_lift
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel) (x : P.M) :
    ∃ z : Cylinder, 0 ≤ z.2 ∧ C.projection z = x := by
  obtain ⟨z, hz⟩ := C.surjective x
  change C.projection z = x at hz
  by_cases hheight : 0 ≤ z.2
  · exact ⟨z, hheight, hz⟩
  · refine ⟨cylinderDiagonalDiffeomorph z, ?_, (C.projection_eq_diagonal hdiag z).trans hz⟩
    change 0 ≤ -z.2
    linarith

theorem exists_diagonal_radial_error_constant :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
      (C : ShrinkingCylinderCover P), C.DiagonalModel → PointedFlowScalarAtBase P 1 →
      ∀ z w : Cylinder, 0 ≤ z.2 → 0 ≤ w.2 →
        (riemannianEDistOf (P.S.base.metric 0) (C.projection z) (C.projection w)).toReal ≤
          |z.2 - w.2| + D := by
  obtain ⟨D, hD, hup⟩ := exists_diagonal_projection_distance_upper_constant
  exact ⟨D, hD, fun P C hdiag hbase z w hz hw => by
    simpa only [abs_of_nonneg hz, abs_of_nonneg hw] using hup P C hdiag hbase z w⟩

private theorem equal_radius_cross_distance_le_of_radial_distance_bounds
    {R a b s c D : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (has : |a - R| ≤ s) (hsa : s ≤ |a - R| + D)
    (hbs : |b - R| ≤ s) (hsb : s ≤ |b - R| + D)
    (hc : c ≤ |a - b| + D) : c ≤ 2 * D + 2 * R := by
  have hau : a ≤ s + R := by linarith [(abs_le.mp has).2]
  have hbu : b ≤ s + R := by linarith [(abs_le.mp hbs).2]
  have hal : s - D - R ≤ a := by
    have habs : |a - R| ≤ a + R := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hbl : s - D - R ≤ b := by
    have habs : |b - R| ≤ b + R := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hcross : |a - b| ≤ D + 2 * R := by
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem ShrinkingCylinderCover.exists_cross_distance_bound_of_diagonalModel
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (p : P.M) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : P.M,
      metricDistance (P.S.base.metric 0) p x = metricDistance (P.S.base.metric 0) p y →
      metricDistance (P.S.base.metric 0) x y ≤ B := by
  obtain ⟨D, hD, hup⟩ := exists_diagonal_radial_error_constant
  obtain ⟨z, hz, hzp⟩ := C.exists_nonnegative_height_lift hdiag p
  refine ⟨2 * D + 2 * z.2, by positivity, ?_⟩
  intro x y hsame
  obtain ⟨a, ha, hax⟩ := C.exists_nonnegative_height_lift hdiag x
  obtain ⟨b, hb, hby⟩ := C.exists_nonnegative_height_lift hdiag y
  have hupA := hup P C hdiag hbase a z ha hz
  have hupB := hup P C hdiag hbase b z hb hz
  have hupAB := hup P C hdiag hbase a b ha hb
  have hloA := C.abs_height_sub_le_projection_distance hdiag hbase a z
  have hloB := C.abs_height_sub_le_projection_distance hdiag hbase b z
  simp only [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hz] at hloA hloB
  rw [hax, hzp] at hupA hloA
  rw [hby, hzp] at hupB hloB
  rw [hax, hby] at hupAB
  have hcomm (u v : P.M) : metricDistance (P.S.base.metric 0) u v =
      metricDistance (P.S.base.metric 0) v u := by
    unfold metricDistance
    rw [riemannianEDistOf_comm]
  change metricDistance (P.S.base.metric 0) x p ≤ _ at hupA
  change metricDistance (P.S.base.metric 0) y p ≤ _ at hupB
  change _ ≤ metricDistance (P.S.base.metric 0) x p at hloA
  change _ ≤ metricDistance (P.S.base.metric 0) y p at hloB
  rw [hcomm x p] at hupA hloA
  rw [hcomm y p, ← hsame] at hupB hloB
  exact equal_radius_cross_distance_le_of_radial_distance_bounds hz ha hb
    hloA hupA hloB hupB hupAB

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCylinderDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCylinderRayAngle.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval}

theorem ShrinkingCylinderCover.tendsto_rays_comparisonAngle_zero_of_diagonalModel
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (p : P.M)
    (a b : ℝ≥0 → P.M)
    (ha : ∀ s, metricDistance (P.S.base.metric 0) p (a s) = s)
    (hb : ∀ s, metricDistance (P.S.base.metric 0) p (b s) = s) :
    Tendsto (fun s : ℝ≥0 => Geometry.Comparison.Toponogov.comparisonAngle s s
      (metricDistance (P.S.base.metric 0) (a s) (b s))) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := C.exists_cross_distance_bound_of_diagonalModel hdiag hbase p
  exact Geometry.Comparison.Toponogov.tendsto_comparisonAngle_zero_of_bounded_cross_distance
    (fun _ => ENNReal.toReal_nonneg) (fun s => hB (a s) (b s) ((ha s).trans (hb s).symm))

theorem ShrinkingCylinderCover.not_eventually_comparisonAngle_lower_of_diagonalModel
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (p : P.M)
    (a b : ℝ≥0 → P.M)
    (ha : ∀ s, metricDistance (P.S.base.metric 0) p (a s) = s)
    (hb : ∀ s, metricDistance (P.S.base.metric 0) p (b s) = s)
    {theta : ℝ} (htheta : 0 < theta) :
    ¬ ∀ᶠ s : ℝ≥0 in atTop, theta ≤ Geometry.Comparison.Toponogov.comparisonAngle s s
      (metricDistance (P.S.base.metric 0) (a s) (b s)) := by
  intro hbound
  have hlim := C.tendsto_rays_comparisonAngle_zero_of_diagonalModel hdiag hbase p a b ha hb
  have hh : theta ≤ 0 := ge_of_tendsto hlim hbound
  exact (not_le_of_gt htheta) hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCylinderRayAngle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckRays.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

theorem SpatialNeckSideData.exists_pos_ray_mem_slice
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} {W : SpatialNeckWitness h yStar p epsilon}
    (D : SpatialNeckSideData W) {c : ℝ≥0 → N} (hc : Isometry c)
    (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) (hstart : c 0 ∈ D.lower s) :
    ∃ t : ℝ≥0, 0 < t ∧
      c t ∈ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} := by
  let _ : ConnectedSpace ℝ≥0 :=
    isConnected_iff_connectedSpace.mp (isConnected_Ici : IsConnected (Ici (0 : ℝ)))
  obtain ⟨_, _, hlowOpen, huppOpen, hdisjoint, hcover, _⟩ := D.slice_spec s hs
  have hstartAvoid : c 0 ∉ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} := by
    have hm : c 0 ∈ D.lower s ∪ D.upper s := Or.inl hstart
    rwa [hcover] at hm
  have hex : ∃ t : ℝ≥0,
      c t ∈ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s} := by
    by_contra! havoid
    have hsub : range c ⊆ D.lower s ∪ D.upper s := by
      rw [hcover]
      rintro z ⟨t, rfl⟩
      exact havoid t
    have hlower : range c ⊆ D.lower s :=
      (isConnected_range hc.continuous).isPreconnected.subset_left_of_subset_union
        hlowOpen huppOpen hdisjoint hsub ⟨c 0, mem_range_self 0, hstart⟩
    obtain ⟨t, ht⟩ := (D.ray_eventually_upper hc s hs).exists
    exact Set.disjoint_left.mp hdisjoint (hlower (mem_range_self t)) ht
  obtain ⟨t, ht⟩ := hex
  have htne : t ≠ 0 := by
    intro heq
    exact hstartAvoid (heq ▸ ht)
  exact ⟨t, lt_of_le_of_ne (show 0 ≤ t from bot_le) (Ne.symm htne), ht⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end

end

section
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

theorem eventually_rays_cross_spatialNeck_core_of_scaled_distance_tendsto_atTop
    {g : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness g (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) g) (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (p : N) (hescape : Tendsto (fun i => dist p (centers i)) atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (metricScalarAt (I := I) g (centers i)) *
      dist p (centers i)) atTop atTop)
    {c d : ℝ≥0 → N} (hc : Isometry c) (hd : Isometry d)
    (hc0 : c 0 = p) (hd0 : d 0 = p) :
    ∀ᶠ i in atTop, ∃ s t : ℝ≥0, 0 < s ∧ 0 < t ∧
      c s ∈ (W i).core ∧ d t ∈ (W i).core ∧
      dist (centers i) (c s) ≤ spatialNeckCoreRadiusConstant epsilon /
        Real.sqrt (metricScalarAt (I := I) g (centers i)) ∧
      dist (centers i) (d t) ≤ spatialNeckCoreRadiusConstant epsilon /
        Real.sqrt (metricScalarAt (I := I) g (centers i)) := by
  classical
  let _ : NoncompactSpace N := ⟨by
    intro hcompact
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hcompact.isBounded
    obtain ⟨i, hi⟩ := (hescape.eventually_gt_atTop B).exists
    have hh : dist (centers i) p ≤ B := hB (mem_univ _)
    rw [dist_comm] at hh
    linarith⟩
  choose W' hchoice hsphere hcore himage hside using
    fun i : ℕ => (W i).exists_ordered_compact_end_sides hsec
  let D : ∀ i : ℕ, SpatialNeckSideData (W' i) := fun i => Classical.choice (hside i)
  have havoid : ∀ᶠ i in atTop, p ∉ (W' i).core := by
    filter_upwards [hscaled.eventually_gt_atTop (spatialNeckCoreRadiusConstant epsilon)] with i hi
    intro hpin
    have hh := (W' i).core_dist_le hEnorm hsmall hpin
    rw [dist_comm] at hh
    have hroot : 0 < Real.sqrt (metricScalarAt (I := I) g (centers i)) :=
      Real.sqrt_pos.mpr (W i).scalar_pos
    have hprod := (le_div_iff₀ hroot).mp hh
    nlinarith
  have hescape' : Tendsto centers atTop (cocompact N) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop p (by
      simpa only [dist_comm] using hescape)
  have hlower := eventually_mem_spatialNeck_lower W' D hEnorm hsmall hsec.toNonnegative
    hc p havoid hescape'
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    have heps := (W 0).epsilon_pos
    rw [abs_zero]
    positivity
  filter_upwards [hlower] with i hi
  obtain ⟨s, hspos, hs⟩ := (D i).exists_pos_ray_mem_slice hc 0 hzero (hc0.symm ▸ hi)
  obtain ⟨t, htpos, ht⟩ := (D i).exists_pos_ray_mem_slice hd 0 hzero (hd0.symm ▸ hi)
  have hsCore : c s ∈ (W' i).core := by
    obtain ⟨z, hz, hzs⟩ := hs
    exact ⟨z, spatialNeckCentralDomain_subset_core epsilon (W' i).epsilon_pos hz, hzs⟩
  have htCore : d t ∈ (W' i).core := by
    obtain ⟨z, hz, hzt⟩ := ht
    exact ⟨z, spatialNeckCentralDomain_subset_core epsilon (W' i).epsilon_pos hz, hzt⟩
  exact ⟨s, t, hspos, htpos, (hcore i) ▸ hsCore, (hcore i) ▸ htCore,
    (W' i).core_dist_le hEnorm hsmall hsCore,
    (W' i).core_dist_le hEnorm hsmall htCore⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end

end

section
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

theorem tendsto_rays_comparisonAngle_zero_of_spatialNecks
    {g : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness g (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) g) (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (p : N) (hescape : Tendsto (fun i => dist p (centers i)) atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (metricScalarAt (I := I) g (centers i)) *
      dist p (centers i)) atTop atTop)
    {c d : ℝ≥0 → N} (hc : Isometry c) (hd : Isometry d)
    (hc0 : c 0 = p) (hd0 : d 0 = p) :
    Tendsto (fun i => Geometry.Comparison.Toponogov.comparisonAngle
      (dist p (centers i)) (dist p (centers i))
      (dist (c (nndist p (centers i))) (d (nndist p (centers i))))) atTop (𝓝 0) := by
  let r : ℕ → ℝ≥0 := fun i => nndist p (centers i)
  let B : ℕ → ℝ := fun i => spatialNeckCoreRadiusConstant epsilon /
    Real.sqrt (metricScalarAt (I := I) g (centers i))
  have hr : ∀ᶠ i in atTop, 0 < r i := by
    filter_upwards [hescape.eventually_gt_atTop 0] with i hi
    exact hi
  have hz : ∀ᶠ i in atTop, dist p (centers i) = (r i : ℝ) :=
    Eventually.of_forall fun _ => rfl
  have hcross : ∀ᶠ i in atTop, ∃ s t : ℝ≥0,
      dist (c s) (centers i) ≤ B i ∧ dist (d t) (centers i) ≤ B i := by
    filter_upwards [eventually_rays_cross_spatialNeck_core_of_scaled_distance_tendsto_atTop
      W hEnorm hsmall hsec p hescape hscaled hc hd hc0 hd0] with i hi
    obtain ⟨s, t, hs, ht, hsc, htc, hsd, htd⟩ := hi
    exact ⟨s, t, by simpa only [dist_comm] using hsd, by simpa only [dist_comm] using htd⟩
  have hthin : Tendsto (fun i => B i / (r i : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := spatialNeckCoreRadiusConstant epsilon)).mul
      (tendsto_inv_atTop_zero.comp hscaled)
    simpa only [B, r, coe_nndist, div_div, div_eq_mul_inv, Function.comp_apply, mul_inv_rev,
      mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul] using hh
  exact Geometry.Comparison.Toponogov.tendsto_comparisonAngle_zero_of_rays_near_common_points
    hc hd hc0 hd0 r centers B hr hz hcross hthin

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckRays.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SeparatedRayCylinderBranch.lean ======
section


noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_trivial_shrinkingCylinderCover_of_rays_comparisonAngle_lower
    (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hP : IsAncientKappaSolution kappa P) (hbase : PointedFlowScalarAtBase P 1)
    (o : TangentOrientationSection P.M) (a b : ℝ≥0 → P.M)
    (ha : ∀ s t, metricDistance (P.S.base.metric 0) (a s) (a t) = dist s t)
    (hb : ∀ s t, metricDistance (P.S.base.metric 0) (b s) (b t) = dist s t)
    (ha0 : a 0 = P.basepoint) (hb0 : b 0 = P.basepoint)
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ᶠ r : ℝ≥0 in atTop, theta ≤ comparisonAngle r r
      (metricDistance (P.S.base.metric 0) (a r) (b r))) :
    ∃ C : ShrinkingCylinderCover P, C.TrivialModel := by
  classical
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace P.M := hP.connected
  let g := P.S.base.metric 0
  let _ : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I3 P.M
  let _ : T3Space P.M := inferInstance
  let _ : RiemannianBundle (fun z : P.M => TangentSpace I3 z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : P.M => TangentSpace I3 z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  let _ : EMetricSpace P.M := EMetricSpace.ofRiemannianMetric I3 P.M
  let _ : CompleteSpace P.M := hP.complete 0 (by simp)
  have hEnorm : IsMetricNorm (I := I3) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I3) g z v
  let _ : MetricSpace P.M := riemMetricSpace (I := I3) (M := P.M)
  let _ : IsRiemannianManifold I3 P.M := ⟨fun z w => by
    rw [edist_dist, riemMetric_dist_eq (I := I3)]
    exact ENNReal.ofReal_toReal
      (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
        (I := I3) z w)⟩
  have hdist (z w : P.M) : dist z w = metricDistance g z w := by
    rw [riemMetric_dist_eq (I := I3), metricDistance,
      riemannianEDistOf_eq_riemannianEDist g hEnorm]
  have ha' : Isometry a := Isometry.of_dist_eq fun s t => (hdist _ _).trans (ha s t)
  have hb' : Isometry b := Isometry.of_dist_eq fun s t => (hdist _ _).trans (hb s t)
  have harad (r : ℝ≥0) : metricDistance g P.basepoint (a r) = r := by
    rw [← ha0, ha]
    change |(0 : ℝ) - r| = r
    simp
  have hbrad (r : ℝ≥0) : metricDistance g P.basepoint (b r) = r := by
    rw [← hb0, hb]
    change |(0 : ℝ) - r| = r
    simp
  have hnoncompact : NoncompactSpace P.M := ⟨by
    intro hc
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall P.basepoint).mp hc.isBounded
    let r : ℝ≥0 := ⟨|B| + 1, by positivity⟩
    have hh : dist (a r) P.basepoint ≤ B := hB (mem_univ _)
    rw [dist_comm, hdist, harad] at hh
    change |B| + 1 ≤ B at hh
    linarith [le_abs_self B]⟩
  rcases (xor_iff_or_and_not_and _ _).mp
      (ancientKappa_three_dimensional_split_branch P hP (by simp [ThreeSpace])) with ⟨hbranch, _⟩
  rcases hbranch with hpositive | ⟨C, hmodel⟩
  · have hsec : HasPositiveSectionalCurvature g :=
      (hasPositiveSectionalCurvature_iff_forall_curvatureOperatorPositiveAt
        g (by simp [ThreeSpace])).mpr (hpositive 0 le_rfl)
    obtain ⟨mark, centers, hnecks, hescape, hscaled⟩ :=
      ancient_kappa_three_exists_escaping_spatial_neck_centers_of_positive_sectional
        P hP hnoncompact hsec P.basepoint spatialNeckControlEpsilon_pos
    let W (i : ℕ) := Classical.choice (hnecks i)
    have hescape' : Tendsto (fun i => dist P.basepoint (centers i)) atTop atTop := by
      simpa only [hdist, metricDistance, g] using hescape
    have hscaled' : Tendsto (fun i => Real.sqrt (metricScalarAt g (centers i)) *
        dist P.basepoint (centers i)) atTop atTop := by
      simpa only [hdist, metricDistance, g, SolutionOn.scalar, SolutionFamily.scalar] using hscaled
    have hzero := tendsto_rays_comparisonAngle_zero_of_spatialNecks W hEnorm le_rfl hsec
      P.basepoint hescape' hscaled' ha' hb' ha0 hb0
    have hradii : Tendsto (fun i => nndist P.basepoint (centers i)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp hescape'
    have hlower : ∀ᶠ i in atTop, theta ≤ comparisonAngle
        (dist P.basepoint (centers i)) (dist P.basepoint (centers i))
        (dist (a (nndist P.basepoint (centers i))) (b (nndist P.basepoint (centers i)))) := by
      filter_upwards [hradii.eventually hangle] with i hi
      simpa only [coe_nndist, hdist, g] using hi
    exact (not_le_of_gt htheta (ge_of_tendsto hzero hlower)).elim
  · rcases hmodel with htrivial | hantipodal | hdiagonal
    · exact ⟨C, htrivial⟩
    · exact (ShrinkingCylinderCover.not_antipodalProductModel P C o hantipodal).elim
    · apply (C.not_eventually_comparisonAngle_lower_of_diagonalModel hdiagonal hbase
        P.basepoint a b harad hbrad htheta).elim
      exact hangle

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SeparatedRayCylinderBranch.lean ======
