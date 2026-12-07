-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBarrierFrontierWeb.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornStructureReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornStructureHonest.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EscapeReindexingReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeBlowupLimitReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ParabolicRescalingReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCanonicalWitnessTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersMinimalFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBoundedCurvatureFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedLocalCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonComposition
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.CurvatureOperator
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Scalar
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.Parabolic
import Submission.DG.Geometry.Metric.RicciSoliton.Models
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelCoveringBall
import Submission.DG.Analysis.Integration.Measure.Riemannian.Scaling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
import Submission.DG.Geometry.Metric.Distance.LocalPullCompactness
import Submission.DG.Geometry.Measure.LocalIsometry
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalNorm
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalIterCov

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBarrierFrontierWeb.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted
  RealizedFiniteHorn.smooth RealizedFiniteHorn.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]


theorem hornRadialPosition_of_hornRadialOuterPosition {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (houter : HornRadialOuterPosition g H ray d) : HornRadialPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mpr houter


theorem hornRadialOuterPosition_of_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hexit : HornRadialExitPositionAtEndChart g H ray d) :
    HornRadialOuterPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mp
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge hexit)


theorem hornRadialOuterPosition_of_endChartTipSideDiameterBound
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_hornRadialExitPositionAtEndChart H ray d hd hzero hlarge
    (hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound g H ray d hd hlarge hdiam)


theorem hornRadialOuterPosition_of_neckEndScaleWindow {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScaleWindow g H ray d) : HornRadialOuterPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mp
    (hornRadialPosition_of_neckEndScaleWindow g H ray d hd hzero hlarge hscale)


theorem hornRadialOuterPosition_of_neckEndScale {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScale g H ray d) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_neckEndScaleWindow H ray d hd hzero hlarge
    (neckEndScaleWindow_of_neckEndScale g H ray d hscale)


theorem nonempty_hornBarriers_of_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hexit : HornRadialExitPositionAtEndChart g H ray d) : Nonempty (HornBarriers H ray d) :=
  nonempty_hornBarriers_of_hornRadialPosition g H ray d hd hzero
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge hexit)


theorem nonempty_hornBarriers_of_endChartTipSideDiameterBound
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) : Nonempty (HornBarriers H ray d) :=
  nonempty_hornBarriers_of_hornRadialPosition g H ray d hd hzero
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge
      (hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound g H ray d hd hlarge
        hdiam))


theorem eventually_div_sqrt_lt_scale_of_scale_diverges {d s : ℕ → ℝ} (hd : ∀ i, 0 < d i)
    (hlarge : Filter.Tendsto (fun i => s i * d i ^ 2) Filter.atTop Filter.atTop)
    {L e : ℝ} (hL : 0 < L) (he : 0 < e) :
    ∀ᶠ i in Filter.atTop, L / Real.sqrt (s i) < e * d i := by
  have hLe : 0 < L / e := div_pos hL he
  have hd2 : ∀ i, 0 < d i ^ 2 := fun i => pow_pos (hd i) 2
  filter_upwards [hlarge.eventually_gt_atTop ((L / e) ^ 2),
    hlarge.eventually_ge_atTop 1] with i hsq hone
  have hs_pos : 0 < s i := by nlinarith [hone, hd2 i]
  have hprod : 0 < s i * d i ^ 2 := mul_pos hs_pos (hd2 i)
  have hlt : L / e < Real.sqrt (s i * d i ^ 2) := by
    rw [Real.lt_sqrt hLe.le]
    exact hsq
  have hsqrt : Real.sqrt (s i * d i ^ 2) = Real.sqrt (s i) * d i := by
    rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq (hd i).le]
  rw [hsqrt] at hlt
  have hmain : L < e * (Real.sqrt (s i) * d i) := by
    have h := mul_lt_mul_of_pos_left hlt he
    have heq : e * (L / e) = L := by field_simp
    rwa [heq] at h
  have hsq_pos : 0 < Real.sqrt (s i) := Real.sqrt_pos.mpr hs_pos
  rw [div_lt_iff₀ hsq_pos]
  calc L < e * (Real.sqrt (s i) * d i) := hmain
    _ = e * d i * Real.sqrt (s i) := by ring

theorem finite_horn_construction_of_bounded_curvature_at_distance
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth :=
  finite_horn_construction_of_boundedAtDistanceShell hkappa hsigma hPhi
    (by
      obtain ⟨e, he, hb⟩ := bounded_curvature_at_distance (kappa := kappa) (sigma := sigma)
        (Phi := Phi) hkappa hsigma hPhi
      exact ⟨e, he, fun eps hp hle X => (hb eps hp hle X).1⟩)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBarrierFrontierWeb.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornStructureReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

theorem not_nonempty_finiteControlledRadius_of_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (h : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ¬ Nonempty (FiniteControlledRadius X) := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X =>
    not_nonempty_finiteControlledRadius_of_boundedAtDistance X (hb eps hp hle X)⟩

theorem finite_horn_construction_of_realizedDistanceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi)
    (h : ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            RealizedDistanceCurvatureEscape X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth := by
  let _ := hkappa
  let _ := hsigma
  let _ := hPhi
  obtain ⟨a, c, ha, ha', hc, hmain⟩ := h
  refine ⟨a, c, ha, ha', hc, fun alpha halpha hle collar hcol => ?_⟩
  obtain ⟨e, he, hstep⟩ := hmain alpha halpha hle collar hcol
  exact ⟨e, he, fun eps hp hlep X hX =>
    hstep eps hp hlep X (realizedDistanceCurvatureEscape_of_finiteControlledRadius hX)⟩

theorem finite_horn_construction_iff_realizedDistanceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    (∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            RealizedDistanceCurvatureEscape X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) ↔
    (∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) := by
  constructor
  · rintro ⟨a, c, ha, ha', hc, hmain⟩
    exact ⟨a, c, ha, ha', hc, fun alpha halpha hle collar hcol =>
      (hmain alpha halpha hle collar hcol).imp fun e he =>
        ⟨he.1, fun eps hp hlep X hX =>
          he.2 eps hp hlep X (realizedDistanceCurvatureEscape_of_finiteControlledRadius hX)⟩⟩
  · rintro ⟨a, c, ha, ha', hc, hmain⟩
    refine ⟨a, c, ha, ha', hc, fun alpha halpha hle collar hcol => ?_⟩
    obtain ⟨e, he, hstep⟩ := hmain alpha halpha hle collar hcol
    refine ⟨e, he, fun eps hp hlep X hX => ?_⟩
    obtain ⟨F⟩ :=
      (nonempty_finiteControlledRadius_iff_realizedDistanceCurvatureEscape X).mpr hX
    exact hstep eps hp hlep X F

def NoSubsequenceCurvatureEscapeShell (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ¬ SubsequenceCurvatureEscape X

theorem subsequenceCurvatureEscape_of_finiteControlledRadius
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) : SubsequenceCurvatureEscape X :=
  (subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X
    (half_pos h.radius_pos)
    (h.inner_bound (h.radius / 2) (half_pos h.radius_pos)
      (by linarith [h.radius_pos]))).mpr
    (not_boundedAtDistance_of_distanceCurvatureEscape X
      (distanceCurvatureEscape_of_finiteControlledRadius h))

theorem noSubsequenceCurvatureEscapeShell_of_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (h : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hs =>
    not_boundedAtDistance_of_subsequenceCurvatureEscape hs (hb eps hp hle X)⟩

theorem boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, r, he₁, hr, hs⟩ := hsmall
  obtain ⟨e₂, he₂, hn⟩ := h
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
  by_contra hf
  exact hn eps hp (le_trans hle (min_le_right e₁ e₂)) X
    ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X hr
      (hs eps hp (le_trans hle (min_le_left e₁ e₂)) X)).mpr hf)

theorem noSubsequenceCurvatureEscapeShell_iff_boundedAtDistanceShell_of_smallScale
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi ↔
      BoundedAtDistanceShell.{u} kappa sigma Phi :=
  ⟨boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell hsmall,
    noSubsequenceCurvatureEscapeShell_of_boundedAtDistanceShell⟩

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

def EndChartSectionSubendCapture (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
    H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i} ∧
    ∀ (hx : ray.point (d i) ∈ H.subend (tailIndex g H)) (p : Sphere 2),
      (endChart g H (ray.point (d i)) hx).F (p, 0) ∈ H.subend j

omit [SigmaCompactSpace W] in
theorem hornRadialExitPositionAtEndChart_of_endChartSectionSubendCapture
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (h : EndChartSectionSubendCapture g H ray d) :
    HornRadialExitPositionAtEndChart g H ray d := by
  intro e he he10
  filter_upwards [h (e / 2) (by linarith) (by linarith)] with i hi
  intro hx x hxfar
  obtain ⟨j, hjball, hjsec⟩ := hi
  by_contra hcon
  have hmem : x ∈ H.subend j := by
    by_contra hnot
    exact absurd (GlobalNeckCrossSection.outer_side_of_center_in_subend g H
      (endChart g H (ray.point (d i)) hx).cross j (hjsec hx) x hnot) hcon
  have hlt : dist (x : UniformSpace.Completion W) H.endpoint < (1 + e / 2) * d i := hjball hmem
  have hmul : (1 + e / 2) * d i < (1 + e) * d i :=
    mul_lt_mul_of_pos_right (by linarith) (hd i).1
  linarith

theorem finite_horn_barriers_of_endChartSectionSubendCapture
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (endData : EndGeometry H)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (h : EndChartSectionSubendCapture g H ray d) : Nonempty (HornBarriers H ray d) :=
  finite_horn_barriers_of_hornRadialExitPositionAtEndChart H endData ray d hd hzero hlarge
    (hornRadialExitPositionAtEndChart_of_endChartSectionSubendCapture H ray d hd h)

theorem not_endChartTipSide_le_transverseScale {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    ¬ (∀ᶠ i in Filter.atTop, ∀ (hx : ray.point (d i) ∈ H.subend (tailIndex g H))
        (E : EndChart g H (ray.point (d i)) hx), ∀ x : W,
        E.cross.tube.height x ≤ 1 / 2 →
          dist x (ray.point (d i)) ≤
            transverseShortcutConstant W / Real.sqrt (metricScalarAt g (ray.point (d i)))) := by
  intro hcont
  obtain ⟨i, ⟨⟨⟨hpair, hbound⟩, hbig⟩, hgood⟩⟩ :=
    ((((endChart_tipSide_pair_height_and_dist H ray d hd hzero hlarge (3 / 4)
        (by norm_num) (by norm_num)).and hcont).and
      (hlarge.eventually_ge_atTop (max 1 ((transverseShortcutConstant W / (3 / 4)) ^ 2 + 1)))).and
      (eventually_mem_tail g H ray d hd hzero)).exists
  obtain ⟨hxle, _hyeq, hdist⟩ := hpair hgood (endChart g H (ray.point (d i)) hgood)
  have hle := hbound hgood (endChart g H (ray.point (d i)) hgood)
    (ray.point ((1 - 3 / 4) * d i)) hxle
  have hdpos : 0 < d i := (hd i).1
  have hs_pos : 0 < metricScalarAt g (ray.point (d i)) := by
    have hone : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
      le_trans (le_max_left _ _) hbig
    nlinarith [hone, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hchain : (3 / 4) * d i ≤
      transverseShortcutConstant W / Real.sqrt (metricScalarAt g (ray.point (d i))) :=
    le_trans hdist hle
  have hmul : (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) ≤
      transverseShortcutConstant W := by
    have h := (le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mp hchain
    nlinarith [h]
  have hroot : transverseShortcutConstant W / (3 / 4) <
      Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
    have hsqrt : Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) =
        Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
      rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hdpos.le]
    rw [← hsqrt, Real.lt_sqrt (div_nonneg (transverseShortcutConstant_pos W).le (by norm_num))]
    have hsq : (transverseShortcutConstant W / (3 / 4)) ^ 2 + 1 ≤
        metricScalarAt g (ray.point (d i)) * d i ^ 2 := le_trans (le_max_right _ _) hbig
    linarith
  have hgt : transverseShortcutConstant W <
      (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) := by
    have h := mul_lt_mul_of_pos_left hroot (by norm_num : (0 : ℝ) < 3 / 4)
    calc transverseShortcutConstant W = (3 / 4) * (transverseShortcutConstant W / (3 / 4)) := by
          field_simp
      _ < (3 / 4) * (Real.sqrt (metricScalarAt g (ray.point (d i))) * d i) := h
      _ = (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) := by ring
  linarith

private theorem div_sqrt_lt_mul_of_scaled {L eta s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (h : L / Real.sqrt (s * d ^ 2) < eta) : L / Real.sqrt s < d * eta := by
  have hsqrt : Real.sqrt (s * d ^ 2) = Real.sqrt s * d := by
    rw [Real.sqrt_mul hs.le, Real.sqrt_sq hd.le]
  rw [hsqrt] at h
  have hne : Real.sqrt s ≠ 0 := by positivity
  calc L / Real.sqrt s = d * (L / (Real.sqrt s * d)) := by field_simp
    _ < d * eta := mul_lt_mul_of_pos_left h hd

omit [SigmaCompactSpace W] in
theorem endChartSectionSubendCapture_of_subendRadialNesting
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hnest : SubendRadialNesting g H d) : EndChartSectionSubendCapture g H ray d := by
  intro e he he10
  filter_upwards [hnest (e / 2) (by linarith) (by linarith),
    hlarge.eventually_ge_atTop (max 1 ((4 * transverseShortcutConstant W / e) ^ 2 + 1))]
    with i hnest_i hbig
  obtain ⟨j, hjsub, hjout⟩ := hnest_i
  have hdpos : 0 < d i := (hd i).1
  have hsmul : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
    le_trans (le_max_left _ _) hbig
  have hspos : 0 < metricScalarAt g (ray.point (d i)) := by
    nlinarith [hsmul, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hspread : transverseShortcutConstant W /
      Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) < e / 4 := by
    have hT : 0 < transverseShortcutConstant W := transverseShortcutConstant_pos W
    have hpos : 0 < 4 * transverseShortcutConstant W / e := div_pos (by linarith) he
    have hlt : 4 * transverseShortcutConstant W / e <
        Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) := by
      rw [Real.lt_sqrt hpos.le]
      have h2 : (4 * transverseShortcutConstant W / e) ^ 2 + 1 ≤
          metricScalarAt g (ray.point (d i)) * d i ^ 2 := le_trans (le_max_right _ _) hbig
      linarith
    have hdiv := div_lt_div_of_pos_left hT hpos hlt
    have heq : transverseShortcutConstant W / (4 * transverseShortcutConstant W / e) = e / 4 := by
      field_simp
    rwa [heq] at hdiv
  have hdiam : transverseShortcutConstant W /
      Real.sqrt (metricScalarAt g (ray.point (d i))) < d i * (e / 4) :=
    div_sqrt_lt_mul_of_scaled hspos hdpos hspread
  have hjout' : ∀ x : W, x ∈ H.subend j →
      dist (x : UniformSpace.Completion W) H.endpoint < (1 + e / 2) * d i := hjout
  refine ⟨j, fun x hx => ?_, fun hx p => ?_⟩
  · show dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i
    exact lt_of_lt_of_le (hjout' x hx) (mul_le_mul_of_nonneg_right (by linarith) hdpos.le)
  · refine hjsub ?_
    set E := endChart g H (ray.point (d i)) hx with hE
    have hsec : E.F (p, 0) ∈ E.cross.tube.sectionSet (1 / 2) := by
      rw [← GlobalNeckTube.range_sectionMap E.cross.tube (1 / 2)]
      exact ⟨p, E.cross.center_eq p⟩
    have hbound := EndChart.section_diameter_le E _ hsec
    have htri := dist_triangle ((E.F (p, 0)) : UniformSpace.Completion W)
      ((ray.point (d i)) : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq, dist_comm (E.F (p, 0)) (ray.point (d i)),
      ray.radial (d i) (hd i)] at htri
    have hspread' : dist (ray.point (d i)) (E.F (p, 0)) < d i * (e / 4) :=
      lt_of_le_of_lt hbound hdiam
    have hrew : d i * (e / 4) + d i = (1 + e / 2 / 2) * d i := by ring
    have hgoal : dist ((E.F (p, 0) : UniformSpace.Completion W)) H.endpoint <
        (1 + e / 2 / 2) * d i := by
      rw [← hrew]
      linarith
    exact hgoal

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornStructureReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornStructureHonest.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

def EscapeFiniteHornRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      RealizedDistanceCurvatureEscape X → Nonempty (RealizedFiniteHorn X.toFlowSequence)

def FiniteControlledRadiusFiniteHornRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      Nonempty (FiniteControlledRadius X) → Nonempty (RealizedFiniteHorn X.toFlowSequence)

theorem escapeFiniteHornRealization_iff_finiteControlledRadiusFiniteHornRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    EscapeFiniteHornRealization.{u} kappa sigma Phi ↔
      FiniteControlledRadiusFiniteHornRealization.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, hmain⟩
    exact ⟨e, he, fun eps hp hle X hX =>
      hmain eps hp hle X (realizedDistanceCurvatureEscape_of_finiteControlledRadius hX.some)⟩
  · rintro ⟨e, he, hmain⟩
    exact ⟨e, he, fun eps hp hle X hX =>
      hmain eps hp hle X
        ((nonempty_finiteControlledRadius_iff_realizedDistanceCurvatureEscape X).mpr hX)⟩

theorem escapeFiniteHornRealization_of_finiteHornConstruction
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) :
    EscapeFiniteHornRealization.{u} kappa sigma Phi := by
  obtain ⟨alphaMax, collarMin, haMax, haMax', hcMin, hmain⟩ := h
  obtain ⟨e, he, hstep⟩ :=
    hmain (alphaMax / 2) (half_pos haMax) (by linarith) (max collarMin 1) (le_max_left _ _)
  refine ⟨e, he, fun eps hp hle X hX => ?_⟩
  obtain ⟨H, _⟩ := hstep eps hp hle X
    ((nonempty_finiteControlledRadius_iff_realizedDistanceCurvatureEscape X).mpr hX).some
  exact ⟨H⟩

theorem finiteControlledRadiusFiniteHornRealization_of_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (h : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    FiniteControlledRadiusFiniteHornRealization.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, he, fun eps hp hle X hX => ?_⟩
  exact absurd hX (not_nonempty_finiteControlledRadius_of_boundedAtDistance X (hb eps hp hle X))

theorem nonempty_realizedFiniteHorn_of_curvatureEscapeRealization_of_escapeFiniteHornRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hesc : CurvatureEscapeRealization.{u} kappa sigma Phi)
    (hhorn : EscapeFiniteHornRealization.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        ¬ BoundedAtDistance X → Nonempty (RealizedFiniteHorn X.toFlowSequence) := by
  obtain ⟨e₁, he₁, h₁⟩ := hesc
  obtain ⟨e₂, he₂, h₂⟩ := hhorn
  exact ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X hne =>
    h₂ eps hp (le_trans hle (min_le_right e₁ e₂)) X
      ((nonempty_finiteControlledRadius_iff_realizedDistanceCurvatureEscape X).mp
        (h₁ eps hp (le_trans hle (min_le_left e₁ e₂)) X hne))⟩

theorem boundedAtDistanceShell_of_escapeFiniteHornRealization_of_coneLimitProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hesc : CurvatureEscapeRealization.{u} kappa sigma Phi)
    (hhorn : EscapeFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitProducer.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistance_of_curvatureEscapeRealization_of_finiteHornConstruction_of_coneLimitProducer
    hesc (escapeFiniteHornRealization_iff_finiteControlledRadiusFiniteHornRealization.mp hhorn)
    hcone

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornStructureHonest.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EscapeReindexingReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

def ConeLimitEscapeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      SubsequenceCurvatureEscape X → Nonempty (ConeFlowLimit X.toFlowSequence)

theorem coneLimitEscapeShell_iff_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ConeLimitEscapeShell.{u} kappa sigma Phi ↔
      NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hsub =>
      coneFlowLimit_not_nonempty (X := X.toFlowSequence) (h eps hp hle X hsub)⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hsub => (h eps hp hle X hsub).elim⟩

theorem boundedAtDistanceShell_iff_coneLimitEscapeShell_of_smallScale
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r) :
    BoundedAtDistanceShell.{u} kappa sigma Phi ↔ ConeLimitEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, r, he₁, hr, hs⟩ := hsmall
  constructor
  · rintro ⟨e₂, he₂, hb⟩
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X hsub => ?_⟩
    exact (boundedAtDistance_iff_subsequenceCurvatureEscape_coneFlowLimit X hr
      (hs eps hp (le_trans hle (min_le_left e₁ e₂)) X)).mp
      (hb eps hp (le_trans hle (min_le_right e₁ e₂)) X) hsub
  · rintro ⟨e₂, he₂, hc⟩
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
    by_contra hf
    exact coneFlowLimit_not_nonempty (X := X.toFlowSequence)
      (hc eps hp (le_trans hle (min_le_right e₁ e₂)) X
        ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X hr
          (hs eps hp (le_trans hle (min_le_left e₁ e₂)) X)).mpr hf))

theorem boundedAtDistanceShell_of_smallScale_of_coneLimitEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : ConeLimitEscapeShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  (boundedAtDistanceShell_iff_coneLimitEscapeShell_of_smallScale hsmall).mpr h

theorem boundedAtDistanceShell_of_smallScale_of_finiteHornRealization_of_coneLimitProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hhorn : FiniteControlledRadiusFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitProducer.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, r, he₁, hr, hs⟩ := hsmall
  obtain ⟨e₂, he₂, h₂⟩ := hhorn
  obtain ⟨e₃, he₃, h₃⟩ := hcone
  refine ⟨min (min e₁ e₂) e₃, lt_min (lt_min he₁ he₂) he₃, fun eps hp hle X => ?_⟩
  have hle₁ : eps ≤ e₁ := le_trans hle (le_trans (min_le_left (min e₁ e₂) e₃) (min_le_left e₁ e₂))
  have hle₂ : eps ≤ e₂ := le_trans hle (le_trans (min_le_left (min e₁ e₂) e₃) (min_le_right e₁ e₂))
  have hle₃ : eps ≤ e₃ := le_trans hle (min_le_right (min e₁ e₂) e₃)
  by_contra hf
  obtain ⟨k, hk, hF⟩ := exists_reindex_nonempty_finiteControlledRadius_of_subsequenceCurvatureEscape
    (X := X) ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X hr
      (hs eps hp hle₁ X)).mpr hf)
  obtain ⟨H⟩ := h₂ eps hp hle₂ (X.reindex k hk) hF
  exact coneFlowLimit_not_nonempty (X := (X.reindex k hk).toFlowSequence)
    (h₃ eps hp hle₃ (X.reindex k hk) ⟨H⟩)

theorem boundedAtDistanceShell_of_smallScale_of_escapeFiniteHornRealization_of_coneLimitProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hhorn : EscapeFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitProducer.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_smallScale_of_finiteHornRealization_of_coneLimitProducer hsmall
    (escapeFiniteHornRealization_iff_finiteControlledRadiusFiniteHornRealization.mp hhorn) hcone

theorem curvatureEscapeRealization_of_smallScale_of_finiteHornRealization_of_coneLimitProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hhorn : FiniteControlledRadiusFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitProducer.{u} kappa sigma Phi) :
    CurvatureEscapeRealization.{u} kappa sigma Phi :=
  curvatureEscapeRealization_of_boundedAtDistance
    (boundedAtDistanceShell_of_smallScale_of_finiteHornRealization_of_coneLimitProducer
      hsmall hhorn hcone)

theorem finiteHornConeLimitProducer_iff_not_nonempty_realizedFiniteHorn
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    FiniteHornConeLimitProducer.{u} kappa sigma Phi ↔
      ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ¬ Nonempty (RealizedFiniteHorn X.toFlowSequence) := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hX =>
      coneFlowLimit_not_nonempty (X := X.toFlowSequence) (h eps hp hle X hX)⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hX => absurd hX (h eps hp hle X)⟩

theorem exists_uniformly_locally_bounded_not_globally_bounded :
    ∃ f : ℕ → ℕ → ℝ, ∃ d : ℕ → ℕ → ℝ,
      (∀ rho : ℝ, 0 < rho → ∃ C : ℝ, ∀ i n, d i n ≤ rho → f i n ≤ C) ∧
        ¬ ∃ C : ℝ, ∀ i n, f i n ≤ C := by
  refine ⟨fun _ n => (n : ℝ), fun _ n => (n : ℝ), ?_, ?_⟩
  · intro rho _h
    exact ⟨rho, fun _ n hn => hn⟩
  · rintro ⟨C, hC⟩
    have h₁ : ((Nat.ceil (C + 1) : ℕ) : ℝ) ≤ C := hC 0 (Nat.ceil (C + 1))
    have h₂ : C + 1 ≤ ((Nat.ceil (C + 1) : ℕ) : ℝ) := Nat.le_ceil (C + 1)
    linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EscapeReindexingReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeBlowupLimitReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

structure ConeBlowupLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  delta : ℝ
  delta_pos : 0 < delta
  flow : PointedFlowData.{u, 0, 0} I3 (RealTimeInterval.closed (-delta) 0 (by linarith))
  limit_complete : MetricComplete (flow.atTime 0)
  patch : Set flow.M
  open_patch : IsOpen patch
  compact_patch : IsCompact (closure patch)
  connected_patch : IsConnected patch
  base_mem : flow.basepoint ∈ patch
  cone : ConeChart (flow.S.base.metric 0) patch
  nonflat : ∃ x ∈ patch, metricScalarAt (flow.S.base.metric 0) x ≠ 0
  nonnegative : ∀ s ∈ Set.Icc (-delta) 0, SecLower (flow.S.base.metric s) 0 patch
  normalized : PointedFlowScalarAtBase flow 1
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  scale_tendsto : Filter.Tendsto scale Filter.atTop Filter.atTop
  map : ∀ i, PartialDiffeomorph I3 I3 flow.M (X.term (subseq i)).M ∞
  contains_patch : ∀ i, patch ⊆ (map i).source
  window : ∀ᶠ i in Filter.atTop,
    Set.Icc (-delta / scale i) 0 ⊆ (X.interval (subseq i)).carrier
  rate : ℕ → ℝ
  rate_pos : ∀ i, 0 < rate i
  rate_tendsto : Filter.Tendsto rate Filter.atTop (nhds 0)
  annular_convergence : ∀ K : Set flow.M, IsCompact K → K ⊆ patch → ∀ m : ℕ,
    ∀ᶠ i in Filter.atTop, Nonempty (MetricComparisonOn (fun s => flow.S.base.metric s)
      (rescaledMetric (X.term (subseq i)).S 0 (scale i) (scale_pos i))
      (map i) K (Set.Icc (-delta) 0) m (rate i))

namespace ConeBlowupLimit

variable {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
  {X : NormalizedSequence.{u} eps kappa sigma Phi}

def toConeFlowLimit (L : ConeBlowupLimit X) : ConeFlowLimit X.toFlowSequence where
  delta := L.delta
  delta_pos := L.delta_pos
  flow := L.flow
  patch := L.patch
  open_patch := L.open_patch
  compact_patch := L.compact_patch
  connected_patch := L.connected_patch
  base_mem := L.base_mem
  cone := L.cone
  nonnegative := L.nonnegative
  normalized := L.normalized
  subseq := L.subseq
  strictMono := L.strictMono
  scale := L.scale
  scale_pos := L.scale_pos
  scale_tendsto := L.scale_tendsto
  map := L.map
  contains_patch := L.contains_patch
  window := L.window
  converges := by
    intro K hK hKU m eps heps
    filter_upwards [L.annular_convergence K hK hKU m,
      L.rate_tendsto.eventually (eventually_lt_nhds heps)] with i hi hri
    exact ⟨(hi.some).mono (subset_refl K) le_rfl hri.le⟩

theorem false (L : ConeBlowupLimit X) : False :=
  solution_cone_terminal_exclusion L.flow.S L.flow.isSolution (by linarith [L.delta_pos])
    (by intro t ht; exact ht) (by intro t ht; exact ht) L.patch L.cone L.nonnegative L.nonflat

theorem not_subsequenceCurvatureEscape (L : ConeBlowupLimit X) :
    ¬ SubsequenceCurvatureEscape X :=
  fun _ => L.false

end ConeBlowupLimit

theorem not_nonempty_coneBlowupLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} :
    ¬ Nonempty (ConeBlowupLimit X) :=
  fun h => h.elim fun L => L.false

def ConeBlowupLimitRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      SubsequenceCurvatureEscape X → Nonempty (ConeBlowupLimit X)

theorem coneLimitEscapeShell_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    ConeLimitEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hsub =>
    (hb eps hp hle X hsub).map fun L => L.toConeFlowLimit⟩

theorem noSubsequenceCurvatureEscapeShell_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X =>
    fun hsub => (hb eps hp hle X hsub).elim fun L => L.not_subsequenceCurvatureEscape hsub⟩

theorem coneBlowupLimitRealization_iff_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ConeBlowupLimitRealization.{u} kappa sigma Phi ↔
      NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi :=
  ⟨noSubsequenceCurvatureEscapeShell_of_coneBlowupLimitRealization,
    fun ⟨e, he, hn⟩ => ⟨e, he, fun eps hp hle X hsub => (hn eps hp hle X hsub).elim⟩⟩

theorem coneLimitEscapeShell_iff_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ConeLimitEscapeShell.{u} kappa sigma Phi ↔
      ConeBlowupLimitRealization.{u} kappa sigma Phi :=
  ⟨fun h => coneBlowupLimitRealization_iff_noSubsequenceCurvatureEscapeShell.mpr
      (coneLimitEscapeShell_iff_noSubsequenceCurvatureEscapeShell.mp h),
    coneLimitEscapeShell_of_coneBlowupLimitRealization⟩

theorem boundedAtDistanceShell_of_smallScale_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_smallScale_of_coneLimitEscapeShell hsmall
    (coneLimitEscapeShell_of_coneBlowupLimitRealization h)

theorem curvatureEscapeRealization_of_smallScale_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    CurvatureEscapeRealization.{u} kappa sigma Phi :=
  curvatureEscapeRealization_of_boundedAtDistance
    (boundedAtDistanceShell_of_smallScale_of_coneBlowupLimitRealization hsmall h)

theorem boundedAtDistanceShell_of_modelCurvatureBound_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) (hsigma : 0 < sigma)
    (hPhi : AdmissiblePinchingFunction Phi)
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e, r, he, hr, hb⟩ := exists_pos_curvatureBoundedWithin_of_modelScale hmod
  exact boundedAtDistanceShell_of_smallScale_of_coneBlowupLimitRealization
    ⟨e, r, he, hr, fun eps hp hle X => hb eps hp hle sigma hsigma Phi hPhi X⟩ h

private def emptyConeChart :
    ConeChart (euclideanMetric (E := ThreeSpace)) (∅ : Set ThreeSpace) where
  surface := EuclideanSpace ℝ (Fin 2)
  metric := euclideanMetric (E := EuclideanSpace ℝ (Fin 2))
  map :=
    { toPartialEquiv :=
        { toFun := fun _ => (0 : ThreeSpace)
          invFun := fun _ => (0, 0)
          source := ∅
          target := ∅
          map_source' := fun x hx => absurd hx (by simp)
          map_target' := fun x hx => absurd hx (by simp)
          left_inv' := fun x hx => absurd hx (by simp)
          right_inv' := fun x hx => absurd hx (by simp) }
      open_source := isOpen_empty
      open_target := isOpen_empty
      contMDiffOn_toFun := fun x hx => absurd hx (by simp)
      contMDiffOn_invFun := fun x hx => absurd hx (by simp) }
  positive_radius := fun z hz => absurd hz (by simp)
  target_eq := rfl
  radial_metric := fun z hz => absurd hz (by simp)

theorem exists_coneChart_not_exists_metricScalarAt_ne_zero :
    ∃ (g : SmoothRiemannianMetric I3 ThreeSpace) (U : Set ThreeSpace),
      Nonempty (ConeChart g U) ∧ ¬ ∃ x ∈ U, metricScalarAt g x ≠ 0 :=
  ⟨euclideanMetric (E := ThreeSpace), ∅, ⟨⟨emptyConeChart⟩, by simp⟩⟩

theorem exists_metricScalarAt_ne_zero :
    ∃ g : SmoothRiemannianMetric I3 ThreeSpace, ∃ x : ThreeSpace, metricScalarAt g x ≠ 0 :=
  ⟨DifferentialGeometry.PDE.RicciFlow.StandardCap.metric, 0, by
    rw [DifferentialGeometry.PDE.RicciFlow.StandardCap.metricScalarAt_zero]
    norm_num⟩

theorem exists_curvatureOperatorNonnegative_and_metricScalarAt_ne_zero :
    ∃ g : SmoothRiemannianMetric I3 ThreeSpace,
      (∀ x : ThreeSpace, metricAlgebraicCurvatureTensorAt (I := I3) (M := ThreeSpace) g x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I3) (M := ThreeSpace)) ∧
      ∃ x : ThreeSpace, metricScalarAt g x ≠ 0 :=
  ⟨DifferentialGeometry.PDE.RicciFlow.StandardCap.metric,
    fun x => DifferentialGeometry.PDE.RicciFlow.StandardCap.metric_curvatureOperator_nonnegative x,
    0, by
      rw [DifferentialGeometry.PDE.RicciFlow.StandardCap.metricScalarAt_zero]
      norm_num⟩

theorem exists_metricScalarAt_ne_zero_of_finiteHorn {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W]
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) :
    ∃ x : W, metricScalarAt g x ≠ 0 := by
  obtain ⟨i, hi⟩ := H.curvature_diverges 0
  obtain ⟨d, hd, _hdle, hmem⟩ := H.cofinal_axial i
  exact ⟨H.axial.point (d / 2),
    ne_of_gt (hi _ (hmem (d / 2) ⟨by linarith, by linarith⟩))⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeBlowupLimitReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ParabolicRescalingReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

theorem metricPullbackTendsto_reindex
    {X : PointedFlowSeq (I := I)}
    {L : PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : MetricPullbackTendsto (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    MetricPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x v w
  exact (h t ht x v w).comp hφ.tendsto_atTop

theorem scalarPullbackTendsto_reindex
    {X : PointedFlowSeq (I := I)}
    {L : PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : ScalarPullbackTendsto (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    ScalarPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  exact (h t ht x).comp hφ.tendsto_atTop

theorem ricciPullbackTendsto_reindex
    {X : PointedFlowSeq (I := I)}
    {L : PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : RicciPullbackTendsto (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    RicciPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x v w
  exact (h t ht x v w).comp hφ.tendsto_atTop

theorem ricNormPullback_reindex
    {X : PointedFlowSeq (I := I)}
    {L : PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : RicNormPullback (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    RicNormPullback (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  exact (h t ht x).comp hφ.tendsto_atTop

def SourceDomainMetricDataReindexing
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)}
    {subseq : Nat → Nat}
    (Φ : PointedCGHMaps (I := I) X P subseq) (φ : Nat → Nat) (hφ : StrictMono φ) : Prop :=
  ∀ D : ∀ k : Nat, SourceDomainMetricData (I := I) Φ k,
    ∃ D' : ∀ k : Nat, SourceDomainMetricData (I := I) (Φ.compSubseq φ hφ) k,
      ∀ (k : Nat) (K : Set P.M) (p : Nat) (t : Real),
        (D' k).derivNormSupOn (I := I) K p t = (D (φ k)).derivNormSupOn (I := I) K p t

theorem smoothCGHConverges_compSubseq_of_sourceDomainMetricDataReindexing
    {X : PointedFlowSeq (I := I)}
    {L : PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (hc : SmoothCGHConverges (I := I) X L subseq)
    (φ : Nat → Nat) (hφ : StrictMono φ)
    (h : SourceDomainMetricDataReindexing (I := I) hc.spatial.maps φ hφ) :
    Nonempty (SmoothCGHConverges (I := I) X L (subseq ∘ φ)) := by
  obtain ⟨D', hD'⟩ := h hc.spatial.metrics.domain
  refine ⟨{
    spatial := {
      maps := hc.spatial.maps.compSubseq φ hφ
      metrics := {
        domain := D'
        converges := by
          intro K hK p t ht ε hε
          obtain ⟨k0, hk0⟩ := hc.spatial.metrics.converges K hK p t ht ε hε
          refine ⟨k0, fun k hk => ?_⟩
          obtain ⟨hsrc, hbound⟩ := hk0 (φ k) (le_trans hk hφ.le_apply)
          exact ⟨by simpa only [PointedCGHMaps.compSubseq_source] using hsrc,
            by rw [hD' k K p t]; exact hbound⟩ } }
    metric_converges := metricPullbackTendsto_reindex (I := I) hc.metric_converges φ hφ
    scalar_converges := scalarPullbackTendsto_reindex (I := I) hc.scalar_converges φ hφ
    ricci_converges := ricciPullbackTendsto_reindex (I := I) hc.ricci_converges φ hφ
    ricciNorm_converges := ricNormPullback_reindex (I := I) hc.ricciNorm_converges φ hφ
    spacetime := {
      converges_on_windows := by
        intro K hK p a b hab ε hε
        obtain ⟨k0, hk0⟩ := hc.spacetime.converges_on_windows K hK p a b hab ε hε
        refine ⟨k0, fun k hk => ?_⟩
        obtain ⟨hsrc, hbound⟩ := hk0 (φ k) (le_trans hk hφ.le_apply)
        exact ⟨by simpa only [PointedCGHMaps.compSubseq_source] using hsrc,
          fun t ht => by rw [hD' k K p t]; exact hbound t ht⟩ } }⟩

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

noncomputable abbrev parabolicRescale {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier) :
    PointedFlowData.{u, 0, 0} I3 (parabolicInterval D t Q ht) where
  M := F.M
  topology := F.topology
  charted := F.charted
  smooth := F.smooth
  sigmaCompact := F.sigmaCompact
  t2 := F.t2
  t2TangentBundle := F.t2TangentBundle
  basepoint := F.basepoint
  S := parabolicSolution (I := I3) F.S t Q hQ ht
  isSolution := parabolicSolution_isSolutionOn (I := I3) F.S F.isSolution t Q hQ ht

@[simp] theorem parabolicRescale_basepoint {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier) :
    (parabolicRescale F t Q hQ ht).basepoint = F.basepoint := rfl

@[simp] theorem parabolicRescale_solution {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier) :
    (parabolicRescale F t Q hQ ht).S =
      parabolicSolution (I := I3) F.S t Q hQ ht := rfl

theorem parabolicRescale_metric {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) :
    (parabolicRescale F t Q hQ ht).S.base.metric s =
      DifferentialGeometry.scaleMetric (I := I3) Q hQ
        (F.S.base.metric (parabolicTime t Q s)) := by
  rw [parabolicRescale_solution, parabolicSolution_metric]

theorem parabolicRescale_scalar {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (x : F.M) :
    (parabolicRescale F t Q hQ ht).S.scalar s x =
      Q⁻¹ * F.S.scalar (parabolicTime t Q s) x := by
  rw [parabolicRescale_solution, parabolicSolution_scalar]

theorem parabolicRescale_rm04 {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (x : F.M) (v : Fin 4 → TangentSpace I3 x) :
    metricRm04At (I := I3) ((parabolicRescale F t Q hQ ht).S.base.metric s) x v =
      Q * metricRm04At (I := I3) (F.S.base.metric (parabolicTime t Q s)) x v := by
  have h := congrArg (fun A : Tensor04At (I := I3) (M := F.M) x => A v)
    (parabolicSolution_rm04 (I := I3) F.S t Q hQ ht s x)
  simpa only [parabolicRescale_solution, SolutionFamily.rm04, metricRm04_apply,
    smul_apply, smul_eq_mul] using h

theorem parabolicRescale_rmNormSq {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (x : F.M) :
    Tensor0SBundle.normSq0S (I := I3) ((parabolicRescale F t Q hQ ht).S.base.metric s) x 4
        (metricRm04At (I := I3) ((parabolicRescale F t Q hQ ht).S.base.metric s) x) =
      (Q⁻¹) ^ 2 * Tensor0SBundle.normSq0S (I := I3)
        (F.S.base.metric (parabolicTime t Q s)) x 4
        (metricRm04At (I := I3) (F.S.base.metric (parabolicTime t Q s)) x) := by
  have h := parabolicRmNormSq (I := I3) F.S t Q hQ ht s x
  simpa only [parabolicRescale_solution, SolutionFamily.rm04, metricRm04_apply] using h

theorem parabolicRescale_scalarAtBase {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (hbase : F.S.scalar t F.basepoint = Q) :
    PointedFlowScalarAtBase (parabolicRescale F t Q hQ ht) 1 := by
  have hcoe : (parabolicRescale F t Q hQ ht).basepoint = F.basepoint := rfl
  change (parabolicRescale F t Q hQ ht).S.scalar 0
    (parabolicRescale F t Q hQ ht).basepoint = 1
  rw [hcoe, parabolicRescale_scalar, parabolicTime_zero, hbase]
  field_simp

theorem parabolicRescale_curvDerivNormSq {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (y : F.M) :
    curvDerivNormSq (I := I3) 0 ((parabolicRescale F t Q hQ ht).S.base.metric s) y =
      (Q⁻¹) ^ 2 * curvDerivNormSq (I := I3) 0
        (F.S.base.metric (parabolicTime t Q s)) y := by
  have h₁ : curvCovDeriv (I := I3) (M := F.M)
      ((parabolicRescale F t Q hQ ht).S.base.metric s) 0 =
      metricRm04 (I := I3) (M := F.M)
        ((parabolicRescale F t Q hQ ht).S.base.metric s) := rfl
  have h₂ : curvCovDeriv (I := I3) (M := F.M)
      (F.S.base.metric (parabolicTime t Q s)) 0 =
      metricRm04 (I := I3) (M := F.M) (F.S.base.metric (parabolicTime t Q s)) := rfl
  rw [curvDerivNormSq, curvDerivNormSq, h₁, h₂, metricRm04_apply, metricRm04_apply]
  exact parabolicRescale_rmNormSq F t Q hQ ht s y

theorem secLower_scaleMetric {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (c a : ℝ) (hc : 0 < c) (U : Set M) :
    SecLower (DifferentialGeometry.scaleMetric (I := I3) c hc g) a U ↔
      SecLower g (c * a) U := by
  have hrm : ∀ x : M, metricRm04At (I := I3)
      (DifferentialGeometry.scaleMetric (I := I3) c hc g) x =
        c • metricRm04At (I := I3) g x := fun x =>
    (by simpa only [metricRm04_apply] using metricRm_scale (I := I3) c hc g x)
  constructor
  · intro h x hx v w
    have h₁ := h x hx v w
    have h₂ := congrArg (fun A : Tensor04At (I := I3) (M := M) x =>
      A (fun i : Fin 4 => ![v, w, w, v] i)) (hrm x)
    simp only [smul_apply, smul_eq_mul] at h₂
    simp only [scaleMetric_inner] at h₁
    rw [h₂] at h₁
    refine (mul_le_mul_iff_of_pos_left hc).mp ?_
    have heq : a * (c * g.inner x v v * (c * g.inner x w w) -
        (c * g.inner x v w) ^ 2) =
        c * (c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)) := by
      ring
    rw [heq] at h₁
    exact h₁
  · intro h x hx v w
    have h₁ := h x hx v w
    have h₂ := congrArg (fun A : Tensor04At (I := I3) (M := M) x =>
      A (fun i : Fin 4 => ![v, w, w, v] i)) (hrm x)
    simp only [smul_apply, smul_eq_mul] at h₂
    simp only [scaleMetric_inner]
    rw [h₂]
    have heq : a * (c * g.inner x v v * (c * g.inner x w w) -
        (c * g.inner x v w) ^ 2) =
        c * (c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h₁ hc.le

theorem secLower_scaleMetric_zero {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (c : ℝ) (hc : 0 < c) (U : Set M) :
    SecLower (DifferentialGeometry.scaleMetric (I := I3) c hc g) 0 U ↔ SecLower g 0 U := by
  simpa using secLower_scaleMetric g c 0 hc U

theorem secLower_parabolicRescale {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (U : Set F.M) :
    SecLower ((parabolicRescale F t Q hQ ht).S.base.metric s) 0 U ↔
      SecLower (F.S.base.metric (parabolicTime t Q s)) 0 U := by
  rw [parabolicRescale_metric]
  exact secLower_scaleMetric_zero (F.S.base.metric (parabolicTime t Q s)) Q hQ U

def ParabolicRmBallBound {D : RealTimeInterval} (F : PointedFlowData.{u, 0, 0} I3 D)
    (s scale ρ C : ℝ) : Prop :=
  ∀ y : F.M,
    ENNReal.ofReal scale *
        riemannianEDistOf (I := I3) (F.S.base.metric s) F.basepoint y ≤
      ENNReal.ofReal ρ →
    curvDerivNormSq (I := I3) 0 (F.S.base.metric s) y ≤ C

theorem parabolicRescale_rmBallBound_iff {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s scale ρ C : ℝ) :
    ParabolicRmBallBound (parabolicRescale F t Q hQ ht) s scale ρ C ↔
      ParabolicRmBallBound F (parabolicTime t Q s) (Real.sqrt Q * scale) ρ (Q ^ 2 * C) := by
  have hcoef : Q ^ 2 * (Q⁻¹) ^ 2 = 1 := by
    field_simp
  have hcoef' : (Q⁻¹) ^ 2 * Q ^ 2 = 1 := by
    rw [mul_comm, hcoef]
  have hdist : ∀ y : F.M,
      riemannianEDistOf (I := I3) ((parabolicRescale F t Q hQ ht).S.base.metric s)
          (parabolicRescale F t Q hQ ht).basepoint y =
        ENNReal.ofReal (Real.sqrt Q) *
          riemannianEDistOf (I := I3) (F.S.base.metric (parabolicTime t Q s))
            F.basepoint y := by
    intro y
    rw [parabolicRescale_basepoint, parabolicRescale_metric, edistOf_scale]
  have hkey : ∀ e : ℝ≥0∞,
      ENNReal.ofReal (Real.sqrt Q * scale) * e =
        ENNReal.ofReal scale * (ENNReal.ofReal (Real.sqrt Q) * e) := by
    intro e
    calc ENNReal.ofReal (Real.sqrt Q * scale) * e
        = (ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal scale) * e := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
      _ = ENNReal.ofReal scale * (ENNReal.ofReal (Real.sqrt Q) * e) := by
          rw [mul_comm (ENNReal.ofReal (Real.sqrt Q)) (ENNReal.ofReal scale), mul_assoc]
  have hscaled : ∀ y : F.M,
      ENNReal.ofReal scale *
          riemannianEDistOf (I := I3) ((parabolicRescale F t Q hQ ht).S.base.metric s)
            (parabolicRescale F t Q hQ ht).basepoint y ≤ ENNReal.ofReal ρ ↔
        ENNReal.ofReal (Real.sqrt Q * scale) *
          riemannianEDistOf (I := I3) (F.S.base.metric (parabolicTime t Q s)) F.basepoint y ≤
            ENNReal.ofReal ρ := by
    intro y
    rw [hdist y]
    exact ⟨fun h => by
      rw [hkey]
      exact h, fun h => by
      rw [← hkey]
      exact h⟩
  constructor
  · intro h y hy
    have hy' := (hscaled y).mpr hy
    have h₁ := h y hy'
    rw [parabolicRescale_curvDerivNormSq] at h₁
    calc curvDerivNormSq (I := I3) 0 (F.S.base.metric (parabolicTime t Q s)) y
        = Q ^ 2 * ((Q⁻¹) ^ 2 *
            curvDerivNormSq (I := I3) 0 (F.S.base.metric (parabolicTime t Q s)) y) := by
          rw [← mul_assoc, hcoef, one_mul]
      _ ≤ Q ^ 2 * C := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · intro h y hy
    have hy' := (hscaled y).mp hy
    have h₁ := h y hy'
    rw [parabolicRescale_curvDerivNormSq]
    calc (Q⁻¹) ^ 2 * curvDerivNormSq (I := I3) 0
          (F.S.base.metric (parabolicTime t Q s)) y
        ≤ (Q⁻¹) ^ 2 * (Q ^ 2 * C) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = C := by rw [← mul_assoc, hcoef', one_mul]

theorem normalizedSequence_zero_mem {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    0 ∈ (X.interval i).carrier := by
  rw [X.carrier_eq i]
  exact ⟨by linarith [X.depth_pos i], le_rfl⟩

noncomputable abbrev parabolicRescaledSlice {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    PointedFlowData.{u, 0, 0} I3
      (parabolicInterval (X.interval i) 0 (X.scale i) (normalizedSequence_zero_mem X i)) :=
  parabolicRescale (X.term i) 0 (X.scale i) (X.scale_pos i) (normalizedSequence_zero_mem X i)

theorem parabolicRescaledSlice_metric_eq_rescaledMetric {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) (s : ℝ) :
    (parabolicRescaledSlice X i).S.base.metric s =
      rescaledMetric (I := I3) (X.term i).S 0 (X.scale i) (X.scale_pos i) s := by
  rw [parabolicRescale_metric]
  rfl

theorem parabolicRescaledSlice_rmBallBound_iff {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) (s scale ρ C : ℝ) :
    ParabolicRmBallBound (parabolicRescaledSlice X i) s scale ρ C ↔
      ParabolicRmBallBound (X.term i) (parabolicTime 0 (X.scale i) s)
        (Real.sqrt (X.scale i) * scale) ρ ((X.scale i) ^ 2 * C) :=
  parabolicRescale_rmBallBound_iff (X.term i) 0 (X.scale i) (X.scale_pos i)
    (normalizedSequence_zero_mem X i) s scale ρ C

def TerminalScaledRmBallBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start ρ C : ℝ) : Prop :=
  ∀ i, ∀ s ∈ Set.Icc start 0,
    ParabolicRmBallBound (X.term i) (parabolicTime 0 (X.scale i) s)
      (Real.sqrt (X.scale i)) ρ ((X.scale i) ^ 2 * C)

theorem parabolicRescaledSlice_rmBallBound_of_terminalScaledRmBallBound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {start ρ C : ℝ}
    (h : TerminalScaledRmBallBound X start ρ C) :
    ∀ i, ∀ s ∈ Set.Icc start 0,
      ParabolicRmBallBound (parabolicRescaledSlice X i) s 1 ρ C := by
  intro i s hs
  rw [parabolicRescaledSlice_rmBallBound_iff, mul_one]
  exact h i s hs

structure RescaledLimitFlow {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  delta : ℝ
  delta_pos : 0 < delta
  flow : PointedFlowData.{u, 0, 0} I3 (RealTimeInterval.closed (-delta) 0 (by linarith))
  limit_complete : MetricComplete (flow.atTime 0)
  normalized : PointedFlowScalarAtBase flow 1
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  scale_tendsto : Filter.Tendsto scale Filter.atTop Filter.atTop
  scale_eq : ∀ i, scale i = X.scale (subseq i)
  map : ∀ i, PartialDiffeomorph I3 I3 flow.M (X.term (subseq i)).M ∞
  window : ∀ᶠ i in Filter.atTop,
    Set.Icc (-delta / scale i) 0 ⊆ (X.interval (subseq i)).carrier
  rate : ℕ → ℝ
  rate_pos : ∀ i, 0 < rate i
  rate_tendsto : Filter.Tendsto rate Filter.atTop (nhds 0)
  annular_convergence : ∀ K : Set flow.M, IsCompact K → ∀ m : ℕ,
    ∀ᶠ i in Filter.atTop, Nonempty (MetricComparisonOn (fun s => flow.S.base.metric s)
      (rescaledMetric (X.term (subseq i)).S 0 (scale i) (scale_pos i))
      (map i) K (Set.Icc (-delta) 0) m (rate i))

structure LimitConeData {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : RescaledLimitFlow X) where
  patch : Set L.flow.M
  open_patch : IsOpen patch
  compact_patch : IsCompact (closure patch)
  connected_patch : IsConnected patch
  base_mem : L.flow.basepoint ∈ patch
  cone : ConeChart (L.flow.S.base.metric 0) patch
  nonflat : ∃ x ∈ patch, metricScalarAt (L.flow.S.base.metric 0) x ≠ 0
  nonnegative : ∀ s ∈ Set.Icc (-L.delta) 0, SecLower (L.flow.S.base.metric s) 0 patch
  contains_patch : ∀ i, patch ⊆ (L.map i).source

namespace RescaledLimitFlow

variable {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
  {X : NormalizedSequence.{u} eps kappa sigma Phi}

noncomputable def toConeBlowupLimit (L : RescaledLimitFlow X) (D : LimitConeData L) :
    ConeBlowupLimit X where
  delta := L.delta
  delta_pos := L.delta_pos
  flow := L.flow
  limit_complete := L.limit_complete
  patch := D.patch
  open_patch := D.open_patch
  compact_patch := D.compact_patch
  connected_patch := D.connected_patch
  base_mem := D.base_mem
  cone := D.cone
  nonflat := D.nonflat
  nonnegative := D.nonnegative
  normalized := L.normalized
  subseq := L.subseq
  strictMono := L.strictMono
  scale := L.scale
  scale_pos := L.scale_pos
  scale_tendsto := L.scale_tendsto
  map := L.map
  contains_patch := D.contains_patch
  window := L.window
  rate := L.rate
  rate_pos := L.rate_pos
  rate_tendsto := L.rate_tendsto
  annular_convergence := fun K hK _ m => L.annular_convergence K hK m

theorem false (L : RescaledLimitFlow X) (D : LimitConeData L) : False :=
  (L.toConeBlowupLimit D).false

end RescaledLimitFlow

def ParabolicConeUpgradeRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, SubsequenceCurvatureEscape X →
      ∃ L : RescaledLimitFlow X, Nonempty (LimitConeData L)

theorem coneBlowupLimitRealization_of_parabolicConeUpgradeRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ParabolicConeUpgradeRealization.{u} kappa sigma Phi) :
    ConeBlowupLimitRealization.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, he, fun eps hp hle X hsub => ?_⟩
  obtain ⟨L, ⟨D⟩⟩ := hb eps hp hle X hsub
  exact ⟨L.toConeBlowupLimit D⟩

theorem noSubsequenceCurvatureEscapeShell_of_parabolicConeUpgradeRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ParabolicConeUpgradeRealization.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hsub => by
    obtain ⟨L, ⟨D⟩⟩ := hb eps hp hle X hsub
    exact L.false D⟩

theorem coneLimitEscapeShell_of_parabolicConeUpgradeRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ParabolicConeUpgradeRealization.{u} kappa sigma Phi) :
    ConeLimitEscapeShell.{u} kappa sigma Phi :=
  coneLimitEscapeShell_of_coneBlowupLimitRealization
    (coneBlowupLimitRealization_of_parabolicConeUpgradeRealization h)

theorem parabolicConeUpgradeRealization_iff_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ParabolicConeUpgradeRealization.{u} kappa sigma Phi ↔
      NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  constructor
  · exact noSubsequenceCurvatureEscapeShell_of_parabolicConeUpgradeRealization
  · rintro ⟨e, he, hno⟩
    exact ⟨e, he, fun eps hp hle X hsub => (hno eps hp hle X hsub).elim⟩

theorem not_nonempty_limitConeData {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : RescaledLimitFlow X) :
    ¬ Nonempty (LimitConeData L) :=
  fun h => h.elim fun D => L.false D

theorem secLower_zero_euclideanMetric (U : Set ThreeSpace) :
    SecLower (euclideanMetric (E := ThreeSpace)) 0 U := by
  intro x _ v w
  rw [DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero x]
  simp

theorem secLower_zero_scaleMetric_euclideanMetric (c : ℝ) (hc : 0 < c)
    (U : Set ThreeSpace) :
    SecLower
      (DifferentialGeometry.scaleMetric (I := I3) c hc (euclideanMetric (E := ThreeSpace)))
      0 U :=
  (secLower_scaleMetric_zero (euclideanMetric (E := ThreeSpace)) c hc U).mpr
    (secLower_zero_euclideanMetric U)

theorem parabolicRmBallBound_of_flat_slice {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (s scale ρ : ℝ)
    (hflat : ∀ y : F.M, metricRm04At (I := I3) (F.S.base.metric s) y = 0) :
    ParabolicRmBallBound F s scale ρ 0 := by
  intro y _
  rw [curvDerivNormSq]
  have hzero : curvCovDeriv (I := I3) (M := F.M) (F.S.base.metric s) 0 =
      metricRm04 (I := I3) (M := F.M) (F.S.base.metric s) := rfl
  rw [hzero, metricRm04_apply, hflat y]
  simpa using ((Tensor0SBundle.normSq0S_eq_zero_iff (I := I3)
    (F.S.base.metric s) y 4 0).mpr rfl).le

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ParabolicRescalingReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCanonicalWitnessTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball
  image_riemannianClosedBall_eq_of_isometric_on_compact_ball)
open DifferentialGeometry.Geometry.Measure
  (riemannianVolumeMeasure_image_eq_of_injective_local_isometry)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I3 M} {eps C C1 C2 alpha : ℝ} {x : M} {U : Set M}

section Scaling

variable (c : ℝ) (hc : 0 < c)

private theorem div_sqrt_inv_mul_eq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a / Real.sqrt (c⁻¹ * b) = Real.sqrt c * (a / Real.sqrt b) := by
  rw [Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv, mul_comm (Real.sqrt c)⁻¹, ← div_div,
    div_inv_eq_mul, mul_comm]

private theorem scaled_volume_factor {c : ℝ} (hc : 0 < c) (a b : ℝ) (hb : 0 < b) :
    a / (c⁻¹ * b * Real.sqrt (c⁻¹ * b)) = Real.sqrt c ^ 3 * (a / (b * Real.sqrt b)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = c :=
    ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, Real.sq_sqrt hc.le⟩
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_sq hs.le, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg s)), Real.sqrt_inv,
    Real.sqrt_sq hs.le]
  field_simp

omit [T2Space M] [SigmaCompactSpace M] in
theorem metricScalarAt_scaleMetric_pos (hQ : 0 < metricScalarAt g x) :
    0 < metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x := by
  rw [metricScalarAt_scaleMetric]
  exact mul_pos (inv_pos.mpr hc) hQ

omit [T2Space M] [SigmaCompactSpace M] in
theorem scaleMetric_normalized_eq (hQ : 0 < metricScalarAt g x) :
    DifferentialGeometry.scaleMetric (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x)
        (metricScalarAt_scaleMetric_pos c hc hQ) (DifferentialGeometry.scaleMetric c hc g) =
      DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, metricScalarAt_scaleMetric]
  field_simp

omit [T2Space M] [SigmaCompactSpace M] in
def SpatialOrderedNeckChain.scaleMetric (ch : SpatialOrderedNeckChain g eps U) :
    SpatialOrderedNeckChain (DifferentialGeometry.scaleMetric c hc g) eps U where
  count := ch.count
  count_pos := ch.count_pos
  centers := ch.centers
  necks i := (ch.necks i).scaleMetric c hc
  lo := ch.lo
  hi := ch.hi
  lo_lt_hi := ch.lo_lt_hi
  inside := ch.inside
  swept_eq := ch.swept_eq
  transition_increasing := ch.transition_increasing

omit [T2Space M] [SigmaCompactSpace M] in
def SpatialLocalNeck.scaleMetric (n : SpatialLocalNeck g eps x U) :
    SpatialLocalNeck (DifferentialGeometry.scaleMetric c hc g) eps x U where
  neck := n.neck.scaleMetric c hc
  region_eq := n.region_eq
  boundary_eq := n.boundary_eq

omit [T2Space M] [SigmaCompactSpace M] in
def SpatialLocalCap.scaleMetric (L : SpatialLocalCap g eps x U) :
    SpatialLocalCap (DifferentialGeometry.scaleMetric c hc g) eps x U where
  core := L.core
  core_inside := L.core_inside
  center_inside := L.center_inside
  coreModel := L.coreModel
  tube := L.tube
  tubeMap := L.tubeMap
  tube_domain := L.tube_domain
  tube_eq := L.tube_eq
  union_eq := L.union_eq
  overlap_eq := L.overlap_eq
  inner_boundary := L.inner_boundary
  outer_boundary := L.outer_boundary
  boundary_eq := L.boundary_eq
  boundaries_disjoint := L.boundaries_disjoint
  chain := L.chain.scaleMetric c hc
  coreBoundaryMap := L.coreBoundaryMap
  core_boundary_eq := L.core_boundary_eq

omit [T2Space M] [SigmaCompactSpace M] in
def SpatialRoundComponent.scaleMetric (R : SpatialRoundComponent g eps x U) :
    SpatialRoundComponent (DifferentialGeometry.scaleMetric c hc g) eps x U := by
  refine {
    Z := R.Z
    topology := R.topology
    charted := R.charted
    smooth := R.smooth
    t2 := R.t2
    compact := R.compact
    connected := R.connected
    metric := R.metric
    p := R.p
    scalar_one := R.scalar_one
    constant_curvature := R.constant_curvature
    map := R.map
    source_eq := R.source_eq
    target_eq := R.target_eq
    center_eq := R.center_eq
    Q_pos := metricScalarAt_scaleMetric_pos c hc R.Q_pos
    comparison := ?_
    metric_bounds := ?_ }
  · rw [scaleMetric_normalized_eq c hc R.Q_pos]
    exact R.comparison
  · intro z v
    have h := R.metric_bounds z v
    rw [scaleMetric_inner, metricScalarAt_scaleMetric]
    have he : ∀ a : ℝ, c⁻¹ * metricScalarAt g x * (c * a) = metricScalarAt g x * a := by
      intro a
      field_simp
    rw [he]
    exact h

omit [T2Space M] [SigmaCompactSpace M] in
theorem deep_scaleMetric {T : Set M}
    (deep : ∀ y ∈ T, 10000 / Real.sqrt (metricScalarAt g x) ≤ metricDistance g x y) :
    ∀ y ∈ T, 10000 / Real.sqrt (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x) ≤
      metricDistance (DifferentialGeometry.scaleMetric c hc g) x y := by
  intro y hy
  rw [metricScalarAt_scaleMetric, div_sqrt_inv_mul_eq hc, metricDistance_scaleMetric]
  exact mul_le_mul_of_nonneg_left (deep y hy) (Real.sqrt_nonneg c)

def SpatialCanonicalAlternative.scaleMetric :
    SpatialCanonicalAlternative g eps C x U →
      SpatialCanonicalAlternative (DifferentialGeometry.scaleMetric c hc g) eps C x U
  | .neck data => .neck (data.scaleMetric c hc)
  | .cap data deep => .cap (data.scaleMetric c hc) (deep_scaleMetric c hc deep)
  | .positive whole data sec => .positive whole data (by
      have : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
      refine (secLower_scaleMetric g c _ hc U).mpr ?_
      rw [metricScalarAt_scaleMetric]
      convert sec using 1
      field_simp)
  | .round whole data => .round whole (data.scaleMetric c hc)

omit [SigmaCompactSpace M] in
@[simp] theorem SpatialCanonicalAlternative.scaleMetric_requiresVolume
    (A : SpatialCanonicalAlternative g eps C x U) :
    (A.scaleMetric c hc).requiresVolume = A.requiresVolume := by
  cases A <;> rfl

def SpatialCanonicalWitness.scaleMetric (W : SpatialCanonicalWitness g eps C1 C2 x) :
    SpatialCanonicalWitness (DifferentialGeometry.scaleMetric c hc g) eps C1 C2 x := by
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  refine {
    Q_pos := metricScalarAt_scaleMetric_pos c hc W.Q_pos
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    domain := W.domain
    center_inside := W.center_inside
    radius := Real.sqrt c * W.radius
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := W.alternative.scaleMetric c hc
    volume := ?_
    gradient := ?_ }
  · rw [metricScalarAt_scaleMetric, ← one_div, div_sqrt_inv_mul_eq hc, one_div]
    exact mul_le_mul_of_nonneg_left W.radius_lower hsc
  · rw [metricScalarAt_scaleMetric, div_sqrt_inv_mul_eq hc]
    exact mul_le_mul_of_nonneg_left W.radius_upper hsc
  · rw [riemannianBallOf_scaleMetric]
    exact W.ball_inside
  · rw [show 2 * (Real.sqrt c * W.radius) = Real.sqrt c * (2 * W.radius) by ring,
      riemannianBallOf_scaleMetric]
    exact W.inside_ball
  · intro y hy
    rw [metricScalarAt_scaleMetric, metricScalarAt_scaleMetric]
    have h := W.scalar_bounds y hy
    constructor
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h.1 hci
    · rw [mul_left_comm C2]
      exact mul_le_mul_of_nonneg_left h.2 hci
  · intro y hy
    have h := W.rm_bound y hy
    rw [metricRm_scale, normSq0S_scale, Real.sqrt_mul (pow_nonneg hci 4), sqrt_normSq0S_smul,
      abs_of_pos hc, metricScalarAt_scaleMetric]
    have h4 : Real.sqrt ((c⁻¹) ^ 4) = c⁻¹ * c⁻¹ := by
      rw [show (c⁻¹) ^ 4 = (c⁻¹ * c⁻¹) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hci hci)]
    rw [h4]
    calc c⁻¹ * c⁻¹ * (c * Real.sqrt (normSq0S g y 4 (metricRm04 g y)))
        = c⁻¹ * Real.sqrt (normSq0S g y 4 (metricRm04 g y)) := by field_simp
      _ ≤ c⁻¹ * (C2 * metricScalarAt g x) := mul_le_mul_of_nonneg_left h hci
      _ = C2 * (c⁻¹ * metricScalarAt g x) := by ring
  · intro hv
    have hv' : W.alternative.requiresVolume := by
      simpa only [SpatialCanonicalAlternative.scaleMetric_requiresVolume] using hv
    have h := W.volume hv'
    rw [volume_scale_apply, metricScalarAt_scaleMetric, scaled_volume_factor hc _ _ W.Q_pos,
      ENNReal.ofReal_mul (pow_nonneg hsc 3), ENNReal.ofReal_pow hsc]
    have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [hdim]
    gcongr
  · intro v
    have hd : MDifferentiableAt I3 𝓘(ℝ, ℝ) (metricScalarAt g) x :=
      (metricScalar_smooth g).mdifferentiableAt (by simp)
    have hfun : metricScalarAt (DifferentialGeometry.scaleMetric c hc g) =
        c⁻¹ • metricScalarAt g := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      exact metricScalarAt_scaleMetric c hc g y
    have hgrad := W.gradient v
    rw [hfun, const_smul_mfderiv hd]
    change |c⁻¹ * (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
      C2 * (c⁻¹ • metricScalarAt g) x * Real.sqrt ((c⁻¹ • metricScalarAt g) x) *
        Real.sqrt ((DifferentialGeometry.scaleMetric c hc g).inner x v v)
    simp only [Pi.smul_apply, smul_eq_mul, scaleMetric_inner]
    refine (le_of_eq (abs_mul _ _)).trans ?_
    rw [abs_of_pos (inv_pos.mpr hc), Real.sqrt_mul hci, Real.sqrt_mul hc.le, Real.sqrt_inv]
    refine (mul_le_mul_of_nonneg_left hgrad hci).trans (le_of_eq ?_)
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    field_simp

@[simp] theorem SpatialCanonicalWitness.scaleMetric_domain
    (W : SpatialCanonicalWitness g eps C1 C2 x) :
    (W.scaleMetric c hc).domain = W.domain := rfl

@[simp] theorem SpatialCanonicalWitness.scaleMetric_radius
    (W : SpatialCanonicalWitness g eps C1 C2 x) :
    (W.scaleMetric c hc).radius = Real.sqrt c * W.radius := rfl

theorem SpatialCanonicalWitness.capTubeHasNeckChart.scaleMetric
    {W : SpatialCanonicalWitness g eps C1 C2 x} (h : W.capTubeHasNeckChart alpha) :
    (W.scaleMetric c hc).capTubeHasNeckChart alpha := by
  intro cap depth heq
  change W.alternative.scaleMetric c hc = SpatialCanonicalAlternative.cap cap depth at heq
  cases halt : W.alternative with
  | neck data =>
    rw [halt] at heq
    cases heq
  | cap data deep =>
    rw [halt] at heq
    change SpatialCanonicalAlternative.cap (data.scaleMetric c hc) _ = _ at heq
    cases heq
    obtain ⟨v, nk, hnk⟩ := h data deep halt
    exact ⟨v, nk.scaleMetric c hc, hnk⟩
  | positive whole data sec =>
    rw [halt] at heq
    cases heq
  | round whole data =>
    rw [halt] at heq
    cases heq

end Scaling

section Isometry

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N] {h : SmoothRiemannianMetric I3 N}

private def isoSource (e : PartialDiffeomorph I3 I3 N M ∞) : TopologicalSpace.Opens N :=
  ⟨e.source, e.open_source⟩

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem isLocalDiffeomorph_isoSource (e : PartialDiffeomorph I3 I3 N M ∞) :
    IsLocalDiffeomorph I3 I3 ∞ (fun p : isoSource e => e p) := fun p =>
  IsLocalDiffeomorphAt.comp (K := I3) (P := M) (isLocalDiffeomorph_subtype_val (isoSource e) p)
    (e.isLocalDiffeomorphAt I3 I3 ∞ p.2)

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem mfderiv_isoSource (e : PartialDiffeomorph I3 I3 N M ∞) (p : isoSource e)
    (v : TangentSpace I3 p) :
    mfderiv I3 I3 (fun q : isoSource e => e q) p v = mfderiv I3 I3 e p v := by
  have he : MDifferentiableAt I3 I3 e (p : N) := e.mdifferentiableAt (by decide) p.2
  have hv : MDifferentiableAt I3 I3 (Subtype.val : isoSource e → N) p :=
    (isLocalDiffeomorph_subtype_val (isoSource e)).mdifferentiable (by decide) p
  have hc : mfderiv I3 I3 (fun q : isoSource e => e q) p =
      (mfderiv I3 I3 e p).comp (mfderiv I3 I3 (Subtype.val : isoSource e → N) p) :=
    mfderiv_comp p he hv
  rw [hc, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem localPull_isoSource_eq (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w) :
    localPullMetric h (Subtype.val : isoSource e → N) (isLocalDiffeomorph_subtype_val _) =
      localPullMetric g (fun q : isoSource e => e q) (isLocalDiffeomorph_isoSource e) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [localPullMetric_inner, localPullMetric_inner, mfderiv_isoSource, mfderiv_isoSource,
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  exact (hiso p p.2 v w).symm

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricScalarAt_eq_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) : metricScalarAt g (e z) = metricScalarAt h z := by
  have h1 := metricScalarAt_localPull h (Subtype.val : isoSource e → N)
    (isLocalDiffeomorph_subtype_val _) ⟨z, hz⟩
  have h2 := metricScalarAt_localPull g (fun q : isoSource e => e q)
    (isLocalDiffeomorph_isoSource e) ⟨z, hz⟩
  rw [localPull_isoSource_eq e hiso] at h1
  exact h2.symm.trans h1

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem rmNormSq_eq_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) :
    normSq0S g (e z) 4 (metricRm04At g (e z)) = normSq0S h z 4 (metricRm04At h z) := by
  have h1 := normSq0S_metricRm04At_localPullMetric h (Subtype.val : isoSource e → N)
    (isLocalDiffeomorph_subtype_val _) ⟨z, hz⟩
  have h2 := normSq0S_metricRm04At_localPullMetric g (fun q : isoSource e => e q)
    (isLocalDiffeomorph_isoSource e) ⟨z, hz⟩
  rw [localPull_isoSource_eq e hiso] at h1
  exact h2.symm.trans h1

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricRm04At_eq_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) (u : Fin 4 → TangentSpace I3 z) :
    metricRm04At g (e z) (fun i => mfderiv I3 I3 e z (u i)) = metricRm04At h z u := by
  have h1 := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric h
    (Subtype.val : isoSource e → N) (isLocalDiffeomorph_subtype_val _) ⟨z, hz⟩ u
  have h2 := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric g
    (fun q : isoSource e => e q) (isLocalDiffeomorph_isoSource e) ⟨z, hz⟩ u
  rw [localPull_isoSource_eq e hiso] at h1
  calc metricRm04At g (e z) (fun i => mfderiv I3 I3 e z (u i))
      = metricRm04At g (e z) (fun i => mfderiv I3 I3 (fun q : isoSource e => e q)
          (⟨z, hz⟩ : isoSource e) (u i)) := by
        congr 1
        funext i
        exact (mfderiv_isoSource e ⟨z, hz⟩ (u i)).symm
    _ = metricRm04At h z (fun i => mfderiv I3 I3 (Subtype.val : isoSource e → N)
          (⟨z, hz⟩ : isoSource e) (u i)) := h2.symm.trans h1
    _ = metricRm04At h z u := by
        congr 1
        funext i
        exact mfderiv_subtype_val_apply (isoSource e) ⟨z, hz⟩ (u i)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem mfderiv_metricScalarAt_eq_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) (v : TangentSpace I3 z) :
    (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (metricScalarAt g) (e z) (mfderiv I3 I3 e z v)) =
      mfderiv I3 𝓘(ℝ, ℝ) (metricScalarAt h) z v := by
  let p : isoSource e := ⟨z, hz⟩
  have hfun : (fun q : isoSource e => metricScalarAt h q) =
      fun q : isoSource e => metricScalarAt g (e q) :=
    funext fun q => (metricScalarAt_eq_of_isometryOn e hiso q.2).symm
  have hh : MDifferentiableAt I3 𝓘(ℝ, ℝ) (metricScalarAt h) z :=
    (metricScalar_smooth h).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I3 𝓘(ℝ, ℝ) (metricScalarAt g) (e z) :=
    (metricScalar_smooth g).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt I3 I3 (Subtype.val : isoSource e → N) p :=
    (isLocalDiffeomorph_subtype_val (isoSource e)).mdifferentiable (by decide) p
  have hphi : MDifferentiableAt I3 I3 (fun q : isoSource e => e q) p :=
    (isLocalDiffeomorph_isoSource e).mdifferentiable (by decide) p
  have h4 : mfderiv I3 I3 (Subtype.val : isoSource e → N) p v = v :=
    mfderiv_subtype_val_apply (I := I3) (isoSource e) p v
  have h5 : mfderiv I3 I3 (fun q : isoSource e => e q) p v = mfderiv I3 I3 e z v :=
    mfderiv_isoSource e p v
  have h0 : (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt h q) p v) =
      (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt g (e q)) p v) :=
    congrArg (fun f : isoSource e → ℝ => (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) f p v)) hfun
  have hA : (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt h q) p v) =
      (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (metricScalarAt h) z v) := by
    have hc := mfderiv_comp_apply p hh hval v
    rw [h4] at hc
    exact hc
  have hB : (show ℝ from
        mfderiv I3 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt g (e q)) p v) =
      (show ℝ from mfderiv I3 𝓘(ℝ, ℝ) (metricScalarAt g) (e z) (mfderiv I3 I3 e z v)) := by
    have hc := mfderiv_comp_apply p hg hphi v
    rw [h5] at hc
    exact hc
  exact hB.symm.trans (h0.symm.trans hA)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem secLower_image_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {K : ℝ} {V : Set N} (hV : V ⊆ e.source) (hsec : SecLower h K V) :
    SecLower g K (e '' V) := by
  rintro _ ⟨y, hy, rfl⟩ v' w'
  let L := (e.isLocalDiffeomorphAt I3 I3 ∞ (hV hy)).mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ u, L u = mfderiv I3 I3 e y u := fun u => rfl
  obtain ⟨v, rfl⟩ := L.surjective v'
  obtain ⟨w, rfl⟩ := L.surjective w'
  rw [hL, hL, hiso y (hV hy), hiso y (hV hy), hiso y (hV hy)]
  have hrm := metricRm04At_eq_of_isometryOn e hiso (hV hy) (fun i : Fin 4 => ![v, w, w, v] i)
  have hvec : (fun i : Fin 4 => mfderiv I3 I3 e y (![v, w, w, v] i)) =
      fun i : Fin 4 => ![mfderiv I3 I3 e y v, mfderiv I3 I3 e y w, mfderiv I3 I3 e y w,
        mfderiv I3 I3 e y v] i := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at hrm
  rw [hrm]
  exact hsec y hy v w

end Isometry


section Transport

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N] {h : SmoothRiemannianMetric I3 N}

omit [T2Space M] [SigmaCompactSpace M] in
def MetricComparisonOn.mapIsometry {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
    [IsManifold J ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
    {k : ℝ → SmoothRiemannianMetric J Z} {g₁ : ℝ → SmoothRiemannianMetric I3 N}
    {g₂ : ℝ → SmoothRiemannianMetric I3 M} {F : Z → N} {V : Set Z} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (C : MetricComparisonOn k g₁ F V times order eps)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ s, ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      (g₂ s).inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = (g₁ s).inner z v w)
    (hF : ∀ y ∈ V, MDifferentiableAt J I3 F y) (hV : ∀ y ∈ V, F y ∈ e.source) :
    MetricComparisonOn k g₂ (fun y => e (F y)) V times order eps where
  pullback := C.pullback
  pullback_eq s y hy v := by
    have hc : mfderiv J I3 (fun y => e (F y)) y =
        (mfderiv I3 I3 e (F y)).comp (mfderiv J I3 F y) :=
      mfderiv_comp y (e.mdifferentiableAt (by decide) (hV y hy)) (hF y hy)
    rw [C.pullback_eq s y hy v, hc, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hiso s (F y) (hV y hy)]
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem scaleMetric_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {p : N} (hp : p ∈ e.source) (hQ : 0 < metricScalarAt h p)
    (hQ' : 0 < metricScalarAt g (e p)) :
    ∀ (_ : ℝ), ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      (DifferentialGeometry.scaleMetric (metricScalarAt g (e p)) hQ' g).inner (e z)
          (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) =
        (DifferentialGeometry.scaleMetric (metricScalarAt h p) hQ h).inner z v w := by
  intro _ z hz v w
  rw [scaleMetric_inner, scaleMetric_inner, metricScalarAt_eq_of_isometryOn e hiso hp,
    hiso z hz v w]

omit [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N] in
private theorem center_mem_neckWindow {eps : ℝ} (heps : 0 < eps) (c : Sphere 2) :
    ((c, 0) : Cylinder) ∈ (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ : Set Cylinder) :=
  ⟨trivial, neg_neg_of_pos (inv_pos.mpr heps), inv_pos.mpr heps⟩

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def SpatialNeck.pushforward {p : N} (nk : SpatialNeck h eps p) (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map z ∈ e.source) :
    SpatialNeck g eps (e p) := by
  have hp : p ∈ e.source := by
    have h0 := hwin _ (center_mem_neckWindow nk.eps_pos nk.center)
    rwa [nk.center_eq] at h0
  have hQ : 0 < metricScalarAt g (e p) := by
    rw [metricScalarAt_eq_of_isometryOn e hiso hp]
    exact nk.Q_pos
  exact {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hQ
    cylinder := nk.cylinder
    map := nk.map.trans e
    center := nk.center
    center_eq := by rw [partialDiffeomorph_trans_apply, nk.center_eq]
    domain := fun z hz => ⟨nk.domain hz, hwin z hz⟩
    comparison := nk.comparison.mapIsometry e
      (scaleMetric_isometryOn e hiso hp nk.Q_pos hQ)
      (fun y hy => nk.map.mdifferentiableAt (by decide) (nk.domain hy)) hwin }

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
@[simp] theorem SpatialNeck.pushforward_map {p : N} (nk : SpatialNeck h eps p)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map z ∈ e.source) :
    (nk.pushforward e hiso hwin).map = nk.map.trans e := rfl

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem axial_fderiv_trans_eq (m₀ m₁ : PartialDiffeomorph IC I3 Cylinder N ∞)
    (e : PartialDiffeomorph I3 I3 N M ∞) {z : Cylinder} (hz : z ∈ m₀.source)
    (hzs : m₀ z ∈ e.source) :
    fderiv ℝ (fun a : ℝ => ((m₁.trans e).symm ((m₀.trans e) (z.1, a))).2) z.2 1 =
      fderiv ℝ (fun a : ℝ => (m₁.symm (m₀ (z.1, a))).2) z.2 1 := by
  have hev : (fun a : ℝ => ((m₁.trans e).symm ((m₀.trans e) (z.1, a))).2) =ᶠ[nhds z.2]
      fun a : ℝ => (m₁.symm (m₀ (z.1, a))).2 := by
    have hmem : {a : ℝ | (z.1, a) ∈ m₀.source ∧ m₀ (z.1, a) ∈ e.source} ∈ nhds z.2 := by
      have hc : ContinuousAt (fun a : ℝ => m₀ (z.1, a)) z.2 :=
        (m₀.contMDiffOn_toFun.continuousOn.continuousAt
          (m₀.open_source.mem_nhds hz)).comp
          (continuous_const.continuousAt.prodMk continuous_id.continuousAt)
      exact Filter.inter_mem
        ((m₀.open_source.preimage (continuous_const.prodMk continuous_id)).mem_nhds hz)
        (hc.preimage_mem_nhds (e.open_source.mem_nhds hzs))
    refine Filter.eventually_of_mem hmem ?_
    intro a ha
    simp only [partialDiffeomorph_trans_apply, PartialDiffeomorph.trans_symm_apply _ _ ha.2]
  rw [hev.fderiv_eq]

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
def SpatialOrderedNeckChain.transport {g' : SmoothRiemannianMetric I3 M} {eps' : ℝ} {V : Set N}
    (ch : SpatialOrderedNeckChain h eps V) (e : PartialDiffeomorph I3 I3 N M ∞)
    (hV : V ⊆ e.source) (necks : ∀ i, SpatialNeck g' eps' (e (ch.centers i)))
    (hmap : ∀ i, (necks i).map = (ch.necks i).map.trans e) :
    SpatialOrderedNeckChain g' eps' (e '' V) where
  count := ch.count
  count_pos := ch.count_pos
  centers i := e (ch.centers i)
  necks := necks
  lo := ch.lo
  hi := ch.hi
  lo_lt_hi := ch.lo_lt_hi
  inside := by
    intro i z hz
    have hVmem : (ch.necks i).map z ∈ V :=
      ch.swept_eq.ge (mem_iUnion.mpr ⟨i, z, hz, rfl⟩)
    rw [hmap i]
    exact ⟨ch.inside i hz, hV hVmem⟩
  swept_eq := by
    have h0 := congrArg (fun s => e '' s) ch.swept_eq
    simp only [image_iUnion] at h0
    rw [h0]
    simp only [hmap, partialDiffeomorph_image_trans]
  transition_increasing := by
    intro i j hij z hz hmem
    rw [hmap i, partialDiffeomorph_trans_source] at hz
    rw [hmap i, hmap j, partialDiffeomorph_trans_target] at hmem
    rw [hmap i, hmap j, axial_fderiv_trans_eq _ _ e hz.1 hz.2]
    apply ch.transition_increasing i j hij z hz.1
    obtain ⟨w, ⟨hw1, hw2⟩, hwe⟩ := hmem
    have hw : w = (ch.necks i).map z :=
      partialDiffeomorph_injOn_of_subset_source e (subset_refl e.source) hw1 hz.2 hwe
    rwa [hw] at hw2

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def SpatialOrderedNeckChain.pushforward {V : Set N} (ch : SpatialOrderedNeckChain h eps V)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hV : V ⊆ e.source)
    (hwin : ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (ch.necks i).map z ∈ e.source) :
    SpatialOrderedNeckChain g eps (e '' V) :=
  ch.transport e hV (fun i => (ch.necks i).pushforward e hiso (hwin i)) fun _ => rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def SpatialLocalNeck.pushforward {x : N} {V : Set N} (n : SpatialLocalNeck h eps x V)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source) :
    SpatialLocalNeck g eps (e x) (e '' V) where
  neck := n.neck.pushforward e hiso hwin
  region_eq := by
    rw [SpatialNeck.pushforward_map, partialDiffeomorph_image_trans]
    exact congrArg (fun s => e '' s) n.region_eq
  boundary_eq := by
    have hc : IsCompact (e '' V) :=
      hVc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hV)
    rw [← partialDiffeomorph_image_frontier_of_subset_source e hV hVc.isClosed hc.isClosed,
      SpatialNeck.pushforward_map, partialDiffeomorph_image_trans]
    exact congrArg (fun s => e '' s) n.boundary_eq

omit [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N] in
theorem SpatialLocalCap.isCompact_tube {x : N} {V : Set N} (L : SpatialLocalCap h eps x V) :
    IsCompact L.tube := by
  rw [← L.tube_eq]
  exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (L.tubeMap.contMDiffOn_toFun.continuousOn.mono L.tube_domain)

def SpatialLocalCap.pushforward {eps' : ℝ} {x : N} {V : Set N} (L : SpatialLocalCap h eps x V)
    (e : PartialDiffeomorph I3 I3 N M ∞) (hV : V ⊆ e.source) (hVc : IsCompact V)
    (chain : SpatialOrderedNeckChain g eps' (e '' L.tube)) :
    SpatialLocalCap g eps' (e x) (e '' V) := by
  have hcore : L.core.carrier ⊆ e.source :=
    (subset_union_left.trans L.union_eq.ge).trans hV
  have htube : L.tube ⊆ e.source := (subset_union_right.trans L.union_eq.ge).trans hV
  have hcoreC : IsClosed L.core.carrier := L.core.compact.isClosed
  have htubeC : IsClosed L.tube := L.isCompact_tube.isClosed
  have himg : ∀ {s : Set N}, s ⊆ e.source → IsCompact s → IsClosed (e '' s) := fun hs hsc =>
    (hsc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hs)).isClosed
  have hecore := himg hcore L.core.compact
  have hetube := himg htube L.isCompact_tube
  have heV := himg hV hVc
  refine {
    core := L.core.map e hcore
    core_inside := ?_
    center_inside := ?_
    coreModel := Classical.choice (capCore_transport_of_partialDiffeomorph L.coreModel e hcore)
    tube := e '' L.tube
    tubeMap := L.tubeMap.trans e
    tube_domain := ?_
    tube_eq := ?_
    union_eq := ?_
    overlap_eq := ?_
    inner_boundary := ?_
    outer_boundary := ?_
    boundary_eq := ?_
    boundaries_disjoint := ?_
    chain := chain
    coreBoundaryMap := fun z => e (L.coreBoundaryMap z)
    core_boundary_eq := ?_ }
  · change e '' L.core.carrier ⊆ interior (e '' V)
    exact (image_mono L.core_inside).trans
      (le_of_eq (partialDiffeomorph_image_interior_of_subset_source e hV))
  · change e x ∈ interior (e '' L.core.carrier)
    rw [← partialDiffeomorph_image_interior_of_subset_source e hcore]
    exact ⟨x, L.center_inside, rfl⟩
  · intro z hz
    exact ⟨L.tube_domain hz, htube (L.tube_eq ▸ ⟨z, hz, rfl⟩)⟩
  · rw [partialDiffeomorph_image_trans, L.tube_eq]
  · change e '' V = e '' L.core.carrier ∪ e '' L.tube
    rw [← image_union]
    exact congrArg _ L.union_eq
  · change e '' L.core.carrier ∩ e '' L.tube = frontier (e '' L.core.carrier)
    rw [← partialDiffeomorph_image_inter_of_subset_source e hcore htube, L.overlap_eq,
      partialDiffeomorph_image_frontier_of_subset_source e hcore hcoreC hecore]
  · change (L.tubeMap.trans e) '' (univ ×ˢ ({0} : Set ℝ)) = frontier (e '' L.core.carrier)
    rw [partialDiffeomorph_image_trans, L.inner_boundary,
      partialDiffeomorph_image_frontier_of_subset_source e hcore hcoreC hecore]
  · rw [partialDiffeomorph_image_trans, L.outer_boundary,
      partialDiffeomorph_image_frontier_of_subset_source e hV hVc.isClosed heV]
  · change frontier (e '' L.tube) = frontier (e '' L.core.carrier) ∪ frontier (e '' V)
    rw [← partialDiffeomorph_image_frontier_of_subset_source e htube htubeC hetube,
      L.boundary_eq, image_union,
      partialDiffeomorph_image_frontier_of_subset_source e hcore hcoreC hecore,
      partialDiffeomorph_image_frontier_of_subset_source e hV hVc.isClosed heV]
  · change Disjoint (frontier (e '' L.core.carrier)) (frontier (e '' V))
    rw [← partialDiffeomorph_image_frontier_of_subset_source e hcore hcoreC hecore,
      ← partialDiffeomorph_image_frontier_of_subset_source e hV hVc.isClosed heV]
    exact L.boundaries_disjoint.image
      (partialDiffeomorph_injOn_of_subset_source e (subset_refl e.source))
      (hcoreC.frontier_subset.trans hcore) (hVc.isClosed.frontier_subset.trans hV)
  · intro z
    rw [partialDiffeomorph_trans_apply, L.core_boundary_eq]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem SpatialLocalCap.pushforward_tube {eps' : ℝ} {x : N} {V : Set N}
    (L : SpatialLocalCap h eps x V) (e : PartialDiffeomorph I3 I3 N M ∞) (hV : V ⊆ e.source)
    (hVc : IsCompact V) (chain : SpatialOrderedNeckChain g eps' (e '' L.tube)) :
    (L.pushforward e hV hVc chain).tube = e '' L.tube := rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem SpatialLocalCap.pushforward_tubeMap {eps' : ℝ} {x : N} {V : Set N}
    (L : SpatialLocalCap h eps x V) (e : PartialDiffeomorph I3 I3 N M ∞) (hV : V ⊆ e.source)
    (hVc : IsCompact V) (chain : SpatialOrderedNeckChain g eps' (e '' L.tube)) :
    (L.pushforward e hV hVc chain).tubeMap = L.tubeMap.trans e := rfl

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem mfderiv_trans_apply {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
    (m : PartialDiffeomorph I3 I3 Z N ∞) (e : PartialDiffeomorph I3 I3 N M ∞) {z : Z}
    (hz : z ∈ m.source) (hez : m z ∈ e.source) (v : TangentSpace I3 z) :
    mfderiv I3 I3 (m.trans e) z v = mfderiv I3 I3 e (m z) (mfderiv I3 I3 m z v) :=
  mfderiv_comp_apply z (e.mdifferentiableAt (by decide) hez) (m.mdifferentiableAt (by decide) hz) v

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def SpatialRoundComponent.pushforward {x : N} {V : Set N} (R : SpatialRoundComponent h eps x V)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hV : V ⊆ e.source) : SpatialRoundComponent g eps (e x) (e '' V) := by
  letI : TopologicalSpace R.Z := R.topology
  letI : ChartedSpace ThreeSpace R.Z := R.charted
  letI : IsManifold I3 ∞ R.Z := R.smooth
  letI : T2Space R.Z := R.t2
  letI : CompactSpace R.Z := R.compact
  have hsrc (y : R.Z) : y ∈ R.map.source := by rw [R.source_eq]; trivial
  have hmem (y : R.Z) : R.map y ∈ V := R.target_eq.subset (R.map.map_source (hsrc y))
  have hx : x ∈ e.source := by
    have h0 := hV (hmem R.p)
    rwa [R.center_eq] at h0
  have hR := metricScalarAt_eq_of_isometryOn e hiso hx
  have hQ : 0 < metricScalarAt g (e x) := by
    rw [hR]
    exact R.Q_pos
  exact {
    Z := R.Z
    topology := R.topology
    charted := R.charted
    smooth := R.smooth
    t2 := R.t2
    compact := R.compact
    connected := R.connected
    metric := R.metric
    p := R.p
    scalar_one := R.scalar_one
    constant_curvature := R.constant_curvature
    map := R.map.trans e
    source_eq := by
      rw [partialDiffeomorph_trans_source, R.source_eq, univ_inter]
      exact eq_univ_of_forall fun y => hV (hmem y)
    target_eq := by
      rw [partialDiffeomorph_trans_target, R.target_eq, inter_eq_self_of_subset_right hV]
    center_eq := by rw [partialDiffeomorph_trans_apply, R.center_eq]
    Q_pos := hQ
    comparison := R.comparison.mapIsometry e (scaleMetric_isometryOn e hiso hx R.Q_pos hQ)
      (fun y _ => R.map.mdifferentiableAt (by decide) (hsrc y)) (fun y _ => hV (hmem y))
    metric_bounds := by
      intro z v
      rw [mfderiv_trans_apply R.map e (hsrc z) (hV (hmem z)), partialDiffeomorph_trans_apply,
        hiso _ (hV (hmem z)), hR]
      exact R.metric_bounds z v }

omit [IsManifold I3 ∞ M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem image_connectedComponent_eq (e : PartialDiffeomorph I3 I3 N M ∞) {x : N}
    (hK : IsCompact (connectedComponent x)) (hsrc : connectedComponent x ⊆ e.source) :
    e '' connectedComponent x = connectedComponent (e x) := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ThreeSpace N
  have hopen : IsOpen (e '' connectedComponent x) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_connectedComponent hsrc
  have hclosed : IsClosed (e '' connectedComponent x) :=
    (hK.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hsrc)).isClosed
  have hconn : IsPreconnected (e '' connectedComponent x) :=
    isPreconnected_connectedComponent.image _ (e.contMDiffOn_toFun.continuousOn.mono hsrc)
  exact subset_antisymm (hconn.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩)
    ((IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨x, mem_connectedComponent, rfl⟩))

def SpatialCanonicalAlternative.pushforward {x : N} {V : Set N}
    (A : SpatialCanonicalAlternative h eps C x V) (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y))
    (hneck : ∀ n, A = .neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, A = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    SpatialCanonicalAlternative g eps C (e x) (e '' V) := by
  have hx : x ∈ e.source := by
    cases A with
    | neck data =>
      have h0 := hneck data rfl _ (center_mem_neckWindow data.neck.eps_pos data.neck.center)
      rwa [data.neck.center_eq] at h0
    | cap data _ => exact hV (subset_union_left.trans data.union_eq.ge
        (interior_subset data.center_inside))
    | positive whole _ _ => exact hV (whole ▸ mem_connectedComponent)
    | round whole _ => exact hV (whole ▸ mem_connectedComponent)
  have hR := metricScalarAt_eq_of_isometryOn e hiso hx
  cases A with
  | neck data => exact .neck (data.pushforward e hiso hV hVc (hneck data rfl))
  | cap data deep =>
    have htube : data.tube ⊆ e.source := (subset_union_right.trans data.union_eq.ge).trans hV
    refine .cap (data.pushforward e hV hVc
      (data.chain.pushforward e hiso htube (hcap data deep rfl))) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hR]
    exact (deep y hy).trans (hdist y (subset_union_right.trans data.union_eq.ge hy))
  | positive whole data sec =>
    have hwhole : e '' V = connectedComponent (e x) := by
      rw [whole] at hVc hV ⊢
      exact image_connectedComponent_eq e hVc hV
    refine .positive hwhole
      (Classical.choice (positiveComponent_transport_of_partialDiffeomorph data e hV)) ?_
    rw [hR]
    exact secLower_image_of_isometryOn e hiso hV sec
  | round whole data =>
    have hwhole : e '' V = connectedComponent (e x) := by
      rw [whole] at hVc hV ⊢
      exact image_connectedComponent_eq e hVc hV
    exact .round hwhole (data.pushforward e hiso hV)

end Transport


section WitnessTransport

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N] {h : SmoothRiemannianMetric I3 N}

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricDistance_le_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {x : N} {R : ℝ} (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) {y : N} (hy : y ∈ e.source)
    (hyR : e y ∈ riemannianBallOf g (e x) R) :
    metricDistance h x y ≤ metricDistance g (e x) (e y) := by
  have hlt : riemannianEDistOf g (e x) (e y) < ENNReal.ofReal R := hyR
  have hfin : riemannianEDistOf g (e x) (e y) ≠ ⊤ := ne_top_of_lt hlt
  have hd : 0 ≤ metricDistance g (e x) (e y) := ENNReal.toReal_nonneg
  have hdR : metricDistance g (e x) (e y) < R := ENNReal.toReal_lt_of_lt_ofReal hlt
  have hmem : e y ∈ riemannianClosedBallOf g (e x) (metricDistance g (e x) (e y)) := by
    change riemannianEDistOf g (e x) (e y) ≤ ENNReal.ofReal (metricDistance g (e x) (e y))
    rw [metricDistance, ENNReal.ofReal_toReal hfin]
  rw [← image_riemannianClosedBall_eq_of_isometric_on_compact_ball
    h g e x hd hdR hcpt hsrc (fun z hz v => hiso z (hsrc hz) v v)] at hmem
  obtain ⟨y', hy', hyy⟩ := hmem
  have hy's : y' ∈ e.source := hsrc (riemannianClosedBallOf_mono h x hdR.le hy')
  have hyy' : y' = y :=
    partialDiffeomorph_injOn_of_subset_source e (subset_refl e.source) hy's hy hyy
  subst hyy'
  exact ENNReal.toReal_le_of_le_ofReal hd hy'

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem injective_isoSource (e : PartialDiffeomorph I3 I3 N M ∞) :
    Function.Injective (fun q : isoSource e => e q) := fun p q hpq =>
  Subtype.ext (partialDiffeomorph_injOn_of_subset_source e (subset_refl e.source) p.2 q.2 hpq)

theorem riemannianVolumeMeasure_image_eq_of_isometryOn (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {A : Set N} (hA : A ⊆ e.source) (hAc : IsClosed A) :
    riemannianVolumeMeasure I3 M g (e '' A) = riemannianVolumeMeasure I3 N h A := by
  let S := isoSource e
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 S.isOpen)
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let B : Set S := Subtype.val ⁻¹' A
  have hB : MeasurableSet B := (hAc.preimage continuous_subtype_val).measurableSet
  have h1 := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric h (Subtype.val : S → N) (isLocalDiffeomorph_subtype_val S)) h
    (Subtype.val : S → N) (isLocalDiffeomorph_subtype_val S) Subtype.val_injective
    (fun p v w => localPullMetric_inner h _ _ p v w) hB
  have h2 := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric g (fun q : S => e q) (isLocalDiffeomorph_isoSource e)) g
    (fun q : S => e q) (isLocalDiffeomorph_isoSource e) (injective_isoSource e)
    (fun p v w => localPullMetric_inner g _ _ p v w) hB
  rw [localPull_isoSource_eq e hiso] at h1
  have hvalB : Subtype.val '' B = A := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hy
      exact ⟨⟨y, hA hy⟩, hy, rfl⟩
  have heB : (fun q : S => e q) '' B = e '' A := by
    rw [← hvalB, image_image]
  rw [← heB, ← h2, h1, hvalB]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
@[simp] theorem SpatialCanonicalAlternative.pushforward_requiresVolume {x : N} {V : Set N}
    (A : SpatialCanonicalAlternative h eps C x V) (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y))
    (hneck : ∀ n, A = .neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, A = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    (A.pushforward e hiso hV hVc hdist hneck hcap).requiresVolume = A.requiresVolume := by
  cases A <;> rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem SpatialCanonicalAlternative.pushforward_eq_cap {x : N} {V : Set N}
    {A : SpatialCanonicalAlternative h eps C x V} {e : PartialDiffeomorph I3 I3 N M ∞}
    {hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w}
    {hV : V ⊆ e.source} {hVc : IsCompact V}
    {hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y)}
    {hneck : ∀ n, A = .neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source}
    {hcap : ∀ c d, A = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source}
    {cap : SpatialLocalCap g eps (e x) (e '' V)}
    {depth : ∀ y ∈ cap.tube, 10000 / Real.sqrt (metricScalarAt g (e x)) ≤
      metricDistance g (e x) y}
    (heq : A.pushforward e hiso hV hVc hdist hneck hcap = .cap cap depth) :
    ∃ data deep, A = .cap data deep ∧ ∀ z, cap.tubeMap z = e (data.tubeMap z) := by
  cases A with
  | neck data => cases heq
  | cap data deep =>
    cases heq
    exact ⟨data, deep, rfl, fun _ => rfl⟩
  | positive whole data sec => cases heq
  | round whole data => cases heq

private theorem SpatialCanonicalWitness.domain_subset_of_ball_subset {x : N}
    (W : SpatialCanonicalWitness h eps C1 C2 x) {S : Set N} {R : ℝ} (hR : 2 * W.radius < R)
    (hsrc : riemannianClosedBallOf h x R ⊆ S) : W.domain.carrier ⊆ S := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  refine W.inside_ball.trans (fun y hy => hsrc ?_)
  exact le_of_lt (lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR))

omit [SigmaCompactSpace M] in
private theorem SpatialCanonicalWitness.metricDistance_le_image {x : N}
    (W : SpatialCanonicalWitness h eps C1 C2 x) (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) :
    ∀ y ∈ W.domain.carrier, metricDistance h x y ≤ metricDistance g (e x) (e y) := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom := W.domain_subset_of_ball_subset hR hsrc
  have hB2 := image_riemannianBall_eq_of_isometric_on_compact_ball
    h g e x (by linarith : 0 < 2 * W.radius) hR hcpt hsrc (fun z hz v => hiso z (hsrc hz) v v)
  intro y hy
  apply metricDistance_le_of_isometryOn e hiso hcpt hsrc (hdom hy)
  have hy2 : e y ∈ riemannianBallOf g (e x) (2 * W.radius) := by
    rw [← hB2]
    exact ⟨y, W.inside_ball hy, rfl⟩
  exact lt_trans hy2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR)

def SpatialCanonicalWitness.pushforward {x : N} (W : SpatialCanonicalWitness h eps C1 C2 x)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = .neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    SpatialCanonicalWitness g eps C1 C2 (e x) := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom : W.domain.carrier ⊆ e.source := W.domain_subset_of_ball_subset hR hsrc
  have hx : x ∈ e.source := hdom (interior_subset W.center_inside)
  have hRx := metricScalarAt_eq_of_isometryOn e hiso hx
  have hquad : ∀ z ∈ riemannianClosedBallOf h x R, ∀ v : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z v) = h.inner z v v :=
    fun z hz v => hiso z (hsrc hz) v v
  have hB1 := image_riemannianBall_eq_of_isometric_on_compact_ball
    h g e x hr (by linarith) hcpt hsrc hquad
  have hB2 := image_riemannianBall_eq_of_isometric_on_compact_ball
    h g e x (by linarith : 0 < 2 * W.radius) hR hcpt hsrc hquad
  have hdist := W.metricDistance_le_image e hiso hR hcpt hsrc
  refine {
    Q_pos := by rw [hRx]; exact W.Q_pos
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    domain := W.domain.map e hdom
    center_inside := ?_
    radius := W.radius
    radius_lower := by rw [hRx]; exact W.radius_lower
    radius_upper := by rw [hRx]; exact W.radius_upper
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := W.alternative.pushforward e hiso hdom W.domain.compact hdist hneck hcap
    volume := ?_
    gradient := ?_ }
  · change e x ∈ interior (e '' W.domain.carrier)
    rw [← partialDiffeomorph_image_interior_of_subset_source e hdom]
    exact ⟨x, W.center_inside, rfl⟩
  · change riemannianBallOf g (e x) W.radius ⊆ e '' W.domain.carrier
    rw [← hB1]
    exact image_mono W.ball_inside
  · change e '' W.domain.carrier ⊆ riemannianBallOf g (e x) (2 * W.radius)
    rw [← hB2]
    exact image_mono W.inside_ball
  · rintro _ ⟨y, hy, rfl⟩
    rw [hRx, metricScalarAt_eq_of_isometryOn e hiso (hdom hy)]
    exact W.scalar_bounds y hy
  · rintro _ ⟨y, hy, rfl⟩
    have h0 := W.rm_bound y hy
    change Real.sqrt (normSq0S g (e y) 4 (metricRm04At g (e y))) ≤ _
    change Real.sqrt (normSq0S h y 4 (metricRm04At h y)) ≤ _ at h0
    rw [rmNormSq_eq_of_isometryOn e hiso (hdom hy), hRx]
    exact h0
  · intro hv
    have hv' : W.alternative.requiresVolume :=
      (SpatialCanonicalAlternative.pushforward_requiresVolume W.alternative e hiso hdom
        W.domain.compact hdist hneck hcap).mp hv
    change _ ≤ riemannianVolumeMeasure I3 M g (e '' W.domain.carrier)
    rw [riemannianVolumeMeasure_image_eq_of_isometryOn e hiso hdom W.domain.compact.isClosed, hRx]
    exact W.volume hv'
  · intro v'
    let L := (e.isLocalDiffeomorphAt I3 I3 ∞ hx).mfderivToContinuousLinearEquiv (by simp)
    obtain ⟨v, rfl⟩ := L.surjective v'
    have hL : L v = mfderiv I3 I3 e x v := rfl
    rw [hL, mfderiv_metricScalarAt_eq_of_isometryOn e hiso hx v, hiso x hx v v, hRx]
    exact W.gradient v

theorem SpatialCanonicalWitness.capTubeHasNeckChart.pushforward {x : N}
    {W : SpatialCanonicalWitness h eps C1 C2 x} (hW : W.capTubeHasNeckChart alpha)
    (e : PartialDiffeomorph I3 I3 N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = .neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source)
    (hchart : ∀ c d, W.alternative = .cap c d → ∀ (v : N) (nk : SpatialNeck h alpha v),
      (∀ z, c.tubeMap z = nk.map z) →
        ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map z ∈ e.source) :
    (W.pushforward e hiso hR hcpt hsrc hneck hcap).capTubeHasNeckChart alpha := by
  intro cap depth heq
  change W.alternative.pushforward e hiso (W.domain_subset_of_ball_subset hR hsrc)
    W.domain.compact (W.metricDistance_le_image e hiso hR hcpt hsrc) hneck hcap = _ at heq
  obtain ⟨data, deep, hA, htube⟩ := SpatialCanonicalAlternative.pushforward_eq_cap heq
  obtain ⟨v, nk, hnk⟩ := hW data deep hA
  refine ⟨e v, nk.pushforward e hiso (hchart data deep hA v nk hnk), fun z => ?_⟩
  rw [htube z, hnk z]
  rfl

end WitnessTransport


section Corollaries

theorem SpatialCanonicalWitness.capTubeHasNeckChart_cast {p q : M} (hpq : p = q)
    {W : SpatialCanonicalWitness g eps C1 C2 p} (hW : W.capTubeHasNeckChart alpha) :
    (hpq ▸ W).capTubeHasNeckChart alpha := by
  subst hpq
  exact hW

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I3 ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem exists_partialDiffeomorph_of_injective {f : N → M}
    (hf : IsLocalDiffeomorph I3 I3 ∞ f) (hinj : Function.Injective f) (x : N) :
    ∃ e : PartialDiffeomorph I3 I3 N M ∞, e.source = univ ∧ (e : N → M) = f := by
  obtain ⟨e, hs, -, hf'⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hf.isLocalDiffeomorphOn univ) isOpen_univ ⟨x, trivial⟩ hinj.injOn
  exact ⟨e, hs, hf'⟩

def SpatialCanonicalWitness.pushforwardOfInjective {f : N → M}
    (hf : IsLocalDiffeomorph I3 I3 ∞ f) (hinj : Function.Injective f) {x : N}
    (W : SpatialCanonicalWitness (localPullMetric g f hf) eps C1 C2 x) {R : ℝ}
    (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) x R)) :
    SpatialCanonicalWitness g eps C1 C2 (f x) :=
  let e := Classical.choose (exists_partialDiffeomorph_of_injective hf hinj x)
  have hspec := Classical.choose_spec (exists_partialDiffeomorph_of_injective hf hinj x)
  have hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I3 z,
      g.inner (e z) (mfderiv I3 I3 e z v) (mfderiv I3 I3 e z w) =
        (localPullMetric g f hf).inner z v w := by
    intro z _ v w
    rw [hspec.2, localPullMetric_inner]
  have hmem : ∀ y : N, y ∈ e.source := fun y => hspec.1 ▸ mem_univ y
  congrFun hspec.2 x ▸ W.pushforward e hiso hR hcpt (fun y _ => hmem y)
    (fun _ _ z _ => hmem _) (fun _ _ _ _ z _ => hmem _)

theorem SpatialCanonicalWitness.capTubeHasNeckChart.pushforwardOfInjective {f : N → M}
    (hf : IsLocalDiffeomorph I3 I3 ∞ f) (hinj : Function.Injective f) {x : N}
    {W : SpatialCanonicalWitness (localPullMetric g f hf) eps C1 C2 x}
    (hW : W.capTubeHasNeckChart alpha) {R : ℝ} (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) x R)) :
    (W.pushforwardOfInjective hf hinj hR hcpt).capTubeHasNeckChart alpha := by
  have hspec := Classical.choose_spec (exists_partialDiffeomorph_of_injective hf hinj x)
  have hmem : ∀ y : N,
      y ∈ (Classical.choose (exists_partialDiffeomorph_of_injective hf hinj x)).source := by
    intro y
    rw [hspec.1]
    exact mem_univ y
  exact SpatialCanonicalWitness.capTubeHasNeckChart_cast _
    (hW.pushforward _ _ hR hcpt (fun y _ => hmem y) _ _ fun _ _ _ _ _ _ z _ => hmem _)

omit [SigmaCompactSpace M] in
private theorem subtypeVal_symm_isometry (O : TopologicalSpace.Opens M)
    (i : PartialDiffeomorph I3 I3 O M ∞) (hi : ∀ q : O, i q = q) :
    ∀ z ∈ i.symm.source, ∀ v w : TangentSpace I3 z,
      (g.restrictOpen O).inner (i.symm z) (mfderiv I3 I3 i.symm z v) (mfderiv I3 I3 i.symm z w) =
        g.inner z v w := by
  intro z hz v w
  have hval : ((i.symm z : O) : M) = z := (hi _).symm.trans (i.right_inv' hz)
  have hd : ∀ u : TangentSpace I3 z, mfderiv I3 I3 i.symm z u = u := by
    intro u
    have hloc : (fun q => ((i.symm q : O) : M)) =ᶠ[nhds z] id :=
      Filter.eventuallyEq_of_mem (i.open_target.mem_nhds hz) fun q hq =>
        (hi _).symm.trans (i.right_inv' hq)
    have hcomp := mfderiv_comp z
      (hasMFDerivAt_subtype_val (I := I3) O (i.symm z)).mdifferentiableAt
      (i.symm.mdifferentiableAt (by decide) hz)
    rw [mfderiv_subtype_val] at hcomp
    have h1 : mfderiv I3 I3 (fun q => ((i.symm q : O) : M)) z u = mfderiv I3 I3 i.symm z u :=
      DFunLike.congr_fun hcomp u
    rw [hloc.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  rw [SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
  generalize ((i.symm z : O) : M) = a at hval ⊢
  subst hval
  rfl

def SpatialCanonicalWitness.restrictOpen {x : M} (W : SpatialCanonicalWitness g eps C1 C2 x)
    (O : TopologicalSpace.Opens M) [SigmaCompactSpace O] (hx : x ∈ O) {R : ℝ}
    (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g x R))
    (hsrc : riemannianClosedBallOf g x R ⊆ O)
    (hneck : ∀ n, W.alternative = .neck n →
      n.neck.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O)
    (hcap : ∀ c d, W.alternative = .cap c d →
      ∀ i, (c.chain.necks i).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O) :
    SpatialCanonicalWitness (g.restrictOpen O) eps C1 C2 ⟨x, hx⟩ :=
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I3) O ⟨⟨x, hx⟩⟩
  have hsource : i.symm.source = (O : Set M) :=
    O.openPartialHomeomorphSubtypeCoe_target ⟨⟨x, hx⟩⟩
  have hix : i.symm x = ⟨x, hx⟩ := Subtype.ext (i.right_inv' (by
    change x ∈ i.symm.source
    rw [hsource]
    exact hx))
  hix ▸ W.pushforward i.symm (subtypeVal_symm_isometry O i fun _ => rfl) hR hcpt
    (hsource.symm ▸ hsrc)
    (fun n hn z hz => hsource.symm ▸ hneck n hn ⟨z, hz, rfl⟩)
    (fun c d hc k z hz => hsource.symm ▸ hcap c d hc k ⟨z, hz, rfl⟩)

theorem SpatialCanonicalWitness.capTubeHasNeckChart.restrictOpen {x : M}
    {W : SpatialCanonicalWitness g eps C1 C2 x} (hW : W.capTubeHasNeckChart alpha)
    (O : TopologicalSpace.Opens M) [SigmaCompactSpace O] (hx : x ∈ O) {R : ℝ}
    (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g x R))
    (hsrc : riemannianClosedBallOf g x R ⊆ O)
    (hneck : ∀ n, W.alternative = .neck n →
      n.neck.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O)
    (hcap : ∀ c d, W.alternative = .cap c d →
      ∀ i, (c.chain.necks i).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O)
    (hchart : ∀ c d, W.alternative = .cap c d → ∀ (v : M) (nk : SpatialNeck g alpha v),
      (∀ z, c.tubeMap z = nk.map z) → nk.map '' (univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) ⊆ O) :
    (W.restrictOpen O hx hR hcpt hsrc hneck hcap).capTubeHasNeckChart alpha := by
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I3) O ⟨⟨x, hx⟩⟩
  have hsource : i.symm.source = (O : Set M) :=
    O.openPartialHomeomorphSubtypeCoe_target ⟨⟨x, hx⟩⟩
  exact SpatialCanonicalWitness.capTubeHasNeckChart_cast _
    (hW.pushforward _ _ hR hcpt _ _ _ fun c d hc v nk hnk z hz =>
      hsource.symm ▸ hchart c d hc v nk hnk ⟨z, hz, rfl⟩)

end Corollaries


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCanonicalWitnessTransport.lean ======
