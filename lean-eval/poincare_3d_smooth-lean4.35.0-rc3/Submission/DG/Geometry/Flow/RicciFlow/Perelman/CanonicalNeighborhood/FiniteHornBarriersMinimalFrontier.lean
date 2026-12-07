-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndChartTipSideDiameter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndChartTipSideDiameterRefutation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBarriersMinimalFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BoundedAtDistanceFromRmBallBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornConstruction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndChartTipSideDiameter.lean ======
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

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

def EndChartTipSideDiameterBound (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in Filter.atTop,
    ∀ (hx : ray.point (d i) ∈ H.subend (tailIndex g H))
      (E : EndChart g H (ray.point (d i)) hx), ∀ x y : W,
      E.cross.tube.height x ≤ 1 / 2 → E.cross.tube.height y ≤ 1 / 2 →
        dist x y ≤ L / Real.sqrt (metricScalarAt g (ray.point (d i)))

omit [SigmaCompactSpace W] in
theorem hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) :
    HornRadialExitPositionAtEndChart g H ray d := by
  refine (hornRadialExitPositionAtEndChart_iff_tipSide_closedBall g H ray d).mpr ?_
  obtain ⟨L, hL, hbound⟩ := hdiam
  intro e he he10
  filter_upwards [hbound, hlarge.eventually_ge_atTop (max 1 ((2 * L / e) ^ 2 + 1))]
    with i hD hbig
  intro hx x hxle
  have hdpos : 0 < d i := (hd i).1
  have hsmul : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
    le_trans (le_max_left _ _) hbig
  have hs_pos : 0 < metricScalarAt g (ray.point (d i)) := by
    nlinarith [hsmul, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hspread : L / Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) < e := by
    have hpos : 0 < 2 * L / e := by positivity
    have hlt : 2 * L / e < Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) := by
      rw [Real.lt_sqrt hpos.le]
      have h2 : (2 * L / e) ^ 2 + 1 ≤
          metricScalarAt g (ray.point (d i)) * d i ^ 2 := le_trans (le_max_right _ _) hbig
      linarith
    have hdiv := div_lt_div_of_pos_left hL hpos hlt
    have heq : L / (2 * L / e) = e / 2 := by
      field_simp
    rw [heq] at hdiv
    linarith
  have hradius : L / Real.sqrt (metricScalarAt g (ray.point (d i))) < e * d i := by
    have hsqrt : Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) =
        Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
      rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hdpos.le]
    rw [hsqrt] at hspread
    have hne : Real.sqrt (metricScalarAt g (ray.point (d i))) ≠ 0 := by positivity
    have hsplit : L / Real.sqrt (metricScalarAt g (ray.point (d i))) =
        d i * (L / (Real.sqrt (metricScalarAt g (ray.point (d i))) * d i)) := by
      field_simp
    rw [hsplit, mul_comm e (d i)]
    exact mul_lt_mul_of_pos_left hspread hdpos
  set E := endChart g H (ray.point (d i)) hx with hE
  have hcenter : E.cross.tube.map (E.p, (1 / 2 : ℝ)) = ray.point (d i) := by
    rw [E.cross.center_eq, E.center]
  have hsrc : (E.p, (1 / 2 : ℝ)) ∈ E.cross.tube.map.source := by
    rw [E.cross.tube.source_eq]
    exact ⟨Set.mem_univ _, by norm_num⟩
  have hmemsec : ray.point (d i) ∈ E.cross.tube.sectionSet (1 / 2) :=
    ⟨(E.p, (1 / 2 : ℝ)), ⟨Set.mem_univ _, rfl⟩, hcenter⟩
  have hheight : E.cross.tube.height (ray.point (d i)) = 1 / 2 :=
    (GlobalNeckTube.mem_sectionSet_iff E.cross.tube (by norm_num) _).mp hmemsec
  have hdist : dist x (ray.point (d i)) ≤ L / Real.sqrt (metricScalarAt g (ray.point (d i))) :=
    hD hx E x (ray.point (d i)) hxle hheight.le
  have hlt : dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i :=
    calc dist (x : UniformSpace.Completion W) H.endpoint
      ≤ dist (x : UniformSpace.Completion W) (ray.point (d i) : UniformSpace.Completion W) +
        dist (ray.point (d i) : UniformSpace.Completion W) H.endpoint := dist_triangle _ _ _
    _ = dist x (ray.point (d i)) + d i := by
        rw [UniformSpace.Completion.dist_eq, ray.radial (d i) (hd i)]
    _ ≤ L / Real.sqrt (metricScalarAt g (ray.point (d i))) + d i := by linarith
    _ < e * d i + d i := by linarith
    _ = (1 + e) * d i := by ring
  exact hlt.le

theorem finite_horn_barriers_of_endChartTipSideDiameterBound
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (endData : EndGeometry H)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) : Nonempty (HornBarriers H ray d) :=
  finite_horn_barriers_of_hornRadialExitPositionAtEndChart H endData ray d hd hzero hlarge
    (hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound g H ray d hd hlarge hdiam)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndChartTipSideDiameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndChartTipSideDiameterRefutation.lean ======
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

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem endChart_tipSide_pair_height_and_dist {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (c : ℝ) (hc : 1 / 40 < c) (hc1 : c < 1) :
    ∀ᶠ i in Filter.atTop, ∀ (hx : ray.point (d i) ∈ H.subend (tailIndex g H))
      (E : EndChart g H (ray.point (d i)) hx),
      E.cross.tube.height (ray.point ((1 - c) * d i)) ≤ 1 / 2 ∧
        E.cross.tube.height (ray.point (d i)) = 1 / 2 ∧
        c * d i ≤ dist (ray.point ((1 - c) * d i)) (ray.point (d i)) := by
  filter_upwards [endChart_height_lt_half_of_dist_lt H ray d hd hzero hlarge
    (1 / 40) (by norm_num) (by norm_num)] with i htip
  intro hx E
  have hdpos : 0 < d i := (hd i).1
  have hmem : (1 - c) * d i ∈ Set.Ioc 0 ray.length := by
    have hcpos : 0 < 1 - c := by linarith
    have hle : (1 - c) * d i ≤ d i := by nlinarith only [hc, hdpos]
    exact ⟨mul_pos hcpos hdpos, le_trans hle (hd i).2⟩
  have hheight_x : E.cross.tube.height (ray.point ((1 - c) * d i)) < 1 / 2 := by
    refine htip hx E (ray.point ((1 - c) * d i)) ?_
    rw [ray.radial ((1 - c) * d i) hmem]
    nlinarith only [hc, hdpos]
  have hheight_y : E.cross.tube.height (ray.point (d i)) = 1 / 2 := by
    have hcenter : E.cross.tube.map (E.p, (1 / 2 : ℝ)) = ray.point (d i) := by
      rw [E.cross.center_eq, E.center]
    have hmemsec : ray.point (d i) ∈ E.cross.tube.sectionSet (1 / 2) :=
      ⟨(E.p, (1 / 2 : ℝ)), ⟨Set.mem_univ _, rfl⟩, hcenter⟩
    exact (GlobalNeckTube.mem_sectionSet_iff E.cross.tube (by norm_num) _).mp hmemsec
  have hdist : c * d i ≤ dist (ray.point ((1 - c) * d i)) (ray.point (d i)) := by
    have h := dist_triangle (ray.point (d i) : UniformSpace.Completion W)
      (ray.point ((1 - c) * d i) : UniformSpace.Completion W) H.endpoint
    rw [ray.radial (d i) (hd i), UniformSpace.Completion.dist_eq,
      dist_comm (ray.point (d i)) (ray.point ((1 - c) * d i)),
      ray.radial ((1 - c) * d i) hmem] at h
    linarith only [h]
  exact ⟨hheight_x.le, hheight_y, hdist⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EndChartTipSideDiameterRefutation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBarriersMinimalFrontier.lean ======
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
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem not_endChartTipSideDiameterBound {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    ¬ EndChartTipSideDiameterBound g H ray d := by
  rintro ⟨L, hL, hbound⟩
  obtain ⟨i, hrest⟩ :=
    ((((endChart_tipSide_pair_height_and_dist H ray d hd hzero hlarge (3 / 4)
        (by norm_num) (by norm_num)).and hbound).and
      (eventually_mem_tail g H ray d hd hzero)).and
      (hlarge.eventually_ge_atTop (max 1 ((L / (3 / 4)) ^ 2 + 1)))).exists
  obtain ⟨⟨⟨hpair, hb⟩, hgood⟩, hbig⟩ := hrest
  obtain ⟨hxle, hyeq, hdist⟩ := hpair hgood (endChart g H (ray.point (d i)) hgood)
  have hle := hb hgood (endChart g H (ray.point (d i)) hgood)
    (ray.point ((1 - 3 / 4) * d i)) (ray.point (d i)) hxle hyeq.le
  have hdpos : 0 < d i := (hd i).1
  have hs_pos : 0 < metricScalarAt g (ray.point (d i)) := by
    have hone : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
      le_trans (le_max_left _ _) hbig
    nlinarith [hone, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hchain : (3 / 4) * d i ≤ L / Real.sqrt (metricScalarAt g (ray.point (d i))) :=
    le_trans hdist hle
  have hmul : (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) ≤ L := by
    have h := (le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mp hchain
    nlinarith [h]
  have hroot : L / (3 / 4) < Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
    have hsqrt : Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) =
        Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
      rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hdpos.le]
    rw [← hsqrt]
    rw [Real.lt_sqrt (by positivity)]
    have hsq : (L / (3 / 4)) ^ 2 + 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
      le_trans (le_max_right _ _) hbig
    linarith
  have hgt : L < (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) := by
    have h := mul_lt_mul_of_pos_left hroot (by norm_num : (0 : ℝ) < 3 / 4)
    calc L = (3 / 4) * (L / (3 / 4)) := by field_simp
      _ < (3 / 4) * (Real.sqrt (metricScalarAt g (ray.point (d i))) * d i) := h
      _ = (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) := by ring
  linarith

omit [SigmaCompactSpace W] in
theorem finite_horn_barriers_of_neckEndScale {g : SmoothRiemannianMetric I3 W}
    (H : FiniteHorn g) (_endData : EndGeometry H) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScale g H ray d) : Nonempty (HornBarriers H ray d) :=
  nonempty_hornBarriers_of_neckEndScale g H ray d hd hzero hlarge hscale

theorem boundedAtDistanceShell_of_terminalDerivativeBoundProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalDerivativeBoundProducer.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := bounded_curvature_at_distance_of_terminalDerivativeBoundProducer
    ⟨e, he, fun eps' hp' hle' X' => hb eps' hp' hle' X'⟩
  exact ⟨e', he', fun eps hp hle X => (hb' eps hp hle X).1⟩

theorem finite_horn_construction_of_terminalDerivativeBoundProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi)
    (h : TerminalDerivativeBoundProducer.{u} kappa sigma Phi) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth :=
  finite_horn_construction_of_boundedAtDistanceShell hkappa hsigma hPhi
    (boundedAtDistanceShell_of_terminalDerivativeBoundProducer h)

theorem not_nonempty_finiteControlledRadius_of_boundedAtDistance
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : BoundedAtDistance X) : ¬ Nonempty (FiniteControlledRadius X) :=
  fun hc => finiteControlledRadius_false_of_boundedAtDistance X h hc.some

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBarriersMinimalFrontier.lean ======
