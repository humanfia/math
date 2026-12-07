-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/InitialScalarBarrier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreExtinctHistory.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionExistenceReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurgeryContinuationTowerProducer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TowerInductionStep.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import Submission.DG.Geometry.Metric.RicciSoliton.Models
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctionTimeBound
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctEventModelConstruction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/InitialScalarBarrier.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature

def InitialScalarBarrier {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M) (c : ℝ) : Prop :=
  ∀ x : M, -3 / (2 * c) ≤ metricScalarAt g x

theorem initialScalarBarrier_of_nonnegScalarAt {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    {g : SmoothRiemannianMetric ThreeModel M} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : M, 0 ≤ metricScalarAt g x) : InitialScalarBarrier g c :=
  fun x =>
    (div_neg_of_neg_of_pos (by norm_num) (by positivity : (0 : ℝ) < 2 * c)).le.trans (h x)

theorem InitialIdentification.metricScalarAt_map {P : OrientedThreeStage.{u}} {g : P.Metric}
    {H : ObservedHistory.{u}} (d : InitialIdentification P g H) (x : P.Carrier) :
    metricScalarAt (H.initialMetric 0) (d.map x) = metricScalarAt g x := by
  have hmetric : g = Diffeomorph.pullbackMetric (I := ThreeModel) (H.initialMetric 0) d.map := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetric_inner]
    exact (d.metric_eq y v w).symm
  have h := DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_pullback
    (I := ThreeModel) (H.initialMetric 0) d.map x
  rw [← hmetric] at h
  exact h.symm

theorem InitialIdentification.stageZero_scalarLowerBound {P : OrientedThreeStage.{u}}
    {g : P.Metric} {H : ObservedHistory.{u}} (d : InitialIdentification P g H) {c : ℝ}
    (h : InitialScalarBarrier g c) :
    ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + c)) ≤ metricScalarAt (H.initialMetric 0) y := by
  intro y
  obtain ⟨x, rfl⟩ := d.map.toEquiv.surjective y
  have hmap : metricScalarAt (H.initialMetric 0) (d.map.toEquiv x) = metricScalarAt g x :=
    d.metricScalarAt_map x
  rw [hmap, H.time_zero, zero_add]
  exact h x

theorem InitialIdentification.historyScalarLowerBound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {H : ObservedHistory.{u}} (d : InitialIdentification P g H) {parameters : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {c : ℝ} (hc : 0 < c) (h : InitialScalarBarrier g c) :
    HistoryScalarLowerBound H c :=
  (DifferentialGeometry.PDE.RicciFlow.historyScalarLowerBound_of_history cutoff hc
    (d.stageZero_scalarLowerBound h)).1

theorem ObservationTower.historyScalarLowerBound_of_initialScalarBarrier
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c) (h : InitialScalarBarrier g c) :
    ∀ (b : ℝ) (hb : 0 < b), HistoryScalarLowerBound (T.observe b hb.le) c :=
  fun b hb => (T.observeInitial b hb.le).historyScalarLowerBound (cutoff b hb) hc h

theorem roundThreeSphereShrinkerMetric_initialScalarBarrier {c : ℝ} (hc : 0 < c) :
    InitialScalarBarrier DifferentialGeometry.Geometry.roundThreeSphereShrinkerMetric c := by
  intro x
  rw [DifferentialGeometry.Geometry.roundThreeSphereShrinkerMetric_scalarCurvature x]
  exact (div_neg_of_neg_of_pos (by norm_num) (by positivity : (0 : ℝ) < 2 * c)).le.trans
    (by norm_num)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/InitialScalarBarrier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreExtinctHistory.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_poincare_controlled_extinction_of_retainedCoreHistory
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (H : RetainedCoreHistory.{u})
    (A : InitialIdentification
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory)
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing)
    (hctrl : ∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  letI : Nonempty
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    inferInstanceAs (Nonempty M.Carrier)
  exists_poincare_controlled_extinction_of_observedHistory
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory A
    (fun i => (RetainedCoreEvent.toMetricCutCapEvent_hasCutCapCompletion (H.coreEvent i)
      (hbfr i)).some)
    (fun i =>
      RetainedCoreEvent.toMetricCutCapEvent_coreInclusionIsSmoothEmbedding (H.coreEvent i))
    (fun i => hctrl i)
    hempty

theorem RetainedCoreHistory.eventCount_pos_of_final_empty {P : OrientedThreeStage.{u}}
    {g : P.Metric} [Nonempty P.Carrier] (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) : 0 < H.eventCount :=
  @ObservedHistory.eventCount_pos_of_final_empty H.toHistory A.initial_nonempty hempty

namespace ObservedHistory

theorem isEmpty_stage_last_of_restrict_last {H : ObservedHistory.{u}}
    (t : Icc (0 : ℝ) H.horizon)
    (h : IsEmpty ((H.restrict t).stage (Fin.last (H.restrict t).eventCount)).Carrier) :
    IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  have he : (H.restrict t).stage (Fin.last (H.restrict t).eventCount) =
      H.stage (H.activeStage t) := rfl
  rw [he] at h
  have hlast : H.activeStage t = Fin.last H.eventCount := H.empty_stage_is_last (H.activeStage t)
  rw [hlast] at h
  exact h

end ObservedHistory

def HasExtinctRetainedCoreHistory
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) : Prop :=
  ∃ (H : RetainedCoreHistory.{u})
    (_ : InitialIdentification
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory),
    (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
    (∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
    IsEmpty (H.stage (Fin.last H.eventCount)).Carrier

theorem exists_poincare_controlled_extinction_of_hasExtinctRetainedCoreHistory
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : HasExtinctRetainedCoreHistory M g) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) := by
  obtain ⟨H, A, hbfr, hctrl, hempty⟩ := h
  exact exists_poincare_controlled_extinction_of_retainedCoreHistory M g H A hbfr hctrl hempty

theorem RetainedCoreObservationTower.hasExtinctRetainedCoreHistory
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (hextinct : towerExtinct T.toObservationTower) :
    HasExtinctRetainedCoreHistory M g := by
  obtain ⟨b, hb, hempty⟩ := hextinct
  refine ⟨T.history (Nat.ceil b), T.initial (Nat.ceil b), ?_, ?_, ?_⟩
  · intro i
    exact hbfr (Nat.ceil b) i
  · intro i
    exact hctrl (Nat.ceil b) i
  · refine ObservedHistory.isEmpty_stage_last_of_restrict_last
      (H := (T.history (Nat.ceil b)).toHistory) ?_ ?_
    · refine ⟨b, hb, ?_⟩
      change b ≤ (T.history (Nat.ceil b)).horizon
      rw [T.horizon_eq]
      exact Nat.le_ceil b
    · simpa only [ObservationTower.observe, ObservationTower.atIndex,
        RetainedCoreObservationTower.toObservationTower] using hempty

theorem exists_retainedCoreHistory_extinct_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) :
    ∃ (H : RetainedCoreHistory.{u}) (_ : InitialIdentification P g H.toHistory),
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨(RetainedCoreObservationTower.empty P g).history 0,
    (RetainedCoreObservationTower.empty P g).initial 0, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_eventCount P g 0) i)
  · intro i
    exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_eventCount P g 0) i)
  · have hstage : ((RetainedCoreObservationTower.empty P g).history 0).stage
        (Fin.last ((RetainedCoreObservationTower.empty P g).history 0).eventCount) = P := rfl
    rw [hstage]
    exact hP

theorem not_isEmpty_carrier_of_connectedClosedOrientedManifold
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3) :
    ¬ IsEmpty M.Carrier :=
  not_isEmpty_iff.mpr inferInstance

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreExtinctHistory.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionExistenceReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_initialScalarBarrier_of_compact
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M] [CompactSpace M] [T2Space M]
    [Nonempty M] (g : SmoothRiemannianMetric ThreeModel M) :
    ∃ c : ℝ, 0 < c ∧ InitialScalarBarrier g c := by
  obtain ⟨x₀, -, hmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_isMinOn Set.univ_nonempty
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth g).continuous.continuousOn
  have hkey : -3 * |DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀| ≤
      2 * DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀ := by
    linarith [abs_nonneg (DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀),
      neg_le_abs (DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀)]
  refine ⟨1 / (1 + |DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀|),
    by positivity, fun x => ?_⟩
  have hx : DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀ ≤
      DifferentialGeometry.Geometry.Curvature.metricScalarAt g x := hmin (Set.mem_univ x)
  have hmid : -3 * (1 + |DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀|) / 2 ≤
      DifferentialGeometry.Geometry.Curvature.metricScalarAt g x₀ := by linarith
  rw [mul_one_div, div_div_eq_mul_div]
  linarith

theorem exists_initialScalarBarrier_of_connectedClosedOrientedManifold
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) :
    ∃ c : ℝ, 0 < c ∧ InitialScalarBarrier g c :=
  letI : Nonempty M.Carrier := M.connected.toNonempty
  exists_initialScalarBarrier_of_compact g

private def scaffoldDeepRadius : ℝ :=
  min (min (standardCapL / 2) (standardCapRadiusOfZ (-2) / 2)) (1 / 2)

private theorem scaffoldDeepRadius_pos : 0 < scaffoldDeepRadius :=
  lt_min (lt_min (half_pos standardCapL_pos) (half_pos (Function.invFun
    standardCapConformalCoordinate (-2 : ℝ)).2)) (by norm_num)

private def standardCapScaffoldWitness : StaticCapScaffold where
  collarLength := 1
  collar_pos := one_pos
  positiveRadius := scaffoldDeepRadius / 2
  deepRadius := scaffoldDeepRadius
  positiveRadius_pos := half_pos scaffoldDeepRadius_pos
  positive_lt_deep := half_lt_self scaffoldDeepRadius_pos
  deep_lt_one := (min_le_right _ _).trans_lt (by norm_num)
  deep_lt_cap := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self standardCapL_pos)
  deep_tip_side := by
    rw [mul_one]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self (Function.invFun standardCapConformalCoordinate (-2 : ℝ)).2)

theorem nonempty_cutoffParameters : Nonempty CutoffParameters :=
  ⟨{ delta := fun _ => 1 / 2
     neckRadius := fun _ => 1
     protectedRadius := fun _ => 1
     delta_pos := fun _ _ => by norm_num
     delta_lt_one := fun _ _ => by norm_num
     neckRadius_pos := fun _ _ => one_pos
     protectedRadius_pos := fun _ _ => one_pos
     fixed := standardCapScaffoldWitness
     modelRadius := 1
     modelRadius_pos := one_pos
     modelOrder := 0
     modelAccuracy := 1
     modelAccuracy_pos := one_pos
     recenterConstant := 4
     recenterConstant_ge_four := le_rfl }⟩

def RetainedCoreObservationTower.HasUniformHistoryScalarLowerBound
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (c : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b),
    HistoryScalarLowerBound (T.toObservationTower.observe b hb.le) c

def HasSurgeryContinuationTower (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (T : RetainedCoreObservationTower P g) (parameters : ℝ → CutoffParameters)
    (_cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b)),
    T.hasBoundaryFrameReversing ∧ T.hasPoincareStandardDiscarded

def HasMorganTianExtinctionInput (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (T : RetainedCoreObservationTower P g) (parameters : ℝ → CutoffParameters)
    (_cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))
    (c : ℝ),
    0 < c ∧ T.hasBoundaryFrameReversing ∧ T.hasPoincareStandardDiscarded ∧
      T.HasUniformHistoryScalarLowerBound c

def HasUniformRecordsSurgeryTower (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (T : RetainedCoreObservationTower P g) (c A : ℝ),
    T.hasBoundaryFrameReversing ∧ T.hasPoincareStandardDiscarded ∧
      T.toObservationTower.UniformRecordsAbove c A

theorem hasSurgeryContinuationTower_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) : HasSurgeryContinuationTower P g := by
  obtain ⟨q⟩ := nonempty_cutoffParameters
  refine ⟨RetainedCoreObservationTower.empty P g, fun _ => q, ?_,
    (fun _ j => Fin.elim0 j), (fun _ j => Fin.elim0 j)⟩
  intro b hb i
  exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_observe_eventCount P g b hb.le) i)

theorem hasMorganTianExtinctionInput_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) : HasMorganTianExtinctionInput P g := by
  obtain ⟨q⟩ := nonempty_cutoffParameters
  refine ⟨RetainedCoreObservationTower.empty P g, fun _ => q, ?_, 1, one_pos,
    (fun _ j => Fin.elim0 j), (fun _ j => Fin.elim0 j), ?_⟩
  · intro b hb i
    exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_observe_eventCount P g b hb.le) i)
  · intro b hb
    exact fun _ _ x => (hP.false x).elim

theorem hasUniformRecordsSurgeryTower_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) : HasUniformRecordsSurgeryTower P g :=
  ⟨RetainedCoreObservationTower.empty P g, 1, 1, (fun _ j => Fin.elim0 j),
    (fun _ j => Fin.elim0 j), ObservationTower.uniformRecordsAbove_empty P g 1 1⟩

theorem hasMorganTianExtinctionInput_of_hasSurgeryContinuationTower
    {P : OrientedThreeStage.{u}} [Nonempty P.Carrier] {g : P.Metric}
    (h : HasSurgeryContinuationTower P g) : HasMorganTianExtinctionInput P g := by
  obtain ⟨T, parameters, cutoff, hbfr, hctrl⟩ := h
  obtain ⟨c, hc, hbarrier⟩ := exists_initialScalarBarrier_of_compact g
  exact ⟨T, parameters, cutoff, c, hc, hbfr, hctrl,
    T.toObservationTower.historyScalarLowerBound_of_initialScalarBarrier
      parameters cutoff hc hbarrier⟩

theorem hasExtinctRetainedCoreHistory_of_hasUniformRecordsSurgeryTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : HasUniformRecordsSurgeryTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g) :
    HasExtinctRetainedCoreHistory M g := by
  obtain ⟨T, _c, _A, hbfr, hctrl, hrec⟩ := h
  exact RetainedCoreObservationTower.hasExtinctRetainedCoreHistory M T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

theorem hasUniformRecordsSurgeryTower_of_hasMorganTianExtinctionInput
    {P : OrientedThreeStage.{u}} [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier]
    {g : P.Metric} (h : HasMorganTianExtinctionInput P g) :
    HasUniformRecordsSurgeryTower P g := by
  obtain ⟨T, parameters, cutoff, c, hc, hbfr, hctrl, hscalar⟩ := h
  obtain ⟨Γ₀, hrec⟩ := T.toObservationTower.uniformRecordsAbove_of_scalarLowerBound
    parameters cutoff hc hscalar
  exact ⟨T, c, Extinction.Width.familyMaximum g Γ₀.1, hbfr, hctrl, hrec⟩

theorem hasExtinctRetainedCoreHistory_of_hasMorganTianExtinctionInput
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    [SimplyConnectedSpace M.Carrier]
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : HasMorganTianExtinctionInput
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g) :
    HasExtinctRetainedCoreHistory M g :=
  letI : ConnectedSpace (OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := M.connected
  letI : SimplyConnectedSpace (OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := inferInstanceAs (SimplyConnectedSpace M.Carrier)
  hasExtinctRetainedCoreHistory_of_hasUniformRecordsSurgeryTower M g
    (hasUniformRecordsSurgeryTower_of_hasMorganTianExtinctionInput h)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionExistenceReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurgeryContinuationTowerProducer.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace ObservationTower

theorem eventCount_observe_natCast {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (n : ℕ) :
    (T.observe (n : ℝ) (Nat.cast_nonneg n)).eventCount = (T.history n).eventCount := by
  have h0 := (T.observe_eq_atIndex n (n : ℝ) (Nat.cast_nonneg n)
    le_rfl).count_eq
  have h1 : (T.atIndex n (n : ℝ) (Nat.cast_nonneg n) le_rfl).eventCount =
      ((T.history n).restrict ⟨(T.history n).horizon, (T.history n).horizon_nonneg,
        le_rfl⟩).eventCount :=
    congrArg (fun t : Icc (0 : ℝ) (T.history n).horizon =>
      ((T.history n).restrict t).eventCount) (Subtype.ext (T.horizon_eq n).symm)
  have h2 : ((T.history n).restrict ⟨(T.history n).horizon, (T.history n).horizon_nonneg,
      le_rfl⟩).eventCount = (T.history n).eventCount := by
    rw [ObservedHistory.restrict_eventCount, ObservedHistory.activeStage_at_horizon]
    rfl
  exact h0.trans (h1.trans h2)

theorem eventCount_observe_eq_zero {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (h : ∀ n : ℕ, (T.history n).eventCount = 0)
    (b : ℝ) (hb : 0 ≤ b) : (T.observe b hb).eventCount = 0 := by
  rw [ObservationTower.observe, ObservationTower.atIndex, ObservedHistory.restrict_eventCount]
  have hbound := Fin.isLt ((T.history (Nat.ceil b)).activeStage
    ⟨b, hb, by rw [T.horizon_eq]; exact Nat.le_ceil b⟩)
  have hzero : (T.history (Nat.ceil b)).eventCount = 0 := h (Nat.ceil b)
  omega

end ObservationTower

namespace RetainedCoreHistory

def ofClosedSlab {P : OrientedThreeStage.{u}} (g : P.Metric) {T : ℝ} (hT : 0 < T)
    (S : P.ClosedSlab 0 T) (hS : S.flow.base.metric 0 = g) : RetainedCoreHistory.{u} where
  horizon := T
  horizon_nonneg := hT.le
  eventCount := 0
  time := fun _ => 0
  time_strictMono := by
    intro i j hij
    omega
  time_zero := rfl
  time_le_horizon := by simpa using hT.le
  stage := fun _ => P
  initialMetric := fun _ => g
  coreEvent i := Fin.elim0 i
  event_initial i := Fin.elim0 i
  event_output i := Fin.elim0 i
  finalSlab := fun _ => S
  final_initial := fun _ => hS

end RetainedCoreHistory

namespace RetainedCoreObservationTower

def EventFree {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) : Prop :=
  ∀ n : ℕ, (T.history n).eventCount = 0

def HasUniformCutoffRecordsAt {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (parameters : ℝ → CutoffParameters) : Prop :=
  Nonempty (∀ (b : ℝ) (hb : 0 < b)
    (i : Fin (T.toObservationTower.observe b hb.le).eventCount),
    GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))

def HasUniformCutoffRecords {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) : Prop :=
  ∃ parameters : ℝ → CutoffParameters, T.HasUniformCutoffRecordsAt parameters

theorem eventCount_observe_eq_zero {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree) (b : ℝ) (hb : 0 ≤ b) :
    (T.toObservationTower.observe b hb).eventCount = 0 :=
  ObservationTower.eventCount_observe_eq_zero T.toObservationTower (fun n => h n) b hb

theorem eventFree_iff_observe_eventCount_eq_zero {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) :
    T.EventFree ↔ ∀ (b : ℝ) (hb : 0 ≤ b),
      (T.toObservationTower.observe b hb).eventCount = 0 := by
  constructor
  · intro h b hb
    exact T.eventCount_observe_eq_zero h b hb
  · intro h n
    have hobs := h (n : ℝ) (Nat.cast_nonneg n)
    rwa [ObservationTower.eventCount_observe_natCast] at hobs

theorem history_zero_eventCount {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) : (T.history 0).eventCount = 0 :=
  ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.history 0).toHistory
    (by simpa using T.horizon_eq 0)

theorem hasBoundaryFrameReversing_of_eventFree {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree) :
    T.hasBoundaryFrameReversing := by
  intro n j
  have hzero : (T.history n).eventCount = 0 := h n
  rw [hzero] at j
  exact Fin.elim0 j

theorem hasPoincareStandardDiscarded_of_eventFree {P : OrientedThreeStage.{u}}
    {g : P.Metric} (T : RetainedCoreObservationTower P g) (h : T.EventFree) :
    T.hasPoincareStandardDiscarded := by
  intro n j
  have hzero : (T.history n).eventCount = 0 := h n
  rw [hzero] at j
  exact Fin.elim0 j

theorem hasUniformCutoffRecordsAt_of_eventFree {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree)
    (parameters : ℝ → CutoffParameters) : T.HasUniformCutoffRecordsAt parameters :=
  ⟨fun b hb i => Fin.elim0 (T.eventCount_observe_eq_zero h b hb.le ▸ i)⟩

theorem hasUniformCutoffRecords_of_eventFree {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree) :
    T.HasUniformCutoffRecords :=
  ⟨fun _ => Classical.choice nonempty_cutoffParameters,
    T.hasUniformCutoffRecordsAt_of_eventFree h _⟩

end RetainedCoreObservationTower

namespace GeometricCutoffRecord

def ofUniformCutoffRecords {P : OrientedThreeStage.{u}} {g : P.Metric}
    {T : RetainedCoreObservationTower P g} (h : T.HasUniformCutoffRecords)
    (b : ℝ) (hb : 0 < b)
    (i : Fin (T.toObservationTower.observe b hb.le).eventCount) :
    GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (Classical.choose h b) :=
  Classical.choice (Classical.choose_spec h) b hb i

end GeometricCutoffRecord

def HasEventFreeSurgeryTower (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ T : RetainedCoreObservationTower P g, T.EventFree

theorem hasSurgeryContinuationTower_of_eventFree
    {P : OrientedThreeStage.{u}} {g : P.Metric} (h : HasEventFreeSurgeryTower P g) :
    HasSurgeryContinuationTower P g := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨parameters, hrecords⟩ := T.hasUniformCutoffRecords_of_eventFree hT
  exact ⟨T, parameters, Classical.choice hrecords, T.hasBoundaryFrameReversing_of_eventFree hT,
    T.hasPoincareStandardDiscarded_of_eventFree hT⟩

theorem hasSurgeryContinuationTower_iff
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    HasSurgeryContinuationTower P g ↔
      ∃ T : RetainedCoreObservationTower P g,
        T.HasUniformCutoffRecords ∧ T.hasBoundaryFrameReversing ∧
          T.hasPoincareStandardDiscarded := by
  constructor
  · rintro ⟨T, parameters, cutoff, hbfr, hctrl⟩
    exact ⟨T, ⟨parameters, ⟨cutoff⟩⟩, hbfr, hctrl⟩
  · rintro ⟨T, ⟨parameters, hrecords⟩, hbfr, hctrl⟩
    exact ⟨T, parameters, Classical.choice hrecords, hbfr, hctrl⟩

theorem hasSurgeryContinuationTower_of_uniformCutoffRecords
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)
    (hrecords : T.HasUniformCutoffRecords) (hbfr : T.hasBoundaryFrameReversing)
    (hctrl : T.hasPoincareStandardDiscarded) : HasSurgeryContinuationTower P g :=
  (hasSurgeryContinuationTower_iff P g).mpr ⟨T, hrecords, hbfr, hctrl⟩

theorem hasEventFreeSurgeryTower_of_isEmpty (P : OrientedThreeStage.{u})
    [IsEmpty P.Carrier] (g : P.Metric) : HasEventFreeSurgeryTower P g :=
  ⟨RetainedCoreObservationTower.empty P g, fun n =>
    RetainedCoreObservationTower.empty_eventCount P g n⟩

theorem hasUniformCutoffRecords_empty (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) :
    (RetainedCoreObservationTower.empty P g).HasUniformCutoffRecords :=
  RetainedCoreObservationTower.hasUniformCutoffRecords_of_eventFree _
    (fun n => RetainedCoreObservationTower.empty_eventCount P g n)

theorem hasSurgeryContinuationTower_of_isEmpty_eventFree (P : OrientedThreeStage.{u})
    [IsEmpty P.Carrier] (g : P.Metric) : HasSurgeryContinuationTower P g :=
  hasSurgeryContinuationTower_of_eventFree (hasEventFreeSurgeryTower_of_isEmpty P g)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurgeryContinuationTowerProducer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

def transport {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s) : MetricCutCapEvent P' Q' a' s' :=
  hs ▸ ha ▸ hQ ▸ hP ▸ E

theorem transport_incoming_metric_heq {P Q P' Q' : OrientedThreeStage.{u}}
    {a s a' s' : ℝ} (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s) (u : ℝ) :
    HEq ((transport hP hQ ha hs E).incoming.flow.base.metric u)
      (E.incoming.flow.base.metric u) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact HEq.rfl

theorem transport_outputMetric_heq {P Q P' Q' : OrientedThreeStage.{u}}
    {a s a' s' : ℝ} (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s) :
    HEq (transport hP hQ ha hs E).outputMetric E.outputMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact HEq.rfl

theorem transport_samePresentation {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s) : (transport hP hQ ha hs E).SamePresentation E where
  incomingStage_eq := hP.symm
  outgoingStage_eq := hQ.symm
  leftTime_eq := ha.symm
  eventTime_eq := hs.symm
  discarded_eq := by cases hP; cases hQ; cases ha; cases hs; rfl
  capped_eq := by cases hP; cases hQ; cases ha; cases hs; rfl
  transition_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  incomingMetric_heq := by
    cases hP; cases hQ; cases ha; cases hs
    intro t _
    exact HEq.rfl
  terminalRegion_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  terminalMetric_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  outputMetric_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  old_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  oldCharts_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  oldTerminal_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl
  oldOutput_heq := by cases hP; cases hQ; cases ha; cases hs; exact HEq.rfl


end MetricCutCapEvent

namespace ObservedHistory

def extendTime (H : ObservedHistory.{u}) (t : ℝ) : Fin (H.eventCount + 2) → ℝ :=
  Fin.lastCases t H.time

theorem extendTime_castSucc (H : ObservedHistory.{u}) (t : ℝ)
    (i : Fin (H.eventCount + 1)) : H.extendTime t i.castSucc = H.time i :=
  Fin.lastCases_castSucc i

theorem extendTime_last (H : ObservedHistory.{u}) (t : ℝ) :
    H.extendTime t (Fin.last (H.eventCount + 1)) = t :=
  Fin.lastCases_last

def extendStagePkg (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u}) (gQ : Q.Metric) :
    Fin (H.eventCount + 2) → Sigma fun S : OrientedThreeStage.{u} => S.Metric :=
  Fin.lastCases ⟨Q, gQ⟩ fun i => ⟨H.stage i, H.initialMetric i⟩

def extendStage (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u}) (gQ : Q.Metric) :
    Fin (H.eventCount + 2) → OrientedThreeStage.{u} :=
  fun j => (H.extendStagePkg Q gQ j).1

def extendMetric (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u}) (gQ : Q.Metric) :
    (j : Fin (H.eventCount + 2)) → (H.extendStage Q gQ j).Metric :=
  fun j => (H.extendStagePkg Q gQ j).2

theorem extendStagePkg_castSucc (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u})
    (gQ : Q.Metric) (i : Fin (H.eventCount + 1)) :
    H.extendStagePkg Q gQ i.castSucc = ⟨H.stage i, H.initialMetric i⟩ :=
  Fin.lastCases_castSucc i

theorem extendStagePkg_last (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u})
    (gQ : Q.Metric) :
    H.extendStagePkg Q gQ (Fin.last (H.eventCount + 1)) = ⟨Q, gQ⟩ :=
  Fin.lastCases_last

theorem extendStage_castSucc (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u})
    (gQ : Q.Metric) (i : Fin (H.eventCount + 1)) :
    H.extendStage Q gQ i.castSucc = H.stage i := by
  rw [extendStage, extendStagePkg_castSucc]

theorem extendStage_last (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u})
    (gQ : Q.Metric) : H.extendStage Q gQ (Fin.last (H.eventCount + 1)) = Q := by
  rw [extendStage, extendStagePkg_last]

theorem extendMetric_castSucc_heq (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u})
    (gQ : Q.Metric) (i : Fin (H.eventCount + 1)) :
    HEq (H.extendMetric Q gQ i.castSucc) (H.initialMetric i) := by
  simp only [extendMetric, extendStage]
  exact (Sigma.ext_iff.mp (extendStagePkg_castSucc H Q gQ i)).2

theorem extendMetric_last_heq (H : ObservedHistory.{u}) (Q : OrientedThreeStage.{u})
    (gQ : Q.Metric) :
    HEq (H.extendMetric Q gQ (Fin.last (H.eventCount + 1))) gQ := by
  simp only [extendMetric, extendStage]
  exact (Sigma.ext_iff.mp (extendStagePkg_last H Q gQ)).2

def extendEventFamilyLast (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t) :
    MetricCutCapEvent (H.extendStage Q E.outputMetric (Fin.last H.eventCount).castSucc)
      (H.extendStage Q E.outputMetric (Fin.last H.eventCount).succ)
      (H.extendTime t (Fin.last H.eventCount).castSucc)
      (H.extendTime t (Fin.last H.eventCount).succ) :=
  MetricCutCapEvent.transport
    (extendStage_castSucc H Q E.outputMetric (Fin.last H.eventCount)).symm
    (extendStage_last H Q E.outputMetric).symm
    (extendTime_castSucc H t (Fin.last H.eventCount)).symm
    (extendTime_last H t).symm E

def extendEventFamilyCast (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t) (i : Fin H.eventCount) :
    MetricCutCapEvent (H.extendStage Q E.outputMetric (i.castSucc).castSucc)
      (H.extendStage Q E.outputMetric (i.castSucc).succ)
      (H.extendTime t (i.castSucc).castSucc) (H.extendTime t (i.castSucc).succ) :=
  MetricCutCapEvent.transport
    (extendStage_castSucc H Q E.outputMetric (i.castSucc)).symm
    (extendStage_castSucc H Q E.outputMetric i.succ).symm
    (extendTime_castSucc H t (i.castSucc)).symm
    (extendTime_castSucc H t i.succ).symm (H.event i)

def extendEventFamily (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t) :
    (e : Fin (H.eventCount + 1)) →
      MetricCutCapEvent (H.extendStage Q E.outputMetric e.castSucc)
        (H.extendStage Q E.outputMetric e.succ)
        (H.extendTime t e.castSucc) (H.extendTime t e.succ) :=
  Fin.lastCases (H.extendEventFamilyLast E) (fun i => H.extendEventFamilyCast E i)

theorem extendEventFamily_castSucc (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}}
    {t : ℝ} (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t) (i : Fin H.eventCount) :
    H.extendEventFamily E i.castSucc = H.extendEventFamilyCast E i :=
  Fin.lastCases_castSucc i

theorem extendEventFamily_last (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}}
    {t : ℝ} (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t) :
    H.extendEventFamily E (Fin.last H.eventCount) = H.extendEventFamilyLast E :=
  Fin.lastCases_last

def appendEvent (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) : ObservedHistory.{u} where
  horizon := t
  horizon_nonneg := (H.time_nonneg (Fin.last H.eventCount)).trans ht.le
  eventCount := H.eventCount + 1
  time := H.extendTime t
  time_strictMono := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [extendTime_castSucc, extendTime_castSucc]
        exact H.time_strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · rw [extendTime_castSucc, extendTime_last]
        exact lt_of_le_of_lt (H.time_strictMono.monotone (Fin.le_last i')) ht
    · exact absurd hij (not_lt_of_ge (Fin.le_last j))
  time_zero := by
    have h0 : (0 : Fin (H.eventCount + 2)) = (0 : Fin (H.eventCount + 1)).castSucc := rfl
    rw [h0, extendTime_castSucc, H.time_zero]
  time_le_horizon := by
    rw [extendTime_last]
  stage := H.extendStage Q E.outputMetric
  initialMetric := H.extendMetric Q E.outputMetric
  event := H.extendEventFamily E
  event_initial := by
    intro e
    cases e using Fin.lastCases with
    | cast i =>
      rw [extendEventFamily_castSucc]
      refine eq_of_heq ?_
      have htime : (H.event i).incoming.flow.base.metric (H.extendTime t (i.castSucc).castSucc) =
          (H.event i).incoming.flow.base.metric (H.time i.castSucc) := by
        rw [extendTime_castSucc]
      exact (MetricCutCapEvent.transport_incoming_metric_heq _ _ _ _ (H.event i)
          (H.extendTime t (i.castSucc).castSucc)).trans
        ((heq_of_eq htime).trans ((heq_of_eq (H.event_initial i)).trans
          (extendMetric_castSucc_heq H Q E.outputMetric (i.castSucc)).symm))
    | last =>
      rw [extendEventFamily_last]
      refine eq_of_heq ?_
      have htime : E.incoming.flow.base.metric (H.extendTime t (Fin.last H.eventCount).castSucc) =
          E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) := by
        rw [extendTime_castSucc]
      exact (MetricCutCapEvent.transport_incoming_metric_heq _ _ _ _ E
          (H.extendTime t (Fin.last H.eventCount).castSucc)).trans
        ((heq_of_eq htime).trans ((heq_of_eq hinit).trans
          (extendMetric_castSucc_heq H Q E.outputMetric (Fin.last H.eventCount)).symm))
  event_output := by
    intro e
    cases e using Fin.lastCases with
    | cast i =>
      rw [extendEventFamily_castSucc]
      refine eq_of_heq ?_
      exact (MetricCutCapEvent.transport_outputMetric_heq _ _ _ _ (H.event i)).trans
        ((heq_of_eq (H.event_output i)).trans
          (extendMetric_castSucc_heq H Q E.outputMetric i.succ).symm)
    | last =>
      rw [extendEventFamily_last]
      refine eq_of_heq ?_
      exact (MetricCutCapEvent.transport_outputMetric_heq _ _ _ _ E).trans
        (extendMetric_last_heq H Q E.outputMetric).symm
  finalSlab := fun h => absurd (by rw [extendTime_last] at h; exact h) (lt_irrefl t)
  final_initial := fun h => False.elim (absurd (by rw [extendTime_last] at h; exact h) (lt_irrefl t))


theorem appendEvent_horizon (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent ht E hinit).horizon = t := rfl

theorem appendEvent_eventCount (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent ht E hinit).eventCount = H.eventCount + 1 := rfl

theorem appendEvent_time_apply (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (j : Fin (H.eventCount + 2)) :
    (H.appendEvent ht E hinit).time j = H.extendTime t j := rfl

theorem appendEvent_time_castSucc (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.appendEvent ht E hinit).time i.castSucc = H.time i := by
  rw [appendEvent_time_apply, extendTime_castSucc]

theorem appendEvent_time_last (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent ht E hinit).time (Fin.last (H.eventCount + 1)) = t := by
  rw [appendEvent_time_apply, extendTime_last]

theorem appendEvent_event_apply (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (e : Fin (H.eventCount + 1)) :
    (H.appendEvent ht E hinit).event e = H.extendEventFamily E e := rfl

theorem appendEvent_event_last (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent ht E hinit).event (Fin.last H.eventCount) = H.extendEventFamilyLast E := by
  rw [appendEvent_event_apply, extendEventFamily_last]


theorem appendEvent_horizon_le (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < t) :
    H.horizon ≤ (H.appendEvent ht E hinit).horizon := by
  rw [appendEvent_horizon]
  exact hhor.le

def appendEventHorizonPoint (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < t) :
    Icc (0 : ℝ) (H.appendEvent ht E hinit).horizon :=
  ⟨H.horizon, H.horizon_nonneg, appendEvent_horizon_le H ht E hinit hhor⟩

theorem activeStage_appendEvent (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < t) :
    (H.appendEvent ht E hinit).activeStage (appendEventHorizonPoint H ht E hinit hhor) =
      (Fin.last H.eventCount).castSucc := by
  refine (H.appendEvent ht E hinit).activeStage_eq_of_maximal _ _ ?_ ?_
  · rw [appendEvent_time_castSucc]
    exact H.time_le_horizon
  · intro k hk
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · have hcnt : (H.appendEvent ht E hinit).eventCount = H.eventCount + 1 := rfl
      have hk' : H.time (Fin.cast hcnt i) ≤ H.horizon := by
        rw [← appendEvent_time_castSucc H ht E hinit (Fin.cast hcnt i)]
        exact hk
      have hle : Fin.cast hcnt i ≤ Fin.last H.eventCount := by
        simpa only [H.activeStage_at_horizon] using
          H.le_activeStage ⟨H.horizon, H.horizon_nonneg, le_rfl⟩ (Fin.cast hcnt i) hk'
      exact Fin.castSucc_le_castSucc_iff.mpr hle
    · exfalso
      have hk' : t ≤ H.horizon := by
        rw [← appendEvent_time_last H ht E hinit]
        exact hk
      exact absurd hk' (not_le.mpr hhor)

theorem appendEvent_restrict_eventCount (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}}
    {t : ℝ} (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < t) :
    ((H.appendEvent ht E hinit).restrict
        (appendEventHorizonPoint H ht E hinit hhor)).eventCount = H.eventCount := by
  rw [restrict_eventCount, activeStage_appendEvent]
  rfl



theorem restrict_time_apply (K : ObservedHistory.{u}) (b : Icc (0 : ℝ) K.horizon)
    (m : Fin ((K.activeStage b).val + 1)) :
    (K.restrict b).time m =
      K.time (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (K.activeStage b).isLt) 1) m) :=
  rfl

theorem restrict_stage_apply (K : ObservedHistory.{u}) (b : Icc (0 : ℝ) K.horizon)
    (m : Fin ((K.activeStage b).val + 1)) :
    (K.restrict b).stage m =
      K.stage (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (K.activeStage b).isLt) 1) m) :=
  rfl

theorem restrict_initialMetric_heq (K : ObservedHistory.{u}) (b : Icc (0 : ℝ) K.horizon)
    (m : Fin ((K.activeStage b).val + 1)) :
    HEq ((K.restrict b).initialMetric m)
      (K.initialMetric
        (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (K.activeStage b).isLt) 1) m)) :=
  HEq.rfl

theorem restrict_event_apply (K : ObservedHistory.{u}) (b : Icc (0 : ℝ) K.horizon)
    (i : Fin (K.activeStage b).val) :
    (K.restrict b).event i =
      K.event (Fin.castLE (Nat.le_of_lt_succ (K.activeStage b).isLt) i) :=
  rfl

theorem appendEvent_stage_apply (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (j : Fin (H.eventCount + 2)) :
    (H.appendEvent ht E hinit).stage j = H.extendStage Q E.outputMetric j := rfl

theorem appendEvent_stage_castSucc (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.appendEvent ht E hinit).stage i.castSucc = H.stage i := by
  rw [appendEvent_stage_apply, extendStage_castSucc]

theorem appendEvent_initialMetric_castSucc_heq (H : ObservedHistory.{u})
    {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    HEq ((H.appendEvent ht E hinit).initialMetric i.castSucc) (H.initialMetric i) :=
  extendMetric_castSucc_heq H Q E.outputMetric i



theorem appendEvent_spec (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {t : ℝ}
    (ht : H.time (Fin.last H.eventCount) < t)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) t)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent ht E hinit).eventCount = H.eventCount + 1 ∧
      (H.appendEvent ht E hinit).horizon = t ∧
      (H.appendEvent ht E hinit).time (Fin.last H.eventCount).castSucc =
        H.time (Fin.last H.eventCount) ∧
      (H.appendEvent ht E hinit).time (Fin.last (H.eventCount + 1)) = t ∧
      (H.appendEvent ht E hinit).event (Fin.last H.eventCount) = H.extendEventFamilyLast E := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [appendEvent_time_castSucc]
  · exact appendEvent_time_last H ht E hinit
  · exact appendEvent_event_last H ht E hinit

end ObservedHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TowerInductionStep.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem heq_apply_of_eq {α : Sort*} {β : α → Sort*} (f : (a : α) → β a) {a b : α}
    (h : a = b) : HEq (f a) (f b) := by
  cases h
  exact HEq.rfl

namespace MetricCutCapEvent

theorem heq_transport {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s) :
    HEq (MetricCutCapEvent.transport hP hQ ha hs E) E := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact HEq.rfl

theorem heq_incomingMetric {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    {E F : MetricCutCapEvent P Q a s} (h : HEq E F) (τ : ℝ) :
    HEq (E.incoming.flow.base.metric τ) (F.incoming.flow.base.metric τ) := by
  cases h
  exact HEq.rfl

namespace SamePresentation

theorem of_eq {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    {E F : MetricCutCapEvent P Q a s} (h : E = F) : E.SamePresentation F :=
  h ▸ MetricCutCapEvent.SamePresentation.refl E

theorem of_heq_of_eq {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : MetricCutCapEvent P Q a s} {F : MetricCutCapEvent P' Q' a' s'}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s') (h : HEq E F) :
    E.SamePresentation F := by
  have h1 : MetricCutCapEvent.transport hP.symm hQ.symm ha.symm hs.symm F = E :=
    eq_of_heq ((MetricCutCapEvent.heq_transport hP.symm hQ.symm ha.symm hs.symm F).trans h.symm)
  rw [← h1]
  exact MetricCutCapEvent.transport_samePresentation hP.symm hQ.symm ha.symm hs.symm F

end SamePresentation

end MetricCutCapEvent

namespace ObservedHistory

theorem stageMetric_castSucc_apply {H : ObservedHistory.{u}} (i : Fin H.eventCount) (t : ℝ) :
    H.stageMetric i.castSucc t = (H.event i).incoming.flow.base.metric t := by
  rw [ObservedHistory.stageMetric]
  simp only [Fin.lastCases_castSucc]

end ObservedHistory

namespace RetainedCoreEvent

variable {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}

def transport (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s) : RetainedCoreEvent P' Q' a' s' := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact E

theorem transport_toMetricCutCapEvent (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s) :
    (transport hP hQ ha hs E).toMetricCutCapEvent =
      MetricCutCapEvent.transport hP hQ ha hs E.toMetricCutCapEvent := by
  cases hP
  cases hQ
  cases ha
  cases hs
  rfl

theorem transport_incoming_metric_heq (hP : P = P') (hQ : Q = Q') (ha : a = a')
    (hs : s = s') (E : RetainedCoreEvent P Q a s) (u : ℝ) :
    HEq ((transport hP hQ ha hs E).incoming.flow.base.metric u)
      (E.incoming.flow.base.metric u) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact HEq.rfl

theorem transport_outputMetric_heq (hP : P = P') (hQ : Q = Q') (ha : a = a')
    (hs : s = s') (E : RetainedCoreEvent P Q a s) :
    HEq (transport hP hQ ha hs E).outputMetric E.outputMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact HEq.rfl

end RetainedCoreEvent

namespace RetainedCoreHistory

def extendCoreEventLast (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) :
    RetainedCoreEvent
      ((H.toHistory).extendStage Q E.outputMetric (Fin.last H.eventCount).castSucc)
      ((H.toHistory).extendStage Q E.outputMetric (Fin.last H.eventCount).succ)
      ((H.toHistory).extendTime s (Fin.last H.eventCount).castSucc)
      ((H.toHistory).extendTime s (Fin.last H.eventCount).succ) :=
  RetainedCoreEvent.transport
    (ObservedHistory.extendStage_castSucc H.toHistory Q E.outputMetric
      (Fin.last H.eventCount)).symm
    (ObservedHistory.extendStage_last H.toHistory Q E.outputMetric).symm
    (ObservedHistory.extendTime_castSucc H.toHistory s (Fin.last H.eventCount)).symm
    (ObservedHistory.extendTime_last H.toHistory s).symm E

def extendCoreEventCast (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) (i : Fin H.eventCount) :
    RetainedCoreEvent
      ((H.toHistory).extendStage Q E.outputMetric (i.castSucc).castSucc)
      ((H.toHistory).extendStage Q E.outputMetric (i.castSucc).succ)
      ((H.toHistory).extendTime s (i.castSucc).castSucc)
      ((H.toHistory).extendTime s (i.castSucc).succ) :=
  RetainedCoreEvent.transport
    (ObservedHistory.extendStage_castSucc H.toHistory Q E.outputMetric (i.castSucc)).symm
    (ObservedHistory.extendStage_castSucc H.toHistory Q E.outputMetric i.succ).symm
    (ObservedHistory.extendTime_castSucc H.toHistory s (i.castSucc)).symm
    (ObservedHistory.extendTime_castSucc H.toHistory s i.succ).symm (H.coreEvent i)

def extendCoreEventFamily (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) :
    (e : Fin (H.eventCount + 1)) →
      RetainedCoreEvent ((H.toHistory).extendStage Q E.outputMetric e.castSucc)
        ((H.toHistory).extendStage Q E.outputMetric e.succ)
        ((H.toHistory).extendTime s e.castSucc) ((H.toHistory).extendTime s e.succ) :=
  Fin.lastCases (H.extendCoreEventLast E) (fun i => H.extendCoreEventCast E i)

theorem extendCoreEventFamily_castSucc (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) (i : Fin H.eventCount) :
    H.extendCoreEventFamily E i.castSucc = H.extendCoreEventCast E i :=
  Fin.lastCases_castSucc i

theorem extendCoreEventFamily_last (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) :
    H.extendCoreEventFamily E (Fin.last H.eventCount) = H.extendCoreEventLast E :=
  Fin.lastCases_last

def appendEvent (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) : RetainedCoreHistory.{u} where
  horizon := s
  horizon_nonneg := (ObservedHistory.time_nonneg (H.toHistory) (Fin.last H.eventCount)).trans hs.le
  eventCount := H.eventCount + 1
  time := (H.toHistory).extendTime s
  time_strictMono := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [ObservedHistory.extendTime_castSucc, ObservedHistory.extendTime_castSucc]
        exact H.time_strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · rw [ObservedHistory.extendTime_castSucc, ObservedHistory.extendTime_last]
        exact lt_of_le_of_lt (H.time_strictMono.monotone (Fin.le_last i')) hs
    · exact absurd hij (not_lt_of_ge (Fin.le_last j))
  time_zero := by
    have h0 : (0 : Fin (H.eventCount + 2)) = (0 : Fin (H.eventCount + 1)).castSucc := rfl
    rw [h0, ObservedHistory.extendTime_castSucc]
    exact H.time_zero
  time_le_horizon := by rw [ObservedHistory.extendTime_last]
  stage := (H.toHistory).extendStage Q E.outputMetric
  initialMetric := (H.toHistory).extendMetric Q E.outputMetric
  coreEvent := H.extendCoreEventFamily E
  event_initial := by
    intro e
    cases e using Fin.lastCases with
    | cast i =>
      rw [extendCoreEventFamily_castSucc, extendCoreEventCast,
        RetainedCoreEvent.transport_toMetricCutCapEvent]
      refine eq_of_heq ?_
      have htime : ((H.toHistory).event i).incoming.flow.base.metric
            ((H.toHistory).extendTime s (i.castSucc).castSucc) =
          ((H.toHistory).event i).incoming.flow.base.metric (H.time i.castSucc) := by
        rw [ObservedHistory.extendTime_castSucc (H.toHistory) s (i.castSucc)]
      exact (MetricCutCapEvent.transport_incoming_metric_heq _ _ _ _ ((H.toHistory).event i)
          ((H.toHistory).extendTime s (i.castSucc).castSucc)).trans
        ((heq_of_eq htime).trans ((heq_of_eq (H.event_initial i)).trans
          (ObservedHistory.extendMetric_castSucc_heq (H.toHistory) Q E.outputMetric
            (i.castSucc)).symm))
    | last =>
      rw [extendCoreEventFamily_last, extendCoreEventLast,
        RetainedCoreEvent.transport_toMetricCutCapEvent]
      refine eq_of_heq ?_
      have htime : E.toMetricCutCapEvent.incoming.flow.base.metric
            ((H.toHistory).extendTime s (Fin.last H.eventCount).castSucc) =
          E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) := by
        rw [ObservedHistory.extendTime_castSucc (H.toHistory) s (Fin.last H.eventCount)]
      exact (MetricCutCapEvent.transport_incoming_metric_heq _ _ _ _ E.toMetricCutCapEvent
          ((H.toHistory).extendTime s (Fin.last H.eventCount).castSucc)).trans
        ((heq_of_eq htime).trans ((heq_of_eq hinit).trans
          (ObservedHistory.extendMetric_castSucc_heq (H.toHistory) Q E.outputMetric
            (Fin.last H.eventCount)).symm))
  event_output := by
    intro e
    cases e using Fin.lastCases with
    | cast i =>
      rw [extendCoreEventFamily_castSucc, extendCoreEventCast,
        RetainedCoreEvent.transport_toMetricCutCapEvent]
      refine eq_of_heq ?_
      exact (MetricCutCapEvent.transport_outputMetric_heq _ _ _ _ ((H.toHistory).event i)).trans
        ((heq_of_eq (H.event_output i)).trans
          (ObservedHistory.extendMetric_castSucc_heq (H.toHistory) Q E.outputMetric
            i.succ).symm)
    | last =>
      rw [extendCoreEventFamily_last, extendCoreEventLast,
        RetainedCoreEvent.transport_toMetricCutCapEvent]
      refine eq_of_heq ?_
      exact (MetricCutCapEvent.transport_outputMetric_heq _ _ _ _ E.toMetricCutCapEvent).trans
        (ObservedHistory.extendMetric_last_heq (H.toHistory) Q E.outputMetric).symm
  finalSlab := fun h => absurd (by rw [ObservedHistory.extendTime_last] at h; exact h) (lt_irrefl s)
  final_initial := fun h =>
    False.elim (absurd (by rw [ObservedHistory.extendTime_last] at h; exact h) (lt_irrefl s))

theorem appendEvent_horizon (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).horizon = s := rfl

theorem appendEvent_eventCount (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).eventCount = H.eventCount + 1 := rfl

theorem appendEvent_time_apply (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (j : Fin (H.eventCount + 2)) :
    (H.appendEvent hs E hinit).time j = (H.toHistory).extendTime s j := rfl

theorem appendEvent_time_castSucc (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}}
    {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.appendEvent hs E hinit).time i.castSucc = H.time i := by
  rw [appendEvent_time_apply, ObservedHistory.extendTime_castSucc]

theorem appendEvent_time_last (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).time (Fin.last (H.eventCount + 1)) = s := by
  rw [appendEvent_time_apply, ObservedHistory.extendTime_last]

theorem appendEvent_stage_apply (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (j : Fin (H.eventCount + 2)) :
    (H.appendEvent hs E hinit).stage j = (H.toHistory).extendStage Q E.outputMetric j := rfl

theorem appendEvent_stage_castSucc (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}}
    {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.appendEvent hs E hinit).stage i.castSucc = H.stage i := by
  rw [appendEvent_stage_apply, ObservedHistory.extendStage_castSucc]

theorem appendEvent_stage_last (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).stage (Fin.last (H.eventCount + 1)) = Q := by
  rw [appendEvent_stage_apply, ObservedHistory.extendStage_last]

theorem appendEvent_initialMetric_castSucc_heq (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    HEq ((H.appendEvent hs E hinit).initialMetric i.castSucc) (H.initialMetric i) :=
  ObservedHistory.extendMetric_castSucc_heq (H.toHistory) Q E.outputMetric i

theorem appendEvent_initialMetric_last_heq (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    HEq ((H.appendEvent hs E hinit).initialMetric (Fin.last (H.eventCount + 1)))
      E.outputMetric :=
  ObservedHistory.extendMetric_last_heq (H.toHistory) Q E.outputMetric

theorem appendEvent_coreEvent_castSucc (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin H.eventCount) :
    (H.appendEvent hs E hinit).coreEvent i.castSucc = H.extendCoreEventCast E i :=
  extendCoreEventFamily_castSucc H E i

theorem appendEvent_coreEvent_last (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).coreEvent (Fin.last H.eventCount) = H.extendCoreEventLast E :=
  extendCoreEventFamily_last H E

theorem appendEvent_toHistory_eventCount (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).toHistory.eventCount = H.eventCount + 1 := rfl

theorem extendCoreEventFamily_toMetricCutCapEvent (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) (e : Fin (H.eventCount + 1)) :
    (H.extendCoreEventFamily E e).toMetricCutCapEvent =
      (H.toHistory).extendEventFamily E.toMetricCutCapEvent e := by
  cases e using Fin.lastCases with
  | cast i =>
    rw [extendCoreEventFamily_castSucc, extendCoreEventCast,
      ObservedHistory.extendEventFamily_castSucc, ObservedHistory.extendEventFamilyCast,
      RetainedCoreEvent.transport_toMetricCutCapEvent]
    rfl
  | last =>
    rw [extendCoreEventFamily_last, extendCoreEventLast,
      ObservedHistory.extendEventFamily_last, ObservedHistory.extendEventFamilyLast,
      RetainedCoreEvent.transport_toMetricCutCapEvent]
    rfl

theorem appendEvent_toHistory_time (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).toHistory.time = (H.toHistory).extendTime s := rfl

theorem appendEvent_toHistory_time_castSucc (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.appendEvent hs E hinit).toHistory.time i.castSucc = H.time i := by
  rw [appendEvent_toHistory_time H hs E hinit, ObservedHistory.extendTime_castSucc]

theorem appendEvent_toHistory_time_last (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.appendEvent hs E hinit).toHistory.time (Fin.last (H.eventCount + 1)) = s := by
  rw [appendEvent_toHistory_time H hs E hinit, ObservedHistory.extendTime_last]

theorem activeStage_appendEvent_toHistory (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < s) :
    (H.appendEvent hs E hinit).toHistory.activeStage
        ⟨H.horizon, H.horizon_nonneg, hhor.le⟩ = (Fin.last H.eventCount).castSucc := by
  refine ObservedHistory.activeStage_eq_of_maximal (H.appendEvent hs E hinit).toHistory _ _ ?_ ?_
  · rw [appendEvent_toHistory_time_castSucc H hs E hinit (Fin.last H.eventCount)]
    exact H.time_le_horizon
  · intro k hk
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · have hk' : H.time i ≤ H.horizon := by
        rw [← appendEvent_toHistory_time_castSucc H hs E hinit i]
        exact hk
      have hle : i ≤ Fin.last H.eventCount := by
        have h := ObservedHistory.le_activeStage (H.toHistory)
          ⟨H.horizon, H.horizon_nonneg, le_rfl⟩ i hk'
        rwa [(H.toHistory).activeStage_at_horizon] at h
      exact Fin.castSucc_le_castSucc_iff.mpr hle
    · exfalso
      have hk' : s ≤ H.horizon := by
        rw [← appendEvent_toHistory_time_last H hs E hinit]
        exact hk
      exact absurd hk' (not_le.mpr hhor)

theorem appendEvent_toHistory_restrict_eventCount (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < s) :
    ((H.appendEvent hs E hinit).toHistory.restrict
        ⟨H.horizon, H.horizon_nonneg, hhor.le⟩).eventCount = H.eventCount := by
  rw [ObservedHistory.restrict_eventCount, activeStage_appendEvent_toHistory H hs E hinit hhor]
  rfl

def extendHorizon (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) : RetainedCoreHistory.{u} where
  horizon := T
  horizon_nonneg := H.horizon_nonneg.trans hT
  eventCount := H.eventCount
  time := H.time
  time_strictMono := H.time_strictMono
  time_zero := H.time_zero
  time_le_horizon := H.time_le_horizon.trans hT
  stage := H.stage
  initialMetric := H.initialMetric
  coreEvent := H.coreEvent
  event_initial := H.event_initial
  event_output := H.event_output
  finalSlab := fun _ => S
  final_initial := fun _ => hS

theorem extendHorizon_eventCount (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T hT S hS).eventCount = H.eventCount := rfl

theorem extendHorizon_horizon (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T hT S hS).horizon = T := rfl

theorem extendHorizon_time (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.extendHorizon T hT S hS).time i = H.time i := rfl

theorem extendHorizon_stage (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin (H.eventCount + 1)) :
    (H.extendHorizon T hT S hS).stage i = H.stage i := rfl

theorem extendHorizon_coreEvent (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin H.eventCount) :
    (H.extendHorizon T hT S hS).coreEvent i = H.coreEvent i := rfl

def appendEventCompatible (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) : Prop :=
  ∀ (h : H.time (Fin.last H.eventCount) < H.horizon) (τ : ℝ),
    τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon →
    E.incoming.flow.base.metric τ = (H.finalSlab h).flow.base.metric τ

theorem appendEventCompatible_of_time_eq_horizon (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (htime : H.time (Fin.last H.eventCount) = H.horizon) : H.appendEventCompatible E := by
  intro h
  exact absurd (htime ▸ h) (lt_irrefl H.horizon)

theorem exists_retainedCoreHistory_eventCount_zero (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ H : RetainedCoreHistory.{u}, Nonempty (InitialIdentification P g H.toHistory) ∧
      H.eventCount = 0 ∧ 0 < H.horizon := by
  obtain ⟨T, hT, S, hS⟩ := exists_closedSlab_of_metric P g 0
  refine ⟨RetainedCoreHistory.ofClosedSlab g hT S hS, ?_, rfl, hT⟩
  exact ⟨{
    map := Diffeomorph.refl ThreeModel P.Carrier ∞
    positive := preservesTangentOrientation_refl P.orientation
    metric_eq := by
      intro x v w
      change g.inner x
        (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x v)
        (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x w) =
          g.inner x v w
      rw [mfderiv_id]
      rfl }⟩

theorem exists_retainedCoreHistory_eventCount_one (P : OrientedThreeStage.{u}) (g : P.Metric)
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s) (E : RetainedCoreEvent P Q 0 s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric 0 = g) :
    ∃ H : RetainedCoreHistory.{u}, Nonempty (InitialIdentification P g H.toHistory) ∧
      H.eventCount = 1 ∧ H.horizon = s := by
  refine ⟨(RetainedCoreHistory.atZero P g).appendEvent hs E hinit, ?_, rfl, rfl⟩
  exact ⟨{
    map := Diffeomorph.refl ThreeModel P.Carrier ∞
    positive := preservesTangentOrientation_refl P.orientation
    metric_eq := by
      intro x v w
      change g.inner x
        (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x v)
        (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x w) =
          g.inner x v w
      rw [mfderiv_id]
      rfl }⟩

theorem exists_retainedCoreHistory_eventCount_one_of_isEmpty_output
    (P : OrientedThreeStage.{u}) (g : P.Metric) {Q D N : OrientedThreeStage.{u}} {s : ℝ}
    (hs : 0 < s) (X : SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (G : P.IncomingSlab 0 s) (L : G.TerminalLimitMetric) (hinit : G.flow.base.metric 0 = g) :
    ∃ H : RetainedCoreHistory.{u}, Nonempty (InitialIdentification P g H.toHistory) ∧
      H.eventCount = 1 ∧ H.horizon = s :=
  exists_retainedCoreHistory_eventCount_one P g hs
    (RetainedCoreEvent.ofEmptyOutput X G L (OrientedThreeStage.metricOfIsEmpty Q)) hinit

end RetainedCoreHistory

namespace ObservedHistory

theorem appendEvent_isPrefixOf (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hhor : H.horizon < s)
    (hslab : ∀ (h : H.time (Fin.last H.eventCount) < H.horizon) (τ : ℝ),
      τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon →
      E.incoming.flow.base.metric τ = (H.finalSlab h).flow.base.metric τ) :
    H.IsPrefixOf (H.appendEvent hs E hinit) := by
  let K := H.appendEvent hs E hinit
  let b : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, hhor.le⟩
  have ha : K.activeStage b = (Fin.last H.eventCount).castSucc :=
    activeStage_appendEvent H hs E hinit hhor
  have hc : (K.restrict b).eventCount = H.eventCount := by
    rw [restrict_eventCount, ha]
    rfl
  have hidxT (j : Fin ((K.restrict b).eventCount + 1)) :
      Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (K.activeStage b).isLt) 1) j
        = (Fin.cast (congrArg (· + 1) hc) j).castSucc :=
    Fin.ext rfl
  have hidxE (i : Fin ((K.restrict b).eventCount)) :
      Fin.castLE (Nat.le_of_lt_succ (K.activeStage b).isLt) i
        = (Fin.cast hc i).castSucc :=
    Fin.ext rfl
  have hidxLast : Fin.cast (congrArg (· + 1) hc) (Fin.last (K.restrict b).eventCount) =
      Fin.last H.eventCount :=
    Fin.ext hc
  have htime (j : Fin ((K.restrict b).eventCount + 1)) :
      (K.restrict b).time j = H.time (Fin.cast (congrArg (· + 1) hc) j) :=
    (restrict_time_apply K b j).trans
      ((eq_of_heq (heq_apply_of_eq K.time (hidxT j))).trans
        ((appendEvent_time_apply H hs E hinit _).trans
          (extendTime_castSucc H s (Fin.cast (congrArg (· + 1) hc) j))))
  have hlast : (K.restrict b).time (Fin.last (K.restrict b).eventCount) =
      H.time (Fin.last H.eventCount) :=
    (htime (Fin.last (K.restrict b).eventCount)).trans (congrArg H.time hidxLast)
  have hstage (j : Fin ((K.restrict b).eventCount + 1)) :
      (K.restrict b).stage j = H.stage (Fin.cast (congrArg (· + 1) hc) j) :=
    (restrict_stage_apply K b j).trans
      ((eq_of_heq (heq_apply_of_eq K.stage (hidxT j))).trans
        ((appendEvent_stage_apply H hs E hinit _).trans
          (extendStage_castSucc H Q E.outputMetric (Fin.cast (congrArg (· + 1) hc) j))))
  have hinitm (j : Fin ((K.restrict b).eventCount + 1)) :
      HEq ((K.restrict b).initialMetric j)
        (H.initialMetric (Fin.cast (congrArg (· + 1) hc) j)) :=
    (restrict_initialMetric_heq K b j).trans
      ((heq_apply_of_eq K.initialMetric (hidxT j)).trans
        (appendEvent_initialMetric_castSucc_heq H hs E hinit
          (Fin.cast (congrArg (· + 1) hc) j)))
  have hevent (i : Fin ((K.restrict b).eventCount)) :
      ((K.restrict b).event i).SamePresentation (H.event (Fin.cast hc i)) :=
    MetricCutCapEvent.SamePresentation.of_heq_of_eq (hstage i.castSucc) (hstage i.succ)
      (htime i.castSucc) (htime i.succ)
      ((restrict_event K b i).trans
        ((heq_of_eq (appendEvent_event_apply H hs E hinit
            (Fin.castLE (Nat.le_of_lt_succ (K.activeStage b).isLt) i))).trans
          ((heq_apply_of_eq (H.extendEventFamily E) (hidxE i)).trans
            ((heq_of_eq (extendEventFamily_castSucc H E (Fin.cast hc i))).trans
              (MetricCutCapEvent.heq_transport _ _ _ _
                (H.event (Fin.cast hc i)))))))
  have hmetric (j : Fin ((K.restrict b).eventCount + 1))
      (τ : ℝ) (hτ : τ ∈ (K.restrict b).stageDomain j) :
      HEq ((K.restrict b).stageMetric j τ)
        (H.stageMetric (Fin.cast (congrArg (· + 1) hc) j) τ) := by
    refine (K.restrict_stageMetric b j τ hτ).trans ?_
    refine (heq_apply_of_eq (fun x => K.stageMetric x τ) (hidxT j)).trans ?_
    generalize hk : Fin.cast (congrArg (· + 1) hc) j = k
    cases k using Fin.lastCases with
    | cast i =>
      refine (heq_of_eq (stageMetric_castSucc_apply (H := K) i.castSucc τ)).trans ?_
      refine (MetricCutCapEvent.heq_incomingMetric
        ((heq_of_eq (appendEvent_event_apply H hs E hinit i.castSucc)).trans
          (heq_of_eq (extendEventFamily_castSucc H E i))) τ).trans ?_
      exact (MetricCutCapEvent.transport_incoming_metric_heq _ _ _ _ (H.event i) τ).trans
        (heq_of_eq (stageMetric_castSucc_apply (H := H) i τ)).symm
    | last =>
      refine (heq_of_eq (stageMetric_castSucc_apply (H := K) (Fin.last H.eventCount) τ)).trans ?_
      refine (MetricCutCapEvent.heq_incomingMetric
        (heq_of_eq (appendEvent_event_last H hs E hinit)) τ).trans ?_
      refine (MetricCutCapEvent.transport_incoming_metric_heq _ _ _ _ E τ).trans ?_
      rw [ObservedHistory.stageMetric, Fin.lastCases_last]
      have hjval : j.val = (K.restrict b).eventCount := by
        have hv := congrArg Fin.val hk
        simp only [Fin.val_cast, Fin.val_last] at hv
        rw [hv]
        exact hc.symm
      have hj : j = Fin.last (K.restrict b).eventCount := Fin.ext hjval
      have hτ' : τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
        have h1 := hτ
        rw [hj] at h1
        simp only [ObservedHistory.stageDomain, Fin.lastCases_last, Set.mem_Icc] at h1
        rw [hlast, ObservedHistory.restrict_horizon] at h1
        exact h1
      split_ifs with h
      · exact heq_of_eq (hslab h τ hτ')
      · have hτtime : τ = H.time (Fin.last H.eventCount) :=
          le_antisymm (hτ'.2.trans (not_lt.mp h)) hτ'.1
        subst hτtime
        exact heq_of_eq hinit
  refine ⟨hhor.le, ?_⟩
  exact
    { horizon_eq := rfl
      count_eq := hc
      time_eq := htime
      stage_eq := hstage
      initialMetric_heq := hinitm
      event_eq := hevent
      metric_heq := hmetric }

end ObservedHistory

namespace RetainedCoreHistory

theorem appendEvent_toHistory_samePresentation (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    ObservedHistory.SamePresentation (H.appendEvent hs E hinit).toHistory
      ((H.toHistory).appendEvent hs E.toMetricCutCapEvent hinit) := by
  let K := (H.toHistory).appendEvent hs E.toMetricCutCapEvent hinit
  have hKtime : K.time = (H.toHistory).extendTime s := rfl
  have hKstage : K.stage = (H.toHistory).extendStage Q E.outputMetric := rfl
  have hKinitial : K.initialMetric = (H.toHistory).extendMetric Q E.outputMetric := rfl
  have hKevent : K.event = (H.toHistory).extendEventFamily E.toMetricCutCapEvent := rfl
  have hcnt : (H.appendEvent hs E hinit).toHistory.eventCount = K.eventCount :=
    (appendEvent_toHistory_eventCount H hs E hinit).trans
      (ObservedHistory.appendEvent_eventCount (H.toHistory) hs E.toMetricCutCapEvent hinit).symm
  have htime (j : Fin ((H.appendEvent hs E hinit).toHistory.eventCount + 1)) :
      (H.appendEvent hs E hinit).toHistory.time j =
        K.time (Fin.cast (congrArg (· + 1) hcnt) j) := by
    rw [appendEvent_toHistory_time H hs E hinit, hKtime]
    exact congrArg ((H.toHistory).extendTime s) (Fin.ext (by simp))
  have hstage (j : Fin ((H.appendEvent hs E hinit).toHistory.eventCount + 1)) :
      (H.appendEvent hs E hinit).toHistory.stage j =
        K.stage (Fin.cast (congrArg (· + 1) hcnt) j) := by
    rw [show (H.appendEvent hs E hinit).toHistory.stage =
        (H.toHistory).extendStage Q E.outputMetric from rfl, hKstage]
    exact congrArg ((H.toHistory).extendStage Q E.outputMetric) (Fin.ext (by simp))
  have hinitm (j : Fin ((H.appendEvent hs E hinit).toHistory.eventCount + 1)) :
      HEq ((H.appendEvent hs E hinit).toHistory.initialMetric j)
        (K.initialMetric (Fin.cast (congrArg (· + 1) hcnt) j)) := by
    rw [show (H.appendEvent hs E hinit).toHistory.initialMetric =
        (H.toHistory).extendMetric Q E.outputMetric from rfl, hKinitial]
    exact heq_apply_of_eq (fun x => (H.toHistory).extendMetric Q E.outputMetric x)
      (Fin.ext (by simp))
  have hevHeq (i : Fin ((H.appendEvent hs E hinit).toHistory.eventCount)) :
      HEq ((H.appendEvent hs E hinit).toHistory.event i) (K.event (Fin.cast hcnt i)) := by
    have hidx : i = Fin.cast hcnt i := Fin.ext (by simp)
    refine (heq_of_eq (show (H.appendEvent hs E hinit).toHistory.event i =
      (H.extendCoreEventFamily E i).toMetricCutCapEvent from rfl)).trans ?_
    refine (heq_of_eq (extendCoreEventFamily_toMetricCutCapEvent H E i)).trans ?_
    refine (heq_apply_of_eq
      (fun x => (H.toHistory).extendEventFamily E.toMetricCutCapEvent x) hidx).trans ?_
    exact (heq_of_eq (congrArg
      (fun g => g (Fin.cast hcnt i)) hKevent)).symm
  have hevent (i : Fin ((H.appendEvent hs E hinit).toHistory.eventCount)) :
      ((H.appendEvent hs E hinit).toHistory.event i).SamePresentation
        (K.event (Fin.cast hcnt i)) :=
    MetricCutCapEvent.SamePresentation.of_heq_of_eq (hstage i.castSucc) (hstage i.succ)
      (htime i.castSucc) (htime i.succ) (hevHeq i)
  have hmetric (j : Fin ((H.appendEvent hs E hinit).toHistory.eventCount + 1))
      (τ : ℝ) (hτ : τ ∈ (H.appendEvent hs E hinit).toHistory.stageDomain j) :
      HEq ((H.appendEvent hs E hinit).toHistory.stageMetric j τ)
        (K.stageMetric (Fin.cast (congrArg (· + 1) hcnt) j) τ) := by
    cases j using Fin.lastCases with
    | cast i =>
      refine (heq_of_eq (ObservedHistory.stageMetric_castSucc_apply
        (H := (H.appendEvent hs E hinit).toHistory) i τ)).trans ?_
      exact (MetricCutCapEvent.heq_incomingMetric (hevHeq i) τ).trans
        (heq_of_eq (ObservedHistory.stageMetric_castSucc_apply (H := K)
          (Fin.cast hcnt i) τ)).symm
    | last =>
      have hidxlast : Fin.last (H.appendEvent hs E hinit).toHistory.eventCount =
          Fin.last K.eventCount :=
        Fin.ext hcnt
      have hidxlast' : Fin.cast (congrArg (· + 1) hcnt)
          (Fin.last (H.appendEvent hs E hinit).toHistory.eventCount) = Fin.last K.eventCount :=
        Fin.ext hcnt
      have hL : (H.appendEvent hs E hinit).toHistory.stageMetric
          (Fin.last (H.appendEvent hs E hinit).toHistory.eventCount) τ =
          (H.appendEvent hs E hinit).toHistory.initialMetric
            (Fin.last (H.appendEvent hs E hinit).toHistory.eventCount) := by
        have hLtime : (H.appendEvent hs E hinit).toHistory.time
            (Fin.last (H.appendEvent hs E hinit).toHistory.eventCount) = s :=
          appendEvent_toHistory_time_last H hs E hinit
        have hLhor : (H.appendEvent hs E hinit).toHistory.horizon = s :=
          appendEvent_horizon H hs E hinit
        rw [ObservedHistory.stageMetric, Fin.lastCases_last]
        split_ifs with h
        · exact absurd (by rw [hLtime, hLhor] at h; exact h) (lt_irrefl s)
        · rfl
      have hR : K.stageMetric (Fin.last K.eventCount) τ =
          K.initialMetric (Fin.last K.eventCount) := by
        have hRtime : K.time (Fin.last K.eventCount) = s :=
          ObservedHistory.appendEvent_time_last (H.toHistory) hs E.toMetricCutCapEvent hinit
        have hRhor : K.horizon = s :=
          ObservedHistory.appendEvent_horizon (H.toHistory) hs E.toMetricCutCapEvent hinit
        rw [ObservedHistory.stageMetric, Fin.lastCases_last]
        split_ifs with h
        · exact absurd (by rw [hRtime, hRhor] at h; exact h) (lt_irrefl s)
        · rfl
      rw [hidxlast', hL, hR, hKinitial,
        show (H.appendEvent hs E hinit).toHistory.initialMetric =
          (H.toHistory).extendMetric Q E.outputMetric from rfl]
      exact heq_apply_of_eq (fun x => (H.toHistory).extendMetric Q E.outputMetric x)
        hidxlast
  exact
    { horizon_eq := (appendEvent_horizon H hs E hinit).trans
        (ObservedHistory.appendEvent_horizon (H.toHistory) hs E.toMetricCutCapEvent hinit).symm
      count_eq := hcnt
      time_eq := htime
      stage_eq := hstage
      initialMetric_heq := hinitm
      event_eq := hevent
      metric_heq := hmetric }

theorem appendEvent_isPrefixOf (H : RetainedCoreHistory.{u}) {Q : OrientedThreeStage.{u}}
    {s : ℝ} (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hhor : H.horizon < s) (hcompat : H.appendEventCompatible E) :
    (H.toHistory).IsPrefixOf (H.appendEvent hs E hinit).toHistory := by
  have hprefix := ObservedHistory.appendEvent_isPrefixOf (H.toHistory) hs
    E.toMetricCutCapEvent hinit hhor hcompat
  refine ⟨hhor.le, ?_⟩
  exact (ObservedHistory.SamePresentation.restrict (H.appendEvent hs E hinit).toHistory
    (appendEvent_toHistory_samePresentation H hs E hinit)
    ⟨H.horizon, H.horizon_nonneg, hhor.le⟩).trans hprefix.presentation

theorem atZero_appendEvent_isPrefixOf (P : OrientedThreeStage.{u}) (g : P.Metric)
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric 0 = g) :
    (RetainedCoreHistory.atZero P g).toHistory.IsPrefixOf
      ((RetainedCoreHistory.atZero P g).appendEvent hs E hinit).toHistory :=
  appendEvent_isPrefixOf (RetainedCoreHistory.atZero P g) hs E hinit hs
    (appendEventCompatible_of_time_eq_horizon (RetainedCoreHistory.atZero P g) E rfl)

end RetainedCoreHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TowerInductionStep.lean ======
