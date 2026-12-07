-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EmptyHistory.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerExtinction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinctionTower.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CoreCompatibleExtinctionTower.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreTower.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.OpenCoreSubmanifold
import Submission.DG.Topology.Manifold.SmoothEmbeddingRestriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EmptyHistory.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

theorem metric_eq_of_isEmpty (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g h : P.Metric) : g = h :=
  SmoothRiemannianMetric.ext_inner fun x => isEmptyElim x

def emptyClosedSlab (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) {a b : ℝ} (hab : a < b) : P.ClosedSlab a b where
  lt := hab
  flow := ⟨⟨fun _ => g⟩⟩
  equation := {
    smoothMetric := {
      coeff := fun x => isEmptyElim x
      coeff_cont := fun x => isEmptyElim x
      metricTensor_cont := continuous_iff_continuousAt.mpr fun q => isEmptyElim q.2
      frameCompSmooth := by
        intro Idx _ frame U hframe i j q hq
        exact isEmptyElim q.2 }
    smoothConnection := fun _ =>
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
    equation := fun _ x => isEmptyElim x
    scalarCont := fun q _ => isEmptyElim q.2
    scalarTime := fun _ _ x => isEmptyElim x
    ricciCont := continuous_iff_continuousAt.mpr fun q => isEmptyElim q.2
    rm04Cont := continuous_iff_continuousAt.mpr fun q => isEmptyElim q.2
    ricciNormSpace := fun _ _ x => isEmptyElim x
    ricciNormGrad := fun _ _ x => isEmptyElim x }
  smoothUpTo := fun x => isEmptyElim x

end OrientedThreeStage

namespace ObservedHistory

variable (H : ObservedHistory.{u})

def emptyExtension [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : ObservedHistory.{u} :=
  { H with
    horizon := B
    horizon_nonneg := H.horizon_nonneg.trans hB
    time_le_horizon := H.time_le_horizon.trans hB
    finalSlab := fun h => (H.stage (Fin.last H.eventCount)).emptyClosedSlab
      (H.initialMetric (Fin.last H.eventCount)) h
    final_initial := fun _ => rfl }

@[simp] theorem emptyExtension_horizon
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : (H.emptyExtension B hB).horizon = B := rfl

theorem isPrefixOf_emptyExtension
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : H.IsPrefixOf (H.emptyExtension B hB) := by
  let E := H.emptyExtension B hB
  let b : Icc (0 : ℝ) E.horizon := ⟨H.horizon, H.horizon_nonneg, hB⟩
  have ha : E.activeStage b = Fin.last H.eventCount :=
    E.activeStage_eq_of_maximal b _ H.time_le_horizon (fun _ _ => Fin.le_last _)
  have hc : (E.restrict b).eventCount = H.eventCount := congrArg Fin.val ha
  refine ⟨hB, {
    horizon_eq := rfl
    count_eq := hc
    time_eq := fun _ => rfl
    stage_eq := fun _ => rfl
    initialMetric_heq := fun _ => HEq.rfl
    event_eq := fun _ => MetricCutCapEvent.SamePresentation.refl _
    metric_heq := ?_ }⟩
  intro j t ht
  have hm := E.restrict_stageMetric b j t ht
  apply hm.trans
  let k : Fin (H.eventCount + 1) := Fin.cast (congrArg (· + 1) hc) j
  change HEq (E.stageMetric k t) (H.stageMetric k t)
  cases k using Fin.lastCases with
  | cast i =>
    simp only [E, emptyExtension] at *
    simp only [stageMetric, Fin.lastCases_castSucc]
    rfl
  | last =>
    apply heq_of_eq
    exact (H.stage (Fin.last H.eventCount)).metric_eq_of_isEmpty _ _

theorem IsPrefixOf.eventCount_eq_of_empty {H K : ObservedHistory.{u}}
    (h : H.IsPrefixOf K) [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier] :
    K.eventCount = H.eventCount := by
  let a : Icc (0 : ℝ) H.horizon := ⟨H.horizon, H.horizon_nonneg, le_rfl⟩
  let b : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  have he : H.stage (Fin.last H.eventCount) = K.stageAt b := by
    have hs := h.stageAt_eq a
    simpa only [a, b, stageAt, activeStage_at_horizon] using hs
  let : IsEmpty (K.stageAt b).Carrier := he ▸ inferInstance
  have hb := K.empty_stage_is_last (K.activeStage b)
  have hc := h.presentation.count_eq
  change (K.activeStage b).val = H.eventCount at hc
  rw [hb] at hc
  exact hc

theorem emptyExtension_unique
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) (K : ObservedHistory.{u})
    (hK : H.IsPrefixOf K) (horizon_eq : K.horizon = B) :
    (H.emptyExtension B hB).SamePresentation K := by
  let E := H.emptyExtension B hB
  let b : Icc (0 : ℝ) K.horizon :=
    ⟨H.horizon, H.horizon_nonneg, hK.horizon_le⟩
  have R := hK.presentation.symm
  have hc : H.eventCount = K.eventCount := hK.eventCount_eq_of_empty.symm
  refine {
    horizon_eq := horizon_eq.symm
    count_eq := hc
    time_eq := fun j => R.time_eq j
    stage_eq := fun j => R.stage_eq j
    initialMetric_heq := fun j => R.initialMetric_heq j
    event_eq := fun i => R.event_eq i
    metric_heq := ?_ }
  intro j t ht
  cases j using Fin.lastCases with
  | cast i =>
    change Fin H.eventCount at i
    dsimp only [emptyExtension] at *
    have htime : t ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
      simpa only [emptyExtension, stageDomain, Fin.lastCases_castSucc] using ht
    have hevent : (H.event i).SamePresentation (K.event (Fin.cast hc i)) := R.event_eq i
    have hm := hevent.incomingMetric_heq t htime
    have hi : Fin.cast (congrArg (· + 1) hc) i.castSucc =
        (Fin.cast hc i).castSucc := Fin.ext rfl
    let iE : Fin (H.emptyExtension B hB).eventCount := ⟨i.val, i.isLt⟩
    change HEq ((H.emptyExtension B hB).stageMetric iE.castSucc t)
      (K.stageMetric (Fin.cast (congrArg (· + 1) hc) i.castSucc) t)
    rw [hi]
    simp only [stageMetric, Fin.lastCases_castSucc]
    exact hm
  | last =>
    have he := R.stage_eq (Fin.last H.eventCount)
    have hmetrics : ∀ (P Q : OrientedThreeStage.{u}), P = Q →
        IsEmpty P.Carrier → ∀ (g : P.Metric) (k : Q.Metric), HEq g k := by
      intro P Q he hempty g k
      subst Q
      let := hempty
      exact heq_of_eq (P.metric_eq_of_isEmpty g k)
    exact hmetrics _ _ he inferInstance _ _

end ObservedHistory

namespace InitialIdentification

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {H : ObservedHistory.{u}}

def emptyExtension (A : InitialIdentification P g H)
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : InitialIdentification P g (H.emptyExtension B hB) where
  map := A.map
  positive := A.positive
  metric_eq := A.metric_eq

theorem isPrefixOf_emptyExtension (A : InitialIdentification P g H)
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : A.IsPrefixOf (A.emptyExtension B hB) :=
  ⟨H.isPrefixOf_emptyExtension B hB, HEq.rfl⟩

end InitialIdentification

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EmptyHistory.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerExtinction.lean ======
section


noncomputable section

open Set Filter
open Bundle Manifold
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

universe u

def towerExtinct {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) : Prop :=
  ∃ (b : ℝ) (hb : 0 ≤ b),
    IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier

namespace ObservedHistory

theorem not_uniform_records_of_horizon_eq_zero (H : ObservedHistory.{u}) {c A : ℝ}
    (hh : H.horizon = 0)
    (hne : Nonempty (H.stage (Fin.last H.eventCount)).Carrier) :
    ¬ (∀ _Q : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
        Nonempty (ObservedComparisonRecord H c A)) := by
  intro records
  obtain ⟨R⟩ := records (ConnectedComponents.mk hne.some)
  have hpos : 0 < H.horizon := R.hypotheses.horizon_pos
  rw [hh] at hpos
  exact absurd hpos (lt_irrefl 0)

theorem uniform_records_iff_final_empty_of_threshold_lt (H : ObservedHistory.{u}) {c A : ℝ}
    (hH : extinctionThreshold c A < H.horizon) :
    (∀ _Q : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord H c A)) ↔
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier :=
  ⟨fun records => H.final_empty_of_uniform_records hH records,
    fun hempty _Q =>
      False.elim ((ConnectedComponents.isEmpty_iff_isEmpty.mpr hempty).false _Q)⟩

end ObservedHistory

namespace ObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem records_iff_final_empty_of_threshold_lt (T : ObservationTower P g) (b : ℝ) (hb : 0 ≤ b)
    {c A : ℝ} (h : extinctionThreshold c A < b) :
    (∀ _terminal : ConnectedComponents ((T.observe b hb).stage
        (Fin.last (T.observe b hb).eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord (T.observe b hb) c A)) ↔
      IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier :=
  ObservedHistory.uniform_records_iff_final_empty_of_threshold_lt (T.observe b hb) h

theorem uniform_records_iff_records_below_threshold_and_extinct (T : ObservationTower P g)
    {c A : ℝ} :
    (∀ (b : ℝ) (hb : 0 < b) (_terminal : ConnectedComponents ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier),
      Nonempty (ObservedComparisonRecord (T.observe b hb.le) c A)) ↔
      ((∀ (b : ℝ) (hb : 0 < b), b ≤ extinctionThreshold c A →
        ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier,
        Nonempty (ObservedComparisonRecord (T.observe b hb.le) c A)) ∧
      (∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
        IsEmpty ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier)) := by
  constructor
  · intro records
    exact ⟨fun b hb _ => records b hb,
      fun b hb hlt => (T.records_iff_final_empty_of_threshold_lt b hb.le hlt).mp (records b hb)⟩
  · rintro ⟨below, above⟩ b hb
    by_cases hle : b ≤ extinctionThreshold c A
    · exact below b hb hle
    · have hlt : extinctionThreshold c A < b := lt_of_not_ge hle
      exact (T.records_iff_final_empty_of_threshold_lt b hb.le hlt).mpr (above b hb hlt)

theorem not_uniform_records_including_zero_horizon (T : ObservationTower P g)
    [Nonempty P.Carrier] {c A : ℝ} :
    ¬ (∀ (b : ℝ) (hb : 0 ≤ b)
      (_terminal : ConnectedComponents ((T.observe b hb).stage
        (Fin.last (T.observe b hb).eventCount)).Carrier),
      Nonempty (ObservedComparisonRecord (T.observe b hb) c A)) := by
  intro records
  have hh : (T.observe 0 le_rfl).horizon = 0 := rfl
  have hcount : (T.observe 0 le_rfl).eventCount = 0 :=
    ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.observe 0 le_rfl) hh
  have hlast : Fin.last (T.observe 0 le_rfl).eventCount =
      (0 : Fin ((T.observe 0 le_rfl).eventCount + 1)) := Fin.ext (by simp [hcount])
  have hne : Nonempty ((T.observe 0 le_rfl).stage
      (Fin.last (T.observe 0 le_rfl).eventCount)).Carrier := by
    have h0 : Nonempty ((T.observe 0 le_rfl).stage 0).Carrier :=
      (T.observeInitial 0 le_rfl).initial_nonempty
    rwa [hlast]
  exact ObservedHistory.not_uniform_records_of_horizon_eq_zero (T.observe 0 le_rfl) hh hne
    (fun Q => records 0 le_rfl Q)

theorem uniform_records_below_threshold_of_isEmpty_at_zero (T : ObservationTower P g) {c A : ℝ}
    (h0 : IsEmpty ((T.observe 0 le_rfl).stage (Fin.last (T.observe 0 le_rfl).eventCount)).Carrier) :
    ∀ (b : ℝ) (hb : 0 < b), b ≤ extinctionThreshold c A →
      ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier,
        Nonempty (ObservedComparisonRecord (T.observe b hb.le) c A) := by
  intro b hb _hle terminal
  have hb0 : 0 ≤ b := hb.le
  have hempty : IsEmpty ((T.observe b hb0).stage
      (Fin.last (T.observe b hb0).eventCount)).Carrier :=
    @ObservationTower.empty_absorbing P g T 0 b le_rfl hb0 hb0 h0
  exact False.elim ((ConnectedComponents.isEmpty_iff_isEmpty.mpr hempty).false terminal)

end ObservationTower

theorem exists_poincare_controlled_extinction_of_tower_extinct {P : OrientedThreeStage.{u}}
    {g : P.Metric} (T : ObservationTower P g) [Nonempty P.Carrier]
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      SmoothCutCapCompletion ((T.observe b hb).event i).transition)
    (hout : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier)
    (hextinct : towerExtinct T) :
    Nonempty (PoincareControlledExtinction P.toClosedOrientedManifold g) := by
  obtain ⟨b, hb, hempty⟩ := hextinct
  exact exists_poincare_controlled_extinction_of_observedHistory P g (T.observe b hb)
    (T.observeInitial b hb) (hc b hb) (hout b hb) (hctrl b hb) hempty

theorem exists_poincare_controlled_extinction_of_closedOriented_tower_extinct
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    [Nonempty M.Carrier] (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : ObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      SmoothCutCapCompletion ((T.observe b hb).event i).transition)
    (hout : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier)
    (hextinct : towerExtinct T) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  @exists_poincare_controlled_extinction_of_tower_extinct
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g T
    ‹Nonempty M.Carrier› hc hout hctrl hextinct

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerExtinction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinctionTower.lean ======
section


noncomputable section

open Bundle Manifold
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

def hasExtinctObservationTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) : Prop :=
  ∃ T : ObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g,
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      Nonempty (SmoothCutCapCompletion ((T.observe b hb).event i).transition)) ∧
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1)) ∧
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier) ∧
    towerExtinct T

theorem exists_poincare_controlled_extinction_of_extinctObservationTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : hasExtinctObservationTower M g) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) := by
  obtain ⟨T, hc, hout, hctrl, hextinct⟩ := h
  exact exists_poincare_controlled_extinction_of_closedOriented_tower_extinct
    M g T (fun b hb i => (hc b hb i).some) hout hctrl hextinct

theorem not_isEmpty_terminal_at_zero {P : OrientedThreeStage.{u}} {g : P.Metric}
    [Nonempty P.Carrier] (T : ObservationTower P g) :
    ¬ IsEmpty ((T.observe 0 le_rfl).stage (Fin.last (T.observe 0 le_rfl).eventCount)).Carrier := by
  intro h
  have hcount : (T.observe 0 le_rfl).eventCount = 0 :=
    ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.observe 0 le_rfl) rfl
  have hlast : Fin.last (T.observe 0 le_rfl).eventCount =
      (0 : Fin ((T.observe 0 le_rfl).eventCount + 1)) := Fin.ext (by simp [hcount])
  have hne : Nonempty ((T.observe 0 le_rfl).stage
      (Fin.last (T.observe 0 le_rfl).eventCount)).Carrier := by
    have h0 : Nonempty ((T.observe 0 le_rfl).stage 0).Carrier :=
      (T.observeInitial 0 le_rfl).initial_nonempty
    rwa [hlast]
  exact hne.elim fun x => h.false x

theorem towerExtinct_iff_exists_pos {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) [Nonempty P.Carrier] :
    towerExtinct T ↔
      ∃ (b : ℝ) (hb : 0 < b),
        IsEmpty ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier := by
  constructor
  · rintro ⟨b, hb, h⟩
    rcases eq_or_lt_of_le hb with h0 | hpos
    · subst h0
      exact absurd (by simpa using h) (not_isEmpty_terminal_at_zero T)
    · exact ⟨b, hpos, h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb.le, h⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinctionTower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CoreCompatibleExtinctionTower.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

def hasCoreCompatibleEventsOfHistory (H : ObservedHistory.{u}) : Prop :=
  ∀ i : Fin H.eventCount, (H.event i).coreCompatibility

def hasCoreCompatibleEvents {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) : Prop :=
  ∀ (b : ℝ) (hb : 0 ≤ b), hasCoreCompatibleEventsOfHistory (T.observe b hb)

theorem hasCoreCompatibleEventsOfHistory_observe_zero {P : OrientedThreeStage.{u}}
    {g : P.Metric} (T : ObservationTower P g) :
    hasCoreCompatibleEventsOfHistory (T.observe 0 le_rfl) := by
  intro i
  have h : (T.observe 0 le_rfl).eventCount = 0 :=
    ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.observe 0 le_rfl) rfl
  exact (h ▸ i).elim0

theorem isOpen_old_of_coreCompatibleEvents {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (h : hasCoreCompatibleEvents T) :
    ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      IsOpen (((T.observe b hb).event i).old :
        Set ((T.observe b hb).event i).transition.trace.tubes.core) :=
  fun b hb i => ((T.observe b hb).event i).isOpen_old_of_coreCompatibility (h b hb i)

theorem coreInclusion_isSmoothEmbedding_of_coreCompatibleEvents
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    (h : hasCoreCompatibleEvents T) :
    ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1) :=
  fun b hb i =>
    ((T.observe b hb).event i).coreInclusion_isSmoothEmbedding_of_coreCompatibility (h b hb i)

theorem hasExtinctObservationTower_of_coreCompatibleEvents
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : ObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      Nonempty (SmoothCutCapCompletion ((T.observe b hb).event i).transition))
    (hcore : hasCoreCompatibleEvents T)
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier)
    (hextinct : towerExtinct T) :
    hasExtinctObservationTower M g :=
  ⟨T, hc, coreInclusion_isSmoothEmbedding_of_coreCompatibleEvents T hcore, hctrl, hextinct⟩

def hasCoreCompatibleObservationTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) : Prop :=
  ∃ T : ObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g,
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      Nonempty (SmoothCutCapCompletion ((T.observe b hb).event i).transition)) ∧
    hasCoreCompatibleEvents T ∧
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier) ∧
    towerExtinct T

theorem hasExtinctObservationTower_of_coreCompatible
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : hasCoreCompatibleObservationTower M g) : hasExtinctObservationTower M g := by
  obtain ⟨T, hc, hcore, hctrl, hextinct⟩ := h
  exact hasExtinctObservationTower_of_coreCompatibleEvents M g T hc hcore hctrl hextinct

theorem exists_poincare_controlled_extinction_of_coreCompatible
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : hasCoreCompatibleObservationTower M g) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_extinctObservationTower M g
    (hasExtinctObservationTower_of_coreCompatible M g h)

theorem exists_isOpenCoreSubmanifold {P Q D N : OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) :
    ∃ (old : Type u) (oldTop : TopologicalSpace old)
      (oldCharts : ChartedSpace (EuclideanHalfSpace 3) old) (ι : old → X.trace.tubes.core),
      @IsOpenCoreSubmanifold P Q D N X old oldTop oldCharts ι :=
  ⟨↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
      TopologicalSpace.Opens X.trace.tubes.core),
    inferInstance, X.coreOpensCharts _, Subtype.val,
    X.isOpenCoreSubmanifold_retainedCore⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CoreCompatibleExtinctionTower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreTower.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}}

def retainedCoreOpens (X : SmoothCutCapTransition P Q D N) :
    TopologicalSpace.Opens X.trace.tubes.core :=
  ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩

end SmoothCutCapTransition

private theorem isManifold_opens {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (U : TopologicalSpace.Opens M) : IsManifold (𝓡∂ 3) ∞ (↥U) :=
  inferInstance

structure RetainedCoreEvent (P Q : OrientedThreeStage.{u}) (a s : ℝ) where
  discarded : OrientedThreeStage.{u}
  capped : OrientedThreeStage.{u}
  transition : SmoothCutCapTransition P Q discarded capped
  incoming : P.IncomingSlab a s
  terminal : incoming.TerminalLimitMetric
  outputMetric : Q.Metric
  oldTerminal : C((transition.retainedCoreOpens : Type u), incoming.terminalRegularOpen)
  oldTerminal_eq : ∀ x : transition.retainedCoreOpens, (oldTerminal x).1 = x.1.1
  oldOutput : C((transition.retainedCoreOpens : Type u), Q.Carrier)
  oldOutput_eq : ∀ x : transition.retainedCoreOpens,
    transition.trace.presentation (transition.trace.capping.coreInclusion x.1) =
      Sum.inl (oldOutput x)
  old_metric_eq : letI := transition.coreOpensCharts transition.retainedCoreOpens
    ∀ (x : transition.retainedCoreOpens) (v w : TangentSpace (𝓡∂ 3) x),
      terminal.metric.inner (oldTerminal x)
          (mfderiv (𝓡∂ 3) ThreeModel oldTerminal x v)
          (mfderiv (𝓡∂ 3) ThreeModel oldTerminal x w) =
        outputMetric.inner (oldOutput x)
          (mfderiv (𝓡∂ 3) ThreeModel oldOutput x v)
          (mfderiv (𝓡∂ 3) ThreeModel oldOutput x w)
  every_child_meets_old : ∀ c : ConnectedComponents Q.Carrier,
    ∃ x : transition.retainedCoreOpens, ConnectedComponents.mk (oldOutput x) = c

namespace RetainedCoreEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

def toMetricCutCapEvent (E : RetainedCoreEvent P Q a s) : MetricCutCapEvent P Q a s :=
  letI : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
    E.transition.coreCharts
  letI : IsManifold (𝓡∂ 3) ∞ E.transition.trace.tubes.core := E.transition.coreSmooth
  letI : CompactSpace E.transition.trace.tubes.core := E.transition.core_compact
  { discarded := E.discarded
    capped := E.capped
    transition := E.transition
    incoming := E.incoming
    terminal := E.terminal
    outputMetric := E.outputMetric
    old := E.transition.trace.retainedCore
    old_compact := (CutCapTopology.isClopen_retainedCore E.transition.trace).isClosed.isCompact
    old_retained := subset_rfl
    oldCharts := E.transition.coreOpensCharts E.transition.retainedCoreOpens
    oldSmooth := isManifold_opens E.transition.retainedCoreOpens
    old_induced := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_restrictOpen
      (𝓡∂ 3) ThreeModel _ E.transition.core_induced E.transition.retainedCoreOpens
    oldTerminal := E.oldTerminal
    oldTerminal_eq := E.oldTerminal_eq
    oldOutput := E.oldOutput
    oldOutput_eq := E.oldOutput_eq
    old_metric_eq := E.old_metric_eq
    old_contains_outside := fun _ hx _ => hx
    every_child_meets_old := E.every_child_meets_old }

theorem coreCompatibility (E : RetainedCoreEvent P Q a s) :
    E.toMetricCutCapEvent.coreCompatibility :=
  E.transition.isOpenCoreSubmanifold_retainedCore

theorem coreInclusion_isSmoothEmbedding (E : RetainedCoreEvent P Q a s) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.toMetricCutCapEvent.old :=
      E.toMetricCutCapEvent.oldCharts
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      (fun x : E.toMetricCutCapEvent.old =>
        E.transition.trace.capping.coreInclusion x.1) :=
  E.toMetricCutCapEvent.coreInclusion_isSmoothEmbedding_of_coreCompatibility
    E.coreCompatibility

end RetainedCoreEvent

structure RetainedCoreHistory where
  horizon : ℝ
  horizon_nonneg : 0 ≤ horizon
  eventCount : ℕ
  time : Fin (eventCount + 1) → ℝ
  time_strictMono : StrictMono time
  time_zero : time 0 = 0
  time_le_horizon : time (Fin.last eventCount) ≤ horizon
  stage : Fin (eventCount + 1) → OrientedThreeStage.{u}
  initialMetric : (i : Fin (eventCount + 1)) → (stage i).Metric
  coreEvent : (i : Fin eventCount) →
    RetainedCoreEvent (stage i.castSucc) (stage i.succ) (time i.castSucc) (time i.succ)
  event_initial : ∀ i : Fin eventCount,
    (coreEvent i).toMetricCutCapEvent.incoming.flow.base.metric (time i.castSucc) =
      initialMetric i.castSucc
  event_output : ∀ i : Fin eventCount,
    (coreEvent i).toMetricCutCapEvent.outputMetric = initialMetric i.succ
  finalSlab : time (Fin.last eventCount) < horizon →
    (stage (Fin.last eventCount)).ClosedSlab (time (Fin.last eventCount)) horizon
  final_initial : ∀ h : time (Fin.last eventCount) < horizon,
    (finalSlab h).flow.base.metric (time (Fin.last eventCount)) =
      initialMetric (Fin.last eventCount)

namespace RetainedCoreHistory

abbrev toHistory (H : RetainedCoreHistory.{u}) : ObservedHistory.{u} where
  horizon := H.horizon
  horizon_nonneg := H.horizon_nonneg
  eventCount := H.eventCount
  time := H.time
  time_strictMono := H.time_strictMono
  time_zero := H.time_zero
  time_le_horizon := H.time_le_horizon
  stage := H.stage
  initialMetric := H.initialMetric
  event := fun i => (H.coreEvent i).toMetricCutCapEvent
  event_initial := H.event_initial
  event_output := H.event_output
  finalSlab := H.finalSlab
  final_initial := H.final_initial

@[simp] theorem toHistory_eventCount (H : RetainedCoreHistory.{u}) :
    H.toHistory.eventCount = H.eventCount := rfl

@[simp] theorem toHistory_event (H : RetainedCoreHistory.{u}) (i : Fin H.eventCount) :
    H.toHistory.event i = (H.coreEvent i).toMetricCutCapEvent := rfl

end RetainedCoreHistory

structure RetainedCoreObservationTower (P : OrientedThreeStage.{u}) (g : P.Metric) where
  history : ℕ → RetainedCoreHistory.{u}
  horizon_eq : ∀ n : ℕ, (history n).horizon = (n : ℝ)
  initial : ∀ n : ℕ, InitialIdentification P g (history n).toHistory
  successor : ∀ n : ℕ, ObservedHistory.SamePresentation
    (((history (n + 1)).toHistory).restrict
      ⟨(n : ℝ), Nat.cast_nonneg n, by
        simp only [horizon_eq]
        exact_mod_cast Nat.le_succ n⟩)
      ((history n).toHistory)
  initial_successor : ∀ n : ℕ,
    HEq (((initial (n + 1)).restrict
      ⟨(n : ℝ), Nat.cast_nonneg n, by
        simp only [horizon_eq]
        exact_mod_cast Nat.le_succ n⟩)).map
      (initial n).map

namespace RetainedCoreObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)

def toObservationTower : ObservationTower P g where
  history := fun n => (T.history n).toHistory
  horizon_eq := T.horizon_eq
  initial := T.initial
  successor := T.successor
  initial_successor := T.initial_successor

end RetainedCoreObservationTower

namespace ObservedHistory

theorem coreCompatibility_restrict {K : ObservedHistory.{u}} {t : Icc (0 : ℝ) K.horizon}
    (i : Fin (K.restrict t).eventCount)
    (h : ∀ j : Fin K.eventCount, (K.event j).coreCompatibility) :
    ((K.restrict t).event i).coreCompatibility := by
  rw [eq_of_heq (ObservedHistory.restrict_event K t i)]
  exact h _

end ObservedHistory

namespace RetainedCoreObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)

theorem hasCoreCompatibleEvents_toObservationTower :
    hasCoreCompatibleEvents T.toObservationTower := by
  intro b hb i
  simp only [ObservationTower.observe, ObservationTower.atIndex,
    RetainedCoreObservationTower.toObservationTower]
  refine ObservedHistory.coreCompatibility_restrict i ?_
  intro j
  exact RetainedCoreEvent.coreCompatibility ((T.history (Nat.ceil b)).coreEvent j)

end RetainedCoreObservationTower

namespace ObservedHistory

private theorem IsPrefixOf.restrict_prefix {H K : ObservedHistory.{u}}
    (h : H.IsPrefixOf K) {t : Icc (0 : ℝ) K.horizon} (ht : H.horizon ≤ t.1) :
    H.IsPrefixOf (K.restrict t) := by
  refine ⟨ht, ?_⟩
  have h1 := ObservedHistory.restrict_restrict K t ⟨H.horizon, H.horizon_nonneg, ht⟩
  have h2 := h.presentation
  have hs : (⟨H.horizon, H.horizon_nonneg, ht.trans t.2.2⟩ : Icc (0 : ℝ) K.horizon) =
      ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩ := Subtype.ext rfl
  rw [← hs] at h2
  exact h1.trans h2

end ObservedHistory

namespace RetainedCoreHistory

abbrev atZero (P : OrientedThreeStage.{u}) (g : P.Metric) : RetainedCoreHistory.{u} where
  horizon := 0
  horizon_nonneg := le_rfl
  eventCount := 0
  time := fun _ => 0
  time_strictMono := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  time_zero := rfl
  time_le_horizon := le_rfl
  stage := fun _ => P
  initialMetric := fun _ => g
  coreEvent i := Fin.elim0 i
  event_initial i := Fin.elim0 i
  event_output i := Fin.elim0 i
  finalSlab := fun h => False.elim ((lt_irrefl (0 : ℝ)) h)
  final_initial := fun h => False.elim ((lt_irrefl (0 : ℝ)) h)

def emptyExtension (H : RetainedCoreHistory.{u})
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : RetainedCoreHistory.{u} where
  horizon := B
  horizon_nonneg := H.horizon_nonneg.trans hB
  eventCount := H.eventCount
  time := H.time
  time_strictMono := H.time_strictMono
  time_zero := H.time_zero
  time_le_horizon := H.time_le_horizon.trans hB
  stage := H.stage
  initialMetric := H.initialMetric
  coreEvent := H.coreEvent
  event_initial := H.event_initial
  event_output := H.event_output
  finalSlab := fun h => (H.stage (Fin.last H.eventCount)).emptyClosedSlab
    (H.initialMetric (Fin.last H.eventCount)) h
  final_initial := fun _ => rfl

@[simp] theorem emptyExtension_horizon (H : RetainedCoreHistory.{u})
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : (H.emptyExtension B hB).horizon = B := rfl

theorem toHistory_emptyExtension (H : RetainedCoreHistory.{u})
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) :
    (H.emptyExtension B hB).toHistory = (H.toHistory).emptyExtension B hB := rfl

end RetainedCoreHistory

private def initialIdentificationAtZero (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) : InitialIdentification P g (RetainedCoreHistory.atZero P g).toHistory where
  map := Diffeomorph.refl ThreeModel
    ((RetainedCoreHistory.atZero P g).toHistory.stage 0).Carrier ∞
  positive := ⟨(Diffeomorph.refl ThreeModel
      ((RetainedCoreHistory.atZero P g).toHistory.stage 0).Carrier ∞).contMDiff_toFun,
    fun x => isEmptyElim x⟩
  metric_eq := fun x => isEmptyElim x

namespace RetainedCoreObservationTower

def empty (P : OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier] (g : P.Metric) :
    RetainedCoreObservationTower P g :=
  letI : IsEmpty ((RetainedCoreHistory.atZero P g).stage
      (Fin.last (RetainedCoreHistory.atZero P g).eventCount)).Carrier := hP
  letI : IsEmpty ((RetainedCoreHistory.atZero P g).toHistory.stage
      (Fin.last (RetainedCoreHistory.atZero P g).toHistory.eventCount)).Carrier := hP
  { history := fun n => (RetainedCoreHistory.atZero P g).emptyExtension n (Nat.cast_nonneg n)
    horizon_eq := fun n => rfl
    initial := fun n => (initialIdentificationAtZero P g).emptyExtension n (Nat.cast_nonneg n)
    successor := fun n => by
      refine (ObservedHistory.emptyExtension_unique ((RetainedCoreHistory.atZero P g).toHistory) n
        (Nat.cast_nonneg n) _ ?_ ?_).symm
      · refine ObservedHistory.IsPrefixOf.restrict_prefix ?_ ?_
        · rw [RetainedCoreHistory.toHistory_emptyExtension]
          exact ObservedHistory.isPrefixOf_emptyExtension _ _ (Nat.cast_nonneg (n + 1))
        · exact Nat.cast_nonneg n
      · simp only [ObservedHistory.restrict_horizon]
    initial_successor := fun n => HEq.rfl }

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

@[simp] theorem empty_eventCount (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) (n : ℕ) : ((empty P g).history n).eventCount = 0 := rfl

private theorem restrict_eventCount_eq_zero {H : ObservedHistory.{u}}
    (t : Icc (0 : ℝ) H.horizon) (hc : H.eventCount = 0) : (H.restrict t).eventCount = 0 := by
  rw [ObservedHistory.restrict_eventCount]
  have hlt := (H.activeStage t).isLt
  omega

theorem empty_observe_eventCount (P : OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) (b : ℝ) (hb : 0 ≤ b) :
    ((empty P g).toObservationTower.observe b hb).eventCount = 0 :=
  restrict_eventCount_eq_zero (H := (empty P g).toObservationTower.history (Nat.ceil b)) _
    (by
      rw [RetainedCoreObservationTower.toObservationTower, RetainedCoreHistory.toHistory_eventCount]
      exact RetainedCoreObservationTower.empty_eventCount P g (Nat.ceil b))

theorem towerExtinct_empty (P : OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) :
    towerExtinct (empty P g).toObservationTower :=
  ⟨0, le_rfl, ⟨fun x => hP.false x⟩⟩

theorem exists_coreCompatible_extinct_tower_of_isEmpty (P : OrientedThreeStage.{u})
    [IsEmpty P.Carrier] (g : P.Metric) :
    ∃ T : RetainedCoreObservationTower P g,
      (∀ (b : ℝ) (hb : 0 ≤ b)
        (i : Fin (T.toObservationTower.observe b hb).eventCount),
        Nonempty
          (SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition)) ∧
      hasCoreCompatibleEvents T.toObservationTower ∧
      (∀ (b : ℝ) (hb : 0 ≤ b)
        (i : Fin (T.toObservationTower.observe b hb).eventCount),
        ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
          DifferentialGeometry.Topology.isPoincareStandard
            (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
              |>.component q).Carrier) ∧
      towerExtinct T.toObservationTower := by
  refine ⟨empty P g, ?_, (empty P g).hasCoreCompatibleEvents_toObservationTower, ?_,
    towerExtinct_empty P g⟩
  · intro b hb i
    exact Fin.elim0 (Fin.cast (empty_observe_eventCount P g b hb) i)
  · intro b hb i
    exact Fin.elim0 (Fin.cast (empty_observe_eventCount P g b hb) i)

end RetainedCoreObservationTower

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem hasCoreCompatibleObservationTower_of_retainedCoreTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      Nonempty (SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
            |>.component q).Carrier)
    (hextinct : towerExtinct T.toObservationTower) :
    hasCoreCompatibleObservationTower M g :=
  ⟨T.toObservationTower, hc, T.hasCoreCompatibleEvents_toObservationTower, hctrl, hextinct⟩

theorem hasExtinctObservationTower_of_retainedCoreTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      Nonempty (SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
            |>.component q).Carrier)
    (hextinct : towerExtinct T.toObservationTower) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_coreCompatible M g
    (hasCoreCompatibleObservationTower_of_retainedCoreTower M g T hc hctrl hextinct)

theorem exists_poincare_controlled_extinction_of_retainedCoreTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      Nonempty (SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
            |>.component q).Carrier)
    (hextinct : towerExtinct T.toObservationTower) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_coreCompatible M g
    (hasCoreCompatibleObservationTower_of_retainedCoreTower M g T hc hctrl hextinct)

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreTower.lean ======
