-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/MaximalSlab.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryContinuation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FiniteHorizonContinuation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricExistence
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryEventVolumeBound
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TowerBookkeeping

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/MaximalSlab.lean ======
section


noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ℝ}

private theorem smoothUpTo_flowTo (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T) :
    P.MetricSmoothUpTo F.S.family.metric (Ico 0 T) := by
  have hj := metricCLMSection_jointContMDiffOn_of_chartGram_on
    F.S.family.metric (Ico 0 T) F.joint
  intro p t ht
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hb : 0 < b := ht.1.trans_lt htb
  obtain ⟨U, hU, hpU, hUbase, V, hV, htV, A, hA, hEq⟩ :=
    MetricSmoothUpTo.of_contMDiffOn_Ico P F.S.family.metric hb hbT hj p t ⟨ht.1, htb.le⟩
  refine ⟨U, hU, hpU, hUbase, V ∩ Iio b, hV.inter isOpen_Iio,
    ⟨htV, htb⟩, A, ?_, ?_⟩
  · intro i j
    exact (hA i j).mono (Set.prod_mono inter_subset_left subset_rfl)
  · intro s hs x hx i j
    exact hEq s ⟨hs.1.1, hs.2.1, hs.1.2.le⟩ x hx i j

def incomingSlabOfFlowTo (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T) :
    P.IncomingSlab 0 T where
  lt := F.time_pos
  flow := F.S
  equation := F.isSolution
  smoothUpTo := smoothUpTo_flowTo F

theorem incomingSlabOfFlowTo_metric (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T)
    (t : ℝ) : (incomingSlabOfFlowTo F).flow.base.metric t = F.S.base.metric t := rfl

theorem incomingSlabOfFlowTo_initial (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T) :
    (incomingSlabOfFlowTo F).flow.base.metric 0 = g := F.start

theorem IncomingSlab.singularEndpoint_of_maximal {a s : ℝ}
    (G : P.IncomingSlab a s) (hmax : IsMaximalAtEndpoint G.lt G.flow) :
    G.SingularEndpoint := by
  intro L hL d hd
  obtain ⟨b, hdb, hbs⟩ := exists_between hd.2
  have hab : a < b := hd.1.trans_lt hdb
  obtain ⟨K, hK, hbound⟩ := (G.closedPrefix b hab hbs).curvature_bound P
  have hunbounded := rmUnbounded_of_maximal (I := ThreeModel) (by simp)
    G.equation hmax (rm04Realizes_metric G.flow)
  obtain ⟨t, x, hat, hts, hN⟩ := hunbounded (max (L ^ 2) (K ^ 2))
  have hN0 : 0 ≤ curvatureNormSq G.flow G.flow.base.rm04 t x :=
    (sq_nonneg L).trans ((le_max_left _ _).trans hN.le)
  have hroot : Real.sqrt (curvatureNormSq G.flow G.flow.base.rm04 t x) ^ 2 =
      curvatureNormSq G.flow G.flow.base.rm04 t x := Real.sq_sqrt hN0
  have hlate : b < t := by
    by_contra ht
    have hB := hbound t ⟨hat, le_of_not_gt ht⟩ x
    change Real.sqrt (curvatureNormSq G.flow G.flow.base.rm04 t x) ≤ K at hB
    have hNK := (le_max_right (L ^ 2) (K ^ 2)).trans_lt hN
    nlinarith [Real.sqrt_nonneg (curvatureNormSq G.flow G.flow.base.rm04 t x)]
  refine ⟨t, ⟨hdb.trans hlate, hts⟩, x, ?_⟩
  change L < Real.sqrt (curvatureNormSq G.flow G.flow.base.rm04 t x)
  have hNL := (le_max_left (L ^ 2) (K ^ 2)).trans_lt hN
  nlinarith [Real.sqrt_nonneg (curvatureNormSq G.flow G.flow.base.rm04 t x)]

theorem exists_closedSlab_or_maximal_incomingSlab
    (P : OrientedThreeStage.{u}) (g : P.Metric) {B : ℝ} (hB : 0 < B) :
    (∃ G : P.ClosedSlab 0 B, G.flow.base.metric 0 = g) ∨
      ∃ (s : ℝ) (G : P.IncomingSlab 0 s), s ≤ B ∧
        G.flow.base.metric 0 = g ∧ IsMaximalAtEndpoint G.lt G.flow := by
  rcases exists_flowTo_beyond_or_maximal_before g B with ⟨T, hBT, F⟩ | ⟨s, F, hsB, hmax⟩
  · let Q := F.some
    have hj := metricCLMSection_jointContMDiffOn_of_chartGram_on
      Q.S.family.metric (Ico 0 T) Q.joint
    exact Or.inl ⟨ClosedSlab.ofClosedOpen P Q.time_pos Q.S Q.isSolution hj hB hBT, Q.start⟩
  · exact Or.inr ⟨s, incomingSlabOfFlowTo F, hsB, F.start, hmax⟩

theorem exists_closedSlab_or_singular_incomingSlab
    (P : OrientedThreeStage.{u}) (g : P.Metric) {B : ℝ} (hB : 0 < B) :
    (∃ G : P.ClosedSlab 0 B, G.flow.base.metric 0 = g) ∨
      ∃ (s : ℝ) (G : P.IncomingSlab 0 s), s ≤ B ∧
        G.flow.base.metric 0 = g ∧ G.SingularEndpoint := by
  rcases exists_closedSlab_or_maximal_incomingSlab P g hB with h | ⟨s, G, hs, hinit, hmax⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, G, hs, hinit, G.singularEndpoint_of_maximal hmax⟩

end OrientedThreeStage

theorem OrientedThreeStage.exists_closedSlab_or_singular_incomingSlab_from_time
    (P : OrientedThreeStage.{u}) (g : P.Metric) {a B : ℝ} (haB : a < B) :
    (∃ G : P.ClosedSlab a B, G.flow.base.metric a = g) ∨
      ∃ (s : ℝ) (G : P.IncomingSlab a s), s ≤ B ∧
        G.flow.base.metric a = g ∧ G.SingularEndpoint := by
  obtain h | ⟨s, G, hs, hinit, hsing⟩ :=
    P.exists_closedSlab_or_singular_incomingSlab g (sub_pos.mpr haB)
  · obtain ⟨G, hinit⟩ := h
    have hout : ∃ H : P.ClosedSlab (0 + a) ((B - a) + a),
        H.flow.base.metric a = g := by
      refine ⟨G.timeTranslate a, ?_⟩
      rw [OrientedThreeStage.ClosedSlab.timeTranslate_metric, sub_self]
      exact hinit
    rw [zero_add, sub_add_cancel] at hout
    exact Or.inl hout
  · have hout : ∃ H : P.IncomingSlab (0 + a) (s + a),
        H.flow.base.metric a = g ∧ H.SingularEndpoint := by
      refine ⟨G.timeTranslate a, ?_, (G.timeTranslate_singularEndpoint_iff a).mpr hsing⟩
      rw [OrientedThreeStage.IncomingSlab.timeTranslate_metric, sub_self]
      exact hinit
    rw [zero_add] at hout
    obtain ⟨H, hinit', hsing'⟩ := hout
    exact Or.inr ⟨s + a, H, by linarith, hinit', hsing'⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/MaximalSlab.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryContinuation.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.exists_extension_or_singular_incomingSlab
    (H : RetainedCoreHistory.{u})
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {B : ℝ} (hB : H.horizon < B) :
    (∃ K : RetainedCoreHistory.{u}, K.horizon = B ∧
      H.toHistory.IsPrefixOf K.toHistory ∧ K.eventCount = H.eventCount) ∨
      ∃ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s),
        s ≤ B ∧ G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) ∧ G.SingularEndpoint := by
  have hab : H.time (Fin.last H.eventCount) < B := htime.trans_lt hB
  obtain ⟨G, hinit⟩ | ⟨s, G, hs, hinit, hsing⟩ :=
    (H.stage (Fin.last H.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
      (H.initialMetric (Fin.last H.eventCount)) hab
  · let K := H.extendHorizon B hB.le G hinit
    have hcompat := H.extendHorizonCompatible_of_time_eq_horizon B G hinit htime
    exact Or.inl ⟨K, rfl, H.extendHorizon_isPrefixOf B hB.le G hinit hcompat, rfl⟩
  · exact Or.inr ⟨s, G, hs, hinit, hsing⟩

theorem RetainedCoreHistory.exists_extension_or_oneStepIncoming
    (H : RetainedCoreHistory.{u})
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    (parameters : CutoffParameters) {B : ℝ} (hB : H.horizon < B) :
    (∃ K : RetainedCoreHistory.{u}, K.horizon = B ∧
      H.toHistory.IsPrefixOf K.toHistory ∧ K.eventCount = H.eventCount) ∨
      ∃ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s)
        (L : G.TerminalLimitMetric) (D : OneStepIncoming.{u}),
        H.horizon < s ∧ s ≤ B ∧
        G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) ∧
        D.stage = H.stage (Fin.last H.eventCount) ∧
        D.startTime = H.time (Fin.last H.eventCount) ∧ D.endTime = s ∧
        HEq D.slab G ∧ HEq D.terminal L ∧ D.parameters = parameters ∧
        HEq (D.slab.flow.base.metric D.startTime) (H.initialMetric (Fin.last H.eventCount)) := by
  rcases H.exists_extension_or_singular_incomingSlab htime hB with h | ⟨s, G, hs, hinit, hsing⟩
  · exact Or.inl h
  · obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
    let D : OneStepIncoming.{u} := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := htime.symm ▸ H.horizon_nonneg
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := parameters }
    exact Or.inr ⟨s, G, L, D, htime ▸ G.lt, hs, hinit, rfl, rfl, rfl,
      HEq.rfl, HEq.rfl, rfl, heq_of_eq hinit⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryContinuation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FiniteHorizonContinuation.lean ======
section


noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

private theorem prefix_initial_stage {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K) :
    K.stage 0 = H.stage 0 := by
  have hh := h.presentation.stage_eq 0
  simpa only [Fin.cast_zero, ObservedHistory.restrict_stage_zero] using hh

private theorem prefix_initial_metric {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K) :
    HEq (K.initialMetric 0) (H.initialMetric 0) := by
  have hh := h.presentation.initialMetric_heq 0
  simpa only [Fin.cast_zero, ObservedHistory.restrict_initialMetric_zero, ObservedHistory.restrict_stage_zero] using hh

private theorem prefix_initial_budget {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K)
    (v C B : ℝ) :
    (Nat.card (ConnectedComponents (K.stage 0).Carrier) : ℝ) +
        2 * (Real.exp (C * B) *
          (riemannianVolumeMeasure ThreeModel (K.stage 0).Carrier
            (K.initialMetric 0) univ).toReal / v) =
      Nat.card (ConnectedComponents (H.stage 0).Carrier) +
        2 * (Real.exp (C * B) *
          (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
            (H.initialMetric 0) univ).toReal / v) := by
  let f := fun q : Sigma fun P : OrientedThreeStage.{u} => P.Metric =>
    (Nat.card (ConnectedComponents q.1.Carrier) : ℝ) +
      2 * (Real.exp (C * B) *
        (riemannianVolumeMeasure ThreeModel q.1.Carrier q.2 univ).toReal / v)
  have hpair : (⟨K.stage 0, K.initialMetric 0⟩ : Sigma fun P : OrientedThreeStage.{u} => P.Metric) =
      ⟨H.stage 0, H.initialMetric 0⟩ :=
    Sigma.ext (prefix_initial_stage h) (prefix_initial_metric h)
  change f ⟨K.stage 0, K.initialMetric 0⟩ = f ⟨H.stage 0, H.initialMetric 0⟩
  exact congrArg f hpair


theorem RetainedCoreHistory.exists_closedSlab_extension_to_horizon_of_volume_debit
    (H : RetainedCoreHistory.{u})
    (S : Set (RetainedCoreHistory.{u})) (hH : H ∈ S)
    {B C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hprefix : ∀ K ∈ S, H.toHistory.IsPrefixOf K.toHistory)
    (hhorizon : ∀ K ∈ S, K.horizon ≤ B)
    (hend : ∀ K ∈ S, K.time (Fin.last K.eventCount) = K.horizon)
    (hscalar : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∀ t ∈ Ico (K.time i.castSucc) (K.time i.succ),
      ∀ x : (K.stage i.castSucc).Carrier,
        -C ≤ metricScalarAt ((K.coreEvent i).incoming.flow.base.metric t) x)
    (hdebit : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (K.stage i.succ).Carrier
          (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
          (K.coreEvent i).terminal.metric F)
    (hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
      s ≤ B →
      G.flow.base.metric (K.time (Fin.last K.eventCount)) =
        K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
      ∃ (Q : OrientedThreeStage.{u})
        (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
          (K.time (Fin.last K.eventCount)) s)
        (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
          (K.time (Fin.last K.eventCount)) = K.initialMetric (Fin.last K.eventCount)),
        E.incoming = G ∧ K.appendEvent E.incoming.lt E hinit ∈ S) :
    ∃ J ∈ S, J.horizon = B ∨
      ∃ (hB : J.horizon ≤ B)
        (G : (J.stage (Fin.last J.eventCount)).ClosedSlab
          (J.time (Fin.last J.eventCount)) B)
        (hG : G.flow.base.metric (J.time (Fin.last J.eventCount)) =
          J.initialMetric (Fin.last J.eventCount)),
        H.toHistory.IsPrefixOf (J.extendHorizon B hB G hG).toHistory := by
  classical
  let budget : ℝ := Nat.card (ConnectedComponents (H.stage 0).Carrier) +
    2 * (Real.exp (C * B) *
      (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
        (H.initialMetric 0) univ).toReal / v)
  have hbound : ∀ K ∈ S, (K.eventCount : ℝ) ≤ budget := by
    intro K hK
    have h := K.toHistory.eventCount_le_card_initial_add_volume_bound hv hC
      (hhorizon K hK) (hscalar K hK) (hdebit K hK)
    rw [prefix_initial_budget (hprefix K hK) v C B] at h
    exact h
  have hfinite : (RetainedCoreHistory.eventCount '' S).Finite := by
    apply (Set.finite_Iic ⌈budget⌉₊).subset
    rintro n ⟨K, hK, rfl⟩
    exact_mod_cast (hbound K hK).trans (Nat.le_ceil budget)
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image
    (RetainedCoreHistory.eventCount '' S) id hfinite ⟨H.eventCount, H, hH, rfl⟩
  obtain ⟨K, hK, rfl⟩ := hn
  have hmaxK : ∀ L ∈ S, L.eventCount ≤ K.eventCount :=
    fun L hL => hmax _ ⟨L, hL, rfl⟩
  rcases eq_or_lt_of_le (hhorizon K hK) with heq | hlt
  · exact ⟨K, hK, Or.inl heq⟩
  obtain ⟨G, hinit⟩ | ⟨s, G, hs, hinit, hsing⟩ :=
    (K.stage (Fin.last K.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
      (K.initialMetric (Fin.last K.eventCount)) ((hend K hK).trans_lt hlt)
  · refine ⟨K, hK, Or.inr ⟨hlt.le, G, hinit, ?_⟩⟩
    exact (hprefix K hK).trans (K.extendHorizon_isPrefixOf_of_time_eq_horizon
      B hlt.le G hinit (hend K hK))
  · obtain ⟨Q, E, hE, _, hmem⟩ := hproduce K hK hlt s G hs hinit hsing
    have hcount := hmaxK (K.appendEvent E.incoming.lt E hE) hmem
    change K.eventCount + 1 ≤ K.eventCount at hcount
    omega

theorem RetainedCoreHistory.exists_extension_to_horizon_of_volume_debit
    {P : OrientedThreeStage.{u}} {g : P.Metric} (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (S : Set (RetainedCoreHistory.{u})) (hH : H ∈ S)
    {B C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hprefix : ∀ K ∈ S, H.toHistory.IsPrefixOf K.toHistory)
    (hhorizon : ∀ K ∈ S, K.horizon ≤ B)
    (hend : ∀ K ∈ S, K.time (Fin.last K.eventCount) = K.horizon)
    (hscalar : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∀ t ∈ Ico (K.time i.castSucc) (K.time i.succ),
      ∀ x : (K.stage i.castSucc).Carrier,
        -C ≤ metricScalarAt ((K.coreEvent i).incoming.flow.base.metric t) x)
    (hdebit : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (K.stage i.succ).Carrier
          (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
          (K.coreEvent i).terminal.metric F)
    (hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
      s ≤ B →
      G.flow.base.metric (K.time (Fin.last K.eventCount)) =
        K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
      ∃ (Q : OrientedThreeStage.{u})
        (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
          (K.time (Fin.last K.eventCount)) s)
        (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
          (K.time (Fin.last K.eventCount)) = K.initialMetric (Fin.last K.eventCount)),
        E.incoming = G ∧ K.appendEvent E.incoming.lt E hinit ∈ S) :
    ∃ (K : RetainedCoreHistory.{u}) (A' : InitialIdentification P g K.toHistory),
      K.horizon = B ∧ A.IsPrefixOf A' ∧
      ∃ J ∈ S, J.toHistory.IsPrefixOf K.toHistory ∧ K.eventCount = J.eventCount := by
  classical
  obtain ⟨J, hJ, hJB | ⟨hB, G, hG, hp⟩⟩ :=
    H.exists_closedSlab_extension_to_horizon_of_volume_debit S hH hC hv hprefix hhorizon
      hend hscalar hdebit hproduce
  · let A' := A.ofStageZero (prefix_initial_stage (hprefix J hJ))
      (prefix_initial_metric (hprefix J hJ))
    refine ⟨J, A', hJB, ⟨hprefix J hJ, ?_⟩,
      J, hJ, ObservedHistory.IsPrefixOf.refl _, rfl⟩
    exact (A.map_of_stageZero_heq _ _).symm
  · let K := J.extendHorizon B hB G hG
    let A' := A.ofStageZero (prefix_initial_stage hp) (prefix_initial_metric hp)
    exact ⟨K, A', rfl, ⟨hp, (A.map_of_stageZero_heq _ _).symm⟩,
      J, hJ, J.extendHorizon_isPrefixOf_of_time_eq_horizon B hB G hG (hend J hJ), rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FiniteHorizonContinuation.lean ======
