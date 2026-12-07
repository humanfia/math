-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryPresentation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryIdentities.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryCompatibility.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryPresentation.lean ======
section


noncomputable section
open Set
open scoped Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

structure SamePresentation
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : MetricCutCapEvent P Q a s) (F : MetricCutCapEvent P' Q' a' s') : Prop where
  incomingStage_eq : P = P'
  outgoingStage_eq : Q = Q'
  leftTime_eq : a = a'
  eventTime_eq : s = s'
  discarded_eq : E.discarded = F.discarded
  capped_eq : E.capped = F.capped
  transition_heq : HEq E.transition F.transition
  incomingMetric_heq : ∀ t ∈ Ico a s,
    HEq (E.incoming.flow.base.metric t) (F.incoming.flow.base.metric t)
  terminalRegion_heq : HEq E.incoming.terminalRegularOpen F.incoming.terminalRegularOpen
  terminalMetric_heq : HEq E.terminal.metric F.terminal.metric
  outputMetric_heq : HEq E.outputMetric F.outputMetric
  old_heq : HEq E.old F.old
  oldCharts_heq : HEq E.oldCharts F.oldCharts
  oldTerminal_heq : HEq E.oldTerminal F.oldTerminal
  oldOutput_heq : HEq E.oldOutput F.oldOutput

@[refl] theorem SamePresentation.refl
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    E.SamePresentation E where
  incomingStage_eq := rfl
  outgoingStage_eq := rfl
  leftTime_eq := rfl
  eventTime_eq := rfl
  discarded_eq := rfl
  capped_eq := rfl
  transition_heq := HEq.rfl
  incomingMetric_heq _ _ := HEq.rfl
  terminalRegion_heq := HEq.rfl
  terminalMetric_heq := HEq.rfl
  outputMetric_heq := HEq.rfl
  old_heq := HEq.rfl
  oldCharts_heq := HEq.rfl
  oldTerminal_heq := HEq.rfl
  oldOutput_heq := HEq.rfl

@[symm] theorem SamePresentation.symm
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : MetricCutCapEvent P Q a s} {F : MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F) : F.SamePresentation E where
  incomingStage_eq := R.incomingStage_eq.symm
  outgoingStage_eq := R.outgoingStage_eq.symm
  leftTime_eq := R.leftTime_eq.symm
  eventTime_eq := R.eventTime_eq.symm
  discarded_eq := R.discarded_eq.symm
  capped_eq := R.capped_eq.symm
  transition_heq := R.transition_heq.symm
  incomingMetric_heq t ht := (R.incomingMetric_heq t
    (by simpa only [R.leftTime_eq, R.eventTime_eq] using ht)).symm
  terminalRegion_heq := R.terminalRegion_heq.symm
  terminalMetric_heq := R.terminalMetric_heq.symm
  outputMetric_heq := R.outputMetric_heq.symm
  old_heq := R.old_heq.symm
  oldCharts_heq := R.oldCharts_heq.symm
  oldTerminal_heq := R.oldTerminal_heq.symm
  oldOutput_heq := R.oldOutput_heq.symm

@[trans] theorem SamePresentation.trans
    {P Q P' Q' P'' Q'' : OrientedThreeStage.{u}} {a s a' s' a'' s'' : ℝ}
    {E : MetricCutCapEvent P Q a s} {F : MetricCutCapEvent P' Q' a' s'}
    {G : MetricCutCapEvent P'' Q'' a'' s''}
    (R : E.SamePresentation F) (S : F.SamePresentation G) : E.SamePresentation G where
  incomingStage_eq := R.incomingStage_eq.trans S.incomingStage_eq
  outgoingStage_eq := R.outgoingStage_eq.trans S.outgoingStage_eq
  leftTime_eq := R.leftTime_eq.trans S.leftTime_eq
  eventTime_eq := R.eventTime_eq.trans S.eventTime_eq
  discarded_eq := R.discarded_eq.trans S.discarded_eq
  capped_eq := R.capped_eq.trans S.capped_eq
  transition_heq := R.transition_heq.trans S.transition_heq
  incomingMetric_heq t ht := (R.incomingMetric_heq t ht).trans
    (S.incomingMetric_heq t (by simpa only [← R.leftTime_eq, ← R.eventTime_eq] using ht))
  terminalRegion_heq := R.terminalRegion_heq.trans S.terminalRegion_heq
  terminalMetric_heq := R.terminalMetric_heq.trans S.terminalMetric_heq
  outputMetric_heq := R.outputMetric_heq.trans S.outputMetric_heq
  old_heq := R.old_heq.trans S.old_heq
  oldCharts_heq := R.oldCharts_heq.trans S.oldCharts_heq
  oldTerminal_heq := R.oldTerminal_heq.trans S.oldTerminal_heq
  oldOutput_heq := R.oldOutput_heq.trans S.oldOutput_heq

end MetricCutCapEvent

namespace ObservedHistory

structure SamePresentation (H K : ObservedHistory.{u}) : Prop where
  horizon_eq : H.horizon = K.horizon
  count_eq : H.eventCount = K.eventCount
  time_eq : ∀ j : Fin (H.eventCount + 1),
    H.time j = K.time (Fin.cast (congrArg (· + 1) count_eq) j)
  stage_eq : ∀ j : Fin (H.eventCount + 1),
    H.stage j = K.stage (Fin.cast (congrArg (· + 1) count_eq) j)
  initialMetric_heq : ∀ j : Fin (H.eventCount + 1),
    HEq (H.initialMetric j) (K.initialMetric (Fin.cast (congrArg (· + 1) count_eq) j))
  event_eq : ∀ i : Fin H.eventCount,
    (H.event i).SamePresentation (K.event (Fin.cast count_eq i))
  metric_heq : ∀ j : Fin (H.eventCount + 1), ∀ t ∈ H.stageDomain j,
    HEq (H.stageMetric j t) (K.stageMetric (Fin.cast (congrArg (· + 1) count_eq) j) t)

@[refl] theorem SamePresentation.refl (H : ObservedHistory.{u}) : H.SamePresentation H where
  horizon_eq := rfl
  count_eq := rfl
  time_eq _ := rfl
  stage_eq _ := rfl
  initialMetric_heq _ := HEq.rfl
  event_eq i := MetricCutCapEvent.SamePresentation.refl (H.event i)
  metric_heq _ _ _ := HEq.rfl


theorem SamePresentation.stageDomain_eq {H K : ObservedHistory.{u}}
    (R : H.SamePresentation K) (j : Fin (H.eventCount + 1)) :
    H.stageDomain j = K.stageDomain (Fin.cast (congrArg (· + 1) R.count_eq) j) := by
  cases j using Fin.lastCases with
  | last =>
    have hj : Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last H.eventCount) =
        Fin.last K.eventCount := Fin.ext R.count_eq
    have ht := R.time_eq (Fin.last H.eventCount)
    rw [hj] at ht ⊢
    simp only [stageDomain, Fin.lastCases_last]
    exact congrArg₂ Icc ht R.horizon_eq
  | cast i =>
    have hj : Fin.cast (congrArg (· + 1) R.count_eq) i.castSucc =
        (Fin.cast R.count_eq i).castSucc := Fin.ext rfl
    have hs : Fin.cast (congrArg (· + 1) R.count_eq) i.succ =
        (Fin.cast R.count_eq i).succ := Fin.ext rfl
    have ht := R.time_eq i.castSucc
    have hu := R.time_eq i.succ
    rw [hj] at ht ⊢
    rw [hs] at hu
    simp only [stageDomain, Fin.lastCases_castSucc]
    exact congrArg₂ Ico ht hu

@[symm] theorem SamePresentation.symm {H K : ObservedHistory.{u}}
    (R : H.SamePresentation K) : K.SamePresentation H := by
  let back : Fin (K.eventCount + 1) → Fin (H.eventCount + 1) :=
    Fin.cast (congrArg (· + 1) R.count_eq.symm)
  have hj (j : Fin (K.eventCount + 1)) :
      Fin.cast (congrArg (· + 1) R.count_eq) (back j) = j := Fin.ext rfl
  refine {
    horizon_eq := R.horizon_eq.symm
    count_eq := R.count_eq.symm
    time_eq := ?_
    stage_eq := ?_
    initialMetric_heq := ?_
    event_eq := ?_
    metric_heq := ?_ }
  · intro j
    simpa only [hj] using (R.time_eq (back j)).symm
  · intro j
    simpa only [hj] using (R.stage_eq (back j)).symm
  · intro j
    exact (hj j) ▸ (R.initialMetric_heq (back j)).symm
  · intro i
    have hi : Fin.cast R.count_eq (Fin.cast R.count_eq.symm i) = i := Fin.ext rfl
    exact hi ▸ (R.event_eq (Fin.cast R.count_eq.symm i)).symm
  · intro j t ht
    have hdom := R.stageDomain_eq (back j)
    rw [hj] at hdom
    have ht' : t ∈ H.stageDomain (back j) := by rw [hdom]; exact ht
    exact (hj j) ▸ (R.metric_heq (back j) t ht').symm

@[trans] theorem SamePresentation.trans {H K L : ObservedHistory.{u}}
    (R : H.SamePresentation K) (S : K.SamePresentation L) : H.SamePresentation L := by
  have hj (j : Fin (H.eventCount + 1)) :
      Fin.cast (congrArg (· + 1) S.count_eq)
        (Fin.cast (congrArg (· + 1) R.count_eq) j) =
      Fin.cast (congrArg (· + 1) (R.count_eq.trans S.count_eq)) j := Fin.ext rfl
  refine {
    horizon_eq := R.horizon_eq.trans S.horizon_eq
    count_eq := R.count_eq.trans S.count_eq
    time_eq := ?_
    stage_eq := ?_
    initialMetric_heq := ?_
    event_eq := ?_
    metric_heq := ?_ }
  · intro j
    simpa only [hj] using (R.time_eq j).trans
      (S.time_eq (Fin.cast (congrArg (· + 1) R.count_eq) j))
  · intro j
    simpa only [hj] using (R.stage_eq j).trans
      (S.stage_eq (Fin.cast (congrArg (· + 1) R.count_eq) j))
  · intro j
    exact (hj j) ▸ (R.initialMetric_heq j).trans
      (S.initialMetric_heq (Fin.cast (congrArg (· + 1) R.count_eq) j))
  · intro i
    have hi : Fin.cast S.count_eq (Fin.cast R.count_eq i) =
        Fin.cast (R.count_eq.trans S.count_eq) i := Fin.ext rfl
    exact hi ▸ (R.event_eq i).trans (S.event_eq (Fin.cast R.count_eq i))
  · intro j t ht
    have ht' : t ∈ K.stageDomain (Fin.cast (congrArg (· + 1) R.count_eq) j) := by
      rw [← R.stageDomain_eq j]
      exact ht
    exact (hj j) ▸ (R.metric_heq j t ht).trans
      (S.metric_heq (Fin.cast (congrArg (· + 1) R.count_eq) j) t ht')
end ObservedHistory
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryPresentation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryIdentities.lean ======
section


noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})
private theorem stageDomain_of_le (j : Fin (H.eventCount + 1))
    {a τ : ℝ} (ha : a ∈ H.stageDomain j) (hleft : H.time j ≤ τ) (hright : τ ≤ a) :
    τ ∈ H.stageDomain j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at ha ⊢
    exact ⟨hleft, hright.trans ha.2⟩
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at ha ⊢
    exact ⟨hleft, hright.trans_lt ha.2⟩


theorem restrict_stageDomain_subset (a : Icc (0 : ℝ) H.horizon)
    (j : Fin ((H.restrict a).eventCount + 1)) :
    (H.restrict a).stageDomain j ⊆
      H.stageDomain
        (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1) j) := by
  cases j using Fin.lastCases with
  | cast i =>
    change (H.restrict a).stageDomain i.castSucc ⊆
      H.stageDomain (Fin.castLE (Nat.le_of_lt_succ (H.activeStage a).isLt) i).castSucc
    simp only [stageDomain, Fin.lastCases_castSucc]
    exact Subset.rfl
  | last =>
    intro τ hτ
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at hτ
    exact H.stageDomain_of_le (H.activeStage a) (H.activeStage_mem a) hτ.1 hτ.2
private theorem stageDomain_eq_of_data (K : ObservedHistory.{u})
    (hc : H.eventCount = K.eventCount) (hh : H.horizon = K.horizon)
    (ht : ∀ j : Fin (H.eventCount + 1),
      H.time j = K.time (Fin.cast (congrArg (· + 1) hc) j))
    (j : Fin (H.eventCount + 1)) :
    H.stageDomain j = K.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
  cases j using Fin.lastCases with
  | last =>
    have hj : Fin.cast (congrArg (· + 1) hc) (Fin.last H.eventCount) =
        Fin.last K.eventCount := Fin.ext hc
    have he := ht (Fin.last H.eventCount)
    rw [hj] at he ⊢
    simp only [stageDomain, Fin.lastCases_last]
    exact congrArg₂ Icc he hh
  | cast i =>
    have hj : Fin.cast (congrArg (· + 1) hc) i.castSucc =
        (Fin.cast hc i).castSucc := Fin.ext rfl
    have hs : Fin.cast (congrArg (· + 1) hc) i.succ =
        (Fin.cast hc i).succ := Fin.ext rfl
    have hl := ht i.castSucc
    have hu := ht i.succ
    rw [hj] at hl ⊢
    rw [hs] at hu
    simp only [stageDomain, Fin.lastCases_castSucc]
    exact congrArg₂ Ico hl hu

theorem restrict_restrict (a : Icc (0 : ℝ) H.horizon)
    (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    ((H.restrict a).restrict t).SamePresentation
      (H.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩) := by
  let S := H.restrict a
  let T := S.restrict t
  let U := H.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩
  have hc : T.eventCount = U.eventCount := H.restrict_restrict_eventCount a t
  have htime (j : Fin (T.eventCount + 1)) :
      T.time j = U.time (Fin.cast (congrArg (· + 1) hc) j) := rfl
  refine {
    horizon_eq := rfl
    count_eq := hc
    time_eq := htime
    stage_eq := fun _ => rfl
    initialMetric_heq := fun _ => HEq.rfl
    event_eq := fun i => MetricCutCapEvent.SamePresentation.refl _
    metric_heq := ?_ }
  intro j τ hτ
  have hdom := T.stageDomain_eq_of_data U hc rfl htime j
  have hu : τ ∈ U.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
    rw [← hdom]
    exact hτ
  have hs := S.restrict_stageDomain_subset t j hτ
  have hm₁ := S.restrict_stageMetric t j τ hτ
  have hm₂ := H.restrict_stageMetric a _ τ hs
  have hm₃ := H.restrict_stageMetric
    ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩ (Fin.cast (congrArg (· + 1) hc) j) τ hu
  exact (hm₁.trans hm₂).trans hm₃.symm

theorem restrict_self :
    (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).SamePresentation H := by
  have hc := H.restrict_horizon_eventCount
  refine {
    horizon_eq := rfl
    count_eq := hc
    time_eq := fun _ => rfl
    stage_eq := fun _ => rfl
    initialMetric_heq := fun _ => HEq.rfl
    event_eq := fun i => MetricCutCapEvent.SamePresentation.refl _
    metric_heq := ?_ }
  intro j τ hτ
  exact H.restrict_stageMetric ⟨H.horizon, H.horizon_nonneg, le_rfl⟩ j τ hτ
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryIdentities.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryCompatibility.lean ======
section


noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem SamePresentation.activeStage {K : ObservedHistory.{u}}
    (R : H.SamePresentation K) (t : Icc (0 : ℝ) H.horizon) :
    Fin.cast (congrArg (· + 1) R.count_eq) (H.activeStage t) =
      K.activeStage ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ := by
  symm
  apply K.activeStage_eq_of_maximal
  · rw [← R.time_eq]
    exact H.activeStage_time_le t
  · intro k hk
    let j : Fin (H.eventCount + 1) := Fin.cast (congrArg (· + 1) R.count_eq.symm) k
    have hj : Fin.cast (congrArg (· + 1) R.count_eq) j = k := Fin.ext rfl
    have he := R.time_eq j
    rw [hj] at he
    have hle := H.le_activeStage t j (he.trans_le hk)
    exact hle

theorem SamePresentation.restrict {K : ObservedHistory.{u}}
    (R : H.SamePresentation K) (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).SamePresentation
      (K.restrict ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩) := by
  let tK : Icc (0 : ℝ) K.horizon :=
    ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩
  let S := H.restrict t
  let T := K.restrict tK
  have hc : S.eventCount = T.eventCount := congrArg Fin.val (SamePresentation.activeStage H R t)
  have htime (j : Fin (S.eventCount + 1)) :
      S.time j = T.time (Fin.cast (congrArg (· + 1) hc) j) := R.time_eq _
  refine {
    horizon_eq := rfl
    count_eq := hc
    time_eq := htime
    stage_eq := fun j => R.stage_eq _
    initialMetric_heq := fun j => R.initialMetric_heq _
    event_eq := fun i => R.event_eq _
    metric_heq := ?_ }
  intro j τ hτ
  have hdom : S.stageDomain j = T.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
    cases j using Fin.lastCases with
    | last =>
      have hj : Fin.cast (congrArg (· + 1) hc) (Fin.last S.eventCount) =
          Fin.last T.eventCount := Fin.ext hc
      have he := htime (Fin.last S.eventCount)
      rw [hj] at he ⊢
      dsimp only [S, T] at he ⊢
      simp only [stageDomain, Fin.lastCases_last]
      exact congrArg₂ Icc he rfl
    | cast i =>
      have hj : Fin.cast (congrArg (· + 1) hc) i.castSucc =
          (Fin.cast hc i).castSucc := Fin.ext rfl
      have hs : Fin.cast (congrArg (· + 1) hc) i.succ =
          (Fin.cast hc i).succ := Fin.ext rfl
      have hl := htime i.castSucc
      have hu := htime i.succ
      rw [hj] at hl ⊢
      rw [hs] at hu
      simp only [stageDomain, Fin.lastCases_castSucc]
      exact congrArg₂ Ico hl hu
  have hτK : τ ∈ T.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
    rw [← hdom]
    exact hτ
  have hτH := H.restrict_stageDomain_subset t j hτ
  have hm₁ := H.restrict_stageMetric t j τ hτ
  have hm₂ := R.metric_heq _ τ hτH
  have hm₃ := K.restrict_stageMetric tK
    (Fin.cast (congrArg (· + 1) hc) j) τ hτK
  exact (hm₁.trans hm₂).trans hm₃.symm
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.InitialIdentification

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {H K : ObservedHistory.{u}}

theorem restrict_heq (A : InitialIdentification P g H)
    (B : InitialIdentification P g K) (hmap : HEq A.map B.map)
    (t : Icc (0 : ℝ) H.horizon) (s : Icc (0 : ℝ) K.horizon) :
    HEq (A.restrict t).map (B.restrict s).map := hmap


theorem restrict_restrict_map (A : InitialIdentification P g H)
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    ((A.restrict a).restrict t).map =
      (A.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩).map := rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.InitialIdentification
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryCompatibility.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryExtension.lean ======
section


noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

variable {H K L : ObservedHistory.{u}}

def IsPrefixOf (H K : ObservedHistory.{u}) : Prop :=
  ∃ h : H.horizon ≤ K.horizon,
    (K.restrict ⟨H.horizon, H.horizon_nonneg, h⟩).SamePresentation H

theorem IsPrefixOf.horizon_le (h : H.IsPrefixOf K) : H.horizon ≤ K.horizon := h.choose

theorem IsPrefixOf.presentation (h : H.IsPrefixOf K) :
    (K.restrict ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩).SamePresentation H :=
  h.choose_spec

@[refl] theorem IsPrefixOf.refl (H : ObservedHistory.{u}) : H.IsPrefixOf H :=
  ⟨le_rfl, H.restrict_self⟩

theorem restrict_isPrefixOf (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) : (H.restrict t).IsPrefixOf H :=
  ⟨t.2.2, SamePresentation.refl _⟩

@[trans] theorem IsPrefixOf.trans (h : H.IsPrefixOf K) (k : K.IsPrefixOf L) :
    H.IsPrefixOf L := by
  rcases h with ⟨hHK, R⟩
  rcases k with ⟨hKL, S⟩
  let b : Icc (0 : ℝ) L.horizon := ⟨K.horizon, K.horizon_nonneg, hKL⟩
  let a : Icc (0 : ℝ) (L.restrict b).horizon :=
    ⟨H.horizon, H.horizon_nonneg, hHK⟩
  refine ⟨hHK.trans hKL, ?_⟩
  exact ((L.restrict_restrict b a).symm.trans
    (SamePresentation.restrict (L.restrict b) S a)).trans R

theorem IsPrefixOf.antisymm (h : H.IsPrefixOf K) (k : K.IsPrefixOf H) :
    H.SamePresentation K := by
  have he : H.horizon = K.horizon := le_antisymm h.horizon_le k.horizon_le
  have ht : (⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩ : Icc (0 : ℝ) K.horizon) =
      ⟨K.horizon, K.horizon_nonneg, le_rfl⟩ := Subtype.ext he
  have R := h.presentation
  rw [ht] at R
  exact R.symm.trans K.restrict_self

theorem SamePresentation.eventTimes_eq (R : H.SamePresentation K) :
    H.eventTimes = K.eventTimes := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast R.count_eq i, ?_⟩
    exact (R.time_eq i.succ).symm
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast R.count_eq.symm i, ?_⟩
    exact (R.symm.time_eq i.succ).symm

theorem IsPrefixOf.eventTimes (h : H.IsPrefixOf K) :
    H.eventTimes = K.eventTimes ∩ Ioc 0 H.horizon :=
  h.presentation.eventTimes_eq.symm.trans (K.restrict_eventTimes _)

theorem SamePresentation.stageAt_eq (R : H.SamePresentation K)
    (t : Icc (0 : ℝ) H.horizon) :
    H.stageAt t = K.stageAt
      ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ := by
  have hstage := R.stage_eq (H.activeStage t)
  rw [SamePresentation.activeStage H R t] at hstage
  exact hstage

theorem IsPrefixOf.stageAt_eq (h : H.IsPrefixOf K)
    (t : Icc (0 : ℝ) H.horizon) :
    H.stageAt t = K.stageAt ⟨t.1, t.2.1, t.2.2.trans h.horizon_le⟩ := by
  let b : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  exact (SamePresentation.stageAt_eq h.presentation.symm t).trans
    (K.restrict_stageAt b ⟨t.1, t.2⟩)

theorem SamePresentation.sliceMetric_heq (R : H.SamePresentation K)
    (t : Icc (0 : ℝ) H.horizon) :
    HEq (H.stageMetric (H.activeStage t) t.1)
      (K.stageMetric (K.activeStage
        ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩) t.1) := by
  have hm := R.metric_heq (H.activeStage t) t.1 (H.activeStage_mem t)
  rw [SamePresentation.activeStage H R t] at hm
  exact hm

theorem IsPrefixOf.sliceMetric_heq (h : H.IsPrefixOf K)
    (t : Icc (0 : ℝ) H.horizon) :
    HEq (H.stageMetric (H.activeStage t) t.1)
      (K.stageMetric (K.activeStage ⟨t.1, t.2.1, t.2.2.trans h.horizon_le⟩) t.1) := by
  let b : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  exact (SamePresentation.sliceMetric_heq h.presentation.symm t).trans
    (K.restrict_sliceMetric b ⟨t.1, t.2⟩)

theorem empty_absorbing (H : ObservedHistory.{u})
    (a b : Icc (0 : ℝ) H.horizon) (hab : a.1 ≤ b.1)
    [IsEmpty (H.stageAt a).Carrier] : IsEmpty (H.stageAt b).Carrier := by
  have ha := H.empty_stage_is_last (H.activeStage a)
  have hab' : H.activeStage a ≤ H.activeStage b := H.activeStage_mono hab
  have hb : H.activeStage b = Fin.last H.eventCount := by
    apply le_antisymm (Fin.le_last _)
    simpa only [ha] using hab'
  change IsEmpty (H.stage (H.activeStage b)).Carrier
  rw [hb, ← ha]
  exact inferInstanceAs (IsEmpty (H.stageAt a).Carrier)

theorem no_event_after_empty (H : ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) [IsEmpty (H.stageAt a).Carrier]
    {s : ℝ} (hs : s ∈ H.eventTimes) : s ≤ a.1 := by
  obtain ⟨i, rfl⟩ := hs
  have ha := H.empty_stage_is_last (H.activeStage a)
  have ht := H.activeStage_time_le a
  rw [ha] at ht
  exact (H.time_strictMono.monotone (Fin.le_last i.succ)).trans ht

end ObservedHistory

namespace InitialIdentification

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
variable {H K L : ObservedHistory.{u}}

def IsPrefixOf (A : InitialIdentification P g H) (B : InitialIdentification P g K) : Prop :=
  H.IsPrefixOf K ∧ HEq A.map B.map

@[refl] theorem IsPrefixOf.refl (A : InitialIdentification P g H) : A.IsPrefixOf A :=
  ⟨ObservedHistory.IsPrefixOf.refl H, HEq.rfl⟩

@[trans] theorem IsPrefixOf.trans
    {A : InitialIdentification P g H} {B : InitialIdentification P g K}
    {C : InitialIdentification P g L} (h : A.IsPrefixOf B) (k : B.IsPrefixOf C) :
    A.IsPrefixOf C := ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem IsPrefixOf.antisymm
    {A : InitialIdentification P g H} {B : InitialIdentification P g K}
    (h : A.IsPrefixOf B) (k : B.IsPrefixOf A) :
    H.SamePresentation K ∧ HEq A.map B.map := ⟨h.1.antisymm k.1, h.2⟩

theorem restrict_isPrefixOf (A : InitialIdentification P g H)
    (t : Icc (0 : ℝ) H.horizon) : (A.restrict t).IsPrefixOf A :=
  ⟨H.restrict_isPrefixOf t, HEq.rfl⟩

end InitialIdentification

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryExtension.lean ======
