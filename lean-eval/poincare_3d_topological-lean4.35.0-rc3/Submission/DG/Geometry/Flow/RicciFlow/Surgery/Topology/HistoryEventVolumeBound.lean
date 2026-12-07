-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Estimates/ExponentialSums.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalVolumeGrowth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryVolumeDebit.lean, DifferentialGeometry/Topology/Connected/Sum.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryComponentCount.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryEventVolumeBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EndpointAntitone
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabEndpoints
import Mathlib.Data.Finset.Lattice.Fold
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructions.SumProd
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CutCoreComponentCount
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.WorldBridges

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Estimates/ExponentialSums.lean ======
section


set_option autoImplicit false

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem exp_mul_add_sum_le_of_successive_debits
    {n : ℕ} (time volume : Fin (n + 1) → ℝ) (debit : Fin n → ℝ) (K : ℝ)
    (hstep : ∀ i : Fin n, volume i.succ + debit i ≤
      Real.exp (K * (time i.succ - time i.castSucc)) * volume i.castSucc) :
    Real.exp (-K * time (Fin.last n)) * volume (Fin.last n) +
      ∑ i : Fin n, Real.exp (-K * time i.succ) * debit i ≤
        Real.exp (-K * time 0) * volume 0 := by
  have htelescope : ∀ m : ℕ, ∀ z : Fin (m + 1) → ℝ, ∀ d : Fin m → ℝ,
      (∀ i, z i.succ + d i ≤ z i.castSucc) →
      z (Fin.last m) + ∑ i : Fin m, d i ≤ z 0 := by
    intro m
    induction m with
    | zero => intro z d h; simp
    | succ m ih =>
      intro z d h
      have hp := ih (fun i => z i.castSucc) (fun i => d i.castSucc)
        (fun i => h i.castSucc)
      have hl := h (Fin.last m)
      rw [Fin.sum_univ_castSucc]
      change z (Fin.last m).castSucc + ∑ i : Fin m, d i.castSucc ≤ z 0 at hp
      change z (Fin.last (m + 1)) + d (Fin.last m) ≤ z (Fin.last m).castSucc at hl
      linarith
  let z := fun i => Real.exp (-K * time i) * volume i
  let d := fun i : Fin n => Real.exp (-K * time i.succ) * debit i
  have hweighted : ∀ i : Fin n, z i.succ + d i ≤ z i.castSucc := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hstep i) (Real.exp_pos (-K * time i.succ)).le
    have he : Real.exp (-K * time i.succ) *
        Real.exp (K * (time i.succ - time i.castSucc)) = Real.exp (-K * time i.castSucc) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [z, d]
    rw [mul_add, ← mul_assoc, he] at h
    exact h
  exact htelescope n z d hweighted

theorem sum_le_exp_mul_of_successive_debits
    {n : ℕ} (time volume : Fin (n + 1) → ℝ) (debit : Fin n → ℝ)
    {K T : ℝ} (hK : 0 ≤ K)
    (hT : ∀ i : Fin n, time i.succ ≤ T) (hvol : 0 ≤ volume (Fin.last n))
    (hdebit : ∀ i, 0 ≤ debit i)
    (hstep : ∀ i : Fin n, volume i.succ + debit i ≤
      Real.exp (K * (time i.succ - time i.castSucc)) * volume i.castSucc) :
    ∑ i : Fin n, debit i ≤ Real.exp (K * (T - time 0)) * volume 0 := by
  let z := fun i => Real.exp (-K * time i) * volume i
  let d := fun i : Fin n => Real.exp (-K * time i.succ) * debit i
  have hsum := exp_mul_add_sum_le_of_successive_debits time volume debit K hstep
  have hzlast : 0 ≤ z (Fin.last n) := mul_nonneg (Real.exp_pos _).le hvol
  have hlower : Real.exp (-K * T) * (∑ i : Fin n, debit i) ≤ ∑ i : Fin n, d i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (hdebit i)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hT i) (neg_nonpos.mpr hK))
  have hbound : Real.exp (-K * T) * (∑ i : Fin n, debit i) ≤
      Real.exp (-K * time 0) * volume 0 := by
    change z (Fin.last n) + ∑ i : Fin n, d i ≤
      Real.exp (-K * time 0) * volume 0 at hsum
    linarith
  have h := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (K * T)).le
  have he : Real.exp (K * T) * Real.exp (-K * T) = 1 := by
    rw [← Real.exp_add]
    simp
  have hstart : Real.exp (K * T) * Real.exp (-K * time 0) =
      Real.exp (K * (T - time 0)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [← mul_assoc, he, one_mul, hstart] using h

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Estimates/ExponentialSums.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalVolumeGrowth.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance : BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem volume_le_exp_mul_initial {K : ℝ}
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x) {t : ℝ} (ht : t ∈ Ico a s) :
    riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric t) univ ≤
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ := by
  obtain ⟨b, htb, hbs⟩ := exists_between ht.2
  let S := G.closedPrefix b (ht.1.trans_lt htb) hbs
  have hbound := S.exp_mul_volume_le_endpoint K
    (fun u hu x => hscalar u ⟨hu.1, hu.2.trans_lt hbs⟩ x)
    t ⟨ht.1, htb.le⟩
  change Real.exp (-K * t) *
      (riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric t) univ).toReal ≤
    Real.exp (-K * a) *
      (riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ).toReal at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (K * t)).le
  have hcancel : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hweight : Real.exp (K * t) * Real.exp (-K * a) = Real.exp (K * (t - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, hweight] at hmul
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G.flow.base.metric a)
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G.flow.base.metric t)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ?_).mp
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hmul
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem TerminalLimitMetric.volume_compact_le_exp_mul_initial
    (L : G.TerminalLimitMetric) {K : ℝ}
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x)
    {F : Set G.terminalRegularOpen} (hF : IsCompact F) :
    riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric F ≤
      ENNReal.ofReal (Real.exp (K * (s - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ := by
  have hconv : Tendsto (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ)
      (𝓝[<] s) (𝓝 (ENNReal.ofReal (Real.exp (K * (s - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ)) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G.flow.base.metric a)
    apply ENNReal.Tendsto.mul_const _ (Or.inr (measure_ne_top _ _))
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    apply ContinuousAt.tendsto
    exact ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)
  apply le_of_tendsto_of_tendsto (L.tendsto_riemannianVolumeMeasure_compact hF) hconv
  filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
  have hmap := congrArg (fun μ : Measure P.Carrier => μ univ)
    (map_riemannianVolumeMeasure_restrictOpen (G.flow.base.metric t) G.terminalRegularOpen)
  rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hmap
  exact ((measure_mono (subset_univ F)).trans hmap.le).trans
    ((measure_mono (subset_univ _)).trans (G.volume_le_exp_mul_initial hscalar ⟨ht.1.le, ht.2⟩))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalVolumeGrowth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryVolumeDebit.lean ======
section


set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped BigOperators ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    BorelSpace G.terminalRegularOpen := ⟨rfl⟩

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem MetricCutCapEvent.volume_add_debit_le_exp_mul_initial
    {P Q : OrientedThreeStage.{u}} {a s K d : ℝ} (E : MetricCutCapEvent P Q a s)
    (hd : 0 ≤ d)
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (E.incoming.flow.base.metric t) x)
    {F : Set E.incoming.terminalRegularOpen} (hF : IsCompact F)
    (hdebit : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
      ENNReal.ofReal d ≤
        riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F) :
    (riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ).toReal + d ≤
      Real.exp (K * (s - a)) *
        (riemannianVolumeMeasure ThreeModel P.Carrier
          (E.incoming.flow.base.metric a) univ).toReal := by
  have hbound := hdebit.trans (E.terminal.volume_compact_le_exp_mul_initial E.incoming
    hscalar hF)
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace E.outputMetric
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (E.incoming.flow.base.metric a)
  have hreal := (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mpr hbound
  simpa only [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

theorem ObservedHistory.exp_mul_volume_add_sum_debit_le_initial_volume
    (H : ObservedHistory.{u}) (debit : Fin H.eventCount → ℝ) {K : ℝ}
    (hdebit : ∀ i, 0 ≤ debit i)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal (debit i) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    Real.exp (-K * H.time (Fin.last H.eventCount)) *
      (riemannianVolumeMeasure ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
        (H.initialMetric (Fin.last H.eventCount)) univ).toReal +
      ∑ i : Fin H.eventCount, Real.exp (-K * H.time i.succ) * debit i ≤
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal := by
  simpa only [H.time_zero, mul_zero, Real.exp_zero, one_mul] using
    (DifferentialGeometry.Analysis.exp_mul_add_sum_le_of_successive_debits H.time
      (fun i => (riemannianVolumeMeasure ThreeModel (H.stage i).Carrier
        (H.initialMetric i) univ).toReal) debit K (by
          intro i
          obtain ⟨F, hF, hvol⟩ := hcap i
          have h := (H.event i).volume_add_debit_le_exp_mul_initial
            (hdebit i) (hscalar i) hF hvol
          simpa only [H.event_initial, H.event_output] using h))

theorem ObservedHistory.sum_debit_le_exp_mul_initial_volume
    (H : ObservedHistory.{u}) (debit : Fin H.eventCount → ℝ) {K T : ℝ}
    (hK : 0 ≤ K) (hT : H.horizon ≤ T) (hdebit : ∀ i, 0 ≤ debit i)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal (debit i) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    ∑ i : Fin H.eventCount, debit i ≤ Real.exp (K * T) *
      (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier (H.initialMetric 0) univ).toReal := by
  simpa only [H.time_zero, sub_zero] using
    (DifferentialGeometry.Analysis.sum_le_exp_mul_of_successive_debits H.time
    (fun i => (riemannianVolumeMeasure ThreeModel (H.stage i).Carrier
      (H.initialMetric i) univ).toReal) debit hK
    (fun i => (H.time_strictMono.monotone (Fin.le_last i.succ)).trans (H.time_le_horizon.trans hT))
    ENNReal.toReal_nonneg hdebit (by
      intro i
      obtain ⟨F, hF, hvol⟩ := hcap i
      have h := (H.event i).volume_add_debit_le_exp_mul_initial
        (hdebit i) (hscalar i) hF hvol
      simpa only [H.event_initial, H.event_output] using h))

theorem ObservedHistory.sum_cut_count_mul_le_exp_mul_initial_volume
    (H : ObservedHistory.{u}) {v K T : ℝ} (hv : 0 ≤ v)
    (hK : 0 ≤ K) (hT : H.horizon ≤ T)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ)) * v ≤
      Real.exp (K * T) *
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal := by
  rw [Finset.sum_mul]
  exact H.sum_debit_le_exp_mul_initial_volume
    (fun i => (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) hK hT
    (fun _ => mul_nonneg (Nat.cast_nonneg _) hv) hscalar hcap

theorem ObservedHistory.sum_cut_count_mul_le_of_fixedHamiltonIveyRegion
    (H : ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    {v T : ℝ} (hv : 0 ≤ v) (hT : H.horizon ≤ T)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ)) * v ≤
      Real.exp ((3 / a₀) * T) *
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal := by
  apply H.sum_cut_count_mul_le_exp_mul_initial_volume hv (by positivity) hT ?_ hcap
  have hp := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hlower
  intro i t ht x
  have htime : 0 ≤ t := (H.time_nonneg i.castSucc).trans ht.1
  have ht' : t ∈ H.stageDomain i.castSucc := by
    simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht
  have hl := (hp.1 i.castSucc t ht' x).2
  simp only [ObservedHistory.stageMetric, Fin.lastCases_castSucc] at hl
  have hd : 3 / (a₀ + t) ≤ 3 / a₀ :=
    div_le_div_of_nonneg_left (by norm_num) ha₀ (by linarith)
  have hneg : -(3 / a₀) ≤ -3 / (a₀ + t) := by
    simpa only [neg_div] using neg_le_neg hd
  exact hneg.trans hl

theorem exists_pos_volume_debit_of_finite_scales
    {β : Type*} [Finite β] (scale : β → ℝ) (hscale : ∀ b, 0 < scale b) :
    ∃ v : ℝ, 0 < v ∧ (∀ b, v ≤ scale b ^ (-3 / 2 : ℝ)) ∧
      ∀ (H : ObservedHistory.{u}) (bin : Fin H.eventCount → β) {K T : ℝ},
      0 ≤ K → H.horizon ≤ T →
      (∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
        ∀ x : (H.stage i.castSucc).Carrier,
        -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x) →
      (∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
        IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) *
            scale (bin i) ^ (-3 / 2 : ℝ)) ≤
        riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric F) →
      (∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ)) ≤
        Real.exp (K * T) *
          (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
            (H.initialMetric 0) univ).toReal / v := by
  classical
  let := Fintype.ofFinite β
  have hex : ∃ v : ℝ, 0 < v ∧ ∀ b, v ≤ scale b ^ (-3 / 2 : ℝ) := by
    by_cases hne : (Finset.univ : Finset β).Nonempty
    · refine ⟨Finset.univ.inf' hne (fun b => scale b ^ (-3 / 2 : ℝ)), ?_, ?_⟩
      · exact (Finset.lt_inf'_iff hne).mpr (fun b _ => Real.rpow_pos_of_pos (hscale b) _)
      · intro b
        exact Finset.inf'_le _ (Finset.mem_univ b)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro b
      exact (hne ⟨b, Finset.mem_univ b⟩).elim
  obtain ⟨v, hv, hle⟩ := hex
  refine ⟨v, hv, hle, ?_⟩
  intro H bin K T hK hT hscalar hcap
  apply (le_div_iff₀ hv).mpr
  apply H.sum_cut_count_mul_le_exp_mul_initial_volume hv.le hK hT hscalar
  intro i
  obtain ⟨F, hF, hvol⟩ := hcap i
  refine ⟨F, hF, le_trans ?_ hvol⟩
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (hle (bin i)) (Nat.cast_nonneg _)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryVolumeDebit.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/Sum.lean ======
section


set_option autoImplicit false
noncomputable section

open Function

namespace ConnectedComponents

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def sumEquiv : ConnectedComponents (X ⊕ Y) ≃ (ConnectedComponents X ⊕ ConnectedComponents Y) where
  toFun := (Continuous.sumElim
    (continuous_inl.comp ConnectedComponents.continuous_coe)
    (continuous_inr.comp ConnectedComponents.continuous_coe)).connectedComponentsLift
  invFun := Sum.elim continuous_inl.connectedComponentsMap continuous_inr.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    cases x <;> rfl
  right_inv c := by
    cases c with
    | inl c => obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c; rfl
    | inr c => obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c; rfl

end ConnectedComponents
end
end
-- ====== end DifferentialGeometry/Topology/Connected/Sum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryComponentCount.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function
open scoped BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance (P : OrientedThreeStage.{u}) : LocallyConnectedSpace P.Carrier :=
  ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier

theorem SmoothCutCapTransition.card_connectedComponents_output_add_discarded_le
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N) :
    Nat.card (ConnectedComponents Q.Carrier) + Nat.card (ConnectedComponents D.Carrier) ≤
      Nat.card (ConnectedComponents P.Carrier) + Nat.card X.trace.tubes.Index := by
  let _ := X.core_compact
  let _ := X.core_locallyConnected
  have hsum : Nat.card (ConnectedComponents Q.Carrier) +
      Nat.card (ConnectedComponents D.Carrier) =
        Nat.card (ConnectedComponents (Q.Carrier ⊕ D.Carrier)) := by
    rw [← Nat.card_sum, Nat.card_congr ConnectedComponents.sumEquiv]
  rw [hsum]
  calc
    Nat.card (ConnectedComponents (Q.Carrier ⊕ D.Carrier)) ≤
        Nat.card (ConnectedComponents N.Carrier) :=
      Nat.card_le_card_of_surjective _
        (X.trace.presentation.continuous.connectedComponentsMap_surjective
          X.trace.presentation.surjective)
    _ = Nat.card (ConnectedComponents X.trace.tubes.core) :=
      (Nat.card_congr X.trace.capping.componentEquiv).symm
    _ ≤ Nat.card (ConnectedComponents P.Carrier) + Nat.card X.trace.tubes.Index :=
      X.card_connectedComponents_core_le

theorem MetricCutCapEvent.one_le_card_cut_add_card_discarded
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    1 ≤ Nat.card E.transition.trace.tubes.Index +
      Nat.card (ConnectedComponents E.discarded.Carrier) := by
  rcases nontrivial_of_metricCutCapEvent E with hcut | hdiscard
  · let _ := hcut
    have h := Nat.card_pos (α := E.transition.trace.tubes.Index)
    omega
  · let _ := hdiscard
    have h := Nat.card_pos (α := ConnectedComponents E.discarded.Carrier)
    omega

theorem ObservedHistory.eventCount_le_card_initial_add_two_mul_sum_card_cut
    (H : ObservedHistory.{u}) :
    H.eventCount ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, Nat.card (H.event i).transition.trace.tubes.Index := by
  have htel : ∀ n : ℕ, ∀ c : Fin (n + 1) → ℕ, ∀ d k : Fin n → ℕ,
      (∀ i, c i.succ + d i ≤ c i.castSucc + k i) →
      c (Fin.last n) + ∑ i, d i ≤ c 0 + ∑ i, k i := by
    intro n
    induction n with
    | zero => intro c d k h; simp
    | succ n ih =>
      intro c d k h
      have hp := ih (fun i => c i.castSucc) (fun i => d i.castSucc) (fun i => k i.castSucc)
        (fun i => h i.castSucc)
      have hl := h (Fin.last n)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      change c (Fin.last n).castSucc + ∑ i : Fin n, d i.castSucc ≤
        c 0 + ∑ i : Fin n, k i.castSucc at hp
      change c (Fin.last (n + 1)) + d (Fin.last n) ≤
        c (Fin.last n).castSucc + k (Fin.last n) at hl
      omega
  let c := fun i : Fin (H.eventCount + 1) => Nat.card (ConnectedComponents (H.stage i).Carrier)
  let d := fun i : Fin H.eventCount => Nat.card (ConnectedComponents (H.event i).discarded.Carrier)
  let k := fun i : Fin H.eventCount => Nat.card (H.event i).transition.trace.tubes.Index
  have hcomp := htel H.eventCount c d k
    (fun i => (H.event i).transition.card_connectedComponents_output_add_discarded_le)
  have hone : H.eventCount ≤ ∑ i : Fin H.eventCount, (k i + d i) := by
    calc
      H.eventCount = ∑ _ : Fin H.eventCount, 1 := by simp
      _ ≤ ∑ i : Fin H.eventCount, (k i + d i) := Finset.sum_le_sum
        (fun i _ => (H.event i).one_le_card_cut_add_card_discarded)
  rw [Finset.sum_add_distrib] at hone
  change H.eventCount ≤ c 0 + 2 * ∑ i, k i
  omega

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryComponentCount.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryEventVolumeBound.lean ======
section


set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped BigOperators ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem ObservedHistory.eventCount_le_card_initial_add_volume_bound
    (H : ObservedHistory.{u}) {v K T : ℝ} (hv : 0 < v)
    (hK : 0 ≤ K) (hT : H.horizon ≤ T)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp (K * T) *
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / v) := by
  have hc : (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) := by
    exact_mod_cast H.eventCount_le_card_initial_add_two_mul_sum_card_cut
  have hvb := H.sum_cut_count_mul_le_exp_mul_initial_volume hv.le hK hT hscalar hcap
  have hb := (le_div_iff₀ hv).mpr hvb
  linarith

theorem ObservedHistory.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
    (H : ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    {v T : ℝ} (hv : 0 < v) (hT : H.horizon ≤ T)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp ((3 / a₀) * T) *
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / v) := by
  have hc : (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) := by
    exact_mod_cast H.eventCount_le_card_initial_add_two_mul_sum_card_cut
  have hvb := H.sum_cut_count_mul_le_of_fixedHamiltonIveyRegion
    records ha₀ hfixed hlower hv.le hT hcap
  have hb := (le_div_iff₀ hv).mpr hvb
  linarith

theorem exists_pos_volume_debit_and_eventCount_bound_of_finite_scales
    {β : Type*} [Finite β] (scale : β → ℝ) (hscale : ∀ b, 0 < scale b) :
    ∃ v : ℝ, 0 < v ∧ (∀ b, v ≤ scale b ^ (-3 / 2 : ℝ)) ∧
      ∀ (H : ObservedHistory.{u}) (bin : Fin H.eventCount → β) {K T : ℝ},
      0 ≤ K → H.horizon ≤ T →
      (∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
        ∀ x : (H.stage i.castSucc).Carrier,
        -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x) →
      (∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
        IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) *
            scale (bin i) ^ (-3 / 2 : ℝ)) ≤
        riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric F) →
      (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
        2 * (Real.exp (K * T) *
          (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
            (H.initialMetric 0) univ).toReal / v) := by
  obtain ⟨v, hv, hle, hbound⟩ := exists_pos_volume_debit_of_finite_scales scale hscale
  refine ⟨v, hv, hle, ?_⟩
  intro H bin K T hK hT hscalar hcap
  have hc : (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) := by
    exact_mod_cast H.eventCount_le_card_initial_add_two_mul_sum_card_cut
  have hb := hbound H bin hK hT hscalar hcap
  linarith

theorem ObservedHistory.eventCount_le_card_initial_add_volume_bound_of_scale_le
    (H : ObservedHistory.{u}) (scale : Fin H.eventCount → ℝ)
    {Q K T : ℝ} (hQ : 0 < Q) (hscale : ∀ i, 0 < scale i)
    (hscale_le : ∀ i, scale i ≤ Q)
    (hK : 0 ≤ K) (hT : H.horizon ≤ T)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * scale i ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp (K * T) *
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / Q ^ (-3 / 2 : ℝ)) := by
  apply H.eventCount_le_card_initial_add_volume_bound (Real.rpow_pos_of_pos hQ _) hK hT hscalar
  intro i
  obtain ⟨F, hF, hvol⟩ := hcap i
  refine ⟨F, hF, le_trans ?_ hvol⟩
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (hscale i) (hscale_le i) (by norm_num)

theorem ObservedHistory.eventCount_le_card_initial_add_volume_bound_of_scale_le_of_fixedHamiltonIveyRegion
    (H : ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (scale : Fin H.eventCount → ℝ) {Q T : ℝ} (hQ : 0 < Q)
    (hscale : ∀ i, 0 < scale i) (hscale_le : ∀ i, scale i ≤ Q) (hT : H.horizon ≤ T)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * scale i ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp ((3 / a₀) * T) *
        (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / Q ^ (-3 / 2 : ℝ)) := by
  apply H.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
    records ha₀ hfixed hlower (Real.rpow_pos_of_pos hQ _) hT
  intro i
  obtain ⟨F, hF, hvol⟩ := hcap i
  refine ⟨F, hF, le_trans ?_ hvol⟩
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (hscale i) (hscale_le i) (by norm_num)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryEventVolumeBound.lean ======
