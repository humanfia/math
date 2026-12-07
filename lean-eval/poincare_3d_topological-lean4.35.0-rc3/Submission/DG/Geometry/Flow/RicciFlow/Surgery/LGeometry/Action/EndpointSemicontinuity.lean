-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/C1Attainment.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/EndpointSemicontinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Density
import Submission.DG.Topology.Manifold.CurveIntervalExtension
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalAction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.ClosedIntervalRegularity
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/C1Attainment.lean ======
section

noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe uHistoryC1Attainment

theorem exists_regularizedC1Cost_minimizer_of_ne_top
    (H : ObservedHistory.{uHistoryC1Attainment})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hfinite : H.regularizedC1Cost first last hle T u v p q ≠ ⊤) :
    ∃ beta : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (beta j)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (beta j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      beta ⟨last, hle, le_rfl⟩ u = p ∧ beta ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = beta ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = beta ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) ∧
      (((∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (beta j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) : ℝ) : WithTop ℝ) =
        H.regularizedC1Cost first last hle T u v p q := by
  classical
  have hne : (H.regularizedC1ActionValues first last hle T u v p q).Nonempty := by
    by_contra hn
    exact hfinite (H.regularizedC1Cost_eq_top_of_no_competitor first last hle T u v p q
      (Set.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨value, hvalue⟩ := hne
  have hu : 0 ≤ u := hvalue.1
  have huv : u ≤ v := hvalue.2.1
  have hupperIcc : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := hvalue.2.2.1
  have hpast : T - v ^ 2 ∈ H.stageDomain first := hvalue.2.2.2.1
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hscalar' (j : H.StageInterval first last)
      (t : ℝ) (ht : t ∈ Ioo (H.regularizedStageStart T u j.val)
        (H.regularizedStageEnd T v j.val)) (x : (H.stage j.val).Carrier) :
      -(max B 0) ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x :=
    (neg_le_neg (le_max_left B 0)).trans (hscalar j t ht x)
  have hcost := H.regularizedCost_eq_regularizedC1Cost first last hle T (max B 0) u v
    hupper hscalar' p q
  have hfiniteAC : H.regularizedCost first last hle T (max B 0) u v p q ≠ ⊤ := by
    simpa only [hcost] using hfinite
  obtain ⟨gamma, hgammaAC, hgammaInt, hgammaU, hgammaV, hgammaNodes, hgammaMin⟩ :=
    H.exists_regularizedCost_minimizer_of_ne_top first last hle T (max B 0) u v
      hB hupper hscalar' p q hfiniteAC
  have hgammaC1 := H.contMDiffOn_stage_of_regularizedExtendedAction_eq_regularizedCost
    first last hle hu huv hupper hpast hscalar' gamma hgammaAC hgammaInt hgammaNodes
    (by simpa only [hgammaU, hgammaV] using hgammaMin)
  choose beta hbeta heq using fun j =>
    DifferentialGeometry.Topology.exists_contMDiff_extension_Icc (hgammaC1 j)
  have hbounds := H.regularizedStage_bounds hu huv hupperIcc hpast
  have hlag (j : H.StageInterval first last) :
      EqOn (H.stageRegularizedLagrangian j.val T (beta j))
        (H.stageRegularizedLagrangian j.val T (gamma j))
        (uIoo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) := by
    intro r hr
    rw [uIoo_of_le (hbounds j).2.1] at hr
    have hev : beta j =ᶠ[𝓝 r] gamma j := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact heq j (Ioo_subset_Icc_self ht)
    have hval := hev.self_of_nhds
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel) hev
    have hvel : lVelocity (I := ThreeModel) (beta j) r =
        lVelocity (I := ThreeModel) (gamma j) r := by
      with_unfolding_all exact congrArg (fun L => L (1 : ℝ)) hmf
    unfold stageRegularizedLagrangian
    rw [hval, hvel]
  have hbetaInt (j : H.StageInterval first last) := (hgammaInt j).congr_uIoo (hlag j).symm
  have hsum : (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (beta j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) =
      ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    apply Finset.sum_congr rfl
    intro j _
    apply H.stageRegularizedAction_congr
    intro r hr
    rw [uIoo_of_le (hbounds j).2.1] at hr
    exact heq j (Ioo_subset_Icc_self hr)
  refine ⟨beta, hbeta, hbetaInt, ?_, ?_, ?_, ?_⟩
  · have hh := heq ⟨last, hle, le_rfl⟩ ⟨le_rfl, (hbounds ⟨last, hle, le_rfl⟩).2.1⟩
    rw [H.regularizedStageStart_eq_of_mem_Icc hu hupperIcc] at hh
    exact hh.trans hgammaU
  · have hh := heq ⟨first, le_rfl, hle⟩ ⟨(hbounds ⟨first, le_rfl, hle⟩).2.1, le_rfl⟩
    rw [H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hpast] at hh
    exact hh.trans hgammaV
  · intro i hf hl
    obtain ⟨z, hzold, hznew⟩ := hgammaNodes i hf hl
    have ho := heq ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
      ⟨le_rfl, (hbounds ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩).2.1⟩
    have hn := heq ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
      ⟨(hbounds ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩).2.1, le_rfl⟩
    rw [H.regularizedStageStart_castSucc_eq_event_clock hupperIcc i hl] at ho
    rw [H.regularizedStageEnd_succ_eq_event_clock hpast i hf] at hn
    exact ⟨z, hzold.trans ho.symm, hznew.trans hn.symm⟩
  · have hext := H.regularizedExtendedAction_eq_sum_action first last hu huv hupperIcc hpast
      gamma hgammaInt (fun j => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hscalar' j t ht (gamma j t))
    rw [hsum, ← hext, hgammaMin, hcost]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/C1Attainment.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/EndpointSemicontinuity.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

private theorem exists_regularizedC1Action_lt_of_regularizedCost_le
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) (A ε : ℝ) (hε : 0 < ε)
    (hcost : H.regularizedCost first last hle T B u v p q ≤ (A : WithTop ℝ)) :
    ∃ r ∈ H.regularizedC1ActionValues first last hle T u v p q, r < A + ε := by
  rw [H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar] at hcost
  have hne : (H.regularizedC1ActionValues first last hle T u v p q).Nonempty := by
    by_contra h
    rw [H.regularizedC1Cost_eq_top_of_no_competitor first last hle T u v p q
      (Set.not_nonempty_iff_eq_empty.mp h)] at hcost
    exact WithTop.not_top_le_coe A hcost
  have hlt : H.regularizedC1Cost first last hle T u v p q < ((A + ε : ℝ) : WithTop ℝ) :=
    hcost.trans_lt (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right A hε))
  obtain ⟨_, ⟨r, hr, rfl⟩, hbound⟩ :=
    exists_lt_of_csInf_lt (hne.image (fun r : ℝ => (r : WithTop ℝ))) hlt
  exact ⟨r, hr, WithTop.coe_lt_coe.mp hbound⟩

theorem isClosed_regularizedCost_sublevel
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (A : ℝ) :
    IsClosed {q : (H.stage first).Carrier | H.regularizedCost first last hle T B u v p q ≤ (A : WithTop ℝ)} := by
  classical
  let : TopologicalSpace.MetrizableSpace (H.stage first).Carrier :=
    Manifold.metrizableSpace ThreeModel (H.stage first).Carrier
  apply IsSeqClosed.isClosed
  intro q qlim hq hlim
  have happrox (n : ℕ) := exists_regularizedC1Action_lt_of_regularizedCost_le H first last hle
    T B u v hupper hscalar p (q n) A (1 / ((n : ℝ) + 1)) (by positivity) (hq n)
  choose values hvalues hbound using happrox
  have hu : 0 ≤ u := (hvalues 0).1
  have huv : u ≤ v := (hvalues 0).2.1
  have hupperIcc : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := (hvalues 0).2.2.1
  have hpast : T - v ^ 2 ∈ H.stageDomain first := (hvalues 0).2.2.2.1
  let lower := -(2 * B / 3) * (v ^ 3 - u ^ 3)
  have hmem (n : ℕ) : values n ∈ Icc lower (A + 1) := by
    refine ⟨H.regularizedC1ActionValues_ge_of_scalar_lower first last hle T u v B hscalar p (q n) (hvalues n), ?_⟩
    have heps : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    exact (hbound n).le.trans (by nlinarith [heps])
  obtain ⟨ell, _, psi, hpsi, hvaluesLim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hell : ell ≤ A := by
    have hup : Tendsto (fun n : ℕ => A + 1 / ((psi n : ℝ) + 1)) atTop (𝓝 A) := by
      simpa only [add_zero, Function.comp_def] using
        (tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hpsi.tendsto_atTop))
    exact le_of_tendsto_of_tendsto' hvaluesLim hup (fun n => (hbound (psi n)).le)
  choose alpha halpha hint hstart hend hnodes hsum using fun n => (hvalues (psi n)).2.2.2.2
  have haction : Tendsto (fun n => ∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (alpha n j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) atTop (𝓝 ell) := by
    simpa only [hsum, Function.comp_def] using hvaluesLim
  obtain ⟨phi, gamma, hgamma, hphi, hconv, hAC, hInt, hgammaU, hgammaNodes, hgammaAction⟩ :=
    H.exists_subsequence_sum_stageRegularizedAction_le_of_tendsto_action_free_endpoint first last hle
      hu huv hupper hpast p (A + 1) (max B 0) ell (le_max_right _ _) alpha
      (fun n j => (halpha n j).contMDiffOn) hint hstart hnodes
      (fun n j t ht => (neg_le_neg (le_max_left B 0)).trans (hscalar j t ht (alpha n j t)))
      (fun n => by rw [hsum n]; exact (hmem (psi n)).2) haction
  let jfirst : H.StageInterval first last := ⟨first, le_rfl, hle⟩
  have hbFirst : H.regularizedStageEnd T v jfirst.val = v :=
    H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hpast
  have hvFirst : v ∈ Icc (H.regularizedStageStart T u jfirst.val)
      (H.regularizedStageEnd T v jfirst.val) :=
    ⟨(H.regularizedStage_bounds hu huv hupperIcc hpast jfirst).2.1.trans_eq hbFirst, hbFirst.ge⟩
  have heval : Tendsto (fun n => alpha (phi n) jfirst v) atTop (𝓝 (gamma jfirst v)) :=
    (continuous_eval_const (⟨v, hvFirst⟩ : Icc (H.regularizedStageStart T u jfirst.val)
      (H.regularizedStageEnd T v jfirst.val))).continuousAt.tendsto.comp (hconv jfirst)
  have hgammaV : gamma jfirst v = qlim := by
    apply tendsto_nhds_unique heval
    simpa only [jfirst, hend, Function.comp_def] using hlim.comp (hpsi.comp hphi).tendsto_atTop
  have hext := H.regularizedExtendedAction_eq_sum_action first last hu huv hupperIcc hpast
    gamma hInt (fun j => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hscalar j t ht (gamma j t))
  have hmember : H.regularizedExtendedAction first last T B u v gamma ∈
      H.regularizedActionValues first last hle T B u v p qlim :=
    ⟨hu, huv, hupperIcc, hpast, gamma, hAC, hgammaU, hgammaV, hgammaNodes, rfl⟩
  exact (H.regularizedCost_le_of_competitor first last hle T B u v p qlim hmember).trans
    (hext.trans_le (WithTop.coe_le_coe.mpr (hgammaAction.trans hell)))

theorem lowerSemicontinuous_regularizedCost
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) :
    LowerSemicontinuous (H.regularizedCost first last hle T B u v p) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro A
  cases A using WithTop.recTopCoe with
  | top => simpa only [preimage_univ, Iic_top] using isClosed_univ
  | coe A => exact H.isClosed_regularizedCost_sublevel first last hle T B u v hupper hscalar p A

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

end

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Interval BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe uHistoryCostLsc

theorem lowerSemicontinuous_regularizedC1Cost_past_endpoint
    (H : ObservedHistory.{uHistoryCostLsc})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hpast : T - v ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ r ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) x)
    (p : (H.stage last).Carrier) :
    LowerSemicontinuous (fun q => H.regularizedC1Cost first last hle T u v p q) := by
  classical
  let : TopologicalSpace.MetrizableSpace (H.stage first).Carrier :=
    Manifold.metrizableSpace ThreeModel (H.stage first).Carrier
  have hupperIcc : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro bound
  cases bound using WithTop.recTopCoe with
  | top => simpa only [Iic_top, preimage_univ] using (isClosed_univ : IsClosed (univ : Set (H.stage first).Carrier))
  | coe bound =>
    apply IsSeqClosed.isClosed
    intro qseq q hqseq hq
    have hfinite (n : ℕ) : H.regularizedC1Cost first last hle T u v p (qseq n) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (hqseq n)
    choose alpha halpha hint hstart hend hnodes hminimum using fun n =>
      H.exists_regularizedC1Cost_minimizer_of_ne_top first last hle T B u v
        hupper hscalar p (qseq n) (hfinite n)
    let action (n : ℕ) := ∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (alpha n j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)
    have hmember (n : ℕ) : action n ∈ H.regularizedC1ActionValues first last hle T u v p (qseq n) :=
      ⟨hu, huv, hupperIcc, hpast, alpha n, halpha n, hint n, hstart n, hend n, hnodes n, rfl⟩
    have hbound (n : ℕ) : action n ∈ Icc (-(2 * B / 3) * (v ^ 3 - u ^ 3)) bound := by
      refine ⟨H.regularizedC1ActionValues_ge_of_scalar_lower first last hle T u v B
        hscalar p (qseq n) (hmember n), ?_⟩
      exact WithTop.coe_le_coe.mp ((hminimum n).trans_le (hqseq n))
    obtain ⟨ell, hell, phi, hphi, haction⟩ := isCompact_Icc.tendsto_subseq hbound
    have hendLimit : Tendsto (fun n => alpha (phi n) ⟨first, le_rfl, hle⟩ v) atTop (𝓝 q) := by
      simpa only [hend, Function.comp_def] using hq.comp hphi.tendsto_atTop
    obtain ⟨_, gamma, _, _, _, hgammaAC, hgammaInt, hgammaU, hgammaV, hgammaNodes, hgammaAction⟩ :=
      H.exists_subsequence_sum_stageRegularizedAction_le_of_tendsto_action_of_tendsto_endpoint
        first last hle hu huv hupper hpast p q bound B ell (fun n => alpha (phi n))
        (fun n j => (halpha (phi n) j).contMDiffOn) (fun n => hint (phi n))
        (fun n => hstart (phi n)) hendLimit (fun n => hnodes (phi n))
        (fun n j r hr => hscalar j r hr (alpha (phi n) j r))
        (fun n => (hbound (phi n)).2) haction
    have hext := H.regularizedExtendedAction_eq_sum_action first last hu huv hupperIcc hpast
      gamma hgammaInt (fun j => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact hscalar j r hr (gamma j r))
    have hgammaMember : H.regularizedExtendedAction first last T B u v gamma ∈
        H.regularizedActionValues first last hle T B u v p q :=
      ⟨hu, huv, hupperIcc, hpast, gamma, hgammaAC, hgammaU, hgammaV, hgammaNodes, rfl⟩
    change H.regularizedC1Cost first last hle T u v p q ≤ (bound : WithTop ℝ)
    rw [← H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar p q]
    refine (H.regularizedCost_le_of_competitor first last hle T B u v p q hgammaMember).trans ?_
    rw [hext]
    exact WithTop.coe_le_coe.mpr (hgammaAction.trans hell.2)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/EndpointSemicontinuity.lean ======
