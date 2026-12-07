-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/Constant.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Joining.lean, DifferentialGeometry/Topology/Order/Semicontinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/TimeContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryPoleAction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/MinimumTime.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Metric.Family.QuadraticBounds
import Submission.DG.Geometry.Metric.Distance.LocalBall
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalAction
import Submission.DG.Analysis.Calculus.Manifold.AbsolutelyContinuous
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Lift
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Density
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPartition
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Mathlib.Topology.Order.ProjIcc
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Minimum.Continuation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.WeakBarrier
import Submission.DG.Analysis.Calculus.UpperSupport.Monotonicity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/Constant.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Interval
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem lRegularizedAction_const_le_of_scalar_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (p : M) {v C : ℝ} (hv : 0 ≤ v)
    (htime : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ D.carrier)
    (hupper : ∀ t ∈ Icc 0 v, S.scalar (T - t ^ 2) p ≤ C) :
    lRegularizedAction S T (fun _ => p) 0 v ≤ 2 * C * v ^ 3 / 3 := by
  have hcont : ContinuousOn (fun t : ℝ => S.scalar (T - t ^ 2) p) (Icc 0 v) := by
    have hc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) (D.carrier ×ˢ univ) :=
      hS.scalarCont
    have hmap : ContinuousOn (fun t : ℝ => (T - t ^ 2, p)) (Icc 0 v) :=
      (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn.prodMk continuousOn_const
    have hh := hc.comp hmap (fun t ht => ⟨htime t ht, mem_univ _⟩)
    exact hh
  have hleft : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2 * S.scalar (T - t ^ 2) p)
      volume 0 v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv]
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).mul hcont
  have hright : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2 * C) volume 0 v :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t ^ 2 * C)).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on hv hleft hright
    (fun t ht => mul_le_mul_of_nonneg_left (hupper t ht) (by positivity))
  have hint : (∫ t in (0 : ℝ)..v, 2 * t ^ 2 * C) = 2 * C * v ^ 3 / 3 := by
    simp_rw [mul_right_comm (2 : ℝ) _ C]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [lRegularizedAction_const, ← hint]
  exact hle

theorem exists_lRegularizedAction_const_lt_at_regular_time
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (s : ℝ) (p : M) (hs : s ∈ D.regular) {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ Ioo 0 ε,
      (∀ t ∈ Icc 0 v, s + v ^ 2 / 2 - t ^ 2 ∈ D.regular) ∧
      lRegularizedAction S (s + v ^ 2 / 2) (fun _ => p) 0 v <
        μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 := by
  have hsc : ContinuousOn (fun t : ℝ => S.scalar t p) D.carrier := by
    have hc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) (D.carrier ×ˢ univ) :=
      hS.scalarCont
    have hmap : ContinuousOn (fun t : ℝ => (t, p)) D.carrier :=
      continuous_id.continuousOn.prodMk continuousOn_const
    have hh := hc.comp hmap (fun _ ht => ⟨ht, mem_univ _⟩)
    exact hh
  have hcar : D.carrier ∈ 𝓝 s :=
    Filter.mem_of_superset (D.regular_isOpen.mem_nhds hs) D.regular_subset
  have hnear : {t : ℝ | t ∈ D.regular ∧ S.scalar t p < S.scalar s p + 1} ∈ 𝓝 s :=
    Filter.inter_mem (D.regular_isOpen.mem_nhds hs)
      ((hsc.continuousAt hcar).eventually (Iio_mem_nhds (by linarith : S.scalar s p < S.scalar s p + 1)))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  let C := S.scalar s p + 1
  have hpos : 0 < μ * r ^ 2 := mul_pos hμ (sq_pos_of_pos hr)
  have hpoly : ContinuousAt (fun v : ℝ => (4 * C / 3 + 4 * B) * v ^ 4) 0 := by fun_prop
  have hsmall : {v : ℝ | (4 * C / 3 + 4 * B) * v ^ 4 < μ * r ^ 2} ∈ 𝓝 0 := by
    exact hpoly.eventually (Iio_mem_nhds (by simpa only [zero_pow (by norm_num : 4 ≠ 0), mul_zero] using hpos))
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨min ε₀ (min δ 1), lt_min hε₀ (lt_min hδ zero_lt_one), ?_⟩
  intro v hv
  have hvε : v < ε₀ := hv.2.trans_le (min_le_left _ _)
  have hvδ : v < δ := hv.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvone : v < 1 := hv.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hclock (t : ℝ) (ht : t ∈ Icc 0 v) :
      s + v ^ 2 / 2 - t ^ 2 ∈ D.regular ∧ S.scalar (s + v ^ 2 / 2 - t ^ 2) p < C := by
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ht2 : t ^ 2 ≤ v ^ 2 := (sq_le_sq₀ ht.1 hv.1.le).mpr ht.2
    have hv2 : v ^ 2 ≤ v := by nlinarith [hv.1]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg v]
  refine ⟨fun t ht => (hclock t ht).1, ?_⟩
  have hact := lRegularizedAction_const_le_of_scalar_le S hS (s + v ^ 2 / 2) p hv.1.le
    (fun t ht => D.regular_subset (hclock t ht).1) (fun t ht => (hclock t ht).2.le)
  have hp : (4 * C / 3 + 4 * B) * v ^ 4 < μ * r ^ 2 := hε₀sub (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv.1] using hvε)
  apply hact.trans_lt
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_div_iff₀ (mul_pos (by norm_num) hv.1 : 0 < 2 * v)).mpr
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private theorem exists_scalar_upper_on_compact_backward_clock
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T bmax : ℝ) (x : M)
    (hclock : ∀ s ∈ Icc 0 bmax, T - s ^ 2 ∈ D.carrier) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 bmax, S.scalar (T - s ^ 2) x ≤ C := by
  have hcont : ContinuousOn (fun s : ℝ => S.scalar (T - s ^ 2) x) (Icc 0 bmax) := by
    have hc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) (D.carrier ×ˢ univ) :=
      hS.scalarCont
    have hmap : ContinuousOn (fun s : ℝ => (T - s ^ 2, x)) (Icc 0 bmax) :=
      (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn.prodMk continuousOn_const
    exact hc.comp (f := fun s : ℝ => (T - s ^ 2, x)) hmap
      (fun s hs => ⟨hclock s hs, mem_univ x⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  exact ⟨C, fun s hs => hC ⟨s, hs, rfl⟩⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lRegularizedAction_const_lt_compact_barrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T B : ℝ) {bmax : ℝ} (hbmax : 0 < bmax)
    (hclock : ∀ s ∈ Icc 0 bmax, T - s ^ 2 ∈ D.carrier)
    (x : M) (K : Set M) (hK : IsCompact K) (hx : x ∈ interior K) :
    ∃ μ r δ : ℝ, 0 < μ ∧ 0 < r ∧ 0 < δ ∧ δ ≤ bmax ∧
      (∀ s ∈ Icc 0 bmax, ∀ z ∈ K, ∀ w : TangentSpace I z,
        μ * (S.base.metric T).inner z w w ≤ (S.base.metric (T - s ^ 2)).inner z w w) ∧
      (∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf (S.base.metric T) x z) ∧
      ∀ b ∈ Ioc 0 δ,
        lRegularizedAction S T (fun _ => x) 0 b <
          μ * r ^ 2 / (2 * b) - (2 * B / 3) * b ^ 3 ∧
        2 * b * lRegularizedAction S T (fun _ => x) 0 b - 6 * b ^ 2 < 0 := by
  let J : Set ℝ := (fun s : ℝ => T - s ^ 2) '' Icc 0 bmax
  have hJ : IsCompact J := isCompact_Icc.image (continuous_const.fun_sub (continuous_id.fun_pow 2))
  have hJD : J ⊆ D.carrier := by rintro _ ⟨s, hs, rfl⟩; exact hclock s hs
  obtain ⟨μ, hμ, hmetric⟩ := hS.smoothMetric.metric_lower_on_compact_time hJ hJD hK (S.base.metric T)
  obtain ⟨r, hr, hball⟩ := exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
    (S.base.metric T) x (isOpen_interior.mem_nhds hx)
  have hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf (S.base.metric T) x z := by
    intro z hz
    by_contra hnot
    exact hz.2 (hball (le_of_lt (lt_of_not_ge hnot)))
  obtain ⟨C, hscalar⟩ := exists_scalar_upper_on_compact_backward_clock S hS T bmax x hclock
  have hpoly : ContinuousAt (fun b : ℝ => (4 * C / 3 + 4 * B / 3) * b ^ 4) 0 := by fun_prop
  have hpoly' : ContinuousAt (fun b : ℝ => (4 * C / 3) * b ^ 2) 0 := by fun_prop
  have hpos : 0 < μ * r ^ 2 := mul_pos hμ (sq_pos_of_pos hr)
  have hsmall : {b : ℝ | (4 * C / 3 + 4 * B / 3) * b ^ 4 < μ * r ^ 2 ∧
      (4 * C / 3) * b ^ 2 < 6} ∈ 𝓝 0 :=
    Filter.inter_mem
      (hpoly.eventually (Iio_mem_nhds (by simpa only [zero_pow (by norm_num : 4 ≠ 0), mul_zero] using hpos :
        (4 * C / 3 + 4 * B / 3) * (0 : ℝ) ^ 4 < μ * r ^ 2)))
      (hpoly'.eventually (Iio_mem_nhds (by norm_num : (4 * C / 3) * (0 : ℝ) ^ 2 < 6)))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let δ := min bmax (ε / 2)
  have hδ : 0 < δ := lt_min hbmax (half_pos hε)
  refine ⟨μ, r, δ, hμ, hr, hδ, min_le_left _ _,
    (fun s hs z hz w => hmetric (T - s ^ 2) ⟨s, hs, rfl⟩ z hz w), hfront, ?_⟩
  intro b hb
  have hbbmax : b ≤ bmax := hb.2.trans (min_le_left _ _)
  have hbε : b < ε := (hb.2.trans (min_le_right _ _)).trans_lt (by linarith)
  have hpol := hεsub (show b ∈ Metric.ball 0 ε from by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb.1] using hbε)
  have hact := lRegularizedAction_const_le_of_scalar_le S hS T x hb.1.le
    (fun s hs => hclock s ⟨hs.1, hs.2.trans hbbmax⟩)
    (fun s hs => hscalar s ⟨hs.1, hs.2.trans hbbmax⟩)
  constructor
  · apply hact.trans_lt
    apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ (mul_pos (by norm_num) hb.1 : 0 < 2 * b)).mpr
    nlinarith [hpol.1]
  · have hp := mul_lt_mul_of_pos_right hpol.2 (sq_pos_of_pos hb.1)
    have hh := mul_le_mul_of_nonneg_left hact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb.1.le)
    nlinarith

theorem exists_pos_lRegularizedAction_const_lt_linear
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) {bmax : ℝ} (hbmax : 0 < bmax)
    (hclock : ∀ s ∈ Icc 0 bmax, T - s ^ 2 ∈ D.carrier)
    (x : M) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧ ∀ b ∈ Ioc 0 δ,
      lRegularizedAction S T (fun _ => x) 0 b < c * b := by
  obtain ⟨C, hscalar⟩ := exists_scalar_upper_on_compact_backward_clock S hS T bmax x hclock
  have hpoly : ContinuousAt (fun b : ℝ => 2 * C * b ^ 2 / 3) 0 := by fun_prop
  have hsmall : {b : ℝ | 2 * C * b ^ 2 / 3 < c} ∈ 𝓝 0 :=
    hpoly.eventually (Iio_mem_nhds (by simpa only [zero_pow two_ne_zero, mul_zero, zero_div] using hc))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨min bmax (ε / 2), lt_min hbmax (half_pos hε), min_le_left _ _, ?_⟩
  intro b hb
  have hbbmax : b ≤ bmax := hb.2.trans (min_le_left _ _)
  have hbε : b < ε := (hb.2.trans (min_le_right _ _)).trans_lt (by linarith)
  have hbound : 2 * C * b ^ 2 / 3 < c := hεsub (show b ∈ Metric.ball 0 ε from by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb.1] using hbε)
  have hact := lRegularizedAction_const_le_of_scalar_le S hS T x hb.1.le
    (fun s hs => hclock s ⟨hs.1, hs.2.trans hbbmax⟩)
    (fun s hs => hscalar s ⟨hs.1, hs.2.trans hbbmax⟩)
  apply hact.trans_lt
  convert mul_lt_mul_of_pos_right hbound hb.1 using 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/Constant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Joining.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u})

private theorem regularizedStageEnd_eq_of_same_stage
    {first last : Fin (H.eventCount + 1)} {T w v : ℝ}
    (hw : T - w ^ 2 ∈ H.stageDomain first) (hv : T - v ^ 2 ∈ H.stageDomain first)
    (k : H.StageInterval first last) (hk : k.val ≠ first) :
    H.regularizedStageEnd T v k.val = H.regularizedStageEnd T w k.val := by
  have hfk : first < k.val := lt_of_le_of_ne k.property.1 (Ne.symm hk)
  have htime : H.stageEndTime first ≤ H.time k.val := by
    cases first using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hfk)
    | cast i =>
      rw [H.stageEndTime_castSucc]
      exact H.time_strictMono.monotone (show i.succ ≤ k.val from hfk)
  have hwk := (H.le_stageEndTime_of_mem_stageDomain hw).trans htime
  have hvk := (H.le_stageEndTime_of_mem_stageDomain hv).trans htime
  simp only [regularizedStageEnd, max_eq_right hwk, max_eq_right hvk]

private theorem exists_regularizedC1ActionValues_of_first_stage_replacement
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T u w v Anew B : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hwv : w ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hw : T - w ^ 2 ∈ H.stageDomain first) (hv : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (α : (k : H.StageInterval first last) → ℝ → (H.stage k.val).Carrier)
    (hα : ∀ k, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α k))
    (hint : ∀ k, IntervalIntegrable (H.stageRegularizedLagrangian k.val T (α k)) volume
      (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T w k.val))
    (hp : α ⟨last, hle, le_rfl⟩ u = p)
    (hnode : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))
    (hsum : (∑ k : H.StageInterval first last, H.stageRegularizedAction k.val T (α k)
      (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T w k.val)) = Anew)
    (γ : ℝ → (H.stage first).Carrier) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ)
    (hγint : IntervalIntegrable (H.stageRegularizedLagrangian first T γ) volume
      (H.regularizedStageStart T u first) v)
    (hγstart : γ (H.regularizedStageStart T u first) =
      α ⟨first, le_rfl, hle⟩ (H.regularizedStageStart T u first))
    (hγend : γ v = q)
    (hγact : H.stageRegularizedAction first T γ (H.regularizedStageStart T u first) v ≤
      H.stageRegularizedAction first T (α ⟨first, le_rfl, hle⟩) (H.regularizedStageStart T u first) w + B) :
    ∃ A : ℝ, A ∈ H.regularizedC1ActionValues first last hle T u v p q ∧ A ≤ Anew + B := by
  classical
  let k₀ : H.StageInterval first last := ⟨first, le_rfl, hle⟩
  let β := Function.update α k₀ γ
  have hβ₀ : β k₀ = γ := Function.update_self _ _ _
  have hβother (k : H.StageInterval first last) (hk : k ≠ k₀) : β k = α k :=
    Function.update_of_ne hk _ _
  have hfirstendw : H.regularizedStageEnd T w first = w :=
    H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huw) hw
  have hfirstendv : H.regularizedStageEnd T v first = v :=
    H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans (huw.trans hwv)) hv
  have hend (k : H.StageInterval first last) (hk : k ≠ k₀) :
      H.regularizedStageEnd T v k.val = H.regularizedStageEnd T w k.val :=
    H.regularizedStageEnd_eq_of_same_stage hw hv k (fun h => hk (Subtype.ext h))
  let Aval := ∑ k : H.StageInterval first last, H.stageRegularizedAction k.val T (β k)
    (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)
  refine ⟨Aval, ⟨hu, huw.trans hwv, hupper, hv, β, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · intro k
    by_cases hk : k = k₀
    · subst k; rw [hβ₀]; exact hγ
    · rw [hβother k hk]; exact hα k
  · intro k
    by_cases hk : k = k₀
    · subst k; rw [hβ₀]; simpa only [k₀, hfirstendv] using hγint
    · rw [hβother k hk, hend k hk]; exact hint k
  · by_cases he : first = last
    · subst last
      have hs : H.regularizedStageStart T u first = u := H.regularizedStageStart_eq_of_mem_Icc hu hupper
      have hk : (⟨first, hle, le_rfl⟩ : H.StageInterval first first) = k₀ := rfl
      change β k₀ u = p
      rw [hβ₀, ← hs]
      exact hγstart.trans (by simpa only [hs] using hp)
    · rw [hβother _ (by intro h; exact he (congrArg Subtype.val h).symm)]
      exact hp
  · rw [hβ₀]
    exact hγend
  · intro i hf hl
    obtain ⟨z, hzold, hznew⟩ := hnode i hf hl
    refine ⟨z, ?_, ?_⟩
    · by_cases hif : i.castSucc = first
      · subst first
        change z.val.val = β k₀ (Real.sqrt (T - H.time i.succ))
        rw [hβ₀]
        have hs : H.regularizedStageStart T u i.castSucc = Real.sqrt (T - H.time i.succ) :=
          H.regularizedStageStart_castSucc_eq_event_clock hupper i hl
        rw [← hs, hγstart]
        simpa only [k₀, ← hs] using hzold
      · rw [hβother _ (fun h => hif (congrArg Subtype.val h))]
        exact hzold
    · rw [hβother _ (by
        intro h
        have hh : i.succ = first := congrArg Subtype.val h
        exact (not_lt_of_ge (hh ▸ hf)) i.castSucc_lt_succ)]
      exact hznew
  · let fnew := fun k : H.StageInterval first last => H.stageRegularizedAction k.val T (β k)
      (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)
    let fold := fun k : H.StageInterval first last => H.stageRegularizedAction k.val T (α k)
      (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T w k.val)
    have hpoint : ∀ k, fnew k ≤ fold k + if k = k₀ then B else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst k; simp only [fnew, fold, hβ₀, k₀, hfirstendv, hfirstendw, ite_true]; exact hγact
      · simp only [fnew, fold, hβother k hk, hend k hk, ite_eq_right hk, add_zero, le_refl]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpoint k)
    rw [Finset.sum_add_distrib] at hh
    have hBsum : (∑ k : H.StageInterval first last, if k = k₀ then B else 0) = B := by simp
    rw [hBsum] at hh
    exact hh.trans_eq (congrArg (fun z => z + B) hsum)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem TerminalLimitMetric.exists_contMDiff_action_join_lt
    (L : G.TerminalLimitMetric) {T u w v : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hwv : w < v)
    (hupper : T - u ^ 2 ≤ s) (hlower : a ≤ T - v ^ 2)
    (α β : ℝ → P.Carrier) (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β) (hnode : α w = β w)
    (hterminal : T - u ^ 2 = s → α u ∈ G.terminalRegularOpen)
    (hαint : IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume u w)
    (hβint : IntervalIntegrable (lRegularizedLagrangian G.flow T β) volume w v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → P.Carrier, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ ∧ γ u = α u ∧ γ v = β v ∧
      IntervalIntegrable (lRegularizedLagrangian G.flow T γ) volume u v ∧
      lRegularizedAction G.flow T γ u v <
        lRegularizedAction G.flow T α u w + lRegularizedAction G.flow T β w v + ε := by
  have huv : u < v := huw.trans_lt hwv
  let : SecondCountableTopology P.Carrier := ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  let : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace ThreeModel P.Carrier
  let : MetricSpace P.Carrier := TopologicalSpace.metrizableSpaceMetric P.Carrier
  rcases lt_or_eq_of_le hupper with hupper | hTu
  · have hclock (t : ℝ) (ht : t ∈ Icc u v) : T - t ^ 2 ∈ (RealTimeInterval.closedOpen a s G.lt).carrier := by
      change a ≤ T - t ^ 2 ∧ T - t ^ 2 < s
      constructor
      · nlinarith [sq_le_sq₀ (hu.trans ht.1) (hu.trans huv.le) |>.2 ht.2]
      · nlinarith [sq_le_sq₀ hu (hu.trans ht.1) |>.2 ht.1]
    obtain ⟨γ, hγ, hγu, hγv, hact⟩ := exists_lRegularizedAction_join_lt_on_carrier_of_contMDiff
      G.flow G.equation.smoothMetric ⟨G.equation.scalarCont⟩ T u w v huw hwv.le α β hα hβ hnode hclock hε
    have hc := lRegularizedLagrangian_continuousOn_carrier G.flow G.equation γ hγ
    exact ⟨γ, hγ, hγu, hγv,
      (hc.comp (f := fun r : ℝ => (T, r)) (continuous_const.prodMk continuous_id).continuousOn hclock).intervalIntegrable_of_Icc huv.le,
      hact⟩
  · let η := (Iic w).piecewise α β
    have hηac : Manifold.absolutelyContinuousOnInterval ThreeModel η u v := by
      apply Manifold.absolutelyContinuousOnInterval_piecewise_Iic
        (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hα.contMDiffOn)
        (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hβ.contMDiffOn) huw hwv.le hnode
    have hleft : EqOn (lRegularizedLagrangian G.flow T η) (lRegularizedLagrangian G.flow T α) (uIoo u w) := by
      intro t ht
      rw [uIoo_of_le huw] at ht
      have he : η =ᶠ[𝓝 t] α := by
        filter_upwards [Iio_mem_nhds ht.2] with z hz
        exact ite_eq_left (show z ≤ w from (show z < w from hz).le)
      have hv := he.self_of_nhds
      have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel)
      unfold lRegularizedLagrangian lVelocity
      rw [hd, hv]
      rfl
    have hright : EqOn (lRegularizedLagrangian G.flow T η) (lRegularizedLagrangian G.flow T β) (uIoo w v) := by
      intro t ht
      rw [uIoo_of_le hwv.le] at ht
      have he : η =ᶠ[𝓝 t] β := by
        filter_upwards [Ioi_mem_nhds ht.1] with z hz
        exact ite_eq_right (not_le.mpr (show w < z from hz))
      have hv := he.self_of_nhds
      have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel)
      unfold lRegularizedLagrangian lVelocity
      rw [hd, hv]
      rfl
    have hintLeft := hαint.congr_uIoo hleft.symm
    have hintRight := hβint.congr_uIoo hright.symm
    have hηu : η u = α u := ite_eq_left huw
    have hηv : η v = β v := ite_eq_right (not_le.mpr hwv)
    obtain ⟨γ, hγ, hγu, hγv, hγint, hact⟩ :=
      L.exists_contMDiff_action_lt_of_terminal_curve hu huv hTu hlower hηac
        (hηu ▸ hterminal hTu) (hintLeft.trans hintRight) hε
    refine ⟨γ, hγ, hγu.trans hηu, hγv.trans hηv, hγint, ?_⟩
    have hsplit := lRegularizedAction_add G.flow T η u w v hintLeft hintRight
    have hleftAct : lRegularizedAction G.flow T η u w = lRegularizedAction G.flow T α u w :=
      intervalIntegral.integral_congr_uIoo hleft
    have hrightAct : lRegularizedAction G.flow T η w v = lRegularizedAction G.flow T β w v :=
      intervalIntegral.integral_congr_uIoo hright
    rw [← hsplit, hleftAct, hrightAct] at hact
    exact hact

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u})

private theorem regularizedStageStart_time
    (T u : ℝ) (j : Fin (H.eventCount + 1)) :
    T - (H.regularizedStageStart T u j) ^ 2 = min (T - u ^ 2) (H.stageEndTime j) := by
  rw [regularizedStageStart, Real.sq_sqrt]
  · ring
  · have := min_le_left (T - u ^ 2) (H.stageEndTime j)
    nlinarith [sq_nonneg u]

theorem exists_regularizedC1ActionValues_join_same_stage
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T u w v Anew ε : ℝ} (hwv : w < v) (hε : 0 < ε)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (y q : (H.stage first).Carrier)
    (hnew : Anew ∈ H.regularizedC1ActionValues first last hle T u w p y)
    (β : ℝ → (H.stage first).Carrier) (hβ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β)
    (hβw : β w = y) (hβv : β v = q)
    (hβint : IntervalIntegrable (H.stageRegularizedLagrangian first T β) volume w v) :
    ∃ A : ℝ, A ∈ H.regularizedC1ActionValues first last hle T u v p q ∧
      A ≤ Anew + H.stageRegularizedAction first T β w v + ε := by
  classical
  obtain ⟨hu, huw, huppercc, hmiddle, α, hα, hint, hp, hy, hnode, hsum⟩ := hnew
  let k₀ : H.StageInterval first last := ⟨first, le_rfl, hle⟩
  let a₀ := H.regularizedStageStart T u first
  have hab : a₀ ≤ w := (H.regularizedStage_bounds hu huw huppercc hmiddle k₀).2.1.trans_eq
    (H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huw) hmiddle)
  have ha₀ : 0 ≤ a₀ := Real.sqrt_nonneg _
  have halphaInt : IntervalIntegrable (H.stageRegularizedLagrangian first T (α k₀)) volume a₀ w := by
    simpa only [k₀, H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huw) hmiddle] using hint k₀
  have hmatch : α k₀ w = β w := hy.trans hβw.symm
  have hjoin : ∃ γ : ℝ → (H.stage first).Carrier,
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ ∧ γ a₀ = α k₀ a₀ ∧ γ v = β v ∧
      IntervalIntegrable (H.stageRegularizedLagrangian first T γ) volume a₀ v ∧
      H.stageRegularizedAction first T γ a₀ v <
        H.stageRegularizedAction first T (α k₀) a₀ w + H.stageRegularizedAction first T β w v + ε := by
    cases first using Fin.lastCases with
    | cast i =>
      have hterminal : T - a₀ ^ 2 = H.time i.succ → α k₀ a₀ ∈ (H.event i).incoming.terminalRegularOpen := by
        intro hterm
        by_cases he : i.castSucc = last
        · subst last
          have hs : a₀ = u := H.regularizedStageStart_eq_of_mem_Icc hu huppercc
          have hstrict : T - u ^ 2 < H.time i.succ := by
            have hh : T - u ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
              simpa only [stageDomain, Fin.lastCases_castSucc] using hupper
            exact hh.2
          exact False.elim ((not_lt_of_ge (by rw [← hterm, hs])) hstrict)
        · have hi : i.succ ≤ last := by
            exact Nat.succ_le_of_lt (show i.val < last.val from (show i.castSucc < last from lt_of_le_of_ne hle he))
          obtain ⟨z, hz, _⟩ := hnode i le_rfl hi
          have hs : a₀ = Real.sqrt (T - H.time i.succ) :=
            H.regularizedStageStart_castSucc_eq_event_clock huppercc i hi
          have hzreg := (H.event i).oldTerminal z |>.property
          rw [(H.event i).oldTerminal_eq] at hzreg
          simpa only [k₀, hs, hz] using hzreg
      have htimeupper : T - a₀ ^ 2 ≤ H.time i.succ := by
        dsimp only [a₀]
        rw [H.regularizedStageStart_time, H.stageEndTime_castSucc]
        exact min_le_right _ _
      have htimelower : H.time i.castSucc ≤ T - v ^ 2 := H.time_le_of_mem_stageDomain hlower
      obtain ⟨γ,hγ,hγa,hγv,hγint,hact⟩ := (H.event i).terminal.exists_contMDiff_action_join_lt
        ha₀ hab hwv htimeupper htimelower (α k₀) β (hα k₀) hβ hmatch hterminal
        (by simpa only [funext (H.stageRegularizedLagrangian_castSucc i T _)] using halphaInt)
        (by simpa only [funext (H.stageRegularizedLagrangian_castSucc i T _)] using hβint) hε
      exact ⟨γ,hγ,hγa,hγv,by simpa only [funext (H.stageRegularizedLagrangian_castSucc i T _)] using hγint,
        by simpa only [H.stageRegularizedAction_castSucc] using hact⟩
    | last =>
      have hlast : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) hle
      subst last
      have haeq : a₀ = u := H.regularizedStageStart_eq_of_mem_Icc hu huppercc
      have hTv : H.time (Fin.last H.eventCount) ≤ T - v ^ 2 := H.time_le_of_mem_stageDomain hlower
      have hfinal : H.time (Fin.last H.eventCount) < H.horizon := by
        have hTu := H.le_stageEndTime_of_mem_stageDomain hupper
        rw [H.stageEndTime_last] at hTu
        have huv : u < v := huw.trans_lt hwv
        nlinarith [sq_lt_sq₀ hu (hu.trans huv.le) |>.2 huv]
      let : SecondCountableTopology (H.stage (Fin.last H.eventCount)).Carrier :=
        ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace _
      let : TopologicalSpace.MetrizableSpace (H.stage (Fin.last H.eventCount)).Carrier :=
        Manifold.metrizableSpace ThreeModel _
      let : MetricSpace (H.stage (Fin.last H.eventCount)).Carrier := TopologicalSpace.metrizableSpaceMetric _
      have hclock (t : ℝ) (ht : t ∈ Icc a₀ v) :
          T - t ^ 2 ∈ (RealTimeInterval.closed (H.time (Fin.last H.eventCount)) H.horizon hfinal.le).carrier := by
        rw [haeq] at ht
        have hTu := H.le_stageEndTime_of_mem_stageDomain hupper
        rw [H.stageEndTime_last] at hTu
        constructor <;> nlinarith [sq_le_sq₀ (hu.trans ht.1) (hu.trans (huw.trans hwv.le)) |>.2 ht.2,
          sq_le_sq₀ hu (hu.trans ht.1) |>.2 ht.1]
      obtain ⟨γ,hγ,hγa,hγv,hact⟩ := exists_lRegularizedAction_join_lt_on_carrier_of_contMDiff
        (H.finalSlab hfinal).flow (H.finalSlab hfinal).equation.smoothMetric
        ⟨(H.finalSlab hfinal).equation.scalarCont⟩ T a₀ w v hab hwv.le
        (α k₀) β (hα k₀) hβ hmatch hclock hε
      have hc := lRegularizedLagrangian_continuousOn_carrier (H.finalSlab hfinal).flow
        (H.finalSlab hfinal).equation γ hγ
      have hi : IntervalIntegrable (lRegularizedLagrangian (H.finalSlab hfinal).flow T γ) volume a₀ v :=
        (hc.comp (f := fun r : ℝ => (T,r))
        (continuous_const.prodMk continuous_id).continuousOn hclock).intervalIntegrable_of_Icc (hab.trans hwv.le)
      exact ⟨γ,hγ,hγa,hγv,by simpa only [funext (H.stageRegularizedLagrangian_last hfinal T γ)] using hi,
        by simpa only [H.stageRegularizedAction_last hfinal] using hact⟩
  obtain ⟨γ,hγ,hγstart,hγend,hγint,hγact⟩ := hjoin
  obtain ⟨A,hA,hAbound⟩ := H.exists_regularizedC1ActionValues_of_first_stage_replacement first last hle
    (B := H.stageRegularizedAction first T β w v + ε)
    hu huw hwv.le huppercc hmiddle hlower p q α hα hint hp hnode hsum γ hγ hγint hγstart
    (hγend.trans hβv) (by linarith only [hγact.le])
  exact ⟨A,hA,by linarith only [hAbound]⟩

theorem exists_regularizedC1ActionValues_join
    (first middle last : Fin (H.eventCount + 1)) (hfm : first ≤ middle) (hml : middle ≤ last)
    {T u w v Anew Aold ε : ℝ} (hwv : w < v) (hε : 0 < ε)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hmiddle : T - w ^ 2 ∈ Ioo (H.time middle) (H.stageEndTime middle))
    (p : (H.stage last).Carrier) (y : (H.stage middle).Carrier) (q : (H.stage first).Carrier)
    (hnew : Anew ∈ H.regularizedC1ActionValues middle last hml T u w p y)
    (hold : Aold ∈ H.regularizedC1ActionValues first middle hfm T w v y q) :
    ∃ A : ℝ, A ∈ H.regularizedC1ActionValues first last (hfm.trans hml) T u v p q ∧
      A ≤ Anew + Aold + ε := by
  have hu := hnew.1
  have huw := hnew.2.1
  have huppercc := hnew.2.2.1
  have hlower := hold.2.2.2.1
  by_cases hsame : first = middle
  · subst middle
    obtain ⟨_, _, _, _, β, hβ, hβint, hβw, hβv, hβact⟩ :=
      (H.mem_regularizedC1ActionValues_self first y q).mp hold
    obtain ⟨A,hA,hbound⟩ := H.exists_regularizedC1ActionValues_join_same_stage first last hml hwv hε
      hupper hlower p y q hnew β hβ hβw hβv hβint
    exact ⟨A,hA,by rw [hβact] at hbound; exact hbound⟩
  · have hfmlt : first < middle := lt_of_le_of_ne hfm hsame
    cases middle using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le first)) hfmlt)
    | succ i =>
      have hfi : first ≤ i.castSucc := by
        change first.val ≤ i.val
        exact Nat.lt_succ_iff.mp hfmlt
      obtain ⟨z,Alo,Ahi,hlo,hhi,hsum⟩ :=
        (H.mem_regularizedC1ActionValues_split_at_event hfm i hfi le_rfl hold.1 hold.2.1
          hold.2.2.1 hlower y q).mp hold
      obtain ⟨_, _, _, _, β, hβ, hβint, hβw, hβend, hβact⟩ :=
        (H.mem_regularizedC1ActionValues_self i.succ y ((H.event i).oldOutput z)).mp hhi
      have hw0 : 0 ≤ w := hu.trans huw
      have hwt : w < Real.sqrt (T - H.time i.succ) := by
        apply (Real.lt_sqrt hw0).mpr
        linarith [hmiddle.1]
      have hclock : T - (Real.sqrt (T - H.time i.succ)) ^ 2 = H.time i.succ := by
        rw [Real.sq_sqrt]
        · ring
        · linarith [hmiddle.1, sq_nonneg w]
      have hseam : T - (Real.sqrt (T - H.time i.succ)) ^ 2 ∈ H.stageDomain i.succ := by
        rw [hclock]
        exact H.time_mem_stageDomain i.succ
      obtain ⟨Ahi',hhiNew,hbound⟩ := H.exists_regularizedC1ActionValues_join_same_stage i.succ last hml
        hwt hε hupper hseam p y ((H.event i).oldOutput z) hnew β hβ hβw hβend hβint
      rw [hβact] at hbound
      refine ⟨Alo + Ahi', ?_, by linarith only [hbound,hsum]⟩
      apply (H.mem_regularizedC1ActionValues_split_at_event (hfm.trans hml) i hfi
        hml hu (huw.trans hwv.le) huppercc hlower p q).mpr
      exact ⟨z,Alo,Ahi',hlo,hhiNew,rfl⟩

theorem exists_regularizedC1ActionValues_join_common_curve
    {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X]
    (first middle last : Fin (H.eventCount + 1)) (hfm : first ≤ middle) (hml : middle ≤ last)
    {T u w v Anew Aconnector ε : ℝ} (hwv : w < v) (hε : 0 < ε)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hmiddle : T - w ^ 2 ∈ Ioo (H.time middle) (H.stageEndTime middle))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (y : (H.stage middle).Carrier) (q : (H.stage first).Carrier)
    (hnew : Anew ∈ H.regularizedC1ActionValues middle last hml T u w p y)
    (f : (j : H.StageInterval first middle) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ middle), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (htime : ∀ t ∈ Icc w v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first middle,
      ∀ t ∈ Ioo (H.regularizedStageStart T w j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (α : ℝ → X) (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    (hαw : f ⟨middle,hfm,le_rfl⟩ (α w) = y) (hαv : f ⟨first,le_rfl,hfm⟩ (α v) = q)
    (hαact : lRegularizedAction S T α w v ≤ Aconnector) :
    ∃ A : ℝ, A ∈ H.regularizedC1ActionValues first last (hfm.trans hml) T u v p q ∧
      A ≤ Anew + Aconnector + ε := by
  have hw : 0 ≤ w := hnew.1.trans hnew.2.1
  have hold := H.action_mem_regularizedC1ActionValues_of_common_curve first middle hfm
    f hf hcross S hS T hw hwv.le ⟨hmiddle.1.le,hmiddle.2.le⟩ hlower htime hmetric α hα
  rw [hαw,hαv] at hold
  obtain ⟨A,hA,hbound⟩ := H.exists_regularizedC1ActionValues_join first middle last hfm hml
    hwv hε hupper hmiddle p y q hnew hold
  exact ⟨A,hA,by linarith only [hbound,hαact]⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Joining.lean ======

-- ====== begin DifferentialGeometry/Topology/Order/Semicontinuity.lean ======
section


open Set Filter
open scoped Topology

namespace WithTop

theorem lowerSemicontinuousAt_of_continuousWithinAt_Iic_of_monotone_add
    {α : Type*} [TopologicalSpace α] [LinearOrder α]
    {f : α → WithTop ℝ} {g : α → ℝ} {a : α}
    (hmono : Monotone (fun x => f x + (g x : WithTop ℝ)))
    (hleft : ContinuousWithinAt f (Iic a) a) (hg : ContinuousAt g a) :
    LowerSemicontinuousAt f a := by
  intro y hy
  have hleft' := hleft.lowerSemicontinuousWithinAt y hy
  have hyTop : y ≠ ⊤ := ne_top_of_lt hy
  lift y to ℝ using hyTop with y hyval
  obtain ⟨z, hyz, hzf⟩ := exists_between hy
  have hzTop : z ≠ ⊤ := ne_top_of_lt hzf
  lift z to ℝ using hzTop with z hzval
  have hyz' : y < z := WithTop.coe_lt_coe.mp hyz
  have hnear : ∀ᶠ x in 𝓝 a, g x < g a + (z - y) :=
    hg.eventually_lt_const (by linarith)
  have hright : ∀ᶠ x in 𝓝[≥] a, (y : WithTop ℝ) < f x := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hax
    by_cases hfx : f x = ⊤
    · rw [hfx]
      exact WithTop.coe_lt_top y
    · lift f x to ℝ using hfx with m hm
      have hbound := hmono hax
      change f a + (g a : WithTop ℝ) ≤ f x + (g x : WithTop ℝ) at hbound
      rw [← hm] at hbound
      by_contra hnot
      have hmy : m ≤ y := WithTop.coe_le_coe.mp (not_lt.mp hnot)
      have hzm : m + g x < z + g a := by linarith
      have hmid : (m : WithTop ℝ) + (g x : WithTop ℝ) <
          (z : WithTop ℝ) + (g a : WithTop ℝ) := by
        simpa only [← WithTop.coe_add] using WithTop.coe_lt_coe.mpr hzm
      have hlast : (z : WithTop ℝ) + (g a : WithTop ℝ) < f a + (g a : WithTop ℝ) := by
        exact WithTop.add_lt_add_right WithTop.coe_ne_top hzf
      exact (not_lt_of_ge hbound) (hmid.trans hlast)
  rw [← nhdsLE_sup_nhdsGE a]
  exact Filter.eventually_sup.mpr ⟨hleft', hright⟩

end WithTop

variable {X K : Type*} [TopologicalSpace X] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] {f g : X → K} {x : X}

theorem LowerSemicontinuousAt.mul_continuousAt_of_pos
    (hf : LowerSemicontinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < g x) :
    LowerSemicontinuousAt (fun y => f y * g y) x := by
  intro a ha
  obtain ⟨c, hac, hcf⟩ := exists_between ((div_lt_iff₀ hpos).mpr ha)
  have hacg : a < c * g x := (div_lt_iff₀ hpos).mp hac
  have hcg : ContinuousAt (fun y => c * g y) x := continuousAt_const.mul hg
  filter_upwards [hf c hcf, hg.eventually (Ioi_mem_nhds hpos),
    hcg.eventually (Ioi_mem_nhds hacg)] with y hfy hgy hcy
  exact hcy.trans (mul_lt_mul_of_pos_right hfy hgy)
end
-- ====== end DifferentialGeometry/Topology/Order/Semicontinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/TimeContinuity.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval BigOperators NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

private theorem continuousOn_stage_scalar_prod (j : Fin (H.eventCount + 1)) :
    ContinuousOn (fun z : ℝ × (H.stage j).Carrier => metricScalarAt (H.stageMetric j z.1) z.2)
      (H.stageDomain j ×ˢ univ) := by
  cases j using Fin.lastCases with
  | cast i =>
    have hh := (H.event i).incoming.equation.scalarCont
    simpa only [ObservedHistory.stageMetric_castSucc_apply, ObservedHistory.stageDomain,
      Fin.lastCases_castSucc, SolutionOn.scalar, SolutionFamily.scalar,
      RealTimeInterval.closedOpen] using hh
  | last =>
    by_cases h : H.time (Fin.last H.eventCount) < H.horizon
    · have hh := (H.finalSlab h).equation.scalarCont
      simpa only [ObservedHistory.stageMetric_last_of_lt (h := h), ObservedHistory.stageDomain,
        Fin.lastCases_last, SolutionOn.scalar, SolutionFamily.scalar, RealTimeInterval.closed] using hh
    · simp only [ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_right h]
      exact ((metricScalar_smooth (H.initialMetric (Fin.last H.eventCount))).continuous.comp
        continuous_snd).continuousOn

private theorem stage_const_lagrangian_eq
    (j : Fin (H.eventCount + 1)) (T : ℝ) (y : (H.stage j).Carrier) (s : ℝ) :
    H.stageRegularizedLagrangian j T (fun _ => y) s =
      2 * s ^ 2 * metricScalarAt (H.stageMetric j (T - s ^ 2)) y := by
  have hv : lVelocity (I := ThreeModel) (fun _ : ℝ => y) s = 0 := by
    simp only [lVelocity, mfderiv_const]
    rfl
  simp only [stageRegularizedLagrangian, hv, map_zero, mul_zero, zero_add]

theorem exists_uniform_regularizedC1ActionValues_const_extension_le
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T u a b : ℝ)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ Icc a b, ∀ v ∈ Icc a b, w ≤ v →
      ∀ (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) (A : ℝ),
      A ∈ H.regularizedC1ActionValues first last hle T u w p q →
      ∀ ε : ℝ, 0 < ε →
      ∃ A' ∈ H.regularizedC1ActionValues first last hle T u v p q,
        A' ≤ A + C * (v - w) + ε := by
  have hcont : ContinuousOn
      (fun z : ℝ × (H.stage first).Carrier =>
        2 * z.1 ^ 2 * metricScalarAt (H.stageMetric first (T - z.1 ^ 2)) z.2)
      (Icc a b ×ˢ univ) := by
    apply ContinuousOn.fun_mul
    · exact (by fun_prop : Continuous (fun z : ℝ × (H.stage first).Carrier => 2 * z.1 ^ 2)).continuousOn
    · apply (H.continuousOn_stage_scalar_prod first).comp
        (f := fun z : ℝ × (H.stage first).Carrier => (T - z.1 ^ 2, z.2))
        ((by fun_prop : Continuous (fun z : ℝ × (H.stage first).Carrier => (T - z.1 ^ 2, z.2))).continuousOn)
      intro z hz
      exact ⟨hclock z.1 hz.1, mem_univ _⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hcont
  let C := max 0 K
  refine ⟨C, le_max_left _ _, ?_⟩
  intro w hw v hv hwv p q A hA ε hε
  rcases hwv.eq_or_lt with rfl | hwv
  · exact ⟨A, hA, by simp only [sub_self, mul_zero, add_zero]; exact le_add_of_nonneg_right hε.le⟩
  have htail : ContinuousOn (H.stageRegularizedLagrangian first T (fun _ => q)) (Icc w v) := by
    have hh : ContinuousOn
        (fun s => 2 * s ^ 2 * metricScalarAt (H.stageMetric first (T - s ^ 2)) q) (Icc w v) :=
      hcont.comp (f := fun s : ℝ => (s, q)) (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨⟨hw.1.trans hs.1, hs.2.trans hv.2⟩, mem_univ q⟩)
    rw [show H.stageRegularizedLagrangian first T (fun _ => q) =
      (fun s => 2 * s ^ 2 * metricScalarAt (H.stageMetric first (T - s ^ 2)) q) from
        funext (H.stage_const_lagrangian_eq first T q)]
    exact hh
  have hint : IntervalIntegrable (H.stageRegularizedLagrangian first T (fun _ => q)) volume w v :=
    htail.intervalIntegrable_of_Icc hwv.le
  have htailBound : H.stageRegularizedAction first T (fun _ => q) w v ≤ C * (v - w) := by
    have hh := intervalIntegral.integral_mono_on hwv.le hint (intervalIntegrable_const (c := C))
      (fun s hs => by
        rw [H.stage_const_lagrangian_eq]
        exact (hK ⟨(s, q), ⟨⟨hw.1.trans hs.1, hs.2.trans hv.2⟩, mem_univ q⟩, rfl⟩).trans
          (le_max_right _ _))
    simpa only [stageRegularizedAction, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hh
  obtain ⟨A', hA', hbound⟩ := H.exists_regularizedC1ActionValues_join_same_stage first last hle
    hwv hε hupper (hclock v hv) p q q hA (fun _ => q) contMDiff_const rfl rfl hint
  exact ⟨A', hA', hbound.trans (by linarith)⟩

theorem exists_regularizedC1ActionValues_prefix_le
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v A : ℝ}
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hA : A ∈ H.regularizedC1ActionValues first last hle T u v p q)
    (k : H.StageInterval first last) {w : ℝ} (hw : w ∈ Icc u v)
    (hkw : T - w ^ 2 ∈ H.stageDomain k.val) :
    ∃ (y : (H.stage k.val).Carrier) (C : ℝ),
      C ∈ H.regularizedC1ActionValues k.val last k.property.2 T u w p y ∧
        C ≤ A + (2 * B / 3) * (v ^ 3 - w ^ 3) := by
  obtain ⟨hu, huv, hupper, hlower, α, hα, hint, hstart, _, hnodes, hsum⟩ := hA
  let embed : H.StageInterval k.val last → H.StageInterval first last :=
    fun j => ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩
  let β := fun j : H.StageInterval k.val last => α (embed j)
  let C := ∑ j : H.StageInterval k.val last, H.stageRegularizedAction j.val T (β j)
    (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)
  refine ⟨β ⟨k.val, le_rfl, k.property.2⟩ w, C,
    ⟨hu, hw.1, hupper, hkw, β, (fun j => hα (embed j)), ?_, hstart, rfl, ?_, rfl⟩, ?_⟩
  · intro j
    apply (hint (embed j)).mono_set
    rw [uIcc_of_le (H.regularizedStage_bounds hu hw.1 hupper hkw j).2.1,
      uIcc_of_le (H.regularizedStage_bounds hu huv hupper hlower (embed j)).2.1]
    exact Icc_subset_Icc le_rfl
      (H.regularizedStageEnd_monotoneOn T j.val (hu.trans hw.1) (hu.trans huv) hw.2)
  · intro i hki hil
    exact hnodes i (k.property.1.trans hki) hil
  · exact H.sum_stageRegularizedAction_prefix_le_of_sum_le hu huv hupper hlower α hint
      (fun j t ht => hscalar j t ht (α j t)) hsum.le k hw hkw

theorem regularizedCost_ge_of_prefix_lower_bound
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v : ℝ} (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (k : H.StageInterval first last) {w m : ℝ} (hw : w ∈ Icc u v)
    (hkw : T - w ^ 2 ∈ H.stageDomain k.val)
    (hlower : ∀ y : (H.stage k.val).Carrier,
      (m : WithTop ℝ) ≤ H.regularizedCost k.val last k.property.2 T B u w p y) :
    ((m - (2 * B / 3) * (v ^ 3 - w ^ 3) : ℝ) : WithTop ℝ) ≤
      H.regularizedCost first last hle T B u v p q := by
  rw [H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar]
  by_cases hne : (H.regularizedC1ActionValues first last hle T u v p q).Nonempty
  · apply le_csInf (hne.image (fun A : ℝ => (A : WithTop ℝ)))
    rintro _ ⟨A, hA, rfl⟩
    have hu : 0 ≤ u := hA.1
    obtain ⟨y, C, hC, hCA⟩ :=
      H.exists_regularizedC1ActionValues_prefix_le first last hle hscalar p q hA k hw hkw
    have hscalar' : ∀ j : H.StageInterval k.val last,
        ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val),
        ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x := by
      intro j t ht x
      exact hscalar ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (H.regularizedStageEnd_monotoneOn T j.val
          (hu.trans hw.1) (hu.trans hA.2.1) hw.2)⟩ x
    have hmin := (hlower y).trans (H.regularizedCost_le_of_competitor
      k.val last k.property.2 T B u w p y
        (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
          k.val last k.property.2 hscalar' p y hC))
    apply WithTop.coe_le_coe.mpr
    have hmC : m ≤ C := WithTop.coe_le_coe.mp hmin
    linarith only [hmC, hCA]
  · rw [H.regularizedC1Cost_eq_top_of_no_competitor first last hle T u v p q
      (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact le_top

theorem exists_lipschitz_spatial_cost_minimum_on_stage
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u a b : ℝ) (hab : a ≤ b)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u a p q ≠ ⊤) :
    ∃ (m : ℝ → ℝ) (C : ℝ≥0), LipschitzOnWith C m (Icc a b) ∧
      ∀ v ∈ Icc a b,
        sInf (range (H.regularizedCost first last hle T B u v p)) = (m v : WithTop ℝ) ∧
        ∃ q : (H.stage first).Carrier,
          H.regularizedCost first last hle T B u v p q = (m v : WithTop ℝ) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u a p q₀, A = ⊤ :=
    fun h => hq₀ ((H.regularizedCost_eq_top_iff first last hle T B u a p q₀).mpr h)
  push Not at hsome
  obtain ⟨A₀, hA₀, hA₀top⟩ := hsome
  obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.mp hA₀top
  rw [← hA] at hA₀
  have hu : 0 ≤ u := hA₀.1
  have hua : u ≤ a := hA₀.2.1
  have ha : 0 ≤ a := hu.trans hua
  have hb : 0 ≤ b := ha.trans hab
  have hfloor (v : ℝ) (hv : v ∈ Icc a b) : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x := by
    intro j t ht x
    exact hscalar j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val (ha.trans hv.1) hb hv.2)⟩ x
  obtain ⟨c₀, hc₀, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper (hfloor a ⟨le_rfl, hab⟩) p q₀ hA₀ (ε := 1) zero_lt_one
  obtain ⟨K, hK, happend⟩ := H.exists_uniform_regularizedC1ActionValues_const_extension_le
    first last hle T u a b hupper hclock
  have hfiniteV (v : ℝ) (hv : v ∈ Icc a b) :
      ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤ := by
    obtain ⟨c, hc, _⟩ := happend a ⟨le_rfl, hab⟩ v hv hv.1 p q₀ c₀ hc₀ 1 zero_lt_one
    refine ⟨q₀, ne_top_of_le_ne_top (b := (c : WithTop ℝ)) WithTop.coe_ne_top ?_⟩
    exact H.regularizedCost_le_of_competitor first last hle T B u v p q₀
      (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
        first last hle (hfloor v hv) p q₀ hc)
  have hminV (v : ℝ) (hv : v ∈ Icc a b) :=
    H.exists_regularizedCost_spatial_minimizer first last hle T B u v hupper (hfloor v hv) p (hfiniteV v hv)
  choose q m γ hAC hInt hstart hend hnodes haction hmember hcost hmin using hminV
  let value : ℝ → ℝ := fun v => if hv : v ∈ Icc a b then m v hv else 0
  have hvalue (v : ℝ) (hv : v ∈ Icc a b) : value v = m v hv := dite_eq_left hv
  have hforward {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      m v hv ≤ m w hw + K * (v - w) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, hc, hcm⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
      first last hle hupper (hfloor w hw) p (q w hw) (hmember w hw) (half_pos hε)
    obtain ⟨d, hd, hdc⟩ := happend w hw v hv hwv p (q w hw) c hc (ε / 2) (half_pos hε)
    have hm := (hmin v hv (q w hw)).trans (H.regularizedCost_le_of_competitor
      first last hle T B u v p (q w hw)
        (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
          first last hle (hfloor v hv) p (q w hw) hd))
    have hmd : m v hv ≤ d := WithTop.coe_le_coe.mp hm
    linarith only [hmd, hdc, hcm]
  have hreverse {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      m w hw ≤ m v hv + (2 * B / 3) * (v ^ 3 - w ^ 3) := by
    have hh := H.regularizedCost_ge_of_prefix_lower_bound first last hle hupper (hfloor v hv)
      p (q v hv) ⟨first, le_rfl, hle⟩ (w := w) (m := m w hw)
      ⟨hua.trans hw.1, hwv⟩ (hclock w hw) (hmin w hw)
    rw [hcost v hv] at hh
    have hh' := WithTop.coe_le_coe.mp hh
    linarith only [hh']
  let L : ℝ := max K (2 * |B| * b ^ 2)
  have hL : 0 ≤ L := hK.trans (le_max_left _ _)
  have hcubic {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      (2 * B / 3) * (v ^ 3 - w ^ 3) ≤ L * (v - w) := by
    have hw0 := ha.trans hw.1
    have hv0 := ha.trans hv.1
    have hww := (sq_le_sq₀ hw0 hb).mpr hw.2
    have hvv := (sq_le_sq₀ hv0 hb).mpr hv.2
    have hwv' : w * v ≤ b ^ 2 := by nlinarith [mul_le_mul hw.2 hv.2 hv0 hb]
    have hquad : v ^ 2 + v * w + w ^ 2 ≤ 3 * b ^ 2 := by nlinarith
    have hdiff : v ^ 3 - w ^ 3 = (v - w) * (v ^ 2 + v * w + w ^ 2) := by ring
    have hdiff0 : 0 ≤ v ^ 3 - w ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hw0 hwv 3)
    calc
      _ ≤ (2 * |B| / 3) * (v ^ 3 - w ^ 3) := by gcongr; exact le_abs_self B
      _ ≤ (2 * |B| * b ^ 2) * (v - w) := by
        rw [hdiff]
        have hh := mul_le_mul_of_nonneg_left hquad
          (mul_nonneg (by positivity : 0 ≤ 2 * |B| / 3) (sub_nonneg.mpr hwv))
        nlinarith only [hh]
      _ ≤ L * (v - w) := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hwv)
  have hdist {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      dist (value w) (value v) ≤ L * dist w v := by
    rw [hvalue w hw, hvalue v hv, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwv)]
    apply abs_le.mpr
    constructor
    · have hh := hforward hw hv hwv
      have hKL := mul_le_mul_of_nonneg_right (le_max_left K (2 * |B| * b ^ 2)) (sub_nonneg.mpr hwv)
      linarith only [hh, hKL]
    · have hh := hreverse hw hv hwv
      have hbound := hcubic hw hv hwv
      linarith only [hh, hbound]
  refine ⟨value, ⟨L, hL⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro w hw v hv
    rcases le_total w v with hwv | hvw
    · exact hdist hw hv hwv
    · change dist (value w) (value v) ≤ L * dist w v
      simpa only [dist_comm] using hdist hv hw hvw
  · intro v hv
    rw [hvalue v hv]
    refine ⟨?_, q v hv, hcost v hv⟩
    apply IsLeast.csInf_eq
    exact ⟨⟨q v hv, hcost v hv⟩, by rintro z ⟨y, rfl⟩; exact hmin v hv y⟩

theorem continuousOn_sInf_regularizedCost_on_stage
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u a b : ℝ) (hab : a ≤ b)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u a p q ≠ ⊤) :
    ContinuousOn (fun v : ℝ => sInf (range (H.regularizedCost first last hle T B u v p))) (Icc a b) := by
  obtain ⟨m, C, hLip, hm⟩ := H.exists_lipschitz_spatial_cost_minimum_on_stage first last hle
    T B u a b hab hupper hclock hscalar p hfinite
  exact (WithTop.continuous_coe.comp_continuousOn hLip.continuousOn).congr (fun v hv => (hm v hv).1)

theorem continuousOn_sInf_regularizedCost_on_stage_of_terminal_ne_top
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u a b : ℝ) (hua : u ≤ a) (hab : a ≤ b)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u b p q ≠ ⊤) :
    ContinuousOn (fun v : ℝ => sInf (range (H.regularizedCost first last hle T B u v p))) (Icc a b) := by
  obtain ⟨q, hq⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u b p q, A = ⊤ :=
    fun h => hq ((H.regularizedCost_eq_top_iff first last hle T B u b p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← hr] at hA
  have hu : 0 ≤ u := hA.1
  obtain ⟨c, hc, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper hscalar p q hA (ε := 1) zero_lt_one
  obtain ⟨y, C, hC, _⟩ := H.exists_regularizedC1ActionValues_prefix_le first last hle
    hscalar p q hc ⟨first, le_rfl, hle⟩ ⟨hua, hab⟩ (hclock a ⟨le_rfl, hab⟩)
  have hfloor : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T a j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x := by
    intro j t ht x
    exact hscalar j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val (hu.trans hua) (hu.trans hA.2.1) hab)⟩ x
  apply H.continuousOn_sInf_regularizedCost_on_stage first last hle T B u a b hab hupper hclock hscalar p
  refine ⟨y, ne_top_of_le_ne_top (b := (C : WithTop ℝ)) WithTop.coe_ne_top ?_⟩
  exact H.regularizedCost_le_of_competitor first last hle T B u a p y
    (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues first last hle hfloor p y hC)

theorem tendsto_sInf_regularizedCost_left
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤) :
    Tendsto (fun w : ℝ => sInf (range (H.regularizedCost first last hle T B u w p)))
      (𝓝[<] v) (𝓝 (sInf (range (H.regularizedCost first last hle T B u v p)))) := by
  obtain ⟨q, hq⟩ := hfinite
  have hne : (H.regularizedActionValues first last hle T B u v p q).Nonempty := by
    by_contra h
    exact hq (H.regularizedCost_eq_top_of_no_competitor first last hle T B u v p q
      (Set.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨_, hvalue⟩ := hne
  have hu : 0 ≤ u := hvalue.1
  have hv : 0 ≤ v := hu.trans huv.le
  have hpast : T - v ^ 2 ∈ H.stageDomain first := hvalue.2.2.2.1
  have hstrict : T - v ^ 2 < H.stageEndTime first := by
    cases first using Fin.lastCases with
    | cast i =>
      have hpast' : T - v ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [stageDomain, Fin.lastCases_castSucc] using hpast
      simpa only [stageEndTime_castSucc] using hpast'.2
    | last =>
      have hlast : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) hle
      subst last
      have hbound := H.le_stageEndTime_of_mem_stageDomain hupper
      have hsq := (sq_lt_sq₀ hu hv).mpr huv
      linarith
  have hnear : ∀ᶠ w in 𝓝 v, T - w ^ 2 < H.stageEndTime first :=
    ((continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousAt).eventually (Iio_mem_nhds hstrict)
  have hnearLT : ∀ᶠ w in 𝓝[<] v, u < w ∧ T - w ^ 2 < H.stageEndTime first :=
    (Filter.Eventually.and (Ioi_mem_nhds huv) hnear).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, hav, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hnearLT
  change a < v at hav
  obtain ⟨a', haa', ha'v⟩ := exists_between hav
  have hua' : u < a' := (ha ⟨haa', ha'v⟩).1
  have hclock : ∀ r ∈ Icc a' v, T - r ^ 2 ∈ H.stageDomain first := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrv
    · exact hpast
    · apply H.mem_stageDomain_of_mem_Ioo
      have hsq := (sq_lt_sq₀ ((hu.trans hua'.le).trans hr.1) hv).mpr hrv
      exact ⟨by linarith [H.time_le_of_mem_stageDomain hpast],
        (ha ⟨haa'.trans_le hr.1, hrv⟩).2⟩
  have hc := H.continuousOn_sInf_regularizedCost_on_stage_of_terminal_ne_top first last hle
    T B u a' v hua'.le ha'v.le hupper hclock hscalar p ⟨q, hq⟩
  exact (hc v ⟨ha'v.le, le_rfl⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT ha'v)))

theorem continuousAt_sInf_regularizedCost_of_mem_stage_interior
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hfloor : ∀ j : Fin (H.eventCount + 1), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤) :
    ContinuousAt (fun w : ℝ => sInf (range (H.regularizedCost first last hle T B u w p))) v := by
  have hnear : ∀ᶠ r in 𝓝 v, u < r ∧ T - r ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) := by
    have hc : ContinuousAt (fun r : ℝ => T - r ^ 2) v := by fun_prop
    exact Filter.Eventually.and (Ioi_mem_nhds huv) (hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hclock))
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hnear
  let a := v - δ / 2
  let b := v + δ / 2
  have hav : a < v := by dsimp only [a]; linarith
  have hvb : v < b := by dsimp only [b]; linarith
  have hband (r : ℝ) (hr : r ∈ Icc a b) :
      u < r ∧ T - r ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) := by
    apply hδbound
    rw [Real.dist_eq, abs_lt]
    dsimp only [a, b] at hr
    constructor <;> linarith [hr.1, hr.2]
  have hbandClock : ∀ r ∈ Icc a b, T - r ^ 2 ∈ H.stageDomain first :=
    fun r hr => H.mem_stageDomain_of_mem_Ioo (hband r hr).2
  have hscalar (w : ℝ) : ∀ j : H.StageInterval first last,
      ∀ r ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) x :=
    fun j r hr x => hfloor j.val (T - r ^ 2) (H.mapsTo_regularizedStage_Ioo T u w j.val hr) x
  obtain ⟨q, hq⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u v p q, A = ⊤ :=
    fun h => hq ((H.regularizedCost_eq_top_iff first last hle T B u v p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← hr] at hA
  obtain ⟨C, hC, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper (hscalar v) p q hA (ε := 1) zero_lt_one
  obtain ⟨K, _, happend⟩ := H.exists_uniform_regularizedC1ActionValues_const_extension_le
    first last hle T u a b hupper hbandClock
  obtain ⟨C', hC', _⟩ := happend v ⟨hav.le, hvb.le⟩ b ⟨(hav.trans hvb).le, le_rfl⟩
    hvb.le p q C hC 1 zero_lt_one
  have hfiniteB : H.regularizedCost first last hle T B u b p q ≠ ⊤ :=
    ne_top_of_le_ne_top (b := (C' : WithTop ℝ)) WithTop.coe_ne_top
      (H.regularizedCost_le_of_competitor first last hle T B u b p q
        (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
          first last hle (hscalar b) p q hC'))
  have hcont := H.continuousOn_sInf_regularizedCost_on_stage_of_terminal_ne_top first last hle
    T B u a b (hband a ⟨le_rfl, (hav.trans hvb).le⟩).1.le (hav.trans hvb).le
    hupper hbandClock (hscalar b) p ⟨q, hfiniteB⟩
  exact (hcont v ⟨hav.le, hvb.le⟩).continuousAt (Icc_mem_nhds hav hvb)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem continuousAt_regularizedSpatialCost_of_eq_sqrt
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier)
    (v : Icc (0 : ℝ) (Real.sqrt t.val))
    (hvmax : v.val = Real.sqrt t.val)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (hfinite : ∃ q : (H.stage 0).Carrier,
      H.regularizedCost 0 (H.activeStage t) (Fin.zero_le _) t B 0 v.val p q ≠ ⊤) :
    ContinuousAt (H.regularizedSpatialCost t B p) v := by
  by_cases hvzero : v.val = 0
  · have heq : H.regularizedSpatialCost t B p =
        fun _ => H.regularizedSpatialCost t B p v := by
      funext w
      have hw : w = v := by
        apply Subtype.ext
        calc
          w.val = 0 := le_antisymm (w.property.2.trans_eq (hvmax.symm.trans hvzero))
            w.property.1
          _ = v.val := hvzero.symm
      rw [hw]
    rw [heq]
    exact continuousAt_const
  have hv : 0 < v.val := lt_of_le_of_ne v.property.1 (Ne.symm hvzero)
  have hclock : t.val - v.val ^ 2 = 0 := by
    rw [hvmax, Real.sq_sqrt t.property.1, sub_self]
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain (H.activeStage t) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using H.activeStage_mem t
  have hscalar (j : H.StageInterval 0 (H.activeStage t))
      (r : ℝ) (hr : r ∈ Ioo (H.regularizedStageStart t 0 j.val)
        (H.regularizedStageEnd t v.val j.val)) (x : (H.stage j.val).Carrier) :
      -B ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
    hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hr) x
  let f : ℝ → WithTop ℝ := fun w =>
    sInf (range (H.regularizedCost 0 (H.activeStage t) (Fin.zero_le _) t B 0 w p))
  have hleft : ContinuousWithinAt f (Iio v.val) v.val :=
    H.tendsto_sInf_regularizedCost_left 0 (H.activeStage t) (Fin.zero_le _) t B 0 v.val
      hv hupper hscalar p hfinite
  have hclosed : ContinuousWithinAt f (Iic v.val) v.val :=
    continuousWithinAt_Iio_iff_Iic.mp hleft
  have hcont : ContinuousAt (fun w : Icc (0 : ℝ) (Real.sqrt t.val) => f w.val) v :=
    (continuousWithinAt_iff_continuousAt_domRestrict f v.property).mp
      (hclosed.mono (by intro w hw; exact hw.2.trans_eq hvmax.symm))
  have hswitch := H.eventually_activeStage_eq_zero_of_backward_clock_eq_zero hclock
  have heq : H.regularizedSpatialCost t B p =ᶠ[𝓝 v]
      (fun w : Icc (0 : ℝ) (Real.sqrt t.val) => f w.val) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hswitch] with w hw
    have hsq : w.val ^ 2 ≤ t.val := (Real.le_sqrt w.property.1 t.property.1).mp w.property.2
    have hrange : t.val - w.val ^ 2 ∈ Icc 0 H.horizon :=
      ⟨sub_nonneg.mpr hsq, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
    apply H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w 0 (Fin.zero_le _)
    exact (H.mem_stageDomain_iff ⟨t.val - w.val ^ 2, hrange⟩ 0).mpr (hw hrange)
  exact (continuousAt_congr heq).mpr hcont

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem regularizedSpatialCost_le_add_cubic_of_le
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (w v : Icc (0 : ℝ) (Real.sqrt t.val)) (hwv : w ≤ v) :
    H.regularizedSpatialCost t B p w ≤ H.regularizedSpatialCost t B p v +
      (((2 * B / 3) * (v.val ^ 3 - w.val ^ 3) : ℝ) : WithTop ℝ) := by
  by_cases hvtop : H.regularizedSpatialCost t B p v = ⊤
  · simp only [hvtop, WithTop.top_add, le_top]
  let clock (x : Icc (0 : ℝ) (Real.sqrt t.val)) : Icc (0 : ℝ) H.horizon :=
    ⟨t.val - x.val ^ 2, by
      have hsquare := (Real.le_sqrt x.property.1 t.property.1).mp x.property.2
      exact ⟨sub_nonneg.mpr hsquare, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩⟩
  have hclock (x : Icc (0 : ℝ) (Real.sqrt t.val)) : clock x ≤ t := by
    change t.val - x.val ^ 2 ≤ t.val
    exact sub_le_self _ (sq_nonneg _)
  have hclockvw : clock v ≤ clock w := by
    change t.val - v.val ^ 2 ≤ t.val - w.val ^ 2
    exact sub_le_sub_left (pow_le_pow_left₀ w.property.1 hwv 2) _
  let first := H.activeStage (clock v)
  let last := H.activeStage t
  let k : H.StageInterval first last :=
    ⟨H.activeStage (clock w), H.activeStage_mono hclockvw, H.activeStage_mono (hclock w)⟩
  have hle : first ≤ last := H.activeStage_mono (hclock v)
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using H.activeStage_mem t
  have hkw : t.val - w.val ^ 2 ∈ H.stageDomain k.val := H.activeStage_mem (clock w)
  have hvclock : t.val - v.val ^ 2 ∈ H.stageDomain first := H.activeStage_mem (clock v)
  have hscalar : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v.val j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (t.val - s ^ 2)) x :=
    fun j s hs x => hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hs) x
  have hscalarw : ∀ j : H.StageInterval k.val last,
      ∀ s ∈ Ioo (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t w.val j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (t.val - s ^ 2)) x :=
    fun j s hs x => hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 w.val j.val hs) x
  have hvEq := H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v first hle hvclock
  have hwEq := H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w k.val k.property.2 hkw
  rw [hvEq] at hvtop
  rw [hvEq, hwEq]
  have hnonempty : (range (H.regularizedCost first last hle t B 0 v.val p)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, WithTop.sInf_empty] at hvtop
    exact hvtop rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hnonempty (lt_top_iff_ne_top.mpr hvtop)
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle t B 0 v.val p q, A = ⊤ :=
    fun h => (ne_top_of_lt hq) ((H.regularizedCost_eq_top_iff first last hle t B 0 v.val p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← ha] at hA
  obtain ⟨c, hc, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper hscalar p q hA (ε := 1) zero_lt_one
  obtain ⟨y, d, hd, _⟩ := H.exists_regularizedC1ActionValues_prefix_le first last hle hscalar
    p q hc k ⟨w.property.1, hwv⟩ hkw
  have hdAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    k.val last k.property.2 hscalarw p y hd
  have hbddw : BddBelow (range (H.regularizedCost k.val last k.property.2 t B 0 w.val p)) := by
    refine ⟨(-(2 * B / 3) * (w.val ^ 3 - 0 ^ 3) : ℝ), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact H.regularizedCost_ge k.val last k.property.2 t B 0 w.val p z
  have hwfinite : sInf (range (H.regularizedCost k.val last k.property.2 t B 0 w.val p)) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top ((csInf_le hbddw (mem_range_self y)).trans
      (H.regularizedCost_le_of_competitor k.val last k.property.2 t B 0 w.val p y hdAC))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hwfinite
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hvtop
  have hbound : (((m - (2 * B / 3) * (v.val ^ 3 - w.val ^ 3) : ℝ)) : WithTop ℝ) ≤
      sInf (range (H.regularizedCost first last hle t B 0 v.val p)) := by
    apply le_csInf hnonempty
    rintro _ ⟨z, rfl⟩
    apply H.regularizedCost_ge_of_prefix_lower_bound first last hle hupper hscalar p z k
      ⟨w.property.1, hwv⟩ hkw
    intro x
    rw [hm]
    exact csInf_le hbddw (mem_range_self x)
  rw [← hn, WithTop.coe_le_coe] at hbound
  rw [← hm, ← hn, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith only [hbound]


theorem monotone_regularizedSpatialCost_add_cubic
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    Monotone (fun v : Icc (0 : ℝ) (Real.sqrt t.val) =>
      H.regularizedSpatialCost t B p v + (((2 * B / 3) * v.val ^ 3 : ℝ) : WithTop ℝ)) := by
  intro w v hwv
  have h := add_le_add (H.regularizedSpatialCost_le_add_cubic_of_le
    t B p hfloor w v hwv) (le_refl (((2 * B / 3) * w.val ^ 3 : ℝ) : WithTop ℝ))
  simpa only [add_assoc, ← WithTop.coe_add,
    show (2 * B / 3) * (v.val ^ 3 - w.val ^ 3) + (2 * B / 3) * w.val ^ 3 =
      (2 * B / 3) * v.val ^ 3 by ring] using h

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem regularizedSpatialCost_ne_top_of_frequently_ne_top_left
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B : ℝ)
    (p : (H.stageAt t).Carrier) (v : Icc (0 : ℝ) (Real.sqrt t.val))
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (hfinite : ∃ᶠ w in 𝓝[<] v, H.regularizedSpatialCost t B p w ≠ ⊤) :
    H.regularizedSpatialCost t B p v ≠ ⊤ := by
  classical
  obtain ⟨w₀, _, hw₀⟩ := (hfinite.and_eventually self_mem_nhdsWithin).exists
  have hv : 0 < v.val := w₀.property.1.trans_lt hw₀
  have hphysical : t.val - v.val ^ 2 ∈ Icc 0 H.horizon := by
    have hsq : v.val ^ 2 ≤ t.val := (Real.le_sqrt v.property.1 t.property.1).mp v.property.2
    exact ⟨sub_nonneg.mpr hsq, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  let s : Icc (0 : ℝ) H.horizon := ⟨t.val - v.val ^ 2, hphysical⟩
  let first := H.activeStage s
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono (by
    change t.val - v.val ^ 2 ≤ t.val
    exact sub_le_self _ (sq_nonneg _))
  have hpast : t.val - v.val ^ 2 ∈ H.stageDomain first := H.activeStage_mem s
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t
  have hstrict : t.val - v.val ^ 2 < H.stageEndTime first := by
    cases hfirst : first using Fin.lastCases with
    | cast i =>
      have hpast' : t.val - v.val ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [hfirst, stageDomain, Fin.lastCases_castSucc] using hpast
      simpa only [stageEndTime_castSucc] using hpast'.2
    | last =>
      have hlast : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) (by simpa only [hfirst] using hle)
      have hbound := H.le_stageEndTime_of_mem_stageDomain hupper
      rw [hlast] at hbound
      have hsquare := sq_pos_of_pos hv
      linarith
  have hnear : ∀ᶠ w : Icc (0 : ℝ) (Real.sqrt t.val) in 𝓝 v,
      t.val - w.val ^ 2 < H.stageEndTime first := by
    exact ((continuous_const.sub (continuous_subtype_val.pow 2)).continuousAt).eventually
      (Iio_mem_nhds hstrict)
  obtain ⟨w, hwfinite, hwstrict, hwv⟩ := (hfinite.and_eventually
    ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hwv' : w.val < v.val := hwv
  have hclock : ∀ r ∈ Icc w.val v.val, t.val - r ^ 2 ∈ H.stageDomain first := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrv
    · exact hpast
    · apply H.mem_stageDomain_of_mem_Ioo
      have hsq := (sq_lt_sq₀ (w.property.1.trans hr.1) hv.le).mpr hrv
      have hsqw := pow_le_pow_left₀ w.property.1 hr.1 2
      exact ⟨by linarith [H.time_le_of_mem_stageDomain hpast], by linarith⟩
  have hscalar (j : H.StageInterval first last) (r : ℝ)
      (hr : r ∈ Ioo (H.regularizedStageStart t 0 j.val)
        (H.regularizedStageEnd t v.val j.val)) (x : (H.stage j.val).Carrier) :
      -B ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
    hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hr) x
  have hwclock := hclock w.val ⟨le_rfl, hwv'.le⟩
  rw [H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w first hle hwclock] at hwfinite
  have hne : (range (H.regularizedCost first last hle t B 0 w.val p)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, WithTop.sInf_empty] at hwfinite
    exact hwfinite rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hne (lt_top_iff_ne_top.mpr hwfinite)
  obtain ⟨m, C, hLip, hm⟩ := H.exists_lipschitz_spatial_cost_minimum_on_stage
    first last hle t B 0 w.val v.val hwv'.le hupper hclock hscalar p ⟨q, ne_top_of_lt hq⟩
  rw [H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v first hle hpast,
    (hm v.val ⟨hwv'.le, le_rfl⟩).1]
  exact WithTop.coe_ne_top


theorem continuousWithinAt_regularizedSpatialCost_left
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B : ℝ)
    (p : (H.stageAt t).Carrier) (v : Icc (0 : ℝ) (Real.sqrt t.val))
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    ContinuousWithinAt (H.regularizedSpatialCost t B p) (Iio v) v := by
  classical
  by_cases htop : H.regularizedSpatialCost t B p v = ⊤
  · have hnot : ¬ ∃ᶠ w in 𝓝[<] v, H.regularizedSpatialCost t B p w ≠ ⊤ := by
      intro hfinite
      exact H.regularizedSpatialCost_ne_top_of_frequently_ne_top_left t B p v hfloor hfinite htop
    have hevent : ∀ᶠ w in 𝓝[<] v, H.regularizedSpatialCost t B p w = ⊤ := by
      simpa only [Filter.Frequently, not_not] using hnot
    have heq : H.regularizedSpatialCost t B p =ᶠ[𝓝[<] v] fun _ => ⊤ := by
      filter_upwards [hevent] with x hx
      exact hx
    change Tendsto (H.regularizedSpatialCost t B p) (𝓝[<] v)
      (𝓝 (H.regularizedSpatialCost t B p v))
    rw [htop]
    exact tendsto_const_nhds.congr' heq.symm
  by_cases hv : 0 < v.val
  swap
  · have hempty : Iio v = (∅ : Set (Icc (0 : ℝ) (Real.sqrt t.val))) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (w.property.1.trans_lt hw)
    rw [hempty]
    simp only [ContinuousWithinAt, nhdsWithin_empty, tendsto_bot]
  have hphysical : t.val - v.val ^ 2 ∈ Icc 0 H.horizon := by
    have hsq : v.val ^ 2 ≤ t.val := (Real.le_sqrt v.property.1 t.property.1).mp v.property.2
    exact ⟨sub_nonneg.mpr hsq, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  let s : Icc (0 : ℝ) H.horizon := ⟨t.val - v.val ^ 2, hphysical⟩
  let first := H.activeStage s
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono (by
    change t.val - v.val ^ 2 ≤ t.val
    exact sub_le_self _ (sq_nonneg _))
  have hpast : t.val - v.val ^ 2 ∈ H.stageDomain first := H.activeStage_mem s
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t
  have hstrict : t.val - v.val ^ 2 < H.stageEndTime first := by
    cases hfirst : first using Fin.lastCases with
    | cast i =>
      have hpast' : t.val - v.val ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [hfirst, stageDomain, Fin.lastCases_castSucc] using hpast
      simpa only [stageEndTime_castSucc] using hpast'.2
    | last =>
      have hlast : last = Fin.last H.eventCount :=
        le_antisymm (Fin.le_last _) (by simpa only [hfirst] using hle)
      have hbound := H.le_stageEndTime_of_mem_stageDomain hupper
      rw [hlast] at hbound
      have hsquare := sq_pos_of_pos hv
      linarith
  have hnear : ∀ᶠ w : Icc (0 : ℝ) (Real.sqrt t.val) in 𝓝 v,
      t.val - w.val ^ 2 < H.stageEndTime first := by
    exact ((continuous_const.sub (continuous_subtype_val.pow 2)).continuousAt).eventually
      (Iio_mem_nhds hstrict)
  have hscalar (j : H.StageInterval first last) (r : ℝ)
      (hr : r ∈ Ioo (H.regularizedStageStart t 0 j.val)
        (H.regularizedStageEnd t v.val j.val)) (x : (H.stage j.val).Carrier) :
      -B ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
    hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hr) x
  have hvalue := H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v first hle hpast
  have hfinite := htop
  rw [hvalue] at hfinite
  have hne : (range (H.regularizedCost first last hle t B 0 v.val p)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, WithTop.sInf_empty] at hfinite
    exact hfinite rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hne (lt_top_iff_ne_top.mpr hfinite)
  have hleft := H.tendsto_sInf_regularizedCost_left first last hle t B 0 v.val
    hv hupper hscalar p ⟨q, ne_top_of_lt hq⟩
  have hmap : Tendsto (fun w : Icc (0 : ℝ) (Real.sqrt t.val) => w.val)
      (𝓝[<] v) (𝓝[<] v.val) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hw
  have heq : H.regularizedSpatialCost t B p =ᶠ[𝓝[<] v]
      (fun w => sInf (range (H.regularizedCost first last hle t B 0 w.val p))) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwv
    apply H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w first hle
    apply H.mem_stageDomain_of_mem_Ioo
    have hsq := (sq_lt_sq₀ w.property.1 hv.le).mpr (show w.val < v.val from hwv)
    exact ⟨by linarith [H.time_le_of_mem_stageDomain hpast], hw⟩
  change Tendsto (H.regularizedSpatialCost t B p) (𝓝[<] v)
    (𝓝 (H.regularizedSpatialCost t B p v))
  rw [hvalue]
  exact (hleft.comp hmap).congr' heq.symm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem lowerSemicontinuous_regularizedSpatialCost
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B : ℝ)
    (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    LowerSemicontinuous (H.regularizedSpatialCost t B p) := by
  intro v
  apply WithTop.lowerSemicontinuousAt_of_continuousWithinAt_Iic_of_monotone_add
    (H.monotone_regularizedSpatialCost_add_cubic t B p hfloor)
  · exact continuousWithinAt_Iio_iff_Iic.mp
      (H.continuousWithinAt_regularizedSpatialCost_left t B p v hfloor)
  · exact continuousAt_const.mul (continuous_subtype_val.continuousAt.pow 3)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/TimeContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryPoleAction.lean ======
section


noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology BigOperators Interval
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u

private theorem stage_scalar_continuousOn
    (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) (x : (H.stage j).Carrier) :
    ContinuousOn (fun s => metricScalarAt (H.stageMetric j s) x) (H.stageDomain j) := by
  cases j using Fin.lastCases with
  | cast i =>
    have hh := (H.event i).incoming.equation.scalarCont.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ x⟩)
    change ContinuousOn (fun s => (H.event i).incoming.flow.scalar s x)
      (RealTimeInterval.closedOpen (H.time i.castSucc) (H.time i.succ) (H.event i).incoming.lt).carrier at hh
    simpa only [ObservedHistory.stageMetric_castSucc_apply, ObservedHistory.stageDomain,
      Fin.lastCases_castSucc, SolutionOn.scalar, SolutionFamily.scalar, RealTimeInterval.closedOpen] using hh
  | last =>
    by_cases h : H.time (Fin.last H.eventCount) < H.horizon
    · have hh := (H.finalSlab h).equation.scalarCont.comp
        (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ x⟩)
      change ContinuousOn (fun s => (H.finalSlab h).flow.scalar s x)
        (RealTimeInterval.closed (H.time (Fin.last H.eventCount)) H.horizon h.le).carrier at hh
      simpa only [ObservedHistory.stageMetric_last_of_lt (h := h), ObservedHistory.stageDomain,
        Fin.lastCases_last, SolutionOn.scalar, SolutionFamily.scalar, RealTimeInterval.closed] using hh
    · simp only [ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_right h]
      exact continuousOn_const

private theorem stage_const_lagrangian_eq
    (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) (T : ℝ) (x : (H.stage j).Carrier) (s : ℝ) :
    H.stageRegularizedLagrangian j T (fun _ => x) s = 2 * s ^ 2 * metricScalarAt (H.stageMetric j (T-s^2)) x := by
  have hv : lVelocity (I := ThreeModel) (fun _ : ℝ => x) s = 0 := by
    simp only [lVelocity, mfderiv_const]
    rfl
  simp only [ObservedHistory.stageRegularizedLagrangian, hv, map_zero, mul_zero, zero_add]

private theorem trace_norm_transport {H : ObservedHistory.{u}}
    {first last j k : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {p : (H.stage last).Carrier} (A : BackwardPointTrace H first last hle p)
    (hjk : j = k) (hj : first ≤ j) (hjl : j ≤ last)
    (hk : first ≤ k) (hkl : k ≤ last) (s : ℝ) :
    normSq0S (H.stageMetric j s) (A.point j hj hjl) 4
      (metricRm04At (H.stageMetric j s) (A.point j hj hjl)) =
    normSq0S (H.stageMetric k s) (A.point k hk hkl) 4
      (metricRm04At (H.stageMetric k s) (A.point k hk hkl)) := by
  subst k
  rfl

private theorem trace_scalar_abs_le
    {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {r : ℝ} (hr : 0 < r) (hA : A.isRmControlled (hat := hat) r)
    (j : H.StageInterval (H.activeStage a) (H.activeStage t)) (s : ℝ)
    (hs : s ∈ H.stageDomain j.val) (has : (a : ℝ) ≤ s) (hst : s ≤ t) :
    |metricScalarAt (H.stageMetric j.val s) (A.point j.val j.property.1 j.property.2)| ≤ 9 / r ^ 2 := by
  let v : Icc (0 : ℝ) H.horizon := ⟨s, H.stageDomain_subset j.val hs⟩
  have hj : H.activeStage v = j.val := (H.mem_stageDomain_iff v j.val).mp hs
  have hb := hA.1 v has hst
  have heq : normSq0S (H.stageMetric (H.activeStage v) s)
      (A.point (H.activeStage v) (H.activeStage_mono has) (H.activeStage_mono hst)) 4
        (metricRm04At (H.stageMetric (H.activeStage v) s)
          (A.point (H.activeStage v) (H.activeStage_mono has) (H.activeStage_mono hst))) =
      normSq0S (H.stageMetric j.val s) (A.point j.val j.property.1 j.property.2) 4
        (metricRm04At (H.stageMetric j.val s) (A.point j.val j.property.1 j.property.2)) := by
    exact trace_norm_transport A hj _ _ _ _ s
  change r ^ 4 * normSq0S (H.stageMetric (H.activeStage v) s)
      (A.point (H.activeStage v) (H.activeStage_mono has) (H.activeStage_mono hst)) 4
        (metricRm04At (H.stageMetric (H.activeStage v) s)
          (A.point (H.activeStage v) (H.activeStage_mono has) (H.activeStage_mono hst))) ≤ 1 at hb
  rw [heq] at hb
  simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], Nat.cast_ofNat,
    show (3 : ℝ)^2=9 by norm_num] using
    scalar_abs_le_div_sq_of_rm_bound (H.stageMetric j.val s) (A.point j.val j.property.1 j.property.2) hr.ne' hb

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u

private theorem trace_constant_action_integrable_bound
    {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hclock : (t : ℝ) - v ^ 2 = a)
    (hA : A.isRmControlled (hat := hat) r)
    (j : H.StageInterval (H.activeStage a) (H.activeStage t)) :
    IntervalIntegrable (H.stageRegularizedLagrangian j.val t
      (fun _ => A.point j.val j.property.1 j.property.2)) volume
      (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v j.val) ∧
    H.stageRegularizedAction j.val t (fun _ => A.point j.val j.property.1 j.property.2)
      (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v j.val) ≤
        (6 / r ^ 2) * ((H.regularizedStageEnd t v j.val)^3 -
          (H.regularizedStageStart t 0 j.val)^3) := by
  let l := H.regularizedStageStart t 0 j.val
  let b := H.regularizedStageEnd t v j.val
  let z := A.point j.val j.property.1 j.property.2
  let f := H.stageRegularizedLagrangian j.val t (fun _ => z)
  have hup : (t : ℝ) - (0 : ℝ)^2 ∈ Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) := by
    simpa only [zero_pow two_ne_zero,sub_zero] using
      (show (t : ℝ) ∈ Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) from
        ⟨H.activeStage_time_le t,H.le_stageEndTime_of_mem_stageDomain (H.activeStage_mem t)⟩)
  have hlo : (t : ℝ) - v ^ 2 ∈ H.stageDomain (H.activeStage a) := by rw [hclock]; exact H.activeStage_mem a
  have hbds := H.regularizedStage_bounds le_rfl hv hup hlo j
  have hl0 : 0 ≤ l := hbds.1
  have hlb : l ≤ b := hbds.2.1
  have hbv : b ≤ v := hbds.2.2
  have hscalar : ∀ s ∈ Ioo l b, |metricScalarAt (H.stageMetric j.val ((t : ℝ)-s^2)) z| ≤ 9/r^2 := by
    intro s hs
    have hs0 : 0 ≤ s := hl0.trans hs.1.le
    have hsv : s ≤ v := hs.2.le.trans hbv
    have hs2 : s^2 ≤ v^2 := (sq_le_sq₀ hs0 hv).mpr hsv
    exact trace_scalar_abs_le A hr hA j ((t : ℝ)-s^2)
      (H.mapsTo_regularizedStage_Ioo t 0 v j.val hs) (by linarith [hclock])
      (sub_le_self _ (sq_nonneg s))
  have hcont : ContinuousOn f (Ioo l b) := by
    have hc := (stage_scalar_continuousOn H j.val z).comp
      (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn
      (H.mapsTo_regularizedStage_Ioo t 0 v j.val)
    have hp := ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_id.pow 2)).mul hc
    exact hp.congr (fun s _ => stage_const_lagrangian_eq H j.val t z s)
  have hpoly : IntervalIntegrable (fun s : ℝ => (18/r^2)*s^2) volume l b :=
    (by fun_prop : Continuous (fun s : ℝ => (18/r^2)*s^2)).intervalIntegrable _ _
  have hbound : ∀ s ∈ Ioo l b, ‖f s‖ ≤ (18/r^2)*s^2 := by
    intro s hs
    rw [Real.norm_eq_abs,show f s = _ from stage_const_lagrangian_eq H j.val t z s,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*s^2)]
    calc
      _ ≤ 2*s^2*(9/r^2) := mul_le_mul_of_nonneg_left (hscalar s hs) (by positivity)
      _ = _ := by ring
  have hfint : IntervalIntegrable f volume l b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlb]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlb).mp hpoly).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hbound s hs)
  refine ⟨hfint,?_⟩
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hlb hfint hpoly
    (fun s hs => (le_abs_self (f s)).trans (by simpa only [Real.norm_eq_abs] using hbound s hs))
  have hpolyval : (∫ s in l..b, (18/r^2)*s^2) = (6/r^2)*(b^3-l^3) := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  change (∫ s in l..b, f s) ≤ (6/r^2)*(b^3-l^3)
  rwa [hpolyval] at hle


theorem BackwardPointTrace.exists_regularizedC1ActionValues_le_of_isRmControlled
    {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hclock : (t : ℝ) - v ^ 2 = a)
    (hA : A.isRmControlled (hat := hat) r) :
    ∃ action : ℝ,
      action ∈ H.regularizedC1ActionValues (H.activeStage a) (H.activeStage t)
        (H.activeStage_mono hat) t 0 v p
        (A.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) ∧
      action ≤ 6 * v ^ 3 / r ^ 2 := by
  let α := fun j : H.StageInterval (H.activeStage a) (H.activeStage t) =>
    fun _ : ℝ => A.point j.val j.property.1 j.property.2
  let action := ∑ j : H.StageInterval (H.activeStage a) (H.activeStage t),
    H.stageRegularizedAction j.val t (α j)
      (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v j.val)
  have hup : (t : ℝ) - (0 : ℝ)^2 ∈ Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) := by
    simpa only [zero_pow two_ne_zero,sub_zero] using
      (show (t : ℝ) ∈ Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) from
        ⟨H.activeStage_time_le t,H.le_stageEndTime_of_mem_stageDomain (H.activeStage_mem t)⟩)
  have hlo : (t : ℝ) - v ^ 2 ∈ H.stageDomain (H.activeStage a) := by rw [hclock]; exact H.activeStage_mem a
  refine ⟨action, ⟨le_rfl,hv,hup,hlo,α,fun _ => contMDiff_const,
    fun j => (trace_constant_action_integrable_bound A hr hv hclock hA j).1,
    A.endpoint_eq,rfl,?_,rfl⟩,?_⟩
  · intro i hf hl
    obtain ⟨z, hz, hzold, hzout⟩ := A.crossing i hf hl
    exact ⟨z,hzold,hzout⟩
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (trace_constant_action_integrable_bound A hr hv hclock hA j).2)
    have hsum := H.sum_regularizedStage_sub (fun s : ℝ => s^3) (H.activeStage_mono hat)
      le_rfl hv hup hlo
    rw [← Finset.mul_sum, hsum, zero_pow (by norm_num : (3 : ℕ) ≠ 0),sub_zero] at hh
    exact hh.trans_eq (by ring)

theorem ObservedHistory.exists_short_low_action_seed_of_parabolicallyRmControlledBall
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) {r : ℝ} (h : H.isParabolicallyRmControlledBall t p r) :
    ∀ v : ℝ, 0 < v → v ≤ r / 2 →
      ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) = (t : ℝ) - v ^ 2 ∧
        ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p,
          A.isRmControlled (hat := hat) r ∧
          ∃ action : ℝ,
            action ∈ H.regularizedC1ActionValues (H.activeStage a) (H.activeStage t)
              (H.activeStage_mono hat) t 0 v p
              (A.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) ∧
            action ≤ 6 * v ^ 3 / r ^ 2 ∧ action / (2*v) ≤ 3/4 ∧
            2*v*action - 6*v^2 < 0 := by
  intro v hv hvr
  obtain ⟨hr,a,hat,ha,htrace⟩ := h
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨A,hA⟩ := htrace p hp
  have hvr' : v ≤ r := by linarith
  have hv2 : v^2 ≤ r^2 := pow_le_pow_left₀ hv.le hvr' 2
  let b : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ)-v^2, by
    have h0 := a.property.1
    rw [ha] at h0
    linarith, (sub_le_self _ (sq_nonneg v)).trans t.property.2⟩
  have hab : a ≤ b := by change (a : ℝ) ≤ (t : ℝ)-v^2; rw [ha]; linarith
  have hbt : b ≤ t := sub_le_self _ (sq_nonneg v)
  let A' := A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)
  have hA' : A'.isRmControlled (hat := hbt) r := hA.restrictFirst A hr.le le_rfl hab hbt
  obtain ⟨action,hm,hbound⟩ := A'.exists_regularizedC1ActionValues_le_of_isRmControlled
    hr hv.le rfl hA'
  have hh := (le_div_iff₀ (sq_pos_of_pos hr)).mp hbound
  have hquad : 4*v^2 ≤ r^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 3*v/2)
  have habound : action ≤ 3*v/2 := (le_of_mul_le_mul_right
    (hh.trans (by nlinarith only [hmul])) (sq_pos_of_pos hr))
  refine ⟨b,hbt,rfl,A',hA',action,hm,hbound,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*v)).mpr
    linarith
  · nlinarith [sq_pos_of_pos hv]


theorem ObservedHistory.exists_short_regularizedCost_upper_bound_of_parabolicallyRmControlledBall
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) {r : ℝ} (h : H.isParabolicallyRmControlledBall t p r)
    (B : ℝ)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ z : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) z) :
    ∀ v : ℝ, 0 < v → v ≤ r/2 →
      ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) = (t : ℝ)-v^2 ∧
        ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p,
          A.isRmControlled (hat := hat) r ∧
          ∃ action : ℝ,
            (action : WithTop ℝ) ∈ H.regularizedActionValues (H.activeStage a) (H.activeStage t)
              (H.activeStage_mono hat) t B 0 v p
              (A.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) ∧
            H.regularizedCost (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat)
              t B 0 v p (A.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) ≤ action ∧
            action ≤ 6*v^3/r^2 ∧ action/(2*v) ≤ 3/4 ∧ 2*v*action-6*v^2 < 0 := by
  intro v hv hvr
  obtain ⟨a,hat,hclock,A,hA,action,hmem,hbound,hred,hneg⟩ :=
    H.exists_short_low_action_seed_of_parabolicallyRmControlledBall t p h v hv hvr
  have hmemAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat)
    (fun j s hs z => hfloor j.val ((t : ℝ)-s^2) (H.mapsTo_regularizedStage_Ioo t 0 v j.val hs) z)
    p (A.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) hmem
  exact ⟨a,hat,hclock,A,hA,action,hmemAC,
    H.regularizedCost_le_of_competitor (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat)
      t B 0 v p _ hmemAC,hbound,hred,hneg⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem regularizedSpatialCost_le_of_parabolicallyRmControlledBall
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier) {r : ℝ}
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (v : Icc (0 : ℝ) (Real.sqrt t.val)) (hvr : v.val ≤ r) :
    H.regularizedSpatialCost t B p v ≤ ((6 * v.val ^ 3 / r ^ 2 : ℝ) : WithTop ℝ) := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := hball
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨A, hA⟩ := htrace p hp
  have hv2 := pow_le_pow_left₀ v.property.1 hvr 2
  let b : Icc (0 : ℝ) H.horizon := ⟨t.val - v.val ^ 2, by
    have hsquare := (Real.le_sqrt v.property.1 t.property.1).mp v.property.2
    exact ⟨sub_nonneg.mpr hsquare, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩⟩
  have hab : a ≤ b := by change a.val ≤ t.val - v.val ^ 2; rw [ha]; linarith
  have hbt : b ≤ t := by change t.val - v.val ^ 2 ≤ t.val; exact sub_le_self _ (sq_nonneg _)
  let A' := A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)
  have hA' : A'.isRmControlled (hat := hbt) r := hA.restrictFirst A hr.le le_rfl hab hbt
  obtain ⟨action, hmem, hbound⟩ :=
    A'.exists_regularizedC1ActionValues_le_of_isRmControlled hr v.property.1 rfl hA'
  have hmemAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    (H.activeStage b) (H.activeStage t) (H.activeStage_mono hbt)
    (fun j s hs x => hfloor j.val (t.val - s ^ 2)
      (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hs) x)
    p (A'.point (H.activeStage b) le_rfl (H.activeStage_mono hbt)) hmem
  have hcost := H.regularizedCost_le_of_competitor (H.activeStage b) (H.activeStage t)
    (H.activeStage_mono hbt) t B 0 v.val p _ hmemAC
  rw [H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v (H.activeStage b)
    (H.activeStage_mono hbt) (H.activeStage_mem b)]
  have hlower : BddBelow (range (H.regularizedCost (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) t B 0 v.val p)) := by
    refine ⟨(-(2 * B / 3) * (v.val ^ 3 - 0 ^ 3) : ℝ), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact H.regularizedCost_ge (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) t B 0 v.val p q
  exact (csInf_le hlower (mem_range_self _)).trans (hcost.trans (WithTop.coe_le_coe.mpr hbound))

theorem regularizedSpatialCost_ne_top_and_scaled_sub_sq_neg_of_parabolicallyRmControlledBall
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier) {r : ℝ}
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (v : Icc (0 : ℝ) (Real.sqrt t.val)) (hv : 0 < v.val) (hvr : v.val ≤ r / 2) :
    H.regularizedSpatialCost t B p v ≠ ⊤ ∧
      2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 < 0 := by
  have hr := hball.1
  have hbound := H.regularizedSpatialCost_le_of_parabolicallyRmControlledBall t B p hball
    hfloor v (by linarith : v.val ≤ r)
  have hfinite : H.regularizedSpatialCost t B p v ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hbound
  refine ⟨hfinite, ?_⟩
  lift H.regularizedSpatialCost t B p v to ℝ using hfinite with m hm
  simp only [WithTop.untopD_coe]
  have hmbound := WithTop.coe_le_coe.mp hbound
  have hh := (le_div_iff₀ (sq_pos_of_pos hr)).mp hmbound
  have hquad : 4 * v.val ^ 2 ≤ r ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 3 * v.val / 2)
  have hm : m ≤ 3 * v.val / 2 := le_of_mul_le_mul_right
    (hh.trans (by nlinarith only [hmul])) (sq_pos_of_pos hr)
  nlinarith [sq_pos_of_pos hv]

theorem regularizedSpatialCost_ne_top_and_scaled_sub_sq_neg_of_cutoff_records
    (parameters : CutoffParameters) (records : ∀ i, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hscalar : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) {r : ℝ}
    (hball : H.isParabolicallyRmControlledBall t p r)
    (v : Icc (0 : ℝ) (Real.sqrt t.val)) (hv : 0 < v.val) (hvr : v.val ≤ r / 2) :
    H.regularizedSpatialCost t (3 / a₀) p v ≠ ⊤ ∧
      2 * v.val * (H.regularizedSpatialCost t (3 / a₀) p v).untopD 0 - 6 * v.val ^ 2 < 0 := by
  have hpreserve := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hscalar
  apply H.regularizedSpatialCost_ne_top_and_scaled_sub_sq_neg_of_parabolicallyRmControlledBall
    t (3 / a₀) p hball ?_ v hv hvr
  intro j s hs x
  have htime := (H.stageDomain_subset j hs).1
  have hratio : 3 / (a₀ + s) ≤ 3 / a₀ :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha₀ (le_add_of_nonneg_right htime)
  have hneg : -(3 / a₀) ≤ -3 / (a₀ + s) := by
    simpa only [neg_div] using neg_le_neg hratio
  exact hneg.trans (hpreserve.1 j s hs x).2

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoryPoleAction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/MinimumTime.lean ======
section


noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem exists_lipschitz_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
    (last : Fin (H.eventCount + 1)) (first : ℝ → Fin (H.eventCount + 1))
    (hle : ∀ b, first b ≤ last)
    (f : ∀ b, (j : H.StageInterval (first b) last) → X → (H.stage j.val).Carrier)
    (hf : ∀ b j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f b j))
    (hinj : ∀ b j, Function.Injective (f b j))
    (hcross : ∀ b (i : Fin H.eventCount) (hi : first b ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f b ⟨i.castSucc,hi,i.castSucc_le_succ.trans hl⟩ z)
        (f b ⟨i.succ,hi.trans i.castSucc_le_succ,hl⟩ z))
    {T b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Icc b₀ b₁, T-b^2 ∈ H.stageDomain (first b))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 b₁, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 b₁, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (g : SmoothRiemannianMetric ThreeModel X)
    {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ b ∈ Icc b₀ b₁, ∀ j : H.StageInterval (first b) last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f b j) (hf b j))
    (hcompare : ∀ t ∈ Ioo 0 b₁, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ*g.inner z w w ≤ (S.base.metric (T-t^2)).inner z w w)
    (hscalar : ∀ b ∈ Icc b₀ b₁, ∀ j : H.StageInterval (first b) last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (p : (H.stage last).Carrier) (hpoint : ∀ b ∈ Icc b₀ b₁, f b ⟨last,hle b,le_rfl⟩ x = p)
    (hx : x ∈ interior K) (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (γ : ℝ → ℝ → X) (hγ : ∀ b ∈ Icc b₀ b₁, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (γ b))
    (hstart : ∀ b ∈ Icc b₀ b₁, γ b 0 = x)
    (hact : ∀ b ∈ Icc b₀ b₁, lRegularizedAction S T (γ b) 0 b <
      μ*r^2/(2*b)-(2*B/3)*b^3) :
    ∃ m : ℝ → ℝ, (∃ C : ℝ≥0, LipschitzOnWith C m (Icc b₀ b₁)) ∧
      ContinuousOn (fun b => 2*b*m b-6*b^2) (Icc b₀ b₁) ∧
      ∀ b ∈ Icc b₀ b₁, ∃ η : ℝ → X,
        ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧ MapsTo η (Icc 0 b) K ∧
        m b = lRegularizedAction S T η 0 b ∧
        m b ≤ lRegularizedAction S T (γ b) 0 b ∧
        (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hle b) T B 0 b p
          (f b ⟨first b,le_rfl,hle b⟩ (η b)) ∧
        H.regularizedCost (first b) last (hle b) T B 0 b p
          (f b ⟨first b,le_rfl,hle b⟩ (η b)) = (m b : WithTop ℝ) ∧
        ∀ q : (H.stage (first b)).Carrier,
          (m b : WithTop ℝ) ≤ H.regularizedCost (first b) last (hle b) T B 0 b p q := by
  classical
  have hfamily (b : ℝ) (hb : b ∈ Icc b₀ b₁) :=
    H.exists_regularizedCost_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
      (first b) last (hle b) (f b) (hf b) (hinj b) K hK (hcross b)
      le_rfl (hb₀.trans_le hb.1) (by simpa only [zero_pow two_ne_zero,sub_zero] using hupper)
      (hlower b hb) S hS J hJ (fun t ht => hclock t ⟨ht.1,ht.2.trans hb.2⟩)
      (fun t ht => hreg t ⟨ht.1,ht.2.trans_le hb.2⟩) hsmooth g hμ hr (hmetric b hb)
      (fun t ht => hcompare t ⟨ht.1,ht.2.trans_le hb.2⟩) (hscalar b hb) x hx hfront
      (γ b) (hγ b hb) (hstart b hb) (by simpa only [sub_zero,zero_pow (by norm_num : 3≠0)] using hact b hb)
  choose η hη hη0 hηK hηact hηmem hηcost hηmin using hfamily
  let ηall : ℝ → ℝ → X := fun b => if hb : b ∈ Icc b₀ b₁ then η b hb else fun _ => x
  have heta (b : ℝ) (hb : b ∈ Icc b₀ b₁) : ηall b = η b hb := dite_eq_left hb
  let m := fun b => lRegularizedAction S T (ηall b) 0 b
  have hminall : ∀ b ∈ Icc b₀ b₁, ∀ δ : ℝ → X,
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 δ → δ 0 = x →
      lRegularizedAction S T (ηall b) 0 b ≤ lRegularizedAction S T δ 0 b := by
    intro b hb δ hδ hδ0
    have hm := H.action_mem_regularizedC1ActionValues_of_common_curve (first b) last (hle b)
      (f b) (hf b) (hcross b) S hS T le_rfl (hb₀.trans_le hb.1).le
      (by simpa only [zero_pow two_ne_zero,sub_zero] using
        (show T ∈ Icc (H.time last) (H.stageEndTime last) from
          ⟨H.time_le_of_mem_stageDomain hupper,H.le_stageEndTime_of_mem_stageDomain hupper⟩))
      (hlower b hb) (fun t ht => hJ (hclock t ⟨ht.1,ht.2.trans hb.2⟩)) (hmetric b hb) δ hδ
    have hmAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
      (first b) last (hle b) (hscalar b hb) _ _ hm
    have hlecost := H.regularizedCost_le_of_competitor (first b) last (hle b) T B 0 b
      _ _ hmAC
    have hbound := (hηmin b hb (f b ⟨first b,le_rfl,hle b⟩ (δ b))).trans
      (by simpa only [hδ0] using hlecost)
    rw [hηcost b hb] at hbound
    rw [heta b hb]
    exact WithTop.coe_le_coe.mp hbound
  let jlast : H.StageInterval (first b₀) last := ⟨last,hle b₀,le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f b₀ jlast) :=
    .of_continuous_injective_isOpenMap (hf b₀ jlast).contMDiff.continuous (hinj b₀ jlast) (hf b₀ jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  obtain ⟨C,hC⟩ := exists_lipschitzOnWith_action_of_compact_free_endpoint_minimizers S hS T hb₀
    (fun t ht => hJ (hclock t ht)) x ηall K hK
    (fun b hb => by rw [heta b hb]; exact hη b hb)
    (fun b hb => by rw [heta b hb]; exact hη0 b hb)
    (fun b hb => by rw [heta b hb]; exact hηK b hb) hminall
  refine ⟨m,⟨C,hC⟩,?_,?_⟩
  · exact ((continuousOn_const.mul continuousOn_id).mul hC.continuousOn).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  · intro b hb
    refine ⟨η b hb,hη b hb,hη0 b hb,hηK b hb,?_,?_,?_,?_,?_⟩
    · simp only [m,heta b hb]
    · simpa only [m,heta b hb] using hηact b hb
    · simpa only [m,heta b hb,hpoint b hb] using hηmem b hb
    · simpa only [m,heta b hb,hpoint b hb] using hηcost b hb
    · intro q
      have hbound := hηmin b hb q
      rw [hηcost b hb] at hbound
      simpa only [m,heta b hb,hpoint b hb] using hbound


private theorem exists_initial_stages_of_backward_clock
    (H : ObservedHistory.{u}) (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    {T bmax : ℝ} (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀) :
    ∃ first : ℝ → Fin (H.eventCount + 1),
      (∀ b, first₀ ≤ first b) ∧ (∀ b, first b ≤ last) ∧
      ∀ b ∈ Icc 0 bmax, T - b ^ 2 ∈ H.stageDomain (first b) := by
  have hTrange := H.stageDomain_subset last hupper
  have hlrange := H.stageDomain_subset first₀ hlower
  have hclock (b : ℝ) (hb : b ∈ Icc 0 bmax) : T - b ^ 2 ∈ Icc 0 H.horizon := by
    have hsq := pow_le_pow_left₀ hb.1 hb.2 2
    exact ⟨by linarith [hlrange.1],(sub_le_self _ (sq_nonneg b)).trans hTrange.2⟩
  let point := fun b hb => (⟨T - b ^ 2,hclock b hb⟩ : Icc (0 : ℝ) H.horizon)
  let first := fun b => if hb : b ∈ Icc 0 bmax then H.activeStage (point b hb) else last
  refine ⟨first,?_,?_,?_⟩
  · intro b
    dsimp only [first]
    split_ifs with hb
    · exact H.le_activeStage (point b hb) first₀
        ((H.time_le_of_mem_stageDomain hlower).trans (sub_le_sub_left
          (pow_le_pow_left₀ hb.1 hb.2 2) T))
    · exact hle
  · intro b
    dsimp only [first]
    split_ifs with hb
    · have hpoint : point b hb ≤ (⟨T,hTrange⟩ : Icc (0 : ℝ) H.horizon) :=
        sub_le_self _ (sq_nonneg b)
      have hh := H.activeStage_mono hpoint
      rwa [(H.mem_stageDomain_iff ⟨T,hTrange⟩ last).mp hupper] at hh
    · exact le_rfl
  · intro b hb
    change T - b ^ 2 ∈ H.stageDomain (if h : b ∈ Icc 0 bmax then H.activeStage (point b h) else last)
    rw [dite_eq_left hb]
    exact H.activeStage_mem (point b hb)


theorem exists_short_negative_continuous_spatial_minimum_of_joint_history_metric
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc,hi,i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ,hi.trans i.castSucc_le_succ,hl⟩ z))
    {T bmax : ℝ} (hbmax : 0 < bmax)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 bmax, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (hx : x ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧ ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ δ →
      ∃ (first : ℝ → Fin (H.eventCount+1)) (hfirst : ∀ b, first₀ ≤ first b) (hlast : ∀ b, first b ≤ last)
        (m : ℝ → ℝ),
        (∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b)) ∧
        (∃ C : ℝ≥0, LipschitzOnWith C m (Icc b₀ δ)) ∧
        ContinuousOn (fun b => 2*b*m b-6*b^2) (Icc b₀ δ) ∧
        ∀ b ∈ Icc b₀ δ, 2*b*m b-6*b^2 < 0 ∧
          ∃ η : ℝ → X, ContMDiff 𝓘(ℝ,ℝ) ThreeModel 1 η ∧ η 0=x ∧ MapsTo η (Icc 0 b) K ∧
            m b = lRegularizedAction S T η 0 b ∧
            (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hlast b) T B 0 b
              (f ⟨last,hle,le_rfl⟩ x)
              (f ⟨first b,hfirst b,hlast b⟩ (η b)) ∧
            H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last,hle,le_rfl⟩ x)
              (f ⟨first b,hfirst b,hlast b⟩ (η b)) = (m b : WithTop ℝ) ∧
            ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
              H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last,hle,le_rfl⟩ x) q := by
  obtain ⟨μ,r,δ,hμ,hr,hδ,hδmax,hcompare,hfront,hseed⟩ :=
    exists_lRegularizedAction_const_lt_compact_barrier S hS T B hbmax
      (fun t ht => hJ (hclock t ht)) x K hK hx
  refine ⟨δ,hδ,hδmax,?_⟩
  intro b₀ hb₀ hb₀δ
  obtain ⟨first,hfirst,hlast,hfirstclock⟩ := exists_initial_stages_of_backward_clock H first₀ last hle hupper hlower
  let fb := fun b (j : H.StageInterval (first b) last) =>
    f ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩
  let hfb := fun b (j : H.StageInterval (first b) last) =>
    hf ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩
  have hend (b : ℝ) (hb : b ∈ Icc b₀ δ) (j : Fin (H.eventCount+1)) :
      H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T bmax j := by
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (max_le_max_right (H.time j)
      (sub_le_sub_left (pow_le_pow_left₀ (hb₀.trans_le hb.1).le (hb.2.trans hδmax) 2) T)) T
  have hmet : ∀ b ∈ Icc b₀ δ, ∀ j : H.StageInterval (first b) last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (fb b j) (hfb b j) := by
    intro b hb j t ht
    exact hmetric ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩ t
      ⟨ht.1,ht.2.trans_le (hend b hb j.val)⟩
  obtain ⟨m,hLip,hCont,hm⟩ := H.exists_lipschitz_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
    last first hlast fb hfb (fun b j => hinj _)
    (fun b i hi hl z => hcross i ((hfirst b).trans hi) hl z) hb₀ hupper
    (fun b hb => hfirstclock b ⟨(hb₀.trans_le hb.1).le,hb.2.trans hδmax⟩)
    S hS J hJ (fun t ht => hclock t ⟨ht.1,ht.2.trans hδmax⟩)
    (fun t ht => hreg t ⟨ht.1,ht.2.trans_le hδmax⟩) hsmooth K hK (S.base.metric T) hμ.le hr hmet
    (fun t ht => hcompare t ⟨ht.1.le,ht.2.le.trans hδmax⟩)
    (fun b hb j t ht => hscalar ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩ t
      ⟨ht.1,ht.2.trans_le (hend b hb j.val)⟩)
    x (f ⟨last,hle,le_rfl⟩ x) (fun _ _ => rfl) hx hfront
    (fun _ _ => x) (fun _ _ => contMDiff_const) (fun _ _ => rfl)
    (fun b hb => (hseed b ⟨hb₀.trans_le hb.1,hb.2⟩).1)
  refine ⟨first,hfirst,hlast,m,hfirstclock,hLip,hCont,?_⟩
  intro b hb
  obtain ⟨η,hη,hη0,hηK,hval,hseedle,hmem,hcost,hmin⟩ := hm b hb
  refine ⟨?_,η,hη,hη0,hηK,hval,hmem,hcost,hmin⟩
  have hbp : 0 < b := hb₀.trans_le hb.1
  have hh := mul_le_mul_of_nonneg_left hseedle (by positivity : 0 ≤ 2*b)
  have hn := (hseed b ⟨hb₀.trans_le hb.1,hb.2⟩).2
  linarith


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
private theorem spatial_cost_minimum_value_eq
    (H : ObservedHistory.{u}) {j k last : Fin (H.eventCount + 1)}
    (heq : j = k) (hj : j ≤ last) (hk : k ≤ last) (T B v : ℝ) (p : (H.stage last).Carrier)
    {A C : ℝ}
    (hA : ∃ q : (H.stage j).Carrier, H.regularizedCost j last hj T B 0 v p q = (A : WithTop ℝ))
    (hAmin : ∀ q : (H.stage j).Carrier, (A : WithTop ℝ) ≤ H.regularizedCost j last hj T B 0 v p q)
    (hC : ∃ q : (H.stage k).Carrier, H.regularizedCost k last hk T B 0 v p q = (C : WithTop ℝ))
    (hCmin : ∀ q : (H.stage k).Carrier, (C : WithTop ℝ) ≤ H.regularizedCost k last hk T B 0 v p q) : A = C := by
  subst k
  obtain ⟨q, hq⟩ := hA
  obtain ⟨z, hz⟩ := hC
  have hac := hAmin z
  have hca := hCmin q
  rw [hz] at hac
  rw [hq] at hca
  exact le_antisymm (WithTop.coe_le_coe.mp hac) (WithTop.coe_le_coe.mp hca)

private theorem spatial_cost_infimum_eq
    (H : ObservedHistory.{u}) {j last : Fin (H.eventCount + 1)}
    (hj : j ≤ last) (T B v : ℝ) (p : (H.stage last).Carrier) {A : ℝ}
    (hA : ∃ q : (H.stage j).Carrier, H.regularizedCost j last hj T B 0 v p q = (A : WithTop ℝ))
    (hAmin : ∀ q : (H.stage j).Carrier, (A : WithTop ℝ) ≤ H.regularizedCost j last hj T B 0 v p q) :
    sInf (Set.range (H.regularizedCost j last hj T B 0 v p)) = (A : WithTop ℝ) := by
  obtain ⟨q, hq⟩ := hA
  have hmem : (A : WithTop ℝ) ∈ Set.range (H.regularizedCost j last hj T B 0 v p) := ⟨q, hq⟩
  have hbdd : BddBelow (Set.range (H.regularizedCost j last hj T B 0 v p)) := by
    refine ⟨(A : WithTop ℝ), ?_⟩
    rintro c ⟨z, rfl⟩
    exact hAmin z
  apply le_antisymm (csInf_le hbdd hmem)
  exact le_csInf ⟨A, hmem⟩ (by rintro c ⟨z, rfl⟩; exact hAmin z)

private theorem spatial_minimum_endpoint_transfer
    (H : ObservedHistory.{u}) {X : Type u} {first₀ last j k : Fin (H.eventCount + 1)}
    (hle : first₀ ≤ last) (heq : j = k) (hj₀ : first₀ ≤ j) (hjl : j ≤ last)
    (hk₀ : first₀ ≤ k) (hkl : k ≤ last)
    (f : (i : H.StageInterval first₀ last) → X → (H.stage i.val).Carrier)
    (T B b c : ℝ) (x y : X)
    (hmem : (c : WithTop ℝ) ∈ H.regularizedActionValues j last hjl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨j, hj₀, hjl⟩ y))
    (hcost : H.regularizedCost j last hjl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨j, hj₀, hjl⟩ y) = (c : WithTop ℝ))
    (hmin : ∀ q : (H.stage j).Carrier, (c : WithTop ℝ) ≤
      H.regularizedCost j last hjl T B 0 b (f ⟨last, hle, le_rfl⟩ x) q) :
    (c : WithTop ℝ) ∈ H.regularizedActionValues k last hkl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨k, hk₀, hkl⟩ y) ∧
    H.regularizedCost k last hkl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨k, hk₀, hkl⟩ y) = (c : WithTop ℝ) ∧
    ∀ q : (H.stage k).Carrier, (c : WithTop ℝ) ≤
      H.regularizedCost k last hkl T B 0 b (f ⟨last, hle, le_rfl⟩ x) q := by
  subst k
  exact ⟨hmem, hcost, hmin⟩

variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
theorem exists_continuous_spatial_cost_minimum_near_pole
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T bmax : ℝ} (hbmax : 0 < bmax)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 bmax, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (hx : x ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧
      ∃ (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
        (hlast : ∀ b, first b ≤ last) (m : ℝ → ℝ),
        (∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b)) ∧
        ContinuousOn m (Ioc 0 δ) ∧
        ContinuousOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) ∧
        ∀ b ∈ Ioc 0 δ,
          2*b*m b-6*b^2 < 0 ∧
          sInf (Set.range (H.regularizedCost (first b) last (hlast b) T B 0 b
            (f ⟨last, hle, le_rfl⟩ x))) = (m b : WithTop ℝ) ∧
          ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0=x ∧ MapsTo η (Icc 0 b) K ∧
            m b = lRegularizedAction S T η 0 b ∧
            (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hlast b) T B 0 b
              (f ⟨last, hle, le_rfl⟩ x) (f ⟨first b, hfirst b, hlast b⟩ (η b)) ∧
            H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x)
              (f ⟨first b, hfirst b, hlast b⟩ (η b)) = (m b : WithTop ℝ) ∧
            ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
              H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q := by
  classical
  obtain ⟨δ, hδ, hδmax, hrows⟩ := H.exists_short_negative_continuous_spatial_minimum_of_joint_history_metric
    first₀ last hle f hf hinj hcross hbmax hupper hlower S hS J hJ hclock hreg hsmooth
      K hK B hmetric hscalar x hx
  choose firstRow hfirstRow hlastRow value hclockRow hLipRow hContRow hdata using hrows
  let a₀ := δ/2
  have ha₀ : 0 < a₀ := half_pos hδ
  have ha₀δ : a₀ ≤ δ := by dsimp [a₀]; linarith
  let first := firstRow a₀ ha₀ ha₀δ
  let hfirst := hfirstRow a₀ ha₀ ha₀δ
  let hlast := hlastRow a₀ ha₀ ha₀δ
  have hfirstclock : ∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b) :=
    hclockRow a₀ ha₀ ha₀δ
  let m := fun b => if hb : b ∈ Ioc 0 δ then value (b/2) (half_pos hb.1) (by linarith [hb.2]) b else 0
  have hroweq (a b : ℝ) (ha : 0 < a) (haδ : a ≤ δ) (hb : b ∈ Icc a δ) :
      firstRow a ha haδ b = first b := by
    have hleft := hclockRow a ha haδ b ⟨ha.le.trans hb.1, hb.2.trans hδmax⟩
    have hright := hfirstclock b ⟨ha.le.trans hb.1, hb.2.trans hδmax⟩
    exact H.pairwise_disjoint_stageDomain.eq (Set.not_disjoint_iff.mpr ⟨T-b^2, hleft, hright⟩)
  have hvaluesEq (a c b : ℝ) (ha : 0 < a) (haδ : a ≤ δ) (hc : 0 < c) (hcδ : c ≤ δ)
      (hbA : b ∈ Icc a δ) (hbC : b ∈ Icc c δ) : value a ha haδ b = value c hc hcδ b := by
    obtain ⟨_, ηA, _, _, _, _, _, hcostA, hminA⟩ := hdata a ha haδ b hbA
    obtain ⟨_, ηC, _, _, _, _, _, hcostC, hminC⟩ := hdata c hc hcδ b hbC
    exact spatial_cost_minimum_value_eq H ((hroweq a b ha haδ hbA).trans (hroweq c b hc hcδ hbC).symm)
      _ _ T B b (f ⟨last, hle, le_rfl⟩ x) ⟨_, hcostA⟩ hminA ⟨_, hcostC⟩ hminC
  have hmrow (a b : ℝ) (ha : 0 < a) (haδ : a ≤ δ) (hb : b ∈ Icc a δ) :
      m b = value a ha haδ b := by
    have hb0 : 0 < b := ha.trans_le hb.1
    dsimp only [m]
    rw [dite_eq_left ⟨hb0, hb.2⟩]
    exact hvaluesEq (b/2) a b (half_pos hb0) (by linarith [hb.2]) ha haδ
      ⟨by linarith, hb.2⟩ hb
  have hmcont : ContinuousOn m (Ioc 0 δ) := by
    intro b hb
    let a := b/2
    have ha : 0 < a := half_pos hb.1
    have haδ : a ≤ δ := by dsimp [a]; linarith [hb.2]
    obtain ⟨C, hC⟩ := hLipRow a ha haδ
    have hbA : b ∈ Icc a δ := ⟨by dsimp [a]; linarith [hb.1], hb.2⟩
    have hnb : Icc a δ ∈ 𝓝[Ioc 0 δ] b := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show a < b by dsimp [a]; linarith [hb.1]))] with c hc hca
      exact ⟨hca.le, hc.2⟩
    apply ((hC.continuousOn b hbA).mono_of_mem_nhdsWithin hnb).congr_of_eventuallyEq ?_
      (hmrow a b ha haδ hbA)
    filter_upwards [hnb] with c hc
    exact hmrow a c ha haδ hc
  refine ⟨δ, hδ, hδmax, first, hfirst, hlast, m, hfirstclock, hmcont, ?_, ?_⟩
  · exact ((continuousOn_const.mul continuousOn_id).mul hmcont).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  · intro b hb
    let a := b/2
    have ha : 0 < a := half_pos hb.1
    have haδ : a ≤ δ := by dsimp [a]; linarith [hb.2]
    have hbA : b ∈ Icc a δ := ⟨by dsimp [a]; linarith [hb.1], hb.2⟩
    have heq := hroweq a b ha haδ hbA
    obtain ⟨hneg, η, hη, hη0, hηK, hval, hmem, hcost, hmin⟩ := hdata a ha haδ b hbA
    have hmval := hmrow a b ha haδ hbA
    obtain ⟨hmem', hcost', hmin'⟩ := spatial_minimum_endpoint_transfer H hle heq
      (hfirstRow a ha haδ b) (hlastRow a ha haδ b) (hfirst b) (hlast b)
      f T B b (value a ha haδ b) x (η b) hmem hcost hmin
    rw [← hmval] at hmem' hcost' hmin'
    have hval' : m b = lRegularizedAction S T η 0 b := hmval.trans hval
    exact ⟨by simpa only [hmval] using hneg,
      spatial_cost_infimum_eq H (hlast b) T B b _ ⟨_, hcost'⟩ hmin',
      η, hη, hη0, hηK, hval', hmem', hcost', hmin'⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

private theorem action_le_of_spatial_cost_lower_bound
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    {T B b c : ℝ} (hb : 0 ≤ b)
    (hupper : T ∈ H.stageDomain last) (hlower : T-b^2 ∈ H.stageDomain first)
    (hclock : ∀ t ∈ Icc 0 b, T-t^2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X)
    (hmin : ∀ q : (H.stage first).Carrier, (c : WithTop ℝ) ≤
      H.regularizedCost first last hle T B 0 b (f ⟨last, hle, le_rfl⟩ x) q)
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ) (hγ0 : γ 0 = x) :
    c ≤ lRegularizedAction S T γ 0 b := by
  have hm := H.action_mem_regularizedC1ActionValues_of_common_curve first last hle f hf hcross
    S hS T le_rfl hb (by simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from
        ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩))
    hlower hclock hmetric γ hγ
  have hmAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    first last hle hscalar _ _ hm
  have hlecost := H.regularizedCost_le_of_competitor first last hle T B 0 b _ _ hmAC
  have hbound := (hmin (f ⟨first, le_rfl, hle⟩ (γ b))).trans
    (by simpa only [hγ0] using hlecost)
  exact WithTop.coe_le_coe.mp hbound


private theorem exists_free_endpoint_minimizers_of_spatial_cost_minima
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
    (hlast : ∀ b, first b ≤ last)
    {T B δ : ℝ} (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Ioc 0 δ, T-b^2 ∈ H.stageDomain (first b))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (hclock : ∀ t ∈ Icc 0 δ, T-t^2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (m : ℝ → ℝ)
    (hm : ∀ b ∈ Ioc 0 δ, ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧
      m b = lRegularizedAction S T η 0 b ∧
      ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
        H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q) :
    ∃ η : ℝ → ℝ → X,
      (∀ b ∈ Ioc 0 δ, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (η b)) ∧
      (∀ b ∈ Ioc 0 δ, η b 0 = x) ∧
      (∀ b ∈ Ioc 0 δ, m b = lRegularizedAction S T (η b) 0 b) ∧
      ∀ b ∈ Ioc 0 δ, ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ → γ 0 = x →
        lRegularizedAction S T (η b) 0 b ≤ lRegularizedAction S T γ 0 b := by
  classical
  choose η hη hη0 hηact hηmin using hm
  let allη := fun b => if hb : b ∈ Ioc 0 δ then η b hb else fun _ => x
  have hall (b : ℝ) (hb : b ∈ Ioc 0 δ) : allη b = η b hb := dite_eq_left hb
  refine ⟨allη, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [hall b hb]
    exact hη b hb
  · intro b hb
    rw [hall b hb]
    exact hη0 b hb
  · intro b hb
    rw [hall b hb]
    exact hηact b hb
  · intro b hb γ hγ hγ0
    rw [hall b hb, ← hηact b hb]
    let fb := fun (j : H.StageInterval (first b) last) =>
      f ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩
    let hfb := fun (j : H.StageInterval (first b) last) =>
      hf ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩
    have hend (j : Fin (H.eventCount + 1)) :
        H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T δ j :=
      H.regularizedStageEnd_monotoneOn T j hb.1.le (hb.1.le.trans hb.2) hb.2
    exact action_le_of_spatial_cost_lower_bound H (first b) last (hlast b) fb hfb
      (fun i hi hl z => hcross i ((hfirst b).trans hi) hl z) S hS hb.1.le hupper
      (hlower b hb) (fun t ht => hclock t ⟨ht.1, ht.2.trans hb.2⟩)
      (fun j t ht => hmetric ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (hend j.val)⟩)
      (fun j t ht => hscalar ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (hend j.val)⟩)
      x (hηmin b hb) γ hγ hγ0

theorem exists_time_upper_support_of_spatial_cost_minima
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : Function.Injective (f ⟨last, hle, le_rfl⟩))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
    (hlast : ∀ b, first b ≤ last)
    {T B δ : ℝ} (hδ : 0 < δ) (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Ioc 0 δ, T-b^2 ∈ H.stageDomain (first b))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (hreg : ∀ t ∈ Icc 0 δ, T-t^2 ∈ D.regular)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (m : ℝ → ℝ)
    (hm : ∀ b ∈ Ioc 0 δ, ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧
      m b = lRegularizedAction S T η 0 b ∧
      ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
        H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q)
    {tau eps : ℝ} (htau : tau ∈ Ioo 0 (δ^2)) (heps : 0 < eps) :
    ∃ (phi : ℝ → ℝ) (d : ℝ),
      (∀ᶠ rho in 𝓝 tau, 2 * Real.sqrt rho * m (Real.sqrt rho) - 6*rho ≤ phi rho) ∧
      phi tau = 2 * Real.sqrt tau * m (Real.sqrt tau) - 6*tau ∧
      HasDerivAt phi d tau ∧ d ≤ eps := by
  obtain ⟨η, hη, hη0, hηact, hηmin⟩ := exists_free_endpoint_minimizers_of_spatial_cost_minima
    H first₀ last hle f hf hcross first hfirst hlast hupper hlower S hS
    (fun t ht => D.regular_subset (hreg t ht)) hmetric hscalar x m hm
  let jlast : H.StageInterval first₀ last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous hinj (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  let : PseudoMetricSpace X := _root_.TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hsqrt (rho : ℝ) (hrho : rho ∈ Ioo 0 (δ^2)) : Real.sqrt rho ∈ Ioc 0 δ := by
    exact ⟨Real.sqrt_pos.mpr hrho.1, ((Real.sqrt_lt hrho.1.le hδ.le).mpr hrho.2).le⟩
  have hslab : Icc (T - δ^2) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T-t := sub_nonneg.mpr ht.2
    have hs : Real.sqrt (T-t) ∈ Icc 0 δ :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left hδ.le).mpr (by linarith [ht.1])⟩
    have hh := hreg (Real.sqrt (T-t)) hs
    simpa only [Real.sq_sqrt hnonneg, sub_sub_cancel] using hh
  obtain ⟨phi, d, hbound, hcontact, hd, hde⟩ :=
    exists_time_upper_support_of_free_endpoint_minimizers S hS T (δ^2) tau htau.1 htau.2 hslab x
      (fun rho => η (Real.sqrt rho))
      (fun rho hrho => hη _ (hsqrt rho hrho))
      (fun rho hrho => hη0 _ (hsqrt rho hrho))
      (fun rho hrho => hηmin _ (hsqrt rho hrho)) eps heps
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by norm_num [ThreeSpace]
  refine ⟨phi, d, ?_, ?_, hd, hde⟩
  · filter_upwards [hbound, isOpen_Ioo.mem_nhds htau] with rho hrho hrt
    simpa only [← hηact _ (hsqrt rho hrt), hdim, show (2:ℝ)*3=6 by norm_num] using hrho
  · simpa only [← hηact _ (hsqrt tau htau), hdim, show (2:ℝ)*3=6 by norm_num] using hcontact

theorem antitoneOn_scaled_spatial_cost_minimum
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : Function.Injective (f ⟨last, hle, le_rfl⟩))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
    (hlast : ∀ b, first b ≤ last)
    {T B δ : ℝ} (hδ : 0 < δ) (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Ioc 0 δ, T-b^2 ∈ H.stageDomain (first b))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (hreg : ∀ t ∈ Icc 0 δ, T-t^2 ∈ D.regular)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (m : ℝ → ℝ)
    (hm : ∀ b ∈ Ioc 0 δ, ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧
      m b = lRegularizedAction S T η 0 b ∧
      ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
        H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q)
    (hcont : ContinuousOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ)) :
    AntitoneOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) := by
  have hsqrt (rho : ℝ) (hrho : rho ∈ Ioc 0 (δ^2)) : Real.sqrt rho ∈ Ioc 0 δ :=
    ⟨Real.sqrt_pos.mpr hrho.1, (Real.sqrt_le_left hδ.le).mpr hrho.2⟩
  have hc : ContinuousOn (fun rho => 2 * Real.sqrt rho * m (Real.sqrt rho) - 6*rho)
      (Ioc 0 (δ^2)) := by
    have hh := hcont.comp Real.continuous_sqrt.continuousOn hsqrt
    apply hh.congr
    intro rho hrho
    dsimp only [Function.comp_def]
    rw [Real.sq_sqrt hrho.1.le]
  have ha : AntitoneOn (fun rho => 2 * Real.sqrt rho * m (Real.sqrt rho) - 6*rho)
      (Ioc 0 (δ^2)) := by
    apply DifferentialGeometry.antitoneOn_Ioc_of_deriv_upper_support_le_pos hc
    intro tau htau eps heps
    obtain ⟨phi, d, hbound, hcontact, hd, hde⟩ :=
      H.exists_time_upper_support_of_spatial_cost_minima first₀ last hle f hf hinj hcross
        first hfirst hlast hδ hupper hlower S hS hreg hmetric hscalar x m hm htau heps
    exact ⟨phi, d, hcontact, hbound.filter_mono nhdsWithin_le_nhds, hd.hasDerivWithinAt, hde⟩
  intro a ha₀ b hb hab
  have hasq : a^2 ∈ Ioc 0 (δ^2) := ⟨sq_pos_of_pos ha₀.1, pow_le_pow_left₀ ha₀.1.le ha₀.2 2⟩
  have hbsq : b^2 ∈ Ioc 0 (δ^2) := ⟨sq_pos_of_pos hb.1, pow_le_pow_left₀ hb.1.le hb.2 2⟩
  simpa only [Real.sqrt_sq ha₀.1.le, Real.sqrt_sq hb.1.le] using
    ha hasq hbsq (pow_le_pow_left₀ ha₀.1.le hab 2)

theorem exists_antitone_spatial_cost_minimum_near_pole
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T bmax : ℝ} (hbmax : 0 < bmax)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      S.base.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (hx : x ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧
      ∃ (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
        (hlast : ∀ b, first b ≤ last) (m : ℝ → ℝ),
        (∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b)) ∧
        ContinuousOn m (Ioc 0 δ) ∧
        ContinuousOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) ∧
        AntitoneOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) ∧
        ∀ b ∈ Ioc 0 δ,
          2*b*m b-6*b^2 < 0 ∧
          sInf (Set.range (H.regularizedCost (first b) last (hlast b) T B 0 b
            (f ⟨last, hle, le_rfl⟩ x))) = (m b : WithTop ℝ) ∧
          ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0=x ∧ MapsTo η (Icc 0 b) K ∧
            m b = lRegularizedAction S T η 0 b ∧
            (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hlast b) T B 0 b
              (f ⟨last, hle, le_rfl⟩ x) (f ⟨first b, hfirst b, hlast b⟩ (η b)) ∧
            H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x)
              (f ⟨first b, hfirst b, hlast b⟩ (η b)) = (m b : WithTop ℝ) ∧
            ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
              H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q := by
  obtain ⟨δ, hδ, hδmax, first, hfirst, hlast, m, hfirstclock, hmcont, hcont, hm⟩ :=
    H.exists_continuous_spatial_cost_minimum_near_pole first₀ last hle f hf hinj hcross
      hbmax hupper hlower S hS J hJ hclock (fun t ht => hreg t ⟨ht.1.le, ht.2.le⟩)
      hsmooth K hK B hmetric hscalar x hx
  refine ⟨δ, hδ, hδmax, first, hfirst, hlast, m, hfirstclock, hmcont, hcont, ?_, hm⟩
  apply H.antitoneOn_scaled_spatial_cost_minimum first₀ last hle f hf
    (hinj ⟨last, hle, le_rfl⟩) hcross first hfirst hlast hδ hupper
    (fun b hb => hfirstclock b ⟨hb.1.le, hb.2.trans hδmax⟩) S hS
    (fun t ht => hreg t ⟨ht.1, ht.2.trans hδmax⟩)
    (fun j t ht => hmetric j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val hδ.le hbmax.le hδmax)⟩)
    (fun j t ht => hscalar j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val hδ.le hbmax.le hδmax)⟩) x m ?_ hcont
  intro b hb
  obtain ⟨_, _, η, hη, hη0, _, hval, _, _, hmin⟩ := hm b hb
  exact ⟨η, hη, hη0, hval, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem exists_regularizedCost_spatial_minimum_of_tendsto_time_of_compact_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (g : SmoothRiemannianMetric ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo 0 v, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ * g.inner z w w ≤ (S.base.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (time : ℕ → ℝ) (htime : ∀ n, time n ∈ Icc 0 v) (hlim : Tendsto time atTop (𝓝 v))
    (α : ℕ → ℝ → X) (hα : ∀ n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α n))
    (hstart : ∀ n, α n 0 = x) (hend : ∀ n, α n (time n) ∈ K)
    {A L : ℝ} (hAL : A < L) (hact : ∀ n, lRegularizedAction S T (α n) 0 (time n) ≤ A)
    (hbarrier : L ≤ μ * r ^ 2 / (2 * v) - (2 * B / 3) * v ^ 3) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧
      MapsTo η (Icc 0 v) K ∧ lRegularizedAction S T η 0 v < L ∧
      (lRegularizedAction S T η 0 v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B 0 v (f ⟨last, hle, le_rfl⟩ x) q := by
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  let : PseudoMetricSpace X := _root_.TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨_, γ, hγ, hγ0, _, hγact⟩ := exists_lRegularizedAction_lt_of_tendsto_time S
    hS.smoothMetric ⟨hS.scalarCont⟩ T v K hK (fun t ht => hJ (hclock t ht))
    time htime hlim α hα x hstart hend hAL hact
  obtain ⟨η, hη, hη0, hηK, hηact, hmem, hcost, hmin⟩ :=
    H.exists_regularizedCost_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
      first last hle f hf hinj K hK hcross le_rfl hv
      (by simpa only [zero_pow two_ne_zero, sub_zero] using hupper) hlower S hS
      J hJ hclock hreg hsmooth g hμ hr hmetric hcompare hscalar x hx hfront γ hγ hγ0
      (by simpa only [sub_zero, zero_pow (by norm_num : 3 ≠ 0)] using hγact.trans_le hbarrier)
  exact ⟨η, hη, hη0, hηK, hηact.trans_lt hγact, hmem, hcost, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
private theorem linear_le_inverse_cubic_barrier {c B C v b : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hb : 0 < b) (hbv : b ≤ v)
    (hguard : 2 * c * v ^ 2 + (4 * B / 3) * v ^ 4 ≤ C) :
    c * b ≤ C / (2 * b) - (2 * B / 3) * b ^ 3 := by
  have h2 := pow_le_pow_left₀ hb.le hbv 2
  have h4 := pow_le_pow_left₀ hb.le hbv 4
  have hpoly : 2 * c * b ^ 2 + (4 * B / 3) * b ^ 4 ≤ C := by
    have hh2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * c)
    have hh4 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * B / 3)
    linarith
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ (by positivity : 0 < 2 * b)).mpr
  nlinarith

variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem exists_regularizedCost_spatial_minimum_of_compact_history_action_sublevels
    {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ico 0 v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X)
    (hconf : ∀ (i : Fin (H.eventCount + 1)) (hfi : first ≤ i) (hil : i ≤ last),
      ∀ b ∈ Ioc 0 v, T - b ^ 2 ∈ H.stageDomain i →
      ∀ α : (j : H.StageInterval i last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) →
      α ⟨last, hil, le_rfl⟩ 0 = f ⟨last, hle, le_rfl⟩ x →
      (∀ (k : Fin H.eventCount) (hki : i ≤ k.castSucc) (hkl : k.succ ≤ last),
        ∃ z : (H.event k).old,
          z.val.val = α ⟨k.castSucc, hki, k.castSucc_le_succ.trans hkl⟩
            (Real.sqrt (T - H.time k.succ)) ∧
          (H.event k).oldOutput z = α ⟨k.succ, hki.trans k.castSucc_le_succ, hkl⟩
            (Real.sqrt (T - H.time k.succ))) →
      (∑ j : H.StageInterval i last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) < 3 * b →
      ∀ j : H.StageInterval i last, MapsTo (α j)
        (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val))
        (f ⟨j.val, hfi.trans j.property.1, j.property.2⟩ '' K)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧
      MapsTo η (Icc 0 v) K ∧ lRegularizedAction S T η 0 v < 3 * v ∧
      (lRegularizedAction S T η 0 v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B 0 v (f ⟨last, hle, le_rfl⟩ x) q := by
  classical
  obtain ⟨δ, hδ, hδv, hseed⟩ := exists_pos_lRegularizedAction_const_lt_linear S hS T hv
    (fun t ht => hJ (hclock t ht)) x (by norm_num : (0 : ℝ) < 3)
  let b₀ := δ / 2
  have hb₀ : 0 < b₀ := half_pos hδ
  have hb₀δ : b₀ ≤ δ := by dsimp only [b₀]; linarith
  have hb₀v : b₀ < v := by dsimp only [b₀]; linarith
  have hseed₀ := hseed b₀ ⟨hb₀, hb₀δ⟩
  obtain ⟨firstTime, hfirstTime, hlastTime, hfirstClock⟩ :=
    exists_initial_stages_of_backward_clock H first last hle hupper hlower
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  have hupperIcc : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from
        ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩)
  have hcompact : ∀ b ∈ Ico b₀ v, ∀ α : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α →
      α 0 = x → lRegularizedAction S T α 0 b < 3 * b → MapsTo α (Icc 0 b) K := by
    intro b hb α hα hα0 hαact
    have hb0 : 0 < b := hb₀.trans_le hb.1
    let fb := fun (j : H.StageInterval (firstTime b) last) =>
      f ⟨j.val, (hfirstTime b).trans j.property.1, j.property.2⟩
    let hfb := fun (j : H.StageInterval (firstTime b) last) =>
      hf ⟨j.val, (hfirstTime b).trans j.property.1, j.property.2⟩
    have htimeb := hfirstClock b ⟨hb0.le, hb.2.le⟩
    have hend (j : Fin (H.eventCount + 1)) :
        H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T v j :=
      H.regularizedStageEnd_monotoneOn T j hb0.le hv.le hb.2.le
    obtain ⟨hint, hsum⟩ := H.intervalIntegrable_and_sum_stageRegularizedAction_of_common_curve
      (firstTime b) last (hlastTime b) fb hfb S hS T le_rfl hb0.le hupperIcc htimeb
      (fun t ht => hJ (hclock t ⟨ht.1, ht.2.trans hb.2.le⟩))
      (fun j t ht => hmetric ⟨j.val, (hfirstTime b).trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (hend j.val)⟩) α hα
    have hstay := hconf (firstTime b) (hfirstTime b) (hlastTime b) b ⟨hb0, hb.2.le⟩ htimeb
      (fun j => fb j ∘ α) (fun j => ((hfb j).contMDiff.of_le (by norm_num)).comp hα) hint
      (by change f ⟨last, hle, le_rfl⟩ (α 0) = _; rw [hα0])
      (fun k hki hkl => by
        obtain ⟨z, _, hz, hzg⟩ := hcross k ((hfirstTime b).trans hki) hkl
          (α (Real.sqrt (T - H.time k.succ)))
        exact ⟨z, hz, hzg⟩)
      (hsum.trans_lt hαact)
    exact H.mapsTo_of_stage_projections_mem (firstTime b) last (hlastTime b) fb
      (fun j => hinj _) K le_rfl (H.time_le_of_mem_stageDomain htimeb) hupperIcc.2 α hstay
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by norm_num [ThreeSpace]
  obtain ⟨_, _, _, _, _, _, _, _, γ, hγ, hγ0, _, hγact⟩ :=
    exists_lRegularizedAction_lt_linear_at_carrier_endpoint_of_compact_action_sublevels
      S hS T hb₀ hb₀v (fun t ht => hJ (hclock t ht)) hreg x K hK (fun _ => x)
      contMDiff_const rfl (by simpa only [hdim] using hseed₀)
      (by simpa only [hdim] using hcompact)
  have hγact' : lRegularizedAction S T γ 0 v < 3 * v := by simpa only [hdim] using hγact
  obtain ⟨η, hη, hη0, hηK, hηact, hmem, hcost, hmin⟩ :=
    H.exists_regularizedCost_spatial_minimum_of_compact_action_sublevel
      first last hle f hf hinj K hK hcross le_rfl hv
      (by simpa only [zero_pow two_ne_zero, sub_zero] using hupper) hlower S hS J hJ hclock
      (fun t ht => hreg t ⟨ht.1.le, ht.2⟩) hsmooth hmetric hscalar
      x γ hγ hγ0 hγact' (hconf first le_rfl hle v ⟨hv, le_rfl⟩ hlower)
  exact ⟨η, hη, hη0, hηK, hηact.trans_lt hγact', hmem, hcost, hmin⟩

theorem exists_regularizedCost_spatial_minimum_of_uniform_history_escape_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ico 0 v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (g : SmoothRiemannianMetric ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo 0 v, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ * g.inner z w w ≤ (S.base.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (hguard : 6 * v ^ 2 + (4 * B / 3) * v ^ 4 ≤ μ * r ^ 2) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧
      MapsTo η (Icc 0 v) K ∧ lRegularizedAction S T η 0 v < 3 * v ∧
      (lRegularizedAction S T η 0 v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B 0 v (f ⟨last, hle, le_rfl⟩ x) q := by
  apply H.exists_regularizedCost_spatial_minimum_of_compact_history_action_sublevels
    first last hle f hf hinj K hK hcross hv hupper hlower S hS J hJ hclock hreg hsmooth
    B hmetric hscalar x
  intro i hfi hil b hb hphysical α hα hint hpole hnode hact
  let fb := fun (j : H.StageInterval i last) => f ⟨j.val, hfi.trans j.property.1, j.property.2⟩
  let hfb := fun (j : H.StageInterval i last) => hf ⟨j.val, hfi.trans j.property.1, j.property.2⟩
  have hend (j : Fin (H.eventCount + 1)) :
      H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T v j :=
    H.regularizedStageEnd_monotoneOn T j hb.1.le hv.le hb.2
  apply H.mapsTo_common_compact_set_of_sum_stageRegularizedAction_lt i last hil fb hfb
    (fun j => hinj _) K hK (fun k hki hkl z => hcross k (hfi.trans hki) hkl z)
    le_rfl hb.1.le
    (by simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from
        ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩))
    hphysical S g hμ hr
    (fun j t ht => hmetric ⟨j.val, hfi.trans j.property.1, j.property.2⟩ t
      ⟨ht.1, ht.2.trans_le (hend j.val)⟩)
    (fun t ht => hcompare t ⟨ht.1, ht.2.trans_le hb.2⟩) α hα hint
    (fun j t ht => hscalar ⟨j.val, hfi.trans j.property.1, j.property.2⟩ t
      ⟨ht.1, ht.2.trans_le (hend j.val)⟩ (α j t)) x hx hfront hpole hnode
  have hbarrier : 3 * b ≤ μ * r ^ 2 / (2 * b) - (2 * B / 3) * b ^ 3 := by
    apply linear_le_inverse_cubic_barrier (by norm_num : (0 : ℝ) ≤ 3) hB hb.1 hb.2
    simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using hguard
  simpa only [sub_zero, zero_pow (by norm_num : 3 ≠ 0)] using hact.trans_le hbarrier

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

private theorem lowerSemicontinuous_truncated_regularizedSpatialCost
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B A : ℝ)
    (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    LowerSemicontinuous (fun v => (min (H.regularizedSpatialCost t B p v) (A : WithTop ℝ)).untopD 0) := by
  let f : WithTop ℝ → ℝ := fun x => (min x (A : WithTop ℝ)).untopD 0
  have hfcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hmin : min x (A : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    exact (WithTop.tendsto_untopD 0 hmin).comp
      (continuousAt_id.min continuousAt_const)
  have hfmono : Monotone f := by
    intro x y hxy
    have hminx : min x (A : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hminy : min y (A : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    change (min x (A : WithTop ℝ)).untopD 0 ≤ (min y (A : WithTop ℝ)).untopD 0
    have hbound := min_le_min_right (A : WithTop ℝ) hxy
    lift min x (A : WithTop ℝ) to ℝ using hminx with xx hxx
    lift min y (A : WithTop ℝ) to ℝ using hminy with yy hyy
    simp only [WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp hbound
  exact hfcont.comp_lowerSemicontinuous (H.lowerSemicontinuous_regularizedSpatialCost t B p hfloor) hfmono


theorem regularizedSpatialCost_scaled_sub_sq_le_initial_of_liminf_slope_right_nonpos
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B A : ℝ)
    (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    {r a b : ℝ} (hball : H.isParabolicallyRmControlledBall t p r)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.sqrt t.val) (har : a ≤ r / 2)
    (hA : 3 * b ≤ A)
    (hslope :
      let C : ℝ → WithTop ℝ := fun v => H.regularizedSpatialCost t B p
        (Set.projIcc 0 (Real.sqrt t.val) (Real.sqrt_nonneg _) v)
      let F : ℝ → ℝ := fun v => 2 * v * (min (C v) (A : WithTop ℝ)).untopD 0 - 6 * v ^ 2
      ∀ v ∈ Ico a b, F v < 0 → ∀ ε : ℝ, 0 < ε → ∃ᶠ z in 𝓝[>] v, slope F v z < ε) :
    ∀ v : Icc (0 : ℝ) (Real.sqrt t.val), v.val ∈ Icc a b →
      H.regularizedSpatialCost t B p v ≠ ⊤ ∧
        2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 ≤
          2 * a * (H.regularizedSpatialCost t B p ⟨a, ha.le, hab.trans hb⟩).untopD 0 - 6 * a ^ 2 ∧
        2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 < 0 := by
  let C : ℝ → WithTop ℝ := fun v => H.regularizedSpatialCost t B p
    (Set.projIcc 0 (Real.sqrt t.val) (Real.sqrt_nonneg _) v)
  let F : ℝ → ℝ := fun v => 2 * v * (min (C v) (A : WithTop ℝ)).untopD 0 - 6 * v ^ 2
  have hC (v : Icc (0 : ℝ) (Real.sqrt t.val)) : C v.val = H.regularizedSpatialCost t B p v := by
    dsimp only [C]
    rw [Set.projIcc_of_mem _ v.property]
  have hcap : LowerSemicontinuous (fun v : ℝ => (min (C v) (A : WithTop ℝ)).untopD 0) :=
    (H.lowerSemicontinuous_truncated_regularizedSpatialCost t B A p hfloor).comp continuous_projIcc
  have hFlsc : LowerSemicontinuousOn F (Icc a b) := by
    intro v hv
    have hp : 0 < 2 * v := by linarith [hv.1]
    have hprod := LowerSemicontinuousAt.mul_continuousAt_of_pos (hcap v)
      (continuousAt_const.mul continuousAt_id) hp
    have hpoly : ContinuousAt (fun v : ℝ => -(6 * v ^ 2)) v := by fun_prop
    simpa only [F, sub_eq_add_neg, Pi.mul_apply, id_eq, mul_comm] using
      (hprod.add hpoly.lowerSemicontinuousAt).lowerSemicontinuousWithinAt (Icc a b)
  let va : Icc (0 : ℝ) (Real.sqrt t.val) := ⟨a, ha.le, hab.trans hb⟩
  obtain ⟨hafinite, haneg⟩ := H.regularizedSpatialCost_ne_top_and_scaled_sub_sq_neg_of_parabolicallyRmControlledBall
    t B p hball hfloor va ha har
  have hFneg : F a < 0 := by
    have hCa : C a = H.regularizedSpatialCost t B p va := hC va
    dsimp only [F]
    rw [hCa]
    lift H.regularizedSpatialCost t B p va to ℝ using hafinite with m hm
    simp only [WithTop.untopD_coe] at haneg
    simp only [← WithTop.coe_min, WithTop.untopD_coe]
    have hmul := mul_le_mul_of_nonneg_left (min_le_left m A) (by positivity : 0 ≤ 2 * a)
    change 2 * a * m - 6 * a ^ 2 < 0 at haneg
    linarith
  have hcostA (v : ℝ) (hv : 0 < v) (hvb : v ≤ b) (hFv : F v < 0) :
      C v < (A : WithTop ℝ) := by
    by_contra hn
    have hge : (A : WithTop ℝ) ≤ C v := le_of_not_gt hn
    dsimp only [F] at hFv
    rw [min_eq_right hge, WithTop.untopD_coe] at hFv
    have hAv : 3 * v ≤ A := (mul_le_mul_of_nonneg_left hvb (by norm_num : (0 : ℝ) ≤ 3)).trans hA
    nlinarith
  have hmon := DifferentialGeometry.le_initial_of_lowerSemicontinuousOn_of_liminf_slope_right_nonpos
    hFlsc hFneg hslope
  have hFa : F a = 2 * a * (H.regularizedSpatialCost t B p va).untopD 0 - 6 * a ^ 2 := by
    dsimp only [F]
    rw [min_eq_left (hcostA a ha hab hFneg).le, hC va]
  intro v hv
  have hvpos : 0 < v.val := ha.trans_le hv.1
  have hFv : F v.val < 0 := (hmon v.val hv).trans_lt hFneg
  have hvA := hcostA v.val hvpos hv.2 hFv
  have hfinite : C v.val ≠ ⊤ := ne_top_of_lt hvA
  have hFvalue : F v.val = 2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 := by
    dsimp only [F]
    rw [min_eq_left hvA.le, hC v]
  refine ⟨by rwa [hC v] at hfinite, ?_, by rwa [hFvalue] at hFv⟩
  simpa only [hFvalue, hFa] using hmon v.val hv

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/MinimumTime.lean ======
