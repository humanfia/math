-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseC1.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Matching/SameChartMomentum.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/AdjacentSegments.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/RefinedSegments.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Matching/VelocityAtNodes.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/C1.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.LocalMinimality
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.MomentumRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.TwoPieces
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.ChartPiece
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Ramp
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.LineScale
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.BoundaryMomentum
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.TwoPieceSplicing
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Slice
import Submission.DG.Analysis.Parabolic.TimeSobolev.Chart.OverlapDerivative
import Submission.DG.Topology.Manifold.CurveChart.InitialSegment
import Submission.DG.Geometry.Operator.Family.Gram.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.Curve.FiniteManifoldC1Gluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseC1.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_chart_piece_contDiffOn_one
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ i, ContDiffOn Real 1 (u i).toFun
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
  classical
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  intro i
  have hpos : t i.castSucc < t i.succ :=
    ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregi : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    exact hreg (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S T (t i.castSucc) (p i))
      (sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep hreg hmin i hpos
  exact (lChartAction_minimizer_contDiffOn_one S hS T (t i.castSucc) (p i) hL
    (u i) hregi hchart hlocal).choose_spec.2.2.1

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseC1.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Matching/SameChartMomentum.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
private theorem ramp_up_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (q P : Real → E)
    (hq : u.deriv =ᵐ[timeMeasure L] q)
    (hP : ContDiffOn Real 1 P (Icc (0 : Real) L))
    (hPeq : EqOn P
      (fun r ↦ (2 : Real) • chartGramOp (I := I) S.family p
        (T - (a + r) ^ 2, u.toFun r) (q r))
      (Icc (0 : Real) L))
    (hPF : EqOn (derivWithin P (Icc (0 : Real) L))
      (fun r ↦ (2 : Real) •
        lChartForceRepresentative (I := I) S T a p u q r)
      (Icc (0 : Real) L)) (z : E)
    (hbuf : MapsTo
      (fun x : Real × Real ↦
        u.toFun x.2 + x.1 • (timeH1.rampUp L z).toFun x.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    HasDerivAt
      (fun c : Real ↦ lChartAction S T a p
        (u + c • timeH1.rampUp L z))
      (inner Real
        (chartGramOp (I := I) S.family p
          (T - (a + L) ^ 2, u.toFun L) (q L)) z) 0 := by
  have hline := hasDerivAt_lChartAction_line (I := I) S hS T a p hL.le u
    (timeH1.rampUp L z) hreg hbuf
  have hForce := lChartForce_ae_eq_lChartForceRepresentative (I := I) S hS T a p u q
    hreg hchart hq
  have hsub : uIoc (0 : Real) L ⊆ Icc (0 : Real) L := by
    simpa only [uIcc_of_le hL.le] using
      (uIoc_subset_uIcc : uIoc (0 : Real) L ⊆ uIcc (0 : Real) L)
  have hq' : u.deriv =ᵐ[volume.restrict (uIoc (0 : Real) L)] q := by
    have hm := hq.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hForce' : lChartForce (I := I) S T a p u
      =ᵐ[volume.restrict (uIoc (0 : Real) L)]
        lChartForceRepresentative (I := I) S T a p u q := by
    have hm := hForce.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hramp' : (timeH1.rampUp L z).deriv
      =ᵐ[volume.restrict (uIoc (0 : Real) L)]
        fun _ ↦ (1 / L) • z := by
    have hm := (timeH1.rampUp_deriv hL z).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hbound := mom_ramp_up hL P
    (fun r ↦ (2 : Real) • lChartForceRepresentative (I := I) S T a p u q r)
    hP hPF z
  have hint :
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r)
            ((timeH1.rampUp L z).toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            ((timeH1.rampUp L z).deriv r)) =
        inner Real
          (chartGramOp (I := I) S.family p
            (T - (a + L) ^ 2, u.toFun L) (q L)) z := by
    calc
      _ = (1 / 2 : Real) *
          ∫ r in (0 : Real)..L,
            (inner Real
                ((2 : Real) • lChartForceRepresentative (I := I) S T a p u q r)
                ((r / L) • z) +
              inner Real (P r) ((1 / L) • z)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [hq', hForce', hramp',
          ae_restrict_mem measurableSet_uIoc] with r hqr hfr hvr hr
        have hr' : r ∈ Icc (0 : Real) L := hsub hr
        rw [timeH1.rampUp_apply hL.le z hr', hqr, hfr, hvr,
          hPeq hr']
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
      _ = (1 / 2 : Real) * inner Real (P L) z := by rw [hbound]
      _ = _ := by
        rw [hPeq ⟨hL.le, le_rfl⟩, real_inner_smul_left]
        ring
  convert hline using 1
  symm
  exact hint

omit [CompactSpace M] in
private theorem ramp_down_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (q P : Real → E)
    (hq : u.deriv =ᵐ[timeMeasure L] q)
    (hP : ContDiffOn Real 1 P (Icc (0 : Real) L))
    (hPeq : EqOn P
      (fun r ↦ (2 : Real) • chartGramOp (I := I) S.family p
        (T - (a + r) ^ 2, u.toFun r) (q r))
      (Icc (0 : Real) L))
    (hPF : EqOn (derivWithin P (Icc (0 : Real) L))
      (fun r ↦ (2 : Real) •
        lChartForceRepresentative (I := I) S T a p u q r)
      (Icc (0 : Real) L)) (z : E)
    (hbuf : MapsTo
      (fun x : Real × Real ↦
        u.toFun x.2 + x.1 • (timeH1.rampDown L z).toFun x.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    HasDerivAt
      (fun c : Real ↦ lChartAction S T a p
        (u + c • timeH1.rampDown L z))
      (-inner Real
        (chartGramOp (I := I) S.family p
          (T - a ^ 2, u.toFun 0) (q 0)) z) 0 := by
  have hline := hasDerivAt_lChartAction_line (I := I) S hS T a p hL.le u
    (timeH1.rampDown L z) hreg hbuf
  have hForce := lChartForce_ae_eq_lChartForceRepresentative (I := I) S hS T a p u q
    hreg hchart hq
  have hsub : uIoc (0 : Real) L ⊆ Icc (0 : Real) L := by
    simpa only [uIcc_of_le hL.le] using
      (uIoc_subset_uIcc : uIoc (0 : Real) L ⊆ uIcc (0 : Real) L)
  have hq' : u.deriv =ᵐ[volume.restrict (uIoc (0 : Real) L)] q := by
    have hm := hq.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hForce' : lChartForce (I := I) S T a p u
      =ᵐ[volume.restrict (uIoc (0 : Real) L)]
        lChartForceRepresentative (I := I) S T a p u q := by
    have hm := hForce.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hramp' : (timeH1.rampDown L z).deriv
      =ᵐ[volume.restrict (uIoc (0 : Real) L)]
        fun _ ↦ (-(1 / L)) • z := by
    have hm := (timeH1.rampDown_deriv hL z).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hbound := mom_ramp_down hL P
    (fun r ↦ (2 : Real) • lChartForceRepresentative (I := I) S T a p u q r)
    hP hPF z
  have hint :
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r)
            ((timeH1.rampDown L z).toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            ((timeH1.rampDown L z).deriv r)) =
        -inner Real
          (chartGramOp (I := I) S.family p
            (T - a ^ 2, u.toFun 0) (q 0)) z := by
    calc
      _ = (1 / 2 : Real) *
          ∫ r in (0 : Real)..L,
            (inner Real
                ((2 : Real) • lChartForceRepresentative (I := I) S T a p u q r)
                (((L - r) / L) • z) +
              inner Real (P r) ((-(1 / L)) • z)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [hq', hForce', hramp',
          ae_restrict_mem measurableSet_uIoc] with r hqr hfr hvr hr
        have hr' : r ∈ Icc (0 : Real) L := hsub hr
        rw [timeH1.rampDown_apply hL.le z hr', hqr, hfr, hvr,
          hPeq hr']
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
      _ = (1 / 2 : Real) * (-inner Real (P 0) z) := by rw [hbound]
      _ = _ := by
        rw [hPeq ⟨le_rfl, hL.le⟩]
        simp only [add_zero, real_inner_smul_left]
        ring
  convert hline using 1
  symm
  exact hint

omit [CompactSpace M] in
theorem lChartAction_momentum_eq_of_pair_minimality
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (t : Fin 3 → Real) (p : M)
    (u : (i : Fin 2) → timeH1 E (partitionIntervalLength t i))
    (hpos : ∀ i : Fin 2, t i.castSucc < t i.succ)
    (hreg : ∀ i r, r ∈ Icc (0 : Real) (partitionIntervalLength t i) →
      T - (t i.castSucc + r) ^ 2 ∈ D.regular)
    (hchart : ∀ i, MapsTo (u i).toFun
      (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I p).target))
    (hnode : (extChartAt I p).symm
        ((u 0).toFun (partitionIntervalLength t 0)) =
      (extChartAt I p).symm ((u 1).toFun 0))
    (hcmp : ∀ v : (i : Fin 2) → timeH1 E (partitionIntervalLength t i),
      (∀ i, MapsTo (v i).toFun
        (Icc (0 : Real) (partitionIntervalLength t i)) (extChartAt I p).target) →
      (extChartAt I p).symm ((v 0).toFun 0) =
        (extChartAt I p).symm ((u 0).toFun 0) →
      (extChartAt I p).symm ((v 1).toFun (partitionIntervalLength t 1)) =
        (extChartAt I p).symm ((u 1).toFun (partitionIntervalLength t 1)) →
      (extChartAt I p).symm ((v 0).toFun (partitionIntervalLength t 0)) =
        (extChartAt I p).symm ((v 1).toFun 0) →
      (∑ i : Fin 2, lChartAction S T (t i.castSucc) p (u i)) ≤
        ∑ i : Fin 2, lChartAction S T (t i.castSucc) p (v i)) :
    chartGramOp (I := I) S.family p
        (T - (t 1) ^ 2, (u 0).toFun (partitionIntervalLength t 0))
        (derivWithin (u 0).toFun
          (Icc (0 : Real) (partitionIntervalLength t 0)) (partitionIntervalLength t 0)) =
      chartGramOp (I := I) S.family p
        (T - (t 1) ^ 2, (u 1).toFun 0)
        (derivWithin (u 1).toFun
          (Icc (0 : Real) (partitionIntervalLength t 1)) 0) := by
  classical
  have hL (i : Fin 2) : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr (hpos i)
  have hlocal0 : IsLocalMinOn
      (lChartAction S T (t 0) p) (sameTimeEnds (u 0)) (u 0) :=
    lChartAction_isLocalMinOn_of_pair_minimality (I := I) S T t (fun _ ↦ p) u hchart hnode hcmp 0
  have hlocal1 : IsLocalMinOn
      (lChartAction S T (t 1) p) (sameTimeEnds (u 1)) (u 1) :=
    lChartAction_isLocalMinOn_of_pair_minimality (I := I) S T t (fun _ ↦ p) u hchart hnode hcmp 1
  obtain ⟨q0, P0, hq0c, hq0ae, hu0c1, hu0d, hP0c1, hP0eq, hP0d⟩ :=
    lChartAction_minimizer_momentum_contDiffOn_one (I := I) S hS T (t 0) p (hL 0) (u 0)
      (hreg 0) (hchart 0) hlocal0
  obtain ⟨q1, P1, hq1c, hq1ae, hu1c1, hu1d, hP1c1, hP1eq, hP1d⟩ :=
    lChartAction_minimizer_momentum_contDiffOn_one (I := I) S hS T (t 1) p (hL 1) (u 1)
      (hreg 1) (hchart 1) hlocal1
  apply ext_inner_right Real
  intro z
  have hnode' : (u 0).toFun (partitionIntervalLength t 0) = (u 1).toFun 0 := by
    calc
      (u 0).toFun (partitionIntervalLength t 0) =
          extChartAt I p ((extChartAt I p).symm
            ((u 0).toFun (partitionIntervalLength t 0))) :=
        ((extChartAt I p).right_inv
          (interior_subset (hchart 0 ⟨(hL 0).le, le_rfl⟩))).symm
      _ = extChartAt I p ((extChartAt I p).symm ((u 1).toFun 0)) :=
        congrArg (extChartAt I p) hnode
      _ = (u 1).toFun 0 :=
        (extChartAt I p).right_inv
          (interior_subset (hchart 1 ⟨le_rfl, (hL 1).le⟩))
  obtain ⟨s0, hs0, hs0one, hbuf0⟩ :=
    timeH1.exists_line_scale (u 0) (timeH1.rampUp (partitionIntervalLength t 0) z)
      isOpen_interior (hchart 0)
  obtain ⟨s1, hs1, hs1one, hbuf1⟩ :=
    timeH1.exists_line_scale (u 1)
      (timeH1.rampDown (partitionIntervalLength t 1) (s0 • z))
      isOpen_interior (hchart 1)
  let ze : E := (s1 * s0) • z
  have hbufUp : MapsTo
      (fun x : Real × Real ↦
        (u 0).toFun x.2 +
          x.1 • (timeH1.rampUp (partitionIntervalLength t 0) ze).toFun x.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) (partitionIntervalLength t 0))
      (interior (extChartAt I p).target) := by
    intro x hx
    have hxscale : x.1 * s1 ∈ Icc (-1 : Real) 1 := by
      constructor <;> nlinarith [hs1, hs1one, hx.1.1, hx.1.2]
    have hb := hbuf0 (x := ((x.1 * s1), x.2)) ⟨hxscale, hx.2⟩
    convert hb using 1
    dsimp only [ze]
    rw [mul_smul]
    rw [timeH1.rampUp_smul (hL 0) s1 (s0 • z),
      timeH1.rampUp_smul (hL 0) s0 z,
      timeH1.toFun_smul s1 (s0 • timeH1.rampUp (partitionIntervalLength t 0) z) hx.2,
      timeH1.toFun_smul s0 (timeH1.rampUp (partitionIntervalLength t 0) z) hx.2]
    simp only [smul_smul]
    congr 1
    ring_nf
  have hbufDown : MapsTo
      (fun x : Real × Real ↦
        (u 1).toFun x.2 +
          x.1 • (timeH1.rampDown (partitionIntervalLength t 1) ze).toFun x.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) (partitionIntervalLength t 1))
      (interior (extChartAt I p).target) := by
    intro x hx
    have hb := hbuf1 (x := (x.1, x.2)) hx
    convert hb using 1
    dsimp only [ze]
    rw [mul_smul]
    rw [timeH1.rampDown_smul (hL 1) s1 (s0 • z),
      timeH1.toFun_smul s1
        (timeH1.rampDown (partitionIntervalLength t 1) (s0 • z)) hx.2]
  have hline0 := ramp_up_deriv (I := I) S hS T (t 0) p (hL 0)
    (u 0) (hreg 0) (hchart 0) q0 P0 hq0ae hP0c1 hP0eq hP0d ze hbufUp
  have hline1 := ramp_down_deriv (I := I) S hS T (t 1) p (hL 1)
    (u 1) (hreg 1) (hchart 1) q1 P1 hq1ae hP1c1 hP1eq hP1d ze hbufDown
  let phi : Real → Real := fun c ↦
    lChartAction S T (t 0) p
        (u 0 + c • timeH1.rampUp (partitionIntervalLength t 0) ze) +
      lChartAction S T (t 1) p
        (u 1 + c • timeH1.rampDown (partitionIntervalLength t 1) ze)
  have hphi : HasDerivAt phi
      (inner Real
          (chartGramOp (I := I) S.family p
            (T - (t 0 + partitionIntervalLength t 0) ^ 2,
              (u 0).toFun (partitionIntervalLength t 0))
            (q0 (partitionIntervalLength t 0))) ze -
        inner Real
          (chartGramOp (I := I) S.family p
            (T - (t 1) ^ 2, (u 1).toFun 0) (q1 0)) ze) 0 := by
    refine ((hline0.add hline1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rfl
  have hphimin : IsLocalMin phi 0 := by
    change ∀ᶠ c in nhds (0 : Real), phi 0 ≤ phi c
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : Real) < 0)
      (by norm_num : (0 : Real) < 1)] with c hc
    let w : (i : Fin 2) → timeH1 E (partitionIntervalLength t i) := fun i ↦
      Fin.cases
        (by simpa using u 0 + c • timeH1.rampUp (partitionIntervalLength t 0) ze)
        (Fin.cases
          (by simpa using u 1 + c • timeH1.rampDown (partitionIntervalLength t 1) ze)
          (fun j ↦ Fin.elim0 j)) i
    have hwtar : ∀ i, MapsTo (w i).toFun
        (Icc (0 : Real) (partitionIntervalLength t i)) (extChartAt I p).target := by
      intro i
      fin_cases i
      · intro r hr
        change (u 0 + c • timeH1.rampUp (partitionIntervalLength t 0) ze).toFun r ∈ _
        rw [timeH1.toFun_add (u 0)
          (c • timeH1.rampUp (partitionIntervalLength t 0) ze) hr,
          timeH1.toFun_smul c (timeH1.rampUp (partitionIntervalLength t 0) ze) hr]
        exact interior_subset (hbufUp (x := (c, r)) ⟨hc, hr⟩)
      · intro r hr
        change (u 1 + c • timeH1.rampDown (partitionIntervalLength t 1) ze).toFun r ∈ _
        rw [timeH1.toFun_add (u 1)
          (c • timeH1.rampDown (partitionIntervalLength t 1) ze) hr,
          timeH1.toFun_smul c (timeH1.rampDown (partitionIntervalLength t 1) ze) hr]
        exact interior_subset (hbufDown (x := (c, r)) ⟨hc, hr⟩)
    have hw0 : (extChartAt I p).symm ((w 0).toFun 0) =
        (extChartAt I p).symm ((u 0).toFun 0) := by
      rw [show w 0 = u 0 + c • timeH1.rampUp (partitionIntervalLength t 0) ze from rfl,
        timeH1.toFun_add _ _ ⟨le_rfl, (hL 0).le⟩,
        timeH1.toFun_smul _ _ ⟨le_rfl, (hL 0).le⟩,
        timeH1.rampUp_zero (hL 0), smul_zero, add_zero]
    have hw2 : (extChartAt I p).symm
        ((w 1).toFun (partitionIntervalLength t 1)) =
        (extChartAt I p).symm ((u 1).toFun (partitionIntervalLength t 1)) := by
      rw [show w 1 = u 1 + c • timeH1.rampDown (partitionIntervalLength t 1) ze from rfl,
        timeH1.toFun_add _ _ ⟨(hL 1).le, le_rfl⟩,
        timeH1.toFun_smul _ _ ⟨(hL 1).le, le_rfl⟩,
        timeH1.rampDown_end (hL 1), smul_zero, add_zero]
    have hwnode : (extChartAt I p).symm
        ((w 0).toFun (partitionIntervalLength t 0)) =
        (extChartAt I p).symm ((w 1).toFun 0) := by
      apply congrArg (extChartAt I p).symm
      rw [show w 0 = u 0 + c • timeH1.rampUp (partitionIntervalLength t 0) ze from rfl,
        show w 1 = u 1 + c • timeH1.rampDown (partitionIntervalLength t 1) ze from rfl,
        timeH1.toFun_add _ _ ⟨(hL 0).le, le_rfl⟩,
        timeH1.toFun_smul _ _ ⟨(hL 0).le, le_rfl⟩,
        timeH1.toFun_add _ _ ⟨le_rfl, (hL 1).le⟩,
        timeH1.toFun_smul _ _ ⟨le_rfl, (hL 1).le⟩,
        timeH1.rampUp_end (hL 0), timeH1.rampDown_zero (hL 1), hnode']
    have hc' := hcmp w hwtar hw0 hw2 hwnode
    simp only [Fin.sum_univ_two] at hc'
    rw [show w 0 = u 0 + c • timeH1.rampUp (partitionIntervalLength t 0) ze from rfl,
      show w 1 = u 1 + c • timeH1.rampDown (partitionIntervalLength t 1) ze from rfl] at hc'
    rw [show (0 : Fin 2).castSucc = (0 : Fin 3) by rfl,
      show (1 : Fin 2).castSucc = (1 : Fin 3) by
        apply Fin.ext
        rfl] at hc'
    simpa only [phi, zero_smul, add_zero] using hc'
  have hzero := hphimin.deriv_eq_zero
  rw [hphi.deriv] at hzero
  have hscale : 0 < s1 * s0 := mul_pos hs1 hs0
  have hinner : inner Real
      (chartGramOp (I := I) S.family p
        (T - (t 0 + partitionIntervalLength t 0) ^ 2,
          (u 0).toFun (partitionIntervalLength t 0)) (q0 (partitionIntervalLength t 0))) z =
      inner Real
        (chartGramOp (I := I) S.family p
          (T - (t 1) ^ 2, (u 1).toFun 0) (q1 0)) z := by
    simp only [ze, real_inner_smul_right] at hzero
    nlinarith
  have hend : t 0 + partitionIntervalLength t 0 = t 1 := by
    change t 0 + (t 1 - t 0) = t 1
    ring
  rw [hu0d ⟨(hL 0).le, le_rfl⟩, hu1d ⟨le_rfl, (hL 1).le⟩]
  simpa only [hend, add_zero, hnode'] using hinner

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Matching/SameChartMomentum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/AdjacentSegments.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

private theorem segment_before {m : Nat} {i j : Fin m} (hij : i < j) :
    i.succ ≤ j.castSucc := by
  exact Fin.succ_le_castSucc_iff.mpr hij

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] in
theorem lChartAction_adjacent_pair_le_of_lRegularizedAction_minimizer
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k))
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (q : Fin (m + 1))
    (hpos0 : t q.castSucc.castSucc < t q.castSucc.succ)
    (hpos1 : t q.succ.castSucc < t q.succ.succ)
    (v0 : timeH1 E (partitionIntervalLength t q.castSucc))
    (v1 : timeH1 E (partitionIntervalLength t q.succ))
    (htar0 : MapsTo v0.toFun (Icc (0 : Real) (partitionIntervalLength t q.castSucc))
      (extChartAt I (p q.castSucc)).target)
    (htar1 : MapsTo v1.toFun (Icc (0 : Real) (partitionIntervalLength t q.succ))
      (extChartAt I (p q.succ)).target)
    (hv0 : (extChartAt I (p q.castSucc)).symm (v0.toFun 0) =
      gamma (t q.castSucc.castSucc))
    (hv2 : (extChartAt I (p q.succ)).symm
      (v1.toFun (partitionIntervalLength t q.succ)) = gamma (t q.succ.succ))
    (hvnode : (extChartAt I (p q.castSucc)).symm
        (v0.toFun (partitionIntervalLength t q.castSucc)) =
      (extChartAt I (p q.succ)).symm (v1.toFun 0)) :
    lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) (u q.castSucc) +
        lChartAction S T (t q.succ.castSucc) (p q.succ) (u q.succ) ≤
      lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) v0 +
        lChartAction S T (t q.succ.castSucc) (p q.succ) v1 := by
  classical
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  change lChartAction S T (t i.castSucc) (p i) (u i) +
      lChartAction S T (t j.castSucc) (p j) (u j) ≤
    lChartAction S T (t i.castSucc) (p i) v0 +
      lChartAction S T (t j.castSucc) (p j) v1
  have hij : i.val + 1 = j.val := rfl
  change timeH1 E (partitionIntervalLength t i) at v0
  change timeH1 E (partitionIntervalLength t j) at v1
  change MapsTo v0.toFun (Icc (0 : Real) (partitionIntervalLength t i))
    (extChartAt I (p i)).target at htar0
  change MapsTo v1.toFun (Icc (0 : Real) (partitionIntervalLength t j))
    (extChartAt I (p j)).target at htar1
  change (extChartAt I (p i)).symm (v0.toFun 0) = gamma (t i.castSucc) at hv0
  change (extChartAt I (p j)).symm (v1.toFun (partitionIntervalLength t j)) =
    gamma (t j.succ) at hv2
  change (extChartAt I (p i)).symm (v0.toFun (partitionIntervalLength t i)) =
    (extChartAt I (p j)).symm (v1.toFun 0) at hvnode
  change t i.castSucc < t i.succ at hpos0
  change t j.castSucc < t j.succ at hpos1
  let hposi := hpos0
  let hposj := hpos1
  have hij' : i < j := by
    exact Fin.mk_lt_mk.mpr (by omega)
  have hijne : i ≠ j := ne_of_lt hij'
  have hmid : t i.succ = t j.castSucc := by rfl
  let tw : Fin 3 → Real :=
    Fin.cases (t i.castSucc)
      (Fin.cases (t j.castSucc) (Fin.cases (t j.succ) fun k ↦ Fin.elim0 k))
  let pw : Fin 2 → M := Fin.cases (p i) (Fin.cases (p j) fun k ↦ Fin.elim0 k)
  let vw : (k : Fin 2) → timeH1 E (partitionIntervalLength tw k) :=
    Fin.cases v0 (Fin.cases v1 fun k ↦ Fin.elim0 k)
  have htw0 : tw 0 = t i.castSucc := rfl
  have htw1 : tw 1 = t j.castSucc := by
    rw [show (1 : Fin 3) = Fin.succ 0 by rfl]
    rfl
  have htw2 : tw 2 = t j.succ := by
    rw [show (2 : Fin 3) = Fin.succ (Fin.succ 0) by rfl]
    rfl
  have hpw0 : pw 0 = p i := rfl
  have hpw1 : pw 1 = p j := by
    rw [show (1 : Fin 2) = Fin.succ 0 by rfl]
    rfl
  have htw0c : tw (0 : Fin 2).castSucc = t i.castSucc := rfl
  have htw0s : tw (0 : Fin 2).succ = t j.castSucc := rfl
  have htw1c : tw (1 : Fin 2).castSucc = t j.castSucc := by
    change tw (Fin.succ 0) = t j.castSucc
    rfl
  have htw1s : tw (1 : Fin 2).succ = t j.succ := by
    change tw (Fin.succ (Fin.succ 0)) = t j.succ
    rfl
  have htw1cStep : tw (Fin.succ (0 : Fin 1)).castSucc = t j.castSucc := rfl
  have htw1sStep : tw (Fin.succ (0 : Fin 1)).succ = t j.succ := rfl
  have htwLast : tw (Fin.last 2) = t j.succ := rfl
  have hvw0 : (vw 0).toFun = v0.toFun := rfl
  have hvw1 : (vw 1).toFun = v1.toFun := by
    change (vw (Fin.succ 0)).toFun = v1.toFun
    rfl
  have hvw1Step : (vw (Fin.succ (0 : Fin 1))).toFun = v1.toFun := rfl
  have hpw1Step : pw (Fin.succ (0 : Fin 1)) = p j := rfl
  have htw : Monotone tw := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    exact Fin.cases
      (by rw [htw0c, htw0s]; exact hposi.le)
      (Fin.cases (by rw [htw1cStep, htw1sStep]; exact hposj.le)
        fun z ↦ Fin.elim0 z) k
  have hvwtar : ∀ k, MapsTo (vw k).toFun
      (Icc (0 : Real) (partitionIntervalLength tw k)) (extChartAt I (pw k)).target := by
    intro k
    exact Fin.cases
      (by
        rw [hvw0, hpw0]
        simp only [partitionIntervalLength]
        rw [htw0c, htw0s]
        exact htar0)
      (Fin.cases (by
          rw [hvw1Step, hpw1Step]
          simp only [partitionIntervalLength]
          rw [htw1cStep, htw1sStep]
          exact htar1)
        fun z ↦ Fin.elim0 z) k
  have hvwnode : (extChartAt I (pw 0)).symm
        ((vw 0).toFun (partitionIntervalLength tw 0)) =
      (extChartAt I (pw 1)).symm ((vw 1).toFun 0) := by
    rw [hvw0, hvw1, hpw0, hpw1]
    simp only [partitionIntervalLength]
    rw [htw0c, htw0s]
    exact hvnode
  have hregw : ∀ s ∈ Icc (tw 0) (tw (Fin.last 2)),
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg s
    constructor
    · rw [← ht0]
      exact (htmono (Fin.zero_le i.castSucc)).trans hs.1
    · rw [← htlast]
      exact hs.2.trans (htmono (Fin.le_last j.succ))
  obtain ⟨gammaW, hgammaW, hsrcW, hrepW, hW0, hW2, _alphaW, _wW,
      _halphaW, _halphaW0, _halphaW2, _hsrcAW, _hrepAW, _hwW, _huniformW,
      _hactW⟩ :=
    exists_contMDiff_one_lRegularizedAction_approximation_of_compatible_chartH1_pair (I := I) S hMet hSc T tw htw pw vw hvwtar hvwnode hregw
  have hWleft : gammaW (t i.castSucc) = gamma (t i.castSucc) := by
    have hW0' := hW0
    rw [htw0, hpw0, hvw0] at hW0'
    exact hW0'.trans hv0
  have hWright : gammaW (t j.succ) = gamma (t j.succ) := by
    have hW2' := hW2
    rw [htwLast, hpw1, hvw1] at hW2'
    simp only [partitionIntervalLength] at hW2'
    rw [htw1c, htw1s] at hW2'
    exact hW2'.trans hv2
  let win : Set Real := Icc (t i.castSucc) (t j.succ)
  let gammaV : Real → M := Set.piecewise win gammaW gamma
  have hwinle : t i.castSucc ≤ t j.succ :=
    hposi.le.trans (hmid.le.trans hposj.le)
  have hgammaV : Continuous gammaV := by
    apply hgammaW.piecewise (s := win)
    · intro s hs
      have hs' : s ∈ ({t i.castSucc, t j.succ} : Set Real) := by
        simpa only [win, frontier_Icc hwinle] using hs
      rcases hs' with hs | hs
      · simpa only [hs] using hWleft
      · have hse : s = t j.succ := by simpa only [mem_singleton_iff] using hs
        simpa only [hse] using hWright
    · exact hgamma
  have hgammaV_win {s : Real} (hs : s ∈ win) : gammaV s = gammaW s :=
    win.piecewise_eq_of_mem gammaW gamma hs
  have hgammaV_out {s : Real} (hs : s ∉ win) : gammaV s = gamma s :=
    win.piecewise_eq_of_notMem gammaW gamma hs
  have hgammaV_left : gammaV (t i.castSucc) = gamma (t i.castSucc) := by
    rw [hgammaV_win ⟨le_rfl, hwinle⟩, hWleft]
  have hgammaV_right : gammaV (t j.succ) = gamma (t j.succ) := by
    rw [hgammaV_win ⟨hwinle, le_rfl⟩, hWright]
  have hother (k : Fin (m + 2)) (hki : k ≠ i) (hkj : k ≠ j) {s : Real}
      (hs : s ∈ Icc (t k.castSucc) (t k.succ)) : gammaV s = gamma s := by
    by_cases hsw : s ∈ win
    · have hcases : k < i ∨ j < k := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact Or.inl hlt
        · have hik : i.val < k.val := hgt
          have hkjv : k.val ≠ j.val := by
            intro heq
            apply hkj
            exact Fin.ext heq
          have hjk : j.val < k.val := by
            change q.val < k.val at hik
            change k.val ≠ q.val + 1 at hkjv
            change q.val + 1 < k.val
            omega
          exact Or.inr (Fin.mk_lt_mk.mpr hjk)
      rcases hcases with hleft | hright
      · have hle : t k.succ ≤ t i.castSucc := htmono (segment_before hleft)
        have heq : s = t i.castSucc := le_antisymm (hs.2.trans hle) hsw.1
        simpa only [heq] using hgammaV_left
      · have hle : t j.succ ≤ t k.castSucc := htmono (segment_before hright)
        have heq : s = t j.succ := le_antisymm hsw.2 (hle.trans hs.1)
        simpa only [heq] using hgammaV_right
    · exact hgammaV_out hsw
  let uv : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k) :=
    Function.update (Function.update u i v0) j v1
  have huv_i : uv i = v0 := by
    dsimp only [uv]
    rw [Function.update_of_ne hijne, Function.update_self]
  have huv_j : uv j = v1 := by
    dsimp only [uv]
    rw [Function.update_self]
  have huv_other (k : Fin (m + 2)) (hki : k ≠ i) (hkj : k ≠ j) :
      uv k = u k := by
    dsimp only [uv]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hsrcV : ∀ k, MapsTo gammaV
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source := by
    intro k s hs
    by_cases hki : k = i
    · subst k
      rw [hgammaV_win ⟨hs.1, hs.2.trans (hmid.le.trans hposj.le)⟩]
      exact hsrcW 0 (by rw [htw0c, htw0s]; exact hs)
    · by_cases hkj : k = j
      · subst k
        have hleft : t i.castSucc ≤ s :=
          hposi.le.trans (hmid.le.trans hs.1)
        rw [hgammaV_win ⟨hleft, hs.2⟩]
        exact hsrcW 1 (by rw [htw1c, htw1s]; exact hs)
      · rw [hother k hki hkj hs]
        exact hsrc k hs
  have hrepV : ∀ k, EqOn (uv k).toFun
      (fun r ↦ extChartAt I (p k) (gammaV (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)) := by
    intro k r hr
    have hs : t k.castSucc + r ∈ Icc (t k.castSucc) (t k.succ) := by
      change r ∈ Icc (0 : Real) (t k.succ - t k.castSucc) at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    by_cases hki : k = i
    · subst k
      rw [huv_i]
      change v0.toFun r =
        extChartAt I (p i) (gammaV (t i.castSucc + r))
      rw [hgammaV_win ⟨hs.1, hs.2.trans (hmid.le.trans hposj.le)⟩]
      rw [← hvw0, ← hpw0, ← htw0c]
      exact hrepW 0 hr
    · by_cases hkj : k = j
      · subst k
        have hleft : t i.castSucc ≤ t j.castSucc + r :=
          hposi.le.trans (hmid.le.trans hs.1)
        rw [huv_j]
        change v1.toFun r =
          extChartAt I (p j) (gammaV (t j.castSucc + r))
        rw [hgammaV_win ⟨hleft, hs.2⟩]
        rw [← hvw1, ← hpw1, ← htw1c]
        exact hrepW 1 hr
      · rw [huv_other k hki hkj]
        change (u k).toFun r =
          extChartAt I (p k) (gammaV (t k.castSucc + r))
        rw [hother k hki hkj hs]
        exact hrep k hr
  have hstart : gammaV a = gamma a := by
    by_cases hs : a ∈ win
    · have haleft : a ≤ t i.castSucc := by
        rw [← ht0]
        exact htmono (Fin.zero_le i.castSucc)
      have heq : a = t i.castSucc := le_antisymm haleft hs.1
      simpa only [heq] using hgammaV_left
    · exact hgammaV_out hs
  have hend : gammaV b = gamma b := by
    by_cases hs : b ∈ win
    · have hrightb : t j.succ ≤ b := by
        rw [← htlast]
        exact htmono (Fin.le_last j.succ)
      have heq : b = t j.succ := le_antisymm hs.2 hrightb
      simpa only [heq] using hgammaV_right
    · exact hgammaV_out hs
  obtain ⟨alpha, _w, halpha, halphaa, halphab, _hsrcA, _hrepA, _hw,
      _huniform, hact⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T a b t htmono ht0 htlast p
      gammaV uv hsrcV hrepV hreg
  have hneg : Tendsto (fun n ↦ -lRegularizedAction S T (alpha n) a b) atTop
      (nhds (-lRegularizedAction S T gammaV a b)) :=
    continuousAt_neg.tendsto.comp hact
  have hglobal : lRegularizedAction S T gamma a b ≤ lRegularizedAction S T gammaV a b := by
    have hlim := le_of_tendsto' hneg fun n ↦ neg_le_neg
      (hmin (alpha n) (halpha n) ((halphaa n).trans hstart)
        ((halphab n).trans hend))
    linarith
  let F : Fin (m + 2) → Real := fun k ↦
    lChartAction S T (t k.castSucc) (p k) (u k)
  let G : Fin (m + 2) → Real := fun k ↦
    lChartAction S T (t k.castSucc) (p k) (uv k)
  have hsum : ∑ k, F k ≤ ∑ k, G k := by
    rw [show (∑ k, F k) = lRegularizedAction S T gamma a b from
      (lRegularizedAction_eq_sum_lChartAction S hMet hSc T a b t htmono ht0 htlast p gamma
        u hsrc hrep hreg).symm]
    rw [show (∑ k, G k) = lRegularizedAction S T gammaV a b from
      (lRegularizedAction_eq_sum_lChartAction S hMet hSc T a b t htmono ht0 htlast p gammaV
        uv hsrcV hrepV hreg).symm]
    exact hglobal
  let R : Finset (Fin (m + 2)) := (Finset.univ.erase i).erase j
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hijne.symm, Finset.mem_univ j⟩
  have hFsum : ∑ k, F k = (∑ k ∈ R, F k) + F i + F j := by
    rw [show (∑ k, F k) = (∑ k ∈ Finset.univ.erase i, F k) + F i from
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm]
    rw [show (∑ k ∈ Finset.univ.erase i, F k) =
        (∑ k ∈ R, F k) + F j from (Finset.sum_erase_add _ _ hjmem).symm]
    ring
  have hGsum : ∑ k, G k = (∑ k ∈ R, G k) + G i + G j := by
    rw [show (∑ k, G k) = (∑ k ∈ Finset.univ.erase i, G k) + G i from
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm]
    rw [show (∑ k ∈ Finset.univ.erase i, G k) =
        (∑ k ∈ R, G k) + G j from (Finset.sum_erase_add _ _ hjmem).symm]
    ring
  have hrest : (∑ k ∈ R, G k) = ∑ k ∈ R, F k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := by
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [G, F, huv_other k hki hkj]
  rw [hFsum, hGsum, hrest] at hsum
  have hGi : G i = lChartAction S T (t i.castSucc) (p i) v0 := by
    simp only [G, huv_i]
  have hGj : G j = lChartAction S T (t j.castSucc) (p j) v1 := by
    simp only [G, huv_j]
  rw [hGi, hGj] at hsum
  dsimp only [F] at hsum
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/AdjacentSegments.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/RefinedSegments.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Function MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] in
omit [FiniteDimensional ℝ E] in
private theorem toFun_cast {a b : Real} (h : a = b) (v : timeH1 E b) :
    ((h.symm ▸ v : timeH1 E a).toFun) = v.toFun := by
  subst b
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private theorem act_cast {a b : Real} (h : a = b)
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (p : M)
    (v : timeH1 E b) :
    lChartAction S T s p (h.symm ▸ v : timeH1 E a) = lChartAction S T s p v := by
  subst b
  rfl

private theorem ins_cast_of_ne {m : Nat} (j k : Fin (m + 2)) (hkj : k ≠ j) :
    ((j.castSucc).succAbove k).castSucc =
      (j.castSucc.succ).succAbove k.castSucc := by
  apply Fin.ext
  simp only [Fin.val_castSucc, Fin.succAbove]
  split_ifs <;> simp_all <;> omega

private theorem ins_succ {m : Nat} (j k : Fin (m + 2)) :
    ((j.castSucc).succAbove k).succ =
      (j.castSucc.succ).succAbove k.succ := by
  apply Fin.ext
  simp only [Fin.val_succ, Fin.succAbove]
  split_ifs
  all_goals simp_all
  omega

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] in
theorem lChartAction_refined_adjacent_pair_le_of_lRegularizedAction_minimizer
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k))
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (q : Fin (m + 1)) (c : Real)
    (hpos0 : t q.castSucc.castSucc < t q.castSucc.succ)
    (hc0 : t q.succ.castSucc < c) (hc1 : c < t q.succ.succ)
    (uHead : timeH1 E (c - t q.succ.castSucc))
    (hsrcHead : MapsTo gamma (Icc (t q.succ.castSucc) c)
      (chartAt H (p q.castSucc)).source)
    (hrepHead : EqOn uHead.toFun
      (fun r ↦ extChartAt I (p q.castSucc)
        (gamma (t q.succ.castSucc + r)))
      (Icc (0 : Real) (c - t q.succ.castSucc)))
    (v0 : timeH1 E (partitionIntervalLength t q.castSucc))
    (v1 : timeH1 E (c - t q.succ.castSucc))
    (htar0 : MapsTo v0.toFun (Icc (0 : Real) (partitionIntervalLength t q.castSucc))
      (extChartAt I (p q.castSucc)).target)
    (htar1 : MapsTo v1.toFun
      (Icc (0 : Real) (c - t q.succ.castSucc))
      (extChartAt I (p q.castSucc)).target)
    (hv0 : (extChartAt I (p q.castSucc)).symm (v0.toFun 0) =
      gamma (t q.castSucc.castSucc))
    (hv2 : (extChartAt I (p q.castSucc)).symm
      (v1.toFun (c - t q.succ.castSucc)) = gamma c)
    (hvnode : (extChartAt I (p q.castSucc)).symm
        (v0.toFun (partitionIntervalLength t q.castSucc)) =
      (extChartAt I (p q.castSucc)).symm (v1.toFun 0)) :
    lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) (u q.castSucc) +
        lChartAction S T (t q.succ.castSucc) (p q.castSucc) uHead ≤
      lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) v0 +
        lChartAction S T (t q.succ.castSucc) (p q.castSucc) v1 := by
  classical
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  have hij : i < j := by
    change q.val < q.val + 1
    omega
  let head : Fin (m + 3) := j.castSucc
  let node : Fin (m + 4) := head.succ
  let tr : Fin (m + 4) → Real := Fin.insertNth node c t
  let pr : Fin (m + 3) → M := Fin.insertNth head (p i) p
  have hheadNode : head.castSucc = node.succAbove j.castSucc := by
    change j.castSucc.castSucc = j.castSucc.succ.succAbove j.castSucc
    exact (Fin.succAbove_succ_self j.castSucc).symm
  have htailIdx : head.succAbove j = j.succ := by
    exact Fin.succAbove_castSucc_self j
  have htailNode : (head.succAbove j).castSucc = node := by
    rw [htailIdx]
    apply Fin.ext
    rfl
  have htrHead0 : tr head.castSucc = t j.castSucc := by
    rw [hheadNode]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have htrHead1 : tr head.succ = c := by
    simp only [tr, node, Fin.insertNth_apply_same]
  have htrTail0 : tr (head.succAbove j).castSucc = c := by
    rw [htailNode]
    simp only [tr, Fin.insertNth_apply_same]
  have htrTail1 : tr (head.succAbove j).succ = t j.succ := by
    rw [show (head.succAbove j).succ = node.succAbove j.succ by
      simpa only [head, node] using ins_succ j j]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have htrOld0 (k : Fin (m + 2)) (hkj : k ≠ j) :
      tr (head.succAbove k).castSucc = t k.castSucc := by
    rw [show (head.succAbove k).castSucc = node.succAbove k.castSucc by
      simpa only [head, node] using ins_cast_of_ne j k hkj]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have htrOld1 (k : Fin (m + 2)) :
      tr (head.succAbove k).succ = t k.succ := by
    rw [show (head.succAbove k).succ = node.succAbove k.succ by
      simpa only [head, node] using ins_succ j k]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have haTail : 0 ≤ c - t j.castSucc := sub_nonneg.mpr hc0.le
  let uTail0 : timeH1 E (partitionIntervalLength t j - (c - t j.castSucc)) :=
    timeH1.slice (u j) (c - t j.castSucc) (partitionIntervalLength t j) haTail le_rfl
  have hHeadLen : partitionIntervalLength tr head = c - t j.castSucc := by
    simp only [partitionIntervalLength, htrHead0, htrHead1]
  have hTailLen : partitionIntervalLength tr (head.succAbove j) =
      partitionIntervalLength t j - (c - t j.castSucc) := by
    simp only [partitionIntervalLength, htrTail0, htrTail1]
    ring
  have hOldLen (k : Fin (m + 2)) (hkj : k ≠ j) :
      partitionIntervalLength tr (head.succAbove k) = partitionIntervalLength t k := by
    simp only [partitionIntervalLength, htrOld0 k hkj, htrOld1 k]
  let ur : (k : Fin (m + 3)) → timeH1 E (partitionIntervalLength tr k) :=
    Fin.insertNth head (hHeadLen.symm ▸ uHead) fun k ↦
      if hkj : k = j then by
        subst k
        exact hTailLen.symm ▸ uTail0
      else (hOldLen k hkj).symm ▸ u k
  have hprHead : pr head = p i := by
    simp only [pr, Fin.insertNth_apply_same]
  have hprOld (k : Fin (m + 2)) : pr (head.succAbove k) = p k := by
    simp only [pr, Fin.insertNth_apply_succAbove]
  have hurHead : ur head = hHeadLen.symm ▸ uHead := by
    simp only [ur, Fin.insertNth_apply_same]
  have hurTail : ur (head.succAbove j) = hTailLen.symm ▸ uTail0 := by
    simp only [ur, Fin.insertNth_apply_succAbove]
    split
    · rfl
    · contradiction
  have hurOld (k : Fin (m + 2)) (hkj : k ≠ j) :
      ur (head.succAbove k) = (hOldLen k hkj).symm ▸ u k := by
    simp only [ur, Fin.insertNth_apply_succAbove, dite_eq_right hkj]
  have htrMono : Monotone tr := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    induction k using head.succAboveCases with
    | x =>
        apply sub_nonneg.mp
        change 0 ≤ partitionIntervalLength tr head
        rw [hHeadLen]
        exact sub_nonneg.mpr hc0.le
    | p k =>
        by_cases hkj : k = j
        · subst k
          apply sub_nonneg.mp
          change 0 ≤ partitionIntervalLength tr (head.succAbove j)
          rw [hTailLen]
          simp only [partitionIntervalLength]
          linarith
        · apply sub_nonneg.mp
          change 0 ≤ partitionIntervalLength tr (head.succAbove k)
          rw [hOldLen k hkj]
          exact sub_nonneg.mpr (htmono Fin.castSucc_lt_succ.le)
  have hsrcR : ∀ k, MapsTo gamma
      (Icc (tr k.castSucc) (tr k.succ)) (chartAt H (pr k)).source := by
    intro k
    induction k using head.succAboveCases with
    | x =>
        rw [htrHead0, htrHead1, hprHead]
        exact hsrcHead
    | p k =>
        by_cases hkj : k = j
        · subst k
          rw [htrTail0, htrTail1, hprOld]
          intro s hs
          exact hsrc j ⟨hc0.le.trans hs.1, hs.2⟩
        · rw [htrOld0 k hkj, htrOld1 k, hprOld]
          exact hsrc k
  have hrepR : ∀ k, EqOn (ur k).toFun
      (fun r ↦ extChartAt I (pr k) (gamma (tr k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength tr k)) := by
    intro k r hr
    induction k using head.succAboveCases with
    | x =>
        have hr' : r ∈ Icc (0 : Real) (c - t j.castSucc) := by
          simpa only [hHeadLen] using hr
        have hh := hrepHead hr'
        rw [hurHead, htrHead0, hprHead]
        rw [toFun_cast hHeadLen uHead]
        simpa only [i, j] using hh
    | p k =>
        by_cases hkj : k = j
        · subst k
          have hr' : r ∈ Icc (0 : Real)
              (partitionIntervalLength t j - (c - t j.castSucc)) := by
            simpa only [hTailLen] using hr
          have hs := timeH1.slice_toFun (u j) (c - t j.castSucc)
            (partitionIntervalLength t j) haTail le_rfl hr'
          have harg : c - t j.castSucc + r ∈ Icc (0 : Real) (partitionIntervalLength t j) := by
            constructor
            · linarith [hc0.le, hr'.1]
            · linarith [hr'.2]
          have hu := hrep j harg
          rw [hurTail, htrTail0, hprOld]
          rw [toFun_cast hTailLen uTail0]
          rw [hs, hu]
          change extChartAt I (p j) (gamma
              (t j.castSucc + (c - t j.castSucc + r))) =
            extChartAt I (p j) (gamma (c + r))
          rw [show t j.castSucc + (c - t j.castSucc + r) = c + r by ring]
        · have hr' : r ∈ Icc (0 : Real) (partitionIntervalLength t k) := by
            simpa only [hOldLen k hkj] using hr
          have hu := hrep k hr'
          rw [hurOld k hkj, htrOld0 k hkj, hprOld]
          rw [toFun_cast (hOldLen k hkj) (u k)]
          exact hu
  have hjne0 : (0 : Fin (m + 2)) ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, j, Fin.val_succ] at hv
    omega
  have hheadZero : head.succAbove (0 : Fin (m + 2)) = 0 := by
    apply Fin.ext
    simp only [head, j, Fin.val_zero, Fin.succAbove]
    split_ifs <;> simp_all
  have htr0 : tr 0 = t 0 := by
    have hz := htrOld0 (0 : Fin (m + 2)) hjne0
    simpa only [hheadZero, Fin.castSucc_zero] using hz
  have hnodeNeLast : node ≠ Fin.last (m + 3) := by
    apply Fin.ne_of_lt
    change q.val + 2 < m + 3
    omega
  have hlastMap : node.succAbove (Fin.last (m + 2)) = Fin.last (m + 3) :=
    Fin.succAbove_ne_last_last hnodeNeLast
  have htrLast : tr (Fin.last (m + 3)) = t (Fin.last (m + 2)) := by
    rw [← hlastMap]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have hine : i ≠ j := ne_of_lt hij
  have hleftIdx : head.succAbove i = i.castSucc := by
    simpa only [head] using Fin.succAbove_castSucc_of_lt j i hij
  have hheadIdx : i.succ = head := by
    apply Fin.ext
    rfl
  have htrLeft0 : tr i.castSucc.castSucc = t i.castSucc := by
    calc
      tr i.castSucc.castSucc = tr (head.succAbove i).castSucc := by
        rw [hleftIdx]
      _ = t i.castSucc := htrOld0 i hine
  have htrLeft1 : tr i.castSucc.succ = t i.succ := by
    rw [← hleftIdx]
    exact htrOld1 i
  have hprLeft : pr i.castSucc = p i := by
    rw [← hleftIdx]
    exact hprOld i
  have hLeftLen : partitionIntervalLength tr i.castSucc = partitionIntervalLength t i := by
    rw [← hleftIdx]
    exact hOldLen i hine
  have hHeadLen' : partitionIntervalLength tr i.succ = c - t j.castSucc := by
    rw [hheadIdx]
    exact hHeadLen
  have htrHead0' : tr i.succ.castSucc = t j.castSucc := by
    rw [hheadIdx]
    exact htrHead0
  have hprHead' : pr i.succ = p i := by
    rw [hheadIdx]
    exact hprHead
  have hurLeft : ur i.castSucc = hLeftLen.symm ▸ u i := by
    have hsigma := congrArg (fun k ↦ Sigma.mk k (ur k)) hleftIdx
    have hindex : HEq (ur (head.succAbove i)) (ur i.castSucc) :=
      (Sigma.mk.inj_iff.mp hsigma).2
    have hcastOld : HEq ((hOldLen i hine).symm ▸ u i) (u i) :=
      eqRec_heq (hOldLen i hine).symm (u i)
    have hcastLeft : HEq (hLeftLen.symm ▸ u i) (u i) :=
      eqRec_heq hLeftLen.symm (u i)
    apply eq_of_heq
    exact hindex.symm.trans (heq_of_eq (hurOld i hine)) |>.trans
      hcastOld |>.trans hcastLeft.symm
  let v0r : timeH1 E (partitionIntervalLength tr i.castSucc) := hLeftLen.symm ▸ v0
  let v1r : timeH1 E (partitionIntervalLength tr i.succ) := hHeadLen'.symm ▸ v1
  have hv0rFun : v0r.toFun = v0.toFun := by
    exact toFun_cast hLeftLen v0
  have hv1rFun : v1r.toFun = v1.toFun := by
    exact toFun_cast hHeadLen' v1
  have htar0r : MapsTo v0r.toFun (Icc (0 : Real) (partitionIntervalLength tr i.castSucc))
      (extChartAt I (pr i.castSucc)).target := by
    rw [hv0rFun, hLeftLen, hprLeft]
    simpa only [i] using htar0
  have htar1r : MapsTo v1r.toFun (Icc (0 : Real) (partitionIntervalLength tr i.succ))
      (extChartAt I (pr i.succ)).target := by
    rw [hv1rFun, hHeadLen', hheadIdx, hprHead]
    simpa only [i, j] using htar1
  have hv0r : (extChartAt I (pr i.castSucc)).symm (v0r.toFun 0) =
      gamma (tr i.castSucc.castSucc) := by
    rw [hv0rFun, hprLeft, htrLeft0]
    simpa only [i] using hv0
  have hv2r : (extChartAt I (pr i.succ)).symm
      (v1r.toFun (partitionIntervalLength tr i.succ)) = gamma (tr i.succ.succ) := by
    rw [hv1rFun, hHeadLen', hheadIdx, hprHead, htrHead1]
    simpa only [i, j] using hv2
  have hvnoder : (extChartAt I (pr i.castSucc)).symm
        (v0r.toFun (partitionIntervalLength tr i.castSucc)) =
      (extChartAt I (pr i.succ)).symm (v1r.toFun 0) := by
    rw [hv0rFun, hv1rFun, hLeftLen, hprLeft, hheadIdx, hprHead]
    simpa only [i] using hvnode
  have hposLeft : tr i.castSucc.castSucc < tr i.castSucc.succ := by
    rw [htrLeft0, htrLeft1]
    simpa only [i] using hpos0
  have hposHead : tr i.succ.castSucc < tr i.succ.succ := by
    rw [hheadIdx, htrHead0, htrHead1]
    simpa only [j] using hc0
  have hcmpR := lChartAction_adjacent_pair_le_of_lRegularizedAction_minimizer (I := I) S hMet hSc T a b
    (m := m + 1) tr htrMono (htr0.trans ht0) (htrLast.trans htlast)
    pr gamma hgamma ur hsrcR hrepR hreg hmin i hposLeft hposHead
    v0r v1r htar0r htar1r hv0r hv2r hvnoder
  have hActLeft :
      lChartAction S T (tr i.castSucc.castSucc) (pr i.castSucc) (ur i.castSucc) =
        lChartAction S T (t i.castSucc) (p i) (u i) := by
    rw [htrLeft0, hprLeft, hurLeft]
    exact act_cast hLeftLen S T (t i.castSucc) (p i) (u i)
  have hActHead :
      lChartAction S T (tr i.succ.castSucc) (pr i.succ) (ur i.succ) =
        lChartAction S T (t j.castSucc) (p i) uHead := by
    rw [hheadIdx, htrHead0, hprHead, hurHead]
    exact act_cast hHeadLen S T (t j.castSucc) (p i) uHead
  have hActV0 :
      lChartAction S T (tr i.castSucc.castSucc) (pr i.castSucc) v0r =
        lChartAction S T (t i.castSucc) (p i) v0 := by
    rw [htrLeft0, hprLeft]
    exact act_cast hLeftLen S T (t i.castSucc) (p i) v0
  have hActV1 :
      lChartAction S T (tr i.succ.castSucc) (pr i.succ) v1r =
        lChartAction S T (t j.castSucc) (p i) v1 := by
    rw [htrHead0', hprHead']
    exact act_cast hHeadLen' S T (t j.castSucc) (p i) v1
  rw [hActLeft, hActHead, hActV0, hActV1] at hcmpR
  simpa only [i, j] using hcmpR

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/RefinedSegments.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Matching/VelocityAtNodes.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_velocity_eq_at_partition_nodes
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (ht0 : t 0 = a) (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k))
    (hpos : ∀ k : Fin (m + 2), t k.castSucc < t k.succ)
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (q : Fin (m + 1)) :
    tangentCoordChange I (p q.castSucc) (p q.succ)
        (gamma (t q.succ.castSucc))
        (derivWithin (u q.castSucc).toFun
          (Icc (0 : Real) (partitionIntervalLength t q.castSucc))
          (partitionIntervalLength t q.castSucc)) =
      derivWithin (u q.succ).toFun
        (Icc (0 : Real) (partitionIntervalLength t q.succ)) 0 := by
  classical
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  have hij : i.succ = j.castSucc := rfl
  have hpos0 : t i.castSucc < t i.succ := hpos i
  have hpos1 : t j.castSucc < t j.succ := hpos j
  have htmono : Monotone t := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    exact (hpos k).le
  have hleft (k : Fin (m + 2)) : a ≤ t k.castSucc := by
    rw [← ht0]
    exact htmono (Fin.zero_le _)
  have hright (k : Fin (m + 2)) : t k.succ ≤ b := by
    rw [← htlast]
    exact htmono (Fin.le_last _)
  have hchart : ∀ k, MapsTo (u k).toFun
      (Icc (0 : Real) (partitionIntervalLength t k))
      (interior (extChartAt I (p k)).target) := by
    intro k r hr
    rw [hrep k hr]
    rw [(isOpen_extChartAt_target (I := I) (p k)).interior_eq]
    apply (extChartAt I (p k)).map_source
    rw [extChartAt_source]
    exact hsrc k ⟨by linarith [hr.1], by
      have hr2 : r ≤ t k.succ - t k.castSucc := by
        simpa only [partitionIntervalLength] using hr.2
      linarith⟩
  have hrecover (k : Fin (m + 2)) (r : Real)
      (hr : r ∈ Icc (0 : Real) (partitionIntervalLength t k)) :
      (extChartAt I (p k)).symm ((u k).toFun r) =
        gamma (t k.castSucc + r) := by
    rw [hrep k hr]
    apply (extChartAt I (p k)).left_inv
    rw [extChartAt_source]
    exact hsrc k ⟨by linarith [hr.1], by
      have hr2 : r ≤ t k.succ - t k.castSucc := by
        simpa only [partitionIntervalLength] using hr.2
      linarith⟩
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hlocal1 : IsLocalMinOn
      (lChartAction S T (t j.castSucc) (p j))
      (sameTimeEnds (u j)) (u j) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer (I := I) S hS.smoothMetric hSc T a b t htmono ht0 htlast
      p gamma hgamma u hsrc hrep hreg hmin j hpos1
  have hreg1 : ∀ r, r ∈ Icc (0 : Real) (partitionIntervalLength t j) →
      T - (t j.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    apply hreg (t j.castSucc + r)
    constructor
    · linarith [hleft j, hr.1]
    · have hr2 : r ≤ t j.succ - t j.castSucc := by
        simpa only [partitionIntervalLength] using hr.2
      linarith [hright j]
  obtain ⟨q1, _hq1c, _hq1ae, hu1c1, _hu1d⟩ :=
    lChartAction_minimizer_contDiffOn_one (I := I) S hS T (t j.castSucc) (p j)
      (by simpa only [partitionIntervalLength] using sub_pos.mpr hpos1)
      (u j) hreg1 (hchart j) hlocal1
  have hgamma1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc (t j.castSucc) (t j.succ)) :=
    curve_c1_local I (p j) gamma (u j) (hsrc j) (hrep j) hu1c1
  have hpNode : gamma (t j.castSucc) ∈ (chartAt H (p i)).source := by
    apply hsrc i
    rw [← hij]
    exact ⟨hpos0.le, le_rfl⟩
  let d : Real := (t j.castSucc + t j.succ) / 2
  have hjd : t j.castSucc < d := by
    dsimp only [d]
    linarith
  have hdj : d < t j.succ := by
    dsimp only [d]
    linarith
  have hgammaMid : ContinuousOn gamma (Icc (t j.castSucc) d) :=
    hgamma1.continuousOn.mono (Icc_subset_Icc le_rfl hdj.le)
  obtain ⟨c, hc0, hcd, hsrcHead⟩ :=
    DifferentialGeometry.Geometry.exists_chart_initial_segment (H := H)
      hjd hgammaMid hpNode
  have hc1 : c < t j.succ := hcd.trans_lt hdj
  let gammaHead : Real → M := fun r ↦ gamma (t j.castSucc + r)
  have hshiftHead : MapsTo (fun r : Real ↦ t j.castSucc + r)
      (Icc (0 : Real) (c - t j.castSucc))
      (Icc (t j.castSucc) (t j.succ)) := by
    intro r hr
    exact ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hc1.le]⟩
  have hgammaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gammaHead
      (Icc (0 : Real) (c - t j.castSucc)) :=
    hgamma1.comp (contDiffOn_const.add contDiffOn_id).contMDiffOn hshiftHead
  have hsrcHead0 : MapsTo gammaHead
      (Icc (0 : Real) (c - t j.castSucc))
      (chartAt H (p i)).source := by
    intro r hr
    exact hsrcHead ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
  let uHead : timeH1 E (c - t j.castSucc) :=
    chartTimeH1 I (sub_nonneg.mpr hc0.le) (p i) gammaHead hgammaHead hsrcHead0
  have huHead : EqOn uHead.toFun ((extChartAt I (p i)) ∘ gammaHead)
      (Icc (0 : Real) (c - t j.castSucc)) :=
    chartTimeH1_toFun I (sub_nonneg.mpr hc0.le) (p i)
      gammaHead hgammaHead hsrcHead0
  have huHeadC1 : ContDiffOn Real 1 uHead.toFun
      (Icc (0 : Real) (c - t j.castSucc)) :=
    (chartCoord_contDiff I (p i) gammaHead hgammaHead hsrcHead0).congr
      (fun r hr ↦ huHead hr)
  let th : Fin 3 → Real :=
    Fin.cases (t i.castSucc)
      (Fin.cases (t j.castSucc) (Fin.cases c fun k ↦ Fin.elim0 k))
  let uh : (k : Fin 2) → timeH1 E (partitionIntervalLength th k) :=
    Fin.cases (u i) (Fin.cases uHead fun k ↦ Fin.elim0 k)
  have hth0c : th (0 : Fin 2).castSucc = t i.castSucc := rfl
  have hth0s : th (0 : Fin 2).succ = t j.castSucc := rfl
  have hth1c : th (1 : Fin 2).castSucc = t j.castSucc := by
    change th (Fin.succ 0) = t j.castSucc
    rfl
  have hth1s : th (1 : Fin 2).succ = c := by
    change th (Fin.succ (Fin.succ 0)) = c
    rfl
  have hthMid : th (1 : Fin 3) = t j.castSucc := rfl
  have hth1cStep : th (Fin.succ (0 : Fin 1)).castSucc = t j.castSucc := rfl
  have hth1sStep : th (Fin.succ (0 : Fin 1)).succ = c := rfl
  have hthLen0 : partitionIntervalLength th 0 = partitionIntervalLength t i := by
    simp only [partitionIntervalLength]
    rw [hth0c, hth0s, ← congrArg t hij]
  have hthLen1 : partitionIntervalLength th 1 = c - t j.castSucc := by
    simp only [partitionIntervalLength]
    rw [hth1c, hth1s]
  have huh0 : (uh 0).toFun = (u i).toFun := rfl
  have huh1 : (uh 1).toFun = uHead.toFun := by
    change (uh (Fin.succ 0)).toFun = uHead.toFun
    rfl
  have huh0Step : (uh (0 : Fin 2)).toFun = (u i).toFun := rfl
  have huh1Step : (uh (Fin.succ (0 : Fin 1))).toFun = uHead.toFun := rfl
  have hthpos : ∀ k : Fin 2, th k.castSucc < th k.succ := by
    intro k
    exact Fin.cases
      (by rw [hth0c, hth0s]; exact hpos0)
      (Fin.cases (by rw [hth1cStep, hth1sStep]; exact hc0)
        fun z ↦ Fin.elim0 z) k
  have hthreg : ∀ k r, r ∈ Icc (0 : Real) (partitionIntervalLength th k) →
      T - (th k.castSucc + r) ^ 2 ∈ D.regular := by
    intro k r hr
    fin_cases k
    · change r ∈ Icc (0 : Real) (partitionIntervalLength th 0) at hr
      change T - (t i.castSucc + r) ^ 2 ∈ D.regular
      apply hreg (t i.castSucc + r)
      have hr2 : r ≤ t j.castSucc - t i.castSucc := by
        rw [hthLen0] at hr
        simpa only [partitionIntervalLength, congrArg t hij] using hr.2
      have hnodeRight : t j.castSucc ≤ b := by
        rw [← hij]
        exact hright i
      exact ⟨by linarith [hleft i, hr.1], by linarith [hr2, hnodeRight]⟩
    · change r ∈ Icc (0 : Real) (partitionIntervalLength th 1) at hr
      change T - (t j.castSucc + r) ^ 2 ∈ D.regular
      apply hreg (t j.castSucc + r)
      have hr2 : r ≤ c - t j.castSucc := by
        rw [hthLen1] at hr
        exact hr.2
      exact ⟨by linarith [hleft j, hr.1], by
        linarith [hr2, hc1.le, hright j]⟩
  have huhchart : ∀ k, MapsTo (uh k).toFun
      (Icc (0 : Real) (partitionIntervalLength th k))
      (interior (extChartAt I (p i)).target) := by
    intro k r hr
    fin_cases k
    · change r ∈ Icc (0 : Real) (partitionIntervalLength th 0) at hr
      change (uh 0).toFun r ∈ interior (extChartAt I (p i)).target
      rw [hthLen0] at hr
      rw [huh0]
      exact hchart i hr
    · change r ∈ Icc (0 : Real) (partitionIntervalLength th 1) at hr
      change (uh 1).toFun r ∈ interior (extChartAt I (p i)).target
      rw [hthLen1] at hr
      rw [huh1]
      rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq, huHead hr]
      apply (extChartAt I (p i)).map_source
      rw [extChartAt_source]
      exact hsrcHead0 hr
  have huhnode : (extChartAt I (p i)).symm
        ((uh 0).toFun (partitionIntervalLength th 0)) =
      (extChartAt I (p i)).symm ((uh 1).toFun 0) := by
    have hleftNode := hrecover i (partitionIntervalLength t i)
      ⟨by simpa only [partitionIntervalLength] using sub_nonneg.mpr hpos0.le, le_rfl⟩
    have hleftNode' : (extChartAt I (p i)).symm
        ((u i).toFun (partitionIntervalLength t i)) = gamma (t j.castSucc) := by
      simpa only [partitionIntervalLength, hij, add_sub_cancel] using hleftNode
    have hrightNode : (extChartAt I (p i)).symm (uHead.toFun 0) =
        gamma (t j.castSucc) := by
      rw [huHead ⟨le_rfl, sub_nonneg.mpr hc0.le⟩]
      simpa only [Function.comp_apply, gammaHead, add_zero] using
        (extChartAt I (p i)).left_inv (by
          rw [extChartAt_source]
          simpa only [gammaHead, add_zero] using
            hsrcHead0 ⟨le_rfl, sub_nonneg.mpr hc0.le⟩)
    rw [huh0, huh1, hthLen0]
    exact hleftNode'.trans hrightNode.symm
  have huhcmp : ∀ v : (k : Fin 2) → timeH1 E (partitionIntervalLength th k),
      (∀ k, MapsTo (v k).toFun (Icc (0 : Real) (partitionIntervalLength th k))
        (extChartAt I (p i)).target) →
      (extChartAt I (p i)).symm ((v 0).toFun 0) =
        (extChartAt I (p i)).symm ((uh 0).toFun 0) →
      (extChartAt I (p i)).symm ((v 1).toFun (partitionIntervalLength th 1)) =
        (extChartAt I (p i)).symm ((uh 1).toFun (partitionIntervalLength th 1)) →
      (extChartAt I (p i)).symm ((v 0).toFun (partitionIntervalLength th 0)) =
        (extChartAt I (p i)).symm ((v 1).toFun 0) →
      (∑ k : Fin 2, lChartAction S T (th k.castSucc) (p i) (uh k)) ≤
        ∑ k : Fin 2, lChartAction S T (th k.castSucc) (p i) (v k) := by
    intro v hvtar hv0 hv2 hvnode
    have hv0' : (extChartAt I (p i)).symm ((v 0).toFun 0) =
        gamma (t i.castSucc) := by
      rw [hv0]
      rw [huh0]
      simpa only [add_zero] using hrecover i 0 ⟨le_rfl, by
        simpa only [partitionIntervalLength] using sub_nonneg.mpr hpos0.le⟩
    have hv2' : (extChartAt I (p i)).symm
        ((v 1).toFun (c - t j.castSucc)) = gamma c := by
      have hv2a : (extChartAt I (p i)).symm
          ((v 1).toFun (c - t j.castSucc)) =
          (extChartAt I (p i)).symm (uHead.toFun (c - t j.castSucc)) := by
        have hv2u : (extChartAt I (p i)).symm
              ((v 1).toFun (partitionIntervalLength th 1)) =
            (extChartAt I (p i)).symm (uHead.toFun (partitionIntervalLength th 1)) := by
          rw [← huh1]
          exact hv2
        exact (congrArg (fun r ↦ (extChartAt I (p i)).symm ((v 1).toFun r))
          hthLen1.symm).trans (hv2u.trans
            (congrArg (fun r ↦ (extChartAt I (p i)).symm (uHead.toFun r))
              hthLen1))
      have huc : (extChartAt I (p i)).symm
          (uHead.toFun (c - t j.castSucc)) = gamma c := by
        rw [huHead ⟨sub_nonneg.mpr hc0.le, le_rfl⟩]
        simpa only [Function.comp_apply, gammaHead, add_sub_cancel] using
          (extChartAt I (p i)).left_inv (by
            rw [extChartAt_source]
            simpa only [gammaHead, add_sub_cancel] using
              hsrcHead0 ⟨sub_nonneg.mpr hc0.le, le_rfl⟩)
      exact hv2a.trans huc
    have hcast_toFun {x y : Real} (hxy : x = y) (w : timeH1 E x) :
        (hxy ▸ w : timeH1 E y).toFun = w.toFun := by
      subst y
      rfl
    let v0t : timeH1 E (partitionIntervalLength t i) := hthLen0 ▸ v 0
    let v1t : timeH1 E (c - t j.castSucc) := hthLen1 ▸ v 1
    have hv0tf : v0t.toFun = (v 0).toFun := hcast_toFun hthLen0 (v 0)
    have hv1tf : v1t.toFun = (v 1).toFun := hcast_toFun hthLen1 (v 1)
    have hvtar0 : MapsTo v0t.toFun (Icc (0 : Real) (partitionIntervalLength t i))
        (extChartAt I (p i)).target := by
      rw [hv0tf, ← hthLen0]
      exact hvtar 0
    have hvtar1 : MapsTo v1t.toFun (Icc (0 : Real) (c - t j.castSucc))
        (extChartAt I (p i)).target := by
      rw [hv1tf, ← hthLen1]
      exact hvtar 1
    have hv0t : (extChartAt I (p i)).symm (v0t.toFun 0) =
        gamma (t i.castSucc) := by
      rw [hv0tf]
      exact hv0'
    have hv2t : (extChartAt I (p i)).symm
        (v1t.toFun (c - t j.castSucc)) = gamma c := by
      rw [hv1tf]
      exact hv2'
    have hvnodet : (extChartAt I (p i)).symm
          (v0t.toFun (partitionIntervalLength t i)) =
        (extChartAt I (p i)).symm (v1t.toFun 0) := by
      rw [hv0tf, hv1tf, ← hthLen0]
      exact hvnode
    have hcast_act {x y : Real} (hxy : x = y) (s : Real) (p0 : M)
        (w : timeH1 E x) :
        lChartAction S T s p0 (hxy ▸ w : timeH1 E y) =
          lChartAction S T s p0 w := by
      subst y
      rfl
    have hcmp := lChartAction_refined_adjacent_pair_le_of_lRegularizedAction_minimizer (I := I) S hS.smoothMetric hSc T a b t htmono
      ht0 htlast p gamma hgamma u hsrc hrep hreg hmin q c hpos0 hc0 hc1
      uHead hsrcHead
      (by
        intro r hr
        simpa only [i, j, gammaHead, Function.comp_apply] using huHead hr)
      (by simpa only [i] using v0t)
      (by simpa only [j] using v1t)
      (by simpa only [i] using hvtar0)
      (by simpa only [i, j] using hvtar1)
      (by simpa only [i] using hv0t)
      (by simpa only [i, j] using hv2t)
      (by simpa only [i, j] using hvnodet)
    have hv0act : lChartAction S T (t i.castSucc) (p i) v0t =
        lChartAction S T (t i.castSucc) (p i) (v 0) :=
      hcast_act hthLen0 (t i.castSucc) (p i) (v 0)
    have hv1act : lChartAction S T (t j.castSucc) (p i) v1t =
        lChartAction S T (t j.castSucc) (p i) (v 1) :=
      hcast_act hthLen1 (t j.castSucc) (p i) (v 1)
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change lChartAction S T (t i.castSucc) (p i) (u i) +
        lChartAction S T (t j.castSucc) (p i) uHead ≤
      lChartAction S T (t i.castSucc) (p i) (v 0) +
        lChartAction S T (t j.castSucc) (p i) (v 1)
    rw [← hv0act, ← hv1act]
    simpa only [i, j] using hcmp
  have hmom := lChartAction_momentum_eq_of_pair_minimality (I := I) S hS T th (p i) uh hthpos hthreg
    huhchart huhnode huhcmp
  have hmom' : chartGramOp (I := I) S.family (p i)
        (T - (t j.castSucc) ^ 2, (u i).toFun (partitionIntervalLength t i))
        (derivWithin (u i).toFun
          (Icc (0 : Real) (partitionIntervalLength t i)) (partitionIntervalLength t i)) =
      chartGramOp (I := I) S.family (p i)
        (T - (t j.castSucc) ^ 2, uHead.toFun 0)
        (derivWithin uHead.toFun
          (Icc (0 : Real) (c - t j.castSucc)) 0) := by
    have hmom' := hmom
    rw [huh0, huh1, hthLen0, hthLen1, hthMid] at hmom'
    exact hmom'
  have hheadDeriv : derivWithin (u j).toFun
        (Icc (0 : Real) (partitionIntervalLength t j)) 0 =
      tangentCoordChange I (p i) (p j) (gamma (t j.castSucc))
        (derivWithin uHead.toFun
          (Icc (0 : Real) (c - t j.castSucc)) 0) := by
    have hchange := chartDeriv_head I (sub_pos.mpr hc0)
      (by simpa only [partitionIntervalLength] using sub_le_sub_right hc1.le (t j.castSucc))
      (p i) (p j) gammaHead uHead (u j) hsrcHead0
      (fun r hr ↦ hsrc j ⟨le_add_of_nonneg_right hr.1, by
        have hr2 : r ≤ c - t j.castSucc := hr.2
        linarith [hr2, hc1.le]⟩)
      huHead (by
        intro r hr
        have hr' : r ∈ Icc (0 : Real) (partitionIntervalLength t j) := by
          exact ⟨hr.1, by
            simpa only [partitionIntervalLength] using
              (show r ≤ t j.succ - t j.castSucc by linarith [hr.2, hc1.le])⟩
        simpa only [gammaHead, Function.comp_apply] using hrep j hr')
      huHeadC1 hu1c1
    simpa only [gammaHead, add_zero] using
      hchange ⟨le_rfl, sub_nonneg.mpr hc0.le⟩
  have hpSource : gamma (t j.castSucc) ∈ (extChartAt I (p i)).source := by
    rw [extChartAt_source]
    exact hpNode
  have hqSource : gamma (t j.castSucc) ∈ (extChartAt I (p j)).source := by
    rw [extChartAt_source]
    exact hsrc j ⟨le_rfl, hpos1.le⟩
  have hu0Node : (u i).toFun (partitionIntervalLength t i) =
      extChartAt I (p i) (gamma (t j.castSucc)) := by
    rw [hrep i ⟨by
      simpa only [partitionIntervalLength] using sub_nonneg.mpr hpos0.le, le_rfl⟩]
    simp only [partitionIntervalLength, hij, add_sub_cancel]
  have huHead0 : uHead.toFun 0 =
      extChartAt I (p i) (gamma (t j.castSucc)) := by
    simpa only [gammaHead, Function.comp_apply, add_zero] using
      huHead ⟨le_rfl, sub_nonneg.mpr hc0.le⟩
  let v₀ := derivWithin (u i).toFun
    (Icc (0 : Real) (partitionIntervalLength t i)) (partitionIntervalLength t i)
  let vh := derivWithin uHead.toFun (Icc (0 : Real) (c - t j.castSucc)) 0
  let v₁ := derivWithin (u j).toFun (Icc (0 : Real) (partitionIntervalLength t j)) 0
  let J := tangentCoordChange I (p i) (p j) (gamma (t j.castSucc))
  let Jrev := tangentCoordChange I (p j) (p i) (gamma (t j.castSucc))
  have hheadDeriv' : v₁ = J vh := by
    simpa only [v₁, J, vh] using hheadDeriv
  have hJrev (y : E) : J (Jrev y) = y := by
    calc
      J (Jrev y) =
          tangentCoordChange I (p j) (p j) (gamma (t j.castSucc)) y :=
        tangentCoordChange_comp (I := I) (w := p j) (x := p i)
          (y := p j) (z := gamma (t j.castSucc)) ⟨⟨hqSource, hpSource⟩, hqSource⟩
      _ = y := tangentCoordChange_self (I := I) hqSource
  have hmomCoord : chartGramOp (I := I) S.family (p i)
        (T - (t j.castSucc) ^ 2, extChartAt I (p i) (gamma (t j.castSucc))) v₀ =
      chartGramOp (I := I) S.family (p i)
        (T - (t j.castSucc) ^ 2, extChartAt I (p i) (gamma (t j.castSucc))) vh := by
    simpa only [v₀, vh, hu0Node, huHead0] using hmom'
  have hGram : chartGramOp (I := I) S.family (p j)
        (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))
        (J v₀) =
      chartGramOp (I := I) S.family (p j)
        (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))
        v₁ := by
    apply ext_inner_right Real
    intro y
    let z := Jrev y
    have hzy : J z = y := hJrev y
    calc
      inner Real
          (chartGramOp (I := I) S.family (p j)
            (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))
            (J v₀)) y =
        inner Real
          (chartGramOp (I := I) S.family (p j)
            (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))
            (J v₀)) (J z) := by rw [hzy]
      _ = inner Real
          (chartGramOp (I := I) S.family (p i)
            (T - (t j.castSucc) ^ 2, extChartAt I (p i) (gamma (t j.castSucc)))
            v₀) z :=
        (chartGramOp_change (I := I) S.family hpSource hqSource
          (T - (t j.castSucc) ^ 2) v₀ z).symm
      _ = inner Real
          (chartGramOp (I := I) S.family (p i)
            (T - (t j.castSucc) ^ 2, extChartAt I (p i) (gamma (t j.castSucc)))
            vh) z := by rw [hmomCoord]
      _ = inner Real
          (chartGramOp (I := I) S.family (p j)
            (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))
            (J vh)) (J z) :=
        chartGramOp_change (I := I) S.family hpSource hqSource
          (T - (t j.castSucc) ^ 2) vh z
      _ = inner Real
          (chartGramOp (I := I) S.family (p j)
            (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))
            v₁) y := by
        rw [← hzy, hheadDeriv']
  have htreg : T - (t j.castSucc) ^ 2 ∈ D.regular :=
    hreg (t j.castSucc) ⟨hleft j, (hpos1.le.trans (hright j))⟩
  have htarget : extChartAt I (p j) (gamma (t j.castSucc)) ∈
      interior (extChartAt I (p j)).target := by
    rw [(isOpen_extChartAt_target (I := I) (p j)).interior_eq]
    exact (extChartAt I (p j)).map_source hqSource
  have hunit : IsUnit
      (chartGramOp (I := I) S.family (p j)
        (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))) :=
    chartGramOp_unit (I := I) hS.smoothMetric
      (J := {T - (t j.castSucc) ^ 2})
      (by simpa only [singleton_subset_iff] using htreg)
      (p j) (K := {extChartAt I (p j) (gamma (t j.castSucc))})
      (by simpa only [singleton_subset_iff] using htarget) _ (by simp)
  have hinj : Function.Injective
      (chartGramOp (I := I) S.family (p j)
        (T - (t j.castSucc) ^ 2, extChartAt I (p j) (gamma (t j.castSucc)))) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  simpa only [i, j, J, v₀, v₁] using hinj hGram

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Matching/VelocityAtNodes.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/C1.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
private theorem lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition_aux
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (ht0 : t 0 = a) (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k))
    (hpos : ∀ k : Fin (m + 2), t k.castSucc < t k.succ)
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b) := by
  classical
  have ht : StrictMono t := by
    rw [Fin.strictMono_iff_lt_succ]
    exact hpos
  have huC1 : ∀ i, ContDiffOn Real 1 (u i).toFun
      (Icc (0 : Real) (partitionIntervalLength t i)) :=
    lRegularizedAction_minimizer_chart_piece_contDiffOn_one (I := I) S hS T a b t ht ht0 htlast p gamma hgamma
      u hsrc hrep hreg hmin
  have hpieceFin (i : Fin (m + 2)) :
      ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
        (Icc (t i.castSucc) (t i.succ)) :=
    curve_c1_local I (p i) gamma (u i) (hsrc i) (hrep i) (huC1 i)
  let tn : Nat → Real := fun k ↦
    if hk : k < m + 3 then t ⟨k, hk⟩ else b
  have htn (k : Nat) (hk : k < m + 3) : tn k = t ⟨k, hk⟩ := by
    simp only [tn, dite_eq_left hk]
  have htNat : ∀ k, k < m + 2 → tn k < tn (k + 1) := by
    intro k hk
    let i : Fin (m + 2) := ⟨k, hk⟩
    have hi0 : tn k = t i.castSucc := by
      rw [htn k (by omega)]
      congr 1
    have hi1 : tn (k + 1) = t i.succ := by
      rw [htn (k + 1) (by omega)]
      congr 1
    rw [hi0, hi1]
    exact hpos i
  have hpieceNat : ∀ k, k < m + 2 →
      ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
        (Icc (tn k) (tn (k + 1))) := by
    intro k hk
    let i : Fin (m + 2) := ⟨k, hk⟩
    have hi0 : tn k = t i.castSucc := by
      rw [htn k (by omega)]
      congr 1
    have hi1 : tn (k + 1) = t i.succ := by
      rw [htn (k + 1) (by omega)]
      congr 1
    rw [hi0, hi1]
    exact hpieceFin i
  have hnodeNat : ∀ k, 0 < k → k < m + 2 →
      derivWithin ((extChartAt I (gamma (tn k))) ∘ gamma)
          (Icc (tn (k - 1)) (tn k)) (tn k) =
        derivWithin ((extChartAt I (gamma (tn k))) ∘ gamma)
          (Icc (tn k) (tn (k + 1))) (tn k) := by
    intro k hk0 hk
    let q : Fin (m + 1) := ⟨k - 1, by omega⟩
    let i : Fin (m + 2) := q.castSucc
    let j : Fin (m + 2) := q.succ
    have hij : i.succ = j.castSucc := rfl
    have hprev : tn (k - 1) = t i.castSucc := by
      rw [htn (k - 1) (by omega)]
      congr 1
    have hnode : tn k = t j.castSucc := by
      rw [htn k (by omega)]
      congr 1
      apply Fin.ext
      simp only [j, q, Fin.val_castSucc, Fin.val_succ]
      omega
    have hnext : tn (k + 1) = t j.succ := by
      rw [htn (k + 1) (by omega)]
      congr 1
      apply Fin.ext
      simp only [j, q, Fin.val_succ]
      omega
    rw [hprev, hnode, hnext]
    have hpos0 : t i.castSucc < t i.succ := hpos i
    have hpos1 : t j.castSucc < t j.succ := hpos j
    have hgamma0 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
        (Icc (t i.castSucc) (t j.castSucc)) := by
      simpa only [hij] using hpieceFin i
    have hgamma1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
        (Icc (t j.castSucc) (t j.succ)) := hpieceFin j
    have hp0der : derivWithin ((extChartAt I (p i)) ∘ gamma)
          (Icc (t i.castSucc) (t j.castSucc)) (t j.castSucc) =
        derivWithin (u i).toFun
          (Icc (0 : Real) (partitionIntervalLength t i)) (partitionIntervalLength t i) := by
      have hshift := chartDeriv_shift
        (a := t i.castSucc) (b := t i.succ) (r := partitionIntervalLength t i)
        ((extChartAt I (p i)) ∘ gamma) (u i)
        (by
          intro r hr
          change (u i).toFun r = extChartAt I (p i)
            (gamma (t i.castSucc + r))
          exact hrep i (by simpa only [partitionIntervalLength] using hr))
        ⟨by simpa only [partitionIntervalLength] using sub_nonneg.mpr hpos0.le, le_rfl⟩
      simpa only [hij, partitionIntervalLength, add_sub_cancel] using hshift
    have hp1der : derivWithin ((extChartAt I (p j)) ∘ gamma)
          (Icc (t j.castSucc) (t j.succ)) (t j.castSucc) =
        derivWithin (u j).toFun (Icc (0 : Real) (partitionIntervalLength t j)) 0 := by
      have hshift := chartDeriv_shift
        (a := t j.castSucc) (b := t j.succ) (r := 0)
        ((extChartAt I (p j)) ∘ gamma) (u j)
        (by
          intro r hr
          change (u j).toFun r = extChartAt I (p j)
            (gamma (t j.castSucc + r))
          exact hrep j (by simpa only [partitionIntervalLength] using hr))
        ⟨le_rfl, by simpa only [partitionIntervalLength] using sub_nonneg.mpr hpos1.le⟩
      change derivWithin ((extChartAt I (p j)) ∘ gamma)
          (Icc (t j.castSucc) (t j.succ)) (t j.castSucc) =
        derivWithin (u j).toFun
          (Icc (0 : Real) (t j.succ - t j.castSucc)) 0
      convert hshift using 1
      · simp only [add_zero]
      · rfl
    have hp0src : gamma (t j.castSucc) ∈ (chartAt H (p i)).source := by
      apply hsrc i
      rw [← hij]
      exact ⟨hpos0.le, le_rfl⟩
    have hp1src : gamma (t j.castSucc) ∈ (chartAt H (p j)).source :=
      hsrc j ⟨le_rfl, hpos1.le⟩
    have hnodesrc : gamma (t j.castSucc) ∈
        (chartAt H (gamma (t j.castSucc))).source :=
      mem_chart_source H (gamma (t j.castSucc))
    have hp0ext : gamma (t j.castSucc) ∈ (extChartAt I (p i)).source := by
      rw [extChartAt_source]
      exact hp0src
    have hp1ext : gamma (t j.castSucc) ∈ (extChartAt I (p j)).source := by
      rw [extChartAt_source]
      exact hp1src
    have hnodeext : gamma (t j.castSucc) ∈
        (extChartAt I (gamma (t j.castSucc))).source := by
      rw [extChartAt_source]
      exact hnodesrc
    have hchange0 := chartDeriv_change I (p i) (gamma (t j.castSucc)) gamma
      hgamma0 ⟨by rw [← hij]; exact hpos0.le, le_rfl⟩
      (uniqueDiffOn_Icc (by simpa only [hij] using hpos0)
        (t j.castSucc) ⟨by rw [← hij]; exact hpos0.le, le_rfl⟩)
      (by simpa only [hij] using hsrc i) hnodesrc
    have hchange1 := chartDeriv_change I (p j) (gamma (t j.castSucc)) gamma
      hgamma1 ⟨le_rfl, hpos1.le⟩
      (uniqueDiffOn_Icc hpos1 (t j.castSucc) ⟨le_rfl, hpos1.le⟩)
      (hsrc j) hnodesrc
    have hvel : tangentCoordChange I (p i) (p j) (gamma (t j.castSucc))
          (derivWithin (u i).toFun
            (Icc (0 : Real) (partitionIntervalLength t i)) (partitionIntervalLength t i)) =
        derivWithin (u j).toFun (Icc (0 : Real) (partitionIntervalLength t j)) 0 := by
      simpa only [i, j] using
        lRegularizedAction_minimizer_velocity_eq_at_partition_nodes (I := I) S hS T a b t ht0 htlast p gamma hgamma u
          hpos hsrc hrep hreg hmin q
    rw [hchange0, hchange1, hp0der, hp1der, ← hvel]
    exact (tangentCoordChange_comp (I := I) (w := p i) (x := p j)
      (y := gamma (t j.castSucc)) (z := gamma (t j.castSucc))
      ⟨⟨hp0ext, hp1ext⟩, hnodeext⟩).symm
  have hfull := curve_c1_fin (I := I) (gamma := gamma) (t := tn)
    (m := m + 2) (by omega) htNat hpieceNat hnodeNat
  have htn0 : tn 0 = a := by
    rw [htn 0 (by omega)]
    exact ht0
  have htnlast : tn (m + 2) = b := by
    rw [htn (m + 2) (by omega)]
    rw [← htlast]
    congr 1
  simpa only [htn0, htnlast] using hfull

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (hm : 0 < m) (t : Fin (m + 1) → Real)
    (ht0 : t 0 = a) (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin m) → timeH1 E (partitionIntervalLength t k))
    (hpos : ∀ k : Fin m, t k.castSucc < t k.succ)
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b) := by
  classical
  cases m with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          have ht : StrictMono t := by
            rw [Fin.strictMono_iff_lt_succ]
            exact hpos
          have huC1 := lRegularizedAction_minimizer_chart_piece_contDiffOn_one (I := I) S hS T a b t ht ht0
            htlast p gamma hgamma u hsrc hrep hreg hmin (0 : Fin 1)
          have hpiece := curve_c1_local I (p 0) gamma (u 0) (hsrc 0)
            (hrep 0) huC1
          have hleft : t (0 : Fin 1).castSucc = a := by
            rw [show (0 : Fin 1).castSucc = (0 : Fin 2) by ext; rfl]
            exact ht0
          have hright : t (0 : Fin 1).succ = b := by
            rw [show (0 : Fin 1).succ = Fin.last 1 by ext; rfl]
            exact htlast
          simpa only [hleft, hright] using hpiece
      | succ n =>
          exact lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition_aux (I := I) S hS T a b t ht0 htlast p gamma
            hgamma u hpos hsrc hrep hreg hmin

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/C1.lean ======
