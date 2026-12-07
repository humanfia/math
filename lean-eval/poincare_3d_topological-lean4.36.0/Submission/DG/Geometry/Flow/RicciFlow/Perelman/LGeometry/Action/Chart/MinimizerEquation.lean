-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/MetricFamily/C1Velocity.lean, DifferentialGeometry/Geometry/Operator/Family/Gram/Christoffel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/EulerLagrangeEquation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/VelocityC1.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/MinimizerEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Regularity.C1Representative
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.C1Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.SpatialFirstVariation
import Submission.DG.Geometry.Operator.Family.Gram.Smoothness
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.ForceRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Variation.MovingMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.MomentumRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/MetricFamily/C1Velocity.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem exists_contDiffOn_one_velocity_representative_of_momentum {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (tau : Real → Real)
    (htau1 : ContDiffOn Real 1 tau (Icc (0 : Real) L))
    (htaureg : MapsTo tau (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hu1 : ContDiffOn Real 1 u.toFun (Icc (0 : Real) L))
    (p : Real → E)
    (hp : (fun t ↦ (2 : Real) •
      chartGramOp (I := I) G alpha (tau t, u.toFun t) (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : Real) L)] p)
    (hp1 : ContDiffOn Real 1 p (Icc (0 : Real) L)) :
    ∃ q : Real → E,
      ContDiffOn Real 1 q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  let J : Set Real := tau '' Icc (0 : Real) L
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact htaureg hr
  have hpair1 : ContDiffOn Real 1 (fun t ↦ (tau t, u.toFun t))
      (Icc (0 : Real) L) := htau1.prodMk hu1
  have hinv1 : ContDiffOn Real 1
      (fun t ↦ Ring.inverse
        (chartGramOp (I := I) G alpha (tau t, u.toFun t)))
      (Icc (0 : Real) L) := by
    exact ((chartGramInv_smooth (I := I) hG hJreg alpha hKchart).of_le
      (by norm_num)).comp hpair1 fun t ht ↦
        ⟨⟨t, ht, rfl⟩, huK ht⟩
  let q : Real → E := fun t ↦ (1 / 2 : Real) •
    Ring.inverse (chartGramOp (I := I) G alpha (tau t, u.toFun t)) (p t)
  refine ⟨q, (hinv1.clm_apply hp1).const_smul _, ?_⟩
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htime
  dsimp only [q]
  rw [← ht, ContinuousLinearMap.map_smul, smul_smul]
  have hunit := chartGramOp_unit (I := I) hG hJreg alpha hKchart
    (tau t, u.toFun t) ⟨⟨t, ⟨htime.1.le, htime.2.le⟩, rfl⟩,
      huK ⟨htime.1.le, htime.2.le⟩⟩
  have hmul := congrArg (fun A : E →L[Real] E ↦ A (u.deriv t))
    (Ring.inverse_mul_cancel _ hunit)
  have hhalf : (1 / 2 : Real) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  simpa only [mul_apply_eq_comp, one_apply_eq_self]
    using hmul.symm

theorem exists_contDiffOn_one_velocity_representative_of_weak_euler {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (tau : Real → Real)
    (htau1 : ContDiffOn Real 1 tau (Icc (0 : Real) L))
    (htaureg : MapsTo tau (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ chartGramOp (I := I) G alpha (tau t, u.toFun t))
        (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖chartGramOp (I := I) G alpha (tau t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : ContinuousOn F (Icc (0 : Real) L))
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun t ↦ chartGramOp (I := I) G alpha
            (tau t, u.toFun t)) hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E,
      ContDiffOn Real 1 q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q
        (Icc (0 : Real) L) := by
  obtain ⟨c, hmom, hp1, _⟩ := mom_rep_c1 hL
    (fun t ↦ chartGramOp (I := I) G alpha (tau t, u.toFun t))
    hA C hC u F hF hEuler
  let p : Real → E := fun t ↦ c + ∫ r in (0 : Real)..t, F r
  have hmom' : (fun t ↦ (2 : Real) •
      chartGramOp (I := I) G alpha (tau t, u.toFun t) (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : Real) L)] p := by
    simpa only [p] using hmom
  have hp1' : ContDiffOn Real 1 p (Icc (0 : Real) L) := by
    simpa only [p] using hp1
  obtain ⟨q0, hq0cont, hq0ae⟩ := exists_continuous_velocity_representative_of_momentum hG alpha tau
    htau1.continuousOn htaureg hKchart u huK p hmom' hp1'.continuousOn
  have hq0time : u.deriv =ᵐ[timeMeasure L] q0 := by
    simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      using hq0ae
  obtain ⟨hu1, _⟩ := toFun_c1_of_rep hL u q0 hq0cont hq0time
  obtain ⟨q, hq1, hqae⟩ := exists_contDiffOn_one_velocity_representative_of_momentum hG alpha tau htau1
    htaureg hKchart u huK hu1 p hmom' hp1'
  have hqtime : u.deriv =ᵐ[timeMeasure L] q := by
    simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      using hqae
  obtain ⟨_, hderiv⟩ := toFun_c1_of_rep hL u q hq1.continuousOn hqtime
  exact ⟨q, hq1, hqae, hderiv⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/MetricFamily/C1Velocity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Family/Gram/Christoffel.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Curvature

open Analysis.Parabolic.TensorSpectral
open Geometry.Operator
open Riemannian.AlongCurve
open Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

private lemma chartGramOp_eq_sum {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) (p : M)
    (z : Real × E) (u v : E) :
    inner Real (chartGramOp (I := I) G p z u) v =
      ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
        chartGramOnE (I := I) (G.metric z.1) p i j z.2 *
          chartCoord (E := E) i u * chartCoord (E := E) j v := by
  rw [chartGramOp, IsCoercive.gramCLM_apply,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  simpa only [chartGramOnE_def, chartCoord_def, Module.Basis.equivFun_apply] using
    (DifferentialGeometry.Tensor.Coordinates.chartGramBilin_apply (I := I) (M := M) (G.metric z.1) p
      ((extChartAt I p).symm z.2) u v)

theorem chartGram_spatial {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (p : M) {t : Real} {y : E} (ht : t ∈ D.regular)
    (hy : y ∈ interior (extChartAt I p).target) (q w : E) :
    (1 / 2 : Real) *
        inner Real (((fderiv Real (chartGramOp (I := I) G p) (t, y)) (0, w)) q) q =
      inner Real (chartGramOp (I := I) G p (t, y) q)
        (chartChristoffelContraction (I := I) (G.metric t) p q w y) := by
  classical
  let line : Real → E := fun s => y + s • w
  have hline : HasDerivAt line w 0 := by
    change HasDerivAt (fun s : Real => y + s • w) w 0
    convert (hasDerivAt_const (x := (0 : Real)) y).add
      ((hasDerivAt_id (x := (0 : Real))).smul_const w) using 1
    · ext s
      rfl
    · simp
  have hpair : HasDerivAt (fun s : Real => (t, line s)) (0, w) 0 :=
    (hasDerivAt_const (x := (0 : Real)) t).prodMk hline
  have hGram : DifferentiableAt Real (chartGramOp (I := I) G p) (t, y) := by
    have hs := chartGramOp_smooth (I := I) hG p
      (K := interior (extChartAt I p).target) Subset.rfl
    exact (hs.contDiffAt
      ((D.regular_isOpen.prod isOpen_interior).mem_nhds ⟨ht, hy⟩)).differentiableAt
        (by simp)
  have hOp : HasFDerivAt
      (fun z : Real × E => chartGramOp (I := I) G p z q)
      ((fderiv Real (chartGramOp (I := I) G p) (t, y)).flip q) (t, y) := by
    simpa using hGram.hasFDerivAt.clm_apply
      (hasFDerivAt_const (x := (t, y)) q)
  have hscalar : HasFDerivAt
      (fun z : Real × E => inner Real (chartGramOp (I := I) G p z q) q)
      ((fderivInnerCLM Real
          (chartGramOp (I := I) G p (t, y) q, q)).comp
        (((fderiv Real (chartGramOp (I := I) G p) (t, y)).flip q).prod 0))
      (t, y) :=
    hOp.inner Real (hasFDerivAt_const (x := (t, y)) q)
  have hpair' : HasDerivAt (fun s : Real => (t, y + s • w)) (0, w) 0 := by
    simpa only [line] using hpair
  have hscalar_line := HasFDerivAt.comp_hasDerivAt_of_eq
    (x := (0 : Real)) (hl := hscalar) (hf := hpair') (hy := by simp)
  have hscalar_line' : HasDerivAt
      (fun s : Real => inner Real (chartGramOp (I := I) G p (t, line s) q) q)
      (inner Real
        (((fderiv Real (chartGramOp (I := I) G p) (t, y)) (0, w)) q) q) 0 := by
    simpa [line, Function.comp_def] using hscalar_line
  let gamma : Real → M := fun s => (extChartAt I p).symm (line s)
  have hline_zero : line 0 = y := by simp [line]
  have hline_mem : ∀ᶠ s in 𝓝 (0 : Real),
      line s ∈ interior (extChartAt I p).target :=
    hline.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (hline_zero.symm ▸ hy))
  have hcurve_eq : chartCurve (I := I) p gamma =ᶠ[𝓝 (0 : Real)] line := by
    filter_upwards [hline_mem] with s hs
    exact (extChartAt I p).right_inv (interior_subset hs)
  have hcurve : HasDerivAt (chartCurve (I := I) p gamma) w 0 :=
    hline.congr_of_eventuallyEq hcurve_eq
  have hcurve_zero : chartCurve (I := I) p gamma 0 = y := by
    simpa [line] using hcurve_eq.eq_of_nhds
  have hcov := chartGramAlongCurve_hasDerivAt_covariant
    (I := I) (g := G.metric t) p gamma (fun _ => q) (fun _ => q)
    (uPrime := fun _ => w) (Vprime := fun _ => 0) (Wprime := fun _ => 0)
    hcurve (hcurve_zero.symm ▸ hy)
    (hasDerivAt_const (x := (0 : Real)) q)
    (hasDerivAt_const (x := (0 : Real)) q)
  let christ := chartChristoffelContraction (I := I) (G.metric t) p w q y
  have hchrist :
      chartChristoffelContraction (I := I) (G.metric t) p w q y = christ := rfl
  have hsum_left :
      (∑ l : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
        chartGramOnE (I := I) (G.metric t) p l j y *
          chartCoord (E := E) l christ * chartCoord (E := E) j q) =
        inner Real (chartGramOp (I := I) G p (t, y) christ) q := by
    exact (chartGramOp_eq_sum (I := I) G p (t, y) christ q).symm
  have hsum_right :
      (∑ i : Fin (Module.finrank Real E), ∑ l : Fin (Module.finrank Real E),
        chartGramOnE (I := I) (G.metric t) p i l y *
          chartCoord (E := E) i q * chartCoord (E := E) l christ) =
        inner Real (chartGramOp (I := I) G p (t, y) q) christ := by
    exact (chartGramOp_eq_sum (I := I) G p (t, y) q christ).symm
  have hsymm :
      inner Real (chartGramOp (I := I) G p (t, y) christ) q =
        inner Real (chartGramOp (I := I) G p (t, y) q) christ := by
    calc
      _ = inner Real christ (chartGramOp (I := I) G p (t, y) q) :=
        IsSelfAdjoint.isSymmetric (chartGramOp_self (I := I) G p (t, y)) christ q
      _ = _ := real_inner_comm _ _
  have hcov' : HasDerivAt
      (fun s => chartGramAlongCurve (I := I) (G.metric t) p gamma
        (fun _ => q) (fun _ => q) s)
      (2 * inner Real (chartGramOp (I := I) G p (t, y) q) christ) 0 := by
    convert hcov using 1
    simp only [hcurve_zero, zero_add]
    rw [hchrist, hsum_left, hsum_right, hsymm]
    ring
  have hfun :
      (fun s : Real => inner Real (chartGramOp (I := I) G p (t, line s) q) q) =ᶠ[𝓝 0]
        (fun s => chartGramAlongCurve (I := I) (G.metric t) p gamma
          (fun _ => q) (fun _ => q) s) := by
    filter_upwards [hcurve_eq] with s hs
    rw [chartGramAlongCurve_def, hs]
    exact chartGramOp_eq_sum (I := I) G p (t, line s) q q
  have hcov_line := hcov'.congr_of_eventuallyEq hfun
  have hderiv := hscalar_line'.unique hcov_line
  dsimp only [christ] at hderiv
  rw [chartChristoffelContraction_symm (I := I) (G.metric t) p q w y]
  linarith

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Family/Gram/Christoffel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/EulerLagrangeEquation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates (chartCoordCLM)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lGramPair_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (p : M)
    (u q : Real → E) (r : Real) (q' z : E)
    (ht : T - r ^ 2 ∈ D.regular)
    (hy : u r ∈ interior (extChartAt I p).target)
    (hu : HasDerivAt u (q r) r) (hq : HasDerivAt q q' r) :
    HasDerivAt
      (fun s ↦ inner Real
        (chartGramOp (I := I) S.family p (T - s ^ 2, u s) (q s)) z)
      (inner Real
          (chartGramOp (I := I) S.family p (T - r ^ 2, u r)
            (q' + chartChristoffelContraction (I := I)
              (S.base.metric (T - r ^ 2)) p (q r) (q r) (u r))) z +
        inner Real
          (chartGramOp (I := I) S.family p (T - r ^ 2, u r) (q r))
          (chartChristoffelContraction (I := I)
            (S.base.metric (T - r ^ 2)) p (q r) z (u r)) +
        4 * r * S.ricciAt (T - r ^ 2)
          ((extChartAt I p).symm (u r))
          (vec2 (trivFromE (I := I) p ((extChartAt I p).symm (u r)) (q r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) z))) r := by
  let w : Real → E × E := fun s ↦ (u s, q s)
  let wz : Real → E × E := fun s ↦ (u s, z)
  let alpha : Real → M := lPhaseCurve (I := I) p w
  let A : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) p w
  let Z : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) p wz
  let g := S.base.metric (T - r ^ 2)
  have htarget : ∀ᶠ s in nhds r, u s ∈ (extChartAt I p).target :=
    hu.continuousAt.eventually
      ((isOpen_extChartAt_target (I := I) p).mem_nhds (interior_subset hy))
  have hsource : alpha r ∈ (chartAt H p).source := by
    have hext : alpha r ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target (interior_subset hy)
    simpa only [extChartAt_source] using hext
  have hbase : alpha r ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsource
  have halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    simpa only [alpha, w] using
      lPhaseCurve_mdiff (I := I) p w r hu.differentiableAt hy
  have hAdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha A r) r := by
    simpa only [alpha, A, w] using
      lPhaseVelocity_diff (I := I) p w r hu.differentiableAt hq.differentiableAt hy
  have hconst : HasDerivAt (fun _ : Real ↦ z) 0 r := hasDerivAt_const r z
  have hZdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Z r) r := by
    have hz :=
      lPhaseVelocity_diff (I := I) p wz r hu.differentiableAt hconst.differentiableAt hy
    refine hz.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)
    rfl
  have hcurve_eq : chartCurve (I := I) p alpha =ᶠ[nhds r] u := by
    filter_upwards [htarget] with s hs
    exact (extChartAt I p).right_inv hs
  have hA_eq : chartRepAtBase (I := I) p alpha A =ᶠ[nhds r] q := by
    filter_upwards [htarget] with s hs
    have hssrc : alpha s ∈ (chartAt H p).source := by
      have hext : alpha s ∈ (extChartAt I p).source :=
        (extChartAt I p).map_target hs
      simpa only [extChartAt_source] using hext
    have hsbase : alpha s ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hssrc
    exact trivToE_trivFromE (I := I) p hsbase (q s)
  have hZ_eq : chartRepAtBase (I := I) p alpha Z =ᶠ[nhds r]
      (fun _ : Real ↦ z) := by
    filter_upwards [htarget] with s hs
    have hssrc : alpha s ∈ (chartAt H p).source := by
      have hext : alpha s ∈ (extChartAt I p).source :=
        (extChartAt I p).map_target hs
      simpa only [extChartAt_source] using hext
    have hsbase : alpha s ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hssrc
    exact trivToE_trivFromE (I := I) p hsbase z
  have hcovA : covDerivAlong (I := I) g alpha A r =
      trivFromE (I := I) p (alpha r)
        (q' + chartChristoffelContraction (I := I) g p
          (q r) (q r) (u r)) := by
    have hinv := covDeriv_chartAt (I := I) g alpha A r p
      halpha hsource hAdiff
    rw [chartCovDerivAlong_def, hA_eq.deriv_eq, hq.deriv,
      hcurve_eq.deriv_eq, hu.deriv, hA_eq.eq_of_nhds,
      hcurve_eq.eq_of_nhds] at hinv
    exact hinv.symm
  have hcovZ : covDerivAlong (I := I) g alpha Z r =
      trivFromE (I := I) p (alpha r)
        (chartChristoffelContraction (I := I) g p
          (q r) z (u r)) := by
    have hinv := covDeriv_chartAt (I := I) g alpha Z r p
      halpha hsource hZdiff
    rw [chartCovDerivAlong_def, hZ_eq.deriv_eq, hconst.deriv,
      hcurve_eq.deriv_eq, hu.deriv, hZ_eq.eq_of_nhds,
      hcurve_eq.eq_of_nhds, zero_add] at hinv
    exact hinv.symm
  have hmove := lRegularizedInner_deriv (I := I) S hS T alpha A Z r ht
    halpha hAdiff hZdiff
  refine (hmove.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [htarget] with s hs
    rw [chartGramOp_inner]
    rfl
  · rw [hcovA, hcovZ]
    rw [show alpha r = (extChartAt I p).symm (u r) from rfl]
    simp only [A, Z, w, wz, lPhaseVelocity, lPhaseCurve]
    have hgramA :
        (S.base.metric (T - r ^ 2)).inner ((extChartAt I p).symm (u r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r))
              (q' + chartChristoffelContraction (I := I) g p
                (q r) (q r) (u r)))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) z) =
          inner Real
            (chartGramOp (I := I) S.family p (T - r ^ 2, u r)
              (q' + chartChristoffelContraction (I := I) g p
                (q r) (q r) (u r))) z := by
      exact (chartGramOp_inner (I := I) S.family p (T - r ^ 2, u r)
        (q' + chartChristoffelContraction (I := I) g p
          (q r) (q r) (u r)) z).symm
    have hgramZ :
        (S.base.metric (T - r ^ 2)).inner ((extChartAt I p).symm (u r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) (q r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r))
              (chartChristoffelContraction (I := I) g p (q r) z (u r))) =
          inner Real (chartGramOp (I := I) S.family p
            (T - r ^ 2, u r) (q r))
            (chartChristoffelContraction (I := I) g p (q r) z (u r)) := by
      exact (chartGramOp_inner (I := I) S.family p (T - r ^ 2, u r) (q r)
        (chartChristoffelContraction (I := I) g p (q r) z (u r))).symm
    dsimp only [g] at hgramA hgramZ
    dsimp only [g]
    congr 1
    congr 1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lGramPair_shift
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a : Real) (p : M) (u q : Real → E) (r : Real) (q' z : E)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hy : u r ∈ interior (extChartAt I p).target)
    (hu : HasDerivAt u (q r) r) (hq : HasDerivAt q q' r) :
    HasDerivAt
      (fun x => inner Real
        (chartGramOp (I := I) S.family p
          (T - (a + x) ^ 2, u x) (q x)) z)
      (inner Real
          (chartGramOp (I := I) S.family p
            (T - (a + r) ^ 2, u r)
            (q' + chartChristoffelContraction (I := I)
              (S.base.metric (T - (a + r) ^ 2)) p
              (q r) (q r) (u r))) z +
        inner Real
          (chartGramOp (I := I) S.family p
            (T - (a + r) ^ 2, u r) (q r))
          (chartChristoffelContraction (I := I)
            (S.base.metric (T - (a + r) ^ 2)) p
            (q r) z (u r)) +
        4 * (a + r) * S.ricciAt (T - (a + r) ^ 2)
          ((extChartAt I p).symm (u r))
          (vec2 (trivFromE (I := I) p ((extChartAt I p).symm (u r)) (q r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) z))) r := by
  let U : Real → E := fun s => u (s - a)
  let Q : Real → E := fun s => q (s - a)
  have hshift : HasDerivAt (fun s : Real => s - a) 1 (a + r) := by
    simpa using (hasDerivAt_id (x := a + r)).sub_const a
  have har : a + r - a = r := by ring
  have hu' : HasDerivAt u (q r) (a + r - a) := by simpa only [har] using hu
  have hq' : HasDerivAt q q' (a + r - a) := by simpa only [har] using hq
  have hU : HasDerivAt U (Q (a + r)) (a + r) := by
    dsimp only [U, Q]
    rw [har]
    have h := hu'.scomp (h := fun s : Real => s - a) (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hQ : HasDerivAt Q q' (a + r) := by
    dsimp only [Q]
    have h := hq'.scomp (h := fun s : Real => s - a) (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have habs := lGramPair_deriv (I := I) S hS T p U Q (a + r) q' z
    (by simpa only [U, Q, add_sub_cancel_left] using ht)
    (by simpa only [U, Q, add_sub_cancel_left] using hy) hU hQ
  have hplus : HasDerivAt (fun x : Real => a + x) 1 r := by
    exact (hasDerivAt_id (𝕜 := Real) (x := r)).const_add a
  dsimp only [U, Q] at habs
  simp only [har] at habs
  have hcomp := habs.comp r hplus
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · change inner Real
        (chartGramOp (I := I) S.family p (T - (a + x) ^ 2, u x) (q x)) z =
      inner Real
        (chartGramOp (I := I) S.family p
          (T - (a + x) ^ 2, u (a + x - a)) (q (a + x - a))) z
    have hax : a + x - a = x := by ring
    rw [hax]
  · rw [har, mul_one]
    rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem lPosRep_apply
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E) (r : Real) (w : E) :
    lChartPositionDerivativeRepresentative (I := I) S T a p u q r w =
      (1 / 2 : Real) *
          inner Real
            (((fderiv Real (chartGramOp (I := I) S.family p)
              (T - (a + r) ^ 2, u.toFun r)) (0, w)) (q r)) (q r) +
        2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) w := by
  classical
  have hcoord (i : Fin (Module.finrank Real E)) :
      chartCoordCLM E i w = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w i := rfl
  have hkin :
      (∑ i : Fin (Module.finrank Real E),
        inner Real
            (((1 / 2 : Real) •
              (fderiv Real (chartGramOp (I := I) S.family p)
                (T - (a + r) ^ 2, u.toFun r))
                (0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) (q r)) (q r) *
          chartCoordCLM E i w) =
        (1 / 2 : Real) *
          inner Real
            (((fderiv Real (chartGramOp (I := I) S.family p)
              (T - (a + r) ^ 2, u.toFun r)) (0, w)) (q r)) (q r) := by
    simp_rw [hcoord]
    conv_rhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr w]
    simp only [smul_apply, real_inner_smul_left]
    change (∑ i : Fin (Module.finrank Real E),
        (1 / 2 : Real) *
          inner Real
            ((((fderiv Real (chartGramOp (I := I) S.family p)
              (T - (a + r) ^ 2, u.toFun r)).comp
                (ContinuousLinearMap.inr Real Real E))
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) (q r)) (q r) *
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w i) =
      (1 / 2 : Real) * inner Real
        ((((fderiv Real (chartGramOp (I := I) S.family p)
          (T - (a + r) ^ 2, u.toFun r)).comp
            (ContinuousLinearMap.inr Real Real E))
          (∑ i, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w i) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))
          (q r)) (q r)
    rw [map_sum, sum_apply, sum_inner]
    simp only [map_smul, smul_apply,
      real_inner_smul_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply]
    ring
  have hscal :
      (∑ i : Fin (Module.finrank Real E),
        2 * (a + r) ^ 2 *
            chartScalCov (I := I) S p
              (T - (a + r) ^ 2, u.toFun r) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) *
          chartCoordCLM E i w) =
        2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) w := by
    simp_rw [hcoord]
    conv_rhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr w]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [lChartPositionDerivativeRepresentative]
  simp only [sum_apply, smul_apply,
    smul_eq_mul]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (fun x y : Real => x + y) hkin hscal

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem lForcePair
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a : Real) (p : M) {L : Real} (u : timeH1 E L)
    (q : Real → E) (r : Real)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hy : u.toFun r ∈ interior (extChartAt I p).target) (w : E) :
    inner Real (lChartForceRepresentative (I := I) S T a p u q r) w =
      inner Real
          (chartGramOp (I := I) S.family p
            (T - (a + r) ^ 2, u.toFun r) (q r))
          (chartChristoffelContraction (I := I)
            (S.base.metric (T - (a + r) ^ 2)) p
            (q r) w (u.toFun r)) +
        2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) w := by
  rw [lChartForceRepresentative, ContinuousLinearMap.adjoint_inner_left]
  have hone (x : Real) : inner Real 1 x = x := by
    rw [real_inner_eq_re_inner, RCLike.inner_apply]
    simp
  rw [hone, lPosRep_apply]
  rw [chartGram_spatial (I := I) hS.smoothMetric p ht hy (q r) w]
  congr 1

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem lScalPair
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (p : M) {t : Real} {y : E} (ht : t ∈ D.regular)
    (hy : y ∈ interior (extChartAt I p).target) (w : E) :
    chartScalCov (I := I) S p (t, y) w =
      let x := (extChartAt I p).symm y
      (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (S.scalar t) x)
        (trivFromE (I := I) p x w) := by
  let x : M := (extChartAt I p).symm y
  let Y : TangentSpace I x := trivFromE (I := I) p x w
  have hyt : y ∈ (extChartAt I p).target := interior_subset hy
  have hxsrc : x ∈ (chartAt H p).source := by
    have hxext : x ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hyt
    simpa only [extChartAt_source] using hxext
  have hright : extChartAt I p x = y := (extChartAt I p).right_inv hyt
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hxsrc
  have hf : MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) x :=
    (scalarSmoothOfSolution (I := I) S t).mdifferentiableAt (by simp)
  rw [chartScalCov_apply (I := I) S hS p ht hy]
  change _ = (S.base.metric t).inner x
    (gradientFun (I := I) (S.base.metric t) (S.scalar t) x) Y
  rw [inner_gradientFun]
  have hmf := mfderiv_scalar_eq_chart_fderiv (I := I) p
    (S.scalar t) hxsrc (by simpa only [hright] using hy) hf Y
  rw [trivToE_trivFromE (I := I) p hxbase w, hright] at hmf
  exact hmf.symm

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
private theorem lAccelPair
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T s : Real) (p : M) {y : E}
    (ht : T - s ^ 2 ∈ D.regular)
    (hy : y ∈ interior (extChartAt I p).target) (q w : E) :
    let x := (extChartAt I p).symm y
    let A := trivFromE (I := I) p x q
    let Y := trivFromE (I := I) p x w
    inner Real
        (chartGramOp (I := I) S.family p (T - s ^ 2, y)
          (trivToE (I := I) p x (lRegularizedAccel S T s x A))) w =
      2 * s ^ 2 * chartScalCov (I := I) S p (T - s ^ 2, y) w -
        4 * s * S.ricciAt (T - s ^ 2) x (vec2 A Y) := by
  let x : M := (extChartAt I p).symm y
  let A : TangentSpace I x := trivFromE (I := I) p x q
  let Y : TangentSpace I x := trivFromE (I := I) p x w
  have hyt : y ∈ (extChartAt I p).target := interior_subset hy
  have hxsrc : x ∈ (chartAt H p).source := by
    have hxext : x ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hyt
    simpa only [extChartAt_source] using hxext
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hxsrc
  have hright : (extChartAt I p).symm y = x := rfl
  dsimp only
  rw [chartGramOp_inner]
  change (S.base.metric (T - s ^ 2)).inner x
      (trivFromE (I := I) p x
        (trivToE (I := I) p x (lRegularizedAccel S T s x A))) Y = _
  rw [trivFromE_trivToE (I := I) p hxbase]
  rw [(S.base.metric (T - s ^ 2)).symm x]
  rw [lRegularizedAccel_inner]
  rw [← lScalPair (I := I) S hS p ht hy w]
  have hric : S.ricciAt (T - s ^ 2) x (vec2 Y A) =
      S.ricciAt (T - s ^ 2) x (vec2 A Y) := by
    change metricRicciAt (I := I) (S.base.metric (T - s ^ 2)) x (vec2 Y A) =
      metricRicciAt (I := I) (S.base.metric (T - s ^ 2)) x (vec2 A Y)
    rw [metricRicciAt_apply_eq_ricciTensor,
      metricRicciAt_apply_eq_ricciTensor, ricciTensor_symm]
  rw [hric]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lChart_momentum_deriv_eq_force_iff_velocity_deriv_eq_lPhaseField
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a : Real) (p : M) {L : Real} (u : timeH1 E L)
    (q : Real → E) (r : Real)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hy : u.toFun r ∈ interior (extChartAt I p).target)
    (hu : HasDerivAt u.toFun (q r) r)
    (hq : DifferentiableAt Real q r) :
    deriv (fun z => chartGramOp (I := I) S.family p
      (T - (a + z) ^ 2, u.toFun z) (q z)) r =
        lChartForceRepresentative (I := I) S T a p u q r ↔
      deriv q r =
        (lPhaseField S T p (a + r) (u.toFun r, q r)).2 := by
  let mom : Real → E := fun z => chartGramOp (I := I) S.family p
    (T - (a + z) ^ 2, u.toFun z) (q z)
  let G : E →L[Real] E := chartGramOp (I := I) S.family p
    (T - (a + r) ^ 2, u.toFun r)
  let christ : E := chartChristoffelContraction (I := I)
    (S.base.metric (T - (a + r) ^ 2)) p (q r) (q r) (u.toFun r)
  let x : M := (extChartAt I p).symm (u.toFun r)
  let A : TangentSpace I x := trivFromE (I := I) p x (q r)
  let accel : E := trivToE (I := I) p x
    (lRegularizedAccel S T (a + r) x A)
  have harg : DifferentiableAt Real
      (fun z : Real => (T - (a + z) ^ 2, u.toFun z)) r := by
    exact (((differentiableAt_const (c := T)).sub
      (((differentiableAt_const (c := a)).add differentiableAt_id).pow 2)).prodMk
        hu.differentiableAt)
  have hGram : DifferentiableAt Real
      (chartGramOp (I := I) S.family p)
      (T - (a + r) ^ 2, u.toFun r) := by
    have hs := chartGramOp_smooth (I := I) hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
    exact (hs.contDiffAt
      ((D.regular_isOpen.prod isOpen_interior).mem_nhds ⟨ht, hy⟩)).differentiableAt
        (by simp)
  have hmom : DifferentiableAt Real mom r := by
    exact (hGram.comp r harg).clm_apply hq
  have hpair (z : E) :
      inner Real (deriv mom r) z =
        inner Real (G (deriv q r + christ)) z +
          inner Real (G (q r))
            (chartChristoffelContraction (I := I)
              (S.base.metric (T - (a + r) ^ 2)) p
              (q r) z (u.toFun r)) +
          4 * (a + r) * S.ricciAt (T - (a + r) ^ 2) x
            (vec2 A (trivFromE (I := I) p x z)) := by
    have hinner : HasDerivAt (fun s => inner Real (mom s) z)
        (inner Real (deriv mom r) z) r := by
      simpa only [inner_zero_right, zero_add] using
        hmom.hasDerivAt.inner Real (hasDerivAt_const r z)
    have hmove := lGramPair_shift (I := I) S hS T a p u.toFun q r
      (deriv q r) z ht hy hu hq.hasDerivAt
    exact hinner.unique hmove
  have hunit : IsUnit G := by
    exact chartGramOp_unit (I := I) hS.smoothMetric
      (J := {T - (a + r) ^ 2})
      (by simpa only [singleton_subset_iff] using ht) p
      (K := {u.toFun r})
      (by simpa only [singleton_subset_iff] using hy)
      (T - (a + r) ^ 2, u.toFun r) (by simp)
  have hinj : Function.Injective G :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  change deriv mom r = lChartForceRepresentative (I := I) S T a p u q r ↔ _
  constructor
  · intro heuler
    have hGramEq : G (deriv q r + christ) = G accel := by
      apply ext_inner_right Real
      intro z
      have hp := hpair z
      rw [heuler, lForcePair (I := I) S hS T a p u q r ht hy z] at hp
      have ha := lAccelPair (I := I) S hS T (a + r) p ht hy (q r) z
      change inner Real (G accel) z =
        2 * (a + r) ^ 2 *
            chartScalCov (I := I) S p
              (T - (a + r) ^ 2, u.toFun r) z -
          4 * (a + r) * S.ricciAt (T - (a + r) ^ 2) x
            (vec2 A (trivFromE (I := I) p x z)) at ha
      linarith
    have hsum : deriv q r + christ = accel := hinj hGramEq
    have hphase : deriv q r = -christ + accel := by
      rw [← hsum]
      abel
    simpa only [lPhaseField, christ, accel, x, A] using hphase
  · intro hphase
    have hphase' : deriv q r = -christ + accel := by
      simpa only [lPhaseField, christ, accel, x, A] using hphase
    have hsum : deriv q r + christ = accel := by
      rw [hphase']
      abel
    apply ext_inner_right Real
    intro z
    have hp := hpair z
    rw [hsum] at hp
    have ha := lAccelPair (I := I) S hS T (a + r) p ht hy (q r) z
    change inner Real (G accel) z =
      2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) z -
        4 * (a + r) * S.ricciAt (T - (a + r) ^ 2) x
          (vec2 A (trivFromE (I := I) p x z)) at ha
    rw [lForcePair (I := I) S hS T a p u q r ht hy z]
    linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/EulerLagrangeEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/VelocityC1.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lChartAction_minimizer_velocity_contDiffOn_one
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (q0 : Real → E) (hq0 : ContinuousOn q0 (Icc (0 : Real) L))
    (hq0ae : u.deriv =ᵐ[timeMeasure L] q0)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            (v.deriv r)) = 0) :
    ∃ q : Real → E,
      ContDiffOn Real 1 q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q
        (Icc (0 : Real) L) := by
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let K : Set E := u.toFun '' Icc (0 : Real) L
  have htau1 : ContDiffOn Real 1 tau (Icc (0 : Real) L) := by
    exact (contDiff_const.sub ((contDiff_const.add contDiff_id).pow 2)).contDiffOn
  have htaureg : MapsTo tau (Icc (0 : Real) L) D.regular := hreg
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact hchart hr
  have huK : MapsTo u.toFun (Icc (0 : Real) L) K :=
    fun r hr ↦ ⟨r, hr, rfl⟩
  obtain ⟨C, hA, hC⟩ := exists_chartGramOp_ae_bound hS.smoothMetric p tau
    htau1.continuousOn htaureg hKc hKchart u huK
  let F0 : Real → E := lChartForceRepresentative (I := I) S T a p u q0
  let F : Real → E := fun r ↦ (2 : Real) • F0 r
  have hF0 : ContinuousOn F0 (Icc (0 : Real) L) := by
    simpa only [F0] using
      continuousOn_lChartForceRepresentative (I := I) S hS T a p u q0 hreg hchart hq0
  have hF : ContinuousOn F (Icc (0 : Real) L) :=
    hF0.const_smul (2 : Real)
  have hraw : lChartForce (I := I) S T a p u =ᵐ[timeMeasure L] F0 := by
    simpa only [F0] using
      lChartForce_ae_eq_lChartForceRepresentative (I := I) S hS T a p u q0 hreg hchart hq0ae
  have hEuler' : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun r ↦ chartGramOp (I := I) S.family p
            (tau r, u.toFun r)) hA C hC u.deriv) v.deriv +
        ∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r) = 0 := by
    intro v hv0 hvL
    have he := hEuler v hv0 hvL
    have hmom : inner Real
        (timeOp (fun r ↦ chartGramOp (I := I) S.family p
          (tau r, u.toFun r)) hA C hC u.deriv) v.deriv =
        ∫ r in Icc (0 : Real) L,
          inner Real
            (chartGramOp (I := I) S.family p
              (tau r, u.toFun r) (u.deriv r)) (v.deriv r) := by
      rw [L2.inner_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [timeOp_apply_ae
        (fun r ↦ chartGramOp (I := I) S.family p
          (tau r, u.toFun r)) hA C hC u.deriv] with r hr
      rw [hr]
    have hkin : IntegrableOn
        (fun r ↦ inner Real
          (chartGramOp (I := I) S.family p
            (tau r, u.toFun r) (u.deriv r)) (v.deriv r))
        (Icc (0 : Real) L) volume := by
      change Integrable
        (fun r ↦ inner Real
          (chartGramOp (I := I) S.family p
            (tau r, u.toFun r) (u.deriv r)) (v.deriv r))
        (timeMeasure L)
      refine (L2.integrable_inner
        (timeOp (fun r ↦ chartGramOp (I := I) S.family p
          (tau r, u.toFun r)) hA C hC u.deriv) v.deriv).congr ?_
      filter_upwards [timeOp_apply_ae
        (fun r ↦ chartGramOp (I := I) S.family p
          (tau r, u.toFun r)) hA C hC u.deriv] with r hr
      rw [hr]
    have hforce : IntegrableOn
        (fun r ↦ inner Real (F0 r) (v.toFun r))
        (Icc (0 : Real) L) volume :=
      (hF0.inner v.continuousOn_toFun).integrableOn_compact isCompact_Icc
    have hFscale :
        (∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r)) =
          2 * ∫ r in Icc (0 : Real) L,
            inner Real (F0 r) (v.toFun r) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with r
      simp only [F, real_inner_smul_left]
    have hsum :
        (∫ r in Icc (0 : Real) L,
          inner Real
              (chartGramOp (I := I) S.family p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r) +
            inner Real (F0 r) (v.toFun r)) =
          ∫ r in Icc (0 : Real) L,
            inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
              inner Real
                (chartGramOp (I := I) S.family p
                  (tau r, u.toFun r) (u.deriv r)) (v.deriv r) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hraw] with r hr
      rw [hr]
      ring
    have he' :
        (∫ r in Icc (0 : Real) L,
          inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
            inner Real
              (chartGramOp (I := I) S.family p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) = 0 := by
      simpa only [tau, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc] using he
    rw [hmom, hFscale]
    calc
      2 * (∫ r in Icc (0 : Real) L,
          inner Real
            (chartGramOp (I := I) S.family p
              (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) +
          2 * ∫ r in Icc (0 : Real) L,
            inner Real (F0 r) (v.toFun r) =
          2 * ((∫ r in Icc (0 : Real) L,
            inner Real
              (chartGramOp (I := I) S.family p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) +
              ∫ r in Icc (0 : Real) L,
                inner Real (F0 r) (v.toFun r)) := by ring
      _ = 2 * ∫ r in Icc (0 : Real) L,
          (inner Real
              (chartGramOp (I := I) S.family p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r) +
            inner Real (F0 r) (v.toFun r)) := by
          rw [MeasureTheory.integral_add hkin hforce]
      _ = 2 * ∫ r in Icc (0 : Real) L,
          (inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
            inner Real
              (chartGramOp (I := I) S.family p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) := by
          rw [hsum]
      _ = 0 := by rw [he', mul_zero]
  exact exists_contDiffOn_one_velocity_representative_of_weak_euler hS.smoothMetric p hL tau htau1 htaureg
    hKchart u huK hA C hC F hF hEuler'

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

theorem lChartAction_minimizer_contDiffOn_two_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real} (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S T a p) (sameTimeEnds u) u) :
    ContDiffOn Real 2 u.toFun (Ioo (0 : Real) L) := by
  obtain ⟨q, P, _, _, hu1, huder, hP1, hPeq, _⟩ :=
    lChartAction_minimizer_momentum_contDiffOn_one_of_spatial_derivatives S hS T a p hL u
      hJ htime hreg hGramFd hScalFd hchart hmin
  have htau : ContDiffOn Real 1 (fun r : Real => T - (a + r) ^ 2)
      (Ioo (0 : Real) L) :=
    (contDiff_const.sub ((contDiff_const.add contDiff_id).pow 2)).contDiffOn
  have hq1 : ContDiffOn Real 1 q (Ioo (0 : Real) L) := by
    exact contDiffOn_chart_velocity_of_momentum hS.smoothMetric p
      (fun r : Real => T - (a + r) ^ 2) u.toFun q P htau (hu1.mono Ioo_subset_Icc_self) (hP1.mono Ioo_subset_Icc_self) hreg
      (fun r hr => hchart ⟨hr.1.le, hr.2.le⟩)
      (fun r hr => hPeq ⟨hr.1.le, hr.2.le⟩)
  have hderiv : ContDiffOn Real 1 (deriv u.toFun) (Ioo (0 : Real) L) := by
    apply hq1.congr
    intro r hr
    have hIcc : Icc (0 : Real) L ∈ nhds r :=
      mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
    rw [← derivWithin_of_mem_nhds hIcc]
    exact huder ⟨hr.1.le, hr.2.le⟩
  change ContDiffOn Real ((1 : ℕ∞ω) + 1) u.toFun (Ioo (0 : Real) L)
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
    ⟨(hu1.mono Ioo_subset_Icc_self).differentiableOn (by norm_num), by simp, hderiv⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/VelocityC1.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/MinimizerEquation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

theorem lChartAction_minimizer_acceleration_eq
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L,
      T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S T a p) (sameTimeEnds u) u) :
    ∀ r ∈ Ioo (0 : Real) L,
      let alpha : Real → M := fun s =>
        (extChartAt I p).symm (u.toFun (s - a))
      covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
          alpha (fun s => lVelocity (I := I) alpha s) (a + r) =
        lRegularizedAccel S T (a + r) (alpha (a + r))
          (lVelocity (I := I) alpha (a + r)) := by
  obtain ⟨q, P, hqcont, hqae, hu1, huder, hP1, hPeq, hPder⟩ :=
    lChartAction_minimizer_momentum_contDiffOn_one (I := I) S hS T a p hL u hreg hchart hmin
  have hEuler :=
    (lChartAction_weak_euler_lagrange_of_isLocalMinOn (I := I) S hS T a p hL u hreg hchart hmin).2
  obtain ⟨q1, hq1, _hq1ae, huder1⟩ :=
    lChartAction_minimizer_velocity_contDiffOn_one (I := I) S hS T a p hL u hreg hchart
      q hqcont hqae hEuler
  have hqq1 : EqOn q q1 (Icc (0 : Real) L) := by
    intro s hs
    exact (huder hs).symm.trans (huder1 hs)
  have hq1on : ContDiffOn Real 1 q (Icc (0 : Real) L) :=
    hq1.congr hqq1
  intro r hr
  have hrcc : r ∈ Icc (0 : Real) L := ⟨hr.1.le, hr.2.le⟩
  have hIcc : Icc (0 : Real) L ∈ nhds r :=
    mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
  have huAt : DifferentiableAt Real u.toFun r :=
    (hu1.differentiableOn (by norm_num) r hrcc).differentiableAt hIcc
  have huDeriv : deriv u.toFun r = q r := by
    rw [← derivWithin_of_mem_nhds hIcc]
    exact huder hrcc
  have hu : HasDerivAt u.toFun (q r) r :=
    huAt.hasDerivAt.congr_deriv huDeriv
  have hqAt : DifferentiableAt Real q r :=
    (hq1on.differentiableOn (by norm_num) r hrcc).differentiableAt hIcc
  have hPAt : DifferentiableAt Real P r :=
    (hP1.differentiableOn (by norm_num) r hrcc).differentiableAt hIcc
  have hPDeriv : deriv P r =
      (2 : Real) • lChartForceRepresentative (I := I) S T a p u q r := by
    rw [← derivWithin_of_mem_nhds hIcc]
    exact hPder hrcc
  have hPHas : HasDerivAt P
      ((2 : Real) • lChartForceRepresentative (I := I) S T a p u q r) r :=
    hPAt.hasDerivAt.congr_deriv hPDeriv
  let mom : Real → E := fun s =>
    chartGramOp (I := I) S.family p
      (T - (a + s) ^ 2, u.toFun s) (q s)
  have hPmom : P =ᶠ[nhds r] fun s => (2 : Real) • mom s := by
    exact hPeq.eventuallyEq_of_mem hIcc
  have htwo : HasDerivAt (fun s => (2 : Real) • mom s)
      ((2 : Real) • lChartForceRepresentative (I := I) S T a p u q r) r :=
    hPHas.congr_of_eventuallyEq hPmom.symm
  have hmom : HasDerivAt mom
      (lChartForceRepresentative (I := I) S T a p u q r) r := by
    convert htwo.const_smul (1 / 2 : Real) using 1
    · funext s
      simp only [Pi.smul_apply, smul_smul]
      norm_num
    · simp only [smul_smul]
      norm_num
  have hqDeriv : deriv q r =
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 :=
    (lChart_momentum_deriv_eq_force_iff_velocity_deriv_eq_lPhaseField (I := I) S hS T a p u q r
      (hreg r hrcc) (hchart hrcc) hu hqAt).mp (by
        simpa only [mom] using hmom.deriv)
  have hq : HasDerivAt q
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 r :=
    hqAt.hasDerivAt.congr_deriv hqDeriv
  let z : Real → E × E := fun s => (u.toFun (s - a), q (s - a))
  let alpha : Real → M := lPhaseCurve (I := I) p z
  let A : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) p z
  have hshift : HasDerivAt (fun s : Real => s - a) 1 (a + r) := by
    simpa using (hasDerivAt_id (x := a + r)).sub_const a
  have har : a + r - a = r := by ring
  have hu' : HasDerivAt u.toFun (q r) (a + r - a) := by
    simpa only [har] using hu
  have huShift : HasDerivAt (fun s => u.toFun (s - a)) (q r) (a + r) := by
    have h := hu'.scomp (h := fun s : Real => s - a) (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hq' : HasDerivAt q
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 (a + r - a) := by
    simpa only [har] using hq
  have hqShift : HasDerivAt (fun s => q (s - a))
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 (a + r) := by
    have h := hq'.scomp (h := fun s : Real => s - a) (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hz : HasDerivAt z (lPhaseField S T p (a + r) (z (a + r)))
      (a + r) := by
    have hpair := huShift.prodMk hqShift
    have hzval : z (a + r) = (u.toFun r, q r) := by
      simp only [z, har]
    rw [hzval]
    exact hpair.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hzpos : (z (a + r)).1 ∈
      interior (extChartAt I p).target := by
    simpa only [z, har] using hchart hrcc
  have hphase := lPhase_accel (I := I) S T p z (a + r) hz hzpos
  have hvel : EqOn (fun s => lVelocity (I := I) alpha s) A
      (Ioo a (a + L)) := by
    intro s hs
    have hsLocal : s - a ∈ Ioo (0 : Real) L := by
      constructor <;> linarith [hs.1, hs.2]
    have hscc : s - a ∈ Icc (0 : Real) L :=
      ⟨hsLocal.1.le, hsLocal.2.le⟩
    have hsIcc : Icc (0 : Real) L ∈ nhds (s - a) :=
      mem_of_superset (Ioo_mem_nhds hsLocal.1 hsLocal.2)
        Ioo_subset_Icc_self
    have husAt : DifferentiableAt Real u.toFun (s - a) :=
      (hu1.differentiableOn (by norm_num) (s - a) hscc).differentiableAt hsIcc
    have husDeriv : deriv u.toFun (s - a) = q (s - a) := by
      rw [← derivWithin_of_mem_nhds hsIcc]
      exact huder hscc
    have hus : HasDerivAt u.toFun (q (s - a)) (s - a) :=
      husAt.hasDerivAt.congr_deriv husDeriv
    have hsShift : HasDerivAt (fun x : Real => x - a) 1 s := by
      simpa using (hasDerivAt_id (x := s)).sub_const a
    have hzs : HasDerivAt (fun x : Real => (z x).1) (z s).2 s := by
      have h := hus.scomp s hsShift
      rw [one_smul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hzchart : (z s).1 ∈ interior (extChartAt I p).target := by
      simpa only [z] using hchart hscc
    change lVelocity (I := I) (lPhaseCurve (I := I) p z) s =
      lPhaseVelocity (I := I) p z s
    exact lPhase_velocity (I := I) p z s hzs hzchart
  have harIoo : a + r ∈ Ioo a (a + L) := by
    constructor <;> linarith [hr.1, hr.2]
  have hfield : (fun s => lVelocity (I := I) alpha s) =ᶠ[nhds (a + r)] A :=
    hvel.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds harIoo)
  change covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
      alpha (fun s => lVelocity (I := I) alpha s) (a + r) =
    lRegularizedAccel S T (a + r) (alpha (a + r))
      (lVelocity (I := I) alpha (a + r))
  calc
    covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
        alpha (fun s => lVelocity (I := I) alpha s) (a + r) =
      covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
        alpha A (a + r) :=
      covDerivAlong_congr_of_eventuallyEq
        (I := I) (S.base.metric (T - (a + r) ^ 2)) alpha hfield
    _ = lRegularizedAccel S T (a + r) (alpha (a + r)) (A (a + r)) := by
      simpa only [alpha, A] using hphase
    _ = lRegularizedAccel S T (a + r) (alpha (a + r))
        (lVelocity (I := I) alpha (a + r)) := by
      rw [hfield.eq_of_nhds]

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

theorem lChartAction_minimizer_acceleration_eq_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real} (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S T a p) (sameTimeEnds u) u) :
    ∀ r ∈ Ioo (0 : Real) L,
      let alpha : Real → M := fun s =>
        (extChartAt I p).symm (u.toFun (s - a))
      covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
          alpha (fun s => lVelocity (I := I) alpha s) (a + r) =
        lRegularizedAccel S T (a + r) (alpha (a + r))
          (lVelocity (I := I) alpha (a + r)) := by
  obtain ⟨q, P, hqcont, hqae, hu1, huder, hP1, hPeq, hPder⟩ :=
    lChartAction_minimizer_momentum_contDiffOn_one_of_spatial_derivatives (I := I) S hS T a p hL u
      hJ htime hreg hGramFd hScalFd hchart hmin
  have htau : ContDiffOn Real 1 (fun r : Real => T - (a + r) ^ 2)
      (Ioo (0 : Real) L) :=
    (contDiff_const.sub ((contDiff_const.add contDiff_id).pow 2)).contDiffOn
  have hq1 : ContDiffOn Real 1 q (Ioo (0 : Real) L) := by
    exact contDiffOn_chart_velocity_of_momentum hS.smoothMetric p
      (fun r : Real => T - (a + r) ^ 2) u.toFun q P htau (hu1.mono Ioo_subset_Icc_self) (hP1.mono Ioo_subset_Icc_self) hreg
      (fun r hr => hchart ⟨hr.1.le, hr.2.le⟩)
      (fun r hr => hPeq ⟨hr.1.le, hr.2.le⟩)
  intro r hr
  have hrcc : r ∈ Icc (0 : Real) L := ⟨hr.1.le, hr.2.le⟩
  have hIcc : Icc (0 : Real) L ∈ nhds r :=
    mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
  have huAt : DifferentiableAt Real u.toFun r :=
    (hu1.differentiableOn (by norm_num) r hrcc).differentiableAt hIcc
  have huDeriv : deriv u.toFun r = q r := by
    rw [← derivWithin_of_mem_nhds hIcc]
    exact huder hrcc
  have hu : HasDerivAt u.toFun (q r) r :=
    huAt.hasDerivAt.congr_deriv huDeriv
  have hPAt : DifferentiableAt Real P r :=
    (hP1.differentiableOn (by norm_num) r hrcc).differentiableAt hIcc
  have hqAt : DifferentiableAt Real q r :=
    (hq1.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
  have hPDeriv : deriv P r =
      (2 : Real) • lChartForceRepresentative (I := I) S T a p u q r := by
    rw [← derivWithin_of_mem_nhds hIcc]
    exact (hPder hrcc).trans (congrArg (fun z : E => (2 : Real) • z)
      (lChartSpatialForceRepresentative_eq_lChartForceRepresentative S hS T a p u q r
        (hreg r hr) (hchart hrcc)))
  have hPHas : HasDerivAt P
      ((2 : Real) • lChartForceRepresentative (I := I) S T a p u q r) r :=
    hPAt.hasDerivAt.congr_deriv hPDeriv
  let mom : Real → E := fun s =>
    chartGramOp (I := I) S.family p
      (T - (a + s) ^ 2, u.toFun s) (q s)
  have hPmom : P =ᶠ[nhds r] fun s => (2 : Real) • mom s := by
    exact hPeq.eventuallyEq_of_mem hIcc
  have htwo : HasDerivAt (fun s => (2 : Real) • mom s)
      ((2 : Real) • lChartForceRepresentative (I := I) S T a p u q r) r :=
    hPHas.congr_of_eventuallyEq hPmom.symm
  have hmom : HasDerivAt mom
      (lChartForceRepresentative (I := I) S T a p u q r) r := by
    convert htwo.const_smul (1 / 2 : Real) using 1
    · funext s
      simp only [Pi.smul_apply, smul_smul]
      norm_num
    · simp only [smul_smul]
      norm_num
  have hqDeriv : deriv q r =
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 :=
    (lChart_momentum_deriv_eq_force_iff_velocity_deriv_eq_lPhaseField (I := I) S hS T a p u q r
      (hreg r hr) (hchart hrcc) hu hqAt).mp (by
        simpa only [mom] using hmom.deriv)
  have hq : HasDerivAt q
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 r :=
    hqAt.hasDerivAt.congr_deriv hqDeriv
  let z : Real → E × E := fun s => (u.toFun (s - a), q (s - a))
  let alpha : Real → M := lPhaseCurve (I := I) p z
  let A : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) p z
  have hshift : HasDerivAt (fun s : Real => s - a) 1 (a + r) := by
    simpa using (hasDerivAt_id (x := a + r)).sub_const a
  have har : a + r - a = r := by ring
  have hu' : HasDerivAt u.toFun (q r) (a + r - a) := by
    simpa only [har] using hu
  have huShift : HasDerivAt (fun s => u.toFun (s - a)) (q r) (a + r) := by
    have h := hu'.scomp (h := fun s : Real => s - a) (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hq' : HasDerivAt q
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 (a + r - a) := by
    simpa only [har] using hq
  have hqShift : HasDerivAt (fun s => q (s - a))
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 (a + r) := by
    have h := hq'.scomp (h := fun s : Real => s - a) (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hz : HasDerivAt z (lPhaseField S T p (a + r) (z (a + r)))
      (a + r) := by
    have hpair := huShift.prodMk hqShift
    have hzval : z (a + r) = (u.toFun r, q r) := by
      simp only [z, har]
    rw [hzval]
    exact hpair.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hzpos : (z (a + r)).1 ∈
      interior (extChartAt I p).target := by
    simpa only [z, har] using hchart hrcc
  have hphase := lPhase_accel (I := I) S T p z (a + r) hz hzpos
  have hvel : EqOn (fun s => lVelocity (I := I) alpha s) A
      (Ioo a (a + L)) := by
    intro s hs
    have hsLocal : s - a ∈ Ioo (0 : Real) L := by
      constructor <;> linarith [hs.1, hs.2]
    have hscc : s - a ∈ Icc (0 : Real) L :=
      ⟨hsLocal.1.le, hsLocal.2.le⟩
    have hsIcc : Icc (0 : Real) L ∈ nhds (s - a) :=
      mem_of_superset (Ioo_mem_nhds hsLocal.1 hsLocal.2)
        Ioo_subset_Icc_self
    have husAt : DifferentiableAt Real u.toFun (s - a) :=
      (hu1.differentiableOn (by norm_num) (s - a) hscc).differentiableAt hsIcc
    have husDeriv : deriv u.toFun (s - a) = q (s - a) := by
      rw [← derivWithin_of_mem_nhds hsIcc]
      exact huder hscc
    have hus : HasDerivAt u.toFun (q (s - a)) (s - a) :=
      husAt.hasDerivAt.congr_deriv husDeriv
    have hsShift : HasDerivAt (fun x : Real => x - a) 1 s := by
      simpa using (hasDerivAt_id (x := s)).sub_const a
    have hzs : HasDerivAt (fun x : Real => (z x).1) (z s).2 s := by
      have h := hus.scomp s hsShift
      rw [one_smul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hzchart : (z s).1 ∈ interior (extChartAt I p).target := by
      simpa only [z] using hchart hscc
    change lVelocity (I := I) (lPhaseCurve (I := I) p z) s =
      lPhaseVelocity (I := I) p z s
    exact lPhase_velocity (I := I) p z s hzs hzchart
  have harIoo : a + r ∈ Ioo a (a + L) := by
    constructor <;> linarith [hr.1, hr.2]
  have hfield : (fun s => lVelocity (I := I) alpha s) =ᶠ[nhds (a + r)] A :=
    hvel.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds harIoo)
  change covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
      alpha (fun s => lVelocity (I := I) alpha s) (a + r) =
    lRegularizedAccel S T (a + r) (alpha (a + r))
      (lVelocity (I := I) alpha (a + r))
  calc
    covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
        alpha (fun s => lVelocity (I := I) alpha s) (a + r) =
      covDerivAlong (I := I) (S.base.metric (T - (a + r) ^ 2))
        alpha A (a + r) :=
      covDerivAlong_congr_of_eventuallyEq
        (I := I) (S.base.metric (T - (a + r) ^ 2)) alpha hfield
    _ = lRegularizedAccel S T (a + r) (alpha (a + r)) (A (a + r)) := by
      simpa only [alpha, A] using hphase
    _ = lRegularizedAccel S T (a + r) (alpha (a + r))
        (lVelocity (I := I) alpha (a + r)) := by
      rw [hfield.eq_of_nhds]

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/MinimizerEquation.lean ======
