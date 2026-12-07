-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Operator/Family/Gram/KineticEnergy.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/KineticEnergy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Submission.DG.Geometry.Operator.Family.Gram.Curve
import Submission.DG.Analysis.Parabolic.TimeSobolev.Chart.H1
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Slice
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Operator/Family/Gram/KineticEnergy.lean ======
section


noncomputable section

open Filter Function MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {D : RealTimeInterval}

theorem chartGramOp_inner_deriv_ae_of_timeH1
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (τ : ℝ → ℝ) (γ : ℝ → M) (p : M) (a b : ℝ)
    (u : timeH1 E (b - a))
    (hsrc : MapsTo γ (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun (fun r => extChartAt I p (γ (a + r))) (Icc 0 (b - a))) :
    (fun r => inner ℝ (chartGramOp G p (τ (a + r), u.toFun r) (u.deriv r))
      (u.deriv r)) =ᵐ[timeMeasure (b - a)]
    fun r => (G.metric (τ (a + r))).inner (γ (a + r))
      ((mfderiv 𝓘(ℝ, ℝ) I γ (a + r)) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I γ (a + r)) (1 : ℝ)) := by
  by_cases hab : a ≤ b
  · have hdiff := curve_mdiff_local I p γ u hab hsrc hrep
    have hmem : ∀ᵐ r ∂timeMeasure (b - a), r ∈ Ioo 0 (b - a) := by
      unfold timeMeasure
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [u.ae_hasDerivWithinAt_toFun, hdiff, hmem] with r hu hγ hr
    have hrcc : r ∈ Icc 0 (b - a) := ⟨hr.1.le, hr.2.le⟩
    have hnhds : Icc 0 (b - a) ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have hcoord : HasDerivAt (fun s => extChartAt I p (γ (a + s))) (u.deriv r) r := by
      apply hu.hasDerivAt hnhds |>.congr_of_eventuallyEq
      filter_upwards [hnhds] with s hs
      exact (hrep hs).symm
    have hderiv : deriv ((extChartAt I p) ∘ γ) (a + r) = u.deriv r := by
      rw [← deriv_comp_const_add]
      exact hcoord.deriv
    have hpoint := chartGramOp_inner_deriv G p (τ (a + r)) hγ
      (hsrc ⟨le_add_of_nonneg_right hrcc.1, by linarith [hrcc.2]⟩)
    simpa only [hderiv, hrep hrcc] using hpoint
  · have hneg : b - a < 0 := sub_neg.mpr (lt_of_not_ge hab)
    simp only [timeMeasure, Icc_eq_empty_of_lt hneg, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot

theorem integral_mul_inner_mfderiv_eq_integral_chartGramOp_of_timeH1
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (τ w : ℝ → ℝ) (γ : ℝ → M) (p : M) (a b : ℝ) (hab : a ≤ b)
    (u : timeH1 E (b - a))
    (hsrc : MapsTo γ (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun (fun r => extChartAt I p (γ (a + r))) (Icc 0 (b - a))) :
    (∫ s in a..b, w s * (G.metric (τ s)).inner (γ s)
      ((mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ))) =
    ∫ r in (0 : ℝ)..b - a, w (a + r) *
      inner ℝ (chartGramOp G p (τ (a + r), u.toFun r) (u.deriv r)) (u.deriv r) := by
  let F : ℝ → ℝ := fun s => w s * (G.metric (τ s)).inner (γ s)
    ((mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ))
    ((mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ))
  have hshift : (∫ r in (0 : ℝ)..b - a, F (a + r)) = ∫ s in a..b, F s := by
    simpa only [add_comm a, zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right F (a := 0) (b := b - a) a)
  change (∫ s in a..b, F s) = _
  rw [← hshift]
  apply intervalIntegral.integral_congr_ae_restrict
  have heq := chartGramOp_inner_deriv_ae_of_timeH1 G τ γ p a b u hsrc hrep
  have hweighted : (fun r => F (a + r)) =ᵐ[timeMeasure (b - a)]
      fun r => w (a + r) *
        inner ℝ (chartGramOp G p (τ (a + r), u.toFun r) (u.deriv r)) (u.deriv r) :=
    heq.mono fun r hr => congrArg (w (a + r) * ·) hr.symm
  simpa only [timeMeasure, uIoc_of_le (sub_nonneg.mpr hab),
    restrict_Ioc_eq_restrict_Icc] using hweighted

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Family/Gram/KineticEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/KineticEnergy.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology Interval

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {D : RealTimeInterval}

theorem lKinetic_eq_chart_integral
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (p : M) (a b : Real) (hab : a ≤ b)
    (us : timeH1 E (b - a))
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hslice : EqOn us.toFun
      (fun r ↦ extChartAt I p (alpha (a + r))) (Icc (0 : Real) (b - a))) :
    (∫ s in a..b, (1 / 2 : Real) *
      (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) =
      ∫ r in (0 : Real)..b - a,
        inner Real
          (((1 / 2 : Real) •
            chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, us.toFun r)) (us.deriv r))
          (us.deriv r) := by
  simpa only [lVelocity, SolutionOn.family_metric, smul_apply, real_inner_smul_left] using
    integral_mul_inner_mfderiv_eq_integral_chartGramOp_of_timeH1 S.family
      (fun s => T - s ^ 2) (fun _ => (1 / 2 : ℝ)) alpha p a b hab us hsrc hslice

theorem lKinetic_eq_chart_slice_integral
    (S : SolutionOn (I := I) (M := M) D) (T R : Real)
    (alpha : Real → M) (p : M) (u : timeH1 E R)
    (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R)
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun ((extChartAt I p) ∘ alpha) (Icc a b)) :
    (∫ s in a..b, (1 / 2 : Real) *
      (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) =
      ∫ r in (0 : Real)..b - a,
        inner Real
          (((1 / 2 : Real) • chartGramOp (I := I) S.family p
            (T - (a + r) ^ 2, (timeH1.slice u a b ha hbR).toFun r))
            ((timeH1.slice u a b ha hbR).deriv r))
          ((timeH1.slice u a b ha hbR).deriv r) := by
  let us : timeH1 E (b - a) := timeH1.slice u a b ha hbR
  have hslice : EqOn us.toFun
      (fun r ↦ extChartAt I p (alpha (a + r))) (Icc (0 : Real) (b - a)) := by
    intro r hr
    rw [show us.toFun r = u.toFun (a + r) from
      timeH1.slice_toFun u a b ha hbR hr]
    exact hrep ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
  simpa only [us] using
    lKinetic_eq_chart_integral S T alpha p a b hab us hsrc hslice

theorem intervalIntegrable_lKinetic_of_chartH1
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (T : Real) (alpha : Real → M) (p : M)
    (a b : Real) (hab : a ≤ b) (us : timeH1 E (b - a))
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hslice : EqOn us.toFun
      (fun r ↦ extChartAt I p (alpha (a + r))) (Icc (0 : Real) (b - a)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    IntervalIntegrable (fun s ↦ (1 / 2 : Real) *
      (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
      volume a b := by
  let L : Real := b - a
  let τ : Real → Real := fun r ↦ T - (a + r) ^ 2
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hτc : ContinuousOn τ (Icc (0 : Real) L) := by
    exact continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  let J : Set Real := τ '' Icc (0 : Real) L
  let K : Set E := us.toFun '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn us.continuousOn_toFun
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    apply hreg (a + r)
    exact ⟨le_add_of_nonneg_right hr.1, by dsimp only [L] at hr; linarith [hr.2]⟩
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro z ⟨r, hr, rfl⟩
    rw [hslice hr, (isOpen_extChartAt_target (I := I) p).interior_eq]
    exact (extChartAt I p).map_source (by
      rw [extChartAt_source]
      exact hsrc ⟨le_add_of_nonneg_right hr.1,
        by dsimp only [L] at hr; linarith [hr.2]⟩)
  let A : Real → E →L[Real] E := fun r ↦
    (1 / 2 : Real) • chartGramOp (I := I) S.family p (τ r, us.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, us.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk us.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    dsimp only [A]
    exact ((chartGramOp_cont (I := I) hS hJreg p hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩).const_smul (1 / 2 : Real)
  have hA : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using
      hAcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hCraw⟩ := chartGramOp_bound (I := I) hS hJreg hJc p hKchart hKc
  have hC : ∀ᵐ r ∂timeMeasure L, ‖A r‖ ≤ (C : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    dsimp only [A]
    rw [norm_smul]
    have hb := hCraw (τ r, us.toFun r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
    have hhalf : ‖(1 / 2 : Real)‖ = (1 / 2 : Real) := by norm_num
    rw [hhalf]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by
      have hC0 := NNReal.coe_nonneg C
      linarith)
  have hquad := timeQuad_int A hA C hC hL us.deriv
  have hpoint := chartGramOp_inner_deriv_ae_of_timeH1 S.family
    (fun s => T - s ^ 2) alpha p a b us hsrc hslice
  have hpoint' :
      (fun r ↦ (1 / 2 : Real) *
        (S.base.metric (T - (r + a) ^ 2)).inner (alpha (r + a))
          (lVelocity (I := I) alpha (r + a))
          (lVelocity (I := I) alpha (r + a))) =ᵐ[volume.restrict (Ι (0 : Real) L)]
        fun r ↦ inner Real (A r (us.deriv r)) (us.deriv r) := by
    rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hpoint] with r hr
    rw [add_comm r a]
    simpa only [A, τ, lVelocity, SolutionOn.family_metric, smul_apply,
      real_inner_smul_left] using
        congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) hr.symm
  have hshift : IntervalIntegrable (fun r ↦ (1 / 2 : Real) *
      (S.base.metric (T - (r + a) ^ 2)).inner (alpha (r + a))
        (lVelocity (I := I) alpha (r + a))
        (lVelocity (I := I) alpha (r + a))) volume 0 L :=
    hquad.congr_ae hpoint'.symm
  have horig := (IntervalIntegrable.comp_add_right_iff
    (f := fun s ↦ (1 / 2 : Real) *
      (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
    (a := 0) (b := L) (c := a)).mp hshift
  simpa only [zero_add, L, sub_add_cancel] using horig

theorem intervalIntegrable_lKinetic_of_timeH1
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (T R : Real) (alpha : Real → M) (p : M) (u : timeH1 E R)
    (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R)
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun ((extChartAt I p) ∘ alpha) (Icc a b))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    IntervalIntegrable (fun s ↦ (1 / 2 : Real) *
      (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
      volume a b := by
  let us : timeH1 E (b - a) := timeH1.slice u a b ha hbR
  have hslice : EqOn us.toFun
      (fun r ↦ extChartAt I p (alpha (a + r))) (Icc (0 : Real) (b - a)) := by
    intro r hr
    rw [show us.toFun r = u.toFun (a + r) from
      timeH1.slice_toFun u a b ha hbR hr]
    exact hrep ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
  exact intervalIntegrable_lKinetic_of_chartH1 S hS T alpha p a b hab us hsrc hslice hreg

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/KineticEnergy.lean ======
