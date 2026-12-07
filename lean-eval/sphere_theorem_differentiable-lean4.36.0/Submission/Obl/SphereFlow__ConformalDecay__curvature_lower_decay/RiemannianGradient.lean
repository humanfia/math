import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.GlobalGradient
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Trajectory

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M]

/-- Construct chart-independent gradient and Laplacian functions for a global
trajectory. The same functions work for every finite horizon. -/
theorem SmoothTrajectory.global_chart_setup
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ} {w : ℝ → M → ℝ}
    (hw : SmoothTrajectory g₀ cov k ⊤ w) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) :
    ∃ pf Lf : ℝ → M → ℝ, ∀ T : ℝ, 0 < T →
      Glo_Setup (chartBasis hdim) (fun x => extChartAt I x) (chartP g₀ hdim)
        (chartΓ cov hdim) (gaussK g₀ hdim cov) k T w pf Lf := by
  choose X Y hX hY hXX hYY hXY using exists_orthonormal_pair g₀ hdim.ge
  let pf : ℝ → M → ℝ := fun t y =>
    (mvfderiv I (w t) y (X y y)) ^ 2 + (mvfderiv I (w t) y (Y y y)) ^ 2
  let Lf : ℝ → M → ℝ := fun t y => hessTr cov (X y) (Y y) (w t) y
  refine ⟨pf, Lf, ?_⟩
  intro T hT
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < T} :=
    hw.smooth.mono fun p hp => ⟨hp.1.le, WithTop.coe_lt_top _⟩
  have hsol := chartSol_of_solution g₀ hdim hg cov hcov htor hmet k hT hs
    (fun t ht _ => hw.evolution t ht (WithTop.coe_lt_top _))
  refine ⟨fun x => isOpen_extChartAt_source x, fun x => mem_extChartAt_source x,
    fun x => continuousOn_extChartAt x,
    fun x => chart_coeffHyp g₀ hdim hg cov hcov htor hmet x,
    fun x => (hsol x).2, fun x => (hsol x).1, ?_, ?_⟩
  · intro t ht x z hz
    have h := chart_gradSq g₀ hdim hg x
      (hw.smooth_slices ht.1 (WithTop.coe_lt_top _)).1
      ((extChartAt I x).map_target hz) (X _ _) (Y _ _) (hXX _) (hYY _) (hXY _)
    rw [(extChartAt I x).right_inv hz] at h
    exact h.symm
  · intro t ht x z hz
    have h := chart_lap g₀ hdim hg cov hcov htor hmet x
      (hw.smooth_slices ht.1 (WithTop.coe_lt_top _)).1
      ((extChartAt I x).map_target hz) (X _) (Y _) (hX _) (hY _) (hXX _) (hYY _) (hXY _)
    rw [(extChartAt I x).right_inv hz] at h
    exact h.symm

/-- A global lower bound for `w` gives a uniform background gradient bound for
`exp (-w)` after time one. No upper bound for `w` is assumed. -/
theorem SmoothTrajectory.reciprocal_gradient_bound
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ} {w : ℝ → M → ℝ}
    (hw : SmoothTrajectory g₀ cov k ⊤ w) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (hk : 0 ≤ k)
    {C : ℝ} (hbound : ∀ t : ℝ, 0 < t → ∀ x : M, -C ≤ w t x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∀ x₀ : M, ∀ z ∈ (extChartAt I x₀).target,
      gradSq (chartBasis hdim) (chartP g₀ hdim x₀)
        (fun y => Real.exp (-w t ((extChartAt I x₀).symm y))) z ≤ B := by
  obtain ⟨pf, Lf, hS⟩ := hw.global_chart_setup hdim hg hcov htor hmet
  have S₂ := hS 2 (by norm_num)
  obtain ⟨A, hA, hunif⟩ := S₂.unif
  let H₀ := Real.exp C
  let c := 1 / (2 * H₀)
  have hH₀ : 0 < H₀ := Real.exp_pos _
  have hc : 0 < c := by dsimp [c]; positivity
  have hcH : c * H₀ ≤ 1 / 2 := by dsimp [c]; field_simp; norm_num
  obtain ⟨Q, hQ, habs⟩ := reciprocal_gradient_absorption hH₀ hc
    (gradientErrorConst_nonneg hA) hk hcH
  have hFc : ContinuousOn (fun p : ℝ × M => weightedReciprocalGradient c w pf p.1 p.2)
      (Ioo 0 2 ×ˢ univ) :=
    ((continuousOn_const.mul S₂.w_cont.neg.rexp).rexp).mul S₂.q_cont
  obtain ⟨C₀, hinit⟩ := Glo_init_bound hFc (show (1 : ℝ) ∈ Ioo 0 2 by constructor <;> norm_num)
  let B := max 0 (max C₀ (Real.exp (c * H₀) * Q))
  refine ⟨B, le_max_left _ _, ?_⟩
  intro t ht x z hz
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ST := hS (t + 1) (by linarith)
  have hb := weighted_gradient_bound_on ST hA hc (zero_le_one.trans hQ) hunif habs
    (fun s hs y => Real.exp_le_exp.mpr (by linarith [hbound s hs.1 y]))
    zero_lt_one hinit t ⟨ht, by linarith⟩ ((extChartAt I x).symm z)
  have hwt := ST.Wsmooth x (show t ∈ Ioo 0 (t + 1) from ⟨ht0, by linarith⟩)
  rw [gradSq_exp_neg (ST.coef x) hwt hz, ST.q_eq ⟨ht0, by linarith⟩ x hz]
  exact hb.trans (le_max_right _ _)

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
