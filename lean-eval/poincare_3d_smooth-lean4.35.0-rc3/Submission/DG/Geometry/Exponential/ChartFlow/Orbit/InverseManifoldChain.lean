-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/UniformExistence.lean, DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/TangentLift.lean, DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/InverseManifoldChain.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.Basic
import Submission.DG.Geometry.Exponential.ChartFlow.Coordinates.VectorField
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.UniformUniqueness
import Submission.DG.Geometry.Geodesic.Equation.FromIntegralCurve
import Submission.DG.Geometry.Geodesic.Maximal.Interval
import Submission.DG.Geometry.Geodesic.Flow.ChartPhase
import Submission.DG.Geometry.Geodesic.Local.Existence
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Submission.DG.Bundle.TangentSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/UniformExistence.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

open TangentBundle
  (chartFiberCoord)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Geodesic

section UniformConfinement

variable [I.Boundaryless] [CompleteSpace E]


omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless]
    [CompleteSpace E] in
lemma exists_uniform_orbit_in_inner_ball
    {x₀ : E}
    {b : ContDiffBump ((x₀, (0 : E)) : E × E)}
    {ρ_V4 T_V4 : ℝ} (hρ_V4_pos : 0 < ρ_V4) (hT_V4_pos : 0 < T_V4)
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_cd : ContDiffOn ℝ 1 Φ
      ((Metric.ball ((x₀, (0 : E)) : E × E) ρ_V4) ×ˢ Set.Ioo (-T_V4) T_V4))
    (hΦ_initial0 : Φ (((x₀, (0 : E)) : E × E), 0) = (x₀, (0 : E))) :
    ∃ (ρ T : ℝ), 0 < ρ ∧ 0 < T ∧ ρ ≤ ρ_V4 ∧ T < T_V4 ∧
      ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((x₀, v) : E × E), s) ∈ Metric.ball ((x₀, (0 : E)) : E × E) b.rIn := by
  classical
  have h_open : IsOpen
      ((Metric.ball ((x₀, (0 : E)) : E × E) ρ_V4) ×ˢ Set.Ioo (-T_V4) T_V4) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have hz₀_mem : (((x₀, (0 : E)) : E × E), (0 : ℝ)) ∈
      (Metric.ball ((x₀, (0 : E)) : E × E) ρ_V4) ×ˢ Set.Ioo (-T_V4) T_V4 :=
    ⟨Metric.mem_ball_self hρ_V4_pos, ⟨by linarith, hT_V4_pos⟩⟩
  have hΦ_cont : ContinuousAt Φ (((x₀, (0 : E)) : E × E), (0 : ℝ)) := by
    have hcdf : ContDiffOn ℝ 1 Φ _ := hΦ_cd
    have := hcdf.continuousOn
    exact this.continuousAt (h_open.mem_nhds hz₀_mem)
  have hΨ_cont : ContinuousAt (fun w : E × ℝ => Φ (((x₀, w.1) : E × E), w.2))
      ((0 : E), (0 : ℝ)) := by
    have h1 : Continuous (fun w : E × ℝ => (((x₀, w.1) : E × E), w.2)) := by
      apply Continuous.prodMk
      · exact (continuous_const.prodMk continuous_fst)
      · exact continuous_snd
    have h1_at_explicit : ContinuousAt
        (fun w : E × ℝ => (((x₀, w.1) : E × E), w.2))
        ((0 : E), (0 : ℝ)) := h1.continuousAt
    have h1_val : (fun w : E × ℝ => (((x₀, w.1) : E × E), w.2))
        ((0 : E), (0 : ℝ)) = (((x₀, (0 : E)) : E × E), (0 : ℝ)) := rfl
    have := ContinuousAt.comp (f := fun w : E × ℝ => (((x₀, w.1) : E × E), w.2))
      (g := Φ) (x := ((0 : E), (0 : ℝ))) ?_ h1_at_explicit
    · exact this
    · change ContinuousAt Φ (((x₀, (0 : E)), (0 : ℝ)))
      exact hΦ_cont
  have h_inner_nhds : Metric.ball ((x₀, (0 : E)) : E × E) b.rIn ∈
      𝓝 ((x₀, (0 : E)) : E × E) :=
    Metric.ball_mem_nhds _ b.rIn_pos
  have h_preim : (fun w : E × ℝ => Φ (((x₀, w.1) : E × E), w.2)) ⁻¹'
      (Metric.ball ((x₀, (0 : E)) : E × E) b.rIn) ∈ 𝓝 ((0 : E), (0 : ℝ)) := by
    apply hΨ_cont.preimage_mem_nhds
    simp only [hΦ_initial0]
    exact Metric.ball_mem_nhds _ b.rIn_pos
  obtain ⟨U, V, hU_open, hU_mem, hV_open, hV_mem, h_subset⟩ :=
    mem_nhds_prod_iff'.mp h_preim
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
    Metric.isOpen_iff.mp hU_open (0 : E) hU_mem
  obtain ⟨T₀, hT₀_pos, hT₀_sub⟩ :=
    Metric.isOpen_iff.mp hV_open (0 : ℝ) hV_mem
  have hT₀_Ioo : Set.Ioo (-T₀) T₀ ⊆ V := by
    intro s hs
    apply hT₀_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  set ρ : ℝ := min ρ₀ ρ_V4 / 2 with hρ_def
  have hρ_pos : 0 < ρ := by
    apply div_pos
    · exact lt_min hρ₀_pos hρ_V4_pos
    · norm_num
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := by
    rw [hρ_def]
    have h1 : min ρ₀ ρ_V4 ≤ ρ₀ := min_le_left _ _
    linarith
  have hρ_le_ρ_V4 : ρ ≤ ρ_V4 := by
    rw [hρ_def]
    have h1 : min ρ₀ ρ_V4 ≤ ρ_V4 := min_le_right _ _
    linarith
  set T : ℝ := min T₀ (T_V4 / 2) / 2 with hT_def
  have hTmin_pos : 0 < min T₀ (T_V4 / 2) :=
    lt_min hT₀_pos (by linarith)
  have hT_pos : 0 < T := by
    rw [hT_def]; positivity
  have hT_le_T₀ : T < T₀ := by
    rw [hT_def]
    have h1 : min T₀ (T_V4 / 2) ≤ T₀ := min_le_left _ _
    linarith
  have hT_lt_T_V4 : T < T_V4 := by
    rw [hT_def]
    have h1 : min T₀ (T_V4 / 2) ≤ T_V4 / 2 := min_le_right _ _
    linarith
  refine ⟨ρ, T, hρ_pos, hT_pos, hρ_le_ρ_V4, hT_lt_T_V4, ?_⟩
  intro v hv s hs
  have hv_in_U : v ∈ U := by
    apply hρ₀_sub
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    have : ‖v‖ < ρ := hv
    have : ‖v‖ < ρ₀ := lt_of_lt_of_le this hρ_le_ρ₀
    exact this
  have hs_in_V : s ∈ V := by
    apply hT₀_Ioo
    refine ⟨?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
  have h_pair : (v, s) ∈ U ×ˢ V := ⟨hv_in_U, hs_in_V⟩
  exact h_subset h_pair

end UniformConfinement

section UniformChartCoordExistence

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlow_uniform_orbit
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (b : ContDiffBump (((extChartAt I p p, (0 : E)) : E × E)))
      (r : ℝ≥0) (ε : ℝ) (ρ T : ℝ)
      (Φ : (E × E) × ℝ → E × E),
      0 < r ∧ 0 < ε ∧ 0 < ρ ∧ 0 < T ∧
      Metric.closedBall (((extChartAt I p p, (0 : E)) : E × E)) b.rOut ⊆
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ∧
      DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow
        (chartPhaseVFTime (I := I) g p ((extChartAt I p p, (0 : E)) : E × E) b)
        (0 : ℝ) ((extChartAt I p p, (0 : E)) : E × E) r (-ε) ε Φ ∧
      Φ ((((extChartAt I p p, (0 : E)) : E × E)), 0) =
        ((extChartAt I p p, (0 : E)) : E × E) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          Metric.ball (((extChartAt I p p, (0 : E)) : E × E)) b.rIn) := by
  classical
  set x₀ : E := extChartAt I p p with hx₀_def
  have hx₀_source : p ∈ (extChartAt I p).source :=
    mem_extChartAt_source (I := I) p
  have hx₀_target : x₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hx₀_interior : x₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hx₀_target
  obtain ⟨b, r, ε, ρ_V4, T_V4, Φ, hr, hε, hρ_V4_pos, hT_V4_pos, hb_sub, hΦ_ILF,
    hΦ_cd, hΦ_initial0⟩ :=
    Geodesic.exists_chartPhase_contDiffOn_isLocalFlow_combined
      (I := I) (g := g) (α := p) (x₀ := x₀) (v₀ := (0 : E)) hx₀_interior
  obtain ⟨ρ, T, hρ_pos, hT_pos, _hρ_le_V4, _hT_lt_V4, h_orbit_in⟩ :=
    exists_uniform_orbit_in_inner_ball
      (x₀ := x₀)
      (b := b) (ρ_V4 := ρ_V4) (T_V4 := T_V4) hρ_V4_pos hT_V4_pos
      (Φ := Φ) hΦ_cd hΦ_initial0
  exact ⟨b, r, ε, ρ, T, Φ, hr, hε, hρ_pos, hT_pos, hb_sub, hΦ_ILF, hΦ_initial0,
    h_orbit_in⟩

end UniformChartCoordExistence

section UniformChartPhaseODE

variable [I.Boundaryless] [CompleteSpace E]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
lemma orbit_hasDerivAt_chartPhaseVF_uniform
    (g : SmoothRiemannianMetric I M) (p : M)
    {x₀ : E}
    {b : ContDiffBump ((x₀, (0 : E)) : E × E)}
    {r : ℝ≥0} {ε : ℝ}
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_ILF : DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow
        (chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b)
        (0 : ℝ) ((x₀, (0 : E)) : E × E) r (-ε) ε Φ)
    {ρ T : ℝ} (hT_lt_ε : T < ε)
    (hρ_le_r : ρ ≤ (r : ℝ))
    (h_orbit_in : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
      Φ (((x₀, v) : E × E), s) ∈
        Metric.ball (((x₀, (0 : E)) : E × E)) b.rIn) :
    ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
        (chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s))) s := by
  intro v hv s hs
  classical
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
  have hv_in : ((x₀, v) : E × E) ∈
      Metric.closedBall ((x₀, (0 : E)) : E × E) (r : ℝ) := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [dist_self, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv_r : ‖v‖ ≤ (r : ℝ) := le_of_lt (lt_of_lt_of_le hv hρ_le_r)
    exact max_le hr_nn hv_r
  have hs_Icc_ε : s ∈ Set.Icc (-ε) ε := by
    refine ⟨?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
  have hs_Ioo_ε : s ∈ Set.Ioo (-ε) ε := by
    refine ⟨?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
  have hs_Icc_T : s ∈ Set.Icc (-T) T := Set.Ioo_subset_Icc_self hs
  have hd_within := hΦ_ILF.hasDerivWithinAt ((x₀, v) : E × E) hv_in s hs_Icc_ε
  have hVFTime_apply :
      chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b s
        (Φ (((x₀, v) : E × E), s)) =
      chartPhaseVFCutoff (I := I) g p ((x₀, (0 : E)) : E × E) b
        (Φ (((x₀, v) : E × E), s)) := rfl
  rw [hVFTime_apply] at hd_within
  have hIoo_nhds : Set.Ioo (-ε) ε ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs_Ioo_ε
  have hIcc_nhds : Set.Icc (-ε) ε ∈ 𝓝 s :=
    Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Icc_self
  have hd_cutoff :
      HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
        (chartPhaseVFCutoff (I := I) g p ((x₀, (0 : E)) : E × E) b
          (Φ (((x₀, v) : E × E), s))) s := hd_within.hasDerivAt hIcc_nhds
  have h_in : Φ (((x₀, v) : E × E), s) ∈
      Metric.ball ((x₀, (0 : E)) : E × E) b.rIn := h_orbit_in v hv s hs_Icc_T
  have h_in_closed : Φ (((x₀, v) : E × E), s) ∈
      Metric.closedBall ((x₀, (0 : E)) : E × E) b.rIn :=
    Metric.ball_subset_closedBall h_in
  have h_eq :
      chartPhaseVFCutoff (I := I) g p ((x₀, (0 : E)) : E × E) b
        (Φ (((x₀, v) : E × E), s)) =
      chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s)) :=
    chartPhaseVFCutoff_eq_of_mem_closedBall (I := I)
      (g := g) (α := p) (z₀ := ((x₀, (0 : E)) : E × E)) (b := b) h_in_closed
  rw [h_eq] at hd_cutoff
  exact hd_cutoff

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_orbit_hasDerivAt_chartPhaseVF
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (b : ContDiffBump (((extChartAt I p p, (0 : E)) : E × E)))
      (ρ T : ℝ) (Φ : (E × E) × ℝ → E × E),
      0 < ρ ∧ 0 < T ∧
      Metric.closedBall (((extChartAt I p p, (0 : E)) : E × E)) b.rOut ⊆
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        Φ (((extChartAt I p p, v) : E × E), 0) =
          ((extChartAt I p p, v) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          Metric.ball ((extChartAt I p p, (0 : E)) : E × E) b.rIn) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s) := by
  classical
  obtain ⟨b, r, ε, ρ₀, T₀, Φ, hr, hε, hρ₀_pos, hT₀_pos, hb_sub, hΦ_ILF,
    _hΦ_initial, h_orbit_in⟩ :=
    exists_chartFlow_uniform_orbit (I := I) (g := g) (p := p)
  set ρ : ℝ := min ρ₀ ((r : ℝ) / 2) with hρ_def
  have hρ_pos : 0 < ρ := by
    apply lt_min hρ₀_pos
    have : (0 : ℝ) < (r : ℝ) := hr
    linarith
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_le_r : ρ ≤ (r : ℝ) := by
    rw [hρ_def]
    have h1 : min ρ₀ ((r : ℝ) / 2) ≤ (r : ℝ) / 2 := min_le_right _ _
    have h2 : (r : ℝ) / 2 ≤ (r : ℝ) := by
      have hrnn : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
      linarith
    linarith
  set T : ℝ := min T₀ (ε / 2) with hT_def
  have hT_pos : 0 < T :=
    lt_min hT₀_pos (by linarith)
  have hT_le_T₀ : T ≤ T₀ := min_le_left _ _
  have hT_lt_ε : T < ε := by
    have h1 : min T₀ (ε / 2) ≤ ε / 2 := min_le_right _ _
    have : T = min T₀ (ε / 2) := hT_def
    rw [this]; linarith
  refine ⟨b, ρ, T, Φ, hρ_pos, hT_pos, hb_sub, ?_, ?_, ?_⟩
  · intro v hv
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
    have hv_in : ((extChartAt I p p, v) : E × E) ∈
        Metric.closedBall ((extChartAt I p p, (0 : E)) : E × E) (r : ℝ) := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      simp only [dist_self, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hv_r : ‖v‖ ≤ (r : ℝ) := le_of_lt (lt_of_lt_of_le hv hρ_le_r)
      exact max_le hr_nn hv_r
    exact hΦ_ILF.apply_initial ((extChartAt I p p, v) : E × E) hv_in
  · intro v hv s hs
    have hv_ρ₀ : v ∈ Metric.ball (0 : E) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      have : ‖v‖ < ρ := hv
      exact lt_of_lt_of_le this hρ_le_ρ₀
    have hs_T₀ : s ∈ Set.Icc (-T₀) T₀ := by
      refine ⟨?_, ?_⟩
      · linarith [hs.1]
      · linarith [hs.2]
    exact h_orbit_in v hv_ρ₀ s hs_T₀
  · intro v hv s hs
    have hv_ρ₀ : v ∈ Metric.ball (0 : E) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      have : ‖v‖ < ρ := hv
      exact lt_of_lt_of_le this hρ_le_ρ₀
    have h_inner_T : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          Metric.ball (((extChartAt I p p, (0 : E)) : E × E)) b.rIn := by
      intro v' hv' s' hs'
      have hv'_ρ₀ : v' ∈ Metric.ball (0 : E) ρ₀ := by
        rw [Metric.mem_ball, dist_zero_right] at hv' ⊢
        have : ‖v'‖ < ρ := hv'
        exact lt_of_lt_of_le this hρ_le_ρ₀
      have hs'_T₀ : s' ∈ Set.Icc (-T₀) T₀ := by
        refine ⟨?_, ?_⟩
        · linarith [hs'.1]
        · linarith [hs'.2]
      exact h_orbit_in v' hv'_ρ₀ s' hs'_T₀
    exact orbit_hasDerivAt_chartPhaseVF_uniform
      (I := I) (g := g) (p := p) (x₀ := extChartAt I p p)
      (b := b) (r := r) (ε := ε)
      (Φ := Φ) hΦ_ILF
      (ρ := ρ) (T := T) hT_lt_ε hρ_le_r h_inner_T
      v hv s hs

end UniformChartPhaseODE

section ManifoldIdentification

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
lemma per_v_orbit_proj_eq_lift_proj_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {x₀ : E} (hx₀_def : x₀ = extChartAt I p p)
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial_v : Φ (((x₀, v) : E × E), 0) = ((x₀, v) : E × E))
    (hΦ_chart_phase : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
        (chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s))) s ∧
      Φ (((x₀, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (f : ℝ → TangentBundle I M),
      f 0 = (⟨p, v⟩ : TangentBundle I M) ∧
      IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g p) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ),
        (f s).proj = (extChartAt I p).symm (Φ (((x₀, v) : E × E), s)).1 := by
  classical
  obtain ⟨f, hf0, hf_int⟩ :=
    Geodesic.exists_isMIntegralCurveAt_geodesicVectorFieldChart
      (I := I) (g := g) (p := p) (v := v)
  refine ⟨f, hf0, hf_int, ?_⟩
  have hf0_proj : (f 0).proj = p := by rw [hf0]
  have hd_lift :=
    chartPushLift_eventually_hasDerivAt_chartPhaseVF_and_target_interior
      (I := I) (g := g) (α := p) (f := f) hf0_proj hf_int
  have hc0 : chartPushLift (I := I) f 0 0 = ((x₀, v) : E × E) := by
    have h := chartPushLift_self_pair (I := I) f 0
    rw [h]
    have hproj0 : (f 0).proj = p := hf0_proj
    have hfiber0 : chartFiberCoord (I := I) p (f 0) = v := by
      rw [hf0]
      have hp_source : p ∈ (chartAt H p).source := mem_chart_source H p
      have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]; exact hp_source
      have hp_extsrc : p ∈ (extChartAt I p).source := by
        rw [extChartAt_source]; exact hp_source
      change (trivializationAt E (TangentSpace I) p
          (⟨p, v⟩ : TangentBundle I M)).2 = v
      have hcore :
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p =
          (tangentBundleCore I M).coordChange (achart H p) (achart H p) p :=
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ)
          (b₀ := p) (b := p) hp_source
      have hself : ∀ w : E, tangentCoordChange I p p p w = w :=
        fun w => tangentCoordChange_self (I := I) (x := p) (z := p) (v := w) hp_extsrc
      have hcore_at :
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v = v := by
        rw [hcore]; exact hself v
      have happly :
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v =
          (trivializationAt E (TangentSpace I) p
            (⟨p, v⟩ : TangentBundle I M)).2 := by
        change ((trivializationAt E (TangentSpace I) p).linearMapAt ℝ p) v = _
        have hcoe :=
          (trivializationAt E (TangentSpace I) p).coe_linearMapAt_of_mem
            (R := ℝ) hbase
        exact congrFun hcoe v
      rw [← happly, hcore_at]
    rw [hproj0, hfiber0, hx₀_def]
  have hΦorbit_zero :
      (fun s' : ℝ => Φ (((x₀, v) : E × E), s')) 0 = ((x₀, v) : E × E) := hΦ_initial_v
  have hbase_interior : ((x₀, v) : E × E) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have hp_extsrc : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]; exact mem_chart_source H p
    have h_target : extChartAt I p p ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source hp_extsrc
    refine ⟨?_, Set.mem_univ _⟩
    rw [hx₀_def]
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p h_target
  have hcd_eq := chartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := p)
    (c₁ := chartPushLift (I := I) f 0)
    (c₂ := fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
    (z₀ := ((x₀, v) : E × E))
    hbase_interior hc0 hΦorbit_zero hd_lift hΦ_chart_phase
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hf_cont0 : ContinuousAt f 0 := hf_int.continuousAt
  have hcomp0 : ContinuousAt (fun s => (f s).proj) 0 :=
    hπ_cont.continuousAt.comp hf_cont0
  have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
  have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
  have hp_nhds : (chartAt H p).source ∈ 𝓝 p := hp_open.mem_nhds hp_mem
  have hsrc_nhds : (fun s : ℝ => (f s).proj) ⁻¹' (chartAt H p).source ∈
      𝓝 (0 : ℝ) := by
    apply hcomp0.preimage_mem_nhds
    rw [hf0_proj]; exact hp_nhds
  filter_upwards [hcd_eq, hsrc_nhds] with s hs_eq hs_source
  have h_fst_eq :
      extChartAt I p (f s).proj = (Φ (((x₀, v) : E × E), s)).1 := by
    have hpair := chartPushLift_fst (I := I) (f := f) 0 s (by
      rw [hf0_proj]; exact hs_source)
    rw [hf0_proj] at hpair
    have := congrArg Prod.fst hs_eq
    rw [hpair] at this
    exact this
  have hf_extsrc : (f s).proj ∈ (extChartAt I p).source := by
    rw [extChartAt_source]; exact hs_source
  have h_inv :
      (extChartAt I p).symm (extChartAt I p (f s).proj) = (f s).proj :=
    (extChartAt I p).left_inv hf_extsrc
  have h_target := congrArg (extChartAt I p).symm h_fst_eq
  rw [h_inv] at h_target
  exact h_target

end ManifoldIdentification

section HeadlineUniformExistence

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_existence_interval
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (ρ T : ℝ) (Φ : (E × E) × ℝ → E × E),
      0 < ρ ∧ 0 < T ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        Φ (((extChartAt I p p, v) : E × E), 0) =
          ((extChartAt I p p, v) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        ∃ (f : ℝ → TangentBundle I M),
          f 0 = (⟨p, v⟩ : TangentBundle I M) ∧
          IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g p) 0 ∧
          ∀ᶠ s in 𝓝 (0 : ℝ),
            (f s).proj =
              (extChartAt I p).symm
                (Φ (((extChartAt I p p, v) : E × E), s)).1) := by
  classical
  obtain ⟨b, ρ, T, Φ, hρ_pos, hT_pos, hb_sub, hΦ_initial, h_orbit_in, h_orbit_phase⟩ :=
    exists_uniform_orbit_hasDerivAt_chartPhaseVF (I := I) (g := g) (p := p)
  have h_orbit_target : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    intro v hv s hs
    have h_in_ball : Φ (((extChartAt I p p, v) : E × E), s) ∈
        Metric.ball ((extChartAt I p p, (0 : E)) : E × E) b.rIn :=
      h_orbit_in v hv s hs
    have h_in_closed : Φ (((extChartAt I p p, v) : E × E), s) ∈
        Metric.closedBall ((extChartAt I p p, (0 : E)) : E × E) b.rIn :=
      Metric.ball_subset_closedBall h_in_ball
    have h_inner_le_outer : b.rIn ≤ b.rOut := le_of_lt b.rIn_lt_rOut
    have h_in_outer : Φ (((extChartAt I p p, v) : E × E), s) ∈
        Metric.closedBall ((extChartAt I p p, (0 : E)) : E × E) b.rOut :=
      Metric.closedBall_subset_closedBall h_inner_le_outer h_in_closed
    exact hb_sub h_in_outer
  refine ⟨ρ, T, Φ, hρ_pos, hT_pos, ?_, ?_, ?_, ?_⟩
  · exact hΦ_initial
  · intro v hv s hs; exact h_orbit_target v hv s hs
  · exact h_orbit_phase
  · intro v hv
    have hΦ_initial_v : Φ (((extChartAt I p p, v) : E × E), 0) =
        ((extChartAt I p p, v) : E × E) := hΦ_initial v hv
    have hΦ_chart_phase : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s ∧
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
      have hIoo_nhds : Set.Ioo (-T) T ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, hT_pos⟩
      filter_upwards [hIoo_nhds] with s hs
      refine ⟨h_orbit_phase v hv s hs, ?_⟩
      exact h_orbit_target v hv s (Set.Ioo_subset_Icc_self hs)
    exact per_v_orbit_proj_eq_lift_proj_eventually (I := I) (g := g) (p := p)
      (v := v) (x₀ := extChartAt I p p) rfl
      (Φ := Φ) hΦ_initial_v hΦ_chart_phase

end HeadlineUniformExistence

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/UniformExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/TangentLift.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

open TangentBundle
  (chartFiberCoord extChartAt_tangent_apply_fst extChartAt_tangent_eq_at_proj
    extChartAt_tangent_zero_apply_chartFiber)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

section Definition

def chartFlowOrbitLift (Φ : (E × E) × ℝ → E × E) (p : M) (v : E) :
    ℝ → TangentBundle I M :=
  fun s => (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
    (Φ (((extChartAt I p p, v) : E × E), s))

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartFlowOrbitLift_apply
    (Φ : (E × E) × ℝ → E × E) (p : M) (v : E) (s : ℝ) :
    chartFlowOrbitLift (I := I) Φ p v s =
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (Φ (((extChartAt I p p, v) : E × E), s)) := rfl

end Definition

section InverseChart

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma mem_extChartAt_tangent_zero_target
    (p : M) {z : E × E}
    (hz : z ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    z ∈ (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).target := by
  classical
  have htarget := FiberBundle.extChartAt_target
    (IB := I) (F := E) (E := TangentSpace I)
    (x := (⟨p, (0 : E)⟩ : TangentBundle I M))
  rw [htarget]
  rcases hz with ⟨hz1, hz2⟩
  refine ⟨⟨?_, ?_⟩, hz2⟩
  · exact interior_subset hz1
  · rw [Set.mem_preimage, TangentBundle.trivializationAt_baseSet]
    have hz1_target : z.1 ∈ (extChartAt I p).target := interior_subset hz1
    have hz1_source : (extChartAt I p).symm z.1 ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hz1_target
    rwa [extChartAt_source] at hz1_source

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma extChartAt_tangent_zero_symm_proj
    (p : M) {z : E × E}
    (hz : z ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ((extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm z).proj =
      (extChartAt I p).symm z.1 := by
  classical
  have htgt := mem_extChartAt_tangent_zero_target (I := I) (p := p) hz
  set q : TangentBundle I M :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm z with hq_def
  have hq_extsrc : q ∈
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).source :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).map_target htgt
  have hq_chsrc : q ∈
      (chartAt (ModelProd H E) (⟨p, (0 : E)⟩ : TangentBundle I M)).source := by
    rwa [extChartAt_source] at hq_extsrc
  have hright :
      extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) q = z :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).right_inv htgt
  have hfst :=
    extChartAt_tangent_apply_fst (I := I)
      (q := (⟨p, (0 : E)⟩ : TangentBundle I M)) (p := q)
  have h_z1 : z.1 = extChartAt I p q.proj := by
    have := congrArg Prod.fst hright
    rw [hfst] at this
    exact this.symm
  have hq_extsrc_base : q.proj ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff (I := I) (M := M) q
      (⟨p, (0 : E)⟩ : TangentBundle I M)).mp hq_chsrc
  have hinv : (extChartAt I p).symm (extChartAt I p q.proj) = q.proj :=
    (extChartAt I p).left_inv hq_extsrc_base
  rw [h_z1, hinv]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma extChartAt_tangent_zero_apply_symm
    (p : M) {z : E × E}
    (hz : z ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
        ((extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm z) = z :=
  (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).right_inv
    (mem_extChartAt_tangent_zero_target (I := I) (p := p) hz)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartAt_source_of_extChartAt_tangent_zero_symm
    (p : M) {z : E × E}
    (hz : z ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ((extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm z).proj ∈
      (chartAt H p).source := by
  classical
  set q : TangentBundle I M :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm z with hq_def
  have htgt := mem_extChartAt_tangent_zero_target (I := I) (p := p) hz
  have hq_extsrc : q ∈
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).source :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).map_target htgt
  have hq_chsrc : q ∈
      (chartAt (ModelProd H E) (⟨p, (0 : E)⟩ : TangentBundle I M)).source := by
    rwa [extChartAt_source] at hq_extsrc
  exact (mem_chartAt_modelProd_zero_source_iff (I := I) p q).mp hq_chsrc

end InverseChart

section InitialValue

variable [I.Boundaryless]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_zero
    (p : M) (v : E) {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E)) :
    chartFlowOrbitLift (I := I) Φ p v 0 = (⟨p, v⟩ : TangentBundle I M) := by
  classical
  unfold chartFlowOrbitLift
  rw [hΦ_initial]
  set q : TangentBundle I M := (⟨p, v⟩ : TangentBundle I M) with hq_def
  have hp_source : p ∈ (chartAt H p).source := mem_chart_source H p
  have hq_proj_source : q.proj ∈ (chartAt H p).source := hp_source
  have hch :=
    extChartAt_tangent_zero_apply_chartFiber (I := I) p (p := q) hq_proj_source
  have hfiber : chartFiberCoord (I := I) p q = v := by
    rw [hq_def]
    change (trivializationAt E (TangentSpace I) p
        (⟨p, v⟩ : TangentBundle I M)).2 = v
    have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hp_source
    have hp_extsrc : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]; exact hp_source
    have hcore :
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p =
        (tangentBundleCore I M).coordChange (achart H p) (achart H p) p :=
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ)
        (b₀ := p) (b := p) hp_source
    have hself : ∀ w : E, tangentCoordChange I p p p w = w :=
      fun w =>
        tangentCoordChange_self (I := I) (x := p) (z := p) (v := w) hp_extsrc
    have hcore_at :
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v = v := by
      rw [hcore]; exact hself v
    have happly :
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v =
        (trivializationAt E (TangentSpace I) p
          (⟨p, v⟩ : TangentBundle I M)).2 := by
      change ((trivializationAt E (TangentSpace I) p).linearMapAt ℝ p) v = _
      have hcoe :=
        (trivializationAt E (TangentSpace I) p).coe_linearMapAt_of_mem
          (R := ℝ) hbase
      exact congrFun hcoe v
    rw [← happly, hcore_at]
  have h_q_proj : q.proj = p := by rw [hq_def]
  rw [h_q_proj, hfiber] at hch
  have hq_chsrc : q ∈ (chartAt (ModelProd H E)
      (⟨p, (0 : E)⟩ : TangentBundle I M)).source := by
    rw [mem_chartAt_modelProd_zero_source_iff (I := I) p q]
    exact hq_proj_source
  have hq_extsrc : q ∈
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).source := by
    rw [extChartAt_source]; exact hq_chsrc
  have hleft :
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) q) = q :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).left_inv hq_extsrc
  rw [← hch] at *
  exact hleft

end InitialValue

section ProjectionIdentity

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartFlowOrbitLift_proj
    (p : M) (v : E) {Φ : (E × E) × ℝ → E × E} (s : ℝ)
    (hΦ_target : Φ (((extChartAt I p p, v) : E × E), s) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    (chartFlowOrbitLift (I := I) Φ p v s).proj =
      (extChartAt I p).symm (Φ (((extChartAt I p p, v) : E × E), s)).1 := by
  unfold chartFlowOrbitLift
  exact extChartAt_tangent_zero_symm_proj (I := I) p hΦ_target

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartFlowOrbitLift_proj_mem_chartAt_source
    (p : M) (v : E) {Φ : (E × E) × ℝ → E × E} (s : ℝ)
    (hΦ_target : Φ (((extChartAt I p p, v) : E × E), s) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    (chartFlowOrbitLift (I := I) Φ p v s).proj ∈ (chartAt H p).source := by
  unfold chartFlowOrbitLift
  exact chartAt_source_of_extChartAt_tangent_zero_symm (I := I) p hΦ_target

end ProjectionIdentity

section ChartPushLiftIdentification

variable [I.Boundaryless]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_chartPushLift_eq
    (p : M) (v : E) {Φ : (E × E) × ℝ → E × E} (s : ℝ)
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E))
    (hΦ_target : Φ (((extChartAt I p p, v) : E × E), s) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    chartPushLift (I := I) (chartFlowOrbitLift (I := I) Φ p v) 0 s =
      Φ (((extChartAt I p p, v) : E × E), s) := by
  classical
  have hF0 : chartFlowOrbitLift (I := I) Φ p v 0 = (⟨p, v⟩ : TangentBundle I M) :=
    chartFlowOrbitLift_zero (I := I) p v hΦ_initial
  have hchart_eq :
      extChartAt I.tangent (chartFlowOrbitLift (I := I) Φ p v 0) =
        extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) := by
    rw [extChartAt_tangent_eq_at_proj (I := I) (chartFlowOrbitLift (I := I) Φ p v 0)]
    rw [hF0]
  unfold chartPushLift
  rw [hchart_eq]
  unfold chartFlowOrbitLift
  exact extChartAt_tangent_zero_apply_symm (I := I) p hΦ_target

end ChartPushLiftIdentification

section Continuity

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartFlowOrbitLift_continuousOn
    (p : M) (v : E) {Φ : (E × E) × ℝ → E × E} {T : ℝ}
    (hΦ_cont : ContinuousOn (fun s : ℝ => Φ (((extChartAt I p p, v) : E × E), s))
      (Set.Ioo (-T) T))
    (hΦ_target : ∀ s ∈ Set.Ioo (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ContinuousOn (chartFlowOrbitLift (I := I) Φ p v) (Set.Ioo (-T) T) := by
  classical
  have h_extsrc : ∀ s ∈ Set.Ioo (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).target := by
    intro s hs
    exact mem_extChartAt_tangent_zero_target (I := I) p (hΦ_target s hs)
  have hsymm_cont :=
    continuousOn_extChartAt_symm (I := I.tangent)
      (⟨p, (0 : E)⟩ : TangentBundle I M)
  unfold chartFlowOrbitLift
  refine hsymm_cont.comp hΦ_cont ?_
  intro s hs
  exact h_extsrc s hs

end Continuity

section IntegralCurveAtZero

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowOrbitLift_eventuallyEq_isMIntegralCurveAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E))
    (hΦ_chart_phase : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s ∧
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (g_v : ℝ → TangentBundle I M),
      g_v 0 = (⟨p, v⟩ : TangentBundle I M) ∧
      IsMIntegralCurveAt g_v (geodesicVectorFieldChart (I := I) g p) 0 ∧
      g_v =ᶠ[𝓝 (0 : ℝ)] chartFlowOrbitLift (I := I) Φ p v := by
  classical
  obtain ⟨g_v, hg0, hg_int⟩ :=
    Geodesic.exists_isMIntegralCurveAt_geodesicVectorFieldChart
      (I := I) (g := g) (p := p) (v := v)
  refine ⟨g_v, hg0, hg_int, ?_⟩
  have hF0 : chartFlowOrbitLift (I := I) Φ p v 0 = (⟨p, v⟩ : TangentBundle I M) :=
    chartFlowOrbitLift_zero (I := I) p v hΦ_initial
  have hg_proj0 : (g_v 0).proj = p := by rw [hg0]
  have hd_g_phase :=
    chartPushLift_eventually_hasDerivAt_chartPhaseVF_and_target_interior
      (I := I) (g := g) (α := p) (f := g_v) hg_proj0 hg_int
  have hc_g0 : chartPushLift (I := I) g_v 0 0 = ((extChartAt I p p, v) : E × E) := by
    have h := chartPushLift_self_pair (I := I) g_v 0
    rw [h]
    have hproj0 : (g_v 0).proj = p := hg_proj0
    rw [hproj0]
    have hfiber0 : chartFiberCoord (I := I) p (g_v 0) = v := by
      rw [hg0]
      change (trivializationAt E (TangentSpace I) p
          (⟨p, v⟩ : TangentBundle I M)).2 = v
      have hp_source : p ∈ (chartAt H p).source := mem_chart_source H p
      have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]; exact hp_source
      have hp_extsrc : p ∈ (extChartAt I p).source := by
        rw [extChartAt_source]; exact hp_source
      have hcore :
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p =
          (tangentBundleCore I M).coordChange (achart H p) (achart H p) p :=
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ)
          (b₀ := p) (b := p) hp_source
      have hself : ∀ w : E, tangentCoordChange I p p p w = w :=
        fun w => tangentCoordChange_self (I := I) (x := p) (z := p) (v := w) hp_extsrc
      have hcore_at :
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v = v := by
        rw [hcore]; exact hself v
      have happly :
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v =
          (trivializationAt E (TangentSpace I) p
            (⟨p, v⟩ : TangentBundle I M)).2 := by
        change ((trivializationAt E (TangentSpace I) p).linearMapAt ℝ p) v = _
        have hcoe :=
          (trivializationAt E (TangentSpace I) p).coe_linearMapAt_of_mem
            (R := ℝ) hbase
        exact congrFun hcoe v
      rw [← happly, hcore_at]
    rw [hfiber0]
  have hΦorbit_zero :
      (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s')) 0 =
        ((extChartAt I p p, v) : E × E) := hΦ_initial
  have hbase_interior : ((extChartAt I p p, v) : E × E) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have hp_extsrc : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]; exact mem_chart_source H p
    have h_target : extChartAt I p p ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source hp_extsrc
    refine ⟨?_, Set.mem_univ _⟩
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p h_target
  have hcd_eq := chartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := p)
    (c₁ := chartPushLift (I := I) g_v 0)
    (c₂ := fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
    (z₀ := ((extChartAt I p p, v) : E × E))
    hbase_interior hc_g0 hΦorbit_zero hd_g_phase hΦ_chart_phase
  have hchart_eq :
      extChartAt I.tangent (g_v 0) =
        extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) := by
    rw [extChartAt_tangent_eq_at_proj (I := I) (g_v 0), hg0]
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hg_cont0 : ContinuousAt g_v 0 := hg_int.continuousAt
  have hcomp0 : ContinuousAt (fun s => (g_v s).proj) 0 :=
    hπ_cont.continuousAt.comp hg_cont0
  have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
  have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
  have hp_nhds : (chartAt H p).source ∈ 𝓝 p := hp_open.mem_nhds hp_mem
  have hsrc_nhds : (fun s : ℝ => (g_v s).proj) ⁻¹' (chartAt H p).source ∈
      𝓝 (0 : ℝ) := by
    apply hcomp0.preimage_mem_nhds
    rw [hg_proj0]; exact hp_nhds
  filter_upwards [hcd_eq, hsrc_nhds] with s hs_eq hs_source
  unfold chartPushLift at hs_eq
  rw [hchart_eq] at hs_eq
  have hg_source : g_v s ∈ (chartAt (ModelProd H E)
      (⟨p, (0 : E)⟩ : TangentBundle I M)).source :=
    (mem_chartAt_modelProd_zero_source_iff (I := I) p (g_v s)).mpr hs_source
  have hg_extsrc : g_v s ∈
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).source := by
    rw [extChartAt_source]; exact hg_source
  have hleft :
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_v s)) = g_v s :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).left_inv hg_extsrc
  unfold chartFlowOrbitLift
  rw [← hs_eq]
  exact hleft.symm

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_isMIntegralCurveAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E))
    (hΦ_chart_phase : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s ∧
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
      (geodesicVectorFieldChart (I := I) g p) 0 := by
  classical
  obtain ⟨g_v, _hg0, hg_int, hg_eq⟩ :=
    exists_chartFlowOrbitLift_eventuallyEq_isMIntegralCurveAt_zero
      (I := I) (g := g) (p := p) (v := v) (Φ := Φ) hΦ_initial hΦ_chart_phase
  rw [IsMIntegralCurveAt] at hg_int ⊢
  filter_upwards [hg_int, hg_eq, hg_eq.eventually_nhds] with s hs_int hs_eq hs_eq_nhds
  rw [← hs_eq]
  refine hs_int.congr_of_eventuallyEq ?_
  filter_upwards [hs_eq_nhds] with x hx
  exact hx.symm

end IntegralCurveAtZero

section HeadlineUniform

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_chartFlowOrbitLift
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (ρ T : ℝ) (Φ : (E × E) × ℝ → E × E),
      0 < ρ ∧ 0 < T ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        Φ (((extChartAt I p p, v) : E × E), 0) =
          ((extChartAt I p p, v) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        chartFlowOrbitLift (I := I) Φ p v 0 =
          (⟨p, v⟩ : TangentBundle I M)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        (chartFlowOrbitLift (I := I) Φ p v s).proj =
          (extChartAt I p).symm
            (Φ (((extChartAt I p p, v) : E × E), s)).1) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        chartPushLift (I := I) (chartFlowOrbitLift (I := I) Φ p v) 0 s =
          Φ (((extChartAt I p p, v) : E × E), s)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
          (geodesicVectorFieldChart (I := I) g p) 0) := by
  classical
  obtain ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, _hF_data⟩ :=
    exists_uniform_existence_interval (I := I) (g := g) (p := p)
  refine ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact chartFlowOrbitLift_zero (I := I) p v (hΦ_initial v hv)
  · intro v hv s hs
    exact chartFlowOrbitLift_proj (I := I) p v s (hΦ_target v hv s hs)
  · intro v hv s hs
    exact chartFlowOrbitLift_chartPushLift_eq (I := I) p v s
      (hΦ_initial v hv) (hΦ_target v hv s hs)
  · intro v hv
    have hΦ_phase_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s ∧
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
      have hIoo_nhds : Set.Ioo (-T) T ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, hT_pos⟩
      filter_upwards [hIoo_nhds] with s hs
      refine ⟨hΦ_phase v hv s hs, ?_⟩
      exact hΦ_target v hv s (Set.Ioo_subset_Icc_self hs)
    exact chartFlowOrbitLift_isMIntegralCurveAt_zero (I := I) (g := g) (p := p)
      (v := v) (Φ := Φ) (hΦ_initial v hv) hΦ_phase_ev

end HeadlineUniform

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/TangentLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/InverseManifoldChain.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

open TangentBundle
  (chartFiberCoord extChartAt_tangent_zero_apply_chartFiber)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

section ChartPhaseAtZeroSection

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem eventually_hasDerivAt_chartPhaseVF_at_zero_section
    {g : SmoothRiemannianMetric I M} {α : M} {s₀ : ℝ}
    {f : ℝ → TangentBundle I M}
    (hα_source : (f s₀).proj ∈ (chartAt H α).source)
    (hf : IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g α) s₀) :
    ∀ᶠ s in 𝓝 s₀,
      HasDerivAt
        (fun s' : ℝ => extChartAt I.tangent
          (⟨α, (0 : E)⟩ : TangentBundle I M) (f s'))
        (chartPhaseVF (I := I) g α
          (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f s))) s := by
  classical
  set q₀ : TangentBundle I M := (⟨α, (0 : E)⟩ : TangentBundle I M) with hq₀_def
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hf_cont0 : ContinuousAt f s₀ := hf.continuousAt
  have hcomp0 : ContinuousAt (fun s => (f s).proj) s₀ :=
    hπ_cont.continuousAt.comp hf_cont0
  have hα_open : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have hα_nhds : (chartAt H α).source ∈ 𝓝 ((f s₀).proj) :=
    hα_open.mem_nhds hα_source
  have hsrc_nhds : (fun s : ℝ => (f s).proj) ⁻¹' (chartAt H α).source ∈ 𝓝 s₀ :=
    hcomp0.preimage_mem_nhds hα_nhds
  filter_upwards [hf, hsrc_nhds] with s hHas hs_source
  have hf_chsrc : f s ∈ (chartAt (ModelProd H E) q₀).source :=
    (mem_chartAt_modelProd_zero_source_iff (I := I) α (f s)).mpr hs_source
  have hf_extsrc : f s ∈ (extChartAt I.tangent q₀).source := by
    rw [extChartAt_source]; exact hf_chsrc
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (DifferentialGeometry.HasMFDerivAt.hasFDerivAt_model
    (HasMFDerivAt.comp s (hasMFDerivAt_extChartAt (I := I.tangent) hf_chsrc)
      hHas)).congr_fderiv ?_
  refine (tangentLinearMapToModel_comp _ _).trans ?_
  apply ContinuousLinearMap.ext
  intro a
  change tangentLinearMapToModel (I := I.tangent) (I' := I.tangent)
      (mfderiv I.tangent I.tangent (chartAt (ModelProd H E) q₀) (f s)) _ = _
  change tangentLinearMapToModel (I := I.tangent) (I' := I.tangent)
      (mfderiv I.tangent I.tangent (chartAt (ModelProd H E) q₀) (f s))
        (a • tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (f s)
          (geodesicVectorFieldChart (I := I) g α (f s))) = _
  have hchartMap :
      tangentLinearMapToModel (I := I.tangent) (I' := I.tangent)
          (mfderiv I.tangent I.tangent (chartAt (ModelProd H E) q₀) (f s)) =
        tangentCoordChange I.tangent (f s) q₀ (f s) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [tangentLinearMapToModel_apply,
      mfderiv_chartAt_eq_tangentCoordChange hf_chsrc]
    rfl
  rw [hchartMap, map_smul, ContinuousLinearMap.toSpanSingleton_apply]
  congr 1
  rw [tangentSpaceModelContinuousLinearEquiv_apply]
  rw [hq₀_def]
  trans (geodesicVectorFieldChartFiber (I := I) g α (f s))
  · exact tangentCoordChange_tangent_geodesicVF (I := I) g α (f s) hs_source
  · symm
    rw [extChartAt_tangent_zero_apply_chartFiber (I := I) α hs_source]
    rfl

end ChartPhaseAtZeroSection

section LocalLiftAtsZero

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_local_lift_at
    (g : SmoothRiemannianMetric I M) (α : M)
    {q : TangentBundle I M}
    (hq : q.proj ∈ (chartAt H α).source) (s₀ : ℝ) :
    ∃ g_local : ℝ → TangentBundle I M,
      g_local s₀ = q ∧
      IsMIntegralCurveAt g_local (geodesicVectorFieldChart (I := I) g α) s₀ := by
  classical
  have hsmooth : ContMDiffAt I.tangent I.tangent.tangent ∞
      (fun w : TangentBundle I M =>
        (⟨w, geodesicVectorFieldChart (I := I) g α w⟩ :
          TangentBundle I.tangent (TangentBundle I M))) q :=
    geodesicVectorFieldChart_contMDiffAt (I := I) g α (p₀ := q) hq
  have hsmooth1 : ContMDiffAt I.tangent I.tangent.tangent 1
      (fun w : TangentBundle I M =>
        (⟨w, geodesicVectorFieldChart (I := I) g α w⟩ :
          TangentBundle I.tangent (TangentBundle I M))) q :=
    hsmooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  exact
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
      (I := I.tangent) (M := TangentBundle I M)
      (v := geodesicVectorFieldChart (I := I) g α)
      (t₀ := s₀) (x₀ := q) hsmooth1

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma local_lift_eventuallyEq_chartFlowOrbitLift
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {Φ : (E × E) × ℝ → E × E} {s₀ : ℝ}
    (hΦ_target_s₀ : Φ (((extChartAt I p p, v) : E × E), s₀) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_chart_phase : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s ∧
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    {g_local : ℝ → TangentBundle I M}
    (hg_local_s₀ : g_local s₀ = chartFlowOrbitLift (I := I) Φ p v s₀)
    (hg_local_int : IsMIntegralCurveAt g_local
      (geodesicVectorFieldChart (I := I) g p) s₀) :
    g_local =ᶠ[𝓝 s₀] chartFlowOrbitLift (I := I) Φ p v := by
  classical
  have hF_s₀_source : (chartFlowOrbitLift (I := I) Φ p v s₀).proj ∈
      (chartAt H p).source :=
    chartFlowOrbitLift_proj_mem_chartAt_source (I := I) p v s₀ hΦ_target_s₀
  have hg_local_s₀_source : (g_local s₀).proj ∈ (chartAt H p).source := by
    rw [hg_local_s₀]; exact hF_s₀_source
  have hd_gloc :=
    eventually_hasDerivAt_chartPhaseVF_at_zero_section (I := I)
      (g := g) (α := p) (s₀ := s₀) (f := g_local) hg_local_s₀_source hg_local_int
  set c₁ : ℝ → E × E := fun τ : ℝ =>
    extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local (s₀ + τ)) with hc₁_def
  set c₂ : ℝ → E × E := fun τ : ℝ =>
    Φ (((extChartAt I p p, v) : E × E), s₀ + τ) with hc₂_def
  set z₀ : E × E := Φ (((extChartAt I p p, v) : E × E), s₀) with hz₀_def
  have hz₀_interior : z₀ ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := hΦ_target_s₀
  have hc₂_zero : c₂ 0 = z₀ := by
    change Φ (((extChartAt I p p, v) : E × E), s₀ + 0) =
      Φ (((extChartAt I p p, v) : E × E), s₀)
    rw [add_zero]
  have hc₁_zero : c₁ 0 = z₀ := by
    change extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local (s₀ + 0)) =
      Φ (((extChartAt I p p, v) : E × E), s₀)
    rw [add_zero, hg_local_s₀]
    unfold chartFlowOrbitLift
    exact extChartAt_tangent_zero_apply_symm (I := I) p hΦ_target_s₀
  have hd_c₂ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      HasDerivAt c₂ (chartPhaseVF (I := I) g p (c₂ τ)) τ ∧
      c₂ τ ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have htranslate : Tendsto (fun τ : ℝ => s₀ + τ) (𝓝 0) (𝓝 s₀) := by
      have h1 : ContinuousAt (fun τ : ℝ => s₀ + τ) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have : Tendsto (fun τ : ℝ => s₀ + τ) (𝓝 0) (𝓝 (s₀ + 0)) := h1
      simpa using this
    have hev := htranslate.eventually hΦ_chart_phase
    filter_upwards [hev] with τ hτ
    obtain ⟨hτD, hτT⟩ := hτ
    refine ⟨?_, hτT⟩
    have h_shift : HasDerivAt (fun τ : ℝ => s₀ + τ) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add s₀
    have hcomp := hτD.scomp τ h_shift
    simp only [one_smul] at hcomp
    rw [hc₂_def]
    change HasDerivAt
      ((fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s')) ∘
        fun τ : ℝ => s₀ + τ)
      (chartPhaseVF (I := I) g p
        (Φ (((extChartAt I p p, v) : E × E), s₀ + τ))) τ
    exact hcomp
  have hd_c₁ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      HasDerivAt c₁ (chartPhaseVF (I := I) g p (c₁ τ)) τ ∧
      c₁ τ ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have hπ_cont : Continuous
        (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
      FiberBundle.continuous_proj E (TangentSpace I)
    have hc₁_target_int : ∀ᶠ τ in 𝓝 (0 : ℝ),
        c₁ τ ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
      have hcomp : ContinuousAt (fun τ : ℝ => (g_local (s₀ + τ)).proj) 0 := by
        have h_shift : ContinuousAt (fun τ : ℝ => s₀ + τ) 0 :=
          (continuous_const.add continuous_id).continuousAt
        have h_gloc_at : ContinuousAt g_local (s₀ + 0) := by
          rw [add_zero]; exact hg_local_int.continuousAt
        exact hπ_cont.continuousAt.comp (h_gloc_at.comp h_shift)
      have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
      have hp_nhds : (chartAt H p).source ∈ 𝓝 ((g_local s₀).proj) := by
        apply hp_open.mem_nhds
        rw [hg_local_s₀]; exact hF_s₀_source
      have hval0 : (g_local (s₀ + 0)).proj = (g_local s₀).proj := by
        rw [add_zero]
      have hpre : (fun τ : ℝ => (g_local (s₀ + τ)).proj) ⁻¹'
          (chartAt H p).source ∈ 𝓝 (0 : ℝ) := by
        apply hcomp.preimage_mem_nhds
        rw [hval0]; exact hp_nhds
      filter_upwards [hpre] with τ hτ
      have hpair :
          extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local (s₀ + τ)) =
            (extChartAt I p (g_local (s₀ + τ)).proj,
              chartFiberCoord (I := I) p (g_local (s₀ + τ))) :=
        extChartAt_tangent_zero_apply_chartFiber (I := I) p hτ
      refine ⟨?_, Set.mem_univ _⟩
      show (c₁ τ).1 ∈ _
      have h_c₁_val : c₁ τ =
          (extChartAt I p (g_local (s₀ + τ)).proj,
            chartFiberCoord (I := I) p (g_local (s₀ + τ))) := hpair
      rw [h_c₁_val]
      change extChartAt I p (g_local (s₀ + τ)).proj ∈ _
      have h_extsrc : (g_local (s₀ + τ)).proj ∈ (extChartAt I p).source := by
        rw [extChartAt_source]; exact hτ
      have h_target : extChartAt I p (g_local (s₀ + τ)).proj ∈ (extChartAt I p).target :=
        (extChartAt I p).map_source h_extsrc
      exact extChartAt_target_subset_interior_of_boundaryless (I := I) p h_target
    have htranslate : Tendsto (fun τ : ℝ => s₀ + τ) (𝓝 0) (𝓝 s₀) := by
      have h1 : ContinuousAt (fun τ : ℝ => s₀ + τ) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have : Tendsto (fun τ : ℝ => s₀ + τ) (𝓝 0) (𝓝 (s₀ + 0)) := h1
      simpa using this
    have hd_gloc_shift := htranslate.eventually hd_gloc
    filter_upwards [hd_gloc_shift, hc₁_target_int] with τ hτD hτT
    refine ⟨?_, hτT⟩
    have h_shift : HasDerivAt (fun τ : ℝ => s₀ + τ) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add s₀
    have hcomp := hτD.scomp τ h_shift
    simp only [one_smul] at hcomp
    rw [hc₁_def]
    change HasDerivAt
      ((fun s' : ℝ => extChartAt I.tangent
        (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local s')) ∘
          fun τ : ℝ => s₀ + τ)
      (chartPhaseVF (I := I) g p
        (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
          (g_local (s₀ + τ)))) τ
    exact hcomp
  have hc_eq : c₁ =ᶠ[𝓝 (0 : ℝ)] c₂ :=
    chartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := p)
      (c₁ := c₁) (c₂ := c₂) (z₀ := z₀) hz₀_interior hc₁_zero hc₂_zero hd_c₁ hd_c₂
  have htranslate_inv : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 0) := by
    have h1 : ContinuousAt (fun s : ℝ => s - s₀) s₀ :=
      (continuous_id.sub continuous_const).continuousAt
    have : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) := h1
    simpa using this
  have hc_eq_in_s : ∀ᶠ s in 𝓝 s₀, c₁ (s - s₀) = c₂ (s - s₀) := htranslate_inv.eventually hc_eq
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hgloc_proj_source : ∀ᶠ s in 𝓝 s₀, (g_local s).proj ∈ (chartAt H p).source := by
    have hcomp : ContinuousAt (fun s : ℝ => (g_local s).proj) s₀ :=
      hπ_cont.continuousAt.comp hg_local_int.continuousAt
    have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
    apply hcomp.preimage_mem_nhds
    rw [show (g_local s₀).proj = (chartFlowOrbitLift (I := I) Φ p v s₀).proj
      from by rw [hg_local_s₀]]
    exact hp_open.mem_nhds hF_s₀_source
  have hΦ_target_ev : ∀ᶠ s in 𝓝 s₀,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hΦ_chart_phase] with s hs
    exact hs.2
  filter_upwards [hc_eq_in_s, hgloc_proj_source, hΦ_target_ev] with s hs_c_eq hs_gloc_source hs_orbit_t
  have hs_ext_eq :
      extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local s) =
        Φ (((extChartAt I p p, v) : E × E), s) := by
    have h₁ : c₁ (s - s₀) =
        extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local s) := by
      simp [hc₁_def, add_sub_cancel]
    have h₂ : c₂ (s - s₀) = Φ (((extChartAt I p p, v) : E × E), s) := by
      simp [hc₂_def, add_sub_cancel]
    rw [← h₁, hs_c_eq, h₂]
  have h_F_v_eq :
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (Φ (((extChartAt I p p, v) : E × E), s)) =
      chartFlowOrbitLift (I := I) Φ p v s := rfl
  have hgloc_chsrc : g_local s ∈
      (chartAt (ModelProd H E) (⟨p, (0 : E)⟩ : TangentBundle I M)).source :=
    (mem_chartAt_modelProd_zero_source_iff (I := I) p (g_local s)).mpr hs_gloc_source
  have hgloc_extsrc : g_local s ∈
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).source := by
    rw [extChartAt_source]; exact hgloc_chsrc
  have hleft :
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local s)) = g_local s :=
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).left_inv hgloc_extsrc
  rw [← hleft, hs_ext_eq]
  rfl

end LocalLiftAtsZero

section IntegralCurveOnIoo

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_isMIntegralCurveAt_of_mem_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) {T : ℝ}
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (-T) T) :
    IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
      (geodesicVectorFieldChart (I := I) g p) s₀ := by
  classical
  have hF_s₀_source : (chartFlowOrbitLift (I := I) Φ p v s₀).proj ∈
      (chartAt H p).source :=
    chartFlowOrbitLift_proj_mem_chartAt_source (I := I) p v s₀
      (hΦ_target_Icc s₀ (Set.Ioo_subset_Icc_self hs₀))
  obtain ⟨g_local, hg_local_s₀, hg_local_int⟩ :=
    exists_local_lift_at (I := I) (g := g) (α := p) (q := chartFlowOrbitLift (I := I) Φ p v s₀)
      hF_s₀_source s₀
  have hΦ_chart_phase : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s ∧
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have hIoo_nhds : Set.Ioo (-T) T ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds hs₀
    filter_upwards [hIoo_nhds] with s hs
    refine ⟨hΦ_phase_Ioo s hs, ?_⟩
    exact hΦ_target_Icc s (Set.Ioo_subset_Icc_self hs)
  have h_eq : g_local =ᶠ[𝓝 s₀] chartFlowOrbitLift (I := I) Φ p v :=
    local_lift_eventuallyEq_chartFlowOrbitLift (I := I) (g := g) (p := p) (v := v)
      (Φ := Φ) (s₀ := s₀)
      (hΦ_target_Icc s₀ (Set.Ioo_subset_Icc_self hs₀)) hΦ_chart_phase
      hg_local_s₀ hg_local_int
  rw [IsMIntegralCurveAt] at hg_local_int ⊢
  filter_upwards [hg_local_int, h_eq, h_eq.eventually_nhds] with s hs_int hs_eq hs_eq_nhds
  rw [← hs_eq]
  refine hs_int.congr_of_eventuallyEq ?_
  filter_upwards [hs_eq_nhds] with x hx
  exact hx.symm

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_isMIntegralCurveOn_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) {T : ℝ}
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s) :
    IsMIntegralCurveOn (chartFlowOrbitLift (I := I) Φ p v)
      (geodesicVectorFieldChart (I := I) g p) (Set.Ioo (-T) T) := by
  apply IsMIntegralCurveAt.isMIntegralCurveOn
  intro s₀ hs₀
  exact chartFlowOrbitLift_isMIntegralCurveAt_of_mem_Ioo (I := I) g p v
    hΦ_target_Icc hΦ_phase_Ioo hs₀

end IntegralCurveOnIoo

section HeadlineRD3a

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowOrbitLift_isMIntegralCurveOn_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (ρ T : ℝ) (Φ : (E × E) × ℝ → E × E),
      0 < ρ ∧ 0 < T ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        Φ (((extChartAt I p p, v) : E × E), 0) =
          ((extChartAt I p p, v) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        chartFlowOrbitLift (I := I) Φ p v 0 =
          (⟨p, v⟩ : TangentBundle I M)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        IsMIntegralCurveOn (chartFlowOrbitLift (I := I) Φ p v)
          (geodesicVectorFieldChart (I := I) g p) (Set.Ioo (-T) T)) := by
  classical
  obtain ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, hF_0,
    _hF_proj, _hF_chartPush, _hF_int⟩ :=
    exists_uniform_chartFlowOrbitLift (I := I) (g := g) (p := p)
  refine ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, hF_0, ?_⟩
  intro v hv
  exact chartFlowOrbitLift_isMIntegralCurveOn_Ioo (I := I) g p v
    (hΦ_target v hv) (hΦ_phase v hv)

end HeadlineRD3a

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/InverseManifoldChain.lean ======
