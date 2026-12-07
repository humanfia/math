-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/Existence.lean, DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/PreconnectedPropagation.lean, DifferentialGeometry/Geometry/Exponential/ChartFlow/Rescaling/Lift.lean, DifferentialGeometry/Geometry/Exponential/Smoothness/AtZero/Smoothness.lean, DifferentialGeometry/Geometry/Exponential/Smoothness/AtZero/Derivative.lean, DifferentialGeometry/Geometry/Exponential/LocalDiffeomorphism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.InverseManifoldChain
import Submission.DG.Geometry.Exponential.Smoothness.AtZero.ZeroSectionMatch
import Submission.DG.Geometry.Geodesic.Flow.ChartPhase
import Submission.DG.Geometry.Geodesic.Maximal.Rescaling
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Exponential.ChartFlow.Rescaling.Basic
import Submission.DG.Geometry.Geodesic.Maximal.Interval
import Submission.DG.Analysis.ODE.Flow.C1Regularity.FrechetDerivative
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/Existence.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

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

section UnifiedPackaging

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_unified_chartFlow
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (Φ : (E × E) × ℝ → E × E) (ρ T T_match : ℝ),
      0 < ρ ∧ 0 < T ∧ 0 < T_match ∧ T_match ≤ T ∧
      ContDiffOn ℝ 1 Φ
        ((Metric.ball ((extChartAt I p p, (0 : E)) : E × E) ρ) ×ˢ
          Set.Ioo (-T) T) ∧
      Φ (((extChartAt I p p, (0 : E)) : E × E), 0) =
        ((extChartAt I p p, (0 : E)) : E × E) ∧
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
      (∀ s ∈ Set.Ioo (-T_match) T_match,
        Φ (((extChartAt I p p, (0 : E)) : E × E), s) =
          ((extChartAt I p p, (0 : E)) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        IsMIntegralCurveOn (chartFlowOrbitLift (I := I) Φ p v)
          (geodesicVectorFieldChart (I := I) g p) (Set.Ioo (-T) T)) := by
  classical
  set x₀ : E := extChartAt I p p with hx₀_def
  have hx₀_source : p ∈ (extChartAt I p).source :=
    mem_extChartAt_source (I := I) p
  have hx₀_target : x₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hx₀_interior : x₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hx₀_target
  obtain ⟨b, r, ε, ρ_V4, T_V4, Φ, hr, hε, hρ_V4_pos, hT_V4_pos, hb_sub, hΦ_ILF,
    hΦ_cd_V4, hΦ_initial0⟩ :=
    Geodesic.exists_chartPhase_contDiffOn_isLocalFlow_combined
      (I := I) (g := g) (α := p) (x₀ := x₀) (v₀ := (0 : E)) hx₀_interior
  obtain ⟨ρ₀, T₀, hρ₀_pos, hT₀_pos, hρ₀_le_V4, hT₀_lt_V4, h_orbit_in⟩ :=
    exists_uniform_orbit_in_inner_ball
      (x₀ := x₀)
      (b := b) (ρ_V4 := ρ_V4) (T_V4 := T_V4) hρ_V4_pos hT_V4_pos
      (Φ := Φ) hΦ_cd_V4 hΦ_initial0
  set ρ : ℝ := min ρ₀ ((r : ℝ) / 2) with hρ_def
  have hρ_pos : 0 < ρ := by
    apply lt_min hρ₀_pos
    have : (0 : ℝ) < (r : ℝ) := hr
    linarith
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_le_ρ_V4 : ρ ≤ ρ_V4 := le_trans hρ_le_ρ₀ hρ₀_le_V4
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
  have hT_lt_T_V4 : T < T_V4 := lt_of_le_of_lt hT_le_T₀ hT₀_lt_V4
  have hΦ_cd : ContDiffOn ℝ 1 Φ
      ((Metric.ball ((x₀, (0 : E)) : E × E) ρ) ×ˢ Set.Ioo (-T) T) := by
    apply hΦ_cd_V4.mono
    intro w hw
    refine ⟨?_, ?_⟩
    · exact (Metric.ball_subset_ball hρ_le_ρ_V4) hw.1
    · refine ⟨?_, ?_⟩
      · linarith [hw.2.1]
      · linarith [hw.2.2]
  have hΦ_initial_v : ∀ v ∈ Metric.ball (0 : E) ρ,
      Φ (((x₀, v) : E × E), 0) = ((x₀, v) : E × E) := by
    intro v hv
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
    have hv_in : ((x₀, v) : E × E) ∈
        Metric.closedBall ((x₀, (0 : E)) : E × E) (r : ℝ) := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      simp only [dist_self, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hv_r : ‖v‖ ≤ (r : ℝ) := le_of_lt (lt_of_lt_of_le hv hρ_le_r)
      exact max_le hr_nn hv_r
    exact hΦ_ILF.apply_initial ((x₀, v) : E × E) hv_in
  have h_inner_T : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
      Φ (((x₀, v) : E × E), s) ∈
        Metric.ball (((x₀, (0 : E)) : E × E)) b.rIn := by
    intro v hv s hs
    have hv_ρ₀ : v ∈ Metric.ball (0 : E) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      have : ‖v‖ < ρ := hv
      exact lt_of_lt_of_le this hρ_le_ρ₀
    have hs_T₀ : s ∈ Set.Icc (-T₀) T₀ := by
      refine ⟨?_, ?_⟩
      · linarith [hs.1]
      · linarith [hs.2]
    exact h_orbit_in v hv_ρ₀ s hs_T₀
  have hΦ_target : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
      Φ (((x₀, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    intro v hv s hs
    have h_in_ball := h_inner_T v hv s hs
    have h_in_closed : Φ (((x₀, v) : E × E), s) ∈
        Metric.closedBall ((x₀, (0 : E)) : E × E) b.rIn :=
      Metric.ball_subset_closedBall h_in_ball
    have h_inner_le_outer : b.rIn ≤ b.rOut := le_of_lt b.rIn_lt_rOut
    have h_in_outer : Φ (((x₀, v) : E × E), s) ∈
        Metric.closedBall ((x₀, (0 : E)) : E × E) b.rOut :=
      Metric.closedBall_subset_closedBall h_inner_le_outer h_in_closed
    exact hb_sub h_in_outer
  have hΦ_phase : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
        (chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s))) s := by
    intro v hv s hs
    exact orbit_hasDerivAt_chartPhaseVF_uniform
      (I := I) (g := g) (p := p) (x₀ := x₀)
      (b := b) (r := r) (ε := ε)
      (Φ := Φ) hΦ_ILF
      (ρ := ρ) (T := T) hT_lt_ε hρ_le_r h_inner_T v hv s hs
  have hconst_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      Φ (((x₀, (0 : E)) : E × E), s) = ((x₀, (0 : E)) : E × E) := by
    change ∀ᶠ s in 𝓝 (0 : ℝ),
      Φ (((extChartAt I p p, (0 : E)) : E × E), s) =
        ((extChartAt I p p, (0 : E)) : E × E)
    exact chartFlow_zero_section_eventually_const (I := I) (g := g) (p := p)
      (Φ := Φ) (b := b) (r := r) (ε := ε) hΦ_ILF hb_sub hr hε
  rcases Filter.eventually_iff_exists_mem.mp hconst_ev with ⟨U, hU_nhds, hU⟩
  rcases _root_.mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hV_mem_zero⟩
  rcases (Metric.isOpen_iff.mp hV_open) (0 : ℝ) hV_mem_zero with
    ⟨δ_match, hδ_match_pos, hδ_sub⟩
  set T_match : ℝ := min δ_match T with hT_match_def
  have hT_match_pos : 0 < T_match := lt_min hδ_match_pos hT_pos
  have hT_match_le_T : T_match ≤ T := min_le_right _ _
  have hT_match_le_δ : T_match ≤ δ_match := min_le_left _ _
  have hΦ_const_zero_section :
      ∀ s ∈ Set.Ioo (-T_match) T_match,
        Φ (((x₀, (0 : E)) : E × E), s) = ((x₀, (0 : E)) : E × E) := by
    intro s hs
    have hs_in_V : s ∈ V := by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      refine ⟨?_, ?_⟩
      · have h1 : -T_match < s := hs.1
        linarith
      · have h2 : s < T_match := hs.2
        linarith
    exact hU _ (hVU hs_in_V)
  have hF_int : ∀ v ∈ Metric.ball (0 : E) ρ,
      IsMIntegralCurveOn (chartFlowOrbitLift (I := I) Φ p v)
        (geodesicVectorFieldChart (I := I) g p) (Set.Ioo (-T) T) := by
    intro v hv
    exact chartFlowOrbitLift_isMIntegralCurveOn_Ioo (I := I) g p v
      (hΦ_target v hv) (hΦ_phase v hv)
  refine ⟨Φ, ρ, T, T_match, hρ_pos, hT_pos, hT_match_pos, hT_match_le_T, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiffOn ℝ 1 Φ
      ((Metric.ball ((extChartAt I p p, (0 : E)) : E × E) ρ) ×ˢ Set.Ioo (-T) T)
    exact hΦ_cd
  · change Φ (((extChartAt I p p, (0 : E)) : E × E), 0) =
      ((extChartAt I p p, (0 : E)) : E × E)
    exact hΦ_initial0
  · intro v hv
    change Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E)
    exact hΦ_initial_v v hv
  · intro v hv s hs
    change Φ (((extChartAt I p p, v) : E × E), s) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)
    exact hΦ_target v hv s hs
  · intro v hv s hs
    change HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
      (chartPhaseVF (I := I) g p
        (Φ (((extChartAt I p p, v) : E × E), s))) s
    exact hΦ_phase v hv s hs
  · intro s hs
    change Φ (((extChartAt I p p, (0 : E)) : E × E), s) =
      ((extChartAt I p p, (0 : E)) : E × E)
    exact hΦ_const_zero_section s hs
  · intro v hv
    exact hF_int v hv

end UnifiedPackaging

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/PreconnectedPropagation.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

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

section MaximalGeodesicWitnessFromLift

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exists_interval_isGeodesicOnWithInitial_of_integralCurveAt
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {g_v : ℝ → TangentBundle I M}
    (hg0 : g_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hg_int : IsMIntegralCurveAt g_v
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∃ (ε : ℝ), 0 < ε ∧
      IsMIntegralCurveOn g_v (geodesicVectorFieldChart (I := I) g p)
        (Metric.ball (0 : ℝ) ε) ∧
      IsGeodesicOnWithInitial (I := I) g
        (projectCurve (I := I) g_v) (Metric.ball (0 : ℝ) ε) p v ∧
      (∀ s ∈ Metric.ball (0 : ℝ) ε, (g_v s).proj ∈ (chartAt H p).source) := by
  classical
  have hg_int' := hg_int
  rw [isMIntegralCurveAt_iff'] at hg_int'
  obtain ⟨ε₀, hε₀, hg_on⟩ := hg_int'
  have hcont_g_v : ContinuousAt g_v 0 := hg_int.continuousAt
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hcomp : ContinuousAt (fun s => (g_v s).proj) 0 :=
    hπ_cont.continuousAt.comp hcont_g_v
  have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
  have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
  have hg0_proj : (g_v 0).proj = p := by rw [hg0]
  have hpreim_nhds :
      (fun s => (g_v s).proj) ⁻¹' (chartAt H p).source ∈ 𝓝 (0 : ℝ) := by
    apply hcomp.preimage_mem_nhds
    rw [hg0_proj]; exact hp_open.mem_nhds hp_mem
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.mp hpreim_nhds
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_, ?_, ?_⟩
  · exact hg_on.mono (Metric.ball_subset_ball (min_le_left _ _))
  · refine ⟨g_v, fun _ => rfl, hg0, ?_⟩
    apply (isMIntegralCurveOn_geodesicVectorFieldChart_iff g p
      (fun s hs => hε₁_sub (Metric.ball_subset_ball (min_le_right _ _) hs))).mp
    exact hg_on.mono (Metric.ball_subset_ball (min_le_left _ _))
  · intro s hs
    have hs_ε₁ : s ∈ Metric.ball (0 : ℝ) ε₁ :=
      Metric.ball_subset_ball (min_le_right _ _) hs
    exact hε₁_sub hs_ε₁

end MaximalGeodesicWitnessFromLift

section ClopenPropagation

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isMIntegralCurveOn_eq_of_isPreconnected
    (g : SmoothRiemannianMetric I M) (p : M)
    {f₁ f₂ : ℝ → TangentBundle I M}
    {K : Set ℝ} (hK_open : IsOpen K) (hK_conn : IsPreconnected K)
    (h0_K : (0 : ℝ) ∈ K)
    (hf₁_on : IsMIntegralCurveOn f₁ (geodesicVectorFieldChart (I := I) g p) K)
    (hf₂_on : IsMIntegralCurveOn f₂ (geodesicVectorFieldChart (I := I) g p) K)
    (hf₁_source : ∀ s ∈ K, (f₁ s).proj ∈ (chartAt H p).source)
    (h0_eq : f₁ 0 = f₂ 0) :
    Set.EqOn f₁ f₂ K := by
  classical
  set A : Set ℝ := {s ∈ K | f₁ s = f₂ s} with hA_def
  have h0_A : (0 : ℝ) ∈ A := ⟨h0_K, h0_eq⟩
  have hf₁_cont : ContinuousOn f₁ K := hf₁_on.continuousOn
  have hf₂_cont : ContinuousOn f₂ K := hf₂_on.continuousOn
  have hA_rel_open : ∀ s ∈ A, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ∩ K ⊆ A := by
    intro s hs_A
    obtain ⟨hs_K, hs_eq⟩ := hs_A
    have hK_nhds : K ∈ 𝓝 s := hK_open.mem_nhds hs_K
    have hf₁_at_s : IsMIntegralCurveAt f₁
        (geodesicVectorFieldChart (I := I) g p) s :=
      hf₁_on.isMIntegralCurveAt hK_nhds
    have hf₂_at_s : IsMIntegralCurveAt f₂
        (geodesicVectorFieldChart (I := I) g p) s :=
      hf₂_on.isMIntegralCurveAt hK_nhds
    have hsrc_s : (f₁ s).proj ∈ (chartAt H p).source := hf₁_source s hs_K
    have heq_ev :=
      isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
        (I := I) (g := g) (α := p) (t₀ := s)
        (f₁ := f₁) (f₂ := f₂) hsrc_s hf₁_at_s hf₂_at_s hs_eq
    rw [Filter.eventuallyEq_iff_exists_mem] at heq_ev
    obtain ⟨U₀, hU₀_nhds, hU₀_eq⟩ := heq_ev
    obtain ⟨U, hU_sub, hU_open, hs_U⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    refine ⟨U, hU_open, hs_U, ?_⟩
    intro s' hs'
    refine ⟨hs'.2, ?_⟩
    exact hU₀_eq (hU_sub hs'.1)
  have hKnA_rel_open : ∀ s ∈ K \ A, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ∩ K ⊆ K \ A := by
    intro s hs_KnA
    obtain ⟨hs_K, hs_nA⟩ := hs_KnA
    have hs_neq : f₁ s ≠ f₂ s := by
      intro h
      exact hs_nA ⟨hs_K, h⟩
    have hpair_cont : ContinuousAt (fun s : ℝ => (f₁ s, f₂ s)) s := by
      apply ContinuousAt.prodMk
      · exact (hf₁_cont.continuousWithinAt hs_K).continuousAt (hK_open.mem_nhds hs_K)
      · exact (hf₂_cont.continuousWithinAt hs_K).continuousAt (hK_open.mem_nhds hs_K)
    have hdiag_closed : IsClosed {q : TangentBundle I M × TangentBundle I M | q.1 = q.2} :=
      isClosed_diagonal
    have hndiag_open : IsOpen {q : TangentBundle I M × TangentBundle I M | q.1 ≠ q.2} :=
      hdiag_closed.isOpen_compl
    have hpreim : (fun s : ℝ => (f₁ s, f₂ s)) ⁻¹'
        {q : TangentBundle I M × TangentBundle I M | q.1 ≠ q.2} ∈ 𝓝 s :=
      hpair_cont.preimage_mem_nhds (hndiag_open.mem_nhds hs_neq)
    obtain ⟨U, hU_sub, hU_open, hs_U⟩ := _root_.mem_nhds_iff.mp hpreim
    refine ⟨U, hU_open, hs_U, ?_⟩
    intro s' hs'
    refine ⟨hs'.2, ?_⟩
    intro hs'_A
    obtain ⟨_, hs'_eq⟩ := hs'_A
    have : f₁ s' ≠ f₂ s' := hU_sub hs'.1
    exact this hs'_eq
  intro s hs_K
  by_contra h_neq
  have hs_KnA : s ∈ K \ A := ⟨hs_K, fun h => h_neq h.2⟩
  set U_A : Set ℝ := ⋃ (s : ℝ) (hsA : s ∈ A), Classical.choose (hA_rel_open s hsA) with hU_A_def
  have hU_A_open : IsOpen U_A := by
    apply isOpen_iUnion; intro s
    apply isOpen_iUnion; intro hsA
    exact (Classical.choose_spec (hA_rel_open s hsA)).1
  have hA_sub_U_A : A ⊆ U_A := by
    intro x hx
    simp only [hU_A_def, Set.mem_iUnion]
    refine ⟨x, hx, (Classical.choose_spec (hA_rel_open x hx)).2.1⟩
  have hU_A_inter_K_sub_A : U_A ∩ K ⊆ A := by
    intro x ⟨hx_U, hx_K⟩
    simp only [hU_A_def, Set.mem_iUnion] at hx_U
    obtain ⟨s', hs'_A, hx_s'⟩ := hx_U
    have hsub := (Classical.choose_spec (hA_rel_open s' hs'_A)).2.2
    exact hsub ⟨hx_s', hx_K⟩
  set U_KnA : Set ℝ := ⋃ (s : ℝ) (hsKnA : s ∈ K \ A),
    Classical.choose (hKnA_rel_open s hsKnA) with hU_KnA_def
  have hU_KnA_open : IsOpen U_KnA := by
    apply isOpen_iUnion; intro s
    apply isOpen_iUnion; intro hsKnA
    exact (Classical.choose_spec (hKnA_rel_open s hsKnA)).1
  have hKnA_sub_U_KnA : K \ A ⊆ U_KnA := by
    intro x hx
    simp only [hU_KnA_def, Set.mem_iUnion]
    refine ⟨x, hx, (Classical.choose_spec (hKnA_rel_open x hx)).2.1⟩
  have hU_KnA_inter_K_sub_KnA : U_KnA ∩ K ⊆ K \ A := by
    intro x ⟨hx_U, hx_K⟩
    simp only [hU_KnA_def, Set.mem_iUnion] at hx_U
    obtain ⟨s', hs'_KnA, hx_s'⟩ := hx_U
    have hsub := (Classical.choose_spec (hKnA_rel_open s' hs'_KnA)).2.2
    exact hsub ⟨hx_s', hx_K⟩
  have hK_cover : K ⊆ U_A ∪ U_KnA := by
    intro x hx_K
    by_cases hxA : x ∈ A
    · left; exact hA_sub_U_A hxA
    · right; exact hKnA_sub_U_KnA ⟨hx_K, hxA⟩
  have hcontra : (K ∩ (U_A ∩ U_KnA)).Nonempty :=
    hK_conn U_A U_KnA hU_A_open hU_KnA_open hK_cover
      ⟨0, h0_K, hA_sub_U_A h0_A⟩
      ⟨s, hs_K, hKnA_sub_U_KnA hs_KnA⟩
  obtain ⟨x, hx_K, hx_UA, hx_UKnA⟩ := hcontra
  have hxA : x ∈ A := hU_A_inter_K_sub_A ⟨hx_UA, hx_K⟩
  have hxKnA : x ∈ K \ A := hU_KnA_inter_K_sub_KnA ⟨hx_UKnA, hx_K⟩
  exact hxKnA.2 hxA

end ClopenPropagation

section PicardLiftProjEqMaximalGeodesic

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem picardLift_proj_eq_maximalGeodesic_on_ball
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {g_v : ℝ → TangentBundle I M}
    (hg0 : g_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hg_int : IsMIntegralCurveAt g_v
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ t ∈ Metric.ball (0 : ℝ) ε,
        maximalGeodesic (I := I) g p v t = (g_v t).proj := by
  classical
  obtain ⟨ε, hε, _, hgeo, _⟩ :=
    exists_interval_isGeodesicOnWithInitial_of_integralCurveAt (I := I) (g := g) (p := p)
      (v := v) hg0 hg_int
  refine ⟨ε, hε, ?_⟩
  exact maximalGeodesic_eqOn g Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected
    (Metric.mem_ball_self hε) hgeo

end PicardLiftProjEqMaximalGeodesic

section ChartFlowOrbitLiftProjEqMaximalGeodesic

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_proj_eq_maximalGeodesic_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {Φ : (E × E) × ℝ → E × E}
    (hF_0 : chartFlowOrbitLift (I := I) Φ p v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hF_int : IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      (chartFlowOrbitLift (I := I) Φ p v s).proj =
        maximalGeodesic (I := I) g p v s := by
  classical
  obtain ⟨g_v, hg0, hg_int⟩ :=
    exists_isMIntegralCurveAt_geodesicVectorFieldChart (I := I) (g := g)
      (p := p) (v := v)
  obtain ⟨ε, hε, h_max_eq⟩ :=
    picardLift_proj_eq_maximalGeodesic_on_ball (I := I) (g := g) (p := p)
      (v := v) hg0 hg_int
  have hF_proj_0 : (chartFlowOrbitLift (I := I) Φ p v 0).proj = p := by
    rw [hF_0]
  have hp_source : (g_v 0).proj ∈ (chartAt H p).source := by
    rw [hg0]; exact mem_chart_source H p
  have h0_eq : g_v 0 = chartFlowOrbitLift (I := I) Φ p v 0 := by
    rw [hg0, hF_0]
  have hgF_ev :=
    isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
      (I := I) (g := g) (α := p) (t₀ := 0)
      (f₁ := g_v) (f₂ := chartFlowOrbitLift (I := I) Φ p v)
      hp_source hg_int hF_int h0_eq
  have h_ball_nhds : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
  filter_upwards [hgF_ev, h_ball_nhds] with s hs_eq hs_ball
  have h_max_s : maximalGeodesic (I := I) g p v s = (g_v s).proj :=
    h_max_eq s hs_ball
  rw [h_max_s, ← hs_eq]

end ChartFlowOrbitLiftProjEqMaximalGeodesic

section HeadlineRD2

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowOrbitLift_eventually_proj_eq_maximalGeodesic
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
        IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
          (geodesicVectorFieldChart (I := I) g p) 0) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        ∀ᶠ s in 𝓝 (0 : ℝ),
          (chartFlowOrbitLift (I := I) Φ p v s).proj =
            maximalGeodesic (I := I) g p v s) := by
  classical
  obtain ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, hF_0,
    _hF_proj, _hF_chartPush, hF_int⟩ :=
    exists_uniform_chartFlowOrbitLift (I := I) (g := g) (p := p)
  refine ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, hF_0,
    hF_int, ?_⟩
  intro v hv
  exact chartFlowOrbitLift_proj_eq_maximalGeodesic_eventually
    (I := I) (g := g) (p := p) (v := v) (Φ := Φ) (hF_0 v hv) (hF_int v hv)

end HeadlineRD2

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/PreconnectedPropagation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Rescaling/Lift.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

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

section Definition

def chartFlowOrbitLiftRescaled
    (Φ : (E × E) × ℝ → E × E) (p : M) (t' : ℝ) (v : E) :
    ℝ → TangentBundle I M :=
  fun s => (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
    (rescaleChartOrbit (E := E) t' (Φ (((extChartAt I p p, v) : E × E), t' * s)))

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartFlowOrbitLiftRescaled_apply
    (Φ : (E × E) × ℝ → E × E) (p : M) (t' : ℝ) (v : E) (s : ℝ) :
    chartFlowOrbitLiftRescaled (I := I) Φ p t' v s =
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (rescaleChartOrbit (E := E) t' (Φ (((extChartAt I p p, v) : E × E), t' * s))) := rfl

end Definition

section ChartTargetInterior

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] in
lemma rescaleChartOrbit_mem_chartTargetInterior
    {p : M} (t' : ℝ) {z : E × E}
    (hz : z ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    rescaleChartOrbit (E := E) t' z ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
  refine ⟨?_, Set.mem_univ _⟩
  change z.1 ∈ _
  exact hz.1

end ChartTargetInterior

section InitialValue

variable [I.Boundaryless]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLiftRescaled_zero
    (p : M) (v : E) (t' : ℝ) {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E)) :
    chartFlowOrbitLiftRescaled (I := I) Φ p t' v 0 =
      (⟨p, t' • v⟩ : TangentBundle I M) := by
  classical
  have hzero : chartFlowOrbitLiftRescaled (I := I) Φ p t' v 0 =
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
        (rescaleChartOrbit (E := E) t' (Φ (((extChartAt I p p, v) : E × E), 0))) := by
    unfold chartFlowOrbitLiftRescaled
    rw [mul_zero]
  rw [hzero, hΦ_initial]
  change (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm
      ((extChartAt I p p, t' • v) : E × E) = (⟨p, t' • v⟩ : TangentBundle I M)
  exact chartFlowOrbitLift_zero (I := I) (Φ := fun _ => ((extChartAt I p p, t' • v) : E × E))
    p (t' • v) rfl

end InitialValue

section ProjectionIdentity

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartFlowOrbitLiftRescaled_proj
    (p : M) (v : E) (t' : ℝ) {Φ : (E × E) × ℝ → E × E} (s : ℝ)
    (hΦ_target : Φ (((extChartAt I p p, v) : E × E), t' * s) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s).proj =
      (extChartAt I p).symm (Φ (((extChartAt I p p, v) : E × E), t' * s)).1 := by
  classical
  unfold chartFlowOrbitLiftRescaled
  have hresc_target := rescaleChartOrbit_mem_chartTargetInterior (I := I) (p := p)
    t' hΦ_target
  have h := extChartAt_tangent_zero_symm_proj (I := I) (p := p)
    (z := rescaleChartOrbit (E := E) t' (Φ (((extChartAt I p p, v) : E × E), t' * s)))
    hresc_target
  rw [h]
  rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartFlowOrbitLiftRescaled_proj_mem_chartAt_source
    (p : M) (v : E) (t' : ℝ) {Φ : (E × E) × ℝ → E × E} (s : ℝ)
    (hΦ_target : Φ (((extChartAt I p p, v) : E × E), t' * s) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s).proj ∈
      (chartAt H p).source := by
  classical
  unfold chartFlowOrbitLiftRescaled
  have hresc_target := rescaleChartOrbit_mem_chartTargetInterior (I := I) (p := p)
    t' hΦ_target
  exact chartAt_source_of_extChartAt_tangent_zero_symm (I := I) (p := p) hresc_target

end ProjectionIdentity

section RescaledChartPhase

variable [I.Boundaryless]

lemma mul_mem_Ioo_of_pos_of_lt
    {T t' : ℝ} (ht' : 0 < t') {s : ℝ}
    (hs : s ∈ Set.Ioo (-T / t') (T / t')) :
    t' * s ∈ Set.Ioo (-T) T := by
  obtain ⟨hlo, hhi⟩ := hs
  constructor
  · have h1 : t' * (-T / t') < t' * s := mul_lt_mul_of_pos_left hlo ht'
    have h2 : t' * (-T / t') = -T := by
      field_simp
    linarith
  · have h1 : t' * s < t' * (T / t') := mul_lt_mul_of_pos_left hhi ht'
    have h2 : t' * (T / t') = T := by
      field_simp
    linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma rescaled_orbit_hasDerivAt_chartPhaseVF
    {g : SmoothRiemannianMetric I M} {p : M} {Φ : (E × E) × ℝ → E × E}
    {T t' : ℝ} (ht'_pos : 0 < t') (v : E)
    (hΦ_phase : ∀ s' ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s'' : ℝ => Φ (((extChartAt I p p, v) : E × E), s''))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s'))) s')
    {s : ℝ} (hs : s ∈ Set.Ioo (-T / t') (T / t')) :
    HasDerivAt
      (fun s' : ℝ =>
        rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s')))
      (chartPhaseVF (I := I) g p
        (rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s)))) s := by
  classical
  have hts : t' * s ∈ Set.Ioo (-T) T :=
    mul_mem_Ioo_of_pos_of_lt ht'_pos hs
  have hd : HasDerivAt (fun s'' : ℝ => Φ (((extChartAt I p p, v) : E × E), s''))
      (chartPhaseVF (I := I) g p
        (Φ (((extChartAt I p p, v) : E × E), t' * s))) (t' * s) :=
    hΦ_phase (t' * s) hts
  exact hasDerivAt_rescaled_orbit (I := I) (g := g) (α := p)
    (c := fun s'' : ℝ => Φ (((extChartAt I p p, v) : E × E), s''))
    (s₀ := s) (a := t') hd

end RescaledChartPhase

section LocalLiftAtsZero

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma local_lift_eventuallyEq_chartFlowOrbitLiftRescaled
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) (t' : ℝ)
    {Φ : (E × E) × ℝ → E × E} {s₀ : ℝ}
    (hΦ_target_s₀ : Φ (((extChartAt I p p, v) : E × E), t' * s₀) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hd_phase : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt
        (fun s' : ℝ => rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s')))
        (chartPhaseVF (I := I) g p
          (rescaleChartOrbit (E := E) t'
            (Φ (((extChartAt I p p, v) : E × E), t' * s)))) s ∧
      Φ (((extChartAt I p p, v) : E × E), t' * s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    {g_local : ℝ → TangentBundle I M}
    (hg_local_s₀ : g_local s₀ = chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀)
    (hg_local_int : IsMIntegralCurveAt g_local
      (geodesicVectorFieldChart (I := I) g p) s₀) :
    g_local =ᶠ[𝓝 s₀] chartFlowOrbitLiftRescaled (I := I) Φ p t' v := by
  classical
  have hresc_target_s₀ :=
    rescaleChartOrbit_mem_chartTargetInterior (I := I) (p := p) t' hΦ_target_s₀
  have hF_s₀_source : (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀).proj ∈
      (chartAt H p).source :=
    chartFlowOrbitLiftRescaled_proj_mem_chartAt_source (I := I) p v t' s₀ hΦ_target_s₀
  have hg_local_s₀_source : (g_local s₀).proj ∈ (chartAt H p).source := by
    rw [hg_local_s₀]; exact hF_s₀_source
  have hd_gloc :=
    eventually_hasDerivAt_chartPhaseVF_at_zero_section (I := I)
      (g := g) (α := p) (s₀ := s₀) (f := g_local) hg_local_s₀_source hg_local_int
  set c₁ : ℝ → E × E := fun τ : ℝ =>
    extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local (s₀ + τ)) with hc₁_def
  set c₂ : ℝ → E × E := fun τ : ℝ =>
    rescaleChartOrbit (E := E) t' (Φ (((extChartAt I p p, v) : E × E), t' * (s₀ + τ)))
    with hc₂_def
  set z₀ : E × E := rescaleChartOrbit (E := E) t'
      (Φ (((extChartAt I p p, v) : E × E), t' * s₀)) with hz₀_def
  have hz₀_interior : z₀ ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := hresc_target_s₀
  have hc₂_zero : c₂ 0 = z₀ := by
    change rescaleChartOrbit (E := E) t'
        (Φ (((extChartAt I p p, v) : E × E), t' * (s₀ + 0))) =
      rescaleChartOrbit (E := E) t'
        (Φ (((extChartAt I p p, v) : E × E), t' * s₀))
    rw [add_zero]
  have hc₁_zero : c₁ 0 = z₀ := by
    change extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
        (g_local (s₀ + 0)) = z₀
    rw [add_zero, hg_local_s₀]
    unfold chartFlowOrbitLiftRescaled
    exact extChartAt_tangent_zero_apply_symm (I := I) p hresc_target_s₀
  have htranslate : Tendsto (fun τ : ℝ => s₀ + τ) (𝓝 0) (𝓝 s₀) := by
    have h1 : ContinuousAt (fun τ : ℝ => s₀ + τ) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have : Tendsto (fun τ : ℝ => s₀ + τ) (𝓝 0) (𝓝 (s₀ + 0)) := h1
    simpa using this
  have hd_c₂ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      HasDerivAt c₂ (chartPhaseVF (I := I) g p (c₂ τ)) τ ∧
      c₂ τ ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have hev := htranslate.eventually hd_phase
    filter_upwards [hev] with τ hτ
    obtain ⟨hτD, hτT⟩ := hτ
    refine ⟨?_, ?_⟩
    · have h_shift : HasDerivAt (fun τ : ℝ => s₀ + τ) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add s₀
      have hcomp := hτD.scomp τ h_shift
      simp only [one_smul] at hcomp
      rw [hc₂_def]
      change HasDerivAt
        ((fun s' : ℝ => rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s'))) ∘
            fun τ : ℝ => s₀ + τ)
        (chartPhaseVF (I := I) g p
          (rescaleChartOrbit (E := E) t'
            (Φ (((extChartAt I p p, v) : E × E), t' * (s₀ + τ))))) τ
      exact hcomp
    · exact rescaleChartOrbit_mem_chartTargetInterior (I := I) (p := p) t' hτT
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
    have hval0 : (g_local (s₀ + 0)).proj = (g_local s₀).proj := by rw [add_zero]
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
  have hd_c₁ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      HasDerivAt c₁ (chartPhaseVF (I := I) g p (c₁ τ)) τ ∧
      c₁ τ ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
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
  have hc_eq_in_s : ∀ᶠ s in 𝓝 s₀, c₁ (s - s₀) = c₂ (s - s₀) :=
    htranslate_inv.eventually hc_eq
  have hgloc_proj_source : ∀ᶠ s in 𝓝 s₀, (g_local s).proj ∈ (chartAt H p).source := by
    have hcomp : ContinuousAt (fun s : ℝ => (g_local s).proj) s₀ :=
      hπ_cont.continuousAt.comp hg_local_int.continuousAt
    have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
    apply hcomp.preimage_mem_nhds
    rw [show (g_local s₀).proj = (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀).proj
      from by rw [hg_local_s₀]]
    exact hp_open.mem_nhds hF_s₀_source
  filter_upwards [hc_eq_in_s, hgloc_proj_source] with s hs_c_eq hs_gloc_source
  have hs_ext_eq :
      extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local s) =
        rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s)) := by
    have h₁ : c₁ (s - s₀) =
        extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M) (g_local s) := by
      simp [hc₁_def, add_sub_cancel]
    have h₂ : c₂ (s - s₀) =
        rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s)) := by
      simp [hc₂_def, add_sub_cancel]
    rw [← h₁, hs_c_eq, h₂]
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
  unfold chartFlowOrbitLiftRescaled
  rw [← hleft, hs_ext_eq]

end LocalLiftAtsZero

section IntegralCurveOnIoo

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLiftRescaled_isMIntegralCurveAt_of_mem_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {T t' : ℝ} (ht'_pos : 0 < t')
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (-T / t') (T / t')) :
    IsMIntegralCurveAt (chartFlowOrbitLiftRescaled (I := I) Φ p t' v)
      (geodesicVectorFieldChart (I := I) g p) s₀ := by
  classical
  have hts₀ : t' * s₀ ∈ Set.Ioo (-T) T :=
    mul_mem_Ioo_of_pos_of_lt ht'_pos hs₀
  have hts₀_Icc : t' * s₀ ∈ Set.Icc (-T) T := Set.Ioo_subset_Icc_self hts₀
  have hΦ_target_s₀ := hΦ_target_Icc (t' * s₀) hts₀_Icc
  have hF_s₀_source : (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀).proj ∈
      (chartAt H p).source :=
    chartFlowOrbitLiftRescaled_proj_mem_chartAt_source (I := I) p v t' s₀ hΦ_target_s₀
  have hsmooth : ContMDiffAt I.tangent I.tangent.tangent ∞
      (fun w : TangentBundle I M =>
        (⟨w, geodesicVectorFieldChart (I := I) g p w⟩ :
          TangentBundle I.tangent (TangentBundle I M)))
      (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀) :=
    geodesicVectorFieldChart_contMDiffAt (I := I) g p
      (p₀ := chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀) hF_s₀_source
  have hsmooth1 : ContMDiffAt I.tangent I.tangent.tangent 1
      (fun w : TangentBundle I M =>
        (⟨w, geodesicVectorFieldChart (I := I) g p w⟩ :
          TangentBundle I.tangent (TangentBundle I M)))
      (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀) :=
    hsmooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨g_local, hg_local_s₀, hg_local_int⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
      (I := I.tangent) (M := TangentBundle I M)
      (v := geodesicVectorFieldChart (I := I) g p)
      (t₀ := s₀) (x₀ := chartFlowOrbitLiftRescaled (I := I) Φ p t' v s₀) hsmooth1
  have hd_phase_ev : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt
        (fun s' : ℝ => rescaleChartOrbit (E := E) t'
          (Φ (((extChartAt I p p, v) : E × E), t' * s')))
        (chartPhaseVF (I := I) g p
          (rescaleChartOrbit (E := E) t'
            (Φ (((extChartAt I p p, v) : E × E), t' * s)))) s ∧
      Φ (((extChartAt I p p, v) : E × E), t' * s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    have hIoo_nhds : Set.Ioo (-T / t') (T / t') ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds hs₀
    filter_upwards [hIoo_nhds] with s hs
    refine ⟨?_, ?_⟩
    · exact rescaled_orbit_hasDerivAt_chartPhaseVF (I := I) (g := g) (p := p)
        (Φ := Φ) (T := T) (t' := t') ht'_pos v hΦ_phase_Ioo hs
    · exact hΦ_target_Icc (t' * s)
        (Set.Ioo_subset_Icc_self (mul_mem_Ioo_of_pos_of_lt ht'_pos hs))
  have h_eq : g_local =ᶠ[𝓝 s₀] chartFlowOrbitLiftRescaled (I := I) Φ p t' v :=
    local_lift_eventuallyEq_chartFlowOrbitLiftRescaled (I := I) (g := g) (p := p)
      (v := v) (t' := t') (Φ := Φ) (s₀ := s₀)
      hΦ_target_s₀ hd_phase_ev hg_local_s₀ hg_local_int
  rw [IsMIntegralCurveAt] at hg_local_int ⊢
  filter_upwards [hg_local_int, h_eq, h_eq.eventually_nhds] with s hs_int hs_eq hs_eq_nhds
  rw [← hs_eq]
  refine hs_int.congr_of_eventuallyEq ?_
  filter_upwards [hs_eq_nhds] with x hx
  exact hx.symm

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLiftRescaled_isMIntegralCurveOn_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {T t' : ℝ} (ht'_pos : 0 < t')
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s) :
    IsMIntegralCurveOn (chartFlowOrbitLiftRescaled (I := I) Φ p t' v)
      (geodesicVectorFieldChart (I := I) g p) (Set.Ioo (-T / t') (T / t')) := by
  apply IsMIntegralCurveAt.isMIntegralCurveOn
  intro s₀ hs₀
  exact chartFlowOrbitLiftRescaled_isMIntegralCurveAt_of_mem_Ioo (I := I) g p v
    ht'_pos hΦ_target_Icc hΦ_phase_Ioo hs₀

end IntegralCurveOnIoo

section ProjectionAtOne

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

private lemma isPreconnected_Ioo_real (a b : ℝ) :
    IsPreconnected (Set.Ioo a b) :=
  (convex_Ioo a b).isPreconnected

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rescaled_lift_witness_data
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {T t' : ℝ} (ht'_pos : 0 < t')
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E))
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s) :
    chartFlowOrbitLiftRescaled (I := I) Φ p t' v 0 =
      (⟨p, t' • v⟩ : TangentBundle I M) ∧
    IsMIntegralCurveOn (chartFlowOrbitLiftRescaled (I := I) Φ p t' v)
      (geodesicVectorFieldChart (I := I) g p)
      (Set.Ioo (-T / t') (T / t')) := by
  refine ⟨?_, ?_⟩
  · exact chartFlowOrbitLiftRescaled_zero (I := I) p v t' hΦ_initial
  · exact chartFlowOrbitLiftRescaled_isMIntegralCurveOn_Ioo (I := I) g p v
      ht'_pos hΦ_target_Icc hΦ_phase_Ioo

omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLiftRescaled_proj_eq_maximalGeodesic_on_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {T t' : ℝ} (ht'_pos : 0 < t')
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E))
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s)
    {s : ℝ} (hs : s ∈ Set.Ioo (-T / t') (T / t')) :
    (chartFlowOrbitLiftRescaled (I := I) Φ p t' v s).proj =
      maximalGeodesic (I := I) g p (t' • v) s := by
  classical
  obtain ⟨hF0, hF_int⟩ :=
    rescaled_lift_witness_data (I := I) (g := g) (p := p) (v := v)
      (T := T) (t' := t') ht'_pos (Φ := Φ) hΦ_initial hΦ_target_Icc hΦ_phase_Ioo
  set J : Set ℝ := Set.Ioo (-T / t') (T / t') with hJ_def
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conn : IsPreconnected J := isPreconnected_Ioo_real _ _
  have hT_div : 0 < T / t' := by
    have hineq : -T / t' < T / t' := lt_trans hs.1 hs.2
    have : -T < T := by
      have := mul_lt_mul_of_pos_right hineq ht'_pos
      field_simp at this
      linarith
    have hT_pos : 0 < T := by linarith
    exact div_pos hT_pos ht'_pos
  have hT_div_neg : -T / t' < 0 := by
    rw [neg_div]; exact neg_lt_zero.mpr hT_div
  have h0_J : (0 : ℝ) ∈ J := ⟨hT_div_neg, hT_div⟩
  have hsrc : ∀ u ∈ J,
      (chartFlowOrbitLiftRescaled (I := I) Φ p t' v u).proj ∈ (chartAt H p).source := by
    intro u hu
    exact chartFlowOrbitLiftRescaled_proj_mem_chartAt_source (I := I) p v t' u
      (hΦ_target_Icc (t' * u)
        (Set.Ioo_subset_Icc_self (mul_mem_Ioo_of_pos_of_lt ht'_pos hu)))
  have hgeo : IsGeodesicOnWithInitial (I := I) g
      (fun u => (chartFlowOrbitLiftRescaled (I := I) Φ p t' v u).proj) J p (t' • v) :=
    ⟨_, fun _ => rfl, hF0,
      (isMIntegralCurveOn_geodesicVectorFieldChart_iff g p hsrc).mp hF_int⟩
  exact (maximalGeodesic_eqOn g hJ_open hJ_conn h0_J hgeo hs).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLiftRescaled_proj_at_one
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {T t' : ℝ} (ht'_pos : 0 < t') (ht'_lt : t' < T)
    {Φ : (E × E) × ℝ → E × E}
    (hΦ_initial : Φ (((extChartAt I p p, v) : E × E), 0) =
      ((extChartAt I p p, v) : E × E))
    (hΦ_target_Icc : ∀ s ∈ Set.Icc (-T) T,
      Φ (((extChartAt I p p, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E))
    (hΦ_phase_Ioo : ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
        (chartPhaseVF (I := I) g p
          (Φ (((extChartAt I p p, v) : E × E), s))) s) :
    (chartFlowOrbitLiftRescaled (I := I) Φ p t' v 1).proj =
      expMap (I := I) g p (show TangentSpace I p from t' • v) := by
  classical
  have h1_in : (1 : ℝ) ∈ Set.Ioo (-T / t') (T / t') := by
    refine ⟨?_, ?_⟩
    · have hT_pos : 0 < T := lt_trans ht'_pos ht'_lt
      have : -T / t' < 0 := by
        rw [neg_div]
        exact neg_lt_zero.mpr (div_pos hT_pos ht'_pos)
      linarith
    · rw [lt_div_iff₀ ht'_pos]
      linarith
  have hproj1 := chartFlowOrbitLiftRescaled_proj_eq_maximalGeodesic_on_Ioo
    (I := I) (g := g) (p := p) (v := v) (T := T) (t' := t') ht'_pos
    (Φ := Φ) hΦ_initial hΦ_target_Icc hΦ_phase_Ioo (s := 1) h1_in
  rw [hproj1]
  rfl

end ProjectionAtOne

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Rescaling/Lift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/Smoothness/AtZero/Smoothness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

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

section Existence

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartFlowGeodesicMatchAtZero
    (g : SmoothRiemannianMetric I M) (p : M) :
    HasChartFlowGeodesicMatchAtZero (I := I) g p := by
  classical
  obtain ⟨Φ, ρ, T, T_match, hρ_pos, hT_pos, hT_match_pos, hT_match_le_T,
    hΦ_cd, hΦ_initial0, hΦ_initial_v, hΦ_target, hΦ_phase, hΦ_const_zero, _hF_int⟩ :=
    exists_unified_chartFlow (I := I) g p
  set t' : ℝ := T_match / 2 with ht'_def
  have ht'_pos : 0 < t' := by
    have : (0 : ℝ) < T_match / 2 := half_pos hT_match_pos
    rw [ht'_def]; exact this
  have ht'_lt_T_match : t' < T_match := by
    rw [ht'_def]
    exact half_lt_self hT_match_pos
  have ht'_lt_T : t' < T := lt_of_lt_of_le ht'_lt_T_match hT_match_le_T
  have ht'_in_Ioo : t' ∈ Set.Ioo (-T) T := by
    refine ⟨?_, ht'_lt_T⟩
    linarith
  have ht'_mul_one : t' * 1 = t' := mul_one t'
  have hmatch : ChartFlowGeodesicMatchAt (I := I) g p Φ t' ρ := by
    intro v hv_ball
    have hΦ_initial_v_at : Φ (((extChartAt I p p, v) : E × E), 0) =
        ((extChartAt I p p, v) : E × E) := hΦ_initial_v v hv_ball
    have hΦ_target_v : ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
      intro s hs
      exact hΦ_target v hv_ball s hs
    have hΦ_phase_v : ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s := by
      intro s hs
      exact hΦ_phase v hv_ball s hs
    have hproj1 :=
      chartFlowOrbitLiftRescaled_proj_at_one (I := I) (g := g) (p := p) (v := v)
        (T := T) (t' := t') ht'_pos ht'_lt_T (Φ := Φ)
        hΦ_initial_v_at hΦ_target_v hΦ_phase_v
    have hΦ_target_t' : Φ (((extChartAt I p p, v) : E × E), t' * 1) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
      rw [ht'_mul_one]
      exact hΦ_target_v t' (Set.Ioo_subset_Icc_self ht'_in_Ioo)
    have hproj_def :=
      chartFlowOrbitLiftRescaled_proj (I := I) (p := p) (v := v) (t' := t')
        (Φ := Φ) (s := 1) hΦ_target_t'
    have hcand_unfold : chartFlowSlice (I := I) Φ p t' v =
        (extChartAt I p).symm (Φ (((extChartAt I p p, v) : E × E), t')).1 := rfl
    have hproj_def' :
        (chartFlowOrbitLiftRescaled (I := I) Φ p t' v 1).proj =
          (extChartAt I p).symm (Φ (((extChartAt I p p, v) : E × E), t')).1 := by
      rw [hproj_def, ht'_mul_one]
    rw [← hproj1, hproj_def', ← hcand_unfold]
  have ht'_in_match : t' ∈ Set.Ioo (-T_match) T_match := by
    refine ⟨?_, ht'_lt_T_match⟩
    linarith
  have hΦ_t'_zero : Φ (((extChartAt I p p, (0 : E)) : E × E), t') =
      ((extChartAt I p p, (0 : E)) : E × E) := hΦ_const_zero t' ht'_in_match
  have hΦ_t'_zero_fst : (Φ (((extChartAt I p p, (0 : E)) : E × E), t')).1 =
      extChartAt I p p := by
    rw [hΦ_t'_zero]
  have hx₀_source : p ∈ (extChartAt I p).source :=
    mem_extChartAt_source (I := I) p
  have hx₀_target : extChartAt I p p ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hval_target : (Φ (((extChartAt I p p, (0 : E)) : E × E), t')).1 ∈
      (extChartAt I p).target := by
    rw [hΦ_t'_zero_fst]; exact hx₀_target
  have hval_symm : (extChartAt I p).symm
      (Φ (((extChartAt I p p, (0 : E)) : E × E), t')).1 = p := by
    rw [hΦ_t'_zero_fst]
    exact (extChartAt I p).left_inv hx₀_source
  exact ⟨Φ, ρ, T, t', ρ, hρ_pos, hT_pos, ht'_pos, ht'_in_Ioo, hρ_pos,
    hΦ_cd, hval_target, hval_symm, hmatch⟩

end Existence

section MainResult

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem expMap_contMDiffAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffAt 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) :=
  expMap_contMDiffAt_zero_of_match_at_zero (I := I) g p
    (hasChartFlowGeodesicMatchAtZero (I := I) g p)

end MainResult

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Smoothness/AtZero/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/Smoothness/AtZero/Derivative.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Metric Bundle Manifold Real
open scoped Topology NNReal Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Analysis.ODE.Flow
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

section ChartPhaseVFLinearization

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartChristoffel_scalarSummand_hasFDerivAt_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {x : E}
    (hx : x ∈ interior (extChartAt I α).target) :
    HasFDerivAt
      (fun z : E × E =>
        chartChristoffel (I := I) g α i j k z.1 *
          chartCoord (E := E) i z.2 *
          chartCoord (E := E) j z.2)
      (0 : E × E →L[ℝ] ℝ) (x, (0 : E)) := by
  classical
  have hbase : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
      (interior (extChartAt I α).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g α i j k
  have hbaseAt : ContDiffAt ℝ ∞ (chartChristoffel (I := I) g α i j k) x :=
    hbase.contDiffAt (isOpen_interior.mem_nhds hx)
  have hΓ_diffAt : DifferentiableAt ℝ
      (fun z : E × E => chartChristoffel (I := I) g α i j k z.1) (x, (0 : E)) := by
    have hcomp : ContDiffAt ℝ ∞
        ((chartChristoffel (I := I) g α i j k) ∘ (Prod.fst : E × E → E))
        ((x, (0 : E)) : E × E) := by
      have hfstAt : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) ((x, (0 : E)) : E × E) :=
        contDiff_fst.contDiffAt
      exact hbaseAt.comp _ hfstAt
    have hcomp' : ContDiffAt ℝ ∞
        (fun z : E × E => chartChristoffel (I := I) g α i j k z.1)
        ((x, (0 : E)) : E × E) := hcomp
    have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
    exact hcomp'.differentiableAt h0
  let Li : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i)
  let Lj : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j)
  have hci_z : HasFDerivAt (fun z : E × E => chartCoord (E := E) i z.2)
      (Li.comp (ContinuousLinearMap.snd ℝ E E)) ((x, (0 : E)) : E × E) :=
    (Li.hasFDerivAt).comp ((x, (0 : E)) : E × E)
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt)
  have hcj_z : HasFDerivAt (fun z : E × E => chartCoord (E := E) j z.2)
      (Lj.comp (ContinuousLinearMap.snd ℝ E E)) ((x, (0 : E)) : E × E) :=
    (Lj.hasFDerivAt).comp ((x, (0 : E)) : E × E)
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt)
  set fA := fun z : E × E => chartChristoffel (I := I) g α i j k z.1
  set fB := fun z : E × E => chartCoord (E := E) i z.2
  set fC := fun z : E × E => chartCoord (E := E) j z.2
  have hA_hfd : HasFDerivAt fA (fderiv ℝ fA (x, (0 : E))) (x, (0 : E)) :=
    hΓ_diffAt.hasFDerivAt
  have hB0 : fB (x, (0 : E)) = 0 := by
    change chartCoord (E := E) i (0 : E) = 0
    exact chartCoord_zero (E := E) i
  have hC0 : fC (x, (0 : E)) = 0 := by
    change chartCoord (E := E) j (0 : E) = 0
    exact chartCoord_zero (E := E) j
  have hAB := hA_hfd.mul hci_z
  have hABC := hAB.mul hcj_z
  have hAB0 : (fA * fB) (x, (0 : E)) = 0 := by
    change fA (x, (0 : E)) * fB (x, (0 : E)) = 0
    rw [hB0]; ring
  have hfn_eq :
      (fun z : E × E => chartChristoffel (I := I) g α i j k z.1 *
          chartCoord (E := E) i z.2 * chartCoord (E := E) j z.2) =
        (fun z : E × E => (fA * fB) z * fC z) := by
    funext z; change fA z * fB z * fC z = (fA z * fB z) * fC z; ring
  rw [hfn_eq]
  have := hABC
  rw [hAB0, hC0, zero_smul, zero_smul, zero_add] at this
  exact this

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartChristoffelContraction_hasFDerivAt_zero
    (g : SmoothRiemannianMetric I M) (α : M) {x : E}
    (hx : x ∈ interior (extChartAt I α).target) :
    HasFDerivAt
      (fun z : E × E => chartChristoffelContraction (I := I) g α z.2 z.2 z.1)
      (0 : E × E →L[ℝ] E) (x, (0 : E)) := by
  classical
  have hsum : HasFDerivAt
      (fun z : E × E =>
        ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g α i j k z.1 *
                chartCoord (E := E) i z.2 *
                chartCoord (E := E) j z.2) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
      (∑ _k : Fin (Module.finrank ℝ E), (0 : E × E →L[ℝ] E)) (x, (0 : E)) := by
    refine HasFDerivAt.fun_sum (fun k _ => ?_)
    have hscalar : HasFDerivAt
        (fun z : E × E => ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) g α i j k z.1 *
                  chartCoord (E := E) i z.2 *
                  chartCoord (E := E) j z.2)
        (∑ _i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E),
          (0 : E × E →L[ℝ] ℝ)) (x, (0 : E)) := by
      refine HasFDerivAt.fun_sum (fun i _ => ?_)
      refine HasFDerivAt.fun_sum (fun j _ => ?_)
      exact chartChristoffel_scalarSummand_hasFDerivAt_zero
        (I := I) (g := g) (α := α) i j k hx
    have hscalar_zero :
        (∑ _i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E),
          (0 : E × E →L[ℝ] ℝ)) = 0 := by simp
    rw [hscalar_zero] at hscalar
    set scalar : E × E → ℝ := fun z =>
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j k z.1 *
            chartCoord (E := E) i z.2 *
            chartCoord (E := E) j z.2
    have hscalar_x0 : scalar (x, (0 : E)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      have h2 : chartCoord (E := E) j (x, (0 : E)).2 = 0 := by
        change chartCoord (E := E) j (0 : E) = 0
        exact chartCoord_zero (E := E) j
      rw [h2]; ring
    let Lk : ℝ →L[ℝ] E :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
    have hLk : HasFDerivAt (fun s : ℝ => s • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k))
        Lk (scalar (x, (0 : E))) := by
      have h1 : HasFDerivAt (Lk : ℝ → E) Lk (scalar (x, (0 : E))) := Lk.hasFDerivAt
      exact h1
    have hcomp := hLk.comp ((x, (0 : E)) : E × E) hscalar
    have hcomp_eq :
        Lk.comp (0 : E × E →L[ℝ] ℝ) = (0 : E × E →L[ℝ] E) :=
      ContinuousLinearMap.comp_zero _
    have hfn_eq2 :
        (fun s : ℝ => s • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) ∘ scalar =
          (fun z : E × E => scalar z • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) := by
      funext z; rfl
    rw [hfn_eq2] at hcomp
    rw [hcomp_eq] at hcomp
    convert hcomp using 1
  have hsum0 : (∑ _k : Fin (Module.finrank ℝ E), (0 : E × E →L[ℝ] E)) = 0 := by simp
  rw [hsum0] at hsum
  have hfn_eq : (fun z : E × E => chartChristoffelContraction (I := I) g α z.2 z.2 z.1) =
      (fun z : E × E =>
        ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g α i j k z.1 *
                chartCoord (E := E) i z.2 *
                chartCoord (E := E) j z.2) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k) := by
    funext z
    rfl
  rw [hfn_eq]
  exact hsum

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPhaseVF_hasFDerivAt_zero_section
    (g : SmoothRiemannianMetric I M) (α : M) {x : E}
    (hx : x ∈ interior (extChartAt I α).target) :
    HasFDerivAt (chartPhaseVF (I := I) g α)
      ((ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E))
      ((x, (0 : E)) : E × E) := by
  classical
  have hfst : HasFDerivAt (fun z : E × E => z.2)
      (ContinuousLinearMap.snd ℝ E E) ((x, (0 : E)) : E × E) :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have hΓ := chartChristoffelContraction_hasFDerivAt_zero (I := I) g (α := α) hx
  have hsnd : HasFDerivAt
      (fun z : E × E => -chartChristoffelContraction (I := I) g α z.2 z.2 z.1)
      (-0 : E × E →L[ℝ] E) ((x, (0 : E)) : E × E) := hΓ.neg
  have h0_eq : (-0 : E × E →L[ℝ] E) = (0 : E × E →L[ℝ] E) := by simp
  rw [h0_eq] at hsnd
  have hcombined := hfst.prodMk hsnd
  exact hcombined

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPhaseVFCutoff_eventuallyEq_chartPhaseVF
    (g : SmoothRiemannianMetric I M) (α : M)
    {z₀ : E × E} (b : ContDiffBump z₀)
    {z : E × E} (hz : z ∈ Metric.ball z₀ b.rIn) :
    chartPhaseVFCutoff (I := I) g α z₀ b =ᶠ[𝓝 z] chartPhaseVF (I := I) g α := by
  have hpos : 0 < b.rIn - dist z z₀ := by
    have := Metric.mem_ball.mp hz; linarith
  refine Filter.eventuallyEq_of_mem
    (s := Metric.ball z (b.rIn - dist z z₀))
    (Metric.ball_mem_nhds z hpos) ?_
  intro w hw
  have hw_dist : dist w z < b.rIn - dist z z₀ := Metric.mem_ball.mp hw
  have hw_z₀ : dist w z₀ ≤ b.rIn := by
    have := dist_triangle w z z₀; linarith
  exact chartPhaseVFCutoff_eq_of_mem_closedBall (I := I) g α z₀ b
    (Metric.mem_closedBall.mpr hw_z₀)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPhaseVFCutoff_hasFDerivAt_zero_section
    (g : SmoothRiemannianMetric I M) (α : M) {x : E}
    (hx : x ∈ interior (extChartAt I α).target)
    {z₀ : E × E} (b : ContDiffBump z₀)
    (hz_in : ((x, (0 : E)) : E × E) ∈ Metric.ball z₀ b.rIn) :
    HasFDerivAt (chartPhaseVFCutoff (I := I) g α z₀ b)
      ((ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E))
      ((x, (0 : E)) : E × E) := by
  have heq := chartPhaseVFCutoff_eventuallyEq_chartPhaseVF
    (I := I) g α (z₀ := z₀) b (z := ((x, (0 : E)) : E × E)) hz_in
  have hVF := chartPhaseVF_hasFDerivAt_zero_section (I := I) g (α := α) hx
  exact hVF.congr_of_eventuallyEq heq

end ChartPhaseVFLinearization

section CombinedData

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_combined_chartFlow_data
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (Φ : (E × E) × ℝ → E × E)
      (b : ContDiffBump ((extChartAt I p p, (0 : E)) : E × E))
      (r : ℝ≥0) (ε ρ T T_match t' Mb : ℝ),
      0 < r ∧ 0 < ε ∧ 0 < ρ ∧ 0 < T ∧ 0 < T_match ∧ T_match < T ∧ T_match ≤ ε ∧
      0 < t' ∧ t' < T_match ∧ 0 ≤ Mb ∧ Mb * t' < 1 ∧
      Metric.closedBall ((extChartAt I p p, (0 : E)) : E × E) b.rOut ⊆
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ∧
      IsLocalFlow (chartPhaseVFTime (I := I) g p
          ((extChartAt I p p, (0 : E)) : E × E) b)
        (0 : ℝ) ((extChartAt I p p, (0 : E)) : E × E) r (-ε) ε Φ ∧
      ContDiffOn ℝ 1 Φ
        ((Metric.ball ((extChartAt I p p, (0 : E)) : E × E) ρ) ×ˢ Set.Ioo (-T) T) ∧
      (∀ s ∈ Set.Ioo (-T_match) T_match,
        Φ (((extChartAt I p p, (0 : E)) : E × E), s) =
          ((extChartAt I p p, (0 : E)) : E × E)) ∧
      (∀ τ : ℝ, ∀ z : E × E,
        ‖fderiv ℝ (chartPhaseVFTime (I := I) g p
          ((extChartAt I p p, (0 : E)) : E × E) b τ) z‖ ≤ Mb) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        Φ (((extChartAt I p p, v) : E × E), 0) = ((extChartAt I p p, v) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T_match) T_match,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T_match) T_match,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s) := by
  classical
  set x₀ : E := extChartAt I p p with hx₀_def
  have hx₀_source : p ∈ (extChartAt I p).source := mem_extChartAt_source (I := I) p
  have hx₀_target : x₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hx₀_interior : x₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hx₀_target
  obtain ⟨b, rN, εN, ρ_V4, T_V4, Φ, hr, hε, hρ_V4_pos, hT_V4_pos, hb_sub, hΦ_ILF,
    hΦ_cd_V4, hΦ_initial0⟩ :=
    Geodesic.exists_chartPhase_contDiffOn_isLocalFlow_combined
      (I := I) (g := g) (α := p) (x₀ := x₀) (v₀ := (0 : E)) hx₀_interior
  obtain ⟨ρ₁, T₁, hρ₁_pos, hT₁_pos, hρ₁_le_ρ_V4, hT₁_lt_T_V4, h_orbit_in⟩ :=
    exists_uniform_orbit_in_inner_ball
      (x₀ := x₀)
      (b := b) (ρ_V4 := ρ_V4) (T_V4 := T_V4) hρ_V4_pos hT_V4_pos
      (Φ := Φ) hΦ_cd_V4 hΦ_initial0
  obtain ⟨Mglob, hMglob_nn, hMglob_bd⟩ :=
    Geodesic.exists_bound_fderiv_chartPhaseVFCutoff (I := I) g p
      ((x₀, (0 : E)) : E × E) b hb_sub
  have hM_bd : ∀ τ : ℝ, ∀ z : E × E,
      ‖fderiv ℝ (chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b τ) z‖ ≤ Mglob :=
    fun _ z => hMglob_bd z
  have hconst_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      Φ (((x₀, (0 : E)) : E × E), s) = ((x₀, (0 : E)) : E × E) :=
    chartFlow_zero_section_eventually_const (I := I) (g := g) (p := p)
      (Φ := Φ) (b := b) (r := rN) (ε := εN) hΦ_ILF hb_sub hr hε
  rcases Filter.eventually_iff_exists_mem.mp hconst_ev with ⟨U, hU_nhds, hU⟩
  rcases _root_.mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hV_mem_zero⟩
  rcases (Metric.isOpen_iff.mp hV_open) (0 : ℝ) hV_mem_zero with
    ⟨δ_match, hδ_match_pos, hδ_sub⟩
  set ρ : ℝ := min ρ₁ ((rN : ℝ) / 2) with hρ_def
  have hρ_pos : 0 < ρ := by
    apply lt_min hρ₁_pos
    have : (0 : ℝ) < (rN : ℝ) := hr
    linarith
  have hρ_le_ρ₁ : ρ ≤ ρ₁ := min_le_left _ _
  have hρ_le_ρ_V4 : ρ ≤ ρ_V4 := le_trans hρ_le_ρ₁ hρ₁_le_ρ_V4
  have hρ_le_rN : ρ ≤ (rN : ℝ) := by
    have h1 : min ρ₁ ((rN : ℝ) / 2) ≤ (rN : ℝ) / 2 := min_le_right _ _
    have h2 : ((rN : ℝ) / 2) ≤ (rN : ℝ) := by
      have : (0 : ℝ) ≤ (rN : ℝ) := rN.coe_nonneg; linarith
    rw [hρ_def]; linarith
  set T_match : ℝ := min (min δ_match T₁) (εN / 2) with hT_match_def
  have hT_match_pos : 0 < T_match :=
    lt_min (lt_min hδ_match_pos hT₁_pos) (by linarith)
  have hT_match_le_δ : T_match ≤ δ_match := by
    have h1 : T_match ≤ min δ_match T₁ := min_le_left _ _
    have h2 : min δ_match T₁ ≤ δ_match := min_le_left _ _
    linarith
  have hT_match_le_T₁ : T_match ≤ T₁ := by
    have h1 : T_match ≤ min δ_match T₁ := min_le_left _ _
    have h2 : min δ_match T₁ ≤ T₁ := min_le_right _ _
    linarith
  have hT_match_le_ε_half : T_match ≤ εN / 2 := min_le_right _ _
  have hT_match_le_ε : T_match ≤ εN := by linarith
  have hT_match_lt_ε : T_match < εN := by linarith
  set T : ℝ := T_V4 with hT_def
  have hT_pos : 0 < T := hT_V4_pos
  have hT_match_lt_T : T_match < T := by
    have h1 : T_match ≤ T₁ := hT_match_le_T₁
    have h2 : T₁ < T_V4 := hT₁_lt_T_V4
    linarith
  set t' : ℝ := (min T_match (1 / (2 * (Mglob + 1)))) / 2 with ht'_def
  have hinner_pos : 0 < min T_match (1 / (2 * (Mglob + 1))) := by
    apply lt_min hT_match_pos
    apply div_pos one_pos
    positivity
  have ht'_pos : 0 < t' := by rw [ht'_def]; linarith
  have ht'_lt_T_match : t' < T_match := by
    have h1 : min T_match (1 / (2 * (Mglob + 1))) ≤ T_match := min_le_left _ _
    have h2 : (0 : ℝ) < min T_match (1 / (2 * (Mglob + 1))) := hinner_pos
    rw [ht'_def]; linarith
  have ht'_lt_inv : t' < 1 / (2 * (Mglob + 1)) := by
    have h1 : min T_match (1 / (2 * (Mglob + 1))) ≤ 1 / (2 * (Mglob + 1)) := min_le_right _ _
    have h2 : (0 : ℝ) < min T_match (1 / (2 * (Mglob + 1))) := hinner_pos
    rw [ht'_def]; linarith
  have hMt'_lt : Mglob * t' < 1 := by
    rcases eq_or_lt_of_le hMglob_nn with heq | hlt
    · rw [← heq, zero_mul]; norm_num
    · have h1 : Mglob * t' < Mglob * (1 / (2 * (Mglob + 1))) :=
        mul_lt_mul_of_pos_left ht'_lt_inv hlt
      have h2 : Mglob * (1 / (2 * (Mglob + 1))) = Mglob / (2 * (Mglob + 1)) := by
        field_simp
      have hbd : Mglob / (2 * (Mglob + 1)) < 1 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (Mglob + 1))]
        linarith
      linarith
  have hΦ_const_zero : ∀ s ∈ Set.Ioo (-T_match) T_match,
      Φ (((x₀, (0 : E)) : E × E), s) = ((x₀, (0 : E)) : E × E) := by
    intro s hs
    have hs_in_V : s ∈ V := by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      refine ⟨?_, ?_⟩
      · linarith [hs.1]
      · linarith [hs.2]
    exact hU _ (hVU hs_in_V)
  have hΦ_initial_v : ∀ v ∈ Metric.ball (0 : E) ρ,
      Φ (((x₀, v) : E × E), 0) = ((x₀, v) : E × E) := by
    intro v hv
    have hv_in_cb : ((x₀, v) : E × E) ∈
        Metric.closedBall ((x₀, (0 : E)) : E × E) (rN : ℝ) := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      simp only [dist_self, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hv
      have : ‖v‖ ≤ (rN : ℝ) := le_of_lt (lt_of_lt_of_le hv hρ_le_rN)
      exact max_le rN.coe_nonneg this
    exact hΦ_ILF.apply_initial ((x₀, v) : E × E) hv_in_cb
  have h_inner_v : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T_match) T_match,
      Φ (((x₀, v) : E × E), s) ∈ Metric.ball ((x₀, (0 : E)) : E × E) b.rIn := by
    intro v hv s hs
    have hv_ρ₁ : v ∈ Metric.ball (0 : E) ρ₁ := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      exact lt_of_lt_of_le hv hρ_le_ρ₁
    have hs_T₁ : s ∈ Set.Icc (-T₁) T₁ := by
      refine ⟨?_, ?_⟩
      · linarith [hs.1]
      · linarith [hs.2]
    exact h_orbit_in v hv_ρ₁ s hs_T₁
  have hΦ_target_v : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T_match) T_match,
      Φ (((x₀, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    intro v hv s hs
    have h_inball := h_inner_v v hv s hs
    have h_inclosed : Φ (((x₀, v) : E × E), s) ∈
        Metric.closedBall ((x₀, (0 : E)) : E × E) b.rIn :=
      Metric.ball_subset_closedBall h_inball
    have h_inOuter : Φ (((x₀, v) : E × E), s) ∈
        Metric.closedBall ((x₀, (0 : E)) : E × E) b.rOut :=
      Metric.closedBall_subset_closedBall (le_of_lt b.rIn_lt_rOut) h_inclosed
    exact hb_sub h_inOuter
  have hT_match_lt_εN : T_match < εN := hT_match_lt_ε
  have hΦ_phase_v : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T_match) T_match,
      HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
        (chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s))) s :=
    orbit_hasDerivAt_chartPhaseVF_uniform
      (I := I) (g := g) (p := p) (x₀ := x₀)
      (b := b) (r := rN) (ε := εN)
      (Φ := Φ) hΦ_ILF
      (ρ := ρ) (T := T_match) hT_match_lt_εN hρ_le_rN
      (fun v hv s hs => h_inner_v v hv s hs)
  refine ⟨Φ, b, rN, εN, ρ, T, T_match, t', Mglob, hr, hε, hρ_pos, hT_pos, hT_match_pos,
    hT_match_lt_T, hT_match_le_ε, ht'_pos, ht'_lt_T_match, hMglob_nn, hMt'_lt,
    hb_sub, hΦ_ILF, ?_, hΦ_const_zero, hM_bd, hΦ_initial_v, hΦ_target_v, hΦ_phase_v⟩
  · apply hΦ_cd_V4.mono
    intro w hw
    refine ⟨?_, ?_⟩
    · exact (Metric.ball_subset_ball hρ_le_ρ_V4) hw.1
    · exact hw.2

end CombinedData

section Headline

variable [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem mfderiv_expMap_at_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    mfderiv 𝓘(ℝ, E) I
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) =
      ContinuousLinearMap.id ℝ E := by
  classical
  obtain ⟨Φ, b, r, ε, ρ, T, T_match, t', Mb, hr, hε, hρ_pos, hT_pos, hT_match_pos,
    hT_match_lt_T, hT_match_le_ε, ht'_pos, ht'_lt_T_match, hMb_nn, hMt'_lt,
    hb_sub, hΦ_ILF, _hΦ_cd, hΦ_const_zero, hM_bd, hΦ_initial_v, hΦ_target_v,
    hΦ_phase_v⟩ :=
    exists_combined_chartFlow_data (I := I) g p
  let x₀ : E := extChartAt I p p
  have hx₀_def : x₀ = extChartAt I p p := rfl
  have hx₀_source : p ∈ (extChartAt I p).source := mem_extChartAt_source (I := I) p
  have hx₀_target : x₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hx₀_interior : x₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hx₀_target
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ht'_lt_ε : t' < ε := lt_of_lt_of_le ht'_lt_T_match hT_match_le_ε
  have ht'_in_Icc_t' : t' ∈ Set.Icc (0 - t') (0 + t') := by
    refine ⟨?_, ?_⟩ <;> linarith
  have hsub_Icc : Set.Icc (0 - t') (0 + t') ⊆ Set.Icc (-ε) ε := by
    intro s hs
    refine ⟨?_, ?_⟩ <;> [linarith [hs.1]; linarith [hs.2]]
  have hf_C1 : ContDiffOn ℝ 1 (uncurry (chartPhaseVFTime (I := I) g p
      ((extChartAt I p p, (0 : E)) : E × E) b)) (Set.univ : Set (ℝ × (E × E))) :=
    Geodesic.chartPhaseVFTime_uncurry_contDiffOn_univ_one (I := I) g p
      ((extChartAt I p p, (0 : E)) : E × E) b hb_sub
  have hA_bd : ∀ τ ∈ Set.Icc (0 - t') (0 + t'),
      ‖fderiv ℝ (chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b τ)
        (Φ ⟨((x₀, (0 : E)) : E × E), τ⟩)‖ ≤ Mb :=
    fun τ _ => hM_bd τ _
  have hΦ_fderiv := hasFDerivAt_flow_at_initial_of_isLocalFlow
    (f := chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b)
    (t₀ := 0) (x₀ := ((x₀, (0 : E)) : E × E)) (r := r) (tmin := -ε) (tmax := ε)
    (Φ := Φ) hΦ_ILF hf_C1 ht'_pos hMb_nn hMt'_lt hsub_Icc hA_bd hr (t := t')
    ht'_in_Icc_t'
  set hA_cont :=
    (hΦ_ILF.continuousOn_fderiv_along_orbit hf_C1 ((x₀, (0 : E)) : E × E)
      (Metric.mem_closedBall_self (le_of_lt hr'))).mono hsub_Icc with hA_cont_def
  set Lmap : E × E →L[ℝ] E × E :=
    variationalLinearMapAt
      (f := chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b)
      (α := fun s => Φ ⟨((x₀, (0 : E)) : E × E), s⟩) (t₀ := 0)
      ht'_pos hMb_nn hMt'_lt hA_cont hA_bd ht'_in_Icc_t'
    with hLmap_def
  have hLmap_apply : ∀ δx δw : E,
      Lmap ((δx, δw) : E × E) = ((δx + t' • δw, δw) : E × E) := by
    intro δx δw
    have hΦ_orbit_const_t' : ∀ s ∈ Set.Icc (0 - t') (0 + t'),
        Φ (((x₀, (0 : E)) : E × E), s) = ((x₀, (0 : E)) : E × E) := by
      intro s hs
      have hs_in_match : s ∈ Set.Ioo (-T_match) T_match := by
        refine ⟨?_, ?_⟩
        · linarith [hs.1]
        · linarith [hs.2]
      exact hΦ_const_zero s hs_in_match
    have hz0_in : ((x₀, (0 : E)) : E × E) ∈
        Metric.ball ((x₀, (0 : E)) : E × E) b.rIn :=
      Metric.mem_ball_self b.rIn_pos
    have hy_isVarSolution : IsVariationalSolutionOn
        (chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b)
        (fun s => Φ ⟨((x₀, (0 : E)) : E × E), s⟩) ((δx, δw) : E × E) 0
        (fun s : ℝ => ((δx + s • δw, δw) : E × E))
        (Set.Icc (0 - t') (0 + t')) := by
      refine ⟨?_, ?_⟩
      · change ((δx + (0 : ℝ) • δw, δw) : E × E) = ((δx, δw) : E × E)
        simp
      · intro t ht
        have hα_t : Φ ⟨((x₀, (0 : E)) : E × E), t⟩ = ((x₀, (0 : E)) : E × E) :=
          hΦ_orbit_const_t' t ht
        have hfderiv_eq :
            fderiv ℝ (chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b t)
              (Φ ⟨((x₀, (0 : E)) : E × E), t⟩) =
            (ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E) := by
          rw [hα_t]
          have hfd : HasFDerivAt
              (chartPhaseVFCutoff (I := I) g p ((x₀, (0 : E)) : E × E) b)
              ((ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E))
              ((x₀, (0 : E)) : E × E) :=
            chartPhaseVFCutoff_hasFDerivAt_zero_section (I := I) g
              (α := p) hx₀_interior (z₀ := ((x₀, (0 : E)) : E × E)) b hz0_in
          exact hfd.fderiv
        have hy_deriv : HasDerivAt (fun s : ℝ => ((δx + s • δw, δw) : E × E))
            ((δw, (0 : E)) : E × E) t := by
          have hx_part : HasDerivAt (fun s : ℝ => δx + s • δw) δw t := by
            have h1 : HasDerivAt (fun s : ℝ => s • δw) δw t := by
              have := (hasDerivAt_id (𝕜 := ℝ) t).smul_const δw
              simpa using this
            have h2 : HasDerivAt (fun s : ℝ => δx + s • δw) (0 + δw) t :=
              (hasDerivAt_const t δx).add h1
            simpa using h2
          have hw_part : HasDerivAt (fun _ : ℝ => δw) (0 : E) t :=
            hasDerivAt_const t δw
          exact hx_part.prodMk hw_part
        have happly : (ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E)
            (((δx + t • δw, δw) : E × E)) = ((δw, (0 : E)) : E × E) := by
          ext
          · rfl
          · rfl
        rw [hfderiv_eq, happly]
        exact hy_deriv.hasDerivWithinAt
    have hvSolution_isSolution := variationalSolutionFun_isSolution
      ht'_pos hMb_nn hMt'_lt hA_cont hA_bd ((δx, δw) : E × E)
    have huniq := IsVariationalSolutionOn.unique_Icc ht'_pos hA_cont
      hvSolution_isSolution hy_isVarSolution
    have hvSolution_at_t' := huniq ht'_in_Icc_t'
    have hLmap_eq :
        Lmap ((δx, δw) : E × E) =
          variationalSolutionFun
            (f := chartPhaseVFTime (I := I) g p ((x₀, (0 : E)) : E × E) b)
            (α := fun s => Φ ⟨((x₀, (0 : E)) : E × E), s⟩) (t₀ := 0)
            ht'_pos hMb_nn hMt'_lt hA_cont hA_bd
            ((δx, δw) : E × E) t' := rfl
    rw [hLmap_eq, hvSolution_at_t']
  set Linl : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E with hLinl_def
  have hLinl_apply : ∀ w : E, Linl w = ((0 : E), w) := fun _ => rfl
  have hincl : HasFDerivAt (fun v : E => ((x₀, v) : E × E)) Linl (0 : E) := by
    have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) (0 : E) :=
      hasFDerivAt_const _ _
    have h2 : HasFDerivAt (fun v : E => v) (ContinuousLinearMap.id ℝ E) (0 : E) :=
      hasFDerivAt_id _
    exact h1.prodMk h2
  have hΦv : HasFDerivAt (fun v : E => Φ (((x₀, v) : E × E), t'))
      (Lmap.comp Linl) (0 : E) := by
    have h := hΦ_fderiv.comp (0 : E) hincl
    change HasFDerivAt (fun v : E => Φ (((x₀, v) : E × E), t'))
      (Lmap.comp Linl) (0 : E) at h
    exact h
  have hΦv_fst : HasFDerivAt (fun v : E => (Φ (((x₀, v) : E × E), t')).1)
      ((ContinuousLinearMap.fst ℝ E E).comp (Lmap.comp Linl)) (0 : E) := by
    have hfst_clm : HasFDerivAt (Prod.fst : E × E → E)
        (ContinuousLinearMap.fst ℝ E E) (Φ (((x₀, (0 : E)) : E × E), t')) :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    have h := hfst_clm.comp (0 : E) hΦv
    change HasFDerivAt (fun v : E => (Φ (((x₀, v) : E × E), t')).1)
      ((ContinuousLinearMap.fst ℝ E E).comp (Lmap.comp Linl)) (0 : E) at h
    exact h
  have hcomp_eq :
      (ContinuousLinearMap.fst ℝ E E).comp (Lmap.comp Linl) =
        t' • ContinuousLinearMap.id ℝ E := by
    ext δ
    change (Lmap (((0 : E), δ) : E × E)).1 = t' • δ
    have hL_apply := hLmap_apply (0 : E) δ
    rw [hL_apply]
    change ((0 : E) + t' • δ : E) = t' • δ
    rw [zero_add]
  rw [hcomp_eq] at hΦv_fst
  have hΦv_fst_mfd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun v : E => (Φ (((x₀, v) : E × E), t')).1)
      (0 : E) (t' • ContinuousLinearMap.id ℝ E) :=
    hΦv_fst.hasMFDerivAt
  have hMrange : (Set.range I) = (Set.univ : Set E) :=
    ModelWithCorners.Boundaryless.range_eq_univ
  have hmf_symm_within : mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (Set.range I)
      ((extChartAt I p) p) = ContinuousLinearMap.id ℝ E :=
    mfderivWithin_range_extChartAt_symm
  have hsymm_mdiffWithin : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I p).symm
      (Set.range I) ((extChartAt I p) p) :=
    mdifferentiableWithinAt_extChartAt_symm hx₀_target
  have hsymm_mdiffAt : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm
      ((extChartAt I p) p) := by
    have hnhds : (Set.range I) ∈ 𝓝 ((extChartAt I p) p) := by
      rw [hMrange]; exact Filter.univ_mem
    exact hsymm_mdiffWithin.mdifferentiableAt hnhds
  have hmf_symm : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm x₀ =
      ContinuousLinearMap.id ℝ E := by
    have heq : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm ((extChartAt I p) p) =
        ContinuousLinearMap.id ℝ E := by
      rw [← mfderivWithin_univ, ← hMrange]
      exact hmf_symm_within
    exact heq
  have hsymm_hasMFD :
      HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I p).symm ((extChartAt I p) p)
        (ContinuousLinearMap.id ℝ E) := by
    have h1 := hsymm_mdiffAt.hasMFDerivAt
    rw [show ((extChartAt I p) p) = x₀ from rfl, hmf_symm] at h1
    exact h1
  have hΦv_fst_at_zero : (fun v : E => (Φ (((x₀, v) : E × E), t')).1) 0 = x₀ := by
    have h_t'_match : t' ∈ Set.Ioo (-T_match) T_match := ⟨by linarith, ht'_lt_T_match⟩
    have hΦ_zero : Φ (((x₀, (0 : E)) : E × E), t') = ((x₀, (0 : E)) : E × E) :=
      hΦ_const_zero t' h_t'_match
    change (Φ (((x₀, (0 : E)) : E × E), t')).1 = x₀
    rw [hΦ_zero]
  have hsymm_at_fnv0 : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I p).symm
      ((fun v : E => (Φ (((x₀, v) : E × E), t')).1) 0)
      (ContinuousLinearMap.id ℝ E) := by
    rw [hΦv_fst_at_zero]
    exact hsymm_hasMFD
  have hcomp_mfd : HasMFDerivAt 𝓘(ℝ, E) I
      ((extChartAt I p).symm ∘ fun v : E => (Φ (((x₀, v) : E × E), t')).1)
      (0 : E)
      ((ContinuousLinearMap.id ℝ E).comp (t' • ContinuousLinearMap.id ℝ E)) :=
    hsymm_at_fnv0.comp (0 : E) hΦv_fst_mfd
  have hLcomp_eq : (ContinuousLinearMap.id ℝ E).comp (t' • ContinuousLinearMap.id ℝ E) =
      t' • ContinuousLinearMap.id ℝ E := by
    ext δ; simp
  have hcomp_mfd2 : HasMFDerivAt 𝓘(ℝ, E) I
      ((extChartAt I p).symm ∘ fun v : E => (Φ (((x₀, v) : E × E), t')).1)
      (0 : E) (t' • ContinuousLinearMap.id ℝ E) :=
    hLcomp_eq ▸ hcomp_mfd
  have hcand_eq :
      ((extChartAt I p).symm ∘ fun v : E => (Φ (((x₀, v) : E × E), t')).1) =
        chartFlowSlice (I := I) Φ p t' := by
    funext v; rfl
  rw [hcand_eq] at hcomp_mfd2
  have hT_match_lt_T : T_match < T := hT_match_lt_T
  have hΦ_target_v_T_match : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T_match) T_match,
      Φ (((x₀, v) : E × E), s) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := hΦ_target_v
  have hΦ_phase_v_T_match : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T_match) T_match,
      HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
        (chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s))) s := hΦ_phase_v
  have hexp_eq : ∀ v ∈ Metric.ball (0 : E) ρ,
      expMap (I := I) g p (show TangentSpace I p from t' • v) =
        chartFlowSlice (I := I) Φ p t' v := by
    intro v hv
    have hΦ_initial_v_at : Φ (((x₀, v) : E × E), 0) = ((x₀, v) : E × E) := hΦ_initial_v v hv
    have hΦ_target_for_v : ∀ s ∈ Set.Icc (-T_match) T_match,
        Φ (((x₀, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) :=
      hΦ_target_v_T_match v hv
    have hΦ_phase_for_v : ∀ s ∈ Set.Ioo (-T_match) T_match,
        HasDerivAt (fun s' : ℝ => Φ (((x₀, v) : E × E), s'))
          (chartPhaseVF (I := I) g p (Φ (((x₀, v) : E × E), s))) s :=
      hΦ_phase_v_T_match v hv
    have hproj := chartFlowOrbitLiftRescaled_proj_at_one
      (I := I) (g := g) (p := p) (v := v)
      (T := T_match) (t' := t') ht'_pos ht'_lt_T_match
      (Φ := Φ) hΦ_initial_v_at hΦ_target_for_v hΦ_phase_for_v
    have hΦ_target_t'1 : Φ (((x₀, v) : E × E), t' * 1) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
      have hmul_one : t' * 1 = t' := mul_one t'
      rw [hmul_one]
      exact hΦ_target_for_v t' (Set.Ioo_subset_Icc_self
        ⟨by linarith, ht'_lt_T_match⟩)
    have hproj_def :=
      chartFlowOrbitLiftRescaled_proj (I := I) (p := p) (v := v) (t' := t')
        (Φ := Φ) (s := 1) hΦ_target_t'1
    have hproj_def' :
        (chartFlowOrbitLiftRescaled (I := I) Φ p t' v 1).proj =
          (extChartAt I p).symm (Φ (((x₀, v) : E × E), t')).1 := by
      rw [hproj_def, mul_one]
    rw [← hproj, hproj_def']
    rfl
  have hev_eq : (fun v : E => expMap (I := I) g p (show TangentSpace I p from t' • v)) =ᶠ[𝓝 (0 : E)]
      chartFlowSlice (I := I) Φ p t' := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : E) hρ_pos) ?_
    intro v hv
    exact hexp_eq v hv
  have hexp_scaled_mfd : HasMFDerivAt 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from t' • v))
      (0 : E) (t' • ContinuousLinearMap.id ℝ E) :=
    hcomp_mfd2.congr_of_eventuallyEq hev_eq
  have hexpMap_contMDiffAt :=
    expMap_contMDiffAt_zero (I := I) g p
  have hexpMap_mdiffAt : MDifferentiableAt 𝓘(ℝ, E) I
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) :=
    hexpMap_contMDiffAt.mdifferentiableAt one_ne_zero
  set Lexp : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) I
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) (0 : E)
    with hLexp_def
  have hsmul_hfd : HasFDerivAt (fun v : E => t' • v) (t' • ContinuousLinearMap.id ℝ E)
      (0 : E) := by
    have hid : HasFDerivAt (fun v : E => v) (ContinuousLinearMap.id ℝ E) (0 : E) :=
      hasFDerivAt_id _
    have := hid.const_smul t'
    exact this
  have hsmul_mfd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => t' • v) (0 : E)
      (t' • ContinuousLinearMap.id ℝ E) := hsmul_hfd.hasMFDerivAt
  have hexp_mfd_zero : HasMFDerivAt 𝓘(ℝ, E) I
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      ((fun v : E => t' • v) 0) Lexp := by
    have hpoint : (fun v : E => t' • v) 0 = (0 : E) := by simp
    rw [hpoint]
    exact hexpMap_mdiffAt.hasMFDerivAt
  have hcomp_chain : HasMFDerivAt 𝓘(ℝ, E) I
      ((fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) ∘
        (fun v : E => t' • v))
      (0 : E) (Lexp.comp (t' • ContinuousLinearMap.id ℝ E)) :=
    hexp_mfd_zero.comp (0 : E) hsmul_mfd
  have hcomp_eq2 :
      ((fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) ∘
        (fun v : E => t' • v)) =
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from t' • v)) := by
    funext v; rfl
  rw [hcomp_eq2] at hcomp_chain
  have hLexp_eq : Lexp.comp (t' • ContinuousLinearMap.id ℝ E) =
      t' • ContinuousLinearMap.id ℝ E := by
    have h1 : mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from t' • v))
        (0 : E) = Lexp.comp (t' • ContinuousLinearMap.id ℝ E) :=
      hcomp_chain.mfderiv
    have h2 : mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from t' • v))
        (0 : E) = t' • ContinuousLinearMap.id ℝ E :=
      hexp_scaled_mfd.mfderiv
    rw [← h1, h2]
  have ht'_ne : (t' : ℝ) ≠ 0 := ne_of_gt ht'_pos
  have hsmul_factor : Lexp.comp (t' • ContinuousLinearMap.id ℝ E) =
      t' • Lexp := by
    ext δ
    change Lexp ((t' • ContinuousLinearMap.id ℝ E) δ) = (t' • Lexp) δ
    change Lexp (t' • δ) = t' • Lexp δ
    rw [Lexp.map_smul]
  rw [hsmul_factor] at hLexp_eq
  have hLexp_id : Lexp = ContinuousLinearMap.id ℝ E :=
    (smul_right_injective (E →L[ℝ] E) ht'_ne) hLexp_eq
  rw [hLexp_def] at hLexp_id
  exact hLexp_id

end Headline

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Smoothness/AtZero/Derivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/LocalDiffeomorphism.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

section LocalDiffeomorph

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

private def chartedExpAt (g : SmoothRiemannianMetric I M) (p : M) : E → E :=
  fun v => (extChartAt I p) (expMap (I := I) g p (show TangentSpace I p from v))

private lemma chartedExpAt_contMDiffAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartedExpAt (I := I) g p) (0 : E) := by
  classical
  have hexp : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) :=
    expMap_contMDiffAt_zero (I := I) g p
  have hext : ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I p)
      (expMap (I := I) g p (show TangentSpace I p from (0 : E))) := by
    have hpt : expMap (I := I) g p (show TangentSpace I p from (0 : E)) = p :=
      expMap_zero (I := I) g p
    rw [hpt]
    exact contMDiffAt_extChartAt (I := I) (x := p) (n := 1)
  exact hext.comp (0 : E) hexp

private lemma chartedExpAt_contDiffAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ 1 (chartedExpAt (I := I) g p) (0 : E) :=
  (chartedExpAt_contMDiffAt_zero (I := I) g p).contDiffAt

private lemma chartedExpAt_hasFDerivAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    HasFDerivAt (chartedExpAt (I := I) g p) (ContinuousLinearMap.id ℝ E) (0 : E) := by
  classical
  have hexp_mfd : HasMFDerivAt 𝓘(ℝ, E) I
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) (ContinuousLinearMap.id ℝ E) := by
    have hm := ((expMap_contMDiffAt_zero (I := I) g p).mdifferentiableAt
      one_ne_zero).hasMFDerivAt
    rw [mfderiv_expMap_at_zero (I := I) g p] at hm
    exact hm
  have hext_hasMFD : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I p) p
      (ContinuousLinearMap.id ℝ E) := by
    have hm := ((contMDiffAt_extChartAt (I := I) (x := p) (n := 1)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt
    rw [mfderiv_extChartAt_self (I := I) (x := p)] at hm
    exact hm
  have hpt : (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) 0 = p := by
    change expMap (I := I) g p (show TangentSpace I p from (0 : E)) = p
    exact expMap_zero (I := I) g p
  have hext_at_pt :
      HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I p)
        ((fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) 0)
        (ContinuousLinearMap.id ℝ E) := by rw [hpt]; exact hext_hasMFD
  have hcomp_mfd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      ((extChartAt I p) ∘
        (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)))
      (0 : E) ((ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E)) :=
    hext_at_pt.comp (0 : E) hexp_mfd
  have hid : (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply]
  have hf := hasMFDerivAt_iff_hasFDerivAt.mp hcomp_mfd
  change HasFDerivAt
    ((extChartAt I p) ∘
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)))
    (ContinuousLinearMap.id ℝ E) (0 : E)
  exact hf.congr_fderiv hid

private lemma chartedExpAt_hasFDerivAt_refl
    (g : SmoothRiemannianMetric I M) (p : M) :
    HasFDerivAt (chartedExpAt (I := I) g p)
      ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)) (0 : E) := by
  have h := chartedExpAt_hasFDerivAt_zero (I := I) g p
  have hcoe : (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    ext v; simp
  rw [hcoe]; exact h

private def chartedExpAtIFTHomeomorph
    (g : SmoothRiemannianMetric I M) (p : M) : OpenPartialHomeomorph E E :=
  ContDiffAt.toOpenPartialHomeomorph (𝕂 := ℝ)
    (f := chartedExpAt (I := I) g p)
    (f' := ContinuousLinearEquiv.refl ℝ E)
    (chartedExpAt_contDiffAt_zero (I := I) g p)
    (chartedExpAt_hasFDerivAt_refl (I := I) g p)
    one_ne_zero

private lemma zero_mem_chartedExpAtIFTHomeomorph_source
    (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (chartedExpAtIFTHomeomorph (I := I) g p).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source
    (chartedExpAt_contDiffAt_zero (I := I) g p) _ one_ne_zero

private lemma chartedExpAt_zero_mem_IFT_target
    (g : SmoothRiemannianMetric I M) (p : M) :
    chartedExpAt (I := I) g p (0 : E) ∈
      (chartedExpAtIFTHomeomorph (I := I) g p).target :=
  ContDiffAt.image_mem_toOpenPartialHomeomorph_target
    (chartedExpAt_contDiffAt_zero (I := I) g p) _ one_ne_zero

private lemma chartedExpAtIFTHomeomorph_symm_eq_localInverse
    (g : SmoothRiemannianMetric I M) (p : M) :
    (chartedExpAtIFTHomeomorph (I := I) g p).symm =
      (chartedExpAt_contDiffAt_zero (I := I) g p).localInverse
        (chartedExpAt_hasFDerivAt_refl (I := I) g p) one_ne_zero := rfl

private lemma chartedExpAtIFTHomeomorph_symm_contDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm
      (chartedExpAt (I := I) g p (0 : E)) := by
  classical
  have hinv := (chartedExpAt_contDiffAt_zero (I := I) g p).to_localInverse
    (chartedExpAt_hasFDerivAt_refl (I := I) g p) one_ne_zero
  rw [chartedExpAtIFTHomeomorph_symm_eq_localInverse]
  exact hinv

private theorem exists_nice_open_nhds
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (U : Set E) (W : Set E),
      IsOpen U ∧ (0 : E) ∈ U ∧
      U ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).source ∧
      ContMDiffOn 𝓘(ℝ, E) I 1
        (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) U ∧
      (∀ v ∈ U,
        (expMap (I := I) g p (show TangentSpace I p from v) : M)
          ∈ (extChartAt I p).source) ∧
      IsOpen W ∧
      W ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).target ∧
      ContDiffOn ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm W ∧
      chartedExpAt (I := I) g p '' U ⊆ W := by
  classical
  have hsymm_at := chartedExpAtIFTHomeomorph_symm_contDiffAt (I := I) g p
  obtain ⟨u_W, hu_W_nhd, hu_W_on⟩ : ∃ u ∈ 𝓝 (chartedExpAt (I := I) g p (0 : E)),
      ContDiffOn ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm u :=
    hsymm_at.contDiffOn (le_refl _) (by decide)
  rcases _root_.mem_nhds_iff.mp hu_W_nhd with ⟨u_W_open, hu_W_sub, hu_W_isOpen, hu_W_mem⟩
  set W : Set E := u_W_open ∩ (chartedExpAtIFTHomeomorph (I := I) g p).target with hW_def
  have hW_open : IsOpen W :=
    hu_W_isOpen.inter (chartedExpAtIFTHomeomorph (I := I) g p).open_target
  have hW0 : chartedExpAt (I := I) g p (0 : E) ∈ W :=
    ⟨hu_W_mem, chartedExpAt_zero_mem_IFT_target (I := I) g p⟩
  have hW_sub_target : W ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).target := fun _ h => h.2
  have hW_smooth : ContDiffOn ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm W :=
    hu_W_on.mono (fun w hw => hu_W_sub hw.1)
  have hexp : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) :=
    expMap_contMDiffAt_zero (I := I) g p
  have : IsManifold I 1 M := by
    have : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (by decide : (1 : ℕ∞) ≤ ⊤)
    exact IsManifold.of_le this
  have hone_ne_top : (1 : WithTop ℕ∞) ≠ ∞ := by decide
  obtain ⟨u_smooth, hu_smooth_nhd, hu_smooth_on⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds hone_ne_top).mp hexp
  rcases _root_.mem_nhds_iff.mp hu_smooth_nhd with
    ⟨u_open, hu_open_sub, hu_open_isOpen, hu_open_mem⟩
  have hIFT_source_isOpen : IsOpen (chartedExpAtIFTHomeomorph (I := I) g p).source :=
    (chartedExpAtIFTHomeomorph (I := I) g p).open_source
  have h0_IFT : (0 : E) ∈ (chartedExpAtIFTHomeomorph (I := I) g p).source :=
    zero_mem_chartedExpAtIFTHomeomorph_source (I := I) g p
  have hcont_on_uopen : ContinuousOn
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) u_open :=
    ContMDiffOn.continuousOn (hu_smooth_on.mono hu_open_sub)
  have h_extSource_open : IsOpen ((extChartAt I p).source) :=
    isOpen_extChartAt_source (I := I) (x := p)
  have h0_in_extSource : (expMap (I := I) g p (show TangentSpace I p from (0 : E)) : M)
      ∈ (extChartAt I p).source := by
    have hpt : expMap (I := I) g p (show TangentSpace I p from (0 : E)) = p :=
      expMap_zero (I := I) g p
    rw [hpt]
    exact mem_extChartAt_source (I := I) p
  obtain ⟨w_open, hw_open_isOpen, hw_open_eq⟩ :=
    continuousOn_iff'.mp hcont_on_uopen (extChartAt I p).source h_extSource_open
  have hcont_chartedExp : ContinuousOn (chartedExpAt (I := I) g p)
      (chartedExpAtIFTHomeomorph (I := I) g p).source := by
    have := (chartedExpAtIFTHomeomorph (I := I) g p).continuousOn_toFun
    exact this
  obtain ⟨w_chart, hw_chart_isOpen, hw_chart_eq⟩ :=
    continuousOn_iff'.mp hcont_chartedExp W hW_open
  set U : Set E := (chartedExpAtIFTHomeomorph (I := I) g p).source ∩ u_open ∩ w_open ∩ w_chart
    with hU_def
  have hU_isOpen : IsOpen U :=
    ((hIFT_source_isOpen.inter hu_open_isOpen).inter hw_open_isOpen).inter hw_chart_isOpen
  have h0_w_open : (0 : E) ∈ w_open := by
    have h0_preim : (0 : E) ∈
        ((fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
          ⁻¹' (extChartAt I p).source) ∩ u_open := ⟨h0_in_extSource, hu_open_mem⟩
    rw [hw_open_eq] at h0_preim
    exact h0_preim.1
  have h0_w_chart : (0 : E) ∈ w_chart := by
    have h0_preim : (0 : E) ∈
        (chartedExpAt (I := I) g p) ⁻¹' W ∩
          (chartedExpAtIFTHomeomorph (I := I) g p).source := ⟨hW0, h0_IFT⟩
    rw [hw_chart_eq] at h0_preim
    exact h0_preim.1
  have h0U : (0 : E) ∈ U := ⟨⟨⟨h0_IFT, hu_open_mem⟩, h0_w_open⟩, h0_w_chart⟩
  have hU_sub_IFT : U ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).source :=
    fun _ h => h.1.1.1
  have hU_smooth : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) U := by
    apply hu_smooth_on.mono
    intro v hv
    exact hu_open_sub hv.1.1.2
  have hU_extSource : ∀ v ∈ U,
      (expMap (I := I) g p (show TangentSpace I p from v) : M)
        ∈ (extChartAt I p).source := by
    intro v hv
    have hv_wu : v ∈ w_open ∩ u_open := ⟨hv.1.2, hv.1.1.2⟩
    have hv_inv : v ∈
        ((fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
          ⁻¹' (extChartAt I p).source) ∩ u_open := by
      rw [hw_open_eq]; exact hv_wu
    exact hv_inv.1
  have hU_chartedExp_W : chartedExpAt (I := I) g p '' U ⊆ W := by
    rintro y ⟨v, hv, rfl⟩
    have hv_wIFT : v ∈ w_chart ∩ (chartedExpAtIFTHomeomorph (I := I) g p).source :=
      ⟨hv.2, hU_sub_IFT hv⟩
    have hv_inv : v ∈ (chartedExpAt (I := I) g p) ⁻¹' W ∩
        (chartedExpAtIFTHomeomorph (I := I) g p).source := by
      rw [hw_chart_eq]; exact hv_wIFT
    exact hv_inv.1
  exact ⟨U, W, hU_isOpen, h0U, hU_sub_IFT, hU_smooth, hU_extSource, hW_open, hW_sub_target,
    hW_smooth, hU_chartedExp_W⟩

private def expLocalDiffeoSource (g : SmoothRiemannianMetric I M) (p : M) : Set E :=
  (Classical.choose (exists_nice_open_nhds (I := I) g p))

private def niceSymmDomain (g : SmoothRiemannianMetric I M) (p : M) : Set E :=
  Classical.choose
    (Classical.choose_spec (exists_nice_open_nhds (I := I) g p))

private lemma niceSource_spec (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (expLocalDiffeoSource (I := I) g p) ∧
    (0 : E) ∈ expLocalDiffeoSource (I := I) g p ∧
    expLocalDiffeoSource (I := I) g p ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).source ∧
    ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (expLocalDiffeoSource (I := I) g p) ∧
    (∀ v ∈ expLocalDiffeoSource (I := I) g p,
      (expMap (I := I) g p (show TangentSpace I p from v) : M)
        ∈ (extChartAt I p).source) ∧
    IsOpen (niceSymmDomain (I := I) g p) ∧
    niceSymmDomain (I := I) g p ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).target ∧
    ContDiffOn ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm
      (niceSymmDomain (I := I) g p) ∧
    chartedExpAt (I := I) g p '' (expLocalDiffeoSource (I := I) g p) ⊆
      niceSymmDomain (I := I) g p :=
  Classical.choose_spec
    (Classical.choose_spec (exists_nice_open_nhds (I := I) g p))

private lemma niceSource_isOpen (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (expLocalDiffeoSource (I := I) g p) := (niceSource_spec (I := I) g p).1

private lemma zero_mem_niceSource (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ expLocalDiffeoSource (I := I) g p := (niceSource_spec (I := I) g p).2.1

private lemma niceSource_sub_IFT_source
    (g : SmoothRiemannianMetric I M) (p : M) :
    expLocalDiffeoSource (I := I) g p ⊆ (chartedExpAtIFTHomeomorph (I := I) g p).source :=
  (niceSource_spec (I := I) g p).2.2.1

private lemma niceSource_smoothOn (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (expLocalDiffeoSource (I := I) g p) :=
  (niceSource_spec (I := I) g p).2.2.2.1

private lemma niceSource_extSource (g : SmoothRiemannianMetric I M) (p : M) :
    ∀ v ∈ expLocalDiffeoSource (I := I) g p,
      (expMap (I := I) g p (show TangentSpace I p from v) : M)
        ∈ (extChartAt I p).source :=
  (niceSource_spec (I := I) g p).2.2.2.2.1

private lemma niceSymmDomain_contDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffOn ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm
      (niceSymmDomain (I := I) g p) :=
  (niceSource_spec (I := I) g p).2.2.2.2.2.2.2.1

private lemma chartedExp_niceSource_sub_niceSymmDomain
    (g : SmoothRiemannianMetric I M) (p : M) :
    chartedExpAt (I := I) g p '' (expLocalDiffeoSource (I := I) g p) ⊆
      niceSymmDomain (I := I) g p :=
  (niceSource_spec (I := I) g p).2.2.2.2.2.2.2.2

private def expLocalDiffeoTarget (g : SmoothRiemannianMetric I M) (p : M) : Set M :=
  (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
    '' (expLocalDiffeoSource (I := I) g p)

private lemma chartedExp_image_niceSource_isOpen
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (chartedExpAt (I := I) g p '' (expLocalDiffeoSource (I := I) g p)) := by
  classical
  have hsub : expLocalDiffeoSource (I := I) g p ⊆
      (chartedExpAtIFTHomeomorph (I := I) g p).source :=
    niceSource_sub_IFT_source (I := I) g p
  have hopen : IsOpen (expLocalDiffeoSource (I := I) g p) := niceSource_isOpen (I := I) g p
  have heq : chartedExpAt (I := I) g p '' (expLocalDiffeoSource (I := I) g p) =
      (chartedExpAtIFTHomeomorph (I := I) g p) '' (expLocalDiffeoSource (I := I) g p) := rfl
  rw [heq]
  exact (chartedExpAtIFTHomeomorph (I := I) g p).isOpen_image_of_subset_source hopen hsub

private lemma niceTarget_eq_source_inter_preimage
    (g : SmoothRiemannianMetric I M) (p : M) :
    expLocalDiffeoTarget (I := I) g p =
      (extChartAt I p).source ∩
        (extChartAt I p) ⁻¹'
          (chartedExpAt (I := I) g p '' (expLocalDiffeoSource (I := I) g p)) := by
  classical
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨niceSource_extSource (I := I) g p v hv, ?_⟩
    refine ⟨v, hv, rfl⟩
  · rintro ⟨hq_source, hq_pre⟩
    rcases hq_pre with ⟨v, hv, hwv⟩
    refine ⟨v, hv, ?_⟩
    have h_eq : (extChartAt I p) q =
        (extChartAt I p)
          (expMap (I := I) g p (show TangentSpace I p from v)) := by
      rw [← hwv]; rfl
    have hexp_source : (expMap (I := I) g p (show TangentSpace I p from v) : M)
        ∈ (extChartAt I p).source := niceSource_extSource (I := I) g p v hv
    have hinj := (extChartAt I p).injOn hq_source hexp_source h_eq
    exact hinj.symm

private lemma niceTarget_isOpen
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (expLocalDiffeoTarget (I := I) g p) := by
  classical
  rw [niceTarget_eq_source_inter_preimage (I := I) g p]
  exact isOpen_extChartAt_preimage' (I := I) (x := p)
    (chartedExp_image_niceSource_isOpen (I := I) g p)

private lemma niceTarget_sub_extChartSource
    (g : SmoothRiemannianMetric I M) (p : M) :
    expLocalDiffeoTarget (I := I) g p ⊆ (extChartAt I p).source := by
  classical
  rintro q ⟨v, hv, rfl⟩
  exact niceSource_extSource (I := I) g p v hv

private lemma niceTarget_sub_chartSource
    (g : SmoothRiemannianMetric I M) (p : M) :
    expLocalDiffeoTarget (I := I) g p ⊆ (chartAt H p).source := by
  intro q hq
  have := niceTarget_sub_extChartSource (I := I) g p hq
  rwa [extChartAt_source I] at this

private lemma extChartAt_niceTarget_sub_niceSymmDomain
    (g : SmoothRiemannianMetric I M) (p : M) :
    (extChartAt I p) '' (expLocalDiffeoTarget (I := I) g p) ⊆ niceSymmDomain (I := I) g p := by
  classical
  rintro w ⟨q, hq, rfl⟩
  rcases hq with ⟨v, hv, rfl⟩
  have hin : chartedExpAt (I := I) g p v ∈ niceSymmDomain (I := I) g p := by
    exact chartedExp_niceSource_sub_niceSymmDomain (I := I) g p ⟨v, hv, rfl⟩
  exact hin

private def expLocalDiffeoInvFun (g : SmoothRiemannianMetric I M) (p : M) : M → E :=
  fun q => (chartedExpAtIFTHomeomorph (I := I) g p).symm ((extChartAt I p) q)

private lemma niceInvFun_left_inv
    (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : v ∈ expLocalDiffeoSource (I := I) g p) :
    expLocalDiffeoInvFun (I := I) g p
      (expMap (I := I) g p (show TangentSpace I p from v)) = v := by
  classical
  unfold expLocalDiffeoInvFun
  show (chartedExpAtIFTHomeomorph (I := I) g p).symm
      ((extChartAt I p)
        (expMap (I := I) g p (show TangentSpace I p from v))) = v
  have heq : (extChartAt I p)
      (expMap (I := I) g p (show TangentSpace I p from v)) =
        chartedExpAt (I := I) g p v := rfl
  rw [heq]
  have hv_IFT : v ∈ (chartedExpAtIFTHomeomorph (I := I) g p).source :=
    niceSource_sub_IFT_source (I := I) g p hv
  have := (chartedExpAtIFTHomeomorph (I := I) g p).left_inv hv_IFT
  rwa [show ((chartedExpAtIFTHomeomorph (I := I) g p) : E → E) v =
        chartedExpAt (I := I) g p v from rfl] at this

private lemma niceInvFun_mapsTo_niceSource
    (g : SmoothRiemannianMetric I M) (p : M) {q : M}
    (hq : q ∈ expLocalDiffeoTarget (I := I) g p) :
    expLocalDiffeoInvFun (I := I) g p q ∈ expLocalDiffeoSource (I := I) g p := by
  classical
  rcases hq with ⟨v, hv, rfl⟩
  rw [niceInvFun_left_inv (I := I) g p hv]
  exact hv

private lemma niceInvFun_right_inv
    (g : SmoothRiemannianMetric I M) (p : M) {q : M}
    (hq : q ∈ expLocalDiffeoTarget (I := I) g p) :
    (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (expLocalDiffeoInvFun (I := I) g p q) = q := by
  classical
  rcases hq with ⟨v, hv, rfl⟩
  change (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (expLocalDiffeoInvFun (I := I) g p
        (expMap (I := I) g p (show TangentSpace I p from v))) =
    expMap (I := I) g p (show TangentSpace I p from v)
  rw [niceInvFun_left_inv (I := I) g p hv]

private lemma niceInvFun_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn I 𝓘(ℝ, E) 1 (expLocalDiffeoInvFun (I := I) g p)
      (expLocalDiffeoTarget (I := I) g p) := by
  classical
  have hext : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I p) (chartAt H p).source :=
    contMDiffOn_extChartAt (I := I) (x := p) (n := 1)
  have hext_on : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I p) (expLocalDiffeoTarget (I := I) g p) :=
    hext.mono (niceTarget_sub_chartSource (I := I) g p)
  have hsymm_contDiff : ContDiffOn ℝ 1 (chartedExpAtIFTHomeomorph (I := I) g p).symm
      (niceSymmDomain (I := I) g p) := niceSymmDomain_contDiffOn (I := I) g p
  have hsymm_contMDiff : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1
      (chartedExpAtIFTHomeomorph (I := I) g p).symm
      (niceSymmDomain (I := I) g p) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact hsymm_contDiff
  have hmaps : MapsTo (extChartAt I p) (expLocalDiffeoTarget (I := I) g p)
      (niceSymmDomain (I := I) g p) := by
    intro q hq
    exact extChartAt_niceTarget_sub_niceSymmDomain (I := I) g p ⟨q, hq, rfl⟩
  have := hsymm_contMDiff.comp hext_on hmaps
  exact this

private def expMapPartialDiffeomorph
    (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph 𝓘(ℝ, E) I E M 1 where
  toFun := fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)
  invFun := expLocalDiffeoInvFun (I := I) g p
  source := expLocalDiffeoSource (I := I) g p
  target := expLocalDiffeoTarget (I := I) g p
  map_source' := by
    intro v hv
    exact ⟨v, hv, rfl⟩
  map_target' := by
    intro q hq
    exact niceInvFun_mapsTo_niceSource (I := I) g p hq
  left_inv' := by
    intro v hv
    exact niceInvFun_left_inv (I := I) g p hv
  right_inv' := by
    intro q hq
    exact niceInvFun_right_inv (I := I) g p hq
  open_source := niceSource_isOpen (I := I) g p
  open_target := niceTarget_isOpen (I := I) g p
  contMDiffOn_toFun := niceSource_smoothOn (I := I) g p
  contMDiffOn_invFun := niceInvFun_contMDiffOn (I := I) g p

private lemma zero_mem_expMapPartialDiffeomorph_source
    (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (expMapPartialDiffeomorph (I := I) g p).source :=
  zero_mem_niceSource (I := I) g p

theorem expMap_isLocalDiffeomorphAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) := by
  classical
  refine ⟨expMapPartialDiffeomorph (I := I) g p,
    zero_mem_expMapPartialDiffeomorph_source (I := I) g p, ?_⟩
  intro v _hv
  rfl

theorem exists_open_nhds_expMap_diffeoOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      (0 : E) ∈ Φ.source ∧
      ∀ v ∈ Φ.source,
        Φ v = (expMap (I := I) g p (show TangentSpace I p from v) : M) :=
  ⟨expMapPartialDiffeomorph (I := I) g p,
    zero_mem_expMapPartialDiffeomorph_source (I := I) g p,
    fun _ _ => rfl⟩

theorem exists_exp_pd_chart
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      (0 : E) ∈ Φ.source ∧
      (∀ v ∈ Φ.source,
        Φ v = (expMap (I := I) g p (show TangentSpace I p from v) : M)) ∧
      Φ.target ⊆ (chartAt H p).source := by
  refine ⟨expMapPartialDiffeomorph (I := I) g p,
    zero_mem_expMapPartialDiffeomorph_source (I := I) g p, fun _ _ => rfl, ?_⟩
  exact niceTarget_sub_chartSource (I := I) g p

end LocalDiffeomorph

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/LocalDiffeomorphism.lean ======
