import Mathlib.Analysis.Complex.Harmonic.Analytic
import Submission.Rado.Poisson
import Submission.Rado.TwoDisks

namespace Submission.Rado

open Complex InnerProductSpace Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]

/-- The expression of a real-valued function in the preferred complex chart at `x`. -/
def inChart (u : X → ℝ) (x : X) : ℂ → ℝ := fun z => u ((chartAt ℂ x).symm z)

/-- Harmonicity tested in every preferred complex coordinate chart. -/
def ChartwiseHarmonicOn (u : X → ℝ) (s : Set X) : Prop :=
  ∀ x ∈ s, HarmonicAt (inChart u x) (chartAt ℂ x x)

theorem harmonicAt_comp_analyticAt {f : ℂ → ℝ} {g : ℂ → ℂ} {x : ℂ}
    (hf : HarmonicAt f (g x)) (hg : AnalyticAt ℂ g x) :
    HarmonicAt (f ∘ g) x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually
  obtain ⟨F, hFanalytic, hFre⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hball
  have hg_ball : ∀ᶠ y in 𝓝 x, g y ∈ Metric.ball (g x) r :=
    hg.continuousAt.eventually (Metric.ball_mem_nhds (g x) hr)
  have hcomp : AnalyticAt ℂ (F ∘ g) x :=
    (hFanalytic (g x) (Metric.mem_ball_self hr)).comp hg
  rw [harmonicAt_congr_nhds (f₂ := fun y => (F (g y)).re)]
  · exact hcomp.harmonicAt_re
  · filter_upwards [hg_ball] with y hy
    exact (hFre hy).symm

theorem harmonicAt_eventuallyEq_const_of_isLocalMax {q : ℂ → ℝ} {x : ℂ}
    (hq : HarmonicAt q x) (hmax : IsLocalMax q x) :
    q =ᶠ[𝓝 x] fun _ => q x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hq.eventually
  obtain ⟨F, hFanalytic, hFre⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hball
  have hball_nhds : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x hr
  have hF_at : AnalyticAt ℂ F x := hFanalytic x (Metric.mem_ball_self hr)
  have hG_at : AnalyticAt ℂ (cexp ∘ F) x := hF_at.cexp
  have hG_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (cexp ∘ F) y :=
    hG_at.eventually_analyticAt.mono fun _ hy => hy.differentiableAt
  have hnorm_eq : ∀ᶠ y in 𝓝 x, ‖cexp (F y)‖ = Real.exp (q y) := by
    filter_upwards [hball_nhds] with y hy
    rw [Complex.norm_exp, show (F y).re = q y from hFre hy]
  have hx_norm := hnorm_eq.self_of_nhds
  have hnorm_max : IsLocalMax (norm ∘ (cexp ∘ F)) x := by
    filter_upwards [hmax, hnorm_eq] with y hy hy_norm
    change ‖cexp (F y)‖ ≤ ‖cexp (F x)‖
    rw [hy_norm, hx_norm, Real.exp_le_exp]
    exact hy
  have hnorm_const := Complex.norm_eventually_eq_of_isLocalMax hG_diff hnorm_max
  filter_upwards [hnorm_const, hnorm_eq] with y hy hy_norm
  change ‖cexp (F y)‖ = ‖cexp (F x)‖ at hy
  rw [hy_norm, hx_norm] at hy
  exact Real.exp_injective hy

omit [T2Space X] [ConnectedSpace X] in
theorem ChartwiseHarmonicOn.eventuallyEq_const_of_isLocalMax
    {u : X → ℝ} {s : Set X} {p : X} (hu : ChartwiseHarmonicOn u s)
    (hp : p ∈ s) (hmax : IsLocalMax u p) :
    u =ᶠ[𝓝 p] fun _ => u p := by
  let chart := chartAt ℂ p
  have hsource : p ∈ chart.source := mem_chart_source ℂ p
  have htarget : chart p ∈ chart.target := chart.map_source hsource
  have hinv : chart.symm (chart p) = p := chart.left_inv hsource
  have hmaxCoord : IsLocalMax (inChart u p) (chart p) := by
    rw [← hinv] at hmax
    exact hmax.comp_continuous (chart.continuousAt_symm htarget)
  have hcoord := harmonicAt_eventuallyEq_const_of_isLocalMax (hu p hp) hmaxCoord
  have hpull := hcoord.comp_tendsto (chart.continuousAt hsource)
  filter_upwards [hpull, chart.eventually_left_inverse hsource] with y hy hround
  change u (chart.symm (chart y)) = u (chart.symm (chart p)) at hy
  simpa only [hround, hinv] using hy

def chartTransitionDomain (base x : X) : Set ℂ :=
  (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ base).source

omit [T2Space X] [ConnectedSpace X] in
theorem isOpen_chartTransitionDomain (base x : X) :
    IsOpen (chartTransitionDomain base x) :=
  (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ base).open_source

omit [T2Space X] [ConnectedSpace X] in
theorem differentiableOn_chartTransition [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]
    (base x : X) :
    DifferentiableOn ℂ ((chartAt ℂ base) ∘ (chartAt ℂ x).symm)
      (chartTransitionDomain base x) := by
  intro z hz
  have hx' : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source :=
    (chartAt ℂ x).map_target hz.1
  have hbase : (chartAt ℂ x).symm z ∈ (chartAt ℂ base).source := hz.2
  have hmd : MDifferentiableAt (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ ℂ) (chartAt ℂ base) ((chartAt ℂ x).symm z) :=
    (mdifferentiable_chart base).mdifferentiableAt hbase
  have hd := (mdifferentiableAt_iff_source_of_mem_source
    (I := modelWithCornersSelf ℂ ℂ) (I' := modelWithCornersSelf ℂ ℂ)
    (x := x) hx').mp hmd
  have hright : chartAt ℂ x ((chartAt ℂ x).symm z) = z :=
    (chartAt ℂ x).right_inv hz.1
  have hpoint :
      extChartAt (modelWithCornersSelf ℂ ℂ) x ((chartAt ℂ x).symm z) = z := by
    exact hright
  rw [hpoint] at hd
  have hd' : DifferentiableWithinAt ℂ
      ((chartAt ℂ base) ∘ (chartAt ℂ x).symm) Set.univ z := by
    simpa only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, Function.comp_id, Set.range_id]
      using hd.differentiableWithinAt
  exact hd'.mono (subset_univ _)

omit [T2Space X] [ConnectedSpace X] in
theorem analyticAt_chartTransition [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]
    (base x : X) (hx : x ∈ (chartAt ℂ base).source) :
    AnalyticAt ℂ ((chartAt ℂ base) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  have hmem : chartAt ℂ x x ∈ chartTransitionDomain base x := by
    constructor
    · exact (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    · simpa using hx
  exact ((differentiableOn_chartTransition base x).analyticOnNhd
    (isOpen_chartTransitionDomain base x)) _ hmem

omit [T2Space X] [ConnectedSpace X] in
theorem mem_chartTransitionDomain_of_mem {targetBase sourceBase p : X}
    (hsource : p ∈ (chartAt ℂ sourceBase).source)
    (htarget : p ∈ (chartAt ℂ targetBase).source) :
    chartAt ℂ sourceBase p ∈ chartTransitionDomain targetBase sourceBase := by
  constructor
  · exact (chartAt ℂ sourceBase).map_source hsource
  · change (chartAt ℂ sourceBase).symm (chartAt ℂ sourceBase p) ∈
      (chartAt ℂ targetBase).source
    simpa only [(chartAt ℂ sourceBase).left_inv hsource] using htarget

omit [T2Space X] [ConnectedSpace X] in
theorem analyticAt_chartTransition_of_mem [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]
    (targetBase sourceBase : X) {p : X}
    (hsource : p ∈ (chartAt ℂ sourceBase).source)
    (htarget : p ∈ (chartAt ℂ targetBase).source) :
    AnalyticAt ℂ ((chartAt ℂ targetBase) ∘ (chartAt ℂ sourceBase).symm)
      (chartAt ℂ sourceBase p) := by
  exact ((differentiableOn_chartTransition targetBase sourceBase).analyticOnNhd
    (isOpen_chartTransitionDomain targetBase sourceBase)) _
      (mem_chartTransitionDomain_of_mem hsource htarget)

omit [T2Space X] [ConnectedSpace X] in
theorem ChartwiseHarmonicOn.harmonicAt_inCoordinates
    [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]
    {u : X → ℝ} {s : Set X} (hu : ChartwiseHarmonicOn u s)
    {base x : X} (hxs : x ∈ s) (hxbase : x ∈ (chartAt ℂ base).source) :
    HarmonicAt (u ∘ (chartAt ℂ base).symm) (chartAt ℂ base x) := by
  have hpreferred := hu x hxs
  have htransition :=
    analyticAt_chartTransition_of_mem x base hxbase (mem_chart_source ℂ x)
  have htransition_value :
      ((chartAt ℂ x) ∘ (chartAt ℂ base).symm) (chartAt ℂ base x) =
        chartAt ℂ x x := by
    simp only [Function.comp_apply, (chartAt ℂ base).left_inv hxbase]
  rw [← htransition_value] at hpreferred
  have hcomp := harmonicAt_comp_analyticAt hpreferred htransition
  have hmem := mem_chartTransitionDomain_of_mem hxbase (mem_chart_source ℂ x)
  have heq :
      ((inChart u x) ∘ ((chartAt ℂ x) ∘ (chartAt ℂ base).symm))
        =ᶠ[𝓝 (chartAt ℂ base x)] (u ∘ (chartAt ℂ base).symm) := by
    filter_upwards [(isOpen_chartTransitionDomain x base).eventually_mem hmem] with z hz
    change u ((chartAt ℂ x).symm (chartAt ℂ x ((chartAt ℂ base).symm z))) =
      u ((chartAt ℂ base).symm z)
    rw [(chartAt ℂ x).left_inv hz.2]
  exact (harmonicAt_congr_nhds heq).mp hcomp

namespace CoordinateDiskDirichletSolution

variable {base : X} {c : ℂ} {R : NNReal} {boundary : X → ℝ}
    (solution : CoordinateDiskDirichletSolution (chartAt ℂ base) c R boundary)

omit [T2Space X] [ConnectedSpace X] in
theorem harmonicAt_inChart [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]
    {x : X} (hx : x ∈ (chartAt ℂ base).source)
    (hxball : chartAt ℂ base x ∈ Metric.ball c R) :
    HarmonicAt (inChart solution.u x) (chartAt ℂ x x) := by
  have hfixed :
      HarmonicAt (solution.u ∘ (chartAt ℂ base).symm) (chartAt ℂ base x) :=
    solution.harmonicOn_ball_inCoordinates _ hxball
  have htransition := analyticAt_chartTransition base x hx
  have htransition_value :
      ((chartAt ℂ base) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
        chartAt ℂ base x := by
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  rw [← htransition_value] at hfixed
  have hcomp := harmonicAt_comp_analyticAt hfixed htransition
  have hmem : chartAt ℂ x x ∈ chartTransitionDomain base x := by
    constructor
    · exact (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    · simpa using hx
  have heq :
      ((solution.u ∘ (chartAt ℂ base).symm) ∘
          ((chartAt ℂ base) ∘ (chartAt ℂ x).symm)) =ᶠ[𝓝 (chartAt ℂ x x)]
        inChart solution.u x := by
    filter_upwards [(isOpen_chartTransitionDomain base x).eventually_mem hmem] with z hz
    change solution.u ((chartAt ℂ base).symm
      (chartAt ℂ base ((chartAt ℂ x).symm z))) = solution.u ((chartAt ℂ x).symm z)
    rw [(chartAt ℂ base).left_inv hz.2]
  exact (harmonicAt_congr_nhds heq).mp hcomp

omit [T2Space X] [ConnectedSpace X] in
theorem chartwiseHarmonicOn_coordinateDisk
    [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] :
    ChartwiseHarmonicOn solution.u
      ((chartAt ℂ base).source ∩ (chartAt ℂ base) ⁻¹' Metric.ball c R) := by
  intro x hx
  exact solution.harmonicAt_inChart hx.1 hx.2

end CoordinateDiskDirichletSolution

/-- The real Dirichlet data required in the analytic part of Radó's proof. -/
structure TwoBoundaryDirichletSolution (data : TwoDisksData X) where
  u : X → ℝ
  continuousOn_closure' : ContinuousOn u (closure data.Y)
  harmonicOn' : ChartwiseHarmonicOn u data.Y
  eq_zero_on_frontier_K₀' : EqOn u (fun _ => 0) (frontier data.K₀)
  eq_one_on_frontier_K₁' : EqOn u (fun _ => 1) (frontier data.K₁)

namespace TwoBoundaryDirichletSolution

variable {data : TwoDisksData X} (solution : TwoBoundaryDirichletSolution data)

theorem continuousOn_closure : ContinuousOn solution.u (closure data.Y) :=
  solution.continuousOn_closure'

theorem harmonicOn : ChartwiseHarmonicOn solution.u data.Y :=
  solution.harmonicOn'

theorem eq_zero_on_frontier_K₀ : EqOn solution.u (fun _ => 0) (frontier data.K₀) :=
  solution.eq_zero_on_frontier_K₀'

theorem eq_one_on_frontier_K₁ : EqOn solution.u (fun _ => 1) (frontier data.K₁) :=
  solution.eq_one_on_frontier_K₁'

theorem not_eqOn_const (c : ℝ) : ¬EqOn solution.u (fun _ => c) data.Y := by
  intro hconstant
  have hconstant_closure : EqOn solution.u (fun _ => c) (closure data.Y) :=
    hconstant.of_subset_closure solution.continuousOn_closure continuousOn_const subset_closure
      Subset.rfl
  obtain ⟨x₀, hx₀⟩ := data.nonempty_frontier_K₀
  obtain ⟨x₁, hx₁⟩ := data.nonempty_frontier_K₁
  have hx₀_closure : x₀ ∈ closure data.Y := data.frontier_K₀_subset_closure_Y hx₀
  have hx₁_closure : x₁ ∈ closure data.Y := data.frontier_K₁_subset_closure_Y hx₁
  have hzero : solution.u x₀ = 0 := solution.eq_zero_on_frontier_K₀ hx₀
  have hone : solution.u x₁ = 1 := solution.eq_one_on_frontier_K₁ hx₁
  have hc₀ : solution.u x₀ = c := hconstant_closure hx₀_closure
  have hc₁ : solution.u x₁ = c := hconstant_closure hx₁_closure
  linarith

theorem nonconstantOn_Y :
    ¬∀ x y : data.Y, solution.u x = solution.u y := by
  intro hconstant
  letI : ConnectedSpace data.Y := data.connectedSpace_Y
  let x : data.Y := Classical.choice (inferInstance : Nonempty data.Y)
  apply solution.not_eqOn_const (solution.u x)
  intro y hy
  exact (hconstant x ⟨y, hy⟩).symm

/-- In a preferred chart, the coefficient `∂u/∂x - i∂u/∂y`. -/
def chartComplexPartial (x : X) : ℂ → ℂ := fun z =>
  fderiv ℝ (inChart solution.u x) z 1 - I * fderiv ℝ (inChart solution.u x) z I

theorem analyticAt_chartComplexPartial {x : X} (hx : x ∈ data.Y) :
    AnalyticAt ℂ (solution.chartComplexPartial x) (chartAt ℂ x x) := by
  exact HarmonicAt.analyticAt_complex_partial (solution.harmonicOn x hx)

theorem differentiableAt_chartComplexPartial {x : X} (hx : x ∈ data.Y) :
    DifferentiableAt ℂ (solution.chartComplexPartial x) (chartAt ℂ x x) :=
  (solution.analyticAt_chartComplexPartial hx).differentiableAt

end TwoBoundaryDirichletSolution

end

end Submission.Rado
