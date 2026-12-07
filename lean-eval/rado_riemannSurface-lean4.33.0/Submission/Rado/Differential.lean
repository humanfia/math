import Submission.Rado.PerronSolution

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Set Topology

noncomputable section

def complexPartial (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 - I * fderiv ℝ f z I

theorem complexPartial_congr_nhds {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    complexPartial f z = complexPartial g z := by
  unfold complexPartial
  rw [h.fderiv_eq (𝕜 := ℝ)]

private theorem realLinear_complexPartial_mul (A : ℂ →L[ℝ] ℝ) (d : ℂ) :
    (A d : ℂ) - I * A (I * d) = ((A 1 : ℂ) - I * A I) * d := by
  have hd : d = d.re • (1 : ℂ) + d.im • I := by simp
  have hId : I * d = (-d.im) • (1 : ℂ) + d.re • I := by
    apply Complex.ext <;> simp
  have hAd : A d = d.re * A 1 + d.im * A I := by
    rw [hd, map_add, map_smul, map_smul]
    simp [mul_comm]
  have hAId : A (I * d) = -d.im * A 1 + d.re * A I := by
    rw [hId, map_add, map_smul, map_smul]
    simp
  rw [hAd, hAId]
  apply Complex.ext <;> simp <;> ring

theorem complexPartial_comp {g : ℂ → ℝ} {h : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (h z)) (hh : DifferentiableAt ℂ h z) :
    complexPartial (g ∘ h) z = complexPartial g (h z) * deriv h z := by
  unfold complexPartial
  rw [fderiv_comp z hg (hh.restrictScalars (𝕜 := ℝ)),
    hh.fderiv_restrictScalars (𝕜 := ℝ)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  change (fderiv ℝ g (h z) (fderiv ℂ h z 1) : ℂ) -
      I * fderiv ℝ g (h z) (fderiv ℂ h z I) = _
  have hI : fderiv ℂ h z I = I * deriv h z := by
    calc
      fderiv ℂ h z I = fderiv ℂ h z (I • (1 : ℂ)) := by simp
      _ = I • fderiv ℂ h z 1 := (fderiv ℂ h z).map_smul I 1
      _ = I * deriv h z := by rw [fderiv_apply_one_eq_deriv]; rfl
  rw [hI, fderiv_apply_one_eq_deriv]
  exact realLinear_complexPartial_mul _ _

private theorem realFDeriv_eq_zero_of_complexPartial_eq_zero
    {f : ℂ → ℝ} {z : ℂ} (h : complexPartial f z = 0) :
    fderiv ℝ f z = 0 := by
  have hone : fderiv ℝ f z 1 = 0 := by
    have := congrArg Complex.re h
    simpa [complexPartial] using this
  have hI : fderiv ℝ f z I = 0 := by
    have := congrArg Complex.im h
    simpa [complexPartial] using this
  ext w
  rw [show w = w.re • (1 : ℂ) + w.im • I by simp, map_add, map_smul, map_smul,
    hone, hI]
  simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

structure HolomorphicDifferentialOn (s : Set X) where
  coefficient : X → ℂ → ℂ
  analyticAt_coefficient : ∀ base p, p ∈ s → p ∈ (chartAt ℂ base).source →
    AnalyticAt ℂ (coefficient base) (chartAt ℂ base p)
  compatible : ∀ first second p, p ∈ s → p ∈ (chartAt ℂ first).source →
    p ∈ (chartAt ℂ second).source →
    coefficient second (chartAt ℂ second p) =
      coefficient first (chartAt ℂ first p) *
        deriv ((chartAt ℂ first) ∘ (chartAt ℂ second).symm) (chartAt ℂ second p)

namespace HolomorphicDifferentialOn

instance (s : Set X) : Zero (HolomorphicDifferentialOn s) where
  zero := {
    coefficient := fun _ _ => 0
    analyticAt_coefficient := fun _ _ _ _ => analyticAt_const
    compatible := by simp
  }

@[simp]
theorem zero_coefficient (s : Set X) (base : X) (z : ℂ) :
    (0 : HolomorphicDifferentialOn s).coefficient base z = 0 :=
  rfl

end HolomorphicDifferentialOn

variable [T2Space X] [ConnectedSpace X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoBoundaryDirichletSolution

variable {data : TwoDisksData X} (solution : TwoBoundaryDirichletSolution data)

def holomorphicDifferential : HolomorphicDifferentialOn data.Y where
  coefficient := fun base => complexPartial (solution.u ∘ (chartAt ℂ base).symm)
  analyticAt_coefficient := by
    intro base p hpY hpSource
    exact HarmonicAt.analyticAt_complex_partial
      (solution.harmonicOn.harmonicAt_inCoordinates hpY hpSource)
  compatible := by
    intro first second p hpY hpFirst hpSecond
    let transition : ℂ → ℂ := (chartAt ℂ first) ∘ (chartAt ℂ second).symm
    have htransition : AnalyticAt ℂ transition (chartAt ℂ second p) :=
      analyticAt_chartTransition_of_mem first second hpSecond hpFirst
    have hfirst : HarmonicAt (solution.u ∘ (chartAt ℂ first).symm)
        (chartAt ℂ first p) :=
      solution.harmonicOn.harmonicAt_inCoordinates hpY hpFirst
    have htransitionValue : transition (chartAt ℂ second p) = chartAt ℂ first p := by
      simp only [transition, Function.comp_apply, (chartAt ℂ second).left_inv hpSecond]
    have hfirstDifferentiable := hfirst.1.differentiableAt two_ne_zero
    rw [← htransitionValue] at hfirstDifferentiable
    have hcomp := complexPartial_comp
      hfirstDifferentiable htransition.differentiableAt
    rw [htransitionValue] at hcomp
    have hmem := mem_chartTransitionDomain_of_mem hpSecond hpFirst
    have heq :
        ((solution.u ∘ (chartAt ℂ first).symm) ∘ transition) =ᶠ[𝓝 (chartAt ℂ second p)]
          (solution.u ∘ (chartAt ℂ second).symm) := by
      filter_upwards [(isOpen_chartTransitionDomain first second).eventually_mem hmem] with z hz
      change solution.u ((chartAt ℂ first).symm
        (chartAt ℂ first ((chartAt ℂ second).symm z))) =
          solution.u ((chartAt ℂ second).symm z)
      rw [(chartAt ℂ first).left_inv hz.2]
    exact (complexPartial_congr_nhds heq).symm.trans hcomp

set_option linter.unusedSectionVars false in
theorem holomorphicDifferential_isHolomorphic (base p : X) (hpY : p ∈ data.Y)
    (hpSource : p ∈ (chartAt ℂ base).source) :
    AnalyticAt ℂ ((solution.holomorphicDifferential).coefficient base)
      (chartAt ℂ base p) :=
  solution.holomorphicDifferential.analyticAt_coefficient base p hpY hpSource

private theorem eventuallyEq_const_of_differential_eq_zero
    (hzero : solution.holomorphicDifferential = 0) {x : X} (hxY : x ∈ data.Y) :
    solution.u =ᶠ[𝓝 x] fun _ => solution.u x := by
  let chart := chartAt ℂ x
  let coordinateDomain : Set ℂ := chart.target ∩ chart.symm ⁻¹' data.Y
  have hopen : IsOpen coordinateDomain :=
    chart.isOpen_inter_preimage_symm data.isOpen_Y
  have hxDomain : chart x ∈ coordinateDomain := by
    constructor
    · exact chart.map_source (mem_chart_source ℂ x)
    · change chart.symm (chart x) ∈ data.Y
      rwa [chart.left_inv (mem_chart_source ℂ x)]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (chart x) hxDomain
  let f : ℂ → ℝ := solution.u ∘ chart.symm
  have hdiff : DifferentiableOn ℝ f (ball (chart x) r) := by
    intro z hz
    have hzDomain := hball hz
    have hpSource : chart.symm z ∈ chart.source := chart.map_target hzDomain.1
    have hharmonic : HarmonicAt f z := by
      have h := solution.harmonicOn.harmonicAt_inCoordinates
        (base := x) hzDomain.2 hpSource
      simpa only [f, chart, chart.right_inv hzDomain.1] using h
    exact hharmonic.1.differentiableAt two_ne_zero |>.differentiableWithinAt
  have hfderiv : (ball (chart x) r).EqOn (fderiv ℝ f) 0 := by
    intro z hz
    have hzDomain := hball hz
    have hpSource : chart.symm z ∈ chart.source := chart.map_target hzDomain.1
    have hcoeff := congrArg
      (fun differential => differential.coefficient x z) hzero
    have hpartial : complexPartial f z = 0 := by
      simpa only [holomorphicDifferential, HolomorphicDifferentialOn.zero_coefficient,
        f, chart] using hcoeff
    exact realFDeriv_eq_zero_of_complexPartial_eq_zero hpartial
  have hconst : ∀ z ∈ ball (chart x) r, f z = f (chart x) := by
    intro z hz
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      hdiff hfderiv hz (mem_ball_self hr)
  have hsource : x ∈ chart.source := mem_chart_source ℂ x
  have hnhds : chart.source ∩ chart ⁻¹' ball (chart x) r ∈ 𝓝 x :=
    inter_mem (chart.open_source.mem_nhds hsource) (chart.continuousAt hsource
      (Metric.ball_mem_nhds _ hr))
  filter_upwards [hnhds] with y hy
  have hyConst := hconst (chart y) hy.2
  change solution.u (chart.symm (chart y)) = solution.u (chart.symm (chart x)) at hyConst
  simpa only [chart.left_inv hy.1, chart.left_inv hsource] using hyConst

theorem isLocallyConstant_restrict_of_center_coefficient_eq_zero
    (hzero : ∀ p : data.Y,
      solution.holomorphicDifferential.coefficient p.1 (chartAt ℂ p.1 p.1) = 0) :
    IsLocallyConstant (fun p : data.Y => solution.u p.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let chart := chartAt ℂ x.1
  let coordinateDomain : Set ℂ := chart.target ∩ chart.symm ⁻¹' data.Y
  have hopen : IsOpen coordinateDomain :=
    chart.isOpen_inter_preimage_symm data.isOpen_Y
  have hxDomain : chart x.1 ∈ coordinateDomain := by
    constructor
    · exact chart.map_source (mem_chart_source ℂ x.1)
    · change chart.symm (chart x.1) ∈ data.Y
      simpa only [chart.left_inv (mem_chart_source ℂ x.1)] using x.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (chart x.1) hxDomain
  let f : ℂ → ℝ := solution.u ∘ chart.symm
  have hdiff : DifferentiableOn ℝ f (ball (chart x.1) r) := by
    intro z hz
    have hzDomain := hball hz
    have hpSource : chart.symm z ∈ chart.source := chart.map_target hzDomain.1
    have hharmonic : HarmonicAt f z := by
      have h := solution.harmonicOn.harmonicAt_inCoordinates
        (base := x.1) hzDomain.2 hpSource
      simpa only [f, chart, chart.right_inv hzDomain.1] using h
    exact hharmonic.1.differentiableAt two_ne_zero |>.differentiableWithinAt
  have hfderiv : (ball (chart x.1) r).EqOn (fderiv ℝ f) 0 := by
    intro z hz
    have hzDomain := hball hz
    let p : X := chart.symm z
    have hpSource : p ∈ chart.source := chart.map_target hzDomain.1
    have hpY : p ∈ data.Y := hzDomain.2
    have hpOwnSource : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
    have hcompatible := solution.holomorphicDifferential.compatible
      p x.1 p hpY hpOwnSource hpSource
    have hcenter := hzero ⟨p, hpY⟩
    have hchart : chart p = z := chart.right_inv hzDomain.1
    have hpartial : complexPartial f z = 0 := by
      rw [hcenter, zero_mul] at hcompatible
      simpa only [holomorphicDifferential, f, chart, hchart] using hcompatible
    exact realFDeriv_eq_zero_of_complexPartial_eq_zero hpartial
  have hconst : ∀ z ∈ ball (chart x.1) r, f z = f (chart x.1) := by
    intro z hz
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      hdiff hfderiv hz (mem_ball_self hr)
  have hsource : x.1 ∈ chart.source := mem_chart_source ℂ x.1
  have hnhds : chart.source ∩ chart ⁻¹' ball (chart x.1) r ∈ 𝓝 x.1 :=
    inter_mem (chart.open_source.mem_nhds hsource) (chart.continuousAt hsource
      (Metric.ball_mem_nhds _ hr))
  have hnhdsSubtype := continuous_subtype_val.continuousAt.eventually hnhds
  filter_upwards [hnhdsSubtype] with y hy
  have hyConst := hconst (chart y.1) hy.2
  change solution.u (chart.symm (chart y.1)) = solution.u (chart.symm (chart x.1)) at hyConst
  simpa only [chart.left_inv hy.1, chart.left_inv hsource] using hyConst

theorem holomorphicDifferential_ne_zero : solution.holomorphicDifferential ≠ 0 := by
  intro hzero
  letI : ConnectedSpace data.Y := data.connectedSpace_Y
  have hlocallyConstant : IsLocallyConstant (fun x : data.Y => solution.u x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (solution.eventuallyEq_const_of_differential_eq_zero hzero x.2).comp_tendsto
        continuous_subtype_val.continuousAt
  apply solution.nonconstantOn_Y
  intro x y
  exact hlocallyConstant.apply_eq_of_preconnectedSpace x y

end TwoBoundaryDirichletSolution

end
end Submission.Rado
