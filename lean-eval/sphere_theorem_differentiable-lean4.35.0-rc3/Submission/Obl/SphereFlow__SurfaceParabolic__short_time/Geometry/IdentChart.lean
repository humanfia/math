import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.IdentAlg
import Submission.Obl.constant_curvature_sphere.ChartCurvature

/-!
# The Hessian of a function in a chart

* `mvfderiv_eq_chart`: the derivative of a function on `M` read in the chart at `x₀`;
* `hess_chart`: `X (X f) - (∇_X X) f = D²F(ξ, ξ) - DF(Γ(ξ, ξ))` at a point of the chart domain,
  where `F = f ∘ (extChartAt I x₀).symm`, `ξ` is the coordinate vector of `X` and `Γ` are the
  Christoffel coefficients of the accepted library;
* `fderiv_comp_eR2_symm`, `fderiv_fderiv_comp_eR2_symm`: first and second derivatives after the
  linear identification `eR2 : E ≃L R2`.
-/

open Set Filter Topology Bundle
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A function smooth on `M`, read in the chart at `x₀`, is smooth on the chart target. -/
theorem contDiffOn_chart_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
    ContDiffOn ℝ ∞ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
  (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn

variable [I.Boundaryless]

/-- The derivative of a vector-valued function, read in the chart at `x₀`. -/
theorem mvfderiv_eq_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {g : M → F} {y : M} (hy : y ∈ domain (I := I) x₀)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g y) (w : TangentSpace I y) :
    mvfderiv I g y w = fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      ((triv (I := I) x₀).continuousLinearMapAt ℝ y w) := by
  have h := mvfderiv_lift_const x₀ hy hg ((triv (I := I) x₀).continuousLinearMapAt ℝ y w)
  have hw : lift (I := I) x₀ (fun _ ↦ (triv (I := I) x₀).continuousLinearMapAt ℝ y w) y = w :=
    (triv (I := I) x₀).symmL_continuousLinearMapAt hy w
  rw [hw] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- The Hessian `X (X f) - (∇_X X) f` read in the chart at `x₀`. -/
theorem hess_chart (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) :
    mvfderiv I (fun y => mvfderiv I f y (X y)) x (X x) - mvfderiv I f x (cov X x (X x)) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ x) (coord x₀ X x)
          (coord x₀ X x) -
        fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)
          (gamma cov x₀ x (coord x₀ X x) (coord x₀ X x)) := by
  set φ := extChartAt I x₀ with hφ
  set F := f ∘ φ.symm with hF
  set Xh := coord x₀ X with hXh
  have hxs : x ∈ φ.source := by simpa only [hφ, extChartAt_source, domain_eq] using hx
  have hT : φ.target ∈ 𝓝 (φ x) := (isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hxs)
  have hFs : ContDiffOn ℝ ∞ F φ.target := contDiffOn_chart_comp x₀ hf
  have hFz : ContDiffAt ℝ ∞ F (φ x) := hFs.contDiffAt hT
  have hDF : ContDiffAt ℝ ∞ (fderiv ℝ F) (φ x) := hFz.fderiv_right (by simp)
  have hXhx : ContMDiffAt I 𝓘(ℝ, E) ∞ Xh x := (contMDiffAt_coord_iff x₀ hx).mpr (hX x)
  have hXt : ContDiffAt ℝ ∞ (Xh ∘ φ.symm) (φ x) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ x) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt hT
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ Xh (φ.symm (φ x)) := by rwa [φ.left_inv hxs]
    exact (h2.comp (φ x) h1).contDiffAt
  set G : E → ℝ := fun z => fderiv ℝ F z ((Xh ∘ φ.symm) z) with hG
  have hGz : ContDiffAt ℝ ∞ G (φ x) := hDF.clm_apply hXt
  have hfd : ∀ y ∈ domain (I := I) x₀, ∀ w : TangentSpace I y,
      mvfderiv I f y w = fderiv ℝ F (φ y) ((triv (I := I) x₀).continuousLinearMapAt ℝ y w) :=
    fun y hy w => mvfderiv_eq_chart x₀ hy ((hf y).mdifferentiableAt (by simp)) w
  have hgerm : (fun y => mvfderiv I f y (X y)) =ᶠ[𝓝 x] G ∘ φ := by
    filter_upwards [(open_domain (I := I) x₀).mem_nhds hx] with y hy
    have hys : y ∈ φ.source := by simpa only [hφ, extChartAt_source, domain_eq] using hy
    rw [hfd y hy]
    simp only [Function.comp_apply, hG, φ.left_inv hys]
    rfl
  have hGφ : MDifferentiableAt I 𝓘(ℝ, ℝ) (G ∘ φ) x :=
    (hGz.contMDiffAt.comp x (contMDiffAt_extChartAt' (I := I) (n := ∞)
      (show x ∈ (chartAt H x₀).source by simpa only [domain_eq] using hx))).mdifferentiableAt
      (by simp)
  have hback : (G ∘ φ) ∘ φ.symm =ᶠ[𝓝 (φ x)] G := by
    filter_upwards [hT] with z hz
    simp only [Function.comp_apply, φ.right_inv hz]
  have hXd : MDifferentiableAt I I.tangent (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hcov := coord_cov cov x₀ hx hXd (X x)
  have hXhd : MDifferentiableAt I 𝓘(ℝ, E) Xh x := hXhx.mdifferentiableAt (by simp)
  rw [mvfderiv_congr_germ hgerm, mvfderiv_eq_chart x₀ hx hGφ (X x), hback.fderiv_eq,
    hfd x hx, hcov, mvfderiv_eq_chart x₀ hx hXhd (X x), hG,
    fderiv_clm_apply (hDF.differentiableAt (by simp)) (hXt.differentiableAt (by simp))]
  have hcl : (triv (I := I) x₀).continuousLinearMapAt ℝ x (X x) = Xh x := rfl
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, hcl, map_add]
  rw [← hφ, ← hXh, φ.left_inv hxs]
  abel

end Chart

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- First derivatives after the identification `eR2`. -/
theorem fderiv_comp_eR2_symm (hdim : Module.finrank ℝ E = 2) (F : E → ℝ) (y v : R2) :
    fderiv ℝ (F ∘ (eR2 hdim).symm) y v = fderiv ℝ F ((eR2 hdim).symm y) ((eR2 hdim).symm v) := by
  rw [(eR2 hdim).symm.comp_right_fderiv]
  rfl

/-- Second derivatives after the identification `eR2`. -/
theorem fderiv_fderiv_comp_eR2_symm (hdim : Module.finrank ℝ E = 2) {F : E → ℝ} {y : R2}
    (hF : ContDiffAt ℝ 2 F ((eR2 hdim).symm y)) (u v : R2) :
    fderiv ℝ (fun y' => fderiv ℝ (F ∘ (eR2 hdim).symm) y' v) y u =
      fderiv ℝ (fderiv ℝ F) ((eR2 hdim).symm y) ((eR2 hdim).symm u) ((eR2 hdim).symm v) := by
  have he : (fun y' => fderiv ℝ (F ∘ (eR2 hdim).symm) y' v) =
      (fun z => fderiv ℝ F z ((eR2 hdim).symm v)) ∘ (eR2 hdim).symm := by
    funext y'
    exact fderiv_comp_eR2_symm hdim F y' v
  have hD : DifferentiableAt ℝ (fderiv ℝ F) ((eR2 hdim).symm y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [he, (eR2 hdim).symm.comp_right_fderiv, ContinuousLinearMap.coe_comp,
    Function.comp_apply, fderiv_clm_apply hD (differentiableAt_const _)]
  simp

end Linear

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident
