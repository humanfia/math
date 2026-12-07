import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.GeomTarget
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.IdentChart
import Submission.Obl.constant_curvature_sphere.ChartMetric
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

/-!
# The chart coefficients of the geometric identification

For a base point `x₀` and the chart `chR2 I hdim x₀`, with `z = (eR2 hdim).symm y` the point of the
model space and `ebE hdim j = (eR2 hdim).symm (eb j)` the coordinate basis:

* `aCo hdim x₀ y`: the inverse of the Gram matrix `metricInChart x₀ z (ebE j) (ebE l)`;
* `bCo hdim cov x₀ y m = - ∑ a^{jl} (Γ(z)(ebE j, ebE l))^m`, with `Γ = gammaInChart cov x₀`;
* `KCo hdim cov x₀ y = g(R(∂₀, ∂₁) ∂₁, ∂₀) / det g`, written with the coordinate formula `rCo` of
  `R(∂₀, ∂₁) ∂₁`.

The file proves their smoothness on the chart target and the positivity of `aCo`.
-/

open Set Filter Topology Bundle
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident

set_option linter.unusedSectionVars false

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

section Coef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
variable (hdim : Module.finrank ℝ E = 2)

/-- The second-order coefficients: the inverse Gram matrix of the coordinate frame. -/
noncomputable def aCo (x₀ : M) (y : R2) : Fin 2 → Fin 2 → ℝ :=
  invB hdim (metricInChart (I := I) x₀ ((eR2 hdim).symm y))

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The first-order coefficients: `b^m = - a^{jl} Γ_{jl}^m`. -/
noncomputable def bCo (x₀ : M) (y : R2) (m : Fin 2) : ℝ :=
  -∑ j, ∑ l, aCo (I := I) hdim x₀ y j l *
    (eR2 hdim (gammaInChart cov x₀ ((eR2 hdim).symm y) (ebE hdim j) (ebE hdim l))) m

/-- The coordinates of `R(∂₀, ∂₁) ∂₁` at the chart point `z`. -/
noncomputable def rCo (x₀ : M) (z : E) : E :=
  fderiv ℝ (fun z' => gammaInChart cov x₀ z' (ebE hdim 1) (ebE hdim 1)) z (ebE hdim 0) -
    fderiv ℝ (fun z' => gammaInChart cov x₀ z' (ebE hdim 0) (ebE hdim 1)) z (ebE hdim 1) +
    gammaInChart cov x₀ z (ebE hdim 0) (gammaInChart cov x₀ z (ebE hdim 1) (ebE hdim 1)) -
    gammaInChart cov x₀ z (ebE hdim 1) (gammaInChart cov x₀ z (ebE hdim 0) (ebE hdim 1))

/-- The curvature coefficient `R(∂₀, ∂₁, ∂₁, ∂₀) / det g`. -/
noncomputable def KCo (x₀ : M) (y : R2) : ℝ :=
  metricInChart (I := I) x₀ ((eR2 hdim).symm y) (rCo hdim cov x₀ ((eR2 hdim).symm y))
      (ebE hdim 0) / detB hdim (metricInChart (I := I) x₀ ((eR2 hdim).symm y))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem metricInChart_symm' (x₀ : M) (z : E) (u v : E) :
    metricInChart (I := I) x₀ z u v = metricInChart (I := I) x₀ z v u :=
  metric_symm x₀ _ u v

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem metricInChart_pos (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) {v : E}
    (hv : v ≠ 0) : 0 < metricInChart (I := I) x₀ z v v := by
  have hx : (extChartAt I x₀).symm z ∈ domain (I := I) x₀ := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz
  have hne : lift (I := I) x₀ (fun _ ↦ v) ((extChartAt I x₀).symm z) ≠ 0 := by
    intro h
    apply hv
    have := coord_lift (I := I) x₀ (fun _ ↦ v) hx
    rw [← this]
    simp only [coord]
    rw [h]
    exact map_zero _
  exact real_inner_self_pos.mpr hne

variable [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem contDiffOn_metric_R2 (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y : R2 => metricInChart (I := I) x₀ ((eR2 hdim).symm y))
      (chR2 I hdim x₀).target := by
  rw [chR2_target]
  exact (contDiffOn_metricInChart x₀).comp (eR2 hdim).symm.contDiff.contDiffOn (fun y hy => hy)

theorem contDiffOn_metric_R2_apply (x₀ : M) (u v : E) :
    ContDiffOn ℝ ∞ (fun y : R2 => metricInChart (I := I) x₀ ((eR2 hdim).symm y) u v)
      (chR2 I hdim x₀).target :=
  ((contDiffOn_metric_R2 (I := I) hdim x₀).clm_apply contDiffOn_const).clm_apply contDiffOn_const

omit [CompleteSpace E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem detB_pos_chart (x₀ : M) {y : R2} (hy : y ∈ (chR2 I hdim x₀).target) :
    0 < detB hdim (metricInChart (I := I) x₀ ((eR2 hdim).symm y)) := by
  rw [chR2_target] at hy
  exact detB_pos hdim _ (metricInChart_symm' x₀ _) (fun v hv => metricInChart_pos x₀ hy hv)

omit [CompleteSpace E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem aCo_pos (x₀ : M) {y : R2} (hy : y ∈ (chR2 I hdim x₀).target) (ξ : Fin 2 → ℝ)
    (hξ : ξ ≠ 0) : 0 < ∑ j, ∑ l, aCo (I := I) hdim x₀ y j l * ξ j * ξ l := by
  rw [chR2_target] at hy
  exact invB_pos hdim _ (metricInChart_symm' x₀ _) (fun v hv => metricInChart_pos x₀ hy hv) ξ hξ

theorem contDiffOn_detB (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y => detB hdim (metricInChart (I := I) x₀ ((eR2 hdim).symm y)))
      (chR2 I hdim x₀).target := by
  unfold detB
  exact ((contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _).mul (contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _)).sub
    ((contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _).pow 2)

theorem contDiffOn_aCo (x₀ : M) (j l : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => aCo (I := I) hdim x₀ y j l) (chR2 I hdim x₀).target := by
  have hd := contDiffOn_detB (I := I) hdim x₀
  have hne : ∀ y ∈ (chR2 I hdim x₀).target,
      detB hdim (metricInChart (I := I) x₀ ((eR2 hdim).symm y)) ≠ 0 :=
    fun y hy => (detB_pos_chart (I := I) hdim x₀ hy).ne'
  fin_cases j <;> fin_cases l <;>
    simp only [aCo, invB, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · exact (contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _).div hd hne
  · exact (contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _).neg.div hd hne
  · exact (contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _).neg.div hd hne
  · exact (contDiffOn_metric_R2_apply (I := I) hdim x₀ _ _).div hd hne

variable [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem contDiffOn_gamma_R2 (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y : R2 => gammaInChart cov x₀ ((eR2 hdim).symm y))
      (chR2 I hdim x₀).target := by
  rw [chR2_target]
  exact (contDiffOn_gammaInChart cov x₀).comp (eR2 hdim).symm.contDiff.contDiffOn
    (fun y hy => hy)

theorem contDiffOn_bCo (x₀ : M) (m : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => bCo (I := I) hdim cov x₀ y m) (chR2 I hdim x₀).target := by
  unfold bCo
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro l _
  apply (contDiffOn_aCo (I := I) hdim x₀ j l).mul
  have hΓ := ((contDiffOn_gamma_R2 hdim cov x₀).clm_apply
    (contDiffOn_const (c := ebE hdim j))).clm_apply (contDiffOn_const (c := ebE hdim l))
  exact hΓ.continuousLinearMap_comp ((EuclideanSpace.proj m).comp
    (eR2 hdim).toContinuousLinearMap)

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem contDiffOn_rCo (x₀ : M) :
    ContDiffOn ℝ ∞ (rCo hdim cov x₀) (extChartAt I x₀).target := by
  have hT := isOpen_extChartAt_target (I := I) x₀
  have hΓ := contDiffOn_gammaInChart cov x₀
  have hΓa : ∀ u v : E, ContDiffOn ℝ ∞ (fun z => gammaInChart cov x₀ z u v)
      (extChartAt I x₀).target :=
    fun u v => (hΓ.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hD : ∀ u v w : E, ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (fun z' => gammaInChart cov x₀ z' u v) z w) (extChartAt I x₀).target :=
    fun u v w => ((hΓa u v).fderiv_of_isOpen hT (by simp)).clm_apply contDiffOn_const
  unfold rCo
  exact (((hD _ _ _).sub (hD _ _ _)).add ((hΓ.clm_apply contDiffOn_const).clm_apply
    (hΓa _ _))).sub ((hΓ.clm_apply contDiffOn_const).clm_apply (hΓa _ _))

theorem contDiffOn_KCo (x₀ : M) :
    ContDiffOn ℝ ∞ (KCo (I := I) hdim cov x₀) (chR2 I hdim x₀).target := by
  have hr : ContDiffOn ℝ ∞ (fun y : R2 => rCo hdim cov x₀ ((eR2 hdim).symm y))
      (chR2 I hdim x₀).target := by
    rw [chR2_target]
    exact (contDiffOn_rCo hdim cov x₀).comp (eR2 hdim).symm.contDiff.contDiffOn (fun y hy => hy)
  have hn := ((contDiffOn_metric_R2 (I := I) hdim x₀).clm_apply hr).clm_apply
    (contDiffOn_const (c := ebE hdim 0))
  exact hn.div (contDiffOn_detB (I := I) hdim x₀) (fun y hy => (detB_pos_chart (I := I) hdim x₀ hy).ne')

end Coef

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident
