import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.GeomTarget
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.IdentCoef

/-!
# The geometric identification `geomData_exists`

For every base point `x₀`, in the chart `ψ = chR2 I hdim x₀` with `F = f ∘ (extChartAt I x₀).symm`,
`ξ`, `η` the coordinate vectors of `X x`, `Y x` (orthonormal for the Gram form `g = metricInChart`):

* `hess_chart` (in `IdentChart`): `X (X f) - (∇_X X) f = D²F(ξ, ξ) - DF(Γ(ξ, ξ))`;
* `trace_orthonormal` (in `IdentAlg`): the sum over the orthonormal pair is the contraction with
  `g⁻¹ = aCo`, which gives the second-order part `a^{jl} ∂_j ∂_l` and the first-order part
  `b^m ∂_m` with `b^m = - a^{jl} Γ_{jl}^m`;
* `curv_chart`: `g(R(X, Y) Y, X) = (det P)² R(∂₀, ∂₁, ∂₁, ∂₀)`, and `(det P)² det g = 1`
  (`det_orthonormal`), so the curvature term is `KCo = R(∂₀, ∂₁, ∂₁, ∂₀) / det g`.

`ident_main` combines these in the instance form (`RiemannianBundle` instance); `geomData_exists`
installs the instances from `g₀` and the frozen smoothness hypothesis.
-/

open Set Filter Topology Bundle
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident

set_option linter.unusedSectionVars false

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

section Ident

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]
variable (hdim : Module.finrank ℝ E = 2)

omit [CompleteSpace E] in
/-- Expansion of a linear form in the basis `ebE`. -/
theorem clm_expand (L : E →L[ℝ] ℝ) (v : E) :
    L v = (eR2 hdim v) 0 * L (ebE hdim 0) + (eR2 hdim v) 1 * L (ebE hdim 1) := by
  conv_lhs => rw [eR2_expand hdim v]
  simp only [map_add, map_smul, smul_eq_mul]

/-- A tangent vector field at a point of the chart domain, in the coordinate frame. -/
theorem field_expand (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀)
    (X : (x : M) → TangentSpace I x) :
    X x = (eR2 hdim (coord x₀ X x)) 0 • lift (I := I) x₀ (fun _ => ebE hdim 0) x +
      (eR2 hdim (coord x₀ X x)) 1 • lift (I := I) x₀ (fun _ => ebE hdim 1) x := by
  have h : X x = (triv (I := I) x₀).symmL ℝ x (coord x₀ X x) := (lift_coord x₀ X hx).symm
  conv_lhs => rw [h, eR2_expand hdim (coord x₀ X x)]
  rw [map_add, map_smul, map_smul]
  rfl

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)

theorem curvatureForm_skew₁ (x : M) (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d = -curvatureForm cov htor x b a c d := by
  change inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (linearSmoothExtension x a)
      (linearSmoothExtension x b) (linearSmoothExtension x c) x) d =
    -inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (linearSmoothExtension x b)
      (linearSmoothExtension x a) (linearSmoothExtension x c) x) d
  rw [curv_swap cov (linearSmoothExtension x a) (linearSmoothExtension x b), inner_neg_left]

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem curvatureForm_skew₂ (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) (x : M) (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d = -curvatureForm cov htor x a b d c := by
  change inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (linearSmoothExtension x a)
      (linearSmoothExtension x b) (linearSmoothExtension x c) x) d =
    -inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (linearSmoothExtension x a)
      (linearSmoothExtension x b) (linearSmoothExtension x d) x) c
  simpa only [linearSmoothExtension_self] using
    inner_curv_skew_last cov hmet htor (contMDiff_linearSmoothExtension x a)
      (contMDiff_linearSmoothExtension x b) (contMDiff_linearSmoothExtension x c)
      (contMDiff_linearSmoothExtension x d) x

/-- The curvature term in the chart. -/
theorem curv_chart (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀)
    {X Y : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
      ((eR2 hdim (coord x₀ X x)) 0 * (eR2 hdim (coord x₀ Y x)) 1 -
          (eR2 hdim (coord x₀ X x)) 1 * (eR2 hdim (coord x₀ Y x)) 0) ^ 2 *
        metricInChart (I := I) x₀ (extChartAt I x₀ x) (rCo hdim cov x₀ (extChartAt I x₀ x))
          (ebE hdim 0) := by
  rw [← curvatureForm_apply cov htor hX hY hY x (X x)]
  rw [field_expand hdim x₀ hx X, field_expand hdim x₀ hx Y,
    sectional_two (curvatureForm cov htor x) (curvatureForm_skew₁ cov htor x)
      (curvatureForm_skew₂ cov htor hmet x)]
  congr 1
  obtain ⟨L0, hL0, he0⟩ := exists_contMDiff_section_eventuallyEq (open_domain (I := I) x₀) hx
    (contMDiffOn_lift_const (I := I) x₀ (ebE hdim 0))
  obtain ⟨L1, hL1, he1⟩ := exists_contMDiff_section_eventuallyEq (open_domain (I := I) x₀) hx
    (contMDiffOn_lift_const (I := I) x₀ (ebE hdim 1))
  have e0 : L0 x = lift (I := I) x₀ (fun _ => ebE hdim 0) x := he0.self_of_nhds
  have e1 : L1 x = lift (I := I) x₀ (fun _ => ebE hdim 1) x := he1.self_of_nhds
  rw [← e0, ← e1, curvatureForm_apply cov htor hL0 hL1 hL1 x (L0 x),
    curv_congr_germ_on cov (open_domain (I := I) x₀) hx hL0.contMDiffOn
      (contMDiffOn_lift_const x₀ _) hL1.contMDiffOn (contMDiffOn_lift_const x₀ _) hL1.contMDiffOn
      (contMDiffOn_lift_const x₀ _) he0 he1 he1, e0,
    metricInChart_apply x₀ hx, metric_apply]
  congr 1
  rw [← lift_coord x₀ (LeanEval.Geometry.SphereTheorem.curv cov
    (lift x₀ fun _ => ebE hdim 0) (lift x₀ fun _ => ebE hdim 1) (lift x₀ fun _ => ebE hdim 1)) hx]
  change (triv (I := I) x₀).symmL ℝ x (coord x₀ (LeanEval.Geometry.SphereTheorem.curv cov
    (lift x₀ fun _ => ebE hdim 0) (lift x₀ fun _ => ebE hdim 1) (lift x₀ fun _ => ebE hdim 1)) x)
    = (triv (I := I) x₀).symmL ℝ x (rCo hdim cov x₀ (extChartAt I x₀ x))
  rw [coord_curv_lift cov x₀ hx, rCo, gammaInChart_apply cov x₀ hx]

/-- The identification of the frozen expression with the chart operator minus the curvature
coefficient, in the instance form. -/
theorem ident_main (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) (x₀ : M) {x : M}
    (hx : x ∈ (chR2 I hdim x₀).source) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X Y : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hXX : inner ℝ (X x) (X x) = (1 : ℝ)) (hYY : inner ℝ (Y x) (Y x) = (1 : ℝ))
    (hXY : inner ℝ (X x) (Y x) = (0 : ℝ)) :
    ((mvfderiv I (fun y => mvfderiv I f y (X y)) x (X x) - mvfderiv I f x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I f y (Y y)) x (Y x) - mvfderiv I f x (cov Y x (Y x)))) -
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
    chartFormula (aCo (I := I) hdim x₀) (bCo (I := I) hdim cov x₀) (f ∘ (chR2 I hdim x₀).symm)
        (chR2 I hdim x₀ x) - KCo (I := I) hdim cov x₀ (chR2 I hdim x₀ x) := by
  have hx' : x ∈ domain (I := I) x₀ := by rw [domain_eq, ← chR2_source (I := I) hdim x₀]; exact hx
  have hxs : x ∈ (extChartAt I x₀).source := by
    simpa only [extChartAt_source, domain_eq] using hx'
  have hy : (eR2 hdim).symm (chR2 I hdim x₀ x) = extChartAt I x₀ x := by
    rw [chR2_apply]; simp
  have hfe : f ∘ (chR2 I hdim x₀).symm = (f ∘ (extChartAt I x₀).symm) ∘ (eR2 hdim).symm := rfl
  have hF2 : ContDiffAt ℝ 2 (f ∘ (extChartAt I x₀).symm)
      ((eR2 hdim).symm (chR2 I hdim x₀ x)) := by
    rw [hy]
    exact ((contDiffOn_chart_comp x₀ hf).contDiffAt ((isOpen_extChartAt_target (I := I) x₀).mem_nhds
      ((extChartAt I x₀).map_source hxs))).of_le (by simp)
  have hl : ∀ V : (x : M) → TangentSpace I x,
      lift (I := I) x₀ (fun _ => coord x₀ V x) x = V x :=
    fun V => lift_coord x₀ V hx'
  have hinner : ∀ V W : (x : M) → TangentSpace I x, inner ℝ (V x) (W x) =
      metricInChart (I := I) x₀ (extChartAt I x₀ x) (coord x₀ V x) (coord x₀ W x) := by
    intro V W
    rw [metricInChart_apply x₀ hx', metric_apply, hl V, hl W]
  have h1 := hXX
  rw [hinner X X] at h1
  have h2 := hYY
  rw [hinner Y Y] at h2
  have h3 := hXY
  rw [hinner X Y] at h3
  have hGs := metricInChart_symm' (I := I) x₀ (extChartAt I x₀ x)
  rw [hess_chart cov x₀ hx' hf hX, hess_chart cov x₀ hx' hf hY,
    curv_chart hdim cov htor hmet x₀ hx' hX hY, ← gammaInChart_apply cov x₀ hx']
  unfold chartFormula bCo KCo aCo
  rw [hfe]
  simp only [fderiv_fderiv_comp_eR2_symm hdim hF2]
  simp only [fderiv_comp_eR2_symm hdim]
  rw [hy]
  set z := extChartAt I x₀ x with hz
  set G := metricInChart (I := I) x₀ z with hG
  set Γ := gammaInChart cov x₀ z with hΓ
  set F := f ∘ (extChartAt I x₀).symm with hF
  have T1 := trace_orthonormal hdim G (fderiv ℝ (fderiv ℝ F) z) hGs h1 h2 h3
  have T2 := trace_orthonormal hdim G
    ((ContinuousLinearMap.compL ℝ E E ℝ (fderiv ℝ F z)).comp Γ) hGs h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply] at T2
  have T3 : ∀ j l, fderiv ℝ F z (Γ (ebE hdim j) (ebE hdim l)) =
      (eR2 hdim (Γ (ebE hdim j) (ebE hdim l))) 0 * fderiv ℝ F z (ebE hdim 0) +
        (eR2 hdim (Γ (ebE hdim j) (ebE hdim l))) 1 * fderiv ℝ F z (ebE hdim 1) :=
    fun j l => clm_expand hdim _ _
  have S := det_orthonormal hdim G hGs h1 h2 h3
  have hi := (eq_inv_of_mul_eq_one_left S).symm
  rw [div_eq_mul_inv, hi]
  simp only [Fin.sum_univ_two] at T1 T2 ⊢
  linear_combination T1 - T2 - (invB hdim G 0 0 * T3 0 0 + invB hdim G 0 1 * T3 0 1 +
    invB hdim G 1 0 * T3 1 0 + invB hdim G 1 1 * T3 1 1)

end Ident

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

open Ident

/-- The geometric identification: chart data for the frozen expression at every base point. -/
theorem geomData_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M]
    (hdim : Module.finrank ℝ E = 2)
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov) :
    Nonempty (GeomData hdim g₀ cov) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  have := hcov
  exact ⟨{
    a := fun x₀ => aCo (I := I) hdim x₀
    b := fun x₀ => bCo (I := I) hdim cov x₀
    Kc := fun x₀ => KCo (I := I) hdim cov x₀
    a_smooth := fun x₀ j l => contDiffOn_aCo hdim x₀ j l
    b_smooth := fun x₀ j => contDiffOn_bCo hdim cov x₀ j
    K_smooth := fun x₀ => contDiffOn_KCo hdim cov x₀
    a_symm := fun x₀ y j l => invB_symm hdim _ j l
    a_pos := fun x₀ y hy ξ hξ => aCo_pos hdim x₀ hy ξ hξ
    ident := fun x₀ x hx f hf X Y hX hY hXX hYY hXY =>
      ident_main hdim cov htor hmet x₀ hx hf hX hY hXX hYY hXY }⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
