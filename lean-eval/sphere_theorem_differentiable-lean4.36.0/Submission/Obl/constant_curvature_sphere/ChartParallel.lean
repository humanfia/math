import Submission.Obl.constant_curvature_sphere.ChartMetric
import Submission.Obl.constant_curvature_sphere.SphericalCoefficient

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere
namespace ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
/-- Chain rule for a vector-valued function of the chart coordinates. -/
theorem mvfderiv_comp_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {f : E → F} {x : M} (hx : x ∈ domain (I := I) x₀)
    (hf : DifferentiableAt ℝ f (extChartAt I x₀ x)) (w : TangentSpace I x) :
    mvfderiv I (f ∘ extChartAt I x₀) x w =
      fderiv ℝ f (extChartAt I x₀ x) ((triv (I := I) x₀).continuousLinearMapAt ℝ x w) := by
  have hxs : x ∈ (chartAt H x₀).source := by simpa only [domain_eq] using hx
  rw [mvfderiv_comp x hf.mdifferentiableAt (mdifferentiableAt_extChartAt hxs),
    mvfderiv_eq_fderiv]
  simp only [comp_apply]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hxs]
  rfl

noncomputable def chartDomain (x₀ : M) (W : Set E) : Set M :=
  domain (I := I) x₀ ∩ (extChartAt I x₀) ⁻¹' W

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem open_chartDomain (x₀ : M) {W : Set E} (hW : IsOpen W) :
    IsOpen (chartDomain (I := I) x₀ W) := by
  have hc : ContinuousOn (extChartAt I x₀) (domain (I := I) x₀) := by
    simpa only [domain_eq] using
      (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).continuousOn
  exact hc.isOpen_inter_preimage (open_domain (I := I) x₀) hW

noncomputable def chartScalar (x₀ : M) (f : E → ℝ × E) (x : M) : ℝ :=
  (f (extChartAt I x₀ x)).1

noncomputable def chartVector (x₀ : M) (f : E → ℝ × E) : ∀ x : M, TangentSpace I x :=
  lift x₀ (fun x ↦ (f (extChartAt I x₀ x)).2)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem chartScalar_smooth (x₀ : M) {f : E → ℝ × E} {W : Set E}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) :
    ContMDiffOn I 𝓘(ℝ) ∞ (chartScalar (I := I) x₀ f) (chartDomain (I := I) x₀ W) := by
  intro x hx
  exact (((hf.contDiffAt (hW.mem_nhds hx.2)).fst).contMDiffAt.comp x
    (contMDiffAt_extChartAt' (I := I) (n := ∞)
      (by simpa only [domain_eq] using hx.1))).contMDiffWithinAt

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem chartVector_smooth (x₀ : M) {f : E → ℝ × E} {W : Set E}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) :
    ContMDiffOn I I.tangent ∞ (T% (chartVector (I := I) x₀ f)) (chartDomain (I := I) x₀ W) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_lift x₀ hx.1
  exact ((hf.contDiffAt (hW.mem_nhds hx.2)).snd).contMDiffAt.comp x
    (contMDiffAt_extChartAt' (I := I) (n := ∞)
      (by simpa only [domain_eq] using hx.1))

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The spherical coefficient in a manifold chart is flat. -/
theorem sphericalCoefficient_flat (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hR : ∀ X Y Z : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I I.tangent ∞ (T% Z) → ∀ x,
        curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x)
    (x₀ : M) : LinearFrobenius.IsFlatOn
      (SphericalCoefficient.coefficient (metricInChart (I := I) x₀) (gammaInChart cov x₀))
      (extChartAt I x₀).target := by
  apply SphericalCoefficient.isFlatOn (isOpen_extChartAt_target x₀)
    (contDiffOn_metricInChart x₀) (contDiffOn_gammaInChart cov x₀)
  · intro z hz h k
    exact metric_symm x₀ _ h k
  · intro z hz h k
    exact gamma_symmetric cov htor x₀
      (by simpa only [domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz) h k
  · exact fun z hz h k v ↦ metricInChart_compatible cov hmet x₀ hz h k v
  · exact fun z hz h k v ↦ gammaInChart_round cov hR x₀ hz h k v

/-- A coordinate solution of the flat linear system is a local spherical pair. -/
theorem chart_solution_parallel (x₀ : M) {f : E → ℝ × E} {W : Set E}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hsol : ∀ z ∈ W, ∀ h : E, fderiv ℝ f z h =
      SphericalCoefficient.coefficient (metricInChart (I := I) x₀) (gammaInChart cov x₀) z h (f z))
    {x : M} (hx : x ∈ chartDomain (I := I) x₀ W) (w : TangentSpace I x) :
    mvfderiv I (chartScalar (I := I) x₀ f) x w = inner ℝ w (chartVector (I := I) x₀ f x) ∧
      cov (chartVector (I := I) x₀ f) x w = -chartScalar (I := I) x₀ f x • w := by
  have hfd := (hf.contDiffAt (hW.mem_nhds hx.2)).differentiableAt (by simp)
  have hd₁ (h : E) : fderiv ℝ (fun z ↦ (f z).1) (extChartAt I x₀ x) h =
      metricInChart (I := I) x₀ (extChartAt I x₀ x) h (f (extChartAt I x₀ x)).2 := by
    rw [hfd.hasFDerivAt.fst.fderiv]
    change (fderiv ℝ f (extChartAt I x₀ x) h).1 = _
    rw [hsol _ hx.2, SphericalCoefficient.coefficient_apply]
  have hd₂ (h : E) : fderiv ℝ (fun z ↦ (f z).2) (extChartAt I x₀ x) h =
      -(f (extChartAt I x₀ x)).1 • h -
        gammaInChart cov x₀ (extChartAt I x₀ x) h (f (extChartAt I x₀ x)).2 := by
    rw [hfd.hasFDerivAt.snd.fderiv]
    change (fderiv ℝ f (extChartAt I x₀ x) h).2 = _
    rw [hsol _ hx.2, SphericalCoefficient.coefficient_apply]
  constructor
  · change mvfderiv I ((fun z ↦ (f z).1) ∘ extChartAt I x₀) x w = _
    rw [mvfderiv_comp_chart x₀ hx.1 hfd.fst, hd₁, metricInChart_apply x₀ hx.1, metric_apply]
    simp only [lift, (triv (I := I) x₀).symmL_continuousLinearMapAt hx.1]
    rfl
  · have hY := (chartVector_smooth (I := I) x₀ hW hf).contMDiffAt
      ((open_chartDomain x₀ hW).mem_nhds hx)
    have he : coord x₀ (chartVector (I := I) x₀ f) =ᶠ[𝓝 x]
        (fun y ↦ (f (extChartAt I x₀ y)).2) :=
      Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx.1)
        (fun y hy ↦ coord_lift x₀ _ hy)
    have hc := coord_cov cov x₀ hx.1 (hY.mdifferentiableAt (by simp)) w
    rw [mvfderiv_congr_germ he, he.eq_of_nhds] at hc
    change (triv (I := I) x₀).continuousLinearMapAt ℝ x
      (cov (chartVector (I := I) x₀ f) x w) =
      mvfderiv I ((fun z ↦ (f z).2) ∘ extChartAt I x₀) x w + _ at hc
    rw [mvfderiv_comp_chart x₀ hx.1 hfd.snd, hd₂, gammaInChart_apply cov x₀ hx.1] at hc
    have heq : (triv (I := I) x₀).continuousLinearMapAt ℝ x
        (cov (chartVector (I := I) x₀ f) x w) =
        (triv (I := I) x₀).continuousLinearMapAt ℝ x (-chartScalar (I := I) x₀ f x • w) := by
      rw [map_smul, hc]
      dsimp only [chartScalar]
      module
    have heq' := congrArg ((triv (I := I) x₀).symmL ℝ x) heq
    simpa only [(triv (I := I) x₀).symmL_continuousLinearMapAt hx.1] using heq'

end ChartConnection
end Submission.Obl.constant_curvature_sphere
