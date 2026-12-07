import Submission.Obl.constant_curvature_sphere.ChartCalculus
import Submission.Obl.constant_curvature_sphere.LocalMetric

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere
namespace ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

noncomputable def gammaInChart (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  gamma cov x₀ ((extChartAt I x₀).symm z)

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [ContMDiffCovariantDerivative cov ∞] in
theorem gammaInChart_apply (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀) :
    gammaInChart cov x₀ (extChartAt I x₀ x) = gamma cov x₀ x := by
  unfold gammaInChart
  rw [(extChartAt I x₀).left_inv (by simpa only [extChartAt_source, domain_eq] using hx)]

omit [CompleteSpace E] [I.Boundaryless] in
theorem contDiffOn_gammaInChart (x₀ : M) :
    ContDiffOn ℝ ∞ (gammaInChart cov x₀) (extChartAt I x₀).target := by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_gamma cov x₀).comp (contMDiffOn_extChartAt_symm (I := I) x₀)
  intro z hz
  simpa only [mem_preimage, domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz

omit [CompleteSpace E] in
/-- The second covariant derivative of coordinate-constant fields. -/
theorem coord_cov_cov_lift (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀) (h k v : E) :
    coord x₀ (fun y ↦ cov (fun z ↦ cov (lift x₀ (fun _ ↦ v)) z (lift x₀ (fun _ ↦ k) z))
      y (lift x₀ (fun _ ↦ h) y)) x =
      fderiv ℝ (fun z ↦ gammaInChart cov x₀ z k v) (extChartAt I x₀ x) h +
        gamma cov x₀ x h (gamma cov x₀ x k v) := by
  let Y : ∀ y : M, TangentSpace I y :=
    fun y ↦ cov (lift x₀ (fun _ ↦ v)) y (lift x₀ (fun _ ↦ k) y)
  have hY : ContMDiffAt I I.tangent ∞ (T% Y) x :=
    (contMDiffOn_cov_apply cov (open_domain (I := I) x₀)
      (contMDiffOn_lift_const x₀ k) (contMDiffOn_lift_const x₀ v)).contMDiffAt
        ((open_domain (I := I) x₀).mem_nhds hx)
  have he : coord x₀ Y =ᶠ[𝓝 x] (fun y ↦ gamma cov x₀ y k v) :=
    Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx)
      (fun y hy ↦ (gamma_apply cov x₀ hy k v).symm)
  have hG : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ gamma cov x₀ y k v) x :=
    (((contMDiffOn_gamma cov x₀).contMDiffAt ((open_domain (I := I) x₀).mem_nhds hx)).clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
  change (triv (I := I) x₀).continuousLinearMapAt ℝ x (cov Y x (lift x₀ (fun _ ↦ h) x)) = _
  rw [coord_cov cov x₀ hx (hY.mdifferentiableAt (by simp)),
    mvfderiv_congr_germ he, he.eq_of_nhds,
    mvfderiv_lift_const x₀ hx (hG.mdifferentiableAt (by simp))]
  simp only [lift, (triv (I := I) x₀).continuousLinearMapAt_symmL hx]
  rfl

/-- The curvature formula in a commuting coordinate frame. -/
theorem coord_curv_lift (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀) (h k v : E) :
    coord x₀ (curv cov (lift x₀ (fun _ ↦ h)) (lift x₀ (fun _ ↦ k))
      (lift x₀ (fun _ ↦ v))) x =
      fderiv ℝ (fun z ↦ gammaInChart cov x₀ z k v) (extChartAt I x₀ x) h -
        fderiv ℝ (fun z ↦ gammaInChart cov x₀ z h v) (extChartAt I x₀ x) k +
        gamma cov x₀ x h (gamma cov x₀ x k v) - gamma cov x₀ x k (gamma cov x₀ x h v) := by
  have h₁ := coord_cov_cov_lift cov x₀ hx h k v
  have h₂ := coord_cov_cov_lift cov x₀ hx k h v
  simp only [coord] at h₁ h₂ ⊢
  unfold curv
  rw [mlieBracket_lift_const x₀ hx, map_zero, sub_zero, map_sub, h₁, h₂]
  abel

end ChartConnection
end Submission.Obl.constant_curvature_sphere
