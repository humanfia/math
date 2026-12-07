import Submission.Obl.constant_curvature_sphere.ChartMetric
import Submission.Obl.SphereFlow__conformal_surface_rounding
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.MetricJet

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

lemma gammaInChart_symmetric (htor : cov.torsion = 0) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (a b : E) :
    gammaInChart cov x₀ z a b = gammaInChart cov x₀ z b a := by
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ domain (I := I) x₀ := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz
  have hs (v : E) : MDifferentiableAt I I.tangent (T% (lift (I := I) x₀ (fun _ => v))) x :=
    ((contMDiffOn_lift_const x₀ v).contMDiffAt ((open_domain x₀).mem_nhds hx)).mdifferentiableAt
      (by simp)
  have ht := (cov.torsion_eq_zero_iff.mp htor) (hs a) (hs b)
  rw [mlieBracket_lift_const x₀ hx] at ht
  have he := sub_eq_zero.mp ht
  change gamma cov x₀ x a b = gamma cov x₀ x b a
  rw [gamma_apply cov x₀ hx, gamma_apply cov x₀ hx]
  exact congrArg ((triv (I := I) x₀).continuousLinearMapAt ℝ x) he

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
