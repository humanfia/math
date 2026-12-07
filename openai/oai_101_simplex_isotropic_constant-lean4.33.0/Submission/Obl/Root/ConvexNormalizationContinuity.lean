import Submission.Obl.Root.TransportStability
import Submission.Obl.Root.TransportEquationOfMap
import Submission.Obl.Root.JacobianLipschitz

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- The normalization expectation is continuous under convergence of the target
potentials and densities. Uniform ellipticity supplies compactness of the
convex-gradient transports, and Fenchel duality identifies every limit. -/
theorem normalization_expectation_of_convex_transports
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → EuclideanSpace ℝ (Fin m) → ℝ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V : EuclideanSpace ℝ (Fin m) → ℝ} {Vn : α → EuclideanSpace ℝ (Fin m) → ℝ}
    {a M : ℝ} {b : ℝ≥0} (ha : 0 < a)
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : ∀ n, ConvexOn ℝ Set.univ (φ n)) (hcψ : ConvexOn ℝ Set.univ ψ)
    (hF : ContDiff ℝ 2 (gradient ψ)) (hFn : ∀ n, ContDiff ℝ 1 (gradient (φ n)))
    (hA : ∀ x, (coordinateJacobian (gradient ψ) x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (gradient (φ n)) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian (gradient ψ) x) ⊆ Set.Icc a (b : ℝ))
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (gradient (φ n)) x) ⊆ Set.Icc a (b : ℝ))
    (hV : Continuous V) (hVn : ∀ n, Continuous (Vn n))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ M)
    (hi : Integrable (fun x => Real.exp (-V x)) volume)
    (hin : ∀ n, Integrable (fun x => Real.exp (-Vn n x)) volume)
    (hL1 : Tendsto (fun n => ∫ x, |Real.exp (-Vn n x) - Real.exp (-V x)|) l (𝓝 0))
    (hVlim : TendstoLocallyUniformly Vn V l)
    (hmap : Measure.map (gradient ψ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))))
    (hmapn : ∀ n, Measure.map (gradient (φ n)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-Vn n x)))) :
    Tendsto (fun n => ∫ x,
      cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient (φ n)) x) ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient ψ) x) ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  have hLip := lipschitz_of_jacobian_spectrum ha (hF.differentiable (by norm_num))
    (fun x => (hA x).isHermitian) hAs
  have hLipn (n) := lipschitz_of_jacobian_spectrum ha ((hFn n).differentiable one_ne_zero)
    (fun x => (hC n x).isHermitian) (hCs n)
  have hFlim := locallyUniform_convex_transport hφ hψ hcφ hcψ hLipn hLip hmean
    (fun _ _ => (Real.exp_pos _).le) hin (fun _ => (Real.exp_pos _).le) hi hL1 hmapn hmap
  exact normalization_expectation_of_map_limits ha b.coe_nonneg hF hFn hA hC hAs hCs
    hV hVn hFlim hVlim hmap hmapn

end Submission.Obl.Root
