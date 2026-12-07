import Submission.Obl.Root.LocalJacobianLimit
import Submission.Obl.Root.NormalizationLTwo

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- Continuity of the Gaussian normalization expectation from locally uniform
convergence of the transport maps and Jacobian log determinants. -/
theorem normalization_expectation_of_locallyUniform
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hF : ContDiff ℝ 1 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hA : ∀ x, (coordinateJacobian F x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (Fn n) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a b)
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (Fn n) x) ⊆ Set.Icc a b)
    (hAb : ∀ x i j, |coordinateJacobian F x i j| ≤ R)
    (hCb : ∀ n x i j, |coordinateJacobian (Fn n) x i j| ≤ R)
    (hInv : ∀ i j, ContDiff ℝ 1 (fun x => (coordinateJacobian F x)⁻¹ i j))
    (hlim : TendstoLocallyUniformly Fn F l)
    (hlog : TendstoLocallyUniformly
      (fun n x => Real.log (coordinateJacobian (Fn n) x).det)
      (fun x => Real.log (coordinateJacobian F x).det) l) :
    Tendsto (fun n => ∫ x,
      cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (coordinateJacobian (Fn n) x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l
      (𝓝 (∫ x,
        cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (coordinateJacobian F x)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  exact normalization_expectation_of_local_LTwo ha
    (fun x => (hA x).isHermitian) (fun n x => (hC n x).isHermitian)
    (continuous_coordinateJacobian hF) (fun n => continuous_coordinateJacobian (hFn n))
    hAs hCs hAb hCb (fun r =>
      local_jacobian_LTwo_of_locallyUniform ha hb hF hFn hA hC hAs hCs hInv hlim hlog r)

end Submission.Obl.Root
