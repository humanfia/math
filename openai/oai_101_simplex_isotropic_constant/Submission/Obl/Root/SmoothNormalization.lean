import Submission.Obl.Root.CutoffNormalization
import Submission.Obl.Root.JacobianRegularity
import Submission.Obl.Root.MatrixSpectralNorm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- For smooth transports, ellipticity and locally uniform convergence of maps
and log determinants suffice for continuity of the Gaussian normalization map. -/
theorem normalization_expectation_of_locallyUniform_smooth
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hF : ContDiff ℝ 2 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hA : ∀ x, (coordinateJacobian F x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (Fn n) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a b)
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (Fn n) x) ⊆ Set.Icc a b)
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
  exact normalization_expectation_of_locallyUniform ha hb (hF.of_le (by norm_num)) hFn hA hC hAs hCs
    (fun x => matrix_entries_le_of_positive_spectrum (hA x).isHermitian ha hb (hAs x))
    (fun n x => matrix_entries_le_of_positive_spectrum (hC n x).isHermitian ha hb (hCs n x))
    (contDiff_inverseJacobian_entries hF hA) hlim hlog

end Submission.Obl.Root
