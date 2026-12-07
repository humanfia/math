import Submission.Obl.Root.TransportEquationLimit
import Submission.Obl.Entropy__transport_covariance_completion.ChangeVariables
import Submission.Obl.Entropy__transport_covariance_completion.Injective

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- Positivity of the Jacobian and the Gaussian pushforward identity give the
pointwise logarithmic transport equation for a continuous target potential. -/
theorem transport_logdet_of_map {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ContDiff ℝ 1 F) (hV : Continuous V)
    (hpos : ∀ x, (coordinateJacobian F x).PosDef)
    (hmap : Measure.map F (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) (x) :
    Real.log (coordinateJacobian F x).det = V (F x) +
      Real.log (Submission.Obl.Entropy__transport_covariance_completion.gaussianDensity x) := by
  have hinj := Submission.Obl.Entropy__transport_covariance_completion.injective_of_posDef_jacobian
    (hF.differentiable one_ne_zero) (coordinateJacobian F) (fun _ _ _ => rfl) hpos
  have he := Submission.Obl.Entropy__transport_covariance_completion.transport_density_equation_measurable
    hF hinj (hV.neg.rexp.measurable) (fun _ => (Real.exp_pos _).le) hmap
  have hc : Continuous (fun y => |(fderiv ℝ F y).det| * Real.exp (-V (F y))) :=
    ((ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs).mul
      (hV.neg.rexp.comp hF.continuous)
  have hp := congrFun ((Continuous.ae_eq_iff_eq volume hc
    (Submission.Obl.Entropy__transport_covariance_completion.continuous_gaussianDensity m)).mp he) x
  rw [Submission.Obl.Entropy__transport_covariance_completion.derivative_det_eq F
    (coordinateJacobian F) (fun _ _ _ => rfl), abs_of_pos (hpos x).det_pos] at hp
  have hl := congrArg Real.log hp
  rw [Real.log_mul (hpos x).det_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
  linarith

/-- The Gaussian normalization expectation is continuous along smooth elliptic
transports whenever their maps and target potentials converge locally uniformly. -/
theorem normalization_expectation_of_map_limits
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin m) → ℝ} {Vn : α → EuclideanSpace ℝ (Fin m) → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hF : ContDiff ℝ 2 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hA : ∀ x, (coordinateJacobian F x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (Fn n) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a b)
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (Fn n) x) ⊆ Set.Icc a b)
    (hV : Continuous V) (hVn : ∀ n, Continuous (Vn n))
    (hFlim : TendstoLocallyUniformly Fn F l) (hVlim : TendstoLocallyUniformly Vn V l)
    (hmap : Measure.map F (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))))
    (hmapn : ∀ n, Measure.map (Fn n) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-Vn n x)))) :
    Tendsto (fun n => ∫ x,
      cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (coordinateJacobian (Fn n) x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l
      (𝓝 (∫ x,
        cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (coordinateJacobian F x)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  let U := fun x : EuclideanSpace ℝ (Fin m) =>
    -Real.log (Submission.Obl.Entropy__transport_covariance_completion.gaussianDensity x)
  have hU : Continuous U :=
    ((Submission.Obl.Entropy__transport_covariance_completion.continuous_gaussianDensity m).log
      (fun x => (Submission.Obl.Entropy__transport_covariance_completion.gaussianDensity_pos x).ne')).neg
  apply normalization_expectation_of_transport_equation ha hb hF hFn hA hC hAs hCs
    hU hV hFlim hVlim
  · intro x
    simpa only [U, sub_neg_eq_add] using
      transport_logdet_of_map (hF.of_le (by norm_num)) hV hA hmap x
  · intro n x
    simpa only [U, sub_neg_eq_add] using transport_logdet_of_map (hFn n) (hVn n) (hC n) (hmapn n) x

end Submission.Obl.Root
