import Submission.Obl.Root.GaussianWeakEnergy
import Submission.Obl.Root.LipschitzDensity

/-! The weak Gaussian energy estimate directly from the transport law. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakJacobianEnergy

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

set_option synthInstance.maxHeartbeats 200000 in
/-- The Gaussian logarithmic transport equation for a Lipschitz homeomorphism. -/
theorem gaussian_log_equation (F : E ≃ₜ E) {K : NNReal} (hF : LipschitzWith K F)
    {V : E → ℝ} (hV : Continuous V)
    (hlaw : Measure.map F γ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat} (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧ (J x).PosDef) :
    ∀ᵐ x ∂volume, Real.log (J x).det =
      V (F x)-‖x‖^2/2-(m:ℝ)*Real.log (2*Real.pi)/2 := by
  let ρ : E → ℝ := Submission.Obl.Entropy__transport_covariance_completion.gaussianDensity
  have hρ : Measurable ρ :=
    (Submission.Obl.Entropy__transport_covariance_completion.continuous_gaussianDensity m).measurable
  have hρpos : ∀ x, 0 < ρ x :=
    Submission.Obl.Entropy__transport_covariance_completion.gaussianDensity_pos
  have hρlaw : Measure.map F (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by
    rw [← Submission.Obl.Entropy__transport_covariance_completion.stdGaussian_eq_withDensity]
    exact hlaw
  have hh := LipschitzChangeVariables.log_density_eq_log_jacobian_add F hF volume
    hρ hV.neg.rexp.measurable hρpos (fun x => Real.exp_pos (-V x)) hρlaw
  filter_upwards [hh,hJ] with x hx hj
  have hdet : (fderiv ℝ F x).det = (J x).det := by
    rw [hj.1.fderiv]
    exact LinearMap.det_toLpLin 2 (J x)
  rw [hdet, abs_of_pos hj.2.det_pos, Real.log_exp] at hx
  simp only [Pi.neg_apply] at hx
  have hlog := Submission.Obl.Entropy__transport_covariance_completion.log_gaussianDensity x
  change Real.log (ρ x) = _ at hlog
  linarith [hx.2]

/-- Every bi-Lipschitz Gaussian transport with a positive Jacobian floor and
bounded Jacobian has the finite-difference energy estimate. The density law
supplies the transport equation; no C1 regularity of the transport is used. -/
theorem gaussian_finite_difference_energy_of_law (F : E ≃ₜ E) {K D B : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hVc : ConvexOn ℝ univ V)
    (hDV : LipschitzWith B (fderiv ℝ V))
    (hlaw : Measure.map F γ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat} (hJm : AEStronglyMeasurable J volume)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1 : Mat) ≤ J x ∧ ‖J x‖ ≤ L) (h : E) :
    Integrable (fun x => frobSq (J (x+h)-J x)) γ ∧
    (∫ x, frobSq (J (x+h)-J x) ∂γ) ≤
      2*(1+(m:ℝ)*(c⁻¹*L))*((m:ℝ)*L)^2*‖h‖^2 := by
  exact gaussian_finite_difference_energy F hF hFi hV hVc hDV hlaw hJm hc hL hJ
    (gaussian_log_equation F hF hV.continuous hlaw (hJ.mono fun _ hx => ⟨hx.1,hx.2.1⟩)) h

end Submission.Obl.Root.WeakJacobianEnergy
