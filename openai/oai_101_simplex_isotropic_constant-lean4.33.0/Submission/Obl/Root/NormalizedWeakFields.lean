import Submission.Obl.Root.NormalizedWeakTransport

/-! Canonical Jacobian and moment identities for normalized weak transports. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root.NormalizedWeakTransport

open Submission.Lib.GaussianTransport

variable {m : ℕ} {V : EuclideanSpace ℝ (Fin m) → ℝ} (T : NormalizedWeakTransport V)
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma jacobian_ae_eq :
    coordinateJacobian (gradient T.potential)=ᵐ[γ] (fun x => cfc gaussianHazard (T.parameter x)) := by
  filter_upwards [T.derivative] with x hx
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  exact (fderiv_eq_coordinateJacobian (gradient T.potential) x).symm.trans hx.fderiv

lemma parameter_ae_eq : T.parameter=ᵐ[γ]
    (fun x => cfc inverseGaussianHazard (coordinateJacobian (gradient T.potential) x)) := by
  filter_upwards [T.jacobian_ae_eq] with x hx
  rw [hx,cfc_inverseGaussianHazard_gaussianHazard (T.hermitian x)]

lemma mean_entry_zero (i j : Fin m) : (∫ x, T.parameter x i j ∂γ)=0 := by
  have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) T.mean_zero
  simpa only [matrix_integral_apply T.integrable i j,Matrix.zero_apply] using hh

end Submission.Obl.Root.NormalizedWeakTransport
