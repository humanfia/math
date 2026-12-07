import Submission.Obl.Root.HermitianRepresentative
import Submission.Obl.Root.WeakJacobianBounds
import Submission.Obl.Root.WeakGaussianTransport
import Submission.Lib.GaussianTransport.GaussianMatrixInverse

/-! An everywhere measurable Hermitian inverse-hazard parameter for a weak
uniformly elliptic Lipschitz transport. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakParameterField

open Submission.Lib.GaussianTransport

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- The inverse-hazard field has a measurable, everywhere Hermitian and
essentially bounded representative with the exact a.e. derivative identity. -/
theorem exists_parameter {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {a b : ℝ} (ha : 0<a)
    (hJ : ∀ᵐ x ∂γ, (coordinateJacobian F x).PosDef ∧
      spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a b) :
    ∃ A : E → Mat, (∀ i j, Measurable (fun x => A x i j)) ∧
      (∀ x, (A x).IsHermitian) ∧ Integrable A γ ∧
      (∃ R : ℝ, 0<R ∧ ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R) ∧
      A=ᵐ[γ] (fun x => cfc inverseGaussianHazard (coordinateJacobian F x)) ∧
      ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (cfc gaussianHazard (A x))) x := by
  have hf : ContinuousOn inverseGaussianHazard (Set.Icc a b) :=
    continuousOn_inverseGaussianHazard.mono (fun t ht => ha.trans_le ht.1)
  have hJI : AEStronglyMeasurable (coordinateJacobian F) γ :=
    (stronglyMeasurable_coordinateJacobian F).aestronglyMeasurable
  have hparam := MeasuredSpectralIntegrability.integrable_cfc hJI hf
    (hJ.mono fun x hx => ⟨hx.1.isHermitian,hx.2⟩)
  obtain ⟨A,hAm,hAH,hAe⟩ := HermitianRepresentative.exists_measurable_hermitian
    hparam.aestronglyMeasurable
    (Eventually.of_forall fun x => (cfc_predicate _ _ :
      IsSelfAdjoint (cfc inverseGaussianHazard (coordinateJacobian F x))))
  refine ⟨A,hAm,hAH,hparam.congr (Filter.EventuallyEq.symm hAe),?_,hAe,?_⟩
  · obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine ⟨max R 0+1,by positivity,?_⟩
    filter_upwards [hJ,hAe] with x hx he
    have hn : ‖cfc inverseGaussianHazard (coordinateJacobian F x)‖ ≤ max R 0 :=
      norm_cfc_le (le_max_right _ _) (fun t ht => (hR t (hx.2 ht)).trans (le_max_left _ _))
    intro i j
    rw [he]
    exact (matrix_entry_le_opNorm _ i j).trans (hn.trans (by linarith))
  · filter_upwards [hJ,hAe,
      WeakGaussianTransport.gaussian_absolutelyContinuous.ae_le hF.ae_differentiableAt] with x hx he hd
    rw [he,cfc_gaussianHazard_inverseGaussianHazard hx.1,← fderiv_eq_coordinateJacobian]
    exact hd.hasFDerivAt

end Submission.Obl.Root.WeakParameterField
