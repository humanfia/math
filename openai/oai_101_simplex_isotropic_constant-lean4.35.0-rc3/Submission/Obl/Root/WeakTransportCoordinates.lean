import Submission.Obl.Root.WeakTransportDifferentiation
import Submission.Obl.Root.TransportedScore
import Submission.Obl.Entropy__transport_finite_jacobian_energy.ChainRule

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

open GaussianH1Duality

lemma matrix_clm_basis_entry (J : Mat) (r i : Fin m) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) J (e r)) i=J i r := by
  simp [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct]

lemma clm_matrix_basis (L : E →L[ℝ] ℝ) (J : Mat) (r : Fin m) :
    L (Matrix.toEuclideanCLM (𝕜 := ℝ) J (e r))=∑ k, L (e k)*J k r := by
  rw [Submission.Obl.Entropy__transport_finite_jacobian_energy.clm_apply_basis]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Submission.Obl.Entropy__transport_finite_jacobian_energy.basisVector,
    matrix_clm_basis_entry,smul_eq_mul,mul_comm]

set_option synthInstance.maxHeartbeats 200000 in
lemma lipschitz_map_weak_jacobian {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {J : E → Mat}
    (hJ : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x) (i : Fin m) :
    HasWeakGradient (fun x => F x i) (fun r x => J x i r) := by
  have hL := (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitz.comp hF
  have hh := hasWeakGradient_of_locallyLipschitz hL.locallyLipschitz
  apply hasWeakGradient_congr_ae hh Filter.EventuallyEq.rfl
  intro r
  filter_upwards [hJ] with x hx
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hx
  rw [hd.fderiv]
  exact matrix_clm_basis_entry (J x) r i

/-- The derivative of the transported score is the Hessian times the Jacobian. -/
lemma scoreDerivative_matrix {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (F : E → E) (J : E → Mat) (x : E) (r k : Fin m) :
    TransportedScore.scoreDerivative V F J r k x=
      ∑ u, fderiv ℝ (fderiv ℝ V) (F x) (e k) (e u)*J x u r := by
  unfold TransportedScore.scoreDerivative
  rw [hV.contDiffAt.isSymmSndFDerivAt (by simp)]
  exact clm_matrix_basis (fderiv ℝ (fderiv ℝ V) (F x) (e k)) (J x) r

end Submission.Obl.Root
