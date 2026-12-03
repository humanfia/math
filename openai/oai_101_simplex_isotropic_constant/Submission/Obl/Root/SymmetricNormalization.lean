import Submission.Obl.Root.WeakAffineNormalization
import Submission.Lib.GaussianTransport.ScalarMatrixDerivative

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Lib.GaussianTransport

/-- The inverse-hazard expectation as a vector in the space of symmetric matrices. -/
noncomputable def symmetricNormalization {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    selfAdjoint (Matrix (Fin m) (Fin m) ℝ) :=
  ∫ x, (⟨cfc inverseGaussianHazard (coordinateJacobian (gradient φ) x), cfc_predicate _ _⟩ :
    selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) ∂stdGaussian (EuclideanSpace ℝ (Fin m))

lemma coe_symmetricNormalization {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (symmetricNormalization φ : Matrix (Fin m) (Fin m) ℝ) =
      ∫ x, cfc inverseGaussianHazard (coordinateJacobian (gradient φ) x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  exact ((selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)).subtypeₗᵢ.integral_comp_comm
    (fun x => (⟨cfc inverseGaussianHazard (coordinateJacobian (gradient φ) x), cfc_predicate _ _⟩ :
      selfAdjoint (Matrix (Fin m) (Fin m) ℝ)))).symm

lemma symmetricNormalization_eq_zero_iff {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    symmetricNormalization φ = 0 ↔
      (∫ x, cfc inverseGaussianHazard (coordinateJacobian (gradient φ) x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = 0 := by
  rw [← coe_symmetricNormalization]
  exact Subtype.ext_iff

lemma continuous_symmetricNormalization {m : ℕ} {T : Type*} [TopologicalSpace T]
    {φ : T → EuclideanSpace ℝ (Fin m) → ℝ}
    (h : Continuous (fun p => ∫ x, cfc inverseGaussianHazard
      (coordinateJacobian (gradient (φ p)) x) ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) :
    Continuous (fun p => symmetricNormalization (φ p)) := by
  apply continuous_induced_rng.2
  simpa only [Function.comp_def, coe_symmetricNormalization] using h

lemma symmetricNormalization_of_constant_jacobian {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {J : selfAdjoint (Matrix (Fin m) (Fin m) ℝ)}
    (hJ : ∀ x, coordinateJacobian (gradient φ) x = (J : Matrix (Fin m) (Fin m) ℝ)) :
    symmetricNormalization φ = selfAdjointCFC inverseGaussianHazard J := by
  apply Subtype.ext
  rw [coe_symmetricNormalization]
  simp [hJ, selfAdjointCFC]

end Submission.Obl.Root
