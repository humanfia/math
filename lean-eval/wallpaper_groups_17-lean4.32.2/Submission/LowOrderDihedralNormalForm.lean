import Submission.DihedralMatrixNormalForm

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- Any normalized reflection can be put into the split or nonsplit basis. -/
theorem exists_canonicalReflection_basis
    (G : CrystallographicGroup 2)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    ∃ γ : SL(2, ℤ),
      (conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix ∨
        (conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix := by
  have hsReal :=
    normalizedPointGroup_real_det_eq_neg_one G s hs
  obtain ⟨δ, hδ⟩ :=
    normalizedPointGroup_reflection_exists_integralNormalForm
      G s hsReal
  refine ⟨δ⁻¹, ?_⟩
  change
    (↑δ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(normalizedIntegralPointGroupHom G s) :
            Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(δ⁻¹)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        splitIntegralReflectionMatrix ∨
      (↑δ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(normalizedIntegralPointGroupHom G s) :
            Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(δ⁻¹)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        nonsplitIntegralReflectionMatrix
  rw [inv_inv]
  exact hδ

/-- Conjugating the canonical half-turn by an integral basis change fixes it. -/
theorem conjugate_integralRotationTwoMatrix
    (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) *
          integralRotationTwoMatrix *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix := by
  have hrotation :
      integralRotationTwoMatrix =
        -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    decide
  rw [hrotation]
  calc
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * -1 *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        -((γ : Matrix (Fin 2) (Fin 2) ℤ) *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) := by
            noncomm_ring
    _ = -((↑(γ * γ⁻¹) : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [Matrix.SpecialLinearGroup.coe_mul]
    _ = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

/--
The order-two rotation remains canonical in the basis which normalizes its
reflection.
-/
theorem exists_orderTwo_canonicalRotationAndReflection
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r.1) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationTwoMatrix)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    ∃ γ : SL(2, ℤ),
      (conjugatedNormalizedIntegralPointGroupHom G γ r.1 :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationTwoMatrix ∧
      ((conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix ∨
        (conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix) := by
  obtain ⟨γ, hsShape⟩ :=
    exists_canonicalReflection_basis G s hs
  refine ⟨γ, ?_, hsShape⟩
  change
    (γ : Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(normalizedIntegralPointGroupHom G r.1) :
            Matrix (Fin 2) (Fin 2) ℤ) *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix
  rw [hrMatrix]
  exact conjugate_integralRotationTwoMatrix γ

end

end Submission.Catalogue
