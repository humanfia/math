import Submission.CoordinateTorus

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- Real linear realization respects multiplication of integer matrices. -/
theorem integralMatrixLinearMap_mul
    (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    integralMatrixLinearMap (M * N) =
      (integralMatrixLinearMap M).comp
        (integralMatrixLinearMap N) := by
  apply
    (LinearMap.toMatrix
      (standardBasis 2) (standardBasis 2)).injective
  rw [LinearMap.toMatrix_comp
    (standardBasis 2) (standardBasis 2) (standardBasis 2)]
  simp only [integralMatrixLinearMap, LinearMap.toMatrix_toLin]
  ext i j
  simp [Matrix.mul_apply]

/-- The identity integer matrix realizes the identity real linear map. -/
@[simp]
theorem integralMatrixLinearMap_one :
    integralMatrixLinearMap
        (1 : Matrix (Fin 2) (Fin 2) ℤ) =
      LinearMap.id := by
  apply
    (LinearMap.toMatrix
      (standardBasis 2) (standardBasis 2)).injective
  simp [integralMatrixLinearMap]

/-- A unimodular integer matrix realizes an invertible real linear map. -/
def integralGeneralLinearEquiv
    (A : GL (Fin 2) ℤ) : E 2 ≃ₗ[ℝ] E 2 where
  toLinearMap :=
    integralMatrixLinearMap
      (A : Matrix (Fin 2) (Fin 2) ℤ)
  invFun v :=
    integralMatrixLinearMap
      (↑A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) v
  left_inv v := by
    change
      integralMatrixLinearMap
          (↑A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
          (integralMatrixLinearMap
            (A : Matrix (Fin 2) (Fin 2) ℤ) v) = v
    rw [← LinearMap.comp_apply, ← integralMatrixLinearMap_mul,
      ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
      GeneralLinearGroup.coe_one, integralMatrixLinearMap_one]
    rfl
  right_inv v := by
    change
      integralMatrixLinearMap
          (A : Matrix (Fin 2) (Fin 2) ℤ)
          (integralMatrixLinearMap
            (↑A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) v) = v
    rw [← LinearMap.comp_apply, ← integralMatrixLinearMap_mul,
      ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one, integralMatrixLinearMap_one]
    rfl

/-- Real realization is a homomorphism from the integral general linear group. -/
def integralGeneralLinearEquivHom :
    GL (Fin 2) ℤ →* (E 2 ≃ₗ[ℝ] E 2) where
  toFun := integralGeneralLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change
      integralMatrixLinearMap
          (1 : Matrix (Fin 2) (Fin 2) ℤ) v = v
    rw [integralMatrixLinearMap_one]
    rfl
  map_mul' A B := by
    apply LinearEquiv.ext
    intro v
    change
      integralMatrixLinearMap
          ((A * B : GL (Fin 2) ℤ) :
            Matrix (Fin 2) (Fin 2) ℤ) v =
        integralMatrixLinearMap
          (A : Matrix (Fin 2) (Fin 2) ℤ)
          (integralMatrixLinearMap
            (B : Matrix (Fin 2) (Fin 2) ℤ) v)
    rw [GeneralLinearGroup.coe_mul, integralMatrixLinearMap_mul]
    rfl

@[simp]
theorem integralGeneralLinearEquivHom_apply
    (A : GL (Fin 2) ℤ) :
    integralGeneralLinearEquivHom A =
      integralGeneralLinearEquiv A :=
  rfl

/-- The integer-matrix action on the torus respects matrix multiplication. -/
theorem integralMatrixTorusMap_mul
    (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    integralMatrixTorusMap (M * N) =
      (integralMatrixTorusMap M).comp
        (integralMatrixTorusMap N) := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨v, rfl⟩ :=
    QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup t
  change
    standardTorusMk 2 (integralMatrixLinearMap (M * N) v) =
      standardTorusMk 2
        (integralMatrixLinearMap M (integralMatrixLinearMap N v))
  rw [integralMatrixLinearMap_mul]
  rfl

/-- The identity integer matrix acts identically on the standard torus. -/
@[simp]
theorem integralMatrixTorusMap_one :
    integralMatrixTorusMap
        (1 : Matrix (Fin 2) (Fin 2) ℤ) =
      AddMonoidHom.id (standardTorus 2) := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨v, rfl⟩ :=
    QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup t
  change
    standardTorusMk 2
        (integralMatrixLinearMap
          (1 : Matrix (Fin 2) (Fin 2) ℤ) v) =
      standardTorusMk 2 v
  have hone :
      integralMatrixLinearMap
          (1 : Matrix (Fin 2) (Fin 2) ℤ) =
        LinearMap.id := by
    apply
      (LinearMap.toMatrix
        (standardBasis 2) (standardBasis 2)).injective
    simp [integralMatrixLinearMap]
  rw [hone]
  rfl

/-- A special-linear integer matrix acts as an automorphism of the standard torus. -/
def specialLinearTorusEquiv (γ : SL(2, ℤ)) :
    standardTorus 2 ≃+ standardTorus 2 where
  toFun := integralMatrixTorusMap (γ : Matrix (Fin 2) (Fin 2) ℤ)
  invFun := integralMatrixTorusMap (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
  map_add' := map_add _
  left_inv t := by
    have hmatrix :
        (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    have hmul :=
      DFunLike.congr_fun
        (integralMatrixTorusMap_mul
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
          (γ : Matrix (Fin 2) (Fin 2) ℤ)) t
    rw [hmatrix, integralMatrixTorusMap_one] at hmul
    exact hmul.symm
  right_inv t := by
    have hmatrix :
        (γ : Matrix (Fin 2) (Fin 2) ℤ) *
            (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    have hmul :=
      DFunLike.congr_fun
        (integralMatrixTorusMap_mul
          (γ : Matrix (Fin 2) (Fin 2) ℤ)
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) t
    rw [hmatrix, integralMatrixTorusMap_one] at hmul
    exact hmul.symm

@[simp]
theorem specialLinearTorusEquiv_apply
    (γ : SL(2, ℤ)) (t : standardTorus 2) :
    specialLinearTorusEquiv γ t =
      integralMatrixTorusMap
        (γ : Matrix (Fin 2) (Fin 2) ℤ) t :=
  rfl

/--
Conjugating a matrix by an integral basis change transports its torus fixed
points by the same basis change.
-/
theorem integralMatrixTorus_fixed_transport
    (γ : SL(2, ℤ))
    (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hconj :
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        B)
    (t : standardTorus 2)
    (hfix : integralMatrixTorusMap A t = t) :
    integralMatrixTorusMap B (specialLinearTorusEquiv γ t) =
      specialLinearTorusEquiv γ t := by
  have hmatrix :
      (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
          (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hBU :
      B * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
    calc
      B * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
            (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) * γ := by
              rw [hconj]
      _ = (γ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
            rw [Matrix.mul_assoc, hmatrix, Matrix.mul_one]
  change
    integralMatrixTorusMap B
        (integralMatrixTorusMap
          (γ : Matrix (Fin 2) (Fin 2) ℤ) t) =
      integralMatrixTorusMap
        (γ : Matrix (Fin 2) (Fin 2) ℤ) t
  calc
    _ = integralMatrixTorusMap
          (B * (γ : Matrix (Fin 2) (Fin 2) ℤ)) t := by
        symm
        exact
          DFunLike.congr_fun
            (integralMatrixTorusMap_mul B γ) t
    _ = integralMatrixTorusMap
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A) t := by
        rw [hBU]
    _ = integralMatrixTorusMap
          (γ : Matrix (Fin 2) (Fin 2) ℤ)
          (integralMatrixTorusMap A t) :=
        DFunLike.congr_fun (integralMatrixTorusMap_mul γ A) t
    _ = integralMatrixTorusMap
          (γ : Matrix (Fin 2) (Fin 2) ℤ) t := by
        rw [hfix]

/--
The abstract normalized point-group action agrees with the action of its
integral matrix representation.
-/
theorem normalizedPointGroupTorusMap_eq_integralMatrix
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    normalizedPointGroupTorusMap G A =
      integralMatrixTorusMap
        (↑(normalizedIntegralPointGroupHom G A) :
          Matrix (Fin 2) (Fin 2) ℤ) := by
  have hlinear :
      (A.1 : E 2 →ₗ[ℝ] E 2) =
        integralMatrixLinearMap
          (↑(normalizedIntegralPointGroupHom G A) :
            Matrix (Fin 2) (Fin 2) ℤ) := by
    apply
      (LinearMap.toMatrix
        (standardBasis 2) (standardBasis 2)).injective
    simpa [integralMatrixLinearMap] using
      (normalizedIntegralPointGroupHom_matrix_cast G A).symm
  apply AddMonoidHom.ext
  intro t
  obtain ⟨v, rfl⟩ :=
    QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup t
  change
    standardTorusMk 2 (A.1 v) =
      standardTorusMk 2
        (integralMatrixLinearMap
          (↑(normalizedIntegralPointGroupHom G A) :
            Matrix (Fin 2) (Fin 2) ℤ) v)
  exact
    congrArg (standardTorusMk 2)
      (DFunLike.congr_fun hlinear v)

/--
The ambient normalized real linear equivalence is the real realization of
its integral matrix.
-/
theorem normalizedPointGroup_eq_integralGeneralLinearEquiv
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    A.1 =
      integralGeneralLinearEquiv
        (normalizedIntegralPointGroupHom G A) := by
  apply LinearEquiv.ext
  intro v
  have hlinear :
      (A.1 : E 2 →ₗ[ℝ] E 2) =
        integralMatrixLinearMap
          (↑(normalizedIntegralPointGroupHom G A) :
            Matrix (Fin 2) (Fin 2) ℤ) := by
    apply
      (LinearMap.toMatrix
        (standardBasis 2) (standardBasis 2)).injective
    simpa [integralMatrixLinearMap] using
      (normalizedIntegralPointGroupHom_matrix_cast G A).symm
  exact DFunLike.congr_fun hlinear v

end

end Submission.Catalogue
