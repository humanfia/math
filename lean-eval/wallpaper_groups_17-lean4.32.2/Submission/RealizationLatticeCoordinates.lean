import Submission.AffineInvariants

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/--
Membership in the intrinsic translation lattice of a concrete realization is
equivalent to integral standard coordinates.
-/
theorem coordinates_mem_standardLattice_iff
    (R : EuclideanCocycleRealization P) (v : E 2) :
    R.coordinates v ∈ standardLattice 2 ↔
      v ∈ translationLattice R.extensionSubgroup := by
  rw [R.translationLattice_extensionSubgroup]
  exact
    (basisChange_mem_basisLattice_iff
      R.basis (standardBasis 2) v).symm

/-- In coordinates, a realized point-group element acts by its integral matrix. -/
theorem coordinates_linear_matrix
    (R : EuclideanCocycleRealization P) (A : P) (v : E 2) :
    R.coordinates (R.linear A v) =
      integralMatrixLinearMap
        (R.cocycle.matrix A : Matrix (Fin 2) (Fin 2) ℤ)
        (R.coordinates v) := by
  exact R.coordinates_linear A v

/--
The determinant of a realized linear isometry is the real cast of the
determinant of its integral coordinate matrix.
-/
theorem linear_det_eq_matrix_det
    (R : EuclideanCocycleRealization P) (A : P) :
    (((Matrix.GeneralLinearGroup.det (R.cocycle.matrix A) : ℤˣ) : ℤ) : ℝ) =
      LinearMap.det
        ((R.linear A).toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
  let M := R.cocycle.matrix A
  calc
    (((Matrix.GeneralLinearGroup.det M : ℤˣ) : ℤ) : ℝ) =
        Matrix.det
          ((↑M : Matrix (Fin 2) (Fin 2) ℤ).map
            (Int.castRingHom ℝ)) := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using
        ((Int.castRingHom ℝ).map_det
          (↑M : Matrix (Fin 2) (Fin 2) ℤ))
    _ = LinearMap.det
          (integralGeneralLinearEquiv M : E 2 →ₗ[ℝ] E 2) := by
      rw [← LinearMap.det_toMatrix (standardBasis 2)]
      congr 1
      simp [integralGeneralLinearEquiv, integralMatrixLinearMap]
    _ = LinearMap.det
          ((R.coordinates : E 2 ≃ₗ[ℝ] E 2) *
              (R.linear A).toLinearEquiv *
            (R.coordinates : E 2 ≃ₗ[ℝ] E 2)⁻¹ :
            E 2 →ₗ[ℝ] E 2) := by
      have h :=
        congrArg LinearEquiv.toLinearMap
          (R.coordinate_linear A)
      simpa [M, coordinates] using
        congrArg LinearMap.det h.symm
    _ = LinearMap.det
          ((R.linear A).toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
      change
        LinearMap.det
            ((R.coordinates : E 2 →ₗ[ℝ] E 2) ∘ₗ
              ((R.linear A).toLinearEquiv : E 2 →ₗ[ℝ] E 2) ∘ₗ
                (R.coordinates.symm : E 2 →ₗ[ℝ] E 2)) =
          _
      exact
        LinearMap.det_conj
          ((R.linear A).toLinearEquiv : E 2 →ₗ[ℝ] E 2)
          R.coordinates

/-- Unit-valued determinant version of `linear_det_eq_matrix_det`. -/
theorem linearEquiv_det_eq_neg_one_iff_matrix_det
    (R : EuclideanCocycleRealization P) (A : P) :
    LinearEquiv.det (R.linear A).toLinearEquiv = -1 ↔
      ((Matrix.GeneralLinearGroup.det (R.cocycle.matrix A) : ℤˣ) : ℤ) =
        -1 := by
  constructor
  · intro h
    have hreal :
        LinearMap.det
            ((R.linear A).toLinearEquiv : E 2 →ₗ[ℝ] E 2) =
          -1 := by
      simpa using congrArg Units.val h
    have hcast :
        ((((Matrix.GeneralLinearGroup.det
            (R.cocycle.matrix A) : ℤˣ) : ℤ) : ℝ)) = -1 :=
      (R.linear_det_eq_matrix_det A).trans hreal
    exact_mod_cast hcast
  · intro h
    apply Units.ext
    rw [LinearEquiv.coe_det]
    change
      LinearMap.det
          ((R.linear A).toLinearEquiv : E 2 →ₗ[ℝ] E 2) =
        -1
    rw [← R.linear_det_eq_matrix_det A]
    exact_mod_cast h

end EuclideanCocycleRealization

end

end Submission.Catalogue
