import Submission.NormalizedDihedral

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The normalized integral point-group representation after an `SL(2,ℤ)` basis change. -/
def conjugatedNormalizedIntegralPointGroupHom
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ)) :
    (normalizedLinearPartHom G).range →* GL (Fin 2) ℤ :=
  IntegralTorusCocycle.conjugateMatrixHom γ
    (normalizedIntegralPointGroupHom G)

/-- Matrix inversion is determined by a displayed inverse matrix. -/
theorem generalLinearGroup_inv_matrix_eq
    (U : GL (Fin 2) ℤ)
    (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (hU : (U : Matrix (Fin 2) (Fin 2) ℤ) = M)
    (hMN : M * N = 1) :
    (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = N := by
  have hcancel :
      (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
          (U : Matrix (Fin 2) (Fin 2) ℤ) =
        1 :=
    by
      simpa only [GeneralLinearGroup.coe_mul,
        GeneralLinearGroup.coe_one] using
        congrArg
          (fun V : GL (Fin 2) ℤ =>
            (V : Matrix (Fin 2) (Fin 2) ℤ))
          (inv_mul_cancel U)
  calc
    (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * 1 := by
          rw [Matrix.mul_one]
    _ = (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * (M * N) := by
          rw [hMN]
    _ = ((↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * M) * N := by
          rw [Matrix.mul_assoc]
    _ = 1 * N := by rw [← hU, hcancel]
    _ = N := Matrix.one_mul N

/-- Conjugating an integral reflection by an `SL(2,ℤ)` matrix preserves determinant `-1`. -/
theorem conjugatedNormalizedIntegralPointGroupHom_det_eq_neg_one
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ))
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    ((conjugatedNormalizedIntegralPointGroupHom G γ s :
        GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have hsReal :=
    normalizedPointGroup_real_det_eq_neg_one G s hs
  have hsMatrix :=
    normalizedIntegralPointGroupHom_det_eq_neg_one G s hsReal
  change
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) *
      (↑(normalizedIntegralPointGroupHom G s) :
        Matrix (Fin 2) (Fin 2) ℤ) *
      (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)).det = -1
  rw [Matrix.det_mul, Matrix.det_mul, γ.property, (γ⁻¹).property,
    hsMatrix]
  norm_num

/-- The reflection-rotation relation after an integral coordinate conjugation. -/
theorem conjugatedNormalizedIntegralPointGroupHom_reflection_relation
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ))
    (r s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1)
    (hr : normalizedIntegralPointGroupDet G r = 1) :
    (conjugatedNormalizedIntegralPointGroupHom G γ s :
        Matrix (Fin 2) (Fin 2) ℤ) *
        (conjugatedNormalizedIntegralPointGroupHom G γ r :
          Matrix (Fin 2) (Fin 2) ℤ) =
      (conjugatedNormalizedIntegralPointGroupHom G γ r⁻¹ :
        Matrix (Fin 2) (Fin 2) ℤ) *
        (conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) := by
  have hconj :=
    normalizedPointGroup_reflection_conj G s r hs hr
  have hrel : s * r = r⁻¹ * s := by
    calc
      s * r = (s * r * s⁻¹) * s := by group
      _ = r⁻¹ * s := by rw [hconj]
  have hmap :=
    congrArg (conjugatedNormalizedIntegralPointGroupHom G γ) hrel
  have hmatrix :=
    congrArg
      (fun V : GL (Fin 2) ℤ =>
        (V : Matrix (Fin 2) (Fin 2) ℤ))
      hmap
  simpa only [map_mul, GeneralLinearGroup.coe_mul] using hmatrix

/-- Multiplying a reflection by the inverse of a rotation power removes that power. -/
theorem conjugatedMatrix_rotationAdjustedReflection
    {P : Type*} [Group P]
    (ρ : P →* GL (Fin 2) ℤ)
    (r s : P) (J R : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ)
    (hr : (ρ r : Matrix (Fin 2) (Fin 2) ℤ) = R)
    (hs :
      (ρ s : Matrix (Fin 2) (Fin 2) ℤ) = J * R ^ k) :
    (ρ (s * (r ^ k)⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) = J := by
  have hrpow :
      (ρ (r ^ k) : Matrix (Fin 2) (Fin 2) ℤ) = R ^ k := by
    simp [map_pow, hr]
  have hcancel :
      (ρ (r ^ k) : Matrix (Fin 2) (Fin 2) ℤ) *
          (↑(ρ (r ^ k))⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        1 :=
    by
      simpa only [GeneralLinearGroup.coe_mul,
        GeneralLinearGroup.coe_one] using
        congrArg
          (fun V : GL (Fin 2) ℤ =>
            (V : Matrix (Fin 2) (Fin 2) ℤ))
          (mul_inv_cancel (ρ (r ^ k)))
  rw [map_mul, map_inv, GeneralLinearGroup.coe_mul]
  calc
    _ = (J * (ρ (r ^ k) : Matrix (Fin 2) (Fin 2) ℤ)) *
          (↑(ρ (r ^ k))⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [hs, hrpow]
    _ = J *
          ((ρ (r ^ k) : Matrix (Fin 2) (Fin 2) ℤ) *
            (↑(ρ (r ^ k))⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) := by
        rw [Matrix.mul_assoc]
    _ = J := by rw [hcancel, Matrix.mul_one]

/-- Rotation adjustment preserves integral determinant `-1`. -/
theorem rotationAdjustedReflection_det_eq_neg_one
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1)
    (k : ℕ) :
    normalizedIntegralPointGroupDet G (s * (r.1 ^ k)⁻¹) = -1 := by
  rw [map_mul, map_inv, hs, map_pow, r.property]
  norm_num

/-- Relative to a canonical quarter-turn, choose the split reflection generator. -/
theorem exists_orderFour_canonicalReflection
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ))
    (r : normalizedIntegralOrientationPointGroup G)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1)
    (hrMatrix :
      (conjugatedNormalizedIntegralPointGroupHom G γ r.1 :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationFourMatrix) :
    ∃ s' : (normalizedLinearPartHom G).range,
      normalizedIntegralPointGroupDet G s' = -1 ∧
      (conjugatedNormalizedIntegralPointGroupHom G γ s' :
        Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix := by
  let ρ := conjugatedNormalizedIntegralPointGroupHom G γ
  let F : Matrix (Fin 2) (Fin 2) ℤ := ρ s
  have hdetF : F.det = -1 :=
    conjugatedNormalizedIntegralPointGroupHom_det_eq_neg_one G γ s hs
  have hrel :=
    conjugatedNormalizedIntegralPointGroupHom_reflection_relation
      G γ r.1 s hs r.property
  have hrInv :
      (ρ r.1⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationFourInverseMatrix := by
    rw [map_inv]
    apply
      generalLinearGroup_inv_matrix_eq
        (ρ r.1) integralRotationFourMatrix
          integralRotationFourInverseMatrix hrMatrix
    decide
  have hFmem : F ∈ squareReflectionCandidates := by
    apply integralOrderFour_reflection_mem_candidates F hdetF
    simpa only [F, ρ, hrMatrix, hrInv] using hrel
  obtain ⟨k, hk⟩ :=
    (mem_squareReflectionCandidates_iff F).mp hFmem
  let s' : (normalizedLinearPartHom G).range :=
    s * (r.1 ^ (k : ℕ))⁻¹
  refine ⟨s', rotationAdjustedReflection_det_eq_neg_one
    G r s hs (k : ℕ), ?_⟩
  apply
    conjugatedMatrix_rotationAdjustedReflection
      ρ r.1 s splitIntegralReflectionMatrix
        integralRotationFourMatrix (k : ℕ) hrMatrix
  exact hk

/-- Relative to a canonical sixth-turn, choose the nonsplit reflection generator. -/
theorem exists_orderSix_canonicalReflection
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ))
    (r : normalizedIntegralOrientationPointGroup G)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1)
    (hrMatrix :
      (conjugatedNormalizedIntegralPointGroupHom G γ r.1 :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationSixMatrix) :
    ∃ s' : (normalizedLinearPartHom G).range,
      normalizedIntegralPointGroupDet G s' = -1 ∧
      (conjugatedNormalizedIntegralPointGroupHom G γ s' :
        Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix := by
  let ρ := conjugatedNormalizedIntegralPointGroupHom G γ
  let F : Matrix (Fin 2) (Fin 2) ℤ := ρ s
  have hdetF : F.det = -1 :=
    conjugatedNormalizedIntegralPointGroupHom_det_eq_neg_one G γ s hs
  have hrel :=
    conjugatedNormalizedIntegralPointGroupHom_reflection_relation
      G γ r.1 s hs r.property
  have hrInv :
      (ρ r.1⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationSixInverseMatrix := by
    rw [map_inv]
    apply
      generalLinearGroup_inv_matrix_eq
        (ρ r.1) integralRotationSixMatrix
          integralRotationSixInverseMatrix hrMatrix
    decide
  have hFmem : F ∈ hexagonalReflectionCandidates := by
    apply integralOrderSix_reflection_mem_candidates F hdetF
    simpa only [F, ρ, hrMatrix, hrInv] using hrel
  obtain ⟨k, hk⟩ :=
    (mem_hexagonalReflectionCandidates_iff F).mp hFmem
  let s' : (normalizedLinearPartHom G).range :=
    s * (r.1 ^ (k : ℕ))⁻¹
  refine ⟨s', rotationAdjustedReflection_det_eq_neg_one
    G r s hs (k : ℕ), ?_⟩
  apply
    conjugatedMatrix_rotationAdjustedReflection
      ρ r.1 s nonsplitIntegralReflectionMatrix
        integralRotationSixMatrix (k : ℕ) hrMatrix
  exact hk

/--
Relative to a canonical third-turn, choose one of the two canonical
hexagonal reflection cosets.
-/
theorem exists_orderThree_canonicalReflection
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ))
    (r : normalizedIntegralOrientationPointGroup G)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1)
    (hrMatrix :
      (conjugatedNormalizedIntegralPointGroupHom G γ r.1 :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationThreeMatrix) :
    (∃ s' : (normalizedLinearPartHom G).range,
      normalizedIntegralPointGroupDet G s' = -1 ∧
      (conjugatedNormalizedIntegralPointGroupHom G γ s' :
        Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix) ∨
    (∃ s' : (normalizedLinearPartHom G).range,
      normalizedIntegralPointGroupDet G s' = -1 ∧
      (conjugatedNormalizedIntegralPointGroupHom G γ s' :
        Matrix (Fin 2) (Fin 2) ℤ) =
          oddHexagonalReflectionMatrix) := by
  let ρ := conjugatedNormalizedIntegralPointGroupHom G γ
  let F : Matrix (Fin 2) (Fin 2) ℤ := ρ s
  have hdetF : F.det = -1 :=
    conjugatedNormalizedIntegralPointGroupHom_det_eq_neg_one G γ s hs
  have hrel :=
    conjugatedNormalizedIntegralPointGroupHom_reflection_relation
      G γ r.1 s hs r.property
  have hrInv :
      (ρ r.1⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeInverseMatrix := by
    rw [map_inv]
    apply
      generalLinearGroup_inv_matrix_eq
        (ρ r.1) integralRotationThreeMatrix
          integralRotationThreeInverseMatrix hrMatrix
    decide
  have hFmem : F ∈ hexagonalReflectionCandidates := by
    apply integralOrderThree_reflection_mem_candidates F hdetF
    simpa only [F, ρ, hrMatrix, hrInv] using hrel
  rcases
      mem_hexagonalReflectionCandidates_orderThree_cosets F hFmem with
    heven | hodd
  · obtain ⟨k, hk⟩ := heven
    left
    let s' : (normalizedLinearPartHom G).range :=
      s * (r.1 ^ (k : ℕ))⁻¹
    refine ⟨s', rotationAdjustedReflection_det_eq_neg_one
      G r s hs (k : ℕ), ?_⟩
    apply
      conjugatedMatrix_rotationAdjustedReflection
        ρ r.1 s nonsplitIntegralReflectionMatrix
          integralRotationThreeMatrix (k : ℕ) hrMatrix
    exact hk
  · obtain ⟨k, hk⟩ := hodd
    right
    let s' : (normalizedLinearPartHom G).range :=
      s * (r.1 ^ (k : ℕ))⁻¹
    refine ⟨s', rotationAdjustedReflection_det_eq_neg_one
      G r s hs (k : ℕ), ?_⟩
    apply
      conjugatedMatrix_rotationAdjustedReflection
        ρ r.1 s oddHexagonalReflectionMatrix
          integralRotationThreeMatrix (k : ℕ) hrMatrix
    exact hk

end

end Submission.Catalogue
