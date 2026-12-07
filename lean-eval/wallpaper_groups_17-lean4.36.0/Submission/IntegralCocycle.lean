import Submission.CocycleNormalization

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/--
A torus-valued cocycle together with a faithful integral point-group
representation.  This basis-independent package is the finite extension data
used by the catalogue.
-/
structure IntegralTorusCocycle
    (P : Type*) [Group P] where
  matrix : P →* GL (Fin 2) ℤ
  residue : P → standardTorus 2
  residue_one : residue 1 = 0
  residue_mul :
    ∀ A B,
      residue (A * B) =
        residue A +
          integralMatrixTorusMap
            (matrix A : Matrix (Fin 2) (Fin 2) ℤ) (residue B)

namespace IntegralTorusCocycle

variable {P : Type*} [Group P]

instance : CoeFun (IntegralTorusCocycle P)
    (fun _ => P → standardTorus 2) :=
  ⟨IntegralTorusCocycle.residue⟩

/-- The integral cocycle attached to a normalized crystallographic group. -/
def ofCrystallographicGroup (G : CrystallographicGroup 2) :
    IntegralTorusCocycle (normalizedLinearPartHom G).range where
  matrix := normalizedIntegralPointGroupHom G
  residue := normalizedTranslationResidue G
  residue_one := normalizedTranslationResidue_one G
  residue_mul A B := by
    rw [normalizedTranslationResidue_cocycle,
      normalizedPointGroupTorusMap_eq_integralMatrix]

/-- Conjugate a matrix representation by an integral determinant-one basis change. -/
def conjugateMatrixHom (γ : SL(2, ℤ)) (ρ : P →* GL (Fin 2) ℤ) :
    P →* GL (Fin 2) ℤ where
  toFun A := (γ : GL (Fin 2) ℤ) * ρ A * (γ : GL (Fin 2) ℤ)⁻¹
  map_one' := by
    simp
  map_mul' A B := by
    rw [map_mul]
    group

/--
The torus automorphism induced by `γ` intertwines an integral matrix action
with the conjugated matrix action.
-/
theorem specialLinearTorusEquiv_intertwines
    (γ : SL(2, ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (t : standardTorus 2) :
    specialLinearTorusEquiv γ (integralMatrixTorusMap A t) =
      integralMatrixTorusMap
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ))
        (specialLinearTorusEquiv γ t) := by
  have hmatrix :
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
            (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) *
          (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  change
    integralMatrixTorusMap
        (γ : Matrix (Fin 2) (Fin 2) ℤ)
        (integralMatrixTorusMap A t) =
      integralMatrixTorusMap
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
          (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ))
        (integralMatrixTorusMap
          (γ : Matrix (Fin 2) (Fin 2) ℤ) t)
  calc
    _ = integralMatrixTorusMap
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A) t := by
        symm
        exact
          DFunLike.congr_fun
            (integralMatrixTorusMap_mul γ A) t
    _ = integralMatrixTorusMap
          (((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
              (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) *
            (γ : Matrix (Fin 2) (Fin 2) ℤ)) t := by
        rw [hmatrix]
    _ = integralMatrixTorusMap
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
            (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ))
          (integralMatrixTorusMap
            (γ : Matrix (Fin 2) (Fin 2) ℤ) t) :=
        DFunLike.congr_fun
          (integralMatrixTorusMap_mul
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A *
              (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ))
            γ) t

/-- Change integral coordinates simultaneously in the representation and residue. -/
def conjugateCoordinates (κ : IntegralTorusCocycle P) (γ : SL(2, ℤ)) :
    IntegralTorusCocycle P where
  matrix := conjugateMatrixHom γ κ.matrix
  residue A := specialLinearTorusEquiv γ (κ A)
  residue_one := by
    rw [κ.residue_one, map_zero]
  residue_mul A B := by
    rw [κ.residue_mul, map_add,
      specialLinearTorusEquiv_intertwines]
    rfl

@[simp]
theorem conjugateCoordinates_apply
    (κ : IntegralTorusCocycle P) (γ : SL(2, ℤ)) (A : P) :
    κ.conjugateCoordinates γ A = specialLinearTorusEquiv γ (κ A) :=
  rfl

@[simp]
theorem conjugateCoordinates_matrix
    (κ : IntegralTorusCocycle P) (γ : SL(2, ℤ)) (A : P) :
    (κ.conjugateCoordinates γ).matrix A =
      (γ : GL (Fin 2) ℤ) * κ.matrix A * (γ : GL (Fin 2) ℤ)⁻¹ :=
  rfl

/-- Matrix coboundaries satisfy the one-cocycle multiplication law. -/
theorem torusMatrixCoboundary_mul
    (M N : Matrix (Fin 2) (Fin 2) ℤ) (c₀ c₁ : ℝ) :
    torusMatrixCoboundary (M * N) c₀ c₁ =
      torusMatrixCoboundary M c₀ c₁ +
        integralMatrixTorusMap M
          (torusMatrixCoboundary N c₀ c₁) := by
  rw [torusMatrixCoboundary, torusMatrixCoboundary,
    torusMatrixCoboundary, integralMatrixTorusMap_mul]
  change
    standardTorusPoint c₀ c₁ -
        integralMatrixTorusMap M
          (integralMatrixTorusMap N (standardTorusPoint c₀ c₁)) =
      (standardTorusPoint c₀ c₁ -
          integralMatrixTorusMap M (standardTorusPoint c₀ c₁)) +
        integralMatrixTorusMap M
          (standardTorusPoint c₀ c₁ -
            integralMatrixTorusMap N (standardTorusPoint c₀ c₁))
  rw [map_sub]
  abel

/-- Change affine origin in integral coordinates. -/
def shift (κ : IntegralTorusCocycle P) (c₀ c₁ : ℝ) :
    IntegralTorusCocycle P where
  matrix := κ.matrix
  residue A :=
    κ A +
      torusMatrixCoboundary
        (κ.matrix A : Matrix (Fin 2) (Fin 2) ℤ) c₀ c₁
  residue_one := by
    rw [κ.residue_one, map_one]
    simp [torusMatrixCoboundary, integralMatrixTorusMap_one]
  residue_mul A B := by
    rw [κ.residue_mul, map_mul, GeneralLinearGroup.coe_mul,
      torusMatrixCoboundary_mul, map_add]
    abel

@[simp]
theorem shift_apply
    (κ : IntegralTorusCocycle P) (c₀ c₁ : ℝ) (A : P) :
    κ.shift c₀ c₁ A =
      κ A +
        torusMatrixCoboundary
          (κ.matrix A : Matrix (Fin 2) (Fin 2) ℤ) c₀ c₁ :=
  rfl

@[simp]
theorem shift_matrix
    (κ : IntegralTorusCocycle P) (c₀ c₁ : ℝ) :
    (κ.shift c₀ c₁).matrix = κ.matrix :=
  rfl

/-- A zero cocycle value gives a zero value on the inverse. -/
theorem apply_inv_eq_zero_of_apply_eq_zero
    (κ : IntegralTorusCocycle P) (A : P)
    (hA : κ A = 0) :
    κ A⁻¹ = 0 := by
  have h := κ.residue_mul A⁻¹ A
  rw [inv_mul_cancel, κ.residue_one, hA, map_zero, add_zero] at h
  exact h.symm

/-- The dihedral relation makes a reflection residue rotation-fixed. -/
theorem apply_fixed_of_dihedral_relation
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0) (hdihedral : s * r⁻¹ = r * s) :
    integralMatrixTorusMap
        (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) (κ s) =
      κ s := by
  have hrInv := κ.apply_inv_eq_zero_of_apply_eq_zero r hr
  calc
    integralMatrixTorusMap
          (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) (κ s) =
        κ r +
          integralMatrixTorusMap
            (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) (κ s) := by
          rw [hr, zero_add]
    _ = κ (r * s) := (κ.residue_mul r s).symm
    _ = κ (s * r⁻¹) := by rw [hdihedral]
    _ = κ s +
          integralMatrixTorusMap
            (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) (κ r⁻¹) :=
        κ.residue_mul s r⁻¹
    _ = κ s := by rw [hrInv, map_zero, add_zero]

/-- An involution residue satisfies its square relation. -/
theorem apply_add_action_eq_zero_of_mul_self_eq_one
    (κ : IntegralTorusCocycle P) (s : P)
    (hs : s * s = 1) :
    κ s +
        integralMatrixTorusMap
          (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) (κ s) =
      0 := by
  rw [← κ.residue_mul, hs, κ.residue_one]

end IntegralTorusCocycle

end

end Submission.Catalogue
