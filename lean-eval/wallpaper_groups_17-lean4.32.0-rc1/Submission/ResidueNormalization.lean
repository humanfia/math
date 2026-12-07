import Submission.TorusMatrixCompatibility

namespace Submission.Catalogue

noncomputable section

/-- The canonical integral half-turn. -/
def integralRotationTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 0; 0, -1]

/-- The torus coboundary produced by translating the origin by `(c₀,c₁)`. -/
def torusMatrixCoboundary
    (M : Matrix (Fin 2) (Fin 2) ℤ) (c₀ c₁ : ℝ) :
    standardTorus 2 :=
  standardTorusPoint c₀ c₁ -
    integralMatrixTorusMap M (standardTorusPoint c₀ c₁)

/-- Coordinate formula for a torus coboundary. -/
theorem torusMatrixCoboundary_coordinate_formula
    (M : Matrix (Fin 2) (Fin 2) ℤ) (c₀ c₁ : ℝ) :
    torusMatrixCoboundary M c₀ c₁ =
      standardTorusPoint
        (c₀ - ((M 0 0 : ℝ) * c₀ + (M 0 1 : ℝ) * c₁))
        (c₁ - ((M 1 0 : ℝ) * c₀ + (M 1 1 : ℝ) * c₁)) := by
  rw [torusMatrixCoboundary, sub_eq_add_neg]
  change
    standardTorusPoint c₀ c₁ +
        -integralMatrixTorusMap M
          (standardTorusMk 2 (standardPlaneVector c₀ c₁)) =
      _
  rw [integralMatrixTorusMap_planeVector]
  change
    standardTorusPoint c₀ c₁ +
        -standardTorusPoint
          ((M 0 0 : ℝ) * c₀ + (M 0 1 : ℝ) * c₁)
          ((M 1 0 : ℝ) * c₀ + (M 1 1 : ℝ) * c₁) =
      _
  rw [standardTorusPoint_neg, standardTorusPoint_add]
  simp only [sub_eq_add_neg]

/-- Every half-turn residue is killed by translating its center. -/
theorem integralRotationTwo_residue_is_coboundary
    (t : standardTorus 2) :
    ∃ c₀ c₁ : ℝ,
      t + torusMatrixCoboundary
        integralRotationTwoMatrix c₀ c₁ = 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  refine ⟨-x / 2, -y / 2, ?_⟩
  rw [ht, torusMatrixCoboundary_coordinate_formula]
  change standardTorusPoint x y + _ = 0
  rw [standardTorusPoint_add]
  calc
    _ = standardTorusPoint 0 0 := by
      apply congrArg₂ standardTorusPoint
      · norm_num [integralRotationTwoMatrix]
      · norm_num [integralRotationTwoMatrix]
    _ = 0 := standardTorusPoint_zero

/-- Every order-three rotation residue is killed by translating its center. -/
theorem integralRotationThree_residue_is_coboundary
    (t : standardTorus 2) :
    ∃ c₀ c₁ : ℝ,
      t + torusMatrixCoboundary
        integralRotationThreeMatrix c₀ c₁ = 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  refine ⟨(y - x) / 3, (-x - 2 * y) / 3, ?_⟩
  rw [ht, torusMatrixCoboundary_coordinate_formula]
  change standardTorusPoint x y + _ = 0
  rw [standardTorusPoint_add]
  calc
    _ = standardTorusPoint 0 0 := by
      apply congrArg₂ standardTorusPoint
      · norm_num [integralRotationThreeMatrix]
        ring
      · norm_num [integralRotationThreeMatrix]
        ring
    _ = 0 := standardTorusPoint_zero

/-- Every order-four rotation residue is killed by translating its center. -/
theorem integralRotationFour_residue_is_coboundary
    (t : standardTorus 2) :
    ∃ c₀ c₁ : ℝ,
      t + torusMatrixCoboundary
        integralRotationFourMatrix c₀ c₁ = 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  refine ⟨(y - x) / 2, (-x - y) / 2, ?_⟩
  rw [ht, torusMatrixCoboundary_coordinate_formula]
  change standardTorusPoint x y + _ = 0
  rw [standardTorusPoint_add]
  calc
    _ = standardTorusPoint 0 0 := by
      apply congrArg₂ standardTorusPoint
      · norm_num [integralRotationFourMatrix]
        ring
      · norm_num [integralRotationFourMatrix]
        ring
    _ = 0 := standardTorusPoint_zero

/-- Every order-six rotation residue is killed by translating its center. -/
theorem integralRotationSix_residue_is_coboundary
    (t : standardTorus 2) :
    ∃ c₀ c₁ : ℝ,
      t + torusMatrixCoboundary
        integralRotationSixMatrix c₀ c₁ = 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  refine ⟨y, -x - y, ?_⟩
  rw [ht, torusMatrixCoboundary_coordinate_formula]
  change standardTorusPoint x y + _ = 0
  rw [standardTorusPoint_add]
  calc
    _ = standardTorusPoint 0 0 := by
      apply congrArg₂ standardTorusPoint
      · norm_num [integralRotationSixMatrix]
      · norm_num [integralRotationSixMatrix]
        ring
    _ = 0 := standardTorusPoint_zero

end

end Submission.Catalogue
