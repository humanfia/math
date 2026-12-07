import Submission.PointGroupCatalogue

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

namespace NormalizedPointGroupCocycle

/--
The abstract change-of-origin term agrees with the concrete integral-matrix
coboundary in standard coordinates.
-/
theorem coboundary_eq_integralMatrixCoboundary
    {G : CrystallographicGroup 2}
    (A : (normalizedLinearPartHom G).range)
    (c₀ c₁ : ℝ) :
    standardTorusMk 2
        (standardPlaneVector c₀ c₁ -
          A.1 (standardPlaneVector c₀ c₁)) =
      torusMatrixCoboundary
        (↑(normalizedIntegralPointGroupHom G A) :
          Matrix (Fin 2) (Fin 2) ℤ) c₀ c₁ := by
  rw [torusMatrixCoboundary]
  change
    standardTorusMk 2
        (standardPlaneVector c₀ c₁ -
          A.1 (standardPlaneVector c₀ c₁)) =
      standardTorusMk 2 (standardPlaneVector c₀ c₁) -
        integralMatrixTorusMap
          (↑(normalizedIntegralPointGroupHom G A) :
            Matrix (Fin 2) (Fin 2) ℤ)
          (standardTorusMk 2 (standardPlaneVector c₀ c₁))
  rw [← normalizedPointGroupTorusMap_eq_integralMatrix,
    normalizedPointGroupTorusMap_mk, map_sub]

/-- Coordinate form of a shifted cocycle value. -/
theorem shift_standardPlaneVector_apply
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (A : (normalizedLinearPartHom G).range)
    (c₀ c₁ : ℝ) :
    κ.shift (standardPlaneVector c₀ c₁) A =
      κ A +
        torusMatrixCoboundary
          (↑(normalizedIntegralPointGroupHom G A) :
            Matrix (Fin 2) (Fin 2) ℤ) c₀ c₁ := by
  rw [shift_apply, coboundary_eq_integralMatrixCoboundary]

/-- A concrete matrix equality identifies the corresponding torus action. -/
theorem action_eq_integralMatrixTorusMap_of_matrix_eq
    {G : CrystallographicGroup 2}
    (A : (normalizedLinearPartHom G).range)
    (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM :
      (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ) = M) :
    normalizedPointGroupTorusMap G A =
      integralMatrixTorusMap M := by
  rw [normalizedPointGroupTorusMap_eq_integralMatrix, hM]

/-- Shifted-value formula after rewriting an element to a canonical matrix. -/
theorem shift_standardPlaneVector_apply_of_matrix_eq
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (A : (normalizedLinearPartHom G).range)
    (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM :
      (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ) = M)
    (c₀ c₁ : ℝ) :
    κ.shift (standardPlaneVector c₀ c₁) A =
      κ A + torusMatrixCoboundary M c₀ c₁ := by
  rw [shift_standardPlaneVector_apply, hM]

/-- A canonical half-turn residue can always be killed by changing origin. -/
theorem exists_shift_eq_zero_of_matrix_eq_rotationTwo
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r : (normalizedLinearPartHom G).range)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationTwoMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationTwo_residue_is_coboundary (κ r)
  exact
    ⟨c₀, c₁,
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        r integralRotationTwoMatrix hrMatrix c₀ c₁).trans hc⟩

/-- A canonical order-three rotation residue can always be killed. -/
theorem exists_shift_eq_zero_of_matrix_eq_rotationThree
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r : (normalizedLinearPartHom G).range)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationThreeMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationThree_residue_is_coboundary (κ r)
  exact
    ⟨c₀, c₁,
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        r integralRotationThreeMatrix hrMatrix c₀ c₁).trans hc⟩

/-- A canonical order-four rotation residue can always be killed. -/
theorem exists_shift_eq_zero_of_matrix_eq_rotationFour
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r : (normalizedLinearPartHom G).range)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationFourMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationFour_residue_is_coboundary (κ r)
  exact
    ⟨c₀, c₁,
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        r integralRotationFourMatrix hrMatrix c₀ c₁).trans hc⟩

/-- A canonical order-six rotation residue can always be killed. -/
theorem exists_shift_eq_zero_of_matrix_eq_rotationSix
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r : (normalizedLinearPartHom G).range)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationSixMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationSix_residue_is_coboundary (κ r)
  exact
    ⟨c₀, c₁,
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        r integralRotationSixMatrix hrMatrix c₀ c₁).trans hc⟩

/-- The split reflection branch has two change-of-origin normal forms. -/
theorem exists_shift_splitReflection_normalForm
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (s : (normalizedLinearPartHom G).range)
    (hs : s * s = 1)
    (hsMatrix :
      (↑(normalizedIntegralPointGroupHom G s) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix) :
    ∃ i : Fin 2, ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) s =
        standardTorusHalfPoint i 0 := by
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    s splitIntegralReflectionMatrix hsMatrix] at hsquare
  obtain ⟨i, c₀, c₁, hc⟩ :=
    splitReflection_residue_normalForm (κ s) hsquare
  exact
    ⟨i, c₀, c₁,
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        s splitIntegralReflectionMatrix hsMatrix c₀ c₁).trans hc⟩

/-- The nonsplit reflection branch has a single change-of-origin normal form. -/
theorem exists_shift_nonsplitReflection_eq_zero
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (s : (normalizedLinearPartHom G).range)
    (hs : s * s = 1)
    (hsMatrix :
      (↑(normalizedIntegralPointGroupHom G s) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) s = 0 := by
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    s nonsplitIntegralReflectionMatrix hsMatrix] at hsquare
  obtain ⟨c₀, c₁, hc⟩ :=
    nonsplitReflection_residue_is_coboundary (κ s) hsquare
  exact
    ⟨c₀, c₁,
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        s nonsplitIntegralReflectionMatrix hsMatrix c₀ c₁).trans hc⟩

/-- The split `D₂` reflection residue is one of four half-points. -/
theorem splitDihedralTwo_residue_eq_halfPoint
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r s : (normalizedLinearPartHom G).range)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationTwoMatrix) :
    ∃ i j : Fin 2, κ s = standardTorusHalfPoint i j := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    r integralRotationTwoMatrix hrMatrix] at hfixed
  exact halfTurn_fixed_residue_eq_halfPoint (κ s) hfixed

/-- The nonsplit `D₂` residue is killed by a shift preserving the rotation. -/
theorem exists_fixedShift_nonsplitDihedralTwo_eq_zero
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r s : (normalizedLinearPartHom G).range)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hs : s * s = 1)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationTwoMatrix)
    (hsMatrix :
      (↑(normalizedIntegralPointGroupHom G s) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) r = 0 ∧
        κ.shift (standardPlaneVector c₀ c₁) s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    r integralRotationTwoMatrix hrMatrix] at hfixed
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    s nonsplitIntegralReflectionMatrix hsMatrix] at hsquare
  obtain ⟨c₀, c₁, hcFix, hcResidue⟩ :=
    nonsplitDihedralTwo_residue_is_fixedShift_coboundary
      (κ s) hfixed hsquare
  refine ⟨c₀, c₁, ?_, ?_⟩
  · rw [κ.shift_standardPlaneVector_apply_of_matrix_eq
      r integralRotationTwoMatrix hrMatrix, hr,
      torusMatrixCoboundary, hcFix, sub_self, add_zero]
  · exact
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        s nonsplitIntegralReflectionMatrix hsMatrix c₀ c₁).trans
        hcResidue

/-- A `D₃` reflection residue is killed by a shift preserving its rotation. -/
theorem exists_fixedShift_dihedralThree_eq_zero
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r s : (normalizedLinearPartHom G).range)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationThreeMatrix)
    (hsMatrix :
      (↑(normalizedIntegralPointGroupHom G s) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift (standardPlaneVector c₀ c₁) r = 0 ∧
        κ.shift (standardPlaneVector c₀ c₁) s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    r integralRotationThreeMatrix hrMatrix] at hfixed
  obtain ⟨c₀, c₁, hcFix, hcResidue⟩ :=
    dihedralThree_residue_is_fixedShift_coboundary (κ s) hfixed
  refine ⟨c₀, c₁, ?_, ?_⟩
  · rw [κ.shift_standardPlaneVector_apply_of_matrix_eq
      r integralRotationThreeMatrix hrMatrix, hr,
      torusMatrixCoboundary, hcFix, sub_self, add_zero]
  · exact
      (κ.shift_standardPlaneVector_apply_of_matrix_eq
        s nonsplitIntegralReflectionMatrix hsMatrix c₀ c₁).trans
        hcResidue

/-- A `D₄` reflection residue has the two diagonal half-point options. -/
theorem dihedralFour_residue_normalForm
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r s : (normalizedLinearPartHom G).range)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationFourMatrix) :
    ∃ i : Fin 2, κ s = standardTorusHalfPoint i i := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    r integralRotationFourMatrix hrMatrix] at hfixed
  exact dihedralFour_residue_eq_diagonalHalfPoint (κ s) hfixed

/-- A `D₆` reflection residue is forced to vanish. -/
theorem dihedralSix_residue_eq_zero
    {G : CrystallographicGroup 2}
    (κ : NormalizedPointGroupCocycle G)
    (r s : (normalizedLinearPartHom G).range)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (↑(normalizedIntegralPointGroupHom G r) :
        Matrix (Fin 2) (Fin 2) ℤ) =
          integralRotationSixMatrix) :
    κ s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [action_eq_integralMatrixTorusMap_of_matrix_eq
    r integralRotationSixMatrix hrMatrix] at hfixed
  exact Submission.Catalogue.dihedralSix_residue_eq_zero (κ s) hfixed

end NormalizedPointGroupCocycle

end

end Submission.Catalogue
