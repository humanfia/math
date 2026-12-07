import Submission.IntegralCocycle

namespace Submission.Catalogue

noncomputable section

namespace IntegralTorusCocycle

variable {P : Type*} [Group P]

/-- Kill a canonical half-turn residue by an integral-coordinate shift. -/
theorem exists_shift_eq_zero_of_rotationTwo
    (κ : IntegralTorusCocycle P) (r : P)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix) :
    ∃ c₀ c₁ : ℝ, κ.shift c₀ c₁ r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationTwo_residue_is_coboundary (κ r)
  exact ⟨c₀, c₁, by simpa [hrMatrix] using hc⟩

/-- Kill a canonical order-three rotation residue. -/
theorem exists_shift_eq_zero_of_rotationThree
    (κ : IntegralTorusCocycle P) (r : P)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeMatrix) :
    ∃ c₀ c₁ : ℝ, κ.shift c₀ c₁ r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationThree_residue_is_coboundary (κ r)
  exact ⟨c₀, c₁, by simpa [hrMatrix] using hc⟩

/-- Kill a canonical order-four rotation residue. -/
theorem exists_shift_eq_zero_of_rotationFour
    (κ : IntegralTorusCocycle P) (r : P)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationFourMatrix) :
    ∃ c₀ c₁ : ℝ, κ.shift c₀ c₁ r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationFour_residue_is_coboundary (κ r)
  exact ⟨c₀, c₁, by simpa [hrMatrix] using hc⟩

/-- Kill a canonical order-six rotation residue. -/
theorem exists_shift_eq_zero_of_rotationSix
    (κ : IntegralTorusCocycle P) (r : P)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationSixMatrix) :
    ∃ c₀ c₁ : ℝ, κ.shift c₀ c₁ r = 0 := by
  obtain ⟨c₀, c₁, hc⟩ :=
    integralRotationSix_residue_is_coboundary (κ r)
  exact ⟨c₀, c₁, by simpa [hrMatrix] using hc⟩

/-- The split reflection cocycle has two origin-shift normal forms. -/
theorem exists_shift_splitReflection_normalForm
    (κ : IntegralTorusCocycle P) (s : P)
    (hs : s * s = 1)
    (hsMatrix :
      (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
        splitIntegralReflectionMatrix) :
    ∃ i : Fin 2, ∃ c₀ c₁ : ℝ,
      κ.shift c₀ c₁ s = standardTorusHalfPoint i 0 := by
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [hsMatrix] at hsquare
  obtain ⟨i, c₀, c₁, hc⟩ :=
    splitReflection_residue_normalForm (κ s) hsquare
  exact ⟨i, c₀, c₁, by simpa [hsMatrix] using hc⟩

/-- The nonsplit reflection cocycle is an origin-shift coboundary. -/
theorem exists_shift_nonsplitReflection_eq_zero
    (κ : IntegralTorusCocycle P) (s : P)
    (hs : s * s = 1)
    (hsMatrix :
      (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
        nonsplitIntegralReflectionMatrix) :
    ∃ c₀ c₁ : ℝ, κ.shift c₀ c₁ s = 0 := by
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [hsMatrix] at hsquare
  obtain ⟨c₀, c₁, hc⟩ :=
    nonsplitReflection_residue_is_coboundary (κ s) hsquare
  exact ⟨c₀, c₁, by simpa [hsMatrix] using hc⟩

/-- A split `D₂` reflection residue is one of four half-points. -/
theorem splitDihedralTwo_residue_eq_halfPoint
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix) :
    ∃ i j : Fin 2, κ s = standardTorusHalfPoint i j := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [hrMatrix] at hfixed
  exact halfTurn_fixed_residue_eq_halfPoint (κ s) hfixed

/-- The nonsplit `D₂` residue is killed while preserving the rotation. -/
theorem exists_fixedShift_nonsplitDihedralTwo_eq_zero
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hs : s * s = 1)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix)
    (hsMatrix :
      (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
        nonsplitIntegralReflectionMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift c₀ c₁ r = 0 ∧ κ.shift c₀ c₁ s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [hrMatrix] at hfixed
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [hsMatrix] at hsquare
  obtain ⟨c₀, c₁, hcFix, hcResidue⟩ :=
    nonsplitDihedralTwo_residue_is_fixedShift_coboundary
      (κ s) hfixed hsquare
  refine ⟨c₀, c₁, ?_, ?_⟩
  · rw [shift_apply, hrMatrix, hr, torusMatrixCoboundary,
      hcFix, sub_self, add_zero]
  · simpa [hsMatrix] using hcResidue

/-- The even `D₃` reflection coset has a single extension class. -/
theorem exists_fixedShift_dihedralThree_even_eq_zero
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeMatrix)
    (hsMatrix :
      (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
        nonsplitIntegralReflectionMatrix) :
    ∃ c₀ c₁ : ℝ,
      κ.shift c₀ c₁ r = 0 ∧ κ.shift c₀ c₁ s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [hrMatrix] at hfixed
  obtain ⟨c₀, c₁, hcFix, hcResidue⟩ :=
    dihedralThree_residue_is_fixedShift_coboundary (κ s) hfixed
  refine ⟨c₀, c₁, ?_, ?_⟩
  · rw [shift_apply, hrMatrix, hr, torusMatrixCoboundary,
      hcFix, sub_self, add_zero]
  · simpa [hsMatrix] using hcResidue

/-- The odd `D₃` reflection coset also has a single extension class. -/
theorem dihedralThree_odd_residue_eq_zero
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hs : s * s = 1)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeMatrix)
    (hsMatrix :
      (κ.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
        oddHexagonalReflectionMatrix) :
    κ s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [hrMatrix] at hfixed
  have hsquare :=
    κ.apply_add_action_eq_zero_of_mul_self_eq_one s hs
  rw [hsMatrix] at hsquare
  exact
    dihedralThree_oddReflection_residue_eq_zero
      (κ s) hfixed hsquare

/-- A `D₄` reflection residue has the two diagonal half-point forms. -/
theorem dihedralFour_residue_normalForm
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationFourMatrix) :
    ∃ i : Fin 2, κ s = standardTorusHalfPoint i i := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [hrMatrix] at hfixed
  exact dihedralFour_residue_eq_diagonalHalfPoint (κ s) hfixed

/-- A `D₆` reflection residue is zero. -/
theorem dihedralSix_residue_eq_zero
    (κ : IntegralTorusCocycle P) (r s : P)
    (hr : κ r = 0)
    (hdihedral : s * r⁻¹ = r * s)
    (hrMatrix :
      (κ.matrix r : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationSixMatrix) :
    κ s = 0 := by
  have hfixed :=
    κ.apply_fixed_of_dihedral_relation r s hr hdihedral
  rw [hrMatrix] at hfixed
  exact Submission.Catalogue.dihedralSix_residue_eq_zero (κ s) hfixed

end IntegralTorusCocycle

end

end Submission.Catalogue
