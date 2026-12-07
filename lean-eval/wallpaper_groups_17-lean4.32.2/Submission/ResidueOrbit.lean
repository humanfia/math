import Submission.ResidueRelations

namespace Submission.Catalogue

noncomputable section

/-- Integer-coordinate torus points vanish. -/
@[simp]
theorem standardTorusPoint_int_int_eq_zero (m n : ℤ) :
    standardTorusPoint (m : ℝ) (n : ℝ) = 0 := by
  rw [← standardTorusPoint_zero]
  apply
    (standardTorusMk_planeVector_eq_iff
      (m : ℝ) (n : ℝ) 0 0).mpr
  exact ⟨m, n, by norm_num, by norm_num⟩

/-- A half-coordinate is nonzero on the standard torus. -/
theorem standardTorusPoint_half_zero_ne_zero :
    standardTorusPoint (1 / 2 : ℝ) 0 ≠ 0 := by
  intro h
  rw [← standardTorusPoint_zero] at h
  obtain ⟨m, _, hm, _⟩ :=
    (standardTorusMk_planeVector_eq_iff
      (1 / 2 : ℝ) 0 0 0).mp h
  have hm' : (2 * m : ℤ) = 1 := by
    exact_mod_cast (by norm_num at hm ⊢; linarith : (2 * (m : ℝ)) = 1)
  omega

/-- Matrix action written directly in standard torus-point coordinates. -/
theorem integralMatrixTorusMap_standardTorusPoint
    (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℝ) :
    integralMatrixTorusMap M (standardTorusPoint x y) =
      standardTorusPoint
        ((M 0 0 : ℝ) * x + (M 0 1 : ℝ) * y)
        ((M 1 0 : ℝ) * x + (M 1 1 : ℝ) * y) := by
  simpa only [standardTorusPoint] using
    integralMatrixTorusMap_planeVector M x y

/-- Coordinate action of the canonical half-turn. -/
theorem integralRotationTwo_torusMap_standardTorusPoint (x y : ℝ) :
    integralMatrixTorusMap integralRotationTwoMatrix
        (standardTorusPoint x y) =
      standardTorusPoint (-x) (-y) := by
  rw [integralMatrixTorusMap_standardTorusPoint]
  apply congrArg₂ standardTorusPoint
  · norm_num [integralRotationTwoMatrix]
  · norm_num [integralRotationTwoMatrix]

/-- Coordinate action of the split integral reflection. -/
theorem splitIntegralReflection_torusMap_standardTorusPoint (x y : ℝ) :
    integralMatrixTorusMap splitIntegralReflectionMatrix
        (standardTorusPoint x y) =
      standardTorusPoint x (-y) := by
  rw [integralMatrixTorusMap_standardTorusPoint]
  apply congrArg₂ standardTorusPoint
  · norm_num [splitIntegralReflectionMatrix]
  · norm_num [splitIntegralReflectionMatrix]

/-- Coordinate action of the nonsplit integral reflection. -/
theorem nonsplitIntegralReflection_torusMap_standardTorusPoint (x y : ℝ) :
    integralMatrixTorusMap nonsplitIntegralReflectionMatrix
        (standardTorusPoint x y) =
      standardTorusPoint (x + y) (-y) := by
  rw [integralMatrixTorusMap_standardTorusPoint]
  apply congrArg₂ standardTorusPoint
  · norm_num [nonsplitIntegralReflectionMatrix]
  · norm_num [nonsplitIntegralReflectionMatrix]

/-- Coordinate action of the canonical order-three rotation. -/
theorem integralRotationThree_torusMap_standardTorusPoint (x y : ℝ) :
    integralMatrixTorusMap integralRotationThreeMatrix
        (standardTorusPoint x y) =
      standardTorusPoint (-x - y) x := by
  rw [integralMatrixTorusMap_standardTorusPoint]
  apply congrArg₂ standardTorusPoint
  · norm_num [integralRotationThreeMatrix]
    ring
  · norm_num [integralRotationThreeMatrix]

/-- Coordinate action of the odd hexagonal reflection. -/
theorem oddHexagonalReflection_torusMap_standardTorusPoint (x y : ℝ) :
    integralMatrixTorusMap oddHexagonalReflectionMatrix
        (standardTorusPoint x y) =
      standardTorusPoint x (-x - y) := by
  rw [integralMatrixTorusMap_standardTorusPoint]
  apply congrArg₂ standardTorusPoint
  · norm_num [oddHexagonalReflectionMatrix,
      nonsplitIntegralReflectionMatrix, integralRotationSixMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [oddHexagonalReflectionMatrix,
      nonsplitIntegralReflectionMatrix, integralRotationSixMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The integral half-turn acts by negation on the standard torus. -/
theorem integralRotationTwo_torusMap_eq_neg
    (t : standardTorus 2) :
    integralMatrixTorusMap integralRotationTwoMatrix t = -t := by
  obtain ⟨x, y, rfl⟩ := standardTorus_exists_planeVector_rep t
  change
    integralMatrixTorusMap integralRotationTwoMatrix
        (standardTorusPoint x y) =
      -standardTorusPoint x y
  rw [integralRotationTwo_torusMap_standardTorusPoint,
    standardTorusPoint_neg]

/--
The square relation for the split reflection can be normalized to one of two
residues, represented by zero and a half-step along its fixed axis.
-/
theorem splitReflection_residue_normalForm
    (t : standardTorus 2)
    (hsquare :
      t + integralMatrixTorusMap splitIntegralReflectionMatrix t = 0) :
    ∃ i : Fin 2, ∃ c₀ c₁ : ℝ,
      t + torusMatrixCoboundary
          splitIntegralReflectionMatrix c₀ c₁ =
        standardTorusHalfPoint i 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  have hsquare' :
      standardTorusPoint x y + standardTorusPoint x (-y) = 0 := by
    calc
      _ = t + integralMatrixTorusMap splitIntegralReflectionMatrix t := by
        rw [ht]
        change
          standardTorusPoint x y + standardTorusPoint x (-y) =
            standardTorusPoint x y +
              integralMatrixTorusMap splitIntegralReflectionMatrix
                (standardTorusPoint x y)
        rw [splitIntegralReflection_torusMap_standardTorusPoint]
      _ = 0 := hsquare
  have hdouble :
      standardTorusPoint (2 * x) 0 =
        standardTorusPoint 0 0 := by
    calc
      _ = standardTorusPoint x y + standardTorusPoint x (-y) := by
        rw [standardTorusPoint_add]
        apply congrArg₂ standardTorusPoint <;> ring
      _ = 0 := hsquare'
      _ = standardTorusPoint 0 0 := standardTorusPoint_zero.symm
  have hshift :
      torusMatrixCoboundary
          splitIntegralReflectionMatrix 0 (-y / 2) =
        standardTorusPoint 0 (-y) := by
    rw [torusMatrixCoboundary_coordinate_formula]
    apply congrArg₂ standardTorusPoint
    · norm_num [splitIntegralReflectionMatrix]
    · norm_num [splitIntegralReflectionMatrix]
  obtain ⟨m, _, hm, _⟩ :=
    (standardTorusMk_planeVector_eq_iff
      (2 * x) 0 0 0).mp hdouble
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · refine ⟨0, 0, -y / 2, ?_⟩
    rw [ht, hshift]
    change
      standardTorusPoint x y + standardTorusPoint 0 (-y) =
        standardTorusHalfPoint 0 0
    rw [standardTorusPoint_add]
    norm_num [standardTorusHalfPoint]
    rw [← standardTorusPoint_zero]
    apply (standardTorusMk_planeVector_eq_iff x 0 0 0).mpr
    refine ⟨k, 0, ?_, by norm_num⟩
    have hk' : (m : ℝ) = 2 * (k : ℝ) := by
      exact_mod_cast hk
    norm_num at hm ⊢
    linarith
  · refine ⟨1, 0, -y / 2, ?_⟩
    rw [ht, hshift]
    change
      standardTorusPoint x y + standardTorusPoint 0 (-y) =
        standardTorusHalfPoint 1 0
    rw [standardTorusPoint_add]
    norm_num [standardTorusHalfPoint]
    apply
      (standardTorusMk_planeVector_eq_iff
        x 0 (1 / 2) 0).mpr
    refine ⟨k, 0, ?_, by norm_num⟩
    have hk' : (m : ℝ) = 2 * (k : ℝ) + 1 := by
      exact_mod_cast hk
    norm_num at hm ⊢
    linarith

/--
Every residue satisfying the nonsplit reflection square relation is a
coboundary.
-/
theorem nonsplitReflection_residue_is_coboundary
    (t : standardTorus 2)
    (hsquare :
      t + integralMatrixTorusMap nonsplitIntegralReflectionMatrix t = 0) :
    ∃ c₀ c₁ : ℝ,
      t + torusMatrixCoboundary
          nonsplitIntegralReflectionMatrix c₀ c₁ = 0 := by
  obtain ⟨x, y, ht⟩ := standardTorus_exists_planeVector_rep t
  have hsquare' :
      standardTorusPoint x y +
          standardTorusPoint (x + y) (-y) = 0 := by
    calc
      _ = t + integralMatrixTorusMap nonsplitIntegralReflectionMatrix t := by
        rw [ht]
        change
          standardTorusPoint x y +
              standardTorusPoint (x + y) (-y) =
            standardTorusPoint x y +
              integralMatrixTorusMap nonsplitIntegralReflectionMatrix
                (standardTorusPoint x y)
        rw [nonsplitIntegralReflection_torusMap_standardTorusPoint]
      _ = 0 := hsquare
  have hrelation :
      standardTorusPoint (2 * x + y) 0 =
        standardTorusPoint 0 0 := by
    calc
      _ = standardTorusPoint x y +
          standardTorusPoint (x + y) (-y) := by
            rw [standardTorusPoint_add]
            apply congrArg₂ standardTorusPoint <;> ring
      _ = 0 := hsquare'
      _ = standardTorusPoint 0 0 := standardTorusPoint_zero.symm
  obtain ⟨m, _, hm, _⟩ :=
    (standardTorusMk_planeVector_eq_iff
      (2 * x + y) 0 0 0).mp hrelation
  refine ⟨0, x, ?_⟩
  have hshift :
      torusMatrixCoboundary
          nonsplitIntegralReflectionMatrix 0 x =
        standardTorusPoint (-x) (2 * x) := by
    rw [torusMatrixCoboundary_coordinate_formula]
    apply congrArg₂ standardTorusPoint
    · norm_num [nonsplitIntegralReflectionMatrix]
    · norm_num [nonsplitIntegralReflectionMatrix]
      ring
  rw [ht, hshift]
  change
    standardTorusPoint x y + standardTorusPoint (-x) (2 * x) = 0
  rw [standardTorusPoint_add, ← standardTorusPoint_zero]
  simp only [add_neg_cancel]
  change
    standardTorusPoint 0 (y + 2 * x) =
      standardTorusPoint 0 0
  apply
    (standardTorusMk_planeVector_eq_iff
      0 (y + 2 * x) 0 0).mpr
  refine ⟨0, m, by norm_num, ?_⟩
  norm_num at hm ⊢
  linarith

/-- A half-turn-fixed residue is one of the four coordinate half-points. -/
theorem halfTurn_fixed_residue_eq_halfPoint
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationTwoMatrix t = t) :
    ∃ i j : Fin 2, t = standardTorusHalfPoint i j := by
  apply standardTorus_eq_halfPoint_of_add_self_eq_zero
  have hneg : -t = t := by
    rw [← integralRotationTwo_torusMap_eq_neg]
    exact hfix
  calc
    t + t = t + -t := congrArg (t + ·) hneg.symm
    _ = 0 := add_neg_cancel t

/--
For the nonsplit dihedral group of order four, the half-turn fixed-point and
reflection-square relations leave only the two horizontal half-points.
-/
theorem nonsplitDihedralTwo_residue_eq_horizontalHalfPoint
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationTwoMatrix t = t)
    (hsquare :
      t + integralMatrixTorusMap nonsplitIntegralReflectionMatrix t = 0) :
    ∃ i : Fin 2, t = standardTorusHalfPoint i 0 := by
  obtain ⟨i, j, rfl⟩ := halfTurn_fixed_residue_eq_halfPoint t hfix
  fin_cases i <;> fin_cases j
  · exact ⟨0, rfl⟩
  · exfalso
    apply standardTorusPoint_half_zero_ne_zero
    have hsquare' :
        standardTorusPoint 0 (1 / 2) +
            integralMatrixTorusMap nonsplitIntegralReflectionMatrix
              (standardTorusPoint 0 (1 / 2)) = 0 := by
      norm_num [standardTorusHalfPoint] at hsquare ⊢
      exact hsquare
    rw [nonsplitIntegralReflection_torusMap_standardTorusPoint,
      standardTorusPoint_add] at hsquare'
    norm_num at hsquare'
    exact hsquare'
  · exact ⟨1, rfl⟩
  · exfalso
    apply standardTorusPoint_half_zero_ne_zero
    have hsquare' :
        standardTorusPoint (1 / 2) (1 / 2) +
            integralMatrixTorusMap nonsplitIntegralReflectionMatrix
              (standardTorusPoint (1 / 2) (1 / 2)) = 0 := by
      norm_num [standardTorusHalfPoint] at hsquare ⊢
      exact hsquare
    rw [nonsplitIntegralReflection_torusMap_standardTorusPoint,
      standardTorusPoint_add] at hsquare'
    norm_num at hsquare'
    have heq :
        standardTorusPoint (1 / 2) 0 =
          standardTorusPoint (3 / 2) 0 := by
      apply
        (standardTorusMk_planeVector_eq_iff
          (1 / 2 : ℝ) 0 (3 / 2 : ℝ) 0).mpr
      exact ⟨-1, 0, by norm_num, by norm_num⟩
    exact heq.trans hsquare'

/--
The two apparent nonsplit order-two residues are identified by an origin
shift which keeps the half-turn residue zero.
-/
theorem nonsplitDihedralTwo_residue_is_fixedShift_coboundary
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationTwoMatrix t = t)
    (hsquare :
      t + integralMatrixTorusMap nonsplitIntegralReflectionMatrix t = 0) :
    ∃ c₀ c₁ : ℝ,
      integralMatrixTorusMap integralRotationTwoMatrix
          (standardTorusPoint c₀ c₁) =
        standardTorusPoint c₀ c₁ ∧
      t + torusMatrixCoboundary
          nonsplitIntegralReflectionMatrix c₀ c₁ = 0 := by
  obtain ⟨i, ht⟩ :=
    nonsplitDihedralTwo_residue_eq_horizontalHalfPoint t hfix hsquare
  rw [ht]
  let q : ℝ := ((i : ℕ) : ℝ) / 2
  refine ⟨0, q, ?_, ?_⟩
  · rw [integralRotationTwo_torusMap_standardTorusPoint]
    norm_num
    apply
      (standardTorusMk_planeVector_eq_iff
        0 (-q) 0 q).mpr
    refine ⟨0, -(i : ℕ), by norm_num, ?_⟩
    dsimp [q]
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  · have hshift :
        torusMatrixCoboundary
            nonsplitIntegralReflectionMatrix 0 q =
          standardTorusPoint (-q) (2 * q) := by
      rw [torusMatrixCoboundary_coordinate_formula]
      apply congrArg₂ standardTorusPoint
      · norm_num [nonsplitIntegralReflectionMatrix]
      · norm_num [nonsplitIntegralReflectionMatrix]
        ring
    simp only [standardTorusHalfPoint]
    norm_num
    change
      standardTorusPoint q 0 +
          torusMatrixCoboundary
            nonsplitIntegralReflectionMatrix 0 q = 0
    rw [hshift, standardTorusPoint_add, ← standardTorusPoint_zero]
    rw [show q + -q = 0 by ring, zero_add]
    have hq : 2 * q = (i : ℕ) := by
      dsimp [q]
      ring
    rw [hq]
    simpa using standardTorusPoint_int_int_eq_zero 0 (i : ℕ)

/--
For an order-three rotation, every rotation-fixed reflection residue is
removed by a rotation-fixed origin shift.
-/
theorem dihedralThree_residue_is_fixedShift_coboundary
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationThreeMatrix t = t) :
    ∃ c₀ c₁ : ℝ,
      integralMatrixTorusMap integralRotationThreeMatrix
          (standardTorusPoint c₀ c₁) =
        standardTorusPoint c₀ c₁ ∧
      t + torusMatrixCoboundary
          nonsplitIntegralReflectionMatrix c₀ c₁ = 0 := by
  obtain ⟨i, ht⟩ :=
    integralRotationThree_torus_fixed_eq_thirdPoint t hfix
  let q : ℝ := ((i : ℕ) : ℝ) / 3
  rw [ht]
  refine ⟨q, q, ?_, ?_⟩
  · rw [integralRotationThree_torusMap_standardTorusPoint]
    have hcoord : -q - q = -2 * q := by ring
    rw [hcoord]
    apply
      (standardTorusMk_planeVector_eq_iff
        (-2 * q) q q q).mpr
    refine ⟨-(i : ℕ), 0, ?_, by norm_num⟩
    dsimp [q]
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  · have hshift :
        torusMatrixCoboundary
            nonsplitIntegralReflectionMatrix q q =
          standardTorusPoint (-q) (2 * q) := by
      rw [torusMatrixCoboundary_coordinate_formula]
      apply congrArg₂ standardTorusPoint
      · norm_num [nonsplitIntegralReflectionMatrix]
      · norm_num [nonsplitIntegralReflectionMatrix]
        ring
    change
      standardTorusPoint q q +
          torusMatrixCoboundary
            nonsplitIntegralReflectionMatrix q q = 0
    rw [hshift, standardTorusPoint_add, ← standardTorusPoint_zero]
    rw [show q + -q = 0 by ring, show q + 2 * q = 3 * q by ring]
    have hq : 3 * q = (i : ℕ) := by
      dsimp [q]
      ring
    rw [hq]
    simpa using standardTorusPoint_int_int_eq_zero 0 (i : ℕ)

/--
For the second integral `D₃` reflection coset, the reflection-square relation
already forces the rotation-fixed residue to vanish.
-/
theorem dihedralThree_oddReflection_residue_eq_zero
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationThreeMatrix t = t)
    (hsquare :
      t + integralMatrixTorusMap oddHexagonalReflectionMatrix t = 0) :
    t = 0 := by
  obtain ⟨i, ht⟩ :=
    integralRotationThree_torus_fixed_eq_thirdPoint t hfix
  rw [ht] at hsquare ⊢
  fin_cases i
  · simp [standardTorusThirdPoint]
  · exfalso
    have hsquare' :
        standardTorusPoint (1 / 3) (1 / 3) +
            integralMatrixTorusMap oddHexagonalReflectionMatrix
              (standardTorusPoint (1 / 3) (1 / 3)) = 0 := by
      norm_num [standardTorusThirdPoint] at hsquare ⊢
      exact hsquare
    rw [oddHexagonalReflection_torusMap_standardTorusPoint,
      standardTorusPoint_add] at hsquare'
    norm_num at hsquare'
    have hbad :
        standardTorusPoint (2 / 3 : ℝ) (-1 / 3 : ℝ) =
          standardTorusPoint 0 0 := by
      calc
        _ = standardTorusPoint (2 / 3) (-(1 / 3)) := by
          apply congrArg (standardTorusPoint (2 / 3))
          ring
        _ = standardTorusPoint 0 0 :=
          hsquare'.trans standardTorusPoint_zero.symm
    obtain ⟨_, n, _, hn⟩ :=
      (standardTorusMk_planeVector_eq_iff
        (2 / 3 : ℝ) (-1 / 3 : ℝ) 0 0).mp hbad
    have hn' : 3 * n = -1 := by
      exact_mod_cast
        (by norm_num at hn ⊢; linarith :
          (3 : ℝ) * (n : ℝ) = -1)
    omega
  · exfalso
    have hsquare' :
        standardTorusPoint (2 / 3) (2 / 3) +
            integralMatrixTorusMap oddHexagonalReflectionMatrix
              (standardTorusPoint (2 / 3) (2 / 3)) = 0 := by
      norm_num [standardTorusThirdPoint] at hsquare ⊢
      exact hsquare
    rw [oddHexagonalReflection_torusMap_standardTorusPoint,
      standardTorusPoint_add] at hsquare'
    norm_num at hsquare'
    have hbad :
        standardTorusPoint (4 / 3 : ℝ) (-2 / 3 : ℝ) =
          standardTorusPoint 0 0 := by
      calc
        _ = standardTorusPoint (4 / 3) (-(2 / 3)) := by
          apply congrArg (standardTorusPoint (4 / 3))
          ring
        _ = standardTorusPoint 0 0 :=
          hsquare'.trans standardTorusPoint_zero.symm
    obtain ⟨_, n, _, hn⟩ :=
      (standardTorusMk_planeVector_eq_iff
        (4 / 3 : ℝ) (-2 / 3 : ℝ) 0 0).mp hbad
    have hn' : 3 * n = -2 := by
      exact_mod_cast
        (by norm_num at hn ⊢; linarith :
          (3 : ℝ) * (n : ℝ) = -2)
    omega

/-- The order-four reflection residue has exactly two fixed-point options. -/
theorem dihedralFour_residue_eq_diagonalHalfPoint
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationFourMatrix t = t) :
    ∃ i : Fin 2, t = standardTorusHalfPoint i i :=
  integralRotationFour_torus_fixed_eq_halfPoint t hfix

/-- The order-six reflection residue is necessarily zero. -/
theorem dihedralSix_residue_eq_zero
    (t : standardTorus 2)
    (hfix :
      integralMatrixTorusMap integralRotationSixMatrix t = t) :
    t = 0 :=
  integralRotationSix_torus_fixed_eq_zero t hfix

end

end Submission.Catalogue
