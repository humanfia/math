import Submission.NormalFormAssembly

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

@[simp]
theorem crystallographicIntegralCocycle_conjugate_matrix
    (G : CrystallographicGroup 2) (γ : SL(2, ℤ))
    (A : (normalizedLinearPartHom G).range) :
    (((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates
        γ).matrix A : GL (Fin 2) ℤ) =
      conjugatedNormalizedIntegralPointGroupHom G γ A :=
  rfl

/-- The trivial point-group branch has normal form `p1`. -/
theorem wallpaperNormalForm_cyclicOne
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 1)
    (hdet : Nat.card (pointGroupDetHom G).range = 1) :
    Nonempty (WallpaperNormalForm G) := by
  let κ :=
    ((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates
      (1 : SL(2, ℤ))).shift 0 0
  refine ⟨{
    code := .p1
    cocycle := κ
    gauge := isGaugeEquivalentCocycle_conjugate_shift G 1 0 0
    canonical := ?_
  }⟩
  show CanonicalCyclicData κ 1
  refine ⟨1, ?_, ?_, ?_⟩
  · intro A
    rw [normalizedPointGroup_eq_one_of_both_cards_one
      G hrotation hdet A]
    exact Subgroup.one_mem _
  · simp
  · exact κ.residue_one

/-- The half-turn cyclic branch has normal form `p2`. -/
theorem wallpaperNormalForm_cyclicTwo
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 2)
    (hdet : Nat.card (pointGroupDetHom G).range = 1) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderTwo G hrotation
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates
      (1 : SL(2, ℤ))
  have hκ₀Matrix :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix := by
    simpa [κ₀, IntegralTorusCocycle.ofCrystallographicGroup,
      conjugatedNormalizedIntegralPointGroupHom,
      IntegralTorusCocycle.conjugateMatrixHom] using hrMatrix
  obtain ⟨c₀, c₁, hc⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationTwo r.1 hκ₀Matrix
  let κ := κ₀.shift c₀ c₁
  have hfull :=
    full_zpowers_of_orientation_generator G r hr
      (normalizedPointGroup_all_det_one G hdet)
  refine ⟨{
    code := .p2
    cocycle := κ
    gauge := isGaugeEquivalentCocycle_conjugate_shift G 1 c₀ c₁
    canonical := ?_
  }⟩
  show CanonicalCyclicData κ integralRotationTwoMatrix
  exact ⟨r.1, hfull, by simpa [κ] using hκ₀Matrix, hc⟩

/-- The order-three cyclic branch has normal form `p3`. -/
theorem wallpaperNormalForm_cyclicThree
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3)
    (hdet : Nat.card (pointGroupDetHom G).range = 1) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, γ, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderThree_normalForm
      G hrotation
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀Matrix :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeMatrix := by
    exact hrMatrix
  obtain ⟨c₀, c₁, hc⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationThree r.1 hκ₀Matrix
  let κ := κ₀.shift c₀ c₁
  have hfull :=
    full_zpowers_of_orientation_generator G r hr
      (normalizedPointGroup_all_det_one G hdet)
  refine ⟨{
    code := .p3
    cocycle := κ
    gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
    canonical := ?_
  }⟩
  show CanonicalCyclicData κ integralRotationThreeMatrix
  exact ⟨r.1, hfull, by simpa [κ] using hκ₀Matrix, hc⟩

/-- The order-four cyclic branch has normal form `p4`. -/
theorem wallpaperNormalForm_cyclicFour
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 4)
    (hdet : Nat.card (pointGroupDetHom G).range = 1) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, γ, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderFour_normalForm
      G hrotation
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀Matrix :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationFourMatrix := by
    exact hrMatrix
  obtain ⟨c₀, c₁, hc⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationFour r.1 hκ₀Matrix
  let κ := κ₀.shift c₀ c₁
  have hfull :=
    full_zpowers_of_orientation_generator G r hr
      (normalizedPointGroup_all_det_one G hdet)
  refine ⟨{
    code := .p4
    cocycle := κ
    gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
    canonical := ?_
  }⟩
  show CanonicalCyclicData κ integralRotationFourMatrix
  exact ⟨r.1, hfull, by simpa [κ] using hκ₀Matrix, hc⟩

/-- The order-six cyclic branch has normal form `p6`. -/
theorem wallpaperNormalForm_cyclicSix
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 6)
    (hdet : Nat.card (pointGroupDetHom G).range = 1) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, γ, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderSix_normalForm
      G hrotation
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀Matrix :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationSixMatrix := by
    exact hrMatrix
  obtain ⟨c₀, c₁, hc⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationSix r.1 hκ₀Matrix
  let κ := κ₀.shift c₀ c₁
  have hfull :=
    full_zpowers_of_orientation_generator G r hr
      (normalizedPointGroup_all_det_one G hdet)
  refine ⟨{
    code := .p6
    cocycle := κ
    gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
    canonical := ?_
  }⟩
  show CanonicalCyclicData κ integralRotationSixMatrix
  exact ⟨r.1, hfull, by simpa [κ] using hκ₀Matrix, hc⟩

end

end Submission.Catalogue
