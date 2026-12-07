import Submission.WallpaperNormalFormDihedralThree

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The two order-four dihedral wallpaper normal forms. -/
theorem wallpaperNormalForm_dihedralFour
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 4)
    (hdet : Nat.card (pointGroupDetHom G).range = 2) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, γ, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderFour_normalForm
      G hrotation
  obtain ⟨s, hsDet⟩ :=
    exists_normalizedPointGroup_det_eq_neg_one G hdet
  obtain ⟨s', hs'Det, hs'Matrix⟩ :=
    exists_orderFour_canonicalReflection G γ r s hsDet hrMatrix
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀r :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationFourMatrix :=
    hrMatrix
  obtain ⟨c₀, c₁, hrResidue⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationFour r.1 hκ₀r
  let κ := κ₀.shift c₀ c₁
  have hκr :
      (κ.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationFourMatrix := by
    simpa [κ] using hκ₀r
  have hκs :
      (κ.matrix s' : Matrix (Fin 2) (Fin 2) ℤ) =
        splitIntegralReflectionMatrix := by
    change
      (conjugatedNormalizedIntegralPointGroupHom G γ s' :
        Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix
    exact hs'Matrix
  have hcoverage := full_dihedral_coverage G r hr s' hs'Det
  have hdihedral :=
    normalizedPointGroup_dihedral_cocycle_relation G r s' hs'Det
  obtain ⟨i, hsResidue⟩ :=
    κ.dihedralFour_residue_normalForm
      r.1 s' hrResidue hdihedral hκr
  fin_cases i
  · refine ⟨{
      code := .p4m
      cocycle := κ
      gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
      canonical := ?_
    }⟩
    show
      CanonicalDihedralData κ integralRotationFourMatrix
        splitIntegralReflectionMatrix
        (· = standardTorusHalfPoint 0 0)
    exact
      ⟨r.1, s', hcoverage, hκr, hκs, hrResidue, hsResidue⟩
  · refine ⟨{
      code := .p4g
      cocycle := κ
      gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
      canonical := ?_
    }⟩
    show
      CanonicalDihedralData κ integralRotationFourMatrix
        splitIntegralReflectionMatrix
        (· = standardTorusHalfPoint 1 1)
    exact
      ⟨r.1, s', hcoverage, hκr, hκs, hrResidue, hsResidue⟩

/-- The unique order-six dihedral wallpaper normal form. -/
theorem wallpaperNormalForm_dihedralSix
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 6)
    (hdet : Nat.card (pointGroupDetHom G).range = 2) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, γ, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderSix_normalForm
      G hrotation
  obtain ⟨s, hsDet⟩ :=
    exists_normalizedPointGroup_det_eq_neg_one G hdet
  obtain ⟨s', hs'Det, hs'Matrix⟩ :=
    exists_orderSix_canonicalReflection G γ r s hsDet hrMatrix
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀r :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationSixMatrix :=
    hrMatrix
  obtain ⟨c₀, c₁, hrResidue⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationSix r.1 hκ₀r
  let κ := κ₀.shift c₀ c₁
  have hκr :
      (κ.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationSixMatrix := by
    simpa [κ] using hκ₀r
  have hκs :
      (κ.matrix s' : Matrix (Fin 2) (Fin 2) ℤ) =
        nonsplitIntegralReflectionMatrix := by
    change
      (conjugatedNormalizedIntegralPointGroupHom G γ s' :
        Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix
    exact hs'Matrix
  have hcoverage := full_dihedral_coverage G r hr s' hs'Det
  have hdihedral :=
    normalizedPointGroup_dihedral_cocycle_relation G r s' hs'Det
  have hsResidue :=
    κ.dihedralSix_residue_eq_zero
      r.1 s' hrResidue hdihedral hκr
  refine ⟨{
    code := .p6m
    cocycle := κ
    gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
    canonical := ?_
  }⟩
  show
    CanonicalDihedralData κ integralRotationSixMatrix
      nonsplitIntegralReflectionMatrix (· = 0)
  exact
    ⟨r.1, s', hcoverage, hκr, hκs, hrResidue, hsResidue⟩

/--
Every planar crystallographic group has one of the seventeen canonical
wallpaper normal forms.
-/
theorem exists_wallpaperNormalForm
    (G : CrystallographicGroup 2) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨k, hrotation, hdet⟩ := exists_planarPointGroupKind G
  cases k with
  | cyclicOne =>
      exact wallpaperNormalForm_cyclicOne G hrotation hdet
  | cyclicTwo =>
      exact wallpaperNormalForm_cyclicTwo G hrotation hdet
  | cyclicThree =>
      exact wallpaperNormalForm_cyclicThree G hrotation hdet
  | cyclicFour =>
      exact wallpaperNormalForm_cyclicFour G hrotation hdet
  | cyclicSix =>
      exact wallpaperNormalForm_cyclicSix G hrotation hdet
  | dihedralOne =>
      exact wallpaperNormalForm_dihedralOne G hrotation hdet
  | dihedralTwo =>
      exact wallpaperNormalForm_dihedralTwo G hrotation hdet
  | dihedralThree =>
      exact wallpaperNormalForm_dihedralThree G hrotation hdet
  | dihedralFour =>
      exact wallpaperNormalForm_dihedralFour G hrotation hdet
  | dihedralSix =>
      exact wallpaperNormalForm_dihedralSix G hrotation hdet

end

end Submission.Catalogue
