import Submission.WallpaperNormalFormDihedralTwo

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The two order-three dihedral wallpaper normal forms. -/
theorem wallpaperNormalForm_dihedralThree
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3)
    (hdet : Nat.card (pointGroupDetHom G).range = 2) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, γ, hrMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderThree_normalForm
      G hrotation
  obtain ⟨s, hsDet⟩ :=
    exists_normalizedPointGroup_det_eq_neg_one G hdet
  have hsCanonical :=
    exists_orderThree_canonicalReflection G γ r s hsDet hrMatrix
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀r :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeMatrix :=
    hrMatrix
  obtain ⟨c₀, c₁, hrResidue⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationThree r.1 hκ₀r
  let κ₁ := κ₀.shift c₀ c₁
  have hκ₁r :
      (κ₁.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationThreeMatrix := by
    simpa [κ₁] using hκ₀r
  rcases hsCanonical with heven | hodd
  · obtain ⟨s', hs'Det, hs'Matrix⟩ := heven
    have hκ₁s :
        (κ₁.matrix s' : Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix := by
      change
        (conjugatedNormalizedIntegralPointGroupHom G γ s' :
          Matrix (Fin 2) (Fin 2) ℤ) =
            nonsplitIntegralReflectionMatrix
      exact hs'Matrix
    have hcoverage := full_dihedral_coverage G r hr s' hs'Det
    have hdihedral :=
      normalizedPointGroup_dihedral_cocycle_relation G r s' hs'Det
    obtain ⟨d₀, d₁, hrResidue', hsResidue⟩ :=
      κ₁.exists_fixedShift_dihedralThree_even_eq_zero
        r.1 s' hrResidue hdihedral hκ₁r hκ₁s
    let κ₂ := κ₁.shift d₀ d₁
    have hκ₁Gauge :
        IsGaugeEquivalentCocycle G κ₁ :=
      isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
    refine ⟨{
      code := .p3m1
      cocycle := κ₂
      gauge := hκ₁Gauge.shift d₀ d₁
      canonical := ?_
    }⟩
    show
      CanonicalDihedralData κ₂ integralRotationThreeMatrix
        nonsplitIntegralReflectionMatrix (· = 0)
    exact
      ⟨r.1, s', hcoverage, by simpa [κ₂] using hκ₁r,
        by simpa [κ₂] using hκ₁s, hrResidue', hsResidue⟩
  · obtain ⟨s', hs'Det, hs'Matrix⟩ := hodd
    have hκ₁s :
        (κ₁.matrix s' : Matrix (Fin 2) (Fin 2) ℤ) =
          oddHexagonalReflectionMatrix := by
      change
        (conjugatedNormalizedIntegralPointGroupHom G γ s' :
          Matrix (Fin 2) (Fin 2) ℤ) =
            oddHexagonalReflectionMatrix
      exact hs'Matrix
    have hcoverage := full_dihedral_coverage G r hr s' hs'Det
    have hdihedral :=
      normalizedPointGroup_dihedral_cocycle_relation G r s' hs'Det
    have hsSq := normalizedPointGroup_reflection_sq G s' hs'Det
    have hsResidue :=
      κ₁.dihedralThree_odd_residue_eq_zero
        r.1 s' hrResidue hdihedral hsSq hκ₁r hκ₁s
    refine ⟨{
      code := .p31m
      cocycle := κ₁
      gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
      canonical := ?_
    }⟩
    show
      CanonicalDihedralData κ₁ integralRotationThreeMatrix
        oddHexagonalReflectionMatrix (· = 0)
    exact
      ⟨r.1, s', hcoverage, hκ₁r, hκ₁s,
        hrResidue, hsResidue⟩

end

end Submission.Catalogue
