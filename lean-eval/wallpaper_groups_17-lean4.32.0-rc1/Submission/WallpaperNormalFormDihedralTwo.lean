import Submission.WallpaperNormalFormDihedralOne

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The four order-two dihedral wallpaper normal forms. -/
theorem wallpaperNormalForm_dihedralTwo
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 2)
    (hdet : Nat.card (pointGroupDetHom G).range = 2) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨r, hr, hrRawMatrix⟩ :=
    normalizedIntegralOrientation_generator_orderTwo G hrotation
  obtain ⟨s, hsDet⟩ :=
    exists_normalizedPointGroup_det_eq_neg_one G hdet
  obtain ⟨γ, hrMatrix, hsShape⟩ :=
    exists_orderTwo_canonicalRotationAndReflection
      G r hrRawMatrix s hsDet
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hκ₀r :
      (κ₀.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix :=
    hrMatrix
  obtain ⟨c₀, c₁, hrResidue⟩ :=
    κ₀.exists_shift_eq_zero_of_rotationTwo r.1 hκ₀r
  let κ₁ := κ₀.shift c₀ c₁
  have hκ₁r :
      (κ₁.matrix r.1 : Matrix (Fin 2) (Fin 2) ℤ) =
        integralRotationTwoMatrix := by
    simpa [κ₁] using hκ₀r
  have hcoverage := full_dihedral_coverage G r hr s hsDet
  have hsSq := normalizedPointGroup_reflection_sq G s hsDet
  have hdihedral :=
    normalizedPointGroup_dihedral_cocycle_relation G r s hsDet
  rcases hsShape with hsSplit | hsNonsplit
  · have hκ₁s :
        (κ₁.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix := by
      change
        (conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) =
            splitIntegralReflectionMatrix
      exact hsSplit
    obtain ⟨i, j, hsResidue⟩ :=
      κ₁.splitDihedralTwo_residue_eq_halfPoint
        r.1 s hrResidue hdihedral hκ₁r
    fin_cases i <;> fin_cases j
    · refine ⟨{
        code := .pmm
        cocycle := κ₁
        gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
        canonical := ?_
      }⟩
      show
        CanonicalDihedralData κ₁ integralRotationTwoMatrix
          splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 0 0)
      exact
        ⟨r.1, s, hcoverage, hκ₁r, hκ₁s, hrResidue, hsResidue⟩
    · refine ⟨{
        code := .pmg
        cocycle := κ₁
        gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
        canonical := ?_
      }⟩
      show
        CanonicalDihedralData κ₁ integralRotationTwoMatrix
          splitIntegralReflectionMatrix
          (fun t =>
            t = standardTorusHalfPoint 1 0 ∨
              t = standardTorusHalfPoint 0 1)
      exact
        ⟨r.1, s, hcoverage, hκ₁r, hκ₁s, hrResidue,
          Or.inr hsResidue⟩
    · refine ⟨{
        code := .pmg
        cocycle := κ₁
        gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
        canonical := ?_
      }⟩
      show
        CanonicalDihedralData κ₁ integralRotationTwoMatrix
          splitIntegralReflectionMatrix
          (fun t =>
            t = standardTorusHalfPoint 1 0 ∨
              t = standardTorusHalfPoint 0 1)
      exact
        ⟨r.1, s, hcoverage, hκ₁r, hκ₁s, hrResidue,
          Or.inl hsResidue⟩
    · refine ⟨{
        code := .pgg
        cocycle := κ₁
        gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
        canonical := ?_
      }⟩
      show
        CanonicalDihedralData κ₁ integralRotationTwoMatrix
          splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 1 1)
      exact
        ⟨r.1, s, hcoverage, hκ₁r, hκ₁s, hrResidue, hsResidue⟩
  · have hκ₁s :
        (κ₁.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix := by
      change
        (conjugatedNormalizedIntegralPointGroupHom G γ s :
          Matrix (Fin 2) (Fin 2) ℤ) =
            nonsplitIntegralReflectionMatrix
      exact hsNonsplit
    obtain ⟨d₀, d₁, hrResidue', hsResidue⟩ :=
      κ₁.exists_fixedShift_nonsplitDihedralTwo_eq_zero
        r.1 s hrResidue hdihedral hsSq hκ₁r hκ₁s
    let κ₂ := κ₁.shift d₀ d₁
    have hκ₁Gauge :
        IsGaugeEquivalentCocycle G κ₁ :=
      isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
    refine ⟨{
      code := .cmm
      cocycle := κ₂
      gauge := hκ₁Gauge.shift d₀ d₁
      canonical := ?_
    }⟩
    show
      CanonicalDihedralData κ₂ integralRotationTwoMatrix
        nonsplitIntegralReflectionMatrix (· = 0)
    exact
      ⟨r.1, s, hcoverage, by simpa [κ₂] using hκ₁r,
        by simpa [κ₂] using hκ₁s, hrResidue', hsResidue⟩

end

end Submission.Catalogue
