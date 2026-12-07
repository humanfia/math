import Submission.WallpaperNormalFormCyclic

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The three reflection-only wallpaper normal forms `pm`, `pg`, and `cm`. -/
theorem wallpaperNormalForm_dihedralOne
    (G : CrystallographicGroup 2)
    (hrotation :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 1)
    (hdet : Nat.card (pointGroupDetHom G).range = 2) :
    Nonempty (WallpaperNormalForm G) := by
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hrotation
  have hr :
      ∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers
          (1 : normalizedIntegralOrientationPointGroup G) := by
    intro x
    have hx : x = 1 := (hu x).trans (hu 1).symm
    rw [hx]
    exact Subgroup.one_mem _
  obtain ⟨s, hsDet⟩ :=
    exists_normalizedPointGroup_det_eq_neg_one G hdet
  obtain ⟨γ, hsShape⟩ :=
    exists_canonicalReflection_basis G s hsDet
  let κ₀ :=
    (IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ
  have hcoverage :=
    full_dihedral_coverage G
      (1 : normalizedIntegralOrientationPointGroup G) hr s hsDet
  have hsSq := normalizedPointGroup_reflection_sq G s hsDet
  rcases hsShape with hsSplit | hsNonsplit
  · have hsMatrix :
        (κ₀.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
          splitIntegralReflectionMatrix := by
      exact hsSplit
    obtain ⟨i, c₀, c₁, hsResidue⟩ :=
      κ₀.exists_shift_splitReflection_normalForm s hsSq hsMatrix
    let κ := κ₀.shift c₀ c₁
    fin_cases i
    · refine ⟨{
        code := .pm
        cocycle := κ
        gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
        canonical := ?_
      }⟩
      show
        CanonicalDihedralData κ 1 splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 0 0)
      exact
        ⟨1, s, hcoverage, by simp [κ],
          by simpa [κ] using hsMatrix, κ.residue_one, hsResidue⟩
    · refine ⟨{
        code := .pg
        cocycle := κ
        gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
        canonical := ?_
      }⟩
      show
        CanonicalDihedralData κ 1 splitIntegralReflectionMatrix
          (· = standardTorusHalfPoint 1 0)
      exact
        ⟨1, s, hcoverage, by simp [κ],
          by simpa [κ] using hsMatrix, κ.residue_one, hsResidue⟩
  · have hsMatrix :
        (κ₀.matrix s : Matrix (Fin 2) (Fin 2) ℤ) =
          nonsplitIntegralReflectionMatrix := by
      exact hsNonsplit
    obtain ⟨c₀, c₁, hsResidue⟩ :=
      κ₀.exists_shift_nonsplitReflection_eq_zero s hsSq hsMatrix
    let κ := κ₀.shift c₀ c₁
    refine ⟨{
      code := .cm
      cocycle := κ
      gauge := isGaugeEquivalentCocycle_conjugate_shift G γ c₀ c₁
      canonical := ?_
    }⟩
    show
      CanonicalDihedralData κ 1 nonsplitIntegralReflectionMatrix
        (· = 0)
    exact
      ⟨1, s, hcoverage, by simp [κ],
        by simpa [κ] using hsMatrix, κ.residue_one, hsResidue⟩

end

end Submission.Catalogue
