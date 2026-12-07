import Submission.RealizationLatticeCoordinates
import Submission.CanonicalRepresentatives

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/--
For a concrete realization, orientation reversal is read directly from the
determinants of its finite integral matrix representation.
-/
theorem hasOrientationReversing_extensionSubgroup_iff
    (R : EuclideanCocycleRealization P) :
    HasOrientationReversing R.extensionSubgroup ↔
      ∃ A : P,
        ((Matrix.GeneralLinearGroup.det (R.cocycle.matrix A) : ℤˣ) : ℤ) =
          -1 := by
  constructor
  · rintro ⟨A, hA, hdet⟩
    rw [R.linearParts_extensionSubgroup] at hA
    rcases hA with ⟨a, rfl⟩
    exact
      ⟨a, (R.linearEquiv_det_eq_neg_one_iff_matrix_det a).mp hdet⟩
  · rintro ⟨a, hdet⟩
    refine
      ⟨(R.linear a).toLinearEquiv, ?_,
        (R.linearEquiv_det_eq_neg_one_iff_matrix_det a).mpr hdet⟩
    rw [R.linearParts_extensionSubgroup]
    exact ⟨a, rfl⟩

end EuclideanCocycleRealization

/-- The catalogue point-group tag records exactly whether orientation reversers occur. -/
theorem WallpaperCode.hasOrientationReversing_representative
    (code : WallpaperCode) :
    HasOrientationReversing code.representative.1 ↔
      code.pointGroupKind.hasReflection = true := by
  change
    HasOrientationReversing
        (@EuclideanCocycleRealization.extensionSubgroup
          code.realization.P code.realization.group
          code.realization.realization) ↔
      code.pointGroupKind.hasReflection = true
  rw [@EuclideanCocycleRealization.hasOrientationReversing_extensionSubgroup_iff
    code.realization.P code.realization.group
    code.realization.realization]
  letI : Fintype code.realization.P := code.realization.fintype
  cases code <;> decide

/-- Affinely equivalent representatives have the same orientation tag. -/
theorem WallpaperCode.hasReflection_eq_of_affinelyEquivalent
    {c d : WallpaperCode}
    (h : AffinelyEquivalent c.representative.1 d.representative.1) :
    c.pointGroupKind.hasReflection =
      d.pointGroupKind.hasReflection := by
  have horient :=
    AffinelyEquivalent.hasOrientationReversing_iff h
  rw [c.hasOrientationReversing_representative,
    d.hasOrientationReversing_representative] at horient
  cases hc : c.pointGroupKind.hasReflection <;>
    cases hd : d.pointGroupKind.hasReflection <;>
      simp_all

end

end Submission.Catalogue
