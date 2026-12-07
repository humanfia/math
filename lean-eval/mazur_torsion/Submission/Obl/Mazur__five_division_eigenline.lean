import Mathlib
import ChallengeDeps
import Submission.Lib.TateNormalForm
import Submission.Obl.Mazur__five_division_eigenline.Sections
theorem Submission.Mazur.five_division_eigenline : ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (t : K) (ht : t ≠ 0) [(Submission.Lib.TateNormalForm.tateCurve t t).IsElliptic] (x y : K) (hxy : (Submission.Lib.TateNormalForm.tateCurve t t).toAffine.Nonsingular x y), 5 • (WeierstrassCurve.Affine.Point.some x y hxy) = -(Submission.Lib.TateNormalForm.tatePoint t t ht) → ∃ h : K, h ^ 5 = t ∧ h * ((h ^ 2 - h + 1) * x - t) * y = x * ((x - h ^ 4) * (x - t) - h ^ 7 * x) := by
  intro K _ _ _ t ht _ x y hxy h5
  obtain ⟨O⟩ := Submission.Obl.Mazur__five_division_eigenline.exists_orbit ht hxy h5
  exact Submission.Obl.Mazur__five_division_eigenline.orbit_eigenline O
