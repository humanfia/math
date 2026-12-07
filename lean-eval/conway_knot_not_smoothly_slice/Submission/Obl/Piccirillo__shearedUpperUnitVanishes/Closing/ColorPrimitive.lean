-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ColorPrimitive.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Coverage

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

theorem primitive_color (a : BasisState) :
    (primitive.map fun t => (t.2 : ℂ) * colorDifferential 12 leftTable.disk rightTable.disk 1 t.1 a).sum =
      2 * colorMark 12 leftTable.disk rightTable.disk 1 a := by
  have h := congrArg (fun k : ℤ => (k : ℂ)) (primitive_closes a.key)
  push_cast at h
  rw [← cast_markedRow a checkedShapes_valid mark_covered, ← h]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  rw [Function.comp_apply, Int.cast_mul, cast_differentialRow a checkedShapes_valid
    ((List.all_eq_true.mp primitive_covered) t ht)]

/-- The rational complex is solved if the differential and mark are the
common-color Fourier entries of the two marked terminal disk tables. -/
theorem primitive_color_matrix {I J : Type*} [Fintype J] (D : Matrix J I ℚ)
    (U : Matrix Unit I ℚ) (column : I → BasisState)
    (rows : ∀ t ∈ primitive, ∃ j, ∀ i,
      (D j i : ℂ) = colorDifferential 12 leftTable.disk rightTable.disk 1 t.1 (column i))
    (mark : ∀ i, (U () i : ℂ) = colorMark 12 leftTable.disk rightTable.disk 1 (column i)) :
    ∃ f : Matrix Unit J ℚ, f * D = U := by
  apply primitive_matrix_on D U (fun i => (column i).key)
  · intro t ht
    obtain ⟨j,hj⟩ := rows t ht
    refine ⟨j,fun i => ?_⟩
    have e := (hj i).trans (cast_differentialRow (column i) checkedShapes_valid
      ((List.all_eq_true.mp primitive_covered) t ht)).symm
    exact_mod_cast e
  · intro i
    have e := (mark i).trans (cast_markedRow (column i) checkedShapes_valid mark_covered).symm
    exact_mod_cast e

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
