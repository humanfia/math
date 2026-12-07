-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/RowCombination.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Disk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

/-- A list of weighted integer rows can be read on a rational matrix with
any finite row indexing, including repeated choices of the same row. -/
theorem rational_row_combination {I J : Type*} [Fintype J] (D : Matrix J I ℚ)
    (column : I → Key) (row : BasisState → Chain) (w : Witness)
    (realize : ∀ t ∈ w, ∃ j, ∀ i, D j i = (sumAt (row t.1) (column i) : ℚ)) :
    ∃ f : Matrix Unit J ℚ, ∀ i, (f * D) () i =
      ((w.map fun t => t.2 * sumAt (row t.1) (column i)).sum : ℤ) := by
  classical
  induction w with
  | nil => exact ⟨0, fun i => by simp⟩
  | cons a w ih =>
    obtain ⟨j,hj⟩ := realize a List.mem_cons_self
    obtain ⟨f,hf⟩ := ih fun t ht => realize t (List.mem_cons_of_mem _ ht)
    let e : Matrix Unit J ℚ := fun _ k => if k = j then a.2 else 0
    refine ⟨e + f, fun i => ?_⟩
    rw [Matrix.add_mul, Matrix.add_apply, hf]
    rw [Matrix.mul_apply]
    simp [e, ite_mul, hj]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
