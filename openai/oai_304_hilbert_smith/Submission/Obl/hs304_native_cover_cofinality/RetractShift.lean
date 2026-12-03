-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/RetractShift.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.EssImage
import Submission.Obl.hs304_dense_witt_doubling.Density

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Obl.hs304_shift_dense_double_relation_reflection.Dense
open scoped ZeroObject

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]

-- Adapted from this LOT tree, obligation o193, session x0693, commit
-- 1fecdc8, Submission/Obl/hs304_dense_witt_doubling/Density.lean,
-- retract_has_complement and prop_sum_shift_of_retract_dense. The sum of
-- triangles is imported from accepted o214, which retains x0693's credit.
/-- A retract and its shift together belong to any replete cone-closed
subcategory containing the object of which it is a retract. -/
theorem sum_shift_mem_of_retract (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₃]
    {X Y : C} (hY : P Y) (r : Retract X Y) :
    P (X ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨Z, ⟨e⟩⟩ := Submission.Obl.hs304_dense_witt_doubling.retract_has_complement r
  have hXZ : P (X ⊞ Z) := P.prop_of_iso e hY
  obtain ⟨W, a, b, hS⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  let S := Triangle.mk (0 : X ⟶ X) a b
  have hW0 : P (W ⊞ (0 : C)) :=
    P.ext_of_isTriangulatedClosed₃ (sumTriangle S (contractibleTriangle Z))
      (sumTriangle_distinguished _ _ hS (contractible_distinguished Z)) hXZ hXZ
  have hW : P W := P.prop_of_iso (isoBiprodZero (isZero_zero C)).symm hW0
  obtain ⟨eW, _⟩ := exists_iso_binaryBiproduct_of_distTriang S.rotate
    (rot_of_distTriang _ hS) (by simp [S]; rfl)
  exact P.prop_of_iso eW hW

end
end Submission.Obl.hs304_native_cover_cofinality
