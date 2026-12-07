-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakNativeMeasure.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakSpectralMeasure
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Evaluated spectral measures in the same integral native sheaf/Witt group. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304CategoricalForms.Duality
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (D : Submission.Lib.HS304SheafWitt.Duality C)
  (A : D.Form) {S Γ : Type*} [Ring S] (φ : End A.obj →+* S)
  (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
  (P : EvaluatedSpectralProjectors (parentForm D A) φ Γ)

/-- The corrected measure takes values in the original integral native Witt quotient. -/
def evaluatedSharedWittMeasure (E : Set Γ) : Submission.Lib.HS304SheafWitt.WittGroup D :=
  toShared D (formToWitt (parentDuality D) (P.measure hn E))

theorem evaluatedSharedWittMeasure_empty :
    evaluatedSharedWittMeasure D A φ hn P ∅ = 0 := by
  dsimp only [evaluatedSharedWittMeasure]
  rw [P.measure_empty hn, map_zero, map_zero]

theorem evaluatedSharedWittMeasure_univ :
    evaluatedSharedWittMeasure D A φ hn P Set.univ =
      2 • Submission.Lib.HS304SheafWitt.wittClass D A := by
  dsimp only [evaluatedSharedWittMeasure]
  rw [P.measure_univ hn, map_nsmul, map_nsmul]
  change 2 • toShared D (wittClass (parentDuality D) (parentForm D A)) = _
  rw [toShared_wittClass, sharedForm_parentForm]

variable [Linear ℚ C]

theorem evaluatedSharedWittMeasure_union (E F : Set Γ) (hEF : Disjoint E F) :
    evaluatedSharedWittMeasure D A φ hn P (E ∪ F) =
      evaluatedSharedWittMeasure D A φ hn P E +
        evaluatedSharedWittMeasure D A φ hn P F := by
  dsimp only [evaluatedSharedWittMeasure]
  rw [P.measure_union hn E F hEF, map_add, map_add]

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
