import Submission.Obl.hs304_shift_dense_double_relation_reflection.Reverse
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Presentation

set_option autoImplicit false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] {DA : Duality A} {DC : Duality C}

/-- Stable doubled lifting reflects membership in the native Witt relation subgroup. -/
theorem double_relation_reflection (G : ExactDualityFunctor DA DC)
    (hfull : G.functor.Full) (hfaithful : G.functor.Faithful)
    (hdense : ∀ Y : C, G.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧))
    (z : FreeAbelianGroup DA.Form)
    (hz : FreeAbelianGroup.map G.toDualityFunctor.mapForm z ∈ wittRelations DC) :
    2 • z ∈ wittRelations DA := by
  letI := hfull
  letI := hfaithful
  exact double_relation_reflection_of_reverse G.toDualityFunctor
    (reverseWittMap G hdense) (reverseWittMap_mapForm G hdense) z hz

end Submission.Obl.hs304_shift_dense_double_relation_reflection
