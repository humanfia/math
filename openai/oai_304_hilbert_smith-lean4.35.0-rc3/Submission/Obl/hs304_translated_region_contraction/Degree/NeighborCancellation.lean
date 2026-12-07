-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file NeighborCancellation.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.BackwardDuality
import Submission.Obl.hs304_translated_region_contraction.Degree.SuspensionDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (D : Duality C) (hD : D.IsExact)

/-- A forward neighbor of the backward translation is exactly equivalent
to the original duality on its unchanged carrier category. -/
def backwardNeighborCancellation :
    ExactDualityFunctor
      (neighborDuality (backwardDuality D hD) (backwardDuality_exact D hD)) D := by
  let J := suspensionExactFunctor D hD
  let G := neighborFunctor (backwardDuality_exact D hD) (translatedDuality_exact D hD)
    (backwardShiftFunctor D hD)
  have hJ : J.functor.FullyFaithful := by
    change (shiftFunctor C (1 : ℤ)).FullyFaithful
    exact Functor.FullyFaithful.ofFullyFaithful _
  exact Submission.Obl.hs304_compact_support_image_duality.reflectExact J hJ (𝟭 C) G
    (Functor.leftUnitor (shiftFunctor C (1 : ℤ)))

theorem backwardNeighborCancellation_underlying :
    (backwardNeighborCancellation D hD).functor = 𝟭 C := rfl

end

end Submission.Obl.hs304_translated_region_contraction
