-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file BackwardDuality.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.PullbackDuality
import Submission.Lib.HS304TranslatedDuality.Signs
import Submission.Obl.hs304_compact_support_image_duality.ExactFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TranslatedDuality

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

local instance backwardShift : (shiftFunctor C (1 : ℤ)).CommShift ℤ :=
  signedShiftCommShift (C := C)

local instance backwardShiftTriangulated : (shiftFunctor C (1 : ℤ)).IsTriangulated :=
  ⟨signedShift_distinguished⟩

/-- Cancellation and the native connecting comparison identify the
backward dual functor after one exact shift. -/
def backwardComparison (D : Duality C) (hD : D.IsExact) :
    (D.functor ⋙ shiftFunctor C (-1 : ℤ)) ⋙ shiftFunctor C (1 : ℤ) ≅
      (shiftFunctor C (1 : ℤ)).op ⋙ (translatedDuality D hD).functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D.functor
      (shiftFunctorCompIsoId C (-1 : ℤ) (1 : ℤ) (by norm_num)) ≪≫
    Functor.rightUnitor _ ≪≫ dualConnectingIso D

/-- The inverse translation uses the literal functor X ↦ (D X)[-1].
Its biduality and signed shifts come from the exact connecting comparison. -/
def backwardDuality (D : Duality C) (hD : D.IsExact) : Duality C :=
  pullbackDuality (shiftFunctor C (1 : ℤ)) (translatedDuality D hD)
    (D.functor ⋙ shiftFunctor C (-1 : ℤ)) (backwardComparison D hD)

theorem backwardDuality_functor (D : Duality C) (hD : D.IsExact) :
    (backwardDuality D hD).functor = D.functor ⋙ shiftFunctor C (-1 : ℤ) := rfl

def backwardShiftFunctor (D : Duality C) (hD : D.IsExact) :
    ExactDualityFunctor (backwardDuality D hD) (translatedDuality D hD) :=
  pullbackExactDualityFunctor (shiftFunctor C (1 : ℤ)) (translatedDuality D hD)
    (D.functor ⋙ shiftFunctor C (-1 : ℤ)) (backwardComparison D hD)

theorem backwardDuality_exact (D : Duality C) (hD : D.IsExact) :
    (backwardDuality D hD).IsExact :=
  pullbackDuality_isExact (shiftFunctor C (1 : ℤ)) (translatedDuality D hD)
    (D.functor ⋙ shiftFunctor C (-1 : ℤ)) (backwardComparison D hD)
    (translatedDuality_exact D hD)

variable {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
    {D : Duality C} {E : Duality B}

/-- Individual exact functors translate backward with precisely the same
underlying functor. -/
def backwardFunctor (hD : D.IsExact) (hE : E.IsExact)
    (F : ExactDualityFunctor D E) :
    ExactDualityFunctor (backwardDuality D hD) (backwardDuality E hE) := by
  let J := backwardShiftFunctor E hE
  let G := Submission.Obl.hs304_compact_support_image_duality.composeExact
    (backwardShiftFunctor D hD) (translatedFunctor hD hE F)
  letI := F.commShift
  exact Submission.Obl.hs304_compact_support_image_duality.reflectExact J
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor B (1 : ℤ)))
    F.functor G (F.functor.commShiftIso (1 : ℤ)).symm

theorem backwardFunctor_functor (hD : D.IsExact) (hE : E.IsExact)
    (F : ExactDualityFunctor D E) :
    (backwardFunctor hD hE F).functor = F.functor := rfl

end

end Submission.Obl.hs304_translated_region_contraction
