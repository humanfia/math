-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/NativeWittEquivalence.lean; only the namespace is renamed.
import Submission.Lib.HS304WittTransport.WittEquivalence
import Submission.Obl.hs304_witt_zero_stably_neutral.Presentation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    [HasBinaryBiproducts C]
    {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
    [HasBinaryBiproducts B]
    {D : Duality C} {E : Duality B}
    (F : ExactDualityFunctor D E) [F.functor.IsEquivalence]

/-- The accepted equivalence and stabilization theorems give the prescribed
native Witt map as an integral equivalence. -/
def nativeWittEquivalence : WittGroup D ≃+ WittGroup E :=
  Submission.Lib.HS304WittTransport.nativeWittEquivOfStable F
    (fun _ h => Submission.Obl.hs304_witt_zero_stably_neutral.Stable.neutral_sum
      (Submission.Obl.hs304_witt_zero_stably_neutral.stable_of_witt_zero h))

theorem nativeMapWittGroup_bijective_of_equivalence :
    Function.Bijective (nativeMapWittGroup F) :=
  (nativeWittEquivalence F).bijective

end
end Submission.Obl.hs304_hemisphere_two_region_base
