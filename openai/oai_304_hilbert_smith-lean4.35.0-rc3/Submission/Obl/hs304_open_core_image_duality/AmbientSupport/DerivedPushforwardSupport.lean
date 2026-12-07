-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/DerivedPushforwardSupport.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/DerivedPushforwardSupport.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PushforwardSupport
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedZeroTerms
import Submission.Lib.HS304DerivedSheaves.DerivedComposition
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves

/-!
# Compact image support of actual derived direct images

The ordinary stalk vanishes off the closed image for every source sheaf.
Accepted derived composition and injective models lift this vanishing
to every bounded below source complex.
-/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open scoped Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y : TopCat.{0}}

local instance sheafEnoughInjectives (Z : TopCat.{0}) :
    EnoughInjectives (TopCat.Sheaf (ModuleCat.{0} K) Z) :=
  Submission.Lib.HS304DerivedSheaves.sheaf_enoughInjectives K Z

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- Every actual derived direct image vanishes on derived stalks outside
the closed image of the underlying map. -/
theorem derivedPushforward_stalk_isZero_of_not_mem_range
    (q : X ⟶ Y) (hq : IsClosed (range q))
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (y : Y) (hy : y ∉ range q) :
    IsZero ((sheafStalk y).rightDerivedFunctorPlus.obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlus.obj A)) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  let S := sheafStalk (K := K) y
  have hzero : IsZero ((P ⋙ S).rightDerivedFunctorPlus.obj A) :=
    rightDerivedFunctorPlus_isZero_of_obj_isZero (P ⋙ S)
      (fun F => pushforward_stalk_isZero_of_not_mem_range q hq F y hy) A
  exact IsZero.of_iso hzero
    ((Submission.Lib.HS304DerivedSheaves.derivedCompositionIso P S).app A).symm

/-- For a compact source and Hausdorff target, the same compact image
bounds the derived stalk support of every direct-image complex. -/
theorem compact_source_derivedPushforward_stalk_isZero [CompactSpace X] [T2Space Y]
    (q : X ⟶ Y) (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (y : Y) (hy : y ∉ range q) :
    IsZero ((sheafStalk y).rightDerivedFunctorPlus.obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlus.obj A)) :=
  derivedPushforward_stalk_isZero_of_not_mem_range q
    (isCompact_range q.hom.continuous).isClosed A y hy

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
