-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/NativeRestriction.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/NativeRestriction.lean.
import Submission.Obl.hs304_open_core_image_duality.SupportDuality
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (P : ObjectProperty C) [P.IsTriangulated]
  (Q : ObjectProperty B) [Q.IsTriangulated]
  (D : Duality C) (hP : ∀ X, P X → P (D.obj X))
  (E : Duality B) (hQ : ∀ X, Q X → Q (E.obj X))
  (F : ExactDualityFunctor D E) (hF : ∀ X, P X → Q (F.functor.obj X))

/-- Restrict an actual exact duality functor to two invariant native full
subcategories, using its prescribed comparison rather than choosing one. -/
def restrictedExactFunctor :
    ExactDualityFunctor (SupportDuality.restrictedDuality D P hP)
      (SupportDuality.restrictedDuality E Q hQ) :=
  reflectExact (SupportDuality.restrictedExactInclusion E Q hQ) Q.fullyFaithfulι
    (Q.lift (P.ι ⋙ F.functor) (fun X => hF X.obj X.property))
    (composeExact (SupportDuality.restrictedExactInclusion D P hP) F)
    (Q.liftCompιIso (P.ι ⋙ F.functor) (fun X => hF X.obj X.property))

/-- Restriction commutes with the two actual inclusions, including the
pairing comparison required for natural Witt diagrams. -/
def restrictedExactFunctorComparison :
    DualityFunctor.CompatibleIso
      ((restrictedExactFunctor P Q D hP E hQ F hF).toDualityFunctor.comp
        (SupportDuality.restrictedExactInclusion E Q hQ).toDualityFunctor)
      ((SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor.comp
        F.toDualityFunctor) :=
  reflectDualityFunctorComparison
    (SupportDuality.restrictedExactInclusion E Q hQ).toDualityFunctor Q.fullyFaithfulι
    (Q.lift (P.ι ⋙ F.functor) (fun X => hF X.obj X.property))
    (composeExact (SupportDuality.restrictedExactInclusion D P hP) F).toDualityFunctor
    (Q.liftCompιIso (P.ι ⋙ F.functor) (fun X => hF X.obj X.property))

end
end Submission.Obl.hs304_hemisphere_two_region_base
