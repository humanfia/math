-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Verdier/CoverFunctor.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/Verdier/CoverFunctor.lean. Earlier credits are retained.
-- Adapted from the same LOT tree, o194 session x0692, commit c99bb561c4b424bd91380ff6ebd591f4801f641c.
-- Source: Submission/Obl/hs304_geometric_pole_rows/Verdier/CoverFunctor.lean.
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.Native
import Submission.Obl.hs304_open_core_image_duality.SupportDuality
import Submission.Lib.HS304SemialgebraicWitt.ExactFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_hemisphere_two_region_base.Verdier

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.ObjectProperty
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u

variable {C : Type 1} [Category.{1} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (D : Duality C) (hD : D.IsExact)
  (P Q : ObjectProperty C) [P.IsTriangulated] [Q.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]
  (hP : ∀ X, P X → P (D.obj X)) (hQ : ∀ X, Q X → Q (D.obj X))

include hD in
/-- Exactness of the inherited native duality on the second support subcategory. -/
theorem coverRestricted_isExact :
    (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ).IsExact := by
  let F := Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedExactInclusion D Q hQ
  letI : F.functor.Full := inferInstanceAs Q.ι.Full
  letI : F.functor.Faithful := inferInstanceAs Q.ι.Faithful
  exact Submission.Lib.HS304SemialgebraicWitt.native_exact_of_full_faithful F hD

include hP in
/-- Both support conditions are retained by the restricted native duality. -/
theorem coverIntersection_dual_stable :
    ∀ X : Q.FullSubcategory, (P.inverseImage Q.ι) X →
      (P.inverseImage Q.ι)
        ((Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ).obj X) := by
  intro X hX
  exact hP X.obj hX

/-- The actual duality of the intersection-support quotient. -/
noncomputable def coverSourceDuality :
    Duality (P.inverseImage Q.ι).trW.Localization :=
  nativeQuotientDuality (P.inverseImage Q.ι)
    (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ)
    (coverRestricted_isExact D hD Q hQ)
    (coverIntersection_dual_stable D P Q hP hQ)

theorem coverSourceDuality_isExact :
    (coverSourceDuality D hD P Q hP hQ).IsExact :=
  nativeQuotientDuality_isExact (P.inverseImage Q.ι)
    (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ)
    (coverRestricted_isExact D hD Q hQ)
    (coverIntersection_dual_stable D P Q hP hQ)

/-- Inclusion of the second support subcategory followed by the whole-space
Verdier projection, retaining both actual duality comparisons. -/
noncomputable def coverComposedFunctor :
    ExactDualityFunctor
      (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ)
      (nativeQuotientDuality P D hD hP) :=
  Submission.Obl.hs304_open_core_image_duality.composeExact
    (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedExactInclusion D Q hQ)
    (nativeQuotientFunctor P D hD hP)

theorem coverComposed_inverts :
    (P.inverseImage Q.ι).trW.IsInvertedBy (coverComposedFunctor D hD P Q hP hQ).functor :=
  ObjectProperty.inverseImage_trW_isInverted P Q.ι P.trW.Q

/-- The genuine horizontal germ functor between the two actual quotients. -/
noncomputable def nativeCoverFunctor :
    ExactDualityFunctor (coverSourceDuality D hD P Q hP hQ)
      (nativeQuotientDuality P D hD hP) :=
  nativeLiftedExactFunctor (P.inverseImage Q.ι)
    (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ)
    (coverRestricted_isExact D hD Q hQ)
    (coverIntersection_dual_stable D P Q hP hQ)
    (nativeQuotientDuality P D hD hP) (coverComposedFunctor D hD P Q hP hQ)
    (coverComposed_inverts D hD P Q hP hQ)

/-- Its actual localization square, before passing to Witt groups. -/
noncomputable def nativeCoverFunctorFac :
    (P.inverseImage Q.ι).trW.Q ⋙ (nativeCoverFunctor D hD P Q hP hQ).functor ≅
      Q.ι ⋙ P.trW.Q :=
  nativeLiftedFunctorFac (P.inverseImage Q.ι)
    (Submission.Obl.hs304_open_core_image_duality.SupportDuality.restrictedDuality D Q hQ)
    (coverRestricted_isExact D hD Q hQ)
    (coverIntersection_dual_stable D P Q hP hQ)
    (nativeQuotientDuality P D hD hP) (coverComposedFunctor D hD P Q hP hQ)
    (coverComposed_inverts D hD P Q hP hQ)

/-- The actual integral horizontal map on the native Witt presentations. -/
noncomputable def nativeCoverWittMap :
    WittGroup (coverSourceDuality D hD P Q hP hQ) →+
      WittGroup (nativeQuotientDuality P D hD hP) :=
  mapSharedWittGroup (coverSourceDuality_isExact D hD P Q hP hQ)
    (nativeQuotientDuality_isExact P D hD hP) (nativeCoverFunctor D hD P Q hP hQ)

@[simp] theorem nativeCoverWittMap_wittClass
    (A : (coverSourceDuality D hD P Q hP hQ).Form) :
    nativeCoverWittMap D hD P Q hP hQ (wittClass _ A) =
      wittClass _ ((nativeCoverFunctor D hD P Q hP hQ).toDualityFunctor.mapForm A) :=
  mapSharedWittGroup_wittClass (coverSourceDuality_isExact D hD P Q hP hQ)
    (nativeQuotientDuality_isExact P D hD hP) _ A

end Submission.Obl.hs304_hemisphere_two_region_base.Verdier
