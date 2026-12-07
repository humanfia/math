-- Adapted from this LOT tree, o242/x1074 at 9b45f530, Submission/Obl/hs304_translated_pole_localization_data/NativeCover.lean.
import Submission.Obl.hs304_reduced_stage_chain.NativeAssembly
import Submission.Obl.hs304_reduced_stage_chain.Verdier.CoverFunctor
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304FiniteAlgebra
open Submission.Lib.HS304PoleRowInputs (DenseDoubling)

section CoverBound

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  (D : Duality C) (hD : D.IsExact)
  (P Q : ObjectProperty C) [P.IsTriangulated] [Q.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]
  (hP : ∀ X, P X → P (D.obj X)) (hQ : ∀ X, Q X → Q (D.obj X))

/-- Use cofinality only for the actual cover functor, leaving its original
support-localization models and native form-class map intact. -/
theorem nativeCoverWittMap_bound_of_cofinality (doubling : DenseDoubling)
    (h : (Verdier.nativeCoverFunctor D hD P Q hP hQ).functor.Full ∧
      (Verdier.nativeCoverFunctor D hD P Q hP hQ).functor.Faithful ∧
      ∀ Y : P.trW.Localization, ∃ X : (P.inverseImage Q.ι).trW.Localization,
        Nonempty (Retract Y ((Verdier.nativeCoverFunctor D hD P Q hP hQ).functor.obj X))) :
    HasExponentBound (Verdier.nativeCoverWittMap D hD P Q hP hQ) 2 := by
  obtain ⟨hfull, hfaithful, hdense⟩ := h
  exact doubling _ _
    (Verdier.coverSourceDuality D hD P Q hP hQ)
    (Verdier.nativeQuotientDuality P D hD hP)
    (Verdier.nativeCoverFunctor D hD P Q hP hQ) hfull hfaithful hdense _
    (Verdier.nativeCoverWittMap_wittClass D hD P Q hP hQ)

end CoverBound

end Submission.Obl.hs304_reduced_stage_chain
