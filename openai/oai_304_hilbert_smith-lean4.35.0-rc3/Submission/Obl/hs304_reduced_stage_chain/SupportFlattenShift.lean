import Submission.Obl.hs304_reduced_stage_chain.SupportFlatten
import Submission.Obl.hs304_reduced_stage_chain.RestrictionShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) (Q R : ObjectProperty C) [Q.IsTriangulated] [R.IsTriangulated]
  (hQ : ∀ X, Q X → Q (D.obj X)) (hR : ∀ X, R X → R (D.obj X))
  (P : ObjectProperty Q.FullSubcategory) [P.IsTriangulated]
  (hP : ∀ X, P X → P ((SupportDuality.restrictedDuality D Q hQ).obj X))
  (hPR : ∀ A, P A → R A.obj)

/-- The flattening square retains compatibility with every integer shift,
as required to translate a localization boundary. -/
theorem flattenSupportComparison_shift :
    let F := flattenSupportFunctor D Q R hQ hR P hP hPR
    let J := SupportDuality.restrictedExactInclusion D R hR
    let I := SupportDuality.restrictedExactInclusion
      (SupportDuality.restrictedDuality D Q hQ) P hP
    let K := SupportDuality.restrictedExactInclusion D Q hQ
    letI : (F.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
      (composeExact F J).commShift
    letI : (composeExact I K).functor.CommShift ℤ :=
      (composeExact I K).commShift
    NatTrans.CommShift (flattenSupportComparison D Q R hQ hR P hP hPR).iso.hom ℤ := by
  let F := flattenSupportFunctor D Q R hQ hR P hP hPR
  let J := SupportDuality.restrictedExactInclusion D R hR
  let I := SupportDuality.restrictedExactInclusion
    (SupportDuality.restrictedDuality D Q hQ) P hP
  let K := SupportDuality.restrictedExactInclusion D Q hQ
  let G := composeExact I K
  let S := flattenSupportCarrier Q R P hPR
  let a := R.liftCompιIso (P.ι ⋙ Q.ι) (fun A => hPR A.obj A.property)
  letI := J.commShift
  letI : R.ι.CommShift ℤ := J.commShift
  letI := G.commShift
  letI : (P.ι ⋙ Q.ι).CommShift ℤ := G.commShift
  letI : S.CommShift ℤ := F.commShift
  exact Functor.CommShift.ofComp_compatibility a ℤ

end
end Submission.Obl.hs304_reduced_stage_chain
