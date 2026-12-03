-- Adapted from this LOT tree, o242/x1074 at 9b45f530, Submission/Obl/hs304_translated_pole_localization_data/RestrictionCoherence.lean.
import Submission.Obl.hs304_reduced_stage_chain.NativeRestriction
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
    [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
    [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
    (P : ObjectProperty C) [P.IsTriangulated]
    (Q : ObjectProperty B) [Q.IsTriangulated]
    (R : ObjectProperty A) [R.IsTriangulated]
    (D : Duality C) (hP : ∀ X, P X → P (D.obj X))
    (E : Duality B) (hQ : ∀ X, Q X → Q (E.obj X))
    (H : Duality A) (hR : ∀ X, R X → R (H.obj X))

/-- A pairing-compatible natural comparison restricts to invariant full
subcategories, with no extra shift-coherence premise. -/
def restrictedCompatibleIso (F G : ExactDualityFunctor D E)
    (hF : ∀ X, P X → Q (F.functor.obj X))
    (hG : ∀ X, P X → Q (G.functor.obj X))
    (c : F.toDualityFunctor.CompatibleIso G.toDualityFunctor) :
    (restrictedExactFunctor P Q D hP E hQ F hF).toDualityFunctor.CompatibleIso
      (restrictedExactFunctor P Q D hP E hQ G hG).toDualityFunctor := by
  let I := SupportDuality.restrictedExactInclusion D P hP
  let J := SupportDuality.restrictedExactInclusion E Q hQ
  apply cancelComparison J.toDualityFunctor Q.fullyFaithfulι
  exact comparisonTrans (restrictedExactFunctorComparison P Q D hP E hQ F hF)
    (comparisonTrans (comparisonPrecompose I.toDualityFunctor c)
      (comparisonSymm (restrictedExactFunctorComparison P Q D hP E hQ G hG)))

/-- A composite's pairing comparison restricts together with both factors. -/
def restrictedCompositionComparison (F : ExactDualityFunctor D E)
    (G : ExactDualityFunctor E H) (K : ExactDualityFunctor D H)
    (hF : ∀ X, P X → Q (F.functor.obj X))
    (hG : ∀ X, Q X → R (G.functor.obj X))
    (hK : ∀ X, P X → R (K.functor.obj X))
    (c : F.toDualityFunctor.CompositionComparison G.toDualityFunctor K.toDualityFunctor) :
    (restrictedExactFunctor P Q D hP E hQ F hF).toDualityFunctor.CompositionComparison
      (restrictedExactFunctor Q R E hQ H hR G hG).toDualityFunctor
      (restrictedExactFunctor P R D hP H hR K hK).toDualityFunctor := by
  let I := SupportDuality.restrictedExactInclusion D P hP
  let J := SupportDuality.restrictedExactInclusion E Q hQ
  let L := SupportDuality.restrictedExactInclusion H R hR
  let Fr := (restrictedExactFunctor P Q D hP E hQ F hF).toDualityFunctor
  let Gr := (restrictedExactFunctor Q R E hQ H hR G hG).toDualityFunctor
  let Kr := (restrictedExactFunctor P R D hP H hR K hK).toDualityFunctor
  let cF := restrictedExactFunctorComparison P Q D hP E hQ F hF
  let cG := restrictedExactFunctorComparison Q R E hQ H hR G hG
  let cK := restrictedExactFunctorComparison P R D hP H hR K hK
  let c0 : (F.toDualityFunctor.comp G.toDualityFunctor).CompatibleIso
      K.toDualityFunctor := ⟨c.iso, c.coherent⟩
  have cr : (Fr.comp Gr).CompatibleIso Kr := by
    apply cancelComparison L.toDualityFunctor R.fullyFaithfulι
    exact comparisonTrans (comparisonAssociator Fr Gr L.toDualityFunctor)
      (comparisonTrans (comparisonPrecompose Fr cG)
        (comparisonTrans (comparisonSymm (comparisonAssociator Fr J.toDualityFunctor
          G.toDualityFunctor))
          (comparisonTrans (comparisonPostcompose cF G.toDualityFunctor)
            (comparisonTrans (comparisonAssociator I.toDualityFunctor F.toDualityFunctor
              G.toDualityFunctor)
              (comparisonTrans (comparisonPrecompose I.toDualityFunctor c0)
                (comparisonSymm cK))))))
  exact ⟨cr.iso, cr.coherent⟩

end
end Submission.Obl.hs304_reduced_stage_chain
