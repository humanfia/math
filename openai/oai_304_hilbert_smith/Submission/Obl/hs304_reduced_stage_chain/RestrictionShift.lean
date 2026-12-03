-- Adapted from this LOT tree, o242/x1074 at 9b45f530, Submission/Obl/hs304_translated_pole_localization_data/RestrictionShift.lean.
import Submission.Obl.hs304_reduced_stage_chain.RestrictionCoherence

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
    {D : Duality C} {E : Duality B} {H : Duality A}

/-- Fully faithful cancellation retains shift compatibility, as well as
the actual pairing comparison. -/
theorem cancelComparison_shift (F G : ExactDualityFunctor D E)
    (J : ExactDualityFunctor E H) (hJ : J.functor.FullyFaithful)
    (c : (F.toDualityFunctor.comp J.toDualityFunctor).CompatibleIso
      (G.toDualityFunctor.comp J.toDualityFunctor)) :
    letI := F.commShift
    letI := G.commShift
    letI := J.commShift
    letI : (F.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
      Functor.CommShift.comp F.functor J.functor
    letI : (G.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
      Functor.CommShift.comp G.functor J.functor
    NatTrans.CommShift c.iso.hom ℤ →
      NatTrans.CommShift (cancelComparison J.toDualityFunctor hJ c).iso.hom ℤ := by
  letI := F.commShift
  letI := G.commShift
  letI := J.commShift
  letI := hJ.faithful
  intro hc
  refine NatTrans.CommShift.of_comp_faithful (G := J.functor) ?_
  have heq : Functor.whiskerRight (cancelComparison J.toDualityFunctor hJ c).iso.hom J.functor =
      c.iso.hom := by
    ext X
    exact cancelledComparisonIso_map J.toDualityFunctor hJ c X
  rw [heq]
  exact hc

variable (P : ObjectProperty C) [P.IsTriangulated]
    (Q : ObjectProperty B) [Q.IsTriangulated]
    (D : Duality C) (hP : ∀ X, P X → P (D.obj X))
    (E : Duality B) (hQ : ∀ X, Q X → Q (E.obj X))
    (F : ExactDualityFunctor D E) (hF : ∀ X, P X → Q (F.functor.obj X))

/-- The actual restriction square commutes with ALL selected integer
shifts. This is the extra coherence needed by a translated boundary square. -/
theorem restrictedExactFunctorComparison_shift :
    let L := composeExact (restrictedExactFunctor P Q D hP E hQ F hF)
      (SupportDuality.restrictedExactInclusion E Q hQ)
    let R := composeExact (SupportDuality.restrictedExactInclusion D P hP) F
    letI : ((restrictedExactFunctor P Q D hP E hQ F hF).toDualityFunctor.comp
      (SupportDuality.restrictedExactInclusion E Q hQ).toDualityFunctor).functor.CommShift ℤ := L.commShift
    letI : ((SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor.comp
      F.toDualityFunctor).functor.CommShift ℤ := R.commShift
    NatTrans.CommShift (restrictedExactFunctorComparison P Q D hP E hQ F hF).iso.hom ℤ := by
  let J := SupportDuality.restrictedExactInclusion E Q hQ
  let G := composeExact (SupportDuality.restrictedExactInclusion D P hP) F
  let S := Q.lift (P.ι ⋙ F.functor) (fun X => hF X.obj X.property)
  let a := Q.liftCompιIso (P.ι ⋙ F.functor) (fun X => hF X.obj X.property)
  letI := J.commShift
  letI : Q.ι.CommShift ℤ := J.commShift
  letI := G.commShift
  letI : (P.ι ⋙ F.functor).CommShift ℤ := G.commShift
  letI : S.CommShift ℤ := (restrictedExactFunctor P Q D hP E hQ F hF).commShift
  exact Functor.CommShift.ofComp_compatibility a ℤ

set_option maxHeartbeats 20000 in
/-- An originally shift-compatible pairing comparison remains compatible
with every integer shift after restriction. -/
theorem restrictedCompatibleIso_shift (G : ExactDualityFunctor D E)
    (hG : ∀ X, P X → Q (G.functor.obj X))
    (e : F.toDualityFunctor.CompatibleIso G.toDualityFunctor)
    (he : letI := F.commShift; letI := G.commShift;
      NatTrans.CommShift e.iso.hom ℤ) :
    letI := (restrictedExactFunctor P Q D hP E hQ F hF).commShift
    letI := (restrictedExactFunctor P Q D hP E hQ G hG).commShift
    NatTrans.CommShift (restrictedCompatibleIso P Q D hP E hQ F G hF hG e).iso.hom ℤ := by
  let I := SupportDuality.restrictedExactInclusion D P hP
  let J := SupportDuality.restrictedExactInclusion E Q hQ
  let Fr := restrictedExactFunctor P Q D hP E hQ F hF
  let Gr := restrictedExactFunctor P Q D hP E hQ G hG
  let cf := restrictedExactFunctorComparison P Q D hP E hQ F hF
  let cg := restrictedExactFunctorComparison P Q D hP E hQ G hG
  letI := F.commShift
  letI := G.commShift
  letI := I.commShift
  letI := J.commShift
  letI := Fr.commShift
  letI := Gr.commShift
  letI : (Fr.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
    (composeExact Fr J).commShift
  letI : (Gr.toDualityFunctor.comp J.toDualityFunctor).functor.CommShift ℤ :=
    (composeExact Gr J).commShift
  letI : (I.toDualityFunctor.comp F.toDualityFunctor).functor.CommShift ℤ :=
    (composeExact I F).commShift
  letI : (I.toDualityFunctor.comp G.toDualityFunctor).functor.CommShift ℤ :=
    (composeExact I G).commShift
  letI : NatTrans.CommShift cf.iso.hom ℤ :=
    restrictedExactFunctorComparison_shift P Q D hP E hQ F hF
  letI : NatTrans.CommShift cg.iso.hom ℤ :=
    restrictedExactFunctorComparison_shift P Q D hP E hQ G hG
  letI := he
  let c := comparisonTrans cf (comparisonTrans (comparisonPrecompose I.toDualityFunctor e)
    (comparisonSymm cg))
  have hc : NatTrans.CommShift c.iso.hom ℤ := by
    change NatTrans.CommShift
      (cf.iso.hom ≫ (Functor.whiskerLeft I.functor e.iso.hom ≫ cg.iso.inv)) ℤ
    infer_instance
  exact cancelComparison_shift Fr Gr J Q.fullyFaithfulι c hc

end

end Submission.Obl.hs304_reduced_stage_chain
