import Submission.Obl.hs304_local_verdier_theory_exists.NegatedBidualityFunctor
import Submission.Obl.hs304_local_verdier_theory_exists.BidualShiftData
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorCalculus
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrier

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section

section Negation
variable {C B A R : Type*} [Category* C] [Category* B] [Category* A] [Category* R]
    [Preadditive C] [Preadditive B] [Preadditive A] [Preadditive R]
    {D : Biduality C} {E : Biduality B} {T : Biduality A} {U : Biduality R}
    [D.functor.Additive] [E.functor.Additive] [T.functor.Additive] [U.functor.Additive]

/-- Reuse the shared original-operation uniform sign transport. -/
abbrev BidualityFunctor.negate (F : BidualityFunctor D E) [F.functor.Additive] := F.negated

abbrev negatedIdentityComparison {F : BidualityFunctor D D} [F.functor.Additive]
    (a : BidualityFunctor.IdentityComparison F) := a.negated

abbrev negatedCompatibleIso {F G : BidualityFunctor D E}
    [F.functor.Additive] [G.functor.Additive] (a : BidualityFunctor.CompatibleIso F G) := a.negated

abbrev negatedCompositionCompatibleIso
    (F : BidualityFunctor D E) (G : BidualityFunctor E T) (H : BidualityFunctor D T)
    [F.functor.Additive] [G.functor.Additive] [H.functor.Additive]
    (a : BidualityFunctor.CompatibleIso (F.comp G) H) := a.negatedComposition

abbrev negatedSquareCompatibleIso
    (F : BidualityFunctor D E) (G : BidualityFunctor E T)
    (I : BidualityFunctor D U) (J : BidualityFunctor U T)
    [F.functor.Additive] [G.functor.Additive] [I.functor.Additive] [J.functor.Additive]
    (a : BidualityFunctor.CompatibleIso (F.comp G) (I.comp J)) := a.negatedSquare

end Negation

section Shift
variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive]
    (D : Biduality C) [D.functor.Additive] [D.functor.CommShift ℤ]

/-- The exact same native shifts apply after the explicit evaluation sign choice. -/
abbrev negatedBidualityCommShift : (negatedBiduality D).functor.CommShift ℤ :=
  inferInstanceAs (D.functor.CommShift ℤ)

/-- A uniform sign preserves the original evaluation's shift equation. -/
theorem negatedBiduality_evaluation_commShift
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) :
    letI := negatedBidualityCommShift D
    letI := rightOpShiftData (negatedBiduality D).functor
    NatTrans.CommShift (negatedBiduality D).evaluation ℤ := by
  letI := rightOpShiftData D.functor
  letI := hD
  exact natTrans_commShift_neg D.evaluation

end Shift

section Carrier
variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
    (D : Biduality (BoundedFullCarrier C)) [D.functor.Additive]

local instance uniformSignPlusAdditive : (boundedPlusBiduality C D).functor.Additive := by
  letI := boundedPlusToFullAdditive C
  letI := boundedFullToPlusAdditive C
  dsimp [boundedPlusBiduality]
  infer_instance

/-- A full-derived form with the explicitly opposite evaluation sign has the
same form on the required carrier, with that sign stated at the target too. -/
def boundedPlusNegatedForm (A : (negatedBiduality D).Form) :
    (negatedBiduality (boundedPlusBiduality C D)).Form := by
  letI := boundedFullToPlusAdditive C
  refine { obj := (boundedFullToPlus C).obj A.obj
           pairing := (boundedFullToPlus C).mapIso A.pairing
           symmetric := ?_ }
  change (boundedFullToPlus C).map A.pairing.hom =
    (-(boundedFullToPlus C).map (D.evaluation.app A.obj)) ≫
      (boundedFullToPlus C).map (D.map A.pairing.hom)
  have h := congrArg (boundedFullToPlus C).map A.symmetric
  change (boundedFullToPlus C).map A.pairing.hom =
    (boundedFullToPlus C).map ((-D.evaluation.app A.obj) ≫ D.map A.pairing.hom) at h
  simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_neg] using h

end Carrier
end
end Submission.Obl.hs304_local_verdier_theory_exists
