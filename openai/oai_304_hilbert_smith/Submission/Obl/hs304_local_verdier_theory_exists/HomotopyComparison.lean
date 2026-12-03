import Submission.Obl.hs304_local_verdier_theory_exists.OppositePrecomposition
import Submission.Obl.hs304_local_verdier_theory_exists.CochainComparison
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyLocalization

/-! The original proper/open comparison descends to the native homotopy functor
and retains its actual evaluation square. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  [D.functor.Additive] [E.functor.Additive]

/-- The native homotopy quotient preserves the specified cochain evaluation. -/
def cochainToHomotopyBidualityFunctor
    (D : Submission.Lib.HS304CategoricalForms.Biduality C) [D.functor.Additive] :
    BidualityFunctor (cochainBiduality D) (homotopyBiduality D) where
  functor := HomotopyCategory.quotient C (.up ℤ)
  comparison := bidualHomotopyComparison D
  coherent K := descendedBidualEvaluation_compatible
    (cochainBiduality D) (HomotopyCategory.quotient C (.up ℤ))
    (bidualHomotopyFunctor D) (bidualHomotopyComparison D)
    (Functor.FullyFaithful.ofFullyFaithful _) K

/-- Lift an ordinary proper/open duality functor through cochains to the ACTUAL
Mathlib homotopy functor, using its canonical quotient factorization. -/
def homotopyBidualityFunctor (F : BidualityFunctor D E) [F.functor.Additive] :
    BidualityFunctor (homotopyBiduality D) (homotopyBiduality E) := by
  letI : (cochainToHomotopyBidualityFunctor D).functor.Full :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).Full
  letI : (cochainToHomotopyBidualityFunctor D).functor.EssSurj :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  exact descendedBidualityFunctor (cochainToHomotopyBidualityFunctor D)
    ((cochainBidualityFunctor F).comp (cochainToHomotopyBidualityFunctor E))
    (F.functor.mapHomotopyCategory (.up ℤ))
    (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    (fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
      (Functor.FullyFaithful.ofFullyFaithful _))

/-- On represented objects, the descended comparison is the quotient of the
specified cochain comparison, with no independent component choices. -/
theorem homotopyBidualityFunctor_comparison_app (F : BidualityFunctor D E)
    [F.functor.Additive] (K : CochainComplex C ℤ) :
    (homotopyBidualityFunctor F).comparison.hom.app
        (op ((HomotopyCategory.quotient C (.up ℤ)).obj K)) =
      (HomotopyCategory.quotient B (.up ℤ)).map
        ((cochainComparison F).hom.app (op K)) := by
  letI : (cochainToHomotopyBidualityFunctor D).functor.Full :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).Full
  letI : (cochainToHomotopyBidualityFunctor D).functor.EssSurj :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  have h := descendedComparison_comp (cochainToHomotopyBidualityFunctor D)
    ((cochainBidualityFunctor F).comp (cochainToHomotopyBidualityFunctor E))
    (F.functor.mapHomotopyCategory (.up ℤ))
    (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    (fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
      (Functor.FullyFaithful.ofFullyFaithful _)) K
  simp [homotopyBidualityFunctor, localizedBidualityFunctor, descendedBidualityFunctor,
    cochainToHomotopyBidualityFunctor, BidualityFunctor.compare,
    BidualityFunctor.comp, BidualityFunctor.transport,
    bidualHomotopyComparison, Functor.mapHomotopyCategoryFactors,
    cochainBidualityFunctor] at h
  erw [op_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  exact h

end
end Submission.Obl.hs304_local_verdier_theory_exists
