import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBidualShift
import Submission.Obl.hs304_local_verdier_theory_exists.BidualDescentShift
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyLocalization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    (D : Biduality C) [D.functor.Additive]

/-- Shift the native homotopy dual using its actual quotient comparison. -/
abbrev homotopyBidualCommShift : (bidualHomotopyFunctor D).CommShift ℤ := by
  letI : (cochainBiduality D).functor.CommShift ℤ := cochainDualCommShift D
  letI := homotopyQuotient_isLocalization (C := C)
  exact comparisonDualCommShift (cochainBiduality D)
    (HomotopyCategory.quotient C (.up ℤ)) (bidualHomotopyFunctor D)
    (bidualHomotopyComparison D) (HomologicalComplex.homotopyEquivalences C (.up ℤ))

/-- The specified quotient of the actual cochain evaluation commutes with shifts. -/
theorem homotopyBiduality_evaluation_commShift :
    letI : (homotopyBiduality D).functor.CommShift ℤ := homotopyBidualCommShift D
    letI := rightOpShiftData (homotopyBiduality D).functor
    NatTrans.CommShift (homotopyBiduality D).evaluation ℤ := by
  letI : (cochainBiduality D).functor.CommShift ℤ := cochainDualCommShift D
  letI := homotopyQuotient_isLocalization (C := C)
  letI : (bidualHomotopyFunctor D).CommShift ℤ := homotopyBidualCommShift D
  letI := rightOpShiftData (bidualHomotopyFunctor D)
  letI := comparisonDualComparison_commShift (cochainBiduality D)
    (HomotopyCategory.quotient C (.up ℤ)) (bidualHomotopyFunctor D)
    (bidualHomotopyComparison D) (HomologicalComplex.homotopyEquivalences C (.up ℤ))
  exact descendedBidualEvaluation_commShift (cochainBiduality D)
    (HomotopyCategory.quotient C (.up ℤ)) (bidualHomotopyFunctor D)
    (bidualHomotopyComparison D) (Functor.FullyFaithful.ofFullyFaithful _)
    (cochainEvaluation_commShift D)

end
end Submission.Obl.hs304_local_verdier_theory_exists
