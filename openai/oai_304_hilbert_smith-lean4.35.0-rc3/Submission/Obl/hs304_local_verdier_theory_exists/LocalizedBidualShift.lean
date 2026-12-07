import Submission.Obl.hs304_local_verdier_theory_exists.BidualDescentShift
import Mathlib.CategoryTheory.Shift.Localization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
    [HasShift C ℤ] [HasShift B ℤ]
    (D : Biduality C) (L : C ⥤ B) [D.functor.CommShift ℤ] [L.CommShift ℤ]
    (W : MorphismProperty C) [L.IsLocalization W]
    (hdenom : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f))

/-- The localized dual has the shift comparison induced by its specified comparison. -/
abbrev localizationDualCommShift : (localizationDualFunctor D L W hdenom).CommShift ℤ :=
  comparisonDualCommShift D L (localizationDualFunctor D L W hdenom)
    (localizationDualComparison D L W hdenom) W

/-- The same canonical dual comparison is compatible with these shifts. -/
theorem localizationDualComparison_commShift :
    letI := localizationDualCommShift D L W hdenom
    NatTrans.CommShift (localizationDualComparison D L W hdenom).hom ℤ := by
  exact comparisonDualComparison_commShift D L (localizationDualFunctor D L W hdenom)
    (localizationDualComparison D L W hdenom) W

/-- Localizing the source operation and its actual coherent evaluation preserves
the evaluation's shift equation, without any reflexivity assumption. -/
theorem localizedBiduality_evaluation_commShift
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) :
    letI : (localizedBiduality D L W hdenom).functor.CommShift ℤ :=
      localizationDualCommShift D L W hdenom
    letI := rightOpShiftData (localizedBiduality D L W hdenom).functor
    NatTrans.CommShift (localizedBiduality D L W hdenom).evaluation ℤ := by
  letI := localizationDualCommShift D L W hdenom
  letI := rightOpShiftData (localizationDualFunctor D L W hdenom)
  letI := localizationDualComparison_commShift D L W hdenom
  exact descendedBidualEvaluation_commShift D L _ _
    (Localization.fullyFaithfulWhiskeringLeft L W B) hD

end
end Submission.Obl.hs304_local_verdier_theory_exists
