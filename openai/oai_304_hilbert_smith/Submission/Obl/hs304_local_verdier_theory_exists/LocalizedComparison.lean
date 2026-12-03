import Submission.Obl.hs304_local_verdier_theory_exists.Descent
import Submission.Obl.hs304_local_verdier_theory_exists.BidualDescent

/-! The native weak-duality localization itself is a functor preserving
its specified comparison and evaluation. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]

def localizationBidualityFunctor
    (D : Submission.Lib.HS304CategoricalForms.Biduality C)
    (L : C ⥤ B) (W : MorphismProperty C) [L.IsLocalization W]
    (hD : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f)) :
    BidualityFunctor D (localizedBiduality D L W hD) where
  functor := L
  comparison := localizationDualComparison D L W hD
  coherent X := localizedBidualityOfComparison_compatible D L _ _ W X

end
end Submission.Obl.hs304_local_verdier_theory_exists
