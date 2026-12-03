import Submission.Obl.hs304_local_verdier_theory_exists.Descent

/-! Pairing compatibility in the inverse-comparison form used by compact sections. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}

/-- Invert only the comparison isomorphisms; neither evaluation is assumed invertible. -/
def BidualityFunctor.CompatibleIso.ofInverseSquare {F G : BidualityFunctor D E}
    (e : F.functor ≅ G.functor)
    (h : ∀ X : C, E.map (e.app X).hom ≫ (F.compare X).inv ≫
      (e.app (D.obj X)).hom = (G.compare X).inv) :
    BidualityFunctor.CompatibleIso F G where
  iso := e
  coherent X := by
    have h' : E.map (e.app X).hom ≫ (F.compare X).inv =
        (G.compare X).inv ≫ (e.app (D.obj X)).inv := by
      apply (cancel_mono (e.app (D.obj X)).hom).mp
      simpa [Category.assoc] using h X
    apply (cancel_mono (F.compare X).inv).mp
    simp only [Category.assoc]
    rw [h']
    simp

end
end Submission.Obl.hs304_local_verdier_theory_exists
