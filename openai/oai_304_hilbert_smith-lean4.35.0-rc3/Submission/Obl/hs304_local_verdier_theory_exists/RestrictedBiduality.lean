-- Adapted from this LOT tree, o168, session x0621;
-- source: Submission/Lib/HS304ExactDualityRestriction/RestrictedBiduality.lean.
-- Adapted from: here:o168
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] (D : Biduality C) (P : ObjectProperty C)
    (hP : ∀ X : P.FullSubcategory, P (D.obj X.obj))

/-- Restrict a possibly noninvertible coherent biduality to any dual-stable full class. -/
def restrictedBidualFunctor : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory :=
  ObjectProperty.lift P (P.ι.op ⋙ D.functor) (fun X => hP X.unop)

/-- The restriction keeps the original evaluation on its actual underlying objects. -/
def restrictedBidualEvaluation :
    𝟭 P.FullSubcategory ⟶ (restrictedBidualFunctor D P hP).rightOp ⋙
      restrictedBidualFunctor D P hP where
  app X := ObjectProperty.homMk (D.evaluation.app X.obj)
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    exact D.evaluation.naturality f.hom

def restrictedBiduality : Biduality P.FullSubcategory where
  functor := restrictedBidualFunctor D P hP
  evaluation := restrictedBidualEvaluation D P hP
  coherence X := by
    apply ObjectProperty.hom_ext
    exact D.coherence X.obj

/-- Additivity of the original operation is inherited on the nose. -/
theorem restrictedBidualFunctor_additive [Preadditive C] [D.functor.Additive] :
    (restrictedBidualFunctor D P hP).Additive where
  map_add {X Y} {f g} := by
    apply ObjectProperty.hom_ext
    change D.functor.map (f.unop.hom + g.unop.hom).op =
      D.functor.map f.unop.hom.op + D.functor.map g.unop.hom.op
    simp only [op_add, D.functor.map_add]

end
end Submission.Obl.hs304_local_verdier_theory_exists
