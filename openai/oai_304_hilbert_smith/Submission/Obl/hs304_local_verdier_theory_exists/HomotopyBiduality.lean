-- Adapted from this LOT tree, o168, session x0621, commit a853991;
-- source: Submission/Lib/HS304ExactDualityRestriction/HomotopyBiduality.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.BidualDescent
import Mathlib.Algebra.Homology.HomotopyCategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C]
    (D : Biduality C) [D.functor.Additive]

-- Native quotient functor as used by x0609, CompactDual/Complex.lean.
def bidualHomotopyFunctorCovariant :
    HomotopyCategory C (.up ℤ) ⥤ (HomotopyCategory C (.up ℤ))ᵒᵖ :=
  CategoryTheory.Quotient.lift (homotopic C (.up ℤ))
    ((cochainDual D).rightOp ⋙ (HomotopyCategory.quotient C (.up ℤ)).op)
    (by
      intro A B f g h
      apply Quiver.Hom.unop_inj
      exact HomotopyCategory.eq_of_homotopy _ _
        (D.functor.mapHomotopy (CochainComplex.homotopyOp h.some)))

def bidualHomotopyFunctor :
    (HomotopyCategory C (.up ℤ))ᵒᵖ ⥤ HomotopyCategory C (.up ℤ) :=
  (bidualHomotopyFunctorCovariant D).leftOp

/-- The comparison is the literal quotient of the cochain dual. -/
def bidualHomotopyComparison :
    (cochainBiduality D).functor ⋙ HomotopyCategory.quotient C (.up ℤ) ≅
      (HomotopyCategory.quotient C (.up ℤ)).op ⋙ bidualHomotopyFunctor D :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro K L f
    simp [cochainBiduality, bidualHomotopyFunctor, bidualHomotopyFunctorCovariant,
      CategoryTheory.Quotient.lift]
    rfl)

/-- The evaluation and its coherence descend to homotopy classes. -/
def homotopyBiduality : Biduality (HomotopyCategory C (.up ℤ)) :=
  descendedBiduality (cochainBiduality D) (HomotopyCategory.quotient C (.up ℤ))
    (bidualHomotopyFunctor D) (bidualHomotopyComparison D)
    (Functor.FullyFaithful.ofFullyFaithful _)
/-- The descended evaluation on a represented object is its actual quotient class. -/
@[simp]
theorem homotopyBiduality_evaluation_app (K : CochainComplex C ℤ) :
    (homotopyBiduality D).evaluation.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) =
      (HomotopyCategory.quotient C (.up ℤ)).map ((cochainEvaluation D).app K) := by
  change (descendedBidualEvaluation (cochainBiduality D) _ _ _ _).app _ = _
  rw [descendedBidualEvaluation_app]
  dsimp [bidualHomotopyComparison, cochainBiduality, Biduality.obj]
  erw [op_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]

theorem cochainDual_additive : (cochainDual D).Additive where
  map_add := by
    intro K L f g
    ext n
    exact D.functor.map_add

local instance bidualHomotopyCochainAdditive : (cochainDual D).Additive :=
  cochainDual_additive D

local instance bidualHomotopyCovariantAdditive : (bidualHomotopyFunctorCovariant D).Additive where
  map_add := by
    rintro A B ⟨f⟩ ⟨g⟩
    exact ((cochainDual D).rightOp ⋙
      (HomotopyCategory.quotient C (.up ℤ)).op).map_add (f := f) (g := g)

theorem bidualHomotopyFunctor_additive : (bidualHomotopyFunctor D).Additive := by
  dsimp [bidualHomotopyFunctor]
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
