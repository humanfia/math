import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrierFunctor
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorCalculus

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
variable (C B A : Type*) [Category* C] [Category* B] [Category* A]
    [Abelian C] [Abelian B] [Abelian A]
    [HasDerivedCategory C] [HasDerivedCategory B] [HasDerivedCategory A]
    (D : Biduality (BoundedFullCarrier C)) (E : Biduality (BoundedFullCarrier B))
    (T : Biduality (BoundedFullCarrier A))

/-- A specified compatible pairing isomorphism retains its actual components
under the strict bounded-carrier change. -/
def boundedPlusCompatibleIso {F G : BidualityFunctor D E}
    (a : BidualityFunctor.CompatibleIso F G) :
    BidualityFunctor.CompatibleIso (boundedPlusBidualityMap C B D E F)
      (boundedPlusBidualityMap C B D E G) where
  iso := isoWhiskerLeft (boundedPlusToFull C)
    (isoWhiskerRight a.iso (boundedFullToPlus B))
  coherent X := by
    change (boundedFullToPlus B).map (a.iso.hom.app (D.obj ((boundedPlusToFull C).obj X))) ≫
        (boundedFullToPlus B).map (G.compare ((boundedPlusToFull C).obj X)).hom ≫
        (boundedFullToPlus B).map (E.map (a.iso.hom.app ((boundedPlusToFull C).obj X))) =
      (boundedFullToPlus B).map (F.compare ((boundedPlusToFull C).obj X)).hom
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg (boundedFullToPlus B).map (a.coherent ((boundedPlusToFull C).obj X))

/-- The original identity pairing law survives the same strict change. -/
def boundedPlusIdentityComparison {F : BidualityFunctor D D}
    (a : BidualityFunctor.IdentityComparison F) :
    BidualityFunctor.IdentityComparison (boundedPlusBidualityMap C C D D F) where
  iso := NatIso.ofComponents
    (fun X => (boundedFullToPlus C).mapIso (a.iso.app ((boundedPlusToFull C).obj X))) (by
      intro X Y f
      exact congrArg (boundedFullToPlus C).map
        (a.iso.hom.naturality ((boundedPlusToFull C).map f)))
  coherent X := by
    change (boundedFullToPlus C).map (a.iso.hom.app (D.obj ((boundedPlusToFull C).obj X))) ≫
        (boundedFullToPlus C).map (D.map (a.iso.hom.app ((boundedPlusToFull C).obj X))) =
      (boundedFullToPlus C).map (F.compare ((boundedPlusToFull C).obj X)).hom
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg (boundedFullToPlus C).map (a.coherent ((boundedPlusToFull C).obj X))

/-- Strict inverse carriers identify the actual composite pairing with the
transport of the original full-derived composite. -/
def boundedPlusCompositionComparison (F : BidualityFunctor D E) (G : BidualityFunctor E T) :
    BidualityFunctor.CompatibleIso
      ((boundedPlusBidualityMap C B D E F).comp (boundedPlusBidualityMap B A E T G))
      (boundedPlusBidualityMap C A D T (F.comp G)) where
  iso := Iso.refl _
  coherent X := by
    simp [boundedPlusBidualityMap, boundedPlusMapFunctor, boundedPlusBiduality,
      BidualityFunctor.comp, BidualityFunctor.compare, Biduality.map,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    erw [T.functor.map_id, (boundedFullToPlus A).map_id, Category.comp_id]
    rfl

end
end Submission.Obl.hs304_local_verdier_theory_exists
