import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.Descent

/-! Actual comparison functors restrict to any dual-stable full model classes. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  (P : ObjectProperty C) (Q : ObjectProperty B)
  (hP : ∀ X : P.FullSubcategory, P (D.obj X.obj))
  (hQ : ∀ X : Q.FullSubcategory, Q (E.obj X.obj))

/-- Full-class restriction retains the original functor, comparison and evaluation. -/
def BidualityFunctor.restrict (F : BidualityFunctor D E)
    (hF : ∀ X : P.FullSubcategory, Q (F.functor.obj X.obj)) :
    BidualityFunctor (restrictedBiduality D P hP) (restrictedBiduality E Q hQ) where
  functor := Q.lift (P.ι ⋙ F.functor) hF
  comparison := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk Q (F.compare X.unop.obj)) (by
      intro X Y f
      apply ObjectProperty.hom_ext
      exact F.comparison.hom.naturality f.unop.hom.op)
  coherent X := by
    apply ObjectProperty.hom_ext
    exact F.coherent X.obj

/-- The ambient realization is the literal one, without an additional object choice. -/
def BidualityFunctor.restrictUnderlying (F : BidualityFunctor D E)
    (hF : ∀ X : P.FullSubcategory, Q (F.functor.obj X.obj)) :
    (F.restrict P Q hP hQ hF).functor ⋙ Q.ι ≅ P.ι ⋙ F.functor := Iso.refl _

/-- Specified pairing isomorphisms restrict with their original components. -/
def BidualityFunctor.CompatibleIso.restrict
    {F G : BidualityFunctor D E} (a : BidualityFunctor.CompatibleIso F G)
    (hF : ∀ X : P.FullSubcategory, Q (F.functor.obj X.obj))
    (hG : ∀ X : P.FullSubcategory, Q (G.functor.obj X.obj)) :
    BidualityFunctor.CompatibleIso (F.restrict P Q hP hQ hF) (G.restrict P Q hP hQ hG) where
  iso := NatIso.ofComponents (fun X => ObjectProperty.isoMk Q (a.iso.app X.obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    exact a.iso.hom.naturality f.hom)
  coherent X := by
    apply ObjectProperty.hom_ext
    exact a.coherent X.obj

/-- The actual identity isomorphism restricts to the literal identity functor. -/
def BidualityFunctor.IdentityComparison.restrict
    {F : BidualityFunctor D D} (a : BidualityFunctor.IdentityComparison F)
    (hF : ∀ X : P.FullSubcategory, P (F.functor.obj X.obj)) :
    BidualityFunctor.IdentityComparison (F.restrict P P hP hP hF) where
  iso := NatIso.ofComponents (fun X => ObjectProperty.isoMk P (a.iso.app X.obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    exact a.iso.hom.naturality f.hom)
  coherent X := by
    apply ObjectProperty.hom_ext
    exact a.coherent X.obj

end
end Submission.Obl.hs304_local_verdier_theory_exists
