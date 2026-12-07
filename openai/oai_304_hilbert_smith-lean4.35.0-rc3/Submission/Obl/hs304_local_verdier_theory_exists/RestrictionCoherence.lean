import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedComparison
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorCalculus

/-! Restriction to dual-stable model classes respects the actual composition pairing. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B A : Type*} [Category* C] [Category* B] [Category* A]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  {T : Submission.Lib.HS304CategoricalForms.Biduality A}

/-- The two full-class restrictions have literally the same underlying
composite functor; their original comparison components agree. -/
def BidualityFunctor.CompatibleIso.restrictComposition
    (P : ObjectProperty C) (Q : ObjectProperty B) (R : ObjectProperty A)
    (hP : ∀ X : P.FullSubcategory, P (D.obj X.obj))
    (hQ : ∀ X : Q.FullSubcategory, Q (E.obj X.obj))
    (hR : ∀ X : R.FullSubcategory, R (T.obj X.obj))
    (F : BidualityFunctor D E) (G : BidualityFunctor E T)
    (hF : ∀ X : P.FullSubcategory, Q (F.functor.obj X.obj))
    (hG : ∀ X : Q.FullSubcategory, R (G.functor.obj X.obj)) :
    BidualityFunctor.CompatibleIso
      ((F.restrict P Q hP hQ hF).comp (G.restrict Q R hQ hR hG))
      ((F.comp G).restrict P R hP hR (fun X => hG ⟨F.functor.obj X.obj, hF X⟩)) where
  iso := Iso.refl _
  coherent X := by
    apply ObjectProperty.hom_ext
    change 𝟙 _ ≫ (G.functor.map (F.compare X.obj).hom ≫
      (G.compare (F.functor.obj X.obj)).hom) ≫ T.functor.map (𝟙 _) =
      G.functor.map (F.compare X.obj).hom ≫ (G.compare (F.functor.obj X.obj)).hom
    rw [T.functor.map_id, Category.comp_id, Category.id_comp]

end
end Submission.Obl.hs304_local_verdier_theory_exists
