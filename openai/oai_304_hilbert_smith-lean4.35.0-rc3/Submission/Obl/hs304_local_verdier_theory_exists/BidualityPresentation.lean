import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorIso
import Submission.Obl.hs304_local_verdier_theory_exists.DescentCoherence

/-! Transport the same functors and pairing laws between two presentations
of coherent weak dualities. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
  {D D' : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E E' : Submission.Lib.HS304CategoricalForms.Biduality B}

variable (c : D'.functor ≅ D.functor)
  (hc : ∀ X : C, D'.evaluation.app X ≫ (c.app (op (D'.obj X))).hom =
    D.evaluation.app X ≫ D.map (c.app (op X)).hom)
  (d : E'.functor ≅ E.functor)
  (hd : ∀ X : B, E'.evaluation.app X ≫ (d.app (op (E'.obj X))).hom =
    E.evaluation.app X ≫ E.map (d.app (op X)).hom)

/-- Change the two presentations while keeping the literal underlying functor. -/
def BidualityFunctor.reexpress (F : BidualityFunctor D E) : BidualityFunctor D' E' := by
  let G := ((BidualityFunctor.identityOfComparison c hc).comp F).comp
    (BidualityFunctor.identityOfComparisonSymm d hd)
  exact G.transport (Functor.rightUnitor ((𝟭 C) ⋙ F.functor) ≪≫
    Functor.leftUnitor F.functor)

/-- Its comparison is exactly conjugation by the prescribed presentation isomorphisms. -/
theorem BidualityFunctor.reexpress_compare_hom (F : BidualityFunctor D E) (X : C) :
    ((F.reexpress c hc d hd).compare X).hom =
      F.functor.map (c.app (op X)).hom ≫ (F.compare X).hom ≫
        (d.app (op (F.functor.obj X))).inv := by
  simp [BidualityFunctor.reexpress, BidualityFunctor.identityOfComparison,
    BidualityFunctor.identityOfComparisonSymm, BidualityFunctor.transport,
    BidualityFunctor.comp, BidualityFunctor.compare,
    Submission.Lib.HS304CategoricalForms.Biduality.map, CategoryTheory.Functor.map_id]

/-- Every specified natural pairing isomorphism survives the same change of
presentation at both endpoints. -/
def BidualityFunctor.CompatibleIso.reexpress {F G : BidualityFunctor D E}
    (a : BidualityFunctor.CompatibleIso F G) :
    BidualityFunctor.CompatibleIso (F.reexpress c hc d hd) (G.reexpress c hc d hd) where
  iso := a.iso
  coherent X := by
    change (a.iso.app (D'.obj X)).hom ≫
      ((G.reexpress c hc d hd).compare X).hom ≫ E'.map (a.iso.app X).hom =
        ((F.reexpress c hc d hd).compare X).hom
    rw [BidualityFunctor.reexpress_compare_hom, BidualityFunctor.reexpress_compare_hom]
    calc
      _ = F.functor.map (c.app (op X)).hom ≫
          ((a.iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (a.iso.app X).hom) ≫
          (d.app (op (F.functor.obj X))).inv := by
        simp only [Category.assoc]
        change a.iso.hom.app (D'.functor.obj (op X)) ≫
          G.functor.map (c.hom.app (op X)) ≫ G.comparison.hom.app (op X) ≫
          d.inv.app (op (G.functor.obj X)) ≫ E'.functor.map (a.iso.hom.app X).op =
          F.functor.map (c.hom.app (op X)) ≫ a.iso.hom.app (D.functor.obj (op X)) ≫
          G.comparison.hom.app (op X) ≫ E.functor.map (a.iso.hom.app X).op ≫
          d.inv.app (op (F.functor.obj X))
        rw [← a.iso.hom.naturality_assoc (c.hom.app (op X))]
        rw [← d.inv.naturality (a.iso.hom.app X).op]
      _ = _ := by rw [a.coherent]

/-- Presentation conjugation also respects a composite, with literal underlying
composition and cancellation only of the intermediate presentation isomorphism. -/
theorem BidualityFunctor.reexpress_comp_compare_hom
    {A : Type*} [Category* A]
    {T T' : Submission.Lib.HS304CategoricalForms.Biduality A}
    (e : T'.functor ≅ T.functor)
    (he : ∀ X : A, T'.evaluation.app X ≫ (e.app (op (T'.obj X))).hom =
      T.evaluation.app X ≫ T.map (e.app (op X)).hom)
    (F : BidualityFunctor D E) (G : BidualityFunctor E T) (X : C) :
    (((F.reexpress c hc d hd).comp (G.reexpress d hd e he)).compare X).hom =
      (F.comp G).functor.map (c.app (op X)).hom ≫ ((F.comp G).compare X).hom ≫
        (e.app (op ((F.comp G).functor.obj X))).inv := by
  change G.functor.map ((F.reexpress c hc d hd).compare X).hom ≫
    ((G.reexpress d hd e he).compare (F.functor.obj X)).hom = _
  rw [BidualityFunctor.reexpress_compare_hom, BidualityFunctor.reexpress_compare_hom]
  simp only [Functor.map_comp, Category.assoc]
  have hcancel : G.functor.map (d.app (op (F.functor.obj X))).inv ≫
      G.functor.map (d.app (op (F.functor.obj X))).hom = 𝟙 _ := by
    rw [← G.functor.map_comp, Iso.inv_hom_id, G.functor.map_id]
  rw [← Category.assoc (G.functor.map (d.app (op (F.functor.obj X))).inv)
    (G.functor.map (d.app (op (F.functor.obj X))).hom) _, hcancel, Category.id_comp]
  simp [BidualityFunctor.comp, BidualityFunctor.compare, Category.assoc]

include hc hd in
/-- One may retain comparisons already constructed by geometric means. Their
component equations suffice to transport every original pairing law. -/
theorem BidualityFunctor.CompatibleIso.coherent_of_presentation
    {F G : BidualityFunctor D E} (a : BidualityFunctor.CompatibleIso F G)
    (cF : D'.functor ⋙ F.functor ≅ F.functor.op ⋙ E'.functor)
    (cG : D'.functor ⋙ G.functor ≅ G.functor.op ⋙ E'.functor)
    (hF : ∀ X : C, cF.hom.app (op X) =
      F.functor.map (c.app (op X)).hom ≫ (F.compare X).hom ≫
        (d.app (op (F.functor.obj X))).inv)
    (hG : ∀ X : C, cG.hom.app (op X) =
      G.functor.map (c.app (op X)).hom ≫ (G.compare X).hom ≫
        (d.app (op (G.functor.obj X))).inv) (X : C) :
    (a.iso.app (D'.obj X)).hom ≫ cG.hom.app (op X) ≫ E'.map (a.iso.app X).hom =
      cF.hom.app (op X) := by
  rw [hF, hG]
  have ht := (a.reexpress c hc d hd).coherent X
  change (a.iso.app (D'.obj X)).hom ≫ ((G.reexpress c hc d hd).compare X).hom ≫
    E'.map (a.iso.app X).hom = ((F.reexpress c hc d hd).compare X).hom at ht
  simpa only [BidualityFunctor.reexpress_compare_hom] using ht

end
end Submission.Obl.hs304_local_verdier_theory_exists
