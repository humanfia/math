import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorCalculus

/-! Localizing comparisons respects composition with the specified model
factorizations, before any reflexivity assumption. -/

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

/-- The canonical model factorization is itself compatible with the actual
pairing on both its source and its descended target. -/
def descendedModelCompatibleIso (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (F : BidualityFunctor D T) (H : B ⥤ A) (p : F.functor ≅ Q.functor ⋙ H)
    (hQop : ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful) :
    BidualityFunctor.CompatibleIso F (Q.comp (descendedBidualityFunctor Q F H p hQop)) where
  iso := p
  coherent X := by
    change (p.app (D.obj X)).hom ≫
      (H.map (Q.compare X).hom ≫
        ((descendedComparison Q F H p hQop).app (op (Q.functor.obj X))).hom) ≫
      T.map (p.app X).hom = (F.compare X).hom
    rw [descendedComparison_comp]
    simp [BidualityFunctor.transport, BidualityFunctor.compare,
      Submission.Lib.HS304CategoricalForms.Biduality.map,
      ← T.functor.map_comp, ← op_comp, Category.assoc]

section Composition
variable {C₁ C₂ B₁ B₂ : Type*} [Category* C₁] [Category* C₂] [Category* B₁] [Category* B₂]

/-- Compose the given model factorization squares in their original directions. -/
def composeModelFactorization
    (Q₀ : C ⥤ B) (Q₁ : C₁ ⥤ B₁) (Q₂ : C₂ ⥤ B₂)
    (F : C ⥤ C₁) (G : C₁ ⥤ C₂) (H : B ⥤ B₁) (I : B₁ ⥤ B₂)
    (p : F ⋙ Q₁ ≅ Q₀ ⋙ H) (q : G ⋙ Q₂ ≅ Q₁ ⋙ I) :
    (F ⋙ G) ⋙ Q₂ ≅ Q₀ ⋙ (H ⋙ I) :=
  Functor.associator F G Q₂ ≪≫ Functor.isoWhiskerLeft F q ≪≫
    (Functor.associator F Q₁ I).symm ≪≫ Functor.isoWhiskerRight p I ≪≫
    Functor.associator Q₀ H I

variable
  {D₁ : Submission.Lib.HS304CategoricalForms.Biduality C₁}
  {D₂ : Submission.Lib.HS304CategoricalForms.Biduality C₂}
  {E₁ : Submission.Lib.HS304CategoricalForms.Biduality B₁}
  {E₂ : Submission.Lib.HS304CategoricalForms.Biduality B₂}

/-- The composite of the descended functors has the same pairing as descent
of the composite, using only their actual model comparison squares. -/
def descendedCompositionCompatibleIso
    (Q₀ : BidualityFunctor D E) [Q₀.functor.EssSurj]
    (Q₁ : BidualityFunctor D₁ E₁) [Q₁.functor.EssSurj]
    (Q₂ : BidualityFunctor D₂ E₂)
    (F : BidualityFunctor D D₁) (G : BidualityFunctor D₁ D₂)
    (H : B ⥤ B₁) (I : B₁ ⥤ B₂)
    (p : F.functor ⋙ Q₁.functor ≅ Q₀.functor ⋙ H)
    (q : G.functor ⋙ Q₂.functor ≅ Q₁.functor ⋙ I)
    (h₀ : ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ B₁).obj Q₀.functor.op).FullyFaithful)
    (h₁ : ((Functor.whiskeringLeft C₁ᵒᵖ B₁ᵒᵖ B₂).obj Q₁.functor.op).FullyFaithful)
    (h₂ : ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ B₂).obj Q₀.functor.op).FullyFaithful)
    (h₃ : ((Functor.whiskeringLeft C B B₂).obj Q₀.functor).FullyFaithful) :
    BidualityFunctor.CompatibleIso
      ((descendedBidualityFunctor Q₀ (F.comp Q₁) H p h₀).comp
        (descendedBidualityFunctor Q₁ (G.comp Q₂) I q h₁))
      (descendedBidualityFunctor Q₀ ((F.comp G).comp Q₂) (H ⋙ I)
        (composeModelFactorization Q₀.functor Q₁.functor Q₂.functor F.functor G.functor H I p q) h₂) := by
  let FH := descendedBidualityFunctor Q₀ (F.comp Q₁) H p h₀
  let GI := descendedBidualityFunctor Q₁ (G.comp Q₂) I q h₁
  let s := composeModelFactorization Q₀.functor Q₁.functor Q₂.functor F.functor G.functor H I p q
  let FG := descendedBidualityFunctor Q₀ ((F.comp G).comp Q₂) (H ⋙ I) s h₂
  let a := descendedModelCompatibleIso Q₀ (F.comp Q₁) H p h₀
  let b := descendedModelCompatibleIso Q₁ (G.comp Q₂) I q h₁
  let c := descendedModelCompatibleIso Q₀ ((F.comp G).comp Q₂) (H ⋙ I) s h₂
  let t := (BidualityFunctor.CompatibleIso.associator F G Q₂).trans
    ((BidualityFunctor.CompatibleIso.whiskerLeft F b).trans
      ((BidualityFunctor.CompatibleIso.associator F Q₁ GI).symm.trans
        ((a.whiskerRight GI).trans (BidualityFunctor.CompatibleIso.associator Q₀ FH GI))))
  exact (BidualityFunctor.descendedCompatibleIso Q₀ FG (FH.comp GI)
    (c.symm.trans t) h₃).symm

end Composition
end
end Submission.Obl.hs304_local_verdier_theory_exists
