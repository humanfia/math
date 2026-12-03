import Submission.Obl.hs304_local_verdier_theory_exists.Descent

/-! Descend the specified identity/composition/base-change pairing squares. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
noncomputable section
variable {C B A : Type*} [Category* C] [Category* B] [Category* A]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  {T : Submission.Lib.HS304CategoricalForms.Biduality A}

namespace BidualityFunctor.CompatibleIso

/-- Change both underlying functors using their specified isomorphisms. -/
def transport {F G : BidualityFunctor D E} (a : BidualityFunctor.CompatibleIso F G)
    {F' G' : C ⥤ B} (p : F.functor ≅ F') (q : G.functor ≅ G') :
    BidualityFunctor.CompatibleIso (F.transport p) (G.transport q) where
  iso := p.symm ≪≫ a.iso ≪≫ q
  coherent X := by
    change ((p.app (D.obj X)).inv ≫ (a.iso.app (D.obj X)).hom ≫ (q.app (D.obj X)).hom) ≫
        ((q.app (D.obj X)).inv ≫ (G.compare X).hom ≫ E.map (q.app X).inv) ≫
        E.map ((p.app X).inv ≫ (a.iso.app X).hom ≫ (q.app X).hom) =
      (p.app (D.obj X)).inv ≫ (F.compare X).hom ≫ E.map (p.app X).inv
    calc
      _ = (p.app (D.obj X)).inv ≫
          ((a.iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (a.iso.app X).hom) ≫
          E.map (p.app X).inv := by
        simp [Submission.Lib.HS304CategoricalForms.Biduality.map,
          ← E.functor.map_comp, ← op_comp, Category.assoc]
      _ = _ := by rw [a.coherent]

/-- Postcomposition by a coherent functor preserves the original pairing square. -/
def whiskerRight {F G : BidualityFunctor D E}
    (a : BidualityFunctor.CompatibleIso F G) (H : BidualityFunctor E T) :
    BidualityFunctor.CompatibleIso (F.comp H) (G.comp H) where
  iso := isoWhiskerRight a.iso H.functor
  coherent X := by
    change H.functor.map (a.iso.app (D.obj X)).hom ≫
        (H.functor.map (G.compare X).hom ≫ (H.compare (G.functor.obj X)).hom) ≫
        T.map (H.functor.map (a.iso.app X).hom) =
      H.functor.map (F.compare X).hom ≫ (H.compare (F.functor.obj X)).hom
    calc
      _ = H.functor.map (a.iso.app (D.obj X)).hom ≫
          H.functor.map (G.compare X).hom ≫ H.functor.map (E.map (a.iso.app X).hom) ≫
          (H.compare (F.functor.obj X)).hom := by
        simp only [Category.assoc]
        rw [← H.naturality]
      _ = H.functor.map ((a.iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫
          E.map (a.iso.app X).hom) ≫ (H.compare (F.functor.obj X)).hom := by
        simp only [H.functor.map_comp, Category.assoc]
      _ = _ := by rw [a.coherent]

end BidualityFunctor.CompatibleIso

/-- A coherent isomorphism on models descends through two specified functor
factorizations once their comparison equations on models are known. -/
def descendedCompatibleIsoOfComparisons
    (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (F G : BidualityFunctor D T) (H I : BidualityFunctor E T)
    (p : F.functor ≅ Q.functor ⋙ H.functor)
    (q : G.functor ≅ Q.functor ⋙ I.functor)
    (a : BidualityFunctor.CompatibleIso F G)
    (hF : ∀ X : C, ((Q.comp H).compare X).hom = ((F.transport p).compare X).hom)
    (hG : ∀ X : C, ((Q.comp I).compare X).hom = ((G.transport q).compare X).hom)
    (hQ : ((whiskeringLeft C B A).obj Q.functor).FullyFaithful) :
    BidualityFunctor.CompatibleIso H I := by
  refine BidualityFunctor.descendedCompatibleIso Q H I ?_ hQ
  refine { iso := p.symm ≪≫ a.iso ≪≫ q, coherent := ?_ }
  intro X
  rw [hG, hF]
  exact (a.transport p q).coherent X

/-- The functors chosen by descent automatically satisfy both model comparison
premises, so every compatible model isomorphism descends with its given square. -/
def descendedCompatibleIsoOfModels (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (F G : BidualityFunctor D T) (H I : B ⥤ A)
    (p : F.functor ≅ Q.functor ⋙ H) (q : G.functor ≅ Q.functor ⋙ I)
    (a : BidualityFunctor.CompatibleIso F G)
    (hQop : ((whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful)
    (hQ : ((whiskeringLeft C B A).obj Q.functor).FullyFaithful) :
    BidualityFunctor.CompatibleIso
      (descendedBidualityFunctor Q F H p hQop)
      (descendedBidualityFunctor Q G I q hQop) :=
  descendedCompatibleIsoOfComparisons Q F G _ _ p q a
    (descendedComparison_comp Q F H p hQop)
    (descendedComparison_comp Q G I q hQop) hQ

/-- The localization instance, for actual proper/open composition and base-change
isomorphisms on the chosen model operations. -/
def localizedCompatibleIsoOfModels (Q : BidualityFunctor D E)
    (W : MorphismProperty C) [Q.functor.IsLocalization W]
    (F G : BidualityFunctor D T) (H I : B ⥤ A)
    (p : F.functor ≅ Q.functor ⋙ H) (q : G.functor ≅ Q.functor ⋙ I)
    (a : BidualityFunctor.CompatibleIso F G) :
    BidualityFunctor.CompatibleIso
      (localizedBidualityFunctor Q W F H p) (localizedBidualityFunctor Q W G I q) := by
  letI := Localization.essSurj Q.functor W
  exact descendedCompatibleIsoOfModels Q F G H I p q a
    (Localization.fullyFaithfulWhiskeringLeft Q.functor.op W.op A)
    (Localization.fullyFaithfulWhiskeringLeft Q.functor W A)

/-- Identity coherence descends from its model isomorphism to the localization
functor, with the actual identity functor in the target category. -/
def descendedIdentityComparisonOfModels (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (F : BidualityFunctor D E) (H : B ⥤ B)
    (p : F.functor ≅ Q.functor ⋙ H) (a : BidualityFunctor.CompatibleIso F Q)
    (hQop : ((whiskeringLeft Cᵒᵖ Bᵒᵖ B).obj Q.functor.op).FullyFaithful)
    (hQ : ((whiskeringLeft C B B).obj Q.functor).FullyFaithful) :
    BidualityFunctor.IdentityComparison (descendedBidualityFunctor Q F H p hQop) :=
  BidualityFunctor.IdentityComparison.ofCompatible
    (descendedCompatibleIsoOfComparisons Q F Q
      (descendedBidualityFunctor Q F H p hQop) (BidualityFunctor.id E) p
      (Functor.rightUnitor Q.functor).symm a
      (descendedComparison_comp Q F H p hQop)
      (by
        intro X
        simp [BidualityFunctor.comp, BidualityFunctor.id, BidualityFunctor.transport,
          BidualityFunctor.compare, Submission.Lib.HS304CategoricalForms.Biduality.map]) hQ)

/-- Localization supplies both fully faithful precomposition functors. -/
def localizedIdentityComparisonOfModels (Q : BidualityFunctor D E)
    (W : MorphismProperty C) [Q.functor.IsLocalization W]
    (F : BidualityFunctor D E) (H : B ⥤ B)
    (p : F.functor ≅ Q.functor ⋙ H) (a : BidualityFunctor.CompatibleIso F Q) :
    BidualityFunctor.IdentityComparison (localizedBidualityFunctor Q W F H p) := by
  letI := Localization.essSurj Q.functor W
  exact descendedIdentityComparisonOfModels Q F H p a
    (Localization.fullyFaithfulWhiskeringLeft Q.functor.op W.op B)
    (Localization.fullyFaithfulWhiskeringLeft Q.functor W B)

end
end Submission.Obl.hs304_local_verdier_theory_exists
