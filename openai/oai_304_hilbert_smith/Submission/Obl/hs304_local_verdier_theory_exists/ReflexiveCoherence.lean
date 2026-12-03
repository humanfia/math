import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFunctor

/-! The original proper/open coherence laws restrict to the reflexive loci. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  {H : Submission.Lib.HS304CategoricalForms.Biduality A}
  [D.functor.Additive] [D.functor.CommShift ℤ] [D.reflexive.IsStableUnderShift ℤ]
  [E.functor.Additive] [E.functor.CommShift ℤ] [E.reflexive.IsStableUnderShift ℤ]
  [H.functor.Additive] [H.functor.CommShift ℤ] [H.reflexive.IsStableUnderShift ℤ]

namespace BidualityFunctor

/-- Restrict a specified pairing-compatible natural isomorphism. -/
def nativeCompatibleIso (F G : BidualityFunctor D E) (e : F.functor ≅ G.functor)
    (h : ∀ X : C,
      (e.app (D.obj X)).hom ≫ (G.comparison.app (op X)).hom ≫ E.map (e.app X).hom =
        (F.comparison.app (op X)).hom) :
    DualityFunctor.CompatibleIso F.native G.native where
  iso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk E.reflexive (e.app X.obj)) (by
      intro X Y f
      apply E.reflexive.ι.map_injective
      exact e.hom.naturality f.hom)
  coherent X := by
    apply E.reflexive.ι.map_injective
    exact h X.obj

/-- The identity coherence is inherited by the actual restricted functor. -/
def nativeIdentityComparison (F : BidualityFunctor D D) (e : F.functor ≅ 𝟭 C)
    (h : ∀ X : C,
      (e.app (D.obj X)).hom ≫ D.map (e.app X).hom =
        (F.comparison.app (op X)).hom) :
    DualityFunctor.IdentityComparison F.native where
  iso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk D.reflexive (e.app X.obj)) (by
      intro X Y f
      apply D.reflexive.ι.map_injective
      exact e.hom.naturality f.hom)
  coherent X := by
    apply D.reflexive.ι.map_injective
    exact h X.obj

/-- Composition coherence keeps its original comparison after restriction. -/
def nativeCompositionComparison
    (F : BidualityFunctor D E) (G : BidualityFunctor E H) (K : BidualityFunctor D H)
    (e : F.functor ⋙ G.functor ≅ K.functor)
    (h : ∀ X : C,
      (e.app (D.obj X)).hom ≫ (K.comparison.app (op X)).hom ≫ H.map (e.app X).hom =
        G.functor.map (F.comparison.app (op X)).hom ≫
          (G.comparison.app (op (F.functor.obj X))).hom) :
    DualityFunctor.CompositionComparison F.native G.native K.native where
  iso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk H.reflexive (e.app X.obj)) (by
      intro X Y f
      apply H.reflexive.ι.map_injective
      exact e.hom.naturality f.hom)
  coherent X := by
    apply H.reflexive.ι.map_injective
    exact h X.obj


universe v₄ u₄
variable {B' : Type u₄} [Category.{v₄} B'] [Preadditive B'] [HasShift B' ℤ]
  {E' : Submission.Lib.HS304CategoricalForms.Biduality B'}
  [E'.functor.Additive] [E'.functor.CommShift ℤ] [E'.reflexive.IsStableUnderShift ℤ]

/-- A coherent proper/open square restricts with the same pairing equation. -/
def nativeCoherenceSquare
    (F : BidualityFunctor D E) (G : BidualityFunctor E H)
    (I : BidualityFunctor D E') (J : BidualityFunctor E' H)
    (e : F.functor ⋙ G.functor ≅ I.functor ⋙ J.functor)
    (h : ∀ X : C,
      (e.app (D.obj X)).hom ≫
        (J.functor.map (I.comparison.app (op X)).hom ≫
          (J.comparison.app (op (I.functor.obj X))).hom) ≫ H.map (e.app X).hom =
        G.functor.map (F.comparison.app (op X)).hom ≫
          (G.comparison.app (op (F.functor.obj X))).hom) :
    DualityFunctor.CompatibleIso (F.native.comp G.native) (I.native.comp J.native) where
  iso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk H.reflexive (e.app X.obj)) (by
      intro X Y f
      apply H.reflexive.ι.map_injective
      exact e.hom.naturality f.hom)
  coherent X := by
    apply H.reflexive.ι.map_injective
    exact h X.obj

end BidualityFunctor
end
end Submission.Obl.hs304_local_verdier_theory_exists
