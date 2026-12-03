import Submission.Obl.hs304_local_verdier_theory_exists.WeakLineNormalization
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorCalculus

/-! Uniform reversal of weak evaluation signs preserves the actual functors,
comparison isomorphisms and every specified identity/composition square. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
namespace BidualityFunctor
variable {C B T : Type*} [Category* C] [Category* B] [Category* T]
  [Preadditive C] [Preadditive B] [Preadditive T]
  {D : Biduality C} {E : Biduality B} {J : Biduality T}
  [D.functor.Additive] [E.functor.Additive] [J.functor.Additive]

/-- Reverse both weak evaluation signs, retaining the given operation and comparison. -/
def negated (F : BidualityFunctor D E) [F.functor.Additive] :
    BidualityFunctor (negatedBiduality D) (negatedBiduality E) where
  functor := F.functor
  comparison := F.comparison
  coherent := negatedComparison_coherent D E F.functor F.comparison F.coherent

/-- The same natural isomorphism preserves the uniformly negated pairings. -/
def CompatibleIso.negated {F G : BidualityFunctor D E}
    [F.functor.Additive] [G.functor.Additive] (a : CompatibleIso F G) :
    CompatibleIso F.negated G.negated where
  iso := a.iso
  coherent := a.coherent

/-- The original identity square also works for the uniformly reversed evaluation. -/
def IdentityComparison.negated {F : BidualityFunctor D D} [F.functor.Additive]
    (a : IdentityComparison F) : IdentityComparison F.negated where
  iso := a.iso
  coherent := a.coherent

/-- Negation commutes with weak-functor composition, by the identity on the
literal composite operation and the same composite pairing comparison. -/
def negatedComposition (F : BidualityFunctor D E) (G : BidualityFunctor E J)
    [F.functor.Additive] [G.functor.Additive] :
    letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
    CompatibleIso (F.negated.comp G.negated) (F.comp G).negated := by
  letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
  refine ⟨Iso.refl _, ?_⟩
  intro X
  change (𝟙 _) ≫ ((F.comp G).compare X).hom ≫ J.functor.map (𝟙 _) =
    ((F.comp G).compare X).hom
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- A specified composition law is preserved by a single evaluation sign change. -/
def CompatibleIso.negatedComposition
    {F : BidualityFunctor D E} {G : BidualityFunctor E J} {H : BidualityFunctor D J}
    [F.functor.Additive] [G.functor.Additive] [H.functor.Additive]
    (a : CompatibleIso (F.comp G) H) :
    CompatibleIso (F.negated.comp G.negated) H.negated := by
  letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
  exact (BidualityFunctor.negatedComposition F G).trans a.negated

end BidualityFunctor

section Squares
variable {C₀ C₁ C₂ C₃ : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]
  [Preadditive C₀] [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  {D₀ : Biduality C₀} {D₁ : Biduality C₁} {D₂ : Biduality C₂} {D₃ : Biduality C₃}
  [D₀.functor.Additive] [D₁.functor.Additive] [D₂.functor.Additive] [D₃.functor.Additive]
  {F : BidualityFunctor D₀ D₁} {K : BidualityFunctor D₁ D₃}
  {I : BidualityFunctor D₀ D₂} {G : BidualityFunctor D₂ D₃}
  [F.functor.Additive] [K.functor.Additive] [I.functor.Additive] [G.functor.Additive]

/-- Every specified weak proper/open square survives simultaneous reversal of
the four evaluation signs, with exactly its original natural isomorphism. -/
def BidualityFunctor.CompatibleIso.negatedSquare
    (a : BidualityFunctor.CompatibleIso (F.comp K) (I.comp G)) :
    BidualityFunctor.CompatibleIso (F.negated.comp K.negated) (I.negated.comp G.negated) := by
  letI : (F.comp K).functor.Additive := inferInstanceAs (F.functor ⋙ K.functor).Additive
  letI : (I.comp G).functor.Additive := inferInstanceAs (I.functor ⋙ G.functor).Additive
  exact ((BidualityFunctor.negatedComposition F K).trans a.negated).trans
    (BidualityFunctor.negatedComposition I G).symm

end Squares

theorem negatedBiduality_reflexive_eq
    {C : Type*} [Category* C] [Preadditive C] (D : Biduality C) [D.functor.Additive] :
    (negatedBiduality D).reflexive = D.reflexive := by
  funext X
  exact propext (negatedBiduality_reflexive_iff D X)

end
end Submission.Obl.hs304_local_verdier_theory_exists
