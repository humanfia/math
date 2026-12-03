-- Adapted from: here:o218
-- Biduality sign conventions developed by session x0781.
import Submission.Lib.HS304TranslatedDuality.TranslatedFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304TranslatedDuality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]

/-- Reverse the biduality sign while preserving the actual dual functor. -/
def negativeDuality (D : Duality C) : Duality C where
  functor := D.functor
  bidual := -D.bidual
  coherence := by
    let := D.additive
    intro X
    change (-(D.eta (D.obj X)).hom) ≫ D.functor.map (-(D.eta X).hom).op = 𝟙 _
    rw [op_neg, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact D.coherence X
  additive := D.additive
  commShift := D.commShift

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Reversing biduality's sign preserves exactness. -/
theorem negativeDuality_exact (D : Duality C) (hD : D.IsExact) :
    (negativeDuality D).IsExact := by
  constructor
  · exact hD.1
  · intro T
    change T.mor₃ ≫ (-(D.eta T.obj₁).hom)⟦(1 : ℤ)⟧' =
      (-(D.eta T.obj₃).hom) ≫ (D.dualTriangle (D.dualTriangle T)).mor₃
    calc
      T.mor₃ ≫ (-(D.eta T.obj₁).hom)⟦(1 : ℤ)⟧' =
          -(T.mor₃ ≫ ((D.eta T.obj₁).hom)⟦(1 : ℤ)⟧') := by
        rw [Functor.map_neg, Preadditive.comp_neg]
      _ = -((D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃) :=
        congrArg Neg.neg (hD.2 T)
      _ = (-(D.eta T.obj₃).hom) ≫ (D.dualTriangle (D.dualTriangle T)).mor₃ := by
        rw [Preadditive.neg_comp]

/-- The neighboring duality with the sign used by symmetric cones. -/
def neighborDuality (D : Duality C) (hD : D.IsExact) : Duality C :=
  negativeDuality (translatedDuality D hD)

theorem neighborDuality_exact (D : Duality C) (hD : D.IsExact) :
    (neighborDuality D hD).IsExact :=
  negativeDuality_exact _ (translatedDuality_exact D hD)

theorem neighborDuality_connecting (D : Duality C) (hD : D.IsExact) (X : C) :
    (dualConnectingIso (neighborDuality D hD)).hom.app (op X) =
      -((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧' :=
  translatedDuality_connecting D hD X

variable {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
  {D : Duality C} {E : Duality B}

/-- Simultaneous sign reversal leaves an exact duality functor unchanged. -/
def negativeFunctor (F : ExactDualityFunctor D E) :
    ExactDualityFunctor (negativeDuality D) (negativeDuality E) where
  functor := F.functor
  comparison := F.comparison
  coherent := by
    let := F.additive
    intro X
    change F.functor.map (-(D.eta X).hom) ≫ (F.toDualityFunctor.compare (D.obj X)).hom =
      (-(E.eta (F.functor.obj X)).hom) ≫ E.map (F.toDualityFunctor.compare X).hom
    simpa only [Functor.map_neg, Preadditive.neg_comp] using congrArg Neg.neg (F.coherent X)
  additive := F.additive
  commShift := F.commShift
  distinguished := F.distinguished
  comparisonShift := F.comparisonShift

/-- The exact push comparison in the symmetric-cone neighboring convention. -/
def neighborFunctor (hD : D.IsExact) (hE : E.IsExact) (F : ExactDualityFunctor D E) :
    ExactDualityFunctor (neighborDuality D hD) (neighborDuality E hE) :=
  negativeFunctor (translatedFunctor hD hE F)

end

end Submission.Lib.HS304TranslatedDuality
