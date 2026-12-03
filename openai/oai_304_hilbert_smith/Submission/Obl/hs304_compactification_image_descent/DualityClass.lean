import Submission.Obl.hs304_compactification_image_descent.Calculus
import Submission.Obl.hs304_compactification_image_descent.FaithfulImage

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {T : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} T]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive T]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ] [HasShift T ℤ]
  {D : Duality A} {E : Duality B} {H : Duality C} {J : Duality T}

/-- Pairing-compatible isomorphism, as an equivalence relation. -/
def dualitySetoid (D : Duality A) (E : Duality B) : Setoid (DualityFunctor D E) where
  r F G := Nonempty (DualityFunctor.CompatibleIso F G)
  iseqv := ⟨fun F => ⟨CompatibleIso.refl F⟩,
    fun ⟨c⟩ => ⟨CompatibleIso.symm c⟩,
    fun ⟨c⟩ ⟨d⟩ => ⟨CompatibleIso.trans c d⟩⟩

/-- Classes retain exactly the existence of a comparison preserving pairings. -/
abbrev DualityClass (D : Duality A) (E : Duality B) := Quotient (dualitySetoid D E)

abbrev dclass (F : DualityFunctor D E) : DualityClass D E := Quotient.mk _ F

namespace DualityClass

theorem eq_iff (F G : DualityFunctor D E) :
    dclass F = dclass G ↔ Nonempty (DualityFunctor.CompatibleIso F G) :=
  ⟨fun h => @Quotient.exact _ (dualitySetoid D E) F G h,
    fun h => @Quotient.sound _ (dualitySetoid D E) F G h⟩

theorem ofIso {F G : DualityFunctor D E} (c : DualityFunctor.CompatibleIso F G) :
    dclass F = dclass G := @Quotient.sound _ (dualitySetoid D E) F G ⟨c⟩

/-- Composition descends because compatible isomorphisms can be whiskered. -/
def comp (F : DualityClass D E) (G : DualityClass E H) : DualityClass D H :=
  Quotient.liftOn₂ F G (fun F G => dclass (F.comp G)) (by
    intro F₁ G₁ F₂ G₂ hF hG
    rcases hF with ⟨c⟩
    rcases hG with ⟨d⟩
    exact ofIso (CompatibleIso.trans
      (CompatibleIso.whiskerRight c G₁)
      (CompatibleIso.whiskerLeft F₂ d)))

theorem comp_mk (F : DualityFunctor D E) (G : DualityFunctor E H) :
    comp (dclass F) (dclass G) = dclass (F.comp G) := rfl

/-- Associativity holds after passing to compatible-isomorphism classes. -/
theorem assoc (F : DualityClass D E) (G : DualityClass E H) (K : DualityClass H J) :
    comp (comp F G) K = comp F (comp G K) := by
  induction F using Quotient.inductionOn with | _ F =>
  induction G using Quotient.inductionOn with | _ G =>
  induction K using Quotient.inductionOn with | _ K =>
  exact ofIso (CompatibleIso.assoc F G K)

abbrev identity (D : Duality A) : DualityClass D D := dclass (dualityId D)

theorem id_comp (F : DualityClass D E) : comp (identity D) F = F := by
  induction F using Quotient.inductionOn with | _ F =>
  exact ofIso (CompatibleIso.idComp F)

theorem comp_id (F : DualityClass D E) : comp F (identity E) = F := by
  induction F using Quotient.inductionOn with | _ F =>
  exact ofIso (CompatibleIso.compId F)

/-- A fully faithful duality functor can be cancelled at the level of classes. -/
theorem cancel_right (F G : DualityClass D E) (K : DualityFunctor E H)
    (hK : K.functor.FullyFaithful) (h : comp F (dclass K) = comp G (dclass K)) : F = G := by
  induction F using Quotient.inductionOn with | _ F =>
  induction G using Quotient.inductionOn with | _ G =>
  obtain ⟨c⟩ := (eq_iff _ _).1 h
  exact ofIso (CompatibleIso.cancelRight K hK c)

/-- Cancellation also works on a fully faithful essential image. -/
theorem cancel_on_image (O : DualityFunctor D E) (K : DualityFunctor E J)
    (hO : O.functor.FullyFaithful) (hOK : (O.functor ⋙ K.functor).FullyFaithful)
    (F G : DualityFunctor H E)
    (hF : ∀ X : C, O.functor.essImage (F.functor.obj X))
    (hG : ∀ X : C, O.functor.essImage (G.functor.obj X))
    (h : comp (dclass F) (dclass K) = comp (dclass G) (dclass K)) :
    dclass F = dclass G := by
  obtain ⟨c⟩ := (eq_iff _ _).1 h
  exact ofIso (liftCompatibleIsoOnImage O K hO hOK F G hF hG c)

end DualityClass

end Submission.Obl.hs304_compactification_image_descent
