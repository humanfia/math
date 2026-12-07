-- Adapted from: here:o170, session x0623, commit 70d0a23, Submission/Obl/hs304_compact_witt_homotopy/DualAdjunction.lean.
import Submission.Lib.HS304CategoricalForms.RestrictedDuality
import Submission.Lib.HS304CategoricalForms.DualityFunctor
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory
open Submission.Lib.HS304CategoricalForms

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
  {B : Type u₂} [Category.{v₂} B]
  {D : Duality C} {E : Duality B}

noncomputable section

/-- The right adjoint forced by a left adjoint and a comparison with duality.
For a proper cylinder projection this is the relative duality functor. -/
def dualRightAdjoint (L : B ⥤ C) : B ⥤ C :=
  E.equivalence.inverse ⋙ L.op ⋙ D.functor

/-- The duality comparison turns the opposite of the given adjunction into
an adjunction with the original pushforward as left adjoint. -/
def dualizedAdjunction (F : DualityFunctor D E) (L : B ⥤ C)
    (adj : L ⊣ F.functor) : F.functor ⊣ dualRightAdjoint (D := D) (E := E) L := by
  let adj' := (D.equivalence.symm.toAdjunction.comp adj.op).comp E.equivalence.toAdjunction
  let e : (D.equivalence.inverse ⋙ F.functor.op) ⋙ E.functor ≅ F.functor :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft D.equivalence.inverse F.comparison.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight D.equivalence.counitIso F.functor ≪≫
      F.functor.leftUnitor
  exact adj'.ofNatIsoLeft e

/-- Any independently constructed relative-cylinder right adjoint has the
specified comparison with the duality-defined functor. -/
def relativeDualityIso (F : DualityFunctor D E) (L R : B ⥤ C)
    (hL : L ⊣ F.functor) (hR : F.functor ⊣ R) :
    R ≅ dualRightAdjoint (D := D) (E := E) L :=
  Adjunction.rightAdjointUniq hR (dualizedAdjunction F L hL)

end
end Submission.Obl.hs304_compact_cylinder_neutral
