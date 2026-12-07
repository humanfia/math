-- Adapted from this LOT tree, obligation o170, session x0628, commit 142fd95,
-- Submission/Lib/HS304NeutralCylinder/Comparison.lean.
-- The form bridge is imported from ACCEPTED HS304WittBridge.
-- Adapted from: here:o170 (session x0628).
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! An identity comparison for a composite, from a composition comparison into
a functor that has an identity comparison (e.g. a projection after a section). -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- `F ⋙ G ≅ K ≅ 𝟭`, with the pairing coherence. -/
def identityComparisonComp {F : DualityFunctor D E} {G : DualityFunctor E D}
    {K : DualityFunctor D D} (I : F.CompositionComparison G K) (J : K.IdentityComparison) :
    (F.comp G).IdentityComparison where
  iso := I.iso ≪≫ J.iso
  coherent X := by
    change (I.iso.hom.app (D.obj X) ≫ J.iso.hom.app (D.obj X)) ≫
        D.map (I.iso.hom.app X ≫ J.iso.hom.app X) =
      G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom
    have hJ : J.iso.hom.app (D.obj X) ≫ D.map (J.iso.hom.app X) = (K.compare X).hom :=
      J.coherent X
    rw [D.map_comp, Category.assoc, ← Category.assoc (J.iso.hom.app (D.obj X)), hJ]
    exact I.coherent X

end Submission.Obl.hs304_compact_cylinder_neutral
