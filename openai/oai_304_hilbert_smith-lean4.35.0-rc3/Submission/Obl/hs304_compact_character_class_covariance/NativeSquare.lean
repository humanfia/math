import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt

noncomputable section

universe u₁ u₂ u₃ v₁ v₂ v₃
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  {D : Duality C} {H : Duality B} {E : Duality A}

/-- Composition of form-induced maps has the native composite pairing on generators. -/
theorem nativeWitt_composition_class (Q : DualityFunctor D H) (G : DualityFunctor H E)
    (q : WittGroup D →+ WittGroup H) (k : WittGroup H →+ WittGroup E)
    (hq : ∀ a : D.Form, q (wittClass D a) = wittClass H (Q.mapForm a))
    (hk : ∀ a : H.Form, k (wittClass H a) = wittClass E (G.mapForm a))
    (a : D.Form) : k (q (wittClass D a)) = wittClass E ((Q.comp G).mapForm a) := by
  rw [hq, hk]
  let e := (categoricalFunctor Q).compositionFormIsometry (categoricalFunctor G)
    (categoricalForm a)
  exact (nativeWittClass_isometry E { iso := e.iso, preserves := e.preserves }).symm

/-- A compatible functor square gives the same square on all native Witt classes. -/
theorem nativeWitt_square (Q : DualityFunctor D H) (G : DualityFunctor H E)
    (F : DualityFunctor D E) (c : DualityFunctor.CompatibleIso (Q.comp G) F)
    (q : WittGroup D →+ WittGroup H) (k : WittGroup H →+ WittGroup E)
    (f : WittGroup D →+ WittGroup E)
    (hq : ∀ a : D.Form, q (wittClass D a) = wittClass H (Q.mapForm a))
    (hk : ∀ a : H.Form, k (wittClass H a) = wittClass E (G.mapForm a))
    (hf : ∀ a : D.Form, f (wittClass D a) = wittClass E (F.mapForm a)) :
    k.comp q = f := by
  apply nativeWitt_hom_ext D
  intro a
  simp only [AddMonoidHom.comp_apply, hq, hk, hf]
  let e := (categoricalFunctor (Q.comp G)).isometryOfNatIso
    (categoricalFunctor F) c.iso c.coherent (categoricalForm a)
  let d := (categoricalFunctor Q).compositionFormIsometry (categoricalFunctor G)
    (categoricalForm a)
  have he : wittClass E ((Q.comp G).mapForm a) = wittClass E (F.mapForm a) :=
    nativeWittClass_isometry E { iso := e.iso, preserves := e.preserves }
  have hd : wittClass E ((Q.comp G).mapForm a) =
      wittClass E (G.mapForm (Q.mapForm a)) :=
    nativeWittClass_isometry E { iso := d.iso, preserves := d.preserves }
  exact hd.symm.trans he

end
end Submission.Obl.hs304_compact_character_class_covariance
