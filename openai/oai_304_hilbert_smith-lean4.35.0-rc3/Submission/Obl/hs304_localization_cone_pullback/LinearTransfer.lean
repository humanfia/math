-- Adapted from this LOT tree, o249, session x1216, commit 9be79359018cffe3687963e25a2ca422ecae6215,
-- Submission/Obl/hs304_witt_localization_rows/LinearTransfer.lean.
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory

noncomputable section

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  (F : C ⥤ B) [F.Additive] [F.Full] [F.Faithful]

/-- The additive isomorphism on each hom group of a fully faithful additive functor. -/
@[simps!] def homAddEquiv (X Y : C) : (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
  AddEquiv.ofBijective F.mapAddHom ⟨F.map_injective, F.map_surjective⟩

/-- Pull back the scalar structure along the actual map on morphisms. -/
@[instance_reducible] def linearOfFullyFaithful (R : Type w) [Semiring R] [Linear R B] :
    Linear R C where
  homModule X Y := (homAddEquiv F X Y).module R
  smul_comp X Y Z r f g := by
    apply F.map_injective
    change F.map ((homAddEquiv F X Y).symm (r • F.map f) ≫ g) =
      F.map ((homAddEquiv F X Z).symm (r • F.map (f ≫ g)))
    rw [F.map_comp]
    change (homAddEquiv F X Y) ((homAddEquiv F X Y).symm (r • F.map f)) ≫ F.map g =
      (homAddEquiv F X Z) ((homAddEquiv F X Z).symm (r • F.map (f ≫ g)))
    simp only [AddEquiv.apply_symm_apply, F.map_comp, Linear.smul_comp]
  comp_smul X Y Z f r g := by
    apply F.map_injective
    change F.map (f ≫ (homAddEquiv F Y Z).symm (r • F.map g)) =
      F.map ((homAddEquiv F X Z).symm (r • F.map (f ≫ g)))
    rw [F.map_comp]
    change F.map f ≫ (homAddEquiv F Y Z) ((homAddEquiv F Y Z).symm (r • F.map g)) =
      (homAddEquiv F X Z) ((homAddEquiv F X Z).symm (r • F.map (f ≫ g)))
    simp only [AddEquiv.apply_symm_apply, F.map_comp, Linear.comp_smul]

end

end Submission.Obl.hs304_localization_cone_pullback
