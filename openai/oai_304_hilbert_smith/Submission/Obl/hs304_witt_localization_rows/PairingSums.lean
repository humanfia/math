-- Adapted from this LOT tree, o218, session x0781, commit a27641da,
-- Submission/Obl/hs304_neighbor_localization_boundary/ConeRepresentativeSums.lean.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasBinaryBiproducts B] {D : Duality C} {E : Duality B}

/-- Block pairings commute with simultaneous pullback in the two summands. -/
theorem blockPairing_pullback {X Y X' Y' : C}
    (a : X' ⟶ D.obj X') (b : Y' ⟶ D.obj Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    blockPairing (f ≫ a ≫ D.map f) (g ≫ b ≫ D.map g) =
      biprod.map f g ≫ blockPairing a b ≫ D.map (biprod.map f g) := by
  simp only [blockPairing, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, ← D.map_comp, biprod.map_fst, biprod.map_snd,
    biprod.map_fst_assoc, biprod.map_snd_assoc]

/-- An additive duality functor carries arbitrary block pairings through its
actual biproduct comparison; the source pairings need not be invertible. -/
theorem map_blockPairing (F : DualityFunctor D E) [F.functor.Additive]
    {X Y : C} (f : X ⟶ D.obj X) (g : Y ⟶ D.obj Y) :
    F.functor.map (blockPairing f g) ≫ (F.compare (X ⊞ Y)).hom =
      (mapBiprodIso F X Y).hom ≫
        blockPairing (F.functor.map f ≫ (F.compare X).hom)
          (F.functor.map g ≫ (F.compare Y).hom) ≫
        E.map (mapBiprodIso F X Y).hom := by
  calc
    _ = (F.functor.map biprod.fst ≫ (F.functor.map f ≫ (F.compare X).hom) ≫
            E.map (F.functor.map biprod.fst)) +
          (F.functor.map biprod.snd ≫ (F.functor.map g ≫ (F.compare Y).hom) ≫
            E.map (F.functor.map biprod.snd)) := by
      simp only [blockPairing, Functor.map_add, Functor.map_comp,
        Preadditive.add_comp, Category.assoc, F.naturality]
    _ = _ := by
      simp only [mapBiprodIso, blockPairing, Preadditive.comp_add,
        Preadditive.add_comp, Category.assoc, ← E.map_comp,
        biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc]


end

end Submission.Obl.hs304_witt_localization_rows
