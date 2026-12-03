-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file ShiftCompatibility.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Mathlib

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
    {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ]
    {F G : C ⥤ B} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)

/-- Shift compatibility can be cancelled in the additive degree. -/
theorem shiftCompatibility_cancel (a b : ℤ)
    (ha : NatTrans.CommShiftCore τ a) (hab : NatTrans.CommShiftCore τ (a + b)) :
    NatTrans.CommShiftCore τ b := by
  let p : shiftFunctor C b ⋙ F ⟶ G ⋙ shiftFunctor B b :=
    (F.commShiftIso b).hom ≫ Functor.whiskerRight τ _
  let q : shiftFunctor C b ⋙ F ⟶ G ⋙ shiftFunctor B b :=
    Functor.whiskerLeft _ τ ≫ (G.commShiftIso b).hom
  have hshifted (Y : C) : p.app (Y⟦a⟧) = q.app (Y⟦a⟧) := by
    have h := congrArg
      (fun f => F.map ((shiftFunctorAdd C a b).inv.app Y) ≫ f ≫
        (shiftFunctorAdd B a b).hom.app (G.obj Y))
      (NatTrans.CommShiftCore.shift_app_comm τ hab Y)
    simp only [Category.assoc] at h
    rw [(shiftFunctorAdd B a b).hom.naturality (τ.app Y)] at h
    rw [Functor.commShiftIso_add, Functor.commShiftIso_add] at h
    simp only [Functor.CommShift.isoAdd_hom_app, Category.assoc] at h
    rw [τ.naturality_assoc ((shiftFunctorAdd C a b).inv.app Y)] at h
    simp only [← F.map_comp_assoc, ← G.map_comp_assoc,
      Iso.inv_hom_id_app, F.map_id, G.map_id,
      Category.id_comp, Iso.inv_hom_id_app_assoc] at h
    have hh := congrArg (shiftFunctor B b).map
      (NatTrans.CommShiftCore.shift_app_comm τ ha Y)
    simp only [Functor.map_comp] at hh
    change (F.commShiftIso b).hom.app (Y⟦a⟧) ≫ (τ.app (Y⟦a⟧))⟦b⟧' =
      τ.app ((Y⟦a⟧)⟦b⟧) ≫ (G.commShiftIso b).hom.app (Y⟦a⟧)
    apply (cancel_mono (((G.commShiftIso a).hom.app Y)⟦b⟧')).mp
    rw [Category.assoc, ← hh]
    simpa only [Functor.comp_map, Functor.comp_obj, Category.comp_id,
      Category.assoc] using h
  constructor
  ext X
  let Y := (shiftFunctor C a).objPreimage X
  let e := (shiftFunctor C a).objObjPreimageIso X
  change p.app X = q.app X
  apply (cancel_epi ((shiftFunctor C b ⋙ F).map e.hom)).mp
  rw [p.naturality, q.naturality, hshifted Y]

/-- A transformation of integer-shift functors is shift-compatible once
the square for the generating shift by one is checked. -/
theorem shiftCompatibility_of_one (h : NatTrans.CommShiftCore τ (1 : ℤ)) :
    NatTrans.CommShift τ ℤ := by
  have hneg : NatTrans.CommShiftCore τ (-1 : ℤ) :=
    shiftCompatibility_cancel τ 1 (-1) h (by
      simpa only [add_neg_cancel] using NatTrans.CommShiftCore.zero (τ := τ) ℤ)
  apply NatTrans.CommShift.of_core
  intro n
  induction n using Int.induction_on with
  | zero => exact NatTrans.CommShiftCore.zero (τ := τ) ℤ
  | succ n hn => exact hn.add h
  | pred n hn => simpa only [sub_eq_add_neg] using hn.add hneg

end Submission.Obl.hs304_translated_region_contraction
