import Submission.Obl.hs304_local_sheet_witt_comparison.FoldPairings
import Submission.Obl.hs304_local_sphere_pairing_symmetry.LineSymmetry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v u' v'

/-- A linear functor lifts every isomorphism between two given copies of a
nonzero scalar line. It need not be full on the whole category. -/
def lift_iso_on_scalar_line
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear ℝ B]
    (F : C ⥤ B)
    (hF : ∀ (X Y : C) (r : ℝ) (f : X ⟶ Y), F.map (r • f) = r • F.map f)
    {X Y : C} (a : X ≅ Y)
    (hX : ∀ f : F.obj X ⟶ F.obj X, ∃ r : ℝ, f = r • 𝟙 (F.obj X))
    (hn : 𝟙 (F.obj X) ≠ 0) (e : F.obj X ≅ F.obj Y) :
    {d : X ≅ Y // F.map d.hom = e.hom} := by
  let k := e ≪≫ (F.mapIso a).symm
  let r := Classical.choose (hX k.hom)
  have hr : k.hom = r • 𝟙 (F.obj X) := Classical.choose_spec (hX k.hom)
  have hrne : r ≠ 0 := by
    intro hz
    apply hn
    rw [← k.hom_inv_id, hr, hz, zero_smul, zero_comp]
  let d := Submission.Lib.HS304CategoricalForms.Duality.scalarIso r hrne X ≪≫ a
  refine ⟨d, ?_⟩
  calc
    F.map d.hom = r • F.map a.hom := by
      simp [d, Submission.Lib.HS304CategoricalForms.Duality.scalarIso, hF]
    _ = k.hom ≫ F.map a.hom := by rw [hr, Linear.smul_comp, Category.id_comp]
    _ = e.hom := by
      simp only [k, Iso.trans_hom, Iso.symm_hom, ← Functor.mapIso_hom,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Restriction to a nonempty chart reflects isometry between scalar line
forms, once it is linear and both the source and image lines have scalar End. -/
def reflect_line_isometry
    {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [Linear ℝ C]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ] [Linear ℝ B]
    {D : Duality C} {E : Duality B} (F : DualityFunctor D E)
    (hF : ∀ (X Y : C) (r : ℝ) (f : X ⟶ Y),
      F.functor.map (r • f) = r • F.functor.map f)
    (A B' : D.Form) (a : A.obj ≅ B'.obj)
    (hA : ∀ f : A.obj ⟶ A.obj, ∃ r : ℝ, f = r • 𝟙 A.obj)
    (hFA : ∀ f : F.functor.obj A.obj ⟶ F.functor.obj A.obj,
      ∃ r : ℝ, f = r • 𝟙 (F.functor.obj A.obj))
    (hn : 𝟙 (F.functor.obj A.obj) ≠ 0)
    (e : (F.mapForm A).Isometry (F.mapForm B')) : A.Isometry B' := by
  let d := lift_iso_on_scalar_line F.functor hF a hFA hn e.iso
  refine ⟨d.val, ?_⟩
  apply Submission.Obl.hs304_local_sphere_pairing_symmetry.map_injective_on_line
    F.functor hF A.pairing hA hn
  apply (cancel_mono (F.compare A.obj).hom).mp
  calc
    _ = F.functor.map d.val.hom ≫ (F.mapForm B').pairing.hom ≫
        E.map (F.functor.map d.val.hom) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [F.naturality d.val.hom]
      simp only [DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = (F.mapForm A).pairing.hom := by rw [d.property]; exact e.preserves

/-- The same reflection applies to actual opposite pairings. -/
theorem reflect_line_opposite
    {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [Linear ℝ C]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ] [Linear ℝ B]
    {D : Duality C} {E : Duality B} (F : DualityFunctor D E) [F.functor.Additive]
    (hF : ∀ (X Y : C) (r : ℝ) (f : X ⟶ Y),
      F.functor.map (r • f) = r • F.functor.map f)
    (A B' : D.Form) (a : A.obj ≅ B'.obj)
    (hA : ∀ f : A.obj ⟶ A.obj, ∃ r : ℝ, f = r • 𝟙 A.obj)
    (hFA : ∀ f : F.functor.obj A.obj ⟶ F.functor.obj A.obj,
      ∃ r : ℝ, f = r • 𝟙 (F.functor.obj A.obj))
    (hn : 𝟙 (F.functor.obj A.obj) ≠ 0)
    (h : (F.mapForm A).IsOpposite (F.mapForm B')) : A.IsOpposite B' := by
  obtain ⟨e, he⟩ := h
  let d := lift_iso_on_scalar_line F.functor hF a hFA hn e
  refine ⟨d.val, ?_⟩
  apply Submission.Obl.hs304_local_sphere_pairing_symmetry.map_injective_on_line
    F.functor hF A.pairing hA hn
  apply (cancel_mono (F.compare A.obj).hom).mp
  calc
    _ = F.functor.map d.val.hom ≫ (F.mapForm B').pairing.hom ≫
        E.map (F.functor.map d.val.hom) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [F.naturality d.val.hom]
      simp only [DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = -(F.mapForm A).pairing.hom := by rw [d.property]; exact he
    _ = _ := by
      change -(F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) =
        F.functor.map (-A.pairing.hom) ≫ (F.compare A.obj).hom
      rw [Functor.map_neg, Preadditive.neg_comp]

end

end Submission.Obl.hs304_local_sheet_witt_comparison
