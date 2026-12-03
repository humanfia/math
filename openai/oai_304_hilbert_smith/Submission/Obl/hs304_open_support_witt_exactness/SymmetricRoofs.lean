import Submission.Obl.hs304_open_support_witt_exactness.FormsBridge
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- A functor's kernel on morphisms is stable under source scalars:
scalar multiplication is composition with the scalar identity. -/
theorem map_smul_eq [Linear ℚ C] (F : C ⥤ B) {X Y : C}
    {f g : X ⟶ Y} (h : F.map f = F.map g) (r : ℚ) :
    F.map (r • f) = F.map (r • g) := by
  have hf : r • f = (r • 𝟙 X) ≫ f := by simp only [Linear.smul_comp, Category.id_comp]
  have hg : r • g = (r • 𝟙 X) ≫ g := by simp only [Linear.smul_comp, Category.id_comp]
  rw [hf, hg, F.map_comp, F.map_comp, h]

theorem symmetric_pullback (E : Duality B) {X Y : B}
    (a : X ⟶ E.obj X) (ha : a = (E.eta X).hom ≫ E.map a) (f : Y ⟶ X) :
    f ≫ a ≫ E.map f = (E.eta Y).hom ≫ E.map (f ≫ a ≫ E.map f) := by
  calc
    _ = (f ≫ (E.eta X).hom) ≫ E.map a ≫ E.map f := by
      simpa only [Category.assoc] using congrArg (fun z => f ≫ z ≫ E.map f) ha
    _ = ((E.eta Y).hom ≫ E.map (E.map f)) ≫ E.map a ≫ E.map f := by
      rw [show f ≫ (E.eta X).hom = (E.eta Y).hom ≫ E.map (E.map f) from
        E.bidual.hom.naturality f]
    _ = _ := by simp only [E.map_comp, Category.assoc]

/-- Coherent duality comparisons preserve transposes, including singular pairings. -/
theorem map_transpose (F : DualityFunctor D E) {X : C} (b : X ⟶ D.obj X) :
    F.functor.map ((D.eta X).hom ≫ D.map b) ≫ (F.compare X).hom =
      (E.eta (F.functor.obj X)).hom ≫
        E.map (F.functor.map b ≫ (F.compare X).hom) := by
  rw [F.functor.map_comp, Category.assoc, F.naturality b,
    ← Category.assoc, F.coherent X]
  simp only [E.map_comp, Category.assoc]

section Rational

variable [Linear ℚ C] (D : Duality C)

local instance symmetricRoofsLocalInstance1 : (categoricalDuality D).functor.Additive := D.additive

/-- Averaging retains a pairing which was already symmetric after applying F. -/
theorem map_symmetrize (F : C ⥤ B) [F.Additive] {X : C} (b : X ⟶ D.obj X)
    (hb : F.map ((D.eta X).hom ≫ D.map b) = F.map b) :
    F.map ((categoricalDuality D).symmetrize b) = F.map b := by
  have hadd : F.map (b + ((D.eta X).hom ≫ D.map b)) = F.map (b + b) := by
    simp only [Functor.map_add]
    rw [hb]
  have h := map_smul_eq F hadd (1 / 2 : ℚ)
  have hs : (1 / 2 : ℚ) • (b + b) = b := by
    rw [← two_smul ℚ, smul_smul]
    norm_num
  change F.map ((1 / 2 : ℚ) • (b + ((D.eta X).hom ≫ D.map b))) = F.map b
  simpa only [hs] using h

end Rational

/-- A symmetric localized pairing has an actual symmetric representative after
pulling back along a denominator. The representative need not be nonsingular. -/
theorem symmetric_roof [Linear ℚ C]
    (F : DualityFunctor D E) [F.functor.Additive]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (X : C)
    (a : F.functor.obj X ⟶ E.obj (F.functor.obj X))
    (ha : a = (E.eta (F.functor.obj X)).hom ≫ E.map a) :
    ∃ (Y : C) (s : Y ⟶ X) (b : Y ⟶ D.obj Y), W s ∧
      b = (D.eta Y).hom ≫ D.map b ∧
      F.functor.map b ≫ (F.compare Y).hom =
        F.functor.map s ≫ a ≫ E.map (F.functor.map s) := by
  letI : (categoricalDuality D).functor.Additive := D.additive
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F.functor W
    (a ≫ (F.compare X).inv)
  have ht : F.functor.map φ.f = F.functor.map φ.s ≫ a ≫ (F.compare X).inv := by
    rw [hφ]
    exact (φ.map_s_comp_map F.functor (Localization.inverts F.functor W)).symm
  let b : φ.X' ⟶ D.obj φ.X' := φ.f ≫ D.map φ.s
  have hb : F.functor.map b ≫ (F.compare φ.X').hom =
      F.functor.map φ.s ≫ a ≫ E.map (F.functor.map φ.s) := by
    dsimp only [b]
    rw [F.functor.map_comp, Category.assoc, F.naturality φ.s, ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have htrans : F.functor.map ((D.eta φ.X').hom ≫ D.map b) = F.functor.map b := by
    apply (cancel_mono (F.compare φ.X').hom).mp
    rw [map_transpose, hb]
    exact (symmetric_pullback E a ha (F.functor.map φ.s)).symm
  refine ⟨φ.X', φ.s, (categoricalDuality D).symmetrize b, φ.hs, ?_, ?_⟩
  · exact (categoricalDuality D).symmetrize_symmetric b
  · rw [map_symmetrize D F.functor b htrans]
    exact hb

/-- Nonsingularity is retained in the localization, even when the lifted
actual symmetric pairing is singular in the source. -/
theorem symmetric_roof_nonsingular [Linear ℚ C]
    (F : DualityFunctor D E) [F.functor.Additive]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (X : C)
    (a : F.functor.obj X ⟶ E.obj (F.functor.obj X)) [IsIso a]
    (ha : a = (E.eta (F.functor.obj X)).hom ≫ E.map a) :
    ∃ (Y : C) (s : Y ⟶ X) (b : Y ⟶ D.obj Y), W s ∧
      b = (D.eta Y).hom ≫ D.map b ∧ IsIso (F.functor.map b) ∧
      F.functor.map b ≫ (F.compare Y).hom =
        F.functor.map s ≫ a ≫ E.map (F.functor.map s) := by
  obtain ⟨Y, s, b, hs, hsym, hb⟩ := symmetric_roof F W X a ha
  haveI : IsIso (F.functor.map s) := Localization.inverts F.functor W s hs
  have heq : F.functor.map b =
      (F.functor.map s ≫ a ≫ E.map (F.functor.map s)) ≫ (F.compare Y).inv := by
    rw [← hb]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨Y, s, b, hs, hsym, ?_, hb⟩
  rw [heq]
  dsimp only [Duality.map]
  infer_instance

/-- An isotropic localized arrow becomes an actual isotropic arrow after
precomposing a further denominator. -/
theorem isotropic_roof (F : DualityFunctor D E) [F.functor.Additive]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (A : D.Form) (L : C)
    (i : F.functor.obj L ⟶ F.functor.obj A.obj)
    (hi : i ≫ (F.mapForm A).pairing.hom ≫ E.map i = 0) :
    ∃ (L' : C) (s : L' ⟶ L) (t : L' ⟶ A.obj), W s ∧
      t ≫ A.pairing.hom ≫ D.map t = 0 ∧
      F.functor.map t = F.functor.map s ≫ i := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F.functor W i
  have ht : F.functor.map φ.f = F.functor.map φ.s ≫ i := by
    rw [hφ]
    exact (φ.map_s_comp_map F.functor (Localization.inverts F.functor W)).symm
  let b : φ.X' ⟶ D.obj φ.X' := φ.f ≫ A.pairing.hom ≫ D.map φ.f
  have hb : F.functor.map b = 0 := by
    apply (cancel_mono (F.compare φ.X').hom).mp
    simp only [Functor.map_zero, zero_comp]
    dsimp only [b]
    rw [F.functor.map_comp, F.functor.map_comp, Category.assoc, Category.assoc,
      F.naturality φ.f, ht]
    change (F.functor.map φ.s ≫ i) ≫ F.functor.map A.pairing.hom ≫
      (F.compare A.obj).hom ≫ E.map (F.functor.map φ.s ≫ i) = 0
    rw [E.map_comp]
    have h : i ≫ F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom ≫ E.map i = 0 := by
      simpa only [DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc] using hi
    calc
      _ = F.functor.map φ.s ≫
          (i ≫ F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom ≫ E.map i) ≫
            E.map (F.functor.map φ.s) := by simp only [Category.assoc]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  obtain ⟨L', u, hu, hub⟩ :=
    (W.map_eq_iff_precomp F.functor b (0 : φ.X' ⟶ D.obj φ.X')).mp
      (hb.trans (F.functor.map_zero _ _).symm)
  refine ⟨L', u ≫ φ.s, u ≫ φ.f, W.comp_mem u φ.s hu φ.hs, ?_, ?_⟩
  · have hub0 : u ≫ b = 0 := by simpa only [comp_zero] using hub
    calc
      _ = (u ≫ b) ≫ D.map u := by simp only [b, D.map_comp, Category.assoc]
      _ = 0 := by rw [hub0, zero_comp]
  · rw [F.functor.map_comp, F.functor.map_comp, ht, Category.assoc]

end Submission.Obl.hs304_open_support_witt_exactness
