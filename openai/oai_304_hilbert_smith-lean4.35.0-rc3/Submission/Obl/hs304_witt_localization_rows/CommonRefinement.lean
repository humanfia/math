-- Adapted from this LOT tree, o194, session x0832, commit 745784e4,
-- Submission/Obl/hs304_geometric_pole_rows/SymmetricRoofs.lean,
-- exists_symmetric_refinement. That file contained no earlier source credit.
import Submission.Lib.HS304SheafWitt.Forms
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe v₁ v₂ u₁ u₂

variable {K : Type u₁} [Category.{v₁} K] [Preadditive K] [HasShift K ℤ]
  {Q : Type u₂} [Category.{v₂} Q] [Preadditive Q] [HasShift Q ℤ]
  {D : Duality K} {E : Duality Q}

/-- Two presentations of one quotient form have a common strict congruence
refinement. The arrows need only be inverted by the actual localization;
no saturation premise on the chosen denominator class is required. -/
theorem common_pairing_refinement (F : DualityFunctor D E)
    (W : MorphismProperty K) [F.functor.IsLocalization W]
    [W.HasRightCalculusOfFractions] (A : E.Form)
    {V V' : K} (s : V ⟶ D.obj V) (s' : V' ⟶ D.obj V')
    (e : F.functor.obj V ≅ A.obj) (e' : F.functor.obj V' ≅ A.obj)
    (hs : F.functor.map s ≫ (F.compare V).hom =
      e.hom ≫ A.pairing.hom ≫ E.map e.hom)
    (hs' : F.functor.map s' ≫ (F.compare V').hom =
      e'.hom ≫ A.pairing.hom ≫ E.map e'.hom) :
    ∃ (T : K) (r : T ⟶ V) (r' : T ⟶ V'),
      IsIso (F.functor.map r) ∧ IsIso (F.functor.map r') ∧
      r ≫ s ≫ D.map r = r' ≫ s' ≫ D.map r' ∧
      F.functor.map r ≫ e.hom = F.functor.map r' ≫ e'.hom := by
  let q := e ≪≫ e'.symm
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F.functor W q.hom
  letI : IsIso (F.functor.map φ.s) := Localization.inverts F.functor W φ.s φ.hs
  have hnum : F.functor.map φ.s ≫ q.hom = F.functor.map φ.f := by
    rw [hφ]
    exact φ.map_s_comp_map F.functor (Localization.inverts F.functor W)
  letI : IsIso (F.functor.map φ.f) := by
    rw [← hnum]
    infer_instance
  have hc : F.functor.map φ.s ≫ e.hom = F.functor.map φ.f ≫ e'.hom := by
    rw [← hnum]
    simp [q, Category.assoc]
  let ul := φ.s ≫ s ≫ D.map φ.s
  let ur := φ.f ≫ s' ≫ D.map φ.f
  have hu : F.functor.map ul = F.functor.map ur := by
    apply (cancel_mono (F.compare φ.X').hom).mp
    change F.functor.map (φ.s ≫ s ≫ D.map φ.s) ≫ (F.compare φ.X').hom =
      F.functor.map (φ.f ≫ s' ≫ D.map φ.f) ≫ (F.compare φ.X').hom
    simp only [Functor.map_comp, Category.assoc, F.naturality]
    rw [reassoc_of% hs, reassoc_of% hs']
    calc
      _ = (F.functor.map φ.s ≫ e.hom) ≫ A.pairing.hom ≫
          E.map (F.functor.map φ.s ≫ e.hom) := by
        simp only [Duality.map_comp, Category.assoc]
      _ = (F.functor.map φ.f ≫ e'.hom) ≫ A.pairing.hom ≫
          E.map (F.functor.map φ.f ≫ e'.hom) := by rw [hc]
      _ = _ := by simp only [Duality.map_comp, Category.assoc]
  obtain ⟨T, t, ht, heq⟩ := (MorphismProperty.map_eq_iff_precomp F.functor W ul ur).1 hu
  letI : IsIso (F.functor.map t) := Localization.inverts F.functor W t ht
  refine ⟨T, t ≫ φ.s, t ≫ φ.f, ?_, ?_, ?_, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp]
    infer_instance
  · calc
      _ = (t ≫ ul) ≫ D.map t := by simp only [ul, Duality.map_comp, Category.assoc]
      _ = (t ≫ ur) ≫ D.map t := congrArg (· ≫ D.map t) heq
      _ = _ := by simp only [ur, Duality.map_comp, Category.assoc]
  · simpa only [Functor.map_comp, Category.assoc] using
      congrArg (fun z => F.functor.map t ≫ z) hc

end Submission.Obl.hs304_witt_localization_rows
