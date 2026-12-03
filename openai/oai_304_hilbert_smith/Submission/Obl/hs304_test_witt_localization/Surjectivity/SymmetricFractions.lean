-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/SymmetricFractions.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304SheafWitt.Forms
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
A symmetric form in a right-fraction localization is represented by an actual
symmetric, possibly singular pairing upstairs. First clear the pairing's
fraction, then clear its symmetry equation. This uses no linear structure on
the target and no choice of triangulated cone or translated duality.
-/

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasShift C ℤ]
  {D : Duality A} {E : Duality C}

/-- Pulling a symmetric pairing back along any morphism preserves symmetry. -/
theorem symmetric_pairing_pullback {X Y : A} (p : Y ⟶ D.obj Y)
    (hp : p = (D.eta Y).hom ≫ D.map p) (f : X ⟶ Y) :
    f ≫ p ≫ D.map f = (D.eta X).hom ≫ D.map (f ≫ p ≫ D.map f) := by
  have hη := D.bidual.hom.naturality f
  change f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) at hη
  calc
    _ = f ≫ ((D.eta Y).hom ≫ D.map p) ≫ D.map f := by rw [← hp]
    _ = ((D.eta X).hom ≫ D.map (D.map f)) ≫ D.map p ≫ D.map f := by
      simpa only [Category.assoc] using
        congrArg (fun z => z ≫ D.map p ≫ D.map f) hη
    _ = _ := by simp only [D.map_comp, Category.assoc]

/-- The specified comparison transports transposition, including for singular pairings. -/
theorem map_pairing_transpose (F : DualityFunctor D E) {X : A}
    (p : X ⟶ D.obj X) :
    F.functor.map ((D.eta X).hom ≫ D.map p) ≫ (F.compare X).hom =
      (E.eta (F.functor.obj X)).hom ≫
        E.map (F.functor.map p ≫ (F.compare X).hom) := by
  rw [Functor.map_comp, Category.assoc, F.naturality p,
    ← Category.assoc, F.coherent X, E.map_comp]
  simp only [Category.assoc]

/-- An actual symmetric pairing representing a target form after localization.
Its image is nonsingular and isometric to the given form. -/
theorem exists_symmetric_pairing (F : DualityFunctor D E)
    (W : MorphismProperty A) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (B : E.Form) :
    ∃ (X : A) (p : X ⟶ D.obj X),
      p = (D.eta X).hom ≫ D.map p ∧
      ∃ e : F.functor.obj X ≅ B.obj,
        F.functor.map p ≫ (F.compare X).hom =
          e.hom ≫ B.pairing.hom ≫ E.map e.hom := by
  haveI := Localization.essSurj F.functor W
  obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F.functor B.obj
  let b := e.hom ≫ B.pairing.hom ≫ E.map e.hom
  have hb : b = (E.eta (F.functor.obj Y)).hom ≫ E.map b :=
    symmetric_pairing_pullback B.pairing.hom B.symmetric e.hom
  obtain ⟨r, hr⟩ := Localization.exists_rightFraction F.functor W
    (b ≫ (F.compare Y).inv)
  haveI : IsIso (F.functor.map r.s) := Localization.inverts F.functor W r.s r.hs
  have hf : F.functor.map r.f =
      F.functor.map r.s ≫ b ≫ (F.compare Y).inv := by
    rw [hr]
    simp only [MorphismProperty.RightFraction.map, IsIso.hom_inv_id_assoc]
  let p₀ := r.f ≫ D.map r.s
  have hp₀ : F.functor.map p₀ ≫ (F.compare r.X').hom =
      F.functor.map r.s ≫ b ≫ E.map (F.functor.map r.s) := by
    dsimp only [p₀]
    rw [Functor.map_comp, Category.assoc, F.naturality r.s, hf]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
  have hsym : F.functor.map p₀ =
      F.functor.map ((D.eta r.X').hom ≫ D.map p₀) := by
    apply (cancel_mono (F.compare r.X').hom).1
    rw [map_pairing_transpose, hp₀]
    exact symmetric_pairing_pullback b hb (F.functor.map r.s)
  obtain ⟨X, t, ht, hclear⟩ :=
    (MorphismProperty.map_eq_iff_precomp F.functor W _ _).mp hsym
  haveI : IsIso (F.functor.map t) := Localization.inverts F.functor W t ht
  let p := t ≫ p₀ ≫ D.map t
  refine ⟨X, p, ?_,
    (asIso (F.functor.map t)) ≪≫ (asIso (F.functor.map r.s)) ≪≫ e, ?_⟩
  · change t ≫ p₀ ≫ D.map t =
      (D.eta X).hom ≫ D.map (t ≫ p₀ ≫ D.map t)
    have hη := D.bidual.hom.naturality t
    change t ≫ (D.eta r.X').hom = (D.eta X).hom ≫ D.map (D.map t) at hη
    calc
      _ = (t ≫ (D.eta r.X').hom ≫ D.map p₀) ≫ D.map t := by
        simpa only [Category.assoc] using congrArg (fun z => z ≫ D.map t) hclear
      _ = ((D.eta X).hom ≫ D.map (D.map t)) ≫ D.map p₀ ≫ D.map t := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ D.map p₀ ≫ D.map t) hη
      _ = _ := by simp only [D.map_comp, Category.assoc]
  · change F.functor.map (t ≫ p₀ ≫ D.map t) ≫ (F.compare X).hom =
      (F.functor.map t ≫ F.functor.map r.s ≫ e.hom) ≫ B.pairing.hom ≫
        E.map (F.functor.map t ≫ F.functor.map r.s ≫ e.hom)
    calc
      _ = F.functor.map t ≫ (F.functor.map p₀ ≫ (F.compare r.X').hom) ≫
          E.map (F.functor.map t) := by
        simp only [Functor.map_comp, Category.assoc, F.naturality t]
      _ = F.functor.map t ≫
          (F.functor.map r.s ≫ b ≫ E.map (F.functor.map r.s)) ≫
          E.map (F.functor.map t) := by rw [hp₀]
      _ = _ := by
        change F.functor.map t ≫
          (F.functor.map r.s ≫ (e.hom ≫ B.pairing.hom ≫ E.map e.hom) ≫
            E.map (F.functor.map r.s)) ≫ E.map (F.functor.map t) = _
        simp only [E.map_comp, Category.assoc]


/-- A pairing identified with a target form by an actual isomorphism has
nonsingular image. -/
theorem mapped_pairing_isIso (F : DualityFunctor D E) {X : A}
    (p : X ⟶ D.obj X) (B : E.Form) (e : F.functor.obj X ≅ B.obj)
    (hp : F.functor.map p ≫ (F.compare X).hom =
      e.hom ≫ B.pairing.hom ≫ E.map e.hom) : IsIso (F.functor.map p) := by
  let b : F.functor.obj X ≅ E.obj (F.functor.obj X) :=
    e ≪≫ B.pairing ≪≫ E.functor.mapIso e.op
  have heq : F.functor.map p = b.hom ≫ (F.compare X).inv := by
    rw [← cancel_mono (F.compare X).hom]
    simpa only [b, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Duality.map, Category.assoc,
      Iso.inv_hom_id, Category.comp_id] using hp
  rw [heq]
  infer_instance

end Submission.Obl.hs304_test_witt_localization.Surjectivity
