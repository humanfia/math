-- Adapted from LOT tree g-oai-304-v45 (this tree), obligation o183
-- `hs304_verdier_sphere_line`, branch x0662, commit 037b84b, files
-- Submission/Obl/hs304_verdier_sphere_line/{FormReflection,LineSymmetry}.lean
-- (session x0662), renamed into this obligation's namespace.
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Symmetry of pairings on a line

Purely categorical part of the sphere pairing symmetry: on an object whose
endomorphisms are real scalars, every pairing is a multiple of a symmetric one
and hence symmetric; a duality-preserving functor carries transposes to
transposes, and reflects symmetry when it is injective on the pairing Hom.
-/

namespace Submission.Obl.hs304_local_sphere_pairing_symmetry

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- Change the object of a form along an actual isomorphism. -/
def formOnIsomorphicObject (A : E.Form) {X : B} (a : X ≅ A.obj) : E.Form where
  obj := X
  pairing := a ≪≫ A.pairing ≪≫ (E.functor.mapIso a.op)
  symmetric := by
    change a.hom ≫ A.pairing.hom ≫ E.map a.hom =
      (E.eta X).hom ≫ E.map (a.hom ≫ A.pairing.hom ≫ E.map a.hom)
    conv_lhs => rw [A.symmetric]
    have hn := E.bidual.hom.naturality a.hom
    change a.hom ≫ (E.eta A.obj).hom = (E.eta X).hom ≫ E.map (E.map a.hom) at hn
    simp only [Duality.map_comp, Category.assoc]
    rw [← Category.assoc a.hom, hn]
    simp only [Category.assoc]

/-- A scalar endomorphism ring makes every pairing on a symmetric line symmetric. -/
theorem symmetric_of_scalar_endomorphisms [Linear ℝ C]
    (hD : ∀ (X Y : C) (r : ℝ) (f : X ⟶ Y), D.map (r • f) = r • D.map f)
    (A : D.Form) (hA : ∀ f : A.obj ⟶ A.obj, ∃ r : ℝ, f = r • 𝟙 A.obj)
    (b : A.obj ⟶ D.obj A.obj) : b = (D.eta A.obj).hom ≫ D.map b := by
  obtain ⟨r, hr⟩ := hA (b ≫ A.pairing.inv)
  have hb : b = r • A.pairing.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Linear.smul_comp, Category.id_comp] using
      congrArg (fun f => f ≫ A.pairing.hom) hr
  rw [hb, hD, Linear.comp_smul, ← A.symmetric]

/-- Biduality coherence says the comparison carries transpose to transpose. -/
theorem functorPairing_transpose (F : DualityFunctor D E) {X : C}
    (b : X ⟶ D.obj X) :
    F.functor.map ((D.eta X).hom ≫ D.map b) ≫ (F.compare X).hom =
      (E.eta (F.functor.obj X)).hom ≫ E.map (F.functor.map b ≫ (F.compare X).hom) := by
  calc
    _ = F.functor.map (D.eta X).hom ≫ F.functor.map (D.map b) ≫
        (F.compare X).hom := by simp only [Functor.map_comp, Category.assoc]
    _ = F.functor.map (D.eta X).hom ≫ (F.compare (D.obj X)).hom ≫
        E.map (F.functor.map b) := by
      simpa only [Category.assoc] using congrArg
        (fun f => F.functor.map (D.eta X).hom ≫ f) (F.naturality b)
    _ = (E.eta (F.functor.obj X)).hom ≫ E.map (F.compare X).hom ≫
        E.map (F.functor.map b) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ E.map (F.functor.map b)) (F.coherent X)
    _ = _ := by simp only [Duality.map_comp]

/-- Faithfulness on just the pairing Hom suffices to reflect symmetry. -/
theorem symmetric_of_symmetric_image (F : DualityFunctor D E) {X : C}
    (hF : Function.Injective (F.functor.map : (X ⟶ D.obj X) → _))
    (b : X ⟶ D.obj X)
    (h : F.functor.map b ≫ (F.compare X).hom =
      (E.eta (F.functor.obj X)).hom ≫ E.map (F.functor.map b ≫ (F.compare X).hom)) :
    b = (D.eta X).hom ≫ D.map b := by
  apply hF
  apply (cancel_mono (F.compare X).hom).mp
  rw [functorPairing_transpose]
  exact h

omit [HasShift C ℤ] [HasShift B ℤ] in
/-- A linear functor detects maps between line objects as soon as their image is nonzero. -/
theorem map_injective_on_line [Linear ℝ C] [Linear ℝ B]
    (F : C ⥤ B)
    (hF : ∀ (X Y : C) (r : ℝ) (f : X ⟶ Y), F.map (r • f) = r • F.map f)
    {X Y : C} (a : X ≅ Y)
    (hX : ∀ f : X ⟶ X, ∃ r : ℝ, f = r • 𝟙 X)
    (hn : 𝟙 (F.obj X) ≠ 0) :
    Function.Injective (F.map : (X ⟶ Y) → _) := by
  have ha : F.map a.hom ≠ 0 := by
    intro h
    apply hn
    calc
      𝟙 (F.obj X) = F.map a.hom ≫ F.map a.inv := by
        rw [← F.map_comp, a.hom_inv_id, F.map_id]
      _ = 0 := by simp only [h, Limits.zero_comp]
  intro f g hfg
  obtain ⟨r, hr⟩ := hX (f ≫ a.inv)
  obtain ⟨s, hs⟩ := hX (g ≫ a.inv)
  have hf : f = r • a.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Linear.smul_comp, Category.id_comp] using congrArg (fun k => k ≫ a.hom) hr
  have hg : g = s • a.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Linear.smul_comp, Category.id_comp] using congrArg (fun k => k ≫ a.hom) hs
  rw [hf, hg, hF, hF] at hfg
  have hrs : r = s := smul_left_injective ℝ ha hfg
  rw [hf, hg, hrs]

/-- A self-dual line is symmetric if one nonzero image has a symmetric line form. -/
theorem symmetric_of_line_image [Linear ℝ C] [Linear ℝ B]
    (F : DualityFunctor D E)
    (hF : ∀ (X Y : C) (r : ℝ) (f : X ⟶ Y), F.functor.map (r • f) = r • F.functor.map f)
    (hE : ∀ (X Y : B) (r : ℝ) (f : X ⟶ Y), E.map (r • f) = r • E.map f)
    (X : C) (a : X ≅ D.obj X)
    (hX : ∀ f : X ⟶ X, ∃ r : ℝ, f = r • 𝟙 X)
    (hFX : ∀ f : F.functor.obj X ⟶ F.functor.obj X, ∃ r : ℝ, f = r • 𝟙 (F.functor.obj X))
    (hn : 𝟙 (F.functor.obj X) ≠ 0)
    (A : E.Form) (c : F.functor.obj X ≅ A.obj) :
    a.hom = (D.eta X).hom ≫ D.map a.hom := by
  apply symmetric_of_symmetric_image F (map_injective_on_line F.functor hF a hX hn)
  exact symmetric_of_scalar_endomorphisms hE (formOnIsomorphicObject A c) hFX
    (F.functor.map a.hom ≫ (F.compare X).hom)

end

end Submission.Obl.hs304_local_sphere_pairing_symmetry
