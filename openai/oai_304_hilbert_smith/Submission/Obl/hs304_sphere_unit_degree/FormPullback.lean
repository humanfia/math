-- Reused from this LOT tree, o176, session x0641, commit f7086f16;
-- original source credits are retained below.
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Pulling a symmetric pairing back along a morphism

For a form `A` and a morphism `g : Y ⟶ A.obj`, `pullback A g = g ≫ A.pairing ≫ D g` is the
pairing of `A` restricted to `Y`. These lemmas record how it behaves under composition,
isometries and duality-preserving functors; they are the bookkeeping behind comparing two
forms through roofs.
-/

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe v u v₂ u₂ v₃ u₃

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]

namespace FormPullback

variable {D : Duality C}

/-- The pairing of a form pulled back along a morphism into its object. -/
def pb (A : D.Form) {Y : C} (g : Y ⟶ A.obj) : Y ⟶ D.obj Y :=
  g ≫ A.pairing.hom ≫ D.map g

theorem pb_comp (A : D.Form) {Y Z : C} (g : Y ⟶ Z) (h : Z ⟶ A.obj) :
    pb A (g ≫ h) = g ≫ pb A h ≫ D.map g := by
  simp only [pb, Duality.map_comp, Category.assoc]

theorem pb_isometry {A A' : D.Form} (e : A.Isometry A') :
    pb A' e.iso.hom = A.pairing.hom :=
  e.preserves

theorem pb_id (A : D.Form) : pb A (𝟙 A.obj) = A.pairing.hom := by
  simp only [pb, Duality.map_id, Category.id_comp, Category.comp_id]

variable {E : Duality B}

/-- A duality-preserving functor carries pulled-back pairings to pulled-back pairings. -/
theorem map_pb (G : DualityFunctor D E) (A : D.Form) {Y : C} (g : Y ⟶ A.obj) :
    G.functor.map (pb A g) ≫ (G.compare Y).hom = pb (G.mapForm A) (G.functor.map g) := by
  have hn := G.naturality g
  simp only [pb, DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [hn]

/-- Two compatible duality-preserving functors give conjugate pulled-back pairings. -/
theorem pb_compatible {G G' : DualityFunctor D E} (ε : G.CompatibleIso G') (A : D.Form)
    {Y : C} (g : Y ⟶ A.obj) :
    pb (G'.mapForm A) (G'.functor.map g) =
      (ε.iso.app Y).inv ≫ pb (G.mapForm A) (G.functor.map g) ≫ E.map (ε.iso.app Y).inv := by
  have hg : G'.functor.map g = (ε.iso.app Y).inv ≫ G.functor.map g ≫ (ε.iso.app A.obj).hom :=
    (NatIso.naturality_1 ε.iso g).symm
  have hφ : G'.functor.map A.pairing.hom =
      (ε.iso.app A.obj).inv ≫ G.functor.map A.pairing.hom ≫ (ε.iso.app (D.obj A.obj)).hom :=
    (NatIso.naturality_1 ε.iso A.pairing.hom).symm
  have hc := ε.coherent A.obj
  simp only [pb, DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom]
  rw [hg, hφ]
  simp only [Duality.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hc]

/-- Pulled-back pairings determine the forms: a cancellation through an isomorphism. -/
theorem pb_conj_iso (A : D.Form) {Y : C} (s : Y ≅ A.obj) :
    s.inv ≫ pb A s.hom ≫ D.map s.inv = A.pairing.hom := by
  simp only [pb, Category.assoc, ← Duality.map_comp, Iso.inv_hom_id, Duality.map_id,
    Category.comp_id, Iso.inv_hom_id_assoc]

/-- A roof of isomorphisms with equal pulled-back pairings is an isometry. -/
def isometryOfPb (A A' : D.Form) {Y : C} (s : Y ≅ A.obj) (t : Y ≅ A'.obj)
    (h : pb A' t.hom = pb A s.hom) : A.Isometry A' where
  iso := s.symm ≪≫ t
  preserves := by
    simp only [pb] at h
    simp only [Iso.trans_hom, Iso.symm_hom, Duality.map_comp, Category.assoc]
    rw [reassoc_of% h, Iso.inv_hom_id_assoc, ← Duality.map_comp, Iso.inv_hom_id, Duality.map_id,
      Category.comp_id]

/-- Equal pulled-back pairings after a duality-preserving functor come from equal images. -/
theorem map_pb_eq_of (G : DualityFunctor D E) (A A' : D.Form) {Y : C} (s : Y ⟶ A.obj)
    (t : Y ⟶ A'.obj)
    (h : pb (G.mapForm A') (G.functor.map t) = pb (G.mapForm A) (G.functor.map s)) :
    G.functor.map (pb A' t) = G.functor.map (pb A s) := by
  rw [← cancel_mono (G.compare Y).hom, map_pb, map_pb, h]

theorem pb_map_eq_of (G : DualityFunctor D E) (A A' : D.Form) {Y : C} (s : Y ⟶ A.obj)
    (t : Y ⟶ A'.obj) (h : G.functor.map (pb A' t) = G.functor.map (pb A s)) :
    pb (G.mapForm A') (G.functor.map t) = pb (G.mapForm A) (G.functor.map s) := by
  rw [← map_pb, ← map_pb, h]

theorem map_pb_eq_inv (G : DualityFunctor D E) (A : D.Form) {Y : C} (g : Y ⟶ A.obj) :
    G.functor.map (pb A g) = pb (G.mapForm A) (G.functor.map g) ≫ (G.compare Y).inv := by
  rw [← map_pb, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A roof leg composed with an isometry pulls back to the same pairing. -/
theorem pb_map_isometry (G : DualityFunctor D E) {A A' : D.Form} (a : A.Isometry A')
    {Y : B} (s : Y ⟶ G.functor.obj A.obj) (t : Y ⟶ G.functor.obj A'.obj)
    (h : t = s ≫ G.functor.map a.iso.hom) :
    pb (G.mapForm A') t = pb (G.mapForm A) s := by
  subst h
  have hn := G.naturality a.iso.hom
  have hp := a.preserves
  simp only [pb, DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom, Duality.map_comp,
    Category.assoc]
  rw [← reassoc_of% hn]
  simp only [← Functor.map_comp_assoc]
  rw [hp]

variable {B₃ : Type u₃} [Category.{v₃} B₃] [Preadditive B₃] [HasShift B₃ ℤ] {H : Duality B₃}

/-- Equal pulled-back pairings after the second of two functors give equal images under the
composite. -/
theorem comp_map_pb_eq (G₁ : DualityFunctor D E) (G₂ : DualityFunctor E H) (A A' : D.Form)
    {Y : C} (s : Y ⟶ A.obj) (t : Y ⟶ A'.obj)
    (h : G₂.functor.map (pb (G₁.mapForm A') (G₁.functor.map t)) =
      G₂.functor.map (pb (G₁.mapForm A) (G₁.functor.map s))) :
    G₂.functor.map (G₁.functor.map (pb A' t)) = G₂.functor.map (G₁.functor.map (pb A s)) := by
  rw [map_pb_eq_inv G₁, map_pb_eq_inv G₁, Functor.map_comp, Functor.map_comp, h]

/-- Transport of equal pulled-back pairings along a compatible isomorphism. -/
theorem pb_eq_of_compatible {G G' : DualityFunctor D E} (ε : G.CompatibleIso G') (A A' : D.Form)
    {Y : C} (s : Y ⟶ A.obj) (t : Y ⟶ A'.obj)
    (h : pb (G.mapForm A') (G.functor.map t) = pb (G.mapForm A) (G.functor.map s)) :
    pb (G'.mapForm A') (G'.functor.map t) = pb (G'.mapForm A) (G'.functor.map s) := by
  rw [pb_compatible ε, pb_compatible ε, h]

end FormPullback

end Submission.Obl.hs304_sphere_unit_degree
