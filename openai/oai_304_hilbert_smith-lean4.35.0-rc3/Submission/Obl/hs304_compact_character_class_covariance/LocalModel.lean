import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Iso

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance.LocalModel

open CategoryTheory

noncomputable section

universe u₁ u₂ u₃ v₁ v₂ v₃
variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] {B : Type u₃} [Category.{v₃} B]

local instance localModelCompMapIso (F : C ⥤ D) (G : D ⥤ B)
    {O A : C} (m : O ⟶ A) [IsIso (F.map m)] : IsIso ((F ⋙ G).map m) := by
  change IsIso (G.map (F.map m))
  infer_instance

/-- A global model map defines the local operator wherever it is inverted. -/
def projector (F : C ⥤ D) {O A : C} (m : O ⟶ A) [IsIso (F.map m)] (p : End O) :
    End (F.obj A) :=
  inv (F.map m) ≫ F.map p ≫ F.map m

theorem intertwine (F : C ⥤ D) {O A : C} (m : O ⟶ A) [IsIso (F.map m)] (p : End O) :
    F.map m ≫ projector F m p = F.map p ≫ F.map m := by
  simp only [projector, IsIso.hom_inv_id_assoc]

theorem unique (F : C ⥤ D) {O A : C} (m : O ⟶ A) [IsIso (F.map m)] (p : End O)
    (a : End (F.obj A)) (ha : F.map m ≫ a = F.map p ≫ F.map m) :
    a = projector F m p := by
  apply (cancel_epi (F.map m)).mp
  rw [intertwine, ha]

theorem map_projector (F : C ⥤ D) (G : D ⥤ B) {O A : C}
    (m : O ⟶ A) [IsIso (F.map m)] (p : End O) :
    G.map (projector F m p) = projector (F ⋙ G) m p := by
  simp only [projector, Functor.map_comp, Functor.map_inv, Functor.comp_map]

theorem naturality (F H : C ⥤ D) (e : F ≅ H) {O A : C}
    (m : O ⟶ A) [IsIso (F.map m)] [IsIso (H.map m)] (p : End O) :
    projector F m p ≫ e.hom.app A = e.hom.app A ≫ projector H m p := by
  apply (cancel_epi (F.map m)).mp
  calc
    _ = F.map p ≫ (F.map m ≫ e.hom.app A) := by
      rw [← Category.assoc, intertwine, Category.assoc]
    _ = F.map p ≫ (e.hom.app O ≫ H.map m) := by rw [e.hom.naturality m]
    _ = e.hom.app O ≫ (H.map p ≫ H.map m) := by
      rw [← Category.assoc, e.hom.naturality p, Category.assoc]
    _ = e.hom.app O ≫ (H.map m ≫ projector H m p) := by rw [intertwine]
    _ = F.map m ≫ (e.hom.app A ≫ projector H m p) := by
      rw [← Category.assoc, ← e.hom.naturality m, Category.assoc]

theorem conjugate_naturality (F H : C ⥤ D) (e : F ≅ H) {O A : C}
    (m : O ⟶ A) [IsIso (F.map m)] [IsIso (H.map m)] (p : End O) :
    e.inv.app A ≫ projector F m p ≫ e.hom.app A = projector H m p := by
  rw [naturality F H e m p, Iso.inv_hom_id_app_assoc]

/-- A roof equation transfers through any natural factorization of a
functor through the source restriction. Its model expression is automatic. -/
theorem transfer_roof (F : C ⥤ D) (G : D ⥤ B) (H : C ⥤ B) (e : F ⋙ G ≅ H)
    {O A M : C} (m : O ⟶ A) [IsIso (F.map m)] [IsIso (H.map m)] (p : End O)
    (s t : M ⟶ A) (ht : F.map t = F.map s ≫ projector F m p) :
    H.map t = H.map s ≫ projector H m p := by
  have hG : (F ⋙ G).map t = (F ⋙ G).map s ≫ projector (F ⋙ G) m p := by
    simpa only [Functor.map_comp, map_projector, Functor.comp_map] using congrArg G.map ht
  calc
    H.map t = e.inv.app M ≫ (F ⋙ G).map t ≫ e.hom.app A := by
      rw [← e.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
    _ = e.inv.app M ≫ (F ⋙ G).map s ≫ projector (F ⋙ G) m p ≫ e.hom.app A := by
      rw [hG, Category.assoc]
    _ = e.inv.app M ≫ (F ⋙ G).map s ≫ e.hom.app A ≫ projector H m p := by
      rw [naturality (F ⋙ G) H e m p]
    _ = H.map s ≫ projector H m p := by
      rw [← e.inv.naturality_assoc, Iso.inv_hom_id_app_assoc]

/-- Changing the two total-object presentations preserves a global model
square. No map in this square has to be invertible. -/
theorem postcompose_model_map (G : C ⥤ D) {O A A₀ : C} {Q B B₀ : D}
    (a : O ⟶ A) (b : Q ⟶ B) (c : G.obj A ≅ B) (d : G.obj O ≅ Q)
    (e : A₀ ≅ A) (e' : B₀ ≅ B) (h : G.map a ≫ c.hom = d.hom ≫ b) :
    G.map (a ≫ e.inv) ≫ (G.mapIso e ≪≫ c ≪≫ e'.symm).hom =
      d.hom ≫ (b ≫ e'.inv) := by
  simp only [G.map_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_hom_id_map_assoc, ← Category.assoc, h, Category.assoc]

/-- An isomorphism of two locally invertible model diagrams intertwines
their conjugated operators. -/
theorem conjugate_intertwine {O A Q B : C} (m : O ⟶ A) (n : Q ⟶ B)
    [IsIso m] [IsIso n] (p : End O) (q : End Q) (u : A ≅ B) (c : O ≅ Q)
    (hm : m ≫ u.hom = c.hom ≫ n) (hp : p ≫ c.hom = c.hom ≫ q) :
    (inv m ≫ p ≫ m) ≫ u.hom = u.hom ≫ (inv n ≫ q ≫ n) := by
  apply (cancel_epi m).mp
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  calc
    p ≫ m ≫ u.hom = p ≫ c.hom ≫ n := by rw [hm]
    _ = c.hom ≫ q ≫ n := by rw [← Category.assoc, hp, Category.assoc]
    _ = m ≫ u.hom ≫ inv n ≫ q ≫ n := by
      rw [← Category.assoc m u.hom, hm]
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- Conjugating a natural comparison by one coefficient isomorphism
cancels that coefficient change from both object presentations. -/
theorem presentation_naturality (F G : C ⥤ D) (e : F ≅ G) {A B : C}
    (a : A ≅ B) {X Y : D} (x : X ≅ F.obj A) (y : Y ≅ G.obj A) :
    (x ≪≫ F.mapIso a) ≪≫ e.app B ≪≫ (y ≪≫ G.mapIso a).symm =
      x ≪≫ e.app A ≪≫ y.symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.app_hom, Category.assoc]
  rw [e.hom.naturality_assoc a.hom, Iso.hom_inv_id_map_assoc]

theorem map_iso_defect (F : C ⥤ D) {A B : C} (v₀ v : A ≅ B) {P : D}
    (x : P ≅ F.obj A) :
    (x ≪≫ F.mapIso v).hom =
      (x ≪≫ F.mapIso v₀).hom ≫ F.map (v₀.inv ≫ v.hom) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, F.map_comp, Category.assoc,
    Iso.hom_inv_id_map_assoc]

theorem postcompose_iso (F : C ⥤ D) {O A B : C} (m : O ⟶ A) [IsIso (F.map m)]
    (d : A ≅ B) (p : End O) :
    letI : IsIso (F.map (m ≫ d.hom)) := by rw [F.map_comp]; infer_instance
    projector F (m ≫ d.hom) p = F.map d.inv ≫ projector F m p ≫ F.map d.hom := by
  have hd : inv (F.map d.hom) = F.map d.inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← F.map_comp, d.hom_inv_id, F.map_id]
  simp only [projector, F.map_comp, IsIso.inv_comp, hd, Category.assoc]

/-- Naturality carries a roof with an endpoint comparison, even when that
endpoint has a separate global presentation. -/
theorem transfer_endpoint_roof (F G : C ⥤ D) (e : F ≅ G)
    {M A : C} {B : D} (s t : M ⟶ A) (u : G.obj A ⟶ B) (w : F.obj A ⟶ B)
    (a : End B) (he : e.hom.app A ≫ u = w)
    (ht : G.map t ≫ u = (G.map s ≫ u) ≫ a) :
    F.map t ≫ w = (F.map s ≫ w) ≫ a := by
  rw [← he]
  calc
    F.map t ≫ (e.hom.app A ≫ u) = e.hom.app M ≫ (G.map t ≫ u) := by
      rw [← Category.assoc, e.hom.naturality t, Category.assoc]
    _ = e.hom.app M ≫ ((G.map s ≫ u) ≫ a) := by rw [ht]
    _ = (F.map s ≫ (e.hom.app A ≫ u)) ≫ a := by
      simp only [Category.assoc]
      rw [← e.hom.naturality_assoc s]

end
end Submission.Obl.hs304_compact_character_class_covariance.LocalModel
