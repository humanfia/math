import Submission.Obl.hs304_compact_character_class_covariance.FunctorRoofs
import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory

noncomputable section

variable {R : Type*} [Ring R]
  {C D : Type*} [Category* C] [Category* D]

/-- Transport a representative and its vector through arbitrary source
and target isomorphisms. -/
theorem mapped_class_transport (H : C ⥤ ModuleCat R)
    {P P' A A' : C} (eP : P' ≅ P) (eA : A ≅ A') (g : P ⟶ A) (w : H.obj P) :
    H.map eA.inv ((H.map (eP.hom ≫ g ≫ eA.hom)) (H.map eP.inv w)) = H.map g w := by
  have h : H.map eP.inv ≫ H.map (eP.hom ≫ g ≫ eA.hom) ≫ H.map eA.inv = H.map g := by
    rw [← H.map_comp, ← H.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg (fun f => f w) h

/-- Naturality carries the inverse-comparison source vector to the same
image under the comparison at the target. -/
theorem natIso_map_on_inverse_vector {F G : C ⥤ ModuleCat R} (e : F ≅ G)
    {A B : C} (f : A ⟶ B) (w : G.obj A) :
    (e.app B).hom (F.map f ((e.app A).inv w)) = G.map f w := by
  have h : (e.app A).inv ≫ F.map f ≫ (e.app B).hom = G.map f := by
    change e.inv.app A ≫ F.map f ≫ e.hom.app B = G.map f
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  exact congrArg (fun f => f w) h

/-- A lifted local map gives a lifted global vector under any natural
comparison to the global vector functor. -/
theorem natIso_lifted_vector (K : C ⥤ D) (H : D ⥤ ModuleCat R)
    (F : C ⥤ ModuleCat R) (e : K ⋙ H ≅ F)
    {M A : C} {P : D} (t : M ⟶ A) (w : P ⟶ K.obj M) (g : P ⟶ K.obj A)
    (hg : w ≫ K.map t = g) (v : H.obj P) :
    F.map t ((e.app M).hom (H.map w v)) = (e.app A).hom (H.map g v) := by
  have h : H.map w ≫ e.hom.app M ≫ F.map t = H.map g ≫ e.hom.app A := by
    rw [← e.hom.naturality]
    change H.map w ≫ H.map (K.map t) ≫ e.hom.app A = H.map g ≫ e.hom.app A
    rw [← H.map_comp_assoc, hg]
  exact congrArg (fun f => f v) h

end
end Submission.Obl.hs304_compact_character_class_covariance
