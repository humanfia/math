import Submission.Lib.HS304CategoricalForms.SpectralMeasure
import Submission.Lib.HS304CategoricalForms.DualityFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance.SpectralTransport

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive]

/-- An isometry intertwines its pairings with the contravariant inverse. -/
theorem pairing_intertwine {A B : D.Form} (c : A.Isometry B) :
    c.iso.hom ≫ B.pairing.hom = A.pairing.hom ≫ D.map c.iso.inv := by
  rw [← c.preserves]
  simp only [Category.assoc, ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]

/-- Transport by an actual isometry preserves self-adjointness. -/
theorem selfAdjoint_conjugate {A B : D.Form} (c : A.Isometry B) (e : End A.obj)
    (he : A.SelfAdjoint e) : B.SelfAdjoint (c.iso.inv ≫ e ≫ c.iso.hom) := by
  have hc := pairing_intertwine c
  have hci : c.iso.inv ≫ A.pairing.hom = B.pairing.hom ≫ D.map c.iso.hom := by
    simpa only [Duality.Form.Isometry.symm, Iso.symm_hom, Iso.symm_inv] using
      pairing_intertwine (Duality.Form.Isometry.symm _ _ c)
  have he' : e ≫ A.pairing.hom = A.pairing.hom ≫ D.map e := he
  change (c.iso.inv ≫ e ≫ c.iso.hom) ≫ B.pairing.hom =
    B.pairing.hom ≫ D.map (c.iso.inv ≫ e ≫ c.iso.hom)
  simp only [Category.assoc, D.map_comp]
  rw [hc, reassoc_of% he', reassoc_of% hci]

/-- Transport the entire actual Boolean family across one pairing isometry. -/
def transport {A B : D.Form} (c : A.Isometry B) {Γ : Type*}
    (P : SpectralProjectors A Γ) : SpectralProjectors B Γ where
  projector E := c.iso.inv ≫ P.projector E ≫ c.iso.hom
  idempotent E := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (P.projector E), P.idempotent]
  selfAdjoint E := selfAdjoint_conjugate c (P.projector E) (P.selfAdjoint E)
  empty := by rw [P.empty]; simp
  univ := by rw [P.univ]; simp
  union E E' h := by rw [P.union E E' h]; simp only [Preadditive.comp_add, Preadditive.add_comp]
  orthogonal E E' h := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (P.projector E),
      P.orthogonal E E' h, comp_zero, zero_comp]

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasBinaryBiproducts B]
  {D' : Duality B} [D'.functor.Additive]

/-- Apply an additive duality functor to every member of the given family. -/
def mapProjectors (F : DualityFunctor D D') [F.functor.Additive]
    (A : D.Form) {Γ : Type*} (P : SpectralProjectors A Γ) :
    SpectralProjectors (F.mapForm A) Γ where
  projector E := F.functor.map (P.projector E)
  idempotent E := F.map_idempotent _ (P.idempotent E)
  selfAdjoint E := F.map_selfAdjoint _ _ (P.selfAdjoint E)
  empty := by rw [P.empty, F.functor.map_zero]
  univ := by rw [P.univ, F.functor.map_id]; rfl
  union E E' h := by rw [P.union E E' h, F.functor.map_add]
  orthogonal E E' h := by rw [← F.functor.map_comp, P.orthogonal E E' h, F.functor.map_zero]

end
end Submission.Obl.hs304_compact_character_class_covariance.SpectralTransport
