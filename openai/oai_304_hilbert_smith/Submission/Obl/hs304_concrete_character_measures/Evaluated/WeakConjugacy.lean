import Submission.Obl.hs304_concrete_character_measures.Evaluated.MappedWeakMeasure
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorTransfer
import Submission.Obl.hs304_compact_character_class_covariance.SpectralTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]

private def conjugateEnd {X : C} (u : X ≅ X) : End X →+* End X where
  toFun e := End.of (u.inv ≫ e ≫ u.hom)
  map_one' := by
    change u.inv ≫ 𝟙 X ≫ u.hom = 𝟙 X
    simp only [Category.id_comp, Iso.inv_hom_id]
  map_mul' e f := by
    change u.inv ≫ (f ≫ e) ≫ u.hom =
      (u.inv ≫ f ≫ u.hom) ≫ (u.inv ≫ e ≫ u.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  map_zero' := by
    change u.inv ≫ 0 ≫ u.hom = 0
    rw [zero_comp, comp_zero]
  map_add' e f := by
    change u.inv ≫ (e + f) ≫ u.hom =
      (u.inv ≫ e ≫ u.hom) + (u.inv ≫ f ≫ u.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]

variable {D : Duality C} {H : Duality B} [D.functor.Additive] [H.functor.Additive]
  [Linear ℚ B] [HasBinaryBiproducts B]
  {A : D.Form} {Z : H.Form} (F : ProjectorTransport A Z)
  {R : Type*} [Ring R]
  (φ : End A.obj →+* R) (hnφ : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)

/-- A source isomorphism needs to preserve the form only after transport.
Evaluated intertwining of the original idempotents then identifies the
corrected integral classes in the target. -/
theorem ProjectorTransport.weakClass_conjugate_of_image_isometry
    (u : A.obj ≅ A.obj) (v : Z.Isometry Z) (hv : v.iso.hom = F.map u.hom)
    (e f : End A.obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : φ (A.adjoint e) = φ e) (hsf : φ (A.adjoint f) = φ f)
    (h : φ (End.of (u.inv ≫ e ≫ u.hom)) = φ f) :
    F.weakClass φ hnφ e he hse = F.weakClass φ hnφ f hf hsf := by
  let η := conjugateEnd u
  let q := correctedProjector A e
  let r := correctedProjector A f
  have hq := correctedProjector_spec_of_nilpotent_ker A φ hnφ e he hse
  have hr := correctedProjector_spec_of_nilpotent_ker A φ hnφ f hf hsf
  have hvi : v.iso.inv = F.map u.inv := by
    apply (cancel_epi v.iso.hom).mp
    rw [Iso.hom_inv_id, hv, ← F.map_comp, Iso.hom_inv_id]
    exact F.map.map_one.symm
  have hmap : v.iso.inv ≫ F.map q ≫ v.iso.hom = F.map (η q) := by
    change v.iso.inv ≫ F.map q ≫ v.iso.hom = F.map (u.inv ≫ q ≫ u.hom)
    simp only [hvi, hv, F.map_comp]
  have hconjId : (v.iso.inv ≫ F.map q ≫ v.iso.hom) ≫
      (v.iso.inv ≫ F.map q ≫ v.iso.hom) = v.iso.inv ≫ F.map q ≫ v.iso.hom := by
    exact (show IsIdempotentElem (F.map q) from F.map_idempotent q hq.1).map
      (conjugateEnd v.iso)
  have hconjSA : Z.SelfAdjoint (v.iso.inv ≫ F.map q ≫ v.iso.hom) :=
    Submission.Obl.hs304_compact_character_class_covariance.SpectralTransport.selfAdjoint_conjugate
      v (F.map q) (F.selfAdjoint q hq.2.1)
  have hnil : IsNilpotent ((End.of (v.iso.inv ≫ F.map q ≫ v.iso.hom) : End Z.obj) - F.map r) := by
    have hn : IsNilpotent (η q - r) := by
      let := adjointStarRing A
      exact Algebra.orthogonalizedProjector_transfer_difference_isNilpotent
        φ hnφ φ hnφ η e f he hf hse hsf h
    rw [hmap, ← map_sub]
    exact hn.map F.map
  have hcomm : F.map q ≫ v.iso.hom =
      v.iso.hom ≫ (v.iso.inv ≫ F.map q ≫ v.iso.hom) := by
    simp only [Iso.hom_inv_id_assoc]
  calc
    _ = projectorClass H Z (F.map q) (F.map_idempotent q hq.1)
        (F.selfAdjoint q hq.2.1) := rfl
    _ = projectorClass H Z (v.iso.inv ≫ F.map q ≫ v.iso.hom) hconjId hconjSA :=
      projectorClass_conjugate H v _ _ _ _ _ _ hcomm
    _ = projectorClass H Z (F.map r) (F.map_idempotent r hr.1)
        (F.selfAdjoint r hr.2.1) :=
      projectorClass_eq_of_nilpotent_difference Z _ _ hconjId
        (F.map_idempotent r hr.1) hconjSA (F.selfAdjoint r hr.2.1) hnil
    _ = _ := rfl

/-- The corresponding fixed-form measure identity. -/
theorem ProjectorTransport.measure_conjugate_of_image_isometry
    {Γ Δ : Type*} (P : EvaluatedSpectralProjectors A φ Γ)
    (Q : EvaluatedSpectralProjectors A φ Δ) (u : A.obj ≅ A.obj)
    (v : Z.Isometry Z) (hv : v.iso.hom = F.map u.hom)
    (I : Set Γ) (J : Set Δ)
    (h : φ (End.of (u.inv ≫ P.projector I ≫ u.hom)) = φ (Q.projector J)) :
    F.measure φ hnφ P I = F.measure φ hnφ Q J :=
  F.weakClass_conjugate_of_image_isometry φ hnφ u v hv
    (P.projector I) (Q.projector J) (P.idempotent I) (Q.idempotent J)
    (P.evaluatedAdjoint I) (Q.evaluatedAdjoint J) h

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
