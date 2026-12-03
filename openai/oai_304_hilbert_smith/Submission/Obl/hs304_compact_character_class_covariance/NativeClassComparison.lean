-- The functor-to-projector-form transport follows o216/x0776, 1103dd2,
-- Submission/Obl/hs304_compact_character_class_covariance/NativeClasses.lean.
import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib
open HS304SheafWitt HS304CharacterGeometry

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]

/-- A pairing-compatible comparison intertwining the specified projectors
carries their exact two-form native classes to each other. -/
theorem nativeProjectorClass_map_compare
    (D : HS304SheafWitt.Duality C) (D' : HS304SheafWitt.Duality B)
    (F : HS304SheafWitt.DualityFunctor D D') [F.functor.Additive]
    (k : HS304SheafWitt.WittGroup D →+ HS304SheafWitt.WittGroup D')
    (hk : ∀ A : D.Form, k (wittClass D A) = wittClass D' (F.mapForm A))
    (A : D.Form) (A' : D'.Form) {Γ : Type*}
    (P : HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ)
    (Q : HS304CategoricalForms.SpectralProjectors (elementaryForm D' A') Γ)
    (c : (elementaryForm D' (F.mapForm A)).Isometry (elementaryForm D' A'))
    (E : Set Γ) (hQ : F.functor.map (P.projector E) ≫ c.iso.hom =
      c.iso.hom ≫ Q.projector E) :
    k (nativeProjectorClass D A P E) = nativeProjectorClass D' A' Q E := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  letI : (elementaryDuality D').functor.Additive := D'.additive
  let F' : HS304CategoricalForms.DualityFunctor (elementaryDuality D) (elementaryDuality D') :=
    ⟨F.functor, F.comparison, F.coherent⟩
  letI : F'.functor.Additive := inferInstanceAs F.functor.Additive
  unfold nativeProjectorClass
  rw [map_add, hk, hk]
  apply congrArg₂ (· + ·)
  · let u := F'.mapProjectorIsometry (elementaryForm D A)
      (P.projector E) (P.idempotent E) (P.selfAdjoint E)
    let v := HS304CategoricalForms.Duality.Form.Isometry.projector
      (elementaryForm D' (F.mapForm A)) (elementaryForm D' A') c
      (F.functor.map (P.projector E)) (F'.map_idempotent _ (P.idempotent E))
      (F'.map_selfAdjoint _ _ (P.selfAdjoint E))
      (Q.projector E) (Q.idempotent E) (Q.selfAdjoint E) hQ
    let e := HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ u v
    exact HS304SemialgebraicWitt.nativeWittClass_isometry D'
      { iso := e.iso, preserves := e.preserves }
  · exact HS304SemialgebraicWitt.nativeWittClass_isometry D'
      { iso := c.iso, preserves := c.preserves }

end
end Submission.Obl.hs304_compact_character_class_covariance
