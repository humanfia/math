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

/-- An isometry intertwining the projectors identifies the two native classes. -/
theorem nativeProjectorClass_isometry (D : HS304SheafWitt.Duality C)
    (A B : D.Form) {Γ : Type*}
    (P : HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ)
    (Q : HS304CategoricalForms.SpectralProjectors (elementaryForm D B) Γ)
    (f : (elementaryForm D A).Isometry (elementaryForm D B)) (E : Set Γ)
    (hf : P.projector E ≫ f.iso.hom = f.iso.hom ≫ Q.projector E) :
    nativeProjectorClass D A P E = nativeProjectorClass D B Q E := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  unfold nativeProjectorClass
  apply congrArg₂ (· + ·)
  · let e := HS304CategoricalForms.Duality.Form.Isometry.projector
      (elementaryForm D A) (elementaryForm D B) f
      (P.projector E) (P.idempotent E) (P.selfAdjoint E)
      (Q.projector E) (Q.idempotent E) (Q.selfAdjoint E) hf
    exact HS304SemialgebraicWitt.nativeWittClass_isometry D
      { iso := e.iso, preserves := e.preserves }
  · exact HS304SemialgebraicWitt.nativeWittClass_isometry D
      { iso := f.iso, preserves := f.preserves }

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]

/-- Any additive class map pinned on forms preserves a projector class whenever
its underlying duality functor sends the specified projectors to each other. -/
theorem nativeProjectorClass_map
    (D : HS304SheafWitt.Duality C) (D' : HS304SheafWitt.Duality B)
    (F : HS304SheafWitt.DualityFunctor D D') [F.functor.Additive]
    (k : HS304SheafWitt.WittGroup D →+ HS304SheafWitt.WittGroup D')
    (hk : ∀ A : D.Form, k (wittClass D A) = wittClass D' (F.mapForm A))
    (A : D.Form) {Γ : Type*}
    (P : HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ)
    (Q : HS304CategoricalForms.SpectralProjectors (elementaryForm D' (F.mapForm A)) Γ)
    (E : Set Γ) (hQ : F.functor.map (P.projector E) = Q.projector E) :
    k (nativeProjectorClass D A P E) = nativeProjectorClass D' (F.mapForm A) Q E := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  letI : (elementaryDuality D').functor.Additive := D'.additive
  let F' : HS304CategoricalForms.DualityFunctor (elementaryDuality D) (elementaryDuality D') :=
    ⟨F.functor, F.comparison, F.coherent⟩
  letI : F'.functor.Additive := inferInstanceAs F.functor.Additive
  unfold nativeProjectorClass
  rw [map_add, hk, hk]
  apply congrArg (· + wittClass D' (F.mapForm A))
  let e := F'.mapProjectorIsometry (elementaryForm D A)
    (P.projector E) (P.idempotent E) (P.selfAdjoint E)
  have he : wittClass D' (F.mapForm (nativeForm D
      ((elementaryForm D A).projectorForm (P.projector E) (P.idempotent E) (P.selfAdjoint E)))) =
      wittClass D' (nativeForm D'
        ((elementaryForm D' (F.mapForm A)).projectorForm
          (F.functor.map (P.projector E)) (F'.map_idempotent _ (P.idempotent E))
          (F'.map_selfAdjoint _ _ (P.selfAdjoint E)))) :=
    HS304SemialgebraicWitt.nativeWittClass_isometry D'
      { iso := e.iso, preserves := e.preserves }
  simpa only [hQ] using he

end
end Submission.Obl.hs304_compact_character_class_covariance
