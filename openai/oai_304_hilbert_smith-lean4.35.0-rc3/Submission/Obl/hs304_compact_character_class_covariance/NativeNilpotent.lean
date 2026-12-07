import Submission.Obl.hs304_compact_character_class_covariance.NativeClasses
import Submission.Obl.hs304_compact_character_class_covariance.NilpotentCorrection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib
open HS304CharacterGeometry

noncomputable section

/-- Nilpotence of the difference suffices to intertwine self-adjoint projectors
by an actual isometry of the given categorical form. -/
theorem projectorIsometry_of_nilpotent_difference {C : Type*} [Category* C]
    [Preadditive C] [Linear ℚ C] (D : HS304CategoricalForms.Duality C)
    [D.functor.Additive] (A : D.Form) (e f : End A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hn : IsNilpotent (e - f)) :
    ∃ u : A.Isometry A, e ≫ u.iso.hom = u.iso.hom ≫ f := by
  letI : StarRing (End A.obj) := {
    star := A.adjoint
    star_involutive := A.adjoint_adjoint
    star_mul g h := A.adjoint_comp h g
    star_add g h := by
      change A.pairing.hom ≫ D.functor.map (g.op + h.op) ≫ A.pairing.inv =
        (A.pairing.hom ≫ D.functor.map g.op ≫ A.pairing.inv) +
          (A.pairing.hom ≫ D.functor.map h.op ≫ A.pairing.inv)
      simp only [D.functor.map_add, Preadditive.comp_add, Preadditive.add_comp] }
  have he' : e * e = (e : End A.obj) := he
  have hf' : f * f = (f : End A.obj) := hf
  have hse' : IsSelfAdjoint (e : End A.obj) := (A.selfAdjoint_iff e).mp hse
  have hsf' : IsSelfAdjoint (f : End A.obj) := (A.selfAdjoint_iff f).mp hsf
  obtain ⟨w, hw, hwe⟩ := unitary_intertwiner_of_nilpotent_difference
    (e : End A.obj) (f : End A.obj) he' hf' hse' hsf' hn
  let u : A.Isometry A := {
    iso := (Aut.unitsEndEquivAut A.obj) w
    preserves := by
      have h : (w : End A.obj) ≫ A.adjoint (w : End A.obj) = 𝟙 _ := hw
      have h' := congrArg (fun z => z ≫ A.pairing.hom) h
      simpa [Aut.unitsEndEquivAut, HS304CategoricalForms.Duality.Form.adjoint,
        Category.assoc] using h' }
  exact ⟨u, hwe⟩

/-- In particular a nilpotent difference cannot change the native integral
projector class. -/
theorem nativeProjectorClass_eq_of_nilpotent_difference {C : Type*} [Category* C]
    [Preadditive C] [Linear ℚ C] [HasShift C ℤ] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
    (D : HS304SheafWitt.Duality C) (A : D.Form) {Γ : Type*}
    (P Q : HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ) (E : Set Γ)
    (hn : IsNilpotent (R := End A.obj) (P.projector E - Q.projector E)) :
    nativeProjectorClass D A P E = nativeProjectorClass D A Q E := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  obtain ⟨u, hu⟩ := projectorIsometry_of_nilpotent_difference (elementaryDuality D)
    (elementaryForm D A) (P.projector E) (Q.projector E)
    (P.idempotent E) (Q.idempotent E) (P.selfAdjoint E) (Q.selfAdjoint E) hn
  exact nativeProjectorClass_isometry D A A P Q u E hu

end
end Submission.Obl.hs304_compact_character_class_covariance
