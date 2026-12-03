import Submission.Obl.hs304_sheet_projector_conjugacy.NilpotentMetric
import Submission.Lib.HS304CategoricalForms.Duality
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Star.Module

-- The adjoint-star construction below is adapted from this LOT tree,
-- o216, session x0776, commit d4152fa18171b56169cdd71ecef64ae564d29b8a,
-- Submission/Obl/hs304_compact_character_class_covariance/NativeNilpotent.lean.

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

private abbrev formAdjointStarRing {C : Type*} [Category* C] [Preadditive C]
    (D : Duality C) [D.functor.Additive] (A : D.Form) : StarRing (End A.obj) where
  star := A.adjoint
  star_involutive := A.adjoint_adjoint
  star_mul g h := A.adjoint_comp h g
  star_add g h := by
    change A.pairing.hom ≫ D.functor.map (g.op + h.op) ≫ A.pairing.inv =
      (A.pairing.hom ≫ D.functor.map g.op ≫ A.pairing.inv) +
        (A.pairing.hom ≫ D.functor.map h.op ≫ A.pairing.inv)
    simp only [D.functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- Correct one specified automorphism to an actual isometry while
retaining all its intertwining identities between self-adjoint operators. -/
theorem isometry_correction_of_nilpotent_metric {C : Type*} [Category* C]
    [Preadditive C] [Linear ℚ C] (D : Duality C) [D.functor.Additive]
    (A : D.Form) (u : A.obj ≅ A.obj)
    (hn : IsNilpotent (R := End A.obj)
      (End.of (A.adjoint u.hom) * End.of u.hom - 1)) :
    ∃ w : A.Isometry A, ∀ e f : End A.obj,
      A.SelfAdjoint e → A.SelfAdjoint f →
      e ≫ u.hom = u.hom ≫ f → e ≫ w.iso.hom = w.iso.hom ≫ f := by
  letI : StarRing (End A.obj) := formAdjointStarRing D A
  let v : (End A.obj)ˣ := (Aut.unitsEndEquivAut A.obj).symm u
  obtain ⟨w, hw, hwe⟩ := unitary_correction_of_nilpotent_metric v hn
  let f : A.Isometry A := {
    iso := (Aut.unitsEndEquivAut A.obj) w
    preserves := by
      have h : (w : End A.obj) ≫ A.adjoint (w : End A.obj) = 𝟙 _ := hw
      have h' := congrArg (fun z => z ≫ A.pairing.hom) h
      simpa [Aut.unitsEndEquivAut, Duality.Form.adjoint, Category.assoc] using h' }
  refine ⟨f, ?_⟩
  intro e g he hg hu
  exact hwe e g ((A.selfAdjoint_iff e).mp he) ((A.selfAdjoint_iff g).mp hg) hu

/-- The same correction with its defect written using categorical composition. -/
theorem isometry_correction_of_nilpotent_metric_comp {C : Type*} [Category* C]
    [Preadditive C] [Linear ℚ C] (D : Duality C) [D.functor.Additive]
    (A : D.Form) (u : A.obj ≅ A.obj)
    (hn : IsNilpotent (R := End A.obj) (u.hom ≫ A.adjoint u.hom - 𝟙 _)) :
    ∃ w : A.Isometry A, ∀ e f : End A.obj,
      A.SelfAdjoint e → A.SelfAdjoint f →
      e ≫ u.hom = u.hom ≫ f → e ≫ w.iso.hom = w.iso.hom ≫ f :=
  isometry_correction_of_nilpotent_metric D A u hn

/-- Agreement with an actual isometry through a ring map with nil kernel
suffices for one simultaneous correction of every self-adjoint intertwiner. -/
theorem isometry_correction_of_isometry_mod_nil_kernel {C S : Type*}
    [Category* C] [Preadditive C] [Linear ℚ C] [Ring S]
    (D : Duality C) [D.functor.Additive] (A : D.Form)
    (u : A.obj ≅ A.obj) (v : A.Isometry A) (φ : End A.obj →+* S)
    (hker : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (huv : φ u.hom = φ v.iso.hom) :
    ∃ w : A.Isometry A, ∀ e f : End A.obj,
      A.SelfAdjoint e → A.SelfAdjoint f →
      e ≫ u.hom = u.hom ≫ f → e ≫ w.iso.hom = w.iso.hom ≫ f := by
  letI : StarRing (End A.obj) := formAdjointStarRing D A
  have hv : star (End.of v.iso.hom) * End.of v.iso.hom = 1 := by
    change v.iso.hom ≫ A.adjoint v.iso.hom = 𝟙 _
    have h := congrArg (fun z => z ≫ A.pairing.inv) v.preserves
    simpa [Duality.Form.adjoint, Duality.map, Category.assoc] using h
  have hn := nilpotent_metric_of_unitary_mod_nil_kernel φ hker
    (End.of u.hom) (End.of v.iso.hom) hv huv
  exact isometry_correction_of_nilpotent_metric D A u hn

end
end Submission.Obl.hs304_sheet_projector_conjugacy
