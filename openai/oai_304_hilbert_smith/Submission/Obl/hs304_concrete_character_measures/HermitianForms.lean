import Submission.Obl.hs304_concrete_character_measures.HermitianIdempotent
import Submission.Lib.HS304CategoricalForms.FormGroup
import Mathlib.CategoryTheory.Endomorphism

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C]
    (D : Duality C) [D.functor.Additive] (A : D.Form)

-- The adjoint StarRing construction follows this LOT tree,
-- o216/x0776/1a6a97f7, NativeNilpotent.lean.
local instance hermitianFormAdjointStarRing : StarRing (End A.obj) where
  star := A.adjoint
  star_involutive := A.adjoint_adjoint
  star_mul f g := A.adjoint_comp g f
  star_add f g := by
    change A.pairing.hom ≫ D.functor.map (f.op + g.op) ≫ A.pairing.inv =
      (A.pairing.hom ≫ D.functor.map f.op ≫ A.pairing.inv) +
        (A.pairing.hom ≫ D.functor.map g.op ≫ A.pairing.inv)
    simp only [D.functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- An actual nonsingular symmetric form from an idempotent whose adjoint
error is nilpotent. The signed operator is symmetrized before twisting. -/
def hermitianSignedForm (p : End A.obj) (hp : p ≫ p = p)
    (hn : IsNilpotent (p - End.of (A.adjoint p))) : D.Form := by
  let hu := hermitianReflection_isUnit p hp hn
  let u := (Aut.unitsEndEquivAut A.obj) hu.unit
  exact A.twist u ((A.selfAdjoint_iff u.hom).mpr (by
    change star (hu.unit : End A.obj) = (hu.unit : End A.obj)
    simpa only [IsUnit.unit_spec] using (hermitianReflection_selfAdjoint p).star_eq))

theorem hermitianSignedForm_pairing_hom (p : End A.obj) (hp : p ≫ p = p)
    (hn : IsNilpotent (p - End.of (A.adjoint p))) :
    (hermitianSignedForm D A p hp hn).pairing.hom =
      (p + End.of (A.adjoint p) - 1 : End A.obj) ≫ A.pairing.hom := by
  change ((hermitianReflection_isUnit p hp hn).unit : End A.obj) ≫ A.pairing.hom = _
  rw [IsUnit.unit_spec]
  rfl

/-- In the exactly self-adjoint case this is the accepted signed projector
form, on the same object and with the same pairing. -/
def hermitianSignedForm_projector_isometry (p : End A.obj) (hp : p ≫ p = p)
    (hn : IsNilpotent (p - End.of (A.adjoint p))) (hs : A.SelfAdjoint p) :
    (hermitianSignedForm D A p hp hn).Isometry (A.projectorForm p hp hs) where
  iso := Iso.refl A.obj
  preserves := by
    change (𝟙 A.obj) ≫ ((p + p - 1 : End A.obj) ≫ A.pairing.hom) ≫ D.map (𝟙 A.obj) =
      ((hermitianReflection_isUnit p hp hn).unit : End A.obj) ≫ A.pairing.hom
    rw [D.map_id, Category.id_comp, Category.comp_id, IsUnit.unit_spec]
    change (p + p - 1 : End A.obj) ≫ A.pairing.hom =
      (p + End.of (A.adjoint p) - 1 : End A.obj) ≫ A.pairing.hom
    rw [(A.selfAdjoint_iff p).mp hs]

variable [HasBinaryBiproducts C]

/-- An integral form-group value without an exact self-adjointness
hypothesis. Further relations are needed for finite additivity. -/
def hermitianProjectorClass (p : End A.obj) (hp : p ≫ p = p)
    (hn : IsNilpotent (p - End.of (A.adjoint p))) : FormGroup D :=
  formClass D (hermitianSignedForm D A p hp hn) + formClass D A

theorem hermitianProjectorClass_eq (p : End A.obj) (hp : p ≫ p = p)
    (hn : IsNilpotent (p - End.of (A.adjoint p))) (hs : A.SelfAdjoint p) :
    hermitianProjectorClass D A p hp hn = projectorClass D A p hp hs := by
  exact congrArg (· + formClass D A)
    (formClass_isometry D (hermitianSignedForm_projector_isometry D A p hp hn hs))

end
end Submission.Obl.hs304_concrete_character_measures
