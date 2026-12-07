-- Adapted from: here:o181, session x0659, commit e2ea532.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CategoricalForms.RestrictedDuality

set_option autoImplicit false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- The underlying categorical involution of the given shifted duality. -/
def categoricalDuality (D : Duality C) :
    Submission.Lib.HS304CategoricalForms.Duality C where
  functor := D.functor
  bidual := D.bidual
  coherence := D.coherence

/-- Dualizing a morphism is an equivalence of Hom sets, with no geometric input. -/
def dualHomEquiv (D : Duality C) (A B : C) :
    (A ⟶ B) ≃ (D.obj B ⟶ D.obj A) where
  toFun := D.map
  invFun := (categoricalDuality D).preimageMap
  left_inv f :=
    (categoricalDuality D).map_injective
      ((categoricalDuality D).map_preimageMap (D.map f))
  right_inv f := (categoricalDuality D).map_preimageMap f

/-- The Hom symmetry used to characterize the dual of a constant object. -/
def dualPairingHomEquiv (D : Duality C) (A B : C) :
    (A ⟶ D.obj B) ≃ (B ⟶ D.obj A) :=
  (dualHomEquiv D A (D.obj B)).trans
    (Iso.homCongr (D.eta B).symm (Iso.refl (D.obj A)))

/-- The Hom inversion respects coefficient scalars whenever the given duality does. -/
def dualHomLinearEquiv (R : Type*) [Semiring R] [Linear R C] (D : Duality C)
    (hD : ∀ (A B : C) (r : R) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (A B : C) : (A ⟶ B) ≃ₗ[R] (D.obj B ⟶ D.obj A) where
  toEquiv := dualHomEquiv D A B
  map_add' f g := by
    letI := D.additive
    exact D.functor.map_add
  map_smul' r f := hD A B r f

/-- The given opposite-shift comparison reverses the shift of the dual object. -/
def dualShiftObjIso (D : Duality C) (A : C) (s : ℤ) :
    D.obj (A⟦s⟧) ≅ (D.obj A)⟦-s⟧ := by
  letI := D.commShift
  exact D.functor.mapIso ((CategoryTheory.Pretriangulated.shiftFunctorOpIso C
    (-s) s (by omega)).app (op A)).symm ≪≫
    (D.functor.commShiftIso (-s)).app (op A)

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
