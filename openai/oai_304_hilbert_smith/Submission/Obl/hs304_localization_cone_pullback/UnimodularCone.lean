import Submission.Lib.HS304TranslatedDuality

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]

/-- The discriminant-cone surgery statement used in the matrix reduction.
The lagrangian must be an actual cone of the map to the nonsingular form.
This definition asserts no existence theorem. -/
def UnimodularConeLagrangians (D : Duality K) (hD : D.IsExact) : Prop :=
  ∀ (V : K) (B : D.Form) (f : V ⟶ B.obj)
    (A : (neighborDuality D hD).Form)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧),
    Triangle.mk (f ≫ B.pairing.hom ≫ D.map f) u v ∈ distTriang K →
    A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧' →
    ∃ (L : A.Lagrangian) (a : B.obj ⟶ L.obj) (b : L.obj ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk f a b ∈ distTriang K

end Submission.Obl.hs304_localization_cone_pullback
