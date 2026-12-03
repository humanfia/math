-- Relocated from same-tree o249/x1216, commit0aa98c50, PairingPresentation.lean.
-- Earlier source credits below are retained.
import Submission.Lib.HS304PoleRowInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_localization_cone_naturality.BoundaryDescent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₂ v₃ u₂ u₃

variable {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DK : Duality K} {DQ : Duality Q}
  (π : ExactDualityFunctor DK DQ)

/-- A possibly singular symmetric source pairing presenting an actual quotient form. -/
structure PairingPresentation (B : DQ.Form) where
  obj : K
  morphism : obj ⟶ DK.obj obj
  symmetric : morphism = (DK.eta obj).hom ≫ DK.map morphism
  iso : π.functor.obj obj ≅ B.obj
  preserves : π.functor.map morphism ≫ (π.compare obj).hom =
    iso.hom ≫ B.pairing.hom ≫ DQ.map iso.hom

/-- Change the quotient form by an actual isometry without changing the source pairing. -/
def PairingPresentation.ofIsometry {B C : DQ.Form}
    (S : PairingPresentation π B) (e : B.Isometry C) : PairingPresentation π C where
  obj := S.obj
  morphism := S.morphism
  symmetric := S.symmetric
  iso := S.iso ≪≫ e.iso
  preserves := by
    rw [S.preserves]
    change S.iso.hom ≫ B.pairing.hom ≫ DQ.map S.iso.hom =
      (S.iso.hom ≫ e.iso.hom) ≫ C.pairing.hom ≫ DQ.map (S.iso.hom ≫ e.iso.hom)
    rw [← e.preserves]
    simp only [Duality.map_comp, Category.assoc]

end

end Submission.Obl.hs304_localization_cone_naturality.BoundaryDescent
