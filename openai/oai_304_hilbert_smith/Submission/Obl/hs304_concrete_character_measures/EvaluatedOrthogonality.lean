-- Source: internal o166 session x1210 (branch x0899), commit 2f3c282f.
import Submission.Obl.hs304_concrete_character_measures.NilCrossOrthogonality
import Submission.Obl.hs304_concrete_character_measures.HermitianForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Preadditive C] [Category* B] [Preadditive B]
    (D : Duality C) [D.functor.Additive] (A : D.Form)

local instance orthogonalityAdjointStar : StarRing (End A.obj) :=
  hermitianFormAdjointStarRing D A

/-- Evaluate the off-diagonal endomorphism by evaluating the pairing
cross term and then composing with the inverse nonsingular pairing. -/
theorem map_adjointCross_eq_zero (F : C ⥤ B) [F.Additive] (e : End A.obj)
    (h : F.map (e ≫ A.pairing.hom ≫ D.map (𝟙 _ - e)) = 0) :
    F.map (End.asHom ((1 - star e) * e)) = 0 := by
  have he : End.asHom ((1 - star e) * e) =
      (e ≫ A.pairing.hom ≫ D.map (𝟙 _ - e)) ≫ A.pairing.inv := by
    change End.asHom e ≫ (𝟙 A.obj - A.adjoint (End.asHom e)) =
      (End.asHom e ≫ A.pairing.hom ≫
        D.map (𝟙 A.obj - End.asHom e)) ≫ A.pairing.inv
    simp only [Duality.Form.adjoint, Duality.Form.map_sub, D.map_id,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [he, F.map_comp, h, zero_comp]

end
end Submission.Obl.hs304_concrete_character_measures
