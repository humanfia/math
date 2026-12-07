-- Adapter for the o238/x0928 surgery API, using x0669's canonical completion.
import Submission.Obl.hs304_open_support_witt_exactness.CompletionConnecting

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness.Residual
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (D : Duality C)

theorem exists_neutral_surgery [HasBinaryBiproducts C] [Linear ℚ C]
    (hD : D.IsExact) (T : Triangle C) (s : T ⟶ D.dualTriangle T)
    (hs : s.hom₃ = (D.eta T.obj₃).hom ≫ D.map s.hom₁) :
    ∃ (N : D.Form) (r : D.obj T.obj₃ ⟶ N.obj),
      N.lagrangianTriangle (D.obj T.obj₃) r
        ((D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁)
          ∈ distTriang C ∧ N.IsNeutral := by
  obtain ⟨N, r, hN, _hsd, hneutral⟩ :=
    Submission.Obl.hs304_open_support_witt_exactness.exists_neutral_of_connecting D hD _
      (Submission.Obl.hs304_open_support_witt_exactness.completion_connecting_fixed D T s hs)
  exact ⟨N, r, hN, hneutral⟩
end Submission.Obl.hs304_open_support_witt_exactness.Residual
