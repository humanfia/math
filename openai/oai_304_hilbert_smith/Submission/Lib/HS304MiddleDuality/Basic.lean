-- Adapted from: here:o174
-- MiddleDualityData from session x0631, commit 0114481, MiddleFunctor.lean;
-- realStalkFunctor from session x0631, commit 84fc852, Stalks.lean.
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304MiddleDuality

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Perfect middle duality only where it is geometrically available. -/
structure MiddleDualityData (D : Duality C) (H : C ⥤ ModuleCat.{0} ℝ)
    (P : ObjectProperty C) where
  finite : ∀ A : C, P A → Module.Finite ℝ (H.obj A)
  dual_stable : ∀ A : C, P A → P (D.obj A)
  compare : ∀ (A : C), P A → H.obj (D.obj A) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A)
  natural : ∀ (A B : C) (hA : P A) (hB : P B) (f : A ⟶ B)
      (w : H.obj (D.obj B)) (x : H.obj A),
    compare A hA ((H.map (D.map f)) w) x = compare B hB w ((H.map f) x)
  coherent : ∀ (A : C) (hA : P A) (x : H.obj A) (w : H.obj (D.obj A)),
    compare (D.obj A) (dual_stable A hA) ((H.map (D.eta A).hom) x) w =
      compare A hA w x

/-- The actual module-valued stalk functor on real sheaves. -/
def realStalkFunctor (X : TopCat.{0}) (x : X) : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x

end

end Submission.Lib.HS304MiddleDuality
