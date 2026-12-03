import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.DualityLocalization
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.BidualSquares
import Submission.Lib.HS304WittBridge
import Mathlib.CategoryTheory.Localization.Triangulated

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.CategoricalLocalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Lib.HS304CategoricalForms.Duality
open scoped ZeroObject

noncomputable section

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (D : Duality C) [D.functor.Additive] [D.functor.CommShift ℤ] [D.Exact]
  (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions]
  [W.IsCompatibleWithTriangulation]
  (hW : ∀ {X Y : C} (f : X ⟶ Y), W f → W (D.map f))

local instance quotient_additive : (duality D W hW).functor.Additive :=
  functor_additive D W hW
local instance quotient_shift : (duality D W hW).functor.CommShift ℤ :=
  commShift D W hW
local instance quotient_functor_additive : (functor D W hW).Additive :=
  functor_additive D W hW
local instance quotient_functor_shift : (functor D W hW).CommShift ℤ :=
  commShift D W hW
local instance projection_shift : (projection D W hW).functor.CommShift ℤ :=
  inferInstanceAs (W.Q.CommShift ℤ)
local instance projection_comparison_shift :
    NatTrans.CommShift (projection D W hW).comparison.hom ℤ :=
  projectionComparison_commShift D W hW

local instance projection_triangulated : (projection D W hW).functor.IsTriangulated :=
  inferInstanceAs W.Q.IsTriangulated

/-- The descended dual preserves distinguished triangles. -/
theorem functor_triangulated : (duality D W hW).functor.IsTriangulated := by
  change (functor D W hW).IsTriangulated
  letI : W.Q.op.mapArrow.EssSurj := Localization.essSurj_mapArrow W.Q.op W.op
  letI : NatTrans.CommShift (projectionComparison D W hW).hom ℤ :=
    projectionComparison_commShift D W hW
  exact CategoryTheory.Functor.isTriangulated_of_precomp_iso
    (F := W.Q.op) (G := functor D W hW) (H := D.functor ⋙ W.Q)
    (projectionComparison D W hW).symm

local instance projection_exact : (projection D W hW).Exact :=
  Submission.Lib.HS304WittBridge.Witt.DualityFunctor.exact_of_comparison_commShift
    (projection D W hW)

/-- The connecting square holds for every arrow into a shifted global object. -/
theorem quotient_bidual_connecting (X : C) {Z : W.Localization}
    (f : Z ⟶ (W.Q.obj X)⟦(1 : ℤ)⟧) : BidualConnecting (duality D W hW) f := by
  let S₀ := Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧) (𝟙 _)
  let S₁ := W.Q.mapTriangle.obj S₀
  haveI : IsIso S₁.mor₃ := by
    change IsIso (W.Q.map (𝟙 (X⟦(1 : ℤ)⟧)) ≫
      (W.Q.commShiftIso (1 : ℤ)).hom.app X)
    infer_instance
  have hg : BidualConnecting (duality D W hW) S₁.mor₃ :=
    (bidualConnecting_iff (duality D W hW) S₁).mpr
      (bidual_square_on_image D (duality D W hW) (projection D W hW) S₀)
  exact bidualConnecting_of_iso (duality D W hW) S₁.mor₃ hg f

/-- Exactness of the original duality descends to the actual Verdier quotient,
including its full bidual connecting-square identity. -/
theorem duality_exact : (duality D W hW).Exact where
  triangulated := functor_triangulated D W hW
  bidual S := by
    apply (bidualConnecting_iff (duality D W hW) S).mp
    exact quotient_bidual_connecting D W hW
      ((Localization.Construction.objEquiv W).symm S.obj₁) S.mor₃

end
end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.CategoricalLocalization
