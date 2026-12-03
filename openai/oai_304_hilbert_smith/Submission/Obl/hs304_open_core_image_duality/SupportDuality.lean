-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/SupportDuality.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o168, session x0621, commit e542f515027754b79f55fd72af17304edaa399b2;
-- Submission/Obl/hs304_normalized_reflexive_verdier/RestrictedDuality.lean. Only restriction and its exact inclusion are used; no new duality is chosen.
import Submission.Lib.HS304SheafWitt.Forms
import Submission.Lib.HS304CategoricalForms.RestrictedDuality
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_open_core_image_duality.SupportDuality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Forget only the chosen shifts, retaining the actual functor and biduality. -/
def categoricalDuality (D : Duality C) :
    Submission.Lib.HS304CategoricalForms.Duality C where
  functor := D.functor
  bidual := D.bidual
  coherence := D.coherence

variable (D : Duality C) (P : ObjectProperty C)
  (hP : ∀ X : C, P X → P (D.obj X))

local instance : D.functor.Additive := D.additive
local instance : D.functor.CommShift ℤ := D.commShift

section Shift

variable [P.IsStableUnderShift ℤ]

/-- The chosen shift structure on the actual restricted contravariant functor. -/
@[instance_reducible] def restrictedCommShift :
    ((categoricalDuality D).restrictedFunctor P hP).CommShift ℤ := by
  change (P.lift (P.ι.op ⋙ D.functor) _).CommShift ℤ
  exact ObjectProperty.commShiftLift P (P.ι.op ⋙ D.functor) _

/-- Restriction retains the inherited, coherent biduality and all shift signs. -/
def restrictedDuality : Duality P.FullSubcategory where
  functor := (categoricalDuality D).restrictedFunctor P hP
  bidual := (categoricalDuality D).restrictedBidual P hP
  coherence := ((categoricalDuality D).restrict P hP).coherence
  additive := by
    constructor
    intro X Y f g
    apply P.ι.map_injective
    change D.functor.map (f.unop.hom + g.unop.hom).op =
      D.functor.map f.unop.hom.op + D.functor.map g.unop.hom.op
    simp only [op_add, Functor.map_add]
  commShift := restrictedCommShift D P hP

/-- The literal inclusion has the identity duality comparison. -/
def restrictedInclusion : DualityFunctor (restrictedDuality D P hP) D where
  functor := P.ι
  comparison := Iso.refl _
  coherent := by
    intro X
    change (D.eta X.obj).hom ≫ 𝟙 _ = (D.eta X.obj).hom ≫ D.map (𝟙 _)
    rw [D.map_id]

end Shift

section Exact

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [P.IsTriangulated]

/-- The full triangulated inclusion preserves the inherited duality exactly. -/
def restrictedExactInclusion : ExactDualityFunctor (restrictedDuality D P hP) D where
  toDualityFunctor := restrictedInclusion D P hP
  additive := by change P.ι.Additive; infer_instance
  commShift := by change P.ι.CommShift ℤ; infer_instance
  distinguished := by
    intro T hT
    change P.ι.mapTriangle.obj T ∈ distTriang C
    exact P.ι.map_distinguished T hT
  comparisonShift := by
    change NatTrans.CommShift
      (P.liftCompιIso (P.ι.op ⋙ D.functor) (fun X => hP X.unop.obj X.unop.property)).hom ℤ
    exact ObjectProperty.commShift_liftCompιIso_hom P (P.ι.op ⋙ D.functor) _

end Exact
end
end Submission.Obl.hs304_open_core_image_duality.SupportDuality
