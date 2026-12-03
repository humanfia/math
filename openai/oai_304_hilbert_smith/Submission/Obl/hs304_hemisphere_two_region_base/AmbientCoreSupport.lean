-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/AmbientCoreSupport.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.CofinalityTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304PoleRowInputs

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  (H Q R : ObjectProperty C) [H.IsTriangulated] [Q.IsTriangulated] [R.IsTriangulated]
  [H.IsClosedUnderIsomorphisms] [R.IsClosedUnderIsomorphisms]
  (hHQ : H ≤ Q)

/-- The literal supported native objects, expressed inside an intermediate
full category, such as the compact-source core. -/
def coreSupportObjects : ObjectProperty Q.FullSubcategory := fun A => H A.obj ∧ R A.obj

local instance coreSupportObjects_triangulated : (coreSupportObjects H Q R).IsTriangulated := by
  change (H.inverseImage Q.ι ⊓ R.inverseImage Q.ι).IsTriangulated
  infer_instance

/-- Forget the intermediate semialgebraic object proof and retain the same
ambient object as a supported object of the compact-source core. -/
def ambientCoreSupportFunctor : (R.inverseImage H.ι).FullSubcategory ⥤
    (coreSupportObjects H Q R).FullSubcategory :=
  (coreSupportObjects H Q R).lift
    (Q.lift ((R.inverseImage H.ι).ι ⋙ H.ι) (fun A => hHQ _ A.obj.property))
    (fun A => ⟨A.obj.property, A.property⟩)

local instance ambientCoreSupportFunctor_full : (ambientCoreSupportFunctor H Q R hHQ).Full := by
  dsimp [ambientCoreSupportFunctor]
  infer_instance

local instance ambientCoreSupportFunctor_faithful : (ambientCoreSupportFunctor H Q R hHQ).Faithful := by
  dsimp [ambientCoreSupportFunctor]
  infer_instance

local instance ambientCoreSupportFunctor_essSurj : (ambientCoreSupportFunctor H Q R hHQ).EssSurj := by
  constructor
  intro A
  refine ⟨⟨⟨A.obj.obj, A.property.1⟩, A.property.2⟩, ⟨?_⟩⟩
  exact Iso.refl _

local instance ambientCoreSupportFunctor_equivalence :
    (ambientCoreSupportFunctor H Q R hHQ).IsEquivalence := { }

local instance ambientCoreSupportInner_shift :
    (Q.lift ((R.inverseImage H.ι).ι ⋙ H.ι) (fun A => hHQ _ A.obj.property)).CommShift ℤ :=
  ObjectProperty.commShiftLift Q ((R.inverseImage H.ι).ι ⋙ H.ι) _

local instance ambientCoreSupportInner_triangulated :
    (Q.lift ((R.inverseImage H.ι).ι ⋙ H.ι) (fun A => hHQ _ A.obj.property)).IsTriangulated :=
  ObjectProperty.isTriangulated_lift Q ((R.inverseImage H.ι).ι ⋙ H.ι) _

local instance ambientCoreSupportFunctor_shift :
    (ambientCoreSupportFunctor H Q R hHQ).CommShift ℤ :=
  ObjectProperty.commShiftLift (coreSupportObjects H Q R) _ _

local instance ambientCoreSupportFunctor_triangulated :
    (ambientCoreSupportFunctor H Q R hHQ).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (coreSupportObjects H Q R) _ _

/-- This is an equivalence of the two literal supported-object carriers. -/
abbrev ambientCoreSupportEquivalence : (R.inverseImage H.ι).FullSubcategory ≌
    (coreSupportObjects H Q R).FullSubcategory :=
  (ambientCoreSupportFunctor H Q R hHQ).asEquivalence

/-- Any additional support condition uses the unchanged ambient object. -/
def coreFurtherSupport (P : ObjectProperty C) :
    ObjectProperty (coreSupportObjects H Q R).FullSubcategory := fun A => P A.obj.obj

local instance coreFurtherSupport_triangulated (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] : (coreFurtherSupport H Q R P).IsTriangulated := by
  change ((P.inverseImage Q.ι).inverseImage (coreSupportObjects H Q R).ι).IsTriangulated
  infer_instance

local instance coreFurtherSupport_iso (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    (coreFurtherSupport H Q R P).IsClosedUnderIsomorphisms := by
  change ((P.inverseImage Q.ι).inverseImage (coreSupportObjects H Q R).ι).IsClosedUnderIsomorphisms
  infer_instance

include hHQ in
/-- Transfer a frozen ambient-native cofinality assertion to the same
supported objects presented inside the compact-source core. -/
theorem coverCofinal_coreSupport (P S : ObjectProperty C)
    [P.IsTriangulated] [S.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [S.IsClosedUnderIsomorphisms]
    (h : CoverCofinal (R.inverseImage H.ι).FullSubcategory
      ((P.inverseImage H.ι).inverseImage (R.inverseImage H.ι).ι)
      ((S.inverseImage H.ι).inverseImage (R.inverseImage H.ι).ι)) :
    CoverCofinal (coreSupportObjects H Q R).FullSubcategory
      (coreFurtherSupport H Q R P) (coreFurtherSupport H Q R S) := by
  letI : (ambientCoreSupportEquivalence H Q R hHQ).functor.CommShift ℤ :=
    ambientCoreSupportFunctor_shift H Q R hHQ
  letI : (ambientCoreSupportEquivalence H Q R hHQ).functor.IsTriangulated :=
    ambientCoreSupportFunctor_triangulated H Q R hHQ
  exact coverCofinal_of_inverseImage
    (coreFurtherSupport H Q R P) (coreFurtherSupport H Q R S)
    (ambientCoreSupportEquivalence H Q R hHQ) h

end
end Submission.Obl.hs304_hemisphere_two_region_base
