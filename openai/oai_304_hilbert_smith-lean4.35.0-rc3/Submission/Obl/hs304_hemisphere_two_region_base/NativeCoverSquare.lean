-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/NativeCoverSquare.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/NativeCoverSquare.lean. Earlier credits are retained.
import Submission.Obl.hs304_hemisphere_two_region_base.GenericCover
import Submission.Obl.hs304_hemisphere_two_region_base.NativeRestriction
import Submission.Obl.hs304_hemisphere_two_region_base.QuotientSquare

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304PoleRowInputs (DenseDoubling)
open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {S T : Type 1} [Category.{1} S] [Category.{1} T]
  [Preadditive S] [Preadditive T] [HasShift S ℤ] [HasShift T ℤ]
  [HasZeroObject S] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor S n).Additive]
  [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated S] [Pretriangulated T] [IsTriangulated S] [IsTriangulated T]
  (DS : Duality S) (hs : DS.IsExact) (DT : Duality T) (ht : DT.IsExact)
  (US VS : ObjectProperty S) [US.IsTriangulated] [VS.IsTriangulated]
  [US.IsClosedUnderIsomorphisms]
  (UT VT : ObjectProperty T) [UT.IsTriangulated] [VT.IsTriangulated]
  [UT.IsClosedUnderIsomorphisms]
  (huS : ∀ X, US X → US (DS.obj X)) (hvS : ∀ X, VS X → VS (DS.obj X))
  (huT : ∀ X, UT X → UT (DT.obj X)) (hvT : ∀ X, VT X → VT (DT.obj X))
  (F : ExactDualityFunctor DS DT)
  (hFU : ∀ X, US X → UT (F.functor.obj X))
  (hFV : ∀ X, VS X → VT (F.functor.obj X))

/-- The comparison on the two intersection-support quotients, induced by
the actual restricted original comparison functor. -/
def coverSourceComparisonFunctor :
    ExactDualityFunctor (Verdier.coverSourceDuality DS hs US VS huS hvS)
      (Verdier.coverSourceDuality DT ht UT VT huT hvT) :=
  Verdier.nativeQuotientMap (US.inverseImage VS.ι) (UT.inverseImage VT.ι)
    (SupportDuality.restrictedDuality DS VS hvS)
    (Verdier.coverRestricted_isExact DS hs VS hvS)
    (Verdier.coverIntersection_dual_stable DS US VS huS hvS)
    (SupportDuality.restrictedDuality DT VT hvT)
    (Verdier.coverRestricted_isExact DT ht VT hvT)
    (Verdier.coverIntersection_dual_stable DT UT VT huT hvT)
    (restrictedExactFunctor VS VT DS hvS DT hvT F hFV)
    (fun X hX => hFU X.obj hX)

/-- Naturality of the actual cover localization models gives the missing
dense square, conditionally on general doubling. The original comparison
functor and its restrictions are fixed before doubling is supplied. -/
def nativeCoverDenseSquare (doubling : DenseDoubling)
    (hcofinalS :
      (Verdier.nativeCoverFunctor DS hs US VS huS hvS).functor.Full ∧
      (Verdier.nativeCoverFunctor DS hs US VS huS hvS).functor.Faithful ∧
      ∀ Y : US.trW.Localization, ∃ X : (US.inverseImage VS.ι).trW.Localization,
        Nonempty (Retract Y ((Verdier.nativeCoverFunctor DS hs US VS huS hvS).functor.obj X)))
    (hcofinalT :
      (Verdier.nativeCoverFunctor DT ht UT VT huT hvT).functor.Full ∧
      (Verdier.nativeCoverFunctor DT ht UT VT huT hvT).functor.Faithful ∧
      ∀ Y : UT.trW.Localization, ∃ X : (UT.inverseImage VT.ι).trW.Localization,
        Nonempty (Retract Y ((Verdier.nativeCoverFunctor DT ht UT VT huT hvT).functor.obj X))) :
    DenseSquare
      (nativeComparison (coverSourceComparisonFunctor DS hs DT ht US VS UT VT
        huS hvS huT hvT F hFU hFV))
      (nativeComparison (Verdier.nativeQuotientMap US UT DS hs huS DT ht huT F hFU)) := by
  let left := restrictedExactFunctor VS VT DS hvS DT hvT F hFV
  let top := SupportDuality.restrictedExactInclusion DS VS hvS
  let bottom := SupportDuality.restrictedExactInclusion DT VT hvT
  let diagonal := composeExact top F
  let etop : DualityFunctor.CompositionComparison
      top.toDualityFunctor F.toDualityFunctor diagonal.toDualityFunctor :=
    { iso := Iso.refl _
      coherent := by intro X; simp [diagonal, composeExact, DualityFunctor.comp] }
  let ebottom : DualityFunctor.CompositionComparison
      left.toDualityFunctor bottom.toDualityFunctor diagonal.toDualityFunctor :=
    { iso := (restrictedExactFunctorComparison VS VT DS hvS DT hvT F hFV).iso
      coherent := (restrictedExactFunctorComparison VS VT DS hvS DT hvT F hFV).coherent }
  exact nativeQuotientDenseSquare (US.inverseImage VS.ι) (UT.inverseImage VT.ι) US UT
    (SupportDuality.restrictedDuality DS VS hvS)
    (Verdier.coverRestricted_isExact DS hs VS hvS)
    (Verdier.coverIntersection_dual_stable DS US VS huS hvS)
    (SupportDuality.restrictedDuality DT VT hvT)
    (Verdier.coverRestricted_isExact DT ht VT hvT)
    (Verdier.coverIntersection_dual_stable DT UT VT huT hvT)
    DS hs huS DT ht huT left F top bottom diagonal
    (fun X hX => hFU X.obj hX) hFU (fun _ hX => hX) (fun _ hX => hX)
    (fun X hX => hFU X.obj hX) doubling etop ebottom hcofinalS hcofinalT

end
end Submission.Obl.hs304_hemisphere_two_region_base
