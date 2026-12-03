import Submission.Obl.hs304_compact_character_class_covariance.DualityLift
import Submission.Obl.hs304_compact_character_class_covariance.NativeSquare
import Submission.Obl.hs304_compact_character_class_covariance.Support
import Submission.Obl.hs304_compact_character_class_covariance.Projection
import Submission.Obl.hs304_compact_character_class_covariance.Intermediates
import Submission.Obl.hs304_compactification_image_descent.ExactComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_compactification_image_descent
open Intermediates

noncomputable section

local instance pushDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pushTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The actual proper pushforward sends every support denominator into a target denominator. -/
theorem push_trW {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (U : Opens X.top) (V : Opens Y.top)
    (hUV : Set.MapsTo g U V) {A B : TestCategory X.top} (f : A ⟶ B)
    (hf : (supportIn T X U).trW f) :
    (supportIn T Y V).trW ((T.push X Y g).functor.map f) := by
  letI := T.pushShift X Y g
  obtain ⟨Z, a, b, ht, hZ⟩ := hf
  exact ObjectProperty.trW.mk (supportIn T Y V)
    (T.pushDistinguished X Y g (Triangle.mk f a b) ht)
    (push_supportIn T X Y g U V hUV Z hZ)

/-- Pushforward descends to the fixed Verdier quotients, with the actual native Witt square. -/
def quotientPush {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (U : Opens X.top) (V : Opens Y.top)
    (hUV : Set.MapsTo g U V) (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V) :
    QuotientPush T X Y g U V Q R := by
  letI := Q.supportTriangulated
  letI := R.supportTriangulated
  letI := projection_isLocalization T X U Q
  letI := projection_isLocalization T Y V R
  let F := composeExact (geometryExactPush T X Y g) R.projection
  have hF : (supportIn T X U).trW.IsInvertedBy F.functor := by
    intro A B f hf
    change IsIso (R.projection.functor.map ((T.push X Y g).functor.map f))
    exact Localization.inverts R.projection.functor (supportIn T Y V).trW _
      (push_trW T X Y g U V hUV f hf)
  let Gd := liftExactDualityFunctor Q.projection F (supportIn T X U).trW hF
  let cc := liftCompositionComparison Q.projection.toDualityFunctor F.toDualityFunctor
    (supportIn T X U).trW hF
  let c : DualityFunctor.CompatibleIso
      (Q.projection.toDualityFunctor.comp Gd.toDualityFunctor) F.toDualityFunctor :=
    ⟨cc.iso, cc.coherent⟩
  let k := nativeMapWittGroup Gd
  refine {
    exactFunctor := Gd
    comparison := c
    classMap := k
    classMap_class := nativeMapWittGroup_class Gd
    square := ?_ }
  have hsq := nativeWitt_square Q.projection.toDualityFunctor Gd.toDualityFunctor
    F.toDualityFunctor c Q.wittMap k ((R.wittMap).comp (T.wittPush X Y g))
    Q.wittMap_class (nativeMapWittGroup_class Gd)
    (nativeWitt_composition_class (T.push X Y g) R.projection.toDualityFunctor
      (T.wittPush X Y g) R.wittMap (T.wittPush_class X Y g) R.wittMap_class)
  exact DFunLike.congr_fun hsq

end
end Submission.Obl.hs304_compact_character_class_covariance
