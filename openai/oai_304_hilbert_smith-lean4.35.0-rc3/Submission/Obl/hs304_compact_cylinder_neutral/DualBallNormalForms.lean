import Submission.Obl.hs304_compact_cylinder_neutral.CoreRelativeInterval
import Submission.Obl.hs304_compact_cylinder_neutral.CoreSquares
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderBaseChange
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderRelativeBaseChange
import Submission.Obl.hs304_compact_cylinder_neutral.BallPrismDuality
import Submission.Obl.hs304_compact_cylinder_neutral.DualBaseChange
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance dualBallNormalDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y
local instance dualBallNormalCoreTriangulated (Y : TopCat.{0}) :
    (testObjects Y).IsTriangulated := testObjects_triangulated Y

/-- Relative proper base change on the fixed cores, retaining any specified
underlying comparisons for the two proper push functors. -/
def coreModelRelativeIntervalBaseChangeIso {K X W Z : TestSpace} [CompactSpace K.top]
    (eK : unitInterval × K.top ≃ₜ W.top) (eX : unitInterval × X.top ≃ₜ Z.top)
    (f : C(K.top, X.top))
    (F : TestCategory K.top ⥤ TestCategory X.top)
    (G : TestCategory W.top ⥤ TestCategory Z.top)
    (αF : F ⋙ testInclusion X.top ≅ testInclusion K.top ⋙ derivedPush (TopCat.ofHom f))
    (αG : G ⋙ testInclusion Z.top ≅ testInclusion W.top ⋙
      derivedPush (TopCat.ofHom (modelCylinderMap eK eX f))) :
    F ⋙ canonicalCoreRelative X Z eX ≅ canonicalCoreRelative K W eK ⋙ G :=
  coreSquareIso K X W Z F G (canonicalCoreRelative X Z eX) (canonicalCoreRelative K W eK)
    (derivedPush (TopCat.ofHom f))
    (derivedPush (TopCat.ofHom (modelCylinderMap eK eX f)))
    (ambientRelativeInterval X Z eX) (ambientRelativeInterval K W eK)
    αF αG (canonicalCoreRelativeUnderlying X Z eX) (canonicalCoreRelativeUnderlying K W eK)
    (ambientModelRelativeIntervalBaseChangeIso eK eX f)

/-- A relative proper-image comparison remains an isomorphism after the
final interval shift. This only uses the pushforward's specified shift. -/
def coreRelativeShiftedSquareIso {K X W Z : TestSpace}
    (eK : unitInterval × K.top ≃ₜ W.top) (eX : unitInterval × X.top ≃ₜ Z.top)
    (F : TestCategory K.top ⥤ TestCategory X.top)
    (G : TestCategory W.top ⥤ TestCategory Z.top) [G.CommShift ℤ]
    (β : F ⋙ canonicalCoreRelative X Z eX ≅ canonicalCoreRelative K W eK ⋙ G) :
    F ⋙ coreRelativeShifted X Z eX ≅ coreRelativeShifted K W eK ⋙ G :=
  Functor.isoWhiskerLeft F (coreRelativeShiftedIso X Z eX) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight β (shiftFunctor (TestCategory Z.top) (1 : ℤ)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (canonicalCoreRelative K W eK) (G.commShiftIso (1 : ℤ)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coreRelativeShiftedIso K W eK).symm G

section Normalized

variable (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  (d : ℤ) (v : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top)
  (vi : ∀ n : ℕ, (v n).obj ≅ realConstantComplex (TestSpace.closedBall n).top)
  (hc : ∀ (n : ℕ) (r : ℤ), r ≠ d - n →
    IsZero (dualCohomology (TestSpace.closedBall n).top (D (TestSpace.closedBall n)) (v n) r))
  (hI : ∀ n : ℕ, Nonempty
    (onBallInterior n (dualCohomology (TestSpace.closedBall n).top
        (D (TestSpace.closedBall n)) (v n) (d - n)) ≅
      onBallInterior n (realConstant (TestSpace.closedBall n).top)))
  (hB : ∀ (n : ℕ) (x : (TestSpace.closedBall n).top), x.val ∈ Metric.sphere 0 1 →
    IsZero (sheafStalk (TestSpace.closedBall n).top
      (dualCohomology (TestSpace.closedBall n).top (D (TestSpace.closedBall n)) (v n) (d - n)) x))

/-- The normalized source-model comparison lives in the literal full core. -/
def coreDualBallModelIso (n : ℕ) :
    (coreRelativeShifted (TestSpace.closedBall n) (TestSpace.closedBall (n + 1))
      (intervalBallHomeomorph n)).obj ((D (TestSpace.closedBall n)).obj (v n)) ≅
        (D (TestSpace.closedBall (n + 1))).obj (v (n + 1)) :=
  (testInclusion (TestSpace.closedBall (n + 1)).top).preimageIso
    ((coreRelativeShiftedUnderlying _ _ _).app _ ≪≫
      BallPrism.normalizedDualBallModelIso n d (fun m => D (TestSpace.closedBall m)) v hc hI hB)

/-- The source-model ordinary cylinder takes the pinned constant to the
pinned constant on the next ball, with no choice of coefficient scalar. -/
def coreBallCylinderConstantIso (n : ℕ) :
    (coreCylinder (TestSpace.closedBall n) (TestSpace.closedBall (n + 1))
      (intervalBallHomeomorph n) (cylinderCore_preserves _ _ _)).obj (v n) ≅ v (n + 1) :=
  corePullbackConstantIso _ _ (TopCat.ofHom (cylinderProjection (intervalBallHomeomorph n)))
    _ (Iso.refl _) (v n) (v (n + 1)) (vi n) (vi (n + 1))

/-- The actual shifted relative interval and the duality-defined right
adjoint have the same normal form on every dual proper ball image. -/
def dualBallImageNormalForm
    (F : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)), ExactDualityFunctor (D X) (D Y))
    (αF : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
      (F X Y f).functor ⋙ testInclusion Y.top ≅
        testInclusion X.top ⋙ derivedPush (TopCat.ofHom f))
    (X Z : TestSpace) (eX : unitInterval × X.top ≃ₜ Z.top)
    (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)) :
    (coreRelativeShifted X Z eX).obj
        ((D X).obj ((F (TestSpace.closedBall n) X f).functor.obj (v n))) ≅
      (DualBaseChange.conjugate (parentDuality (D X)) (parentDuality (D Z))
        (coreCylinder X Z eX (cylinderCore_preserves X Z eX))).obj
        ((D X).obj ((F (TestSpace.closedBall n) X f).functor.obj (v n))) := by
  let K := TestSpace.closedBall n
  let W := TestSpace.closedBall (n + 1)
  let eK := intervalBallHomeomorph n
  letI : CompactSpace K.top :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  let g := modelCylinderMap eK eX f
  let Ff := F K X f
  let Fg := F W Z g
  letI := Fg.commShift
  exact DualBaseChange.dualImageNormalForm (parentFunctor Ff.toDualityFunctor)
    (parentFunctor Fg.toDualityFunctor)
    (coreCylinder K W eK (cylinderCore_preserves K W eK))
    (coreRelativeShifted K W eK)
    (coreCylinder X Z eX (cylinderCore_preserves X Z eX))
    (coreRelativeShifted X Z eX)
    (coreModelCylinderBaseChangeIso eK eX f Ff.functor Fg.functor (αF K X f) (αF W Z g))
    (coreRelativeShiftedSquareIso eK eX Ff.functor Fg.functor
      (coreModelRelativeIntervalBaseChangeIso eK eX f Ff.functor Fg.functor
        (αF K X f) (αF W Z g)))
    (v n) (v (n + 1)) (coreBallCylinderConstantIso v vi n)
    (coreDualBallModelIso D d v hc hI hB n)

end Normalized
end
end Submission.Obl.hs304_compact_cylinder_neutral
