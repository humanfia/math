import Submission.Obl.hs304_compact_source_duality.Stages

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_duality

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_duality.Stages

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Field assembly, keeping all geometric and quotient data on the same system. -/
def assemble {j : ℕ} (S : System j) (N : Models S) (P : CompactImages S)
    (H : WittHomotopy S P) : Geometry j where
  duality := S.duality
  exact := S.exact
  linear := S.linear
  push X Y f := (P.push X Y f).toDualityFunctor
  underlyingPush := P.underlyingPush
  pushAdditive X Y f := (P.push X Y f).additive
  pushShift X Y f := (P.push X Y f).commShift
  pushDistinguished X Y f := (P.push X Y f).distinguished
  comparisonShift X Y f := (P.push X Y f).comparisonShift
  identityComparison := P.identityComparison
  compositionComparison := P.compositionComparison
  wittPush := H.wittPush
  wittPush_class := H.wittPush_class
  pushIdentity := H.pushIdentity
  pushComposition := H.pushComposition
  pushHomotopy := H.pushHomotopy
  localData := S.localData
  localTheory := S.localTheory
  orientationTransport := S.orientationTransport
  inclusionDuality := S.inclusionDuality
  inclusionUnderlying := S.inclusionUnderlying
  inclusionProper := P.inclusionProper
  openAdjunction := P.openAdjunction
  pointObject := N.pointObject
  pointObjectIso := N.pointObjectIso
  pointDual := N.pointDual
  ballObject := N.ballObject
  ballObjectIso := N.ballObjectIso
  ballOtherCohomology := N.ballOtherCohomology
  ballInteriorCohomology := N.ballInteriorCohomology
  ballBoundaryCohomology := N.ballBoundaryCohomology
  orientation := N.orientation
  orientationIso := N.orientationIso

end

end Submission.Obl.hs304_compact_source_duality
