-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/GermCohomologyMeasure.lean.
-- Retained the fixed-form germ transport adapter; the ordinary-cohomology
-- evaluation and measure declarations are omitted. Namespace, own-module imports
-- and local-instance names are adapted to this owned packet.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.MappedWeakMeasure
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakNativeCovariance
import Submission.Obl.hs304_concrete_character_measures.Evaluated.NativeRationalLinear
import Submission.Lib.HS304CharacterGeometry.Localization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Corrected germ measures in the fixed global integral native Witt carrier. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance germCohomologyMeasureLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance germCohomologyMeasureLocal2 (X : TopCat.{0}) : Linear ℚ (RealSheaf X) := realSheafRationalLinear X
local instance germCohomologyMeasureLocal3 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance germCohomologyMeasureLocal4 {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
  (L : LocalizedTheory T X U) [(supportIn T X U).IsTriangulated] (G : L.Germs)
  (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)

/-- The actual germ interface supplies exactly the fixed-form transport data. -/
def germProjectorTransport :
    ProjectorTransport
      (parentForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A))
      (parentForm L.duality (L.projection.toDualityFunctor.mapForm A)) where
  map := {
    toFun := G.hom b hb A.obj A.obj
    map_one' := G.identity b hb A.obj
    map_mul' := fun e f => G.composition b hb A.obj A.obj A.obj f e
    map_zero' := (G.hom b hb A.obj A.obj).map_zero
    map_add' := (G.hom b hb A.obj A.obj).map_add }
  selfAdjoint e he := G.selfAdjoint b hb A e he
  isometry u := G.isometry b hb A u


end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
