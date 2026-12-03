import Submission.Obl.hs304_concrete_character_measures.CharacterSimilitudes
import Submission.Obl.hs304_concrete_character_measures.GeneratorMeasureReduction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterLattice
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeSimDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativeSimSheafLinear (Z : TopCat.{0}) : Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance nativeSimLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeSimRetracts {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsStableUnderRetracts := L.retracts
local instance nativeSimT2 (Z : TestSpace) : T2Space Z.top := testT2 Z

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))

local instance nativeSimAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance nativeSimContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction
local instance nativeSimMetrizable : MetrizableSpace (OnePoint C.W) := C.metrizable
local instance nativeSimPlane : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance nativeSimOrbit : IsIso C.orbitUnit := GeometricIsomorphisms.orbitUnit_isIso C
local instance nativeSimKappa : IsIso (C.kappa T X t) := GeometricIsomorphisms.kappa_isIso T C X t

/-- For the actual native generator and its actual dual, any full
cohomological real similitude has factor whose square is one, unless the
entire evaluated pairing vanishes. Scalar unitarity and resolvents are
proved from the actual coefficient model. -/
theorem nativeGenerator_similitude_sign (q : ℤ) (c : ℝ)
    (hgen : (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t)) =
      c • (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
          (spectralForm T C X t).pairing.hom) :
    c * c = 1 ∨ (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        (spectralForm T C X t).pairing.hom = 0 := by
  let D := T.localTheory.duality (puncture X (t C.infinity))
  letI : (parentDuality D).functor.Additive := D.additive
  let A := spectralForm T C X t
  let H := localInclusion (T.localData (puncture X (t C.infinity))) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q
  let φ (m : A.obj ⟶ A.obj) := H.map (m ≫ A.pairing.hom ≫ D.map m)
  have hg := (congrArg φ (nativeProperGenerator_eq T C X t)).trans hgen
  have hs (a : PowerRoot ℂ p) :=
    (congrArg φ (nativeProperScalar_eq T C X t a)).trans
      (congrArg H.map (nativeOrbitEnd_scalar_preserves T C X t a))
  exact properLocalGenerator_similitude_sq_eq_one_or_pairing_zero
    (X := OnePoint C.W) (TopCat.ofHom t) (puncturedInclusion C X t)
    (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
    (parentForm D A) (nativeProperIso T C X t) q c hg hs
    (fun r m => T.localTheory.linear (puncture X (t C.infinity)) A.obj A.obj r m)

end
end Submission.Obl.hs304_concrete_character_measures
