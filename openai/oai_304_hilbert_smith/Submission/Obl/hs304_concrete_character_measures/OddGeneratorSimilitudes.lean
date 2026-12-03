import Submission.Obl.hs304_concrete_character_measures.NativeGeneratorSimilitudes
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

local instance nativeOddDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativeOddSheafLinear (Z : TopCat.{0}) : Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance nativeOddLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeOddRetracts {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsStableUnderRetracts := L.retracts
local instance nativeOddT2 (Z : TestSpace) : T2Space Z.top := testT2 Z

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))

local instance nativeOddAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance nativeOddContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction
local instance nativeOddMetrizable : MetrizableSpace (OnePoint C.W) := C.metrizable
local instance nativeOddPlane : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance nativeOddOrbit : IsIso C.orbitUnit := GeometricIsomorphisms.orbitUnit_isIso C
local instance nativeOddKappa : IsIso (C.kappa T X t) := GeometricIsomorphisms.kappa_isIso T C X t

/-- Odd primary order removes the negative sign for an actual full
cohomological similitude of the native generator. -/
theorem nativeGenerator_preserves_of_odd_similitude (hodd : Odd p) (q : ℤ) (c : ℝ)
    (hgen : (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t)) =
      c • (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
          (spectralForm T C X t).pairing.hom) :
    (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t)) =
      (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
          (spectralForm T C X t).pairing.hom := by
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
  have h := properLocalGenerator_preserves_of_odd_similitude
    (X := OnePoint C.W) (TopCat.ofHom t) (puncturedInclusion C X t)
    (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
    hodd (parentForm D A) (nativeProperIso T C X t) q c hg hs
    (fun r m => T.localTheory.linear (puncture X (t C.infinity)) A.obj A.obj r m)

  exact (congrArg φ (nativeProperGenerator_eq T C X t)).symm.trans h

end
end Submission.Obl.hs304_concrete_character_measures
