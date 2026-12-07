-- Continued from this LOT tree, o166/x1296, revision f22088e6f6e90a4b1c6e85c8d00b480922632269
-- Source: Submission/Obl/hs304_concrete_character_measures/NativeGeneratorCohomology.lean; earlier source credits retained.
import Submission.Obl.hs304_concrete_character_measures.CharacterCohomologyOrthogonality
import Submission.Obl.hs304_concrete_character_measures.NativeCohomologyOrthogonality
import Submission.Obl.hs304_concrete_character_measures.GeometricIsomorphisms
import Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance generatorCohomologyDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance generatorCohomologyLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance generatorCohomologyRetracts {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsStableUnderRetracts := L.retracts
local instance generatorCohomologyT2 (X : TestSpace) : T2Space X.top := testT2 X

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))

local instance generatorCohomologyAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance generatorCohomologyContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) :=
  C.continuousCompactAction
local instance generatorCohomologyMetrizable : MetrizableSpace (OnePoint C.W) := C.metrizable
local instance generatorCohomologyPlane : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance generatorCohomologyOrbit : IsIso C.orbitUnit :=
  GeometricIsomorphisms.orbitUnit_isIso C
local instance generatorCohomologyKappa : IsIso (C.kappa T X t) :=
  GeometricIsomorphisms.kappa_isIso T C X t

/-- Full evaluated generator pairing preservation suffices for the literal
native character projector. Scalar unitarity and the actual cofan are proved. -/
theorem nativeProjector_cohomology_cross_of_generator (q : ℤ)
    (hgen : (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
      ((localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t))) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        ((localInclusion (T.localData (puncture X (t C.infinity)))).map
          (spectralForm T C X t).pairing.hom))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
      ((localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeProjector T C X t E ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map
            (𝟙 _ - nativeProjector T C X t E))) = 0 := by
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
  have h := properLocalProjector_cohomology_cross
    (X := OnePoint C.W) (TopCat.ofHom t) (puncturedInclusion C X t)
    (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
    (parentForm D A) (nativeProperIso T C X t) (Chart.complexRoot '' E) q hg (fun a => hs a.val)
  have hp := (nativeProperProjector_eq T C X t (Chart.complexRoot '' E)).trans
    (nativeProjector_eq T C X t E).symm
  have hh := congrArg (fun m : A.obj ⟶ A.obj =>
    H.map (m ≫ A.pairing.hom ≫ D.map (𝟙 _ - m))) hp
  exact hh.symm.trans h

variable (hgen : ∀ q : ℤ,
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
      ((localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t))) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        ((localInclusion (T.localData (puncture X (t C.infinity)))).map
          (spectralForm T C X t).pairing.hom))

include hgen

/-- Actual evaluated generator pairing preservation supplies the evaluated
adjoint identity for every pinned native character projector. -/
theorem nativeAdjointEvaluation_projector_of_generator_cohomology
    (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t)
      ((parentForm (T.localTheory.duality (puncture X (t C.infinity)))
        (spectralForm T C X t)).adjoint (nativeProjector T C X t E)) =
    nativeAdjointEvaluation T (puncture X (t C.infinity)) (spectralForm T C X t)
      (nativeProjector T C X t E) :=
  nativeAdjointEvaluation_selfAdjoint_of_cohomology_cross T (puncture X (t C.infinity))
    (spectralForm T C X t) (nativeProjector T C X t E)
    (fun q => nativeProjector_cohomology_cross_of_generator T C X t q (hgen q) E)

/-- The literal native adjoint defect is nilpotent under the same full
cohomological generator pairing condition. -/
theorem nativeProjector_adjoint_defect_nilpotent_of_generator_cohomology
    (E : Set (CommGroup.primaryComponent Circle p)) :
    IsNilpotent (R := End (spectralForm T C X t).obj)
      (Sub.sub (α := End (spectralForm T C X t).obj)
        (End.of (nativeProjector T C X t E))
        (End.of ((parentForm (T.localTheory.duality (puncture X (t C.infinity)))
          (spectralForm T C X t)).adjoint (nativeProjector T C X t E)))) :=
  nativeAdjoint_defect_nilpotent_of_cohomology_cross T (puncture X (t C.infinity))
    (spectralForm T C X t) (nativeProjector T C X t E)
    (fun q => nativeProjector_cohomology_cross_of_generator T C X t q (hgen q) E)

end
end Submission.Obl.hs304_concrete_character_measures
