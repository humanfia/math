-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1137, commit 921bc511 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/NativeGeneratorComparison.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOrbitTranslation
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedInvariantComposition
import Submission.Lib.HS304CharacterGeometry

/-! The literal generator through the fixed orbit-to-test comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance generatorComparisonDerived (Z : TopCat.{0}) :
    HasDerivedCategory (CoeffSheaf ℝ Z) := derivedChoice Z
local instance generatorComparisonCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance generatorComparisonLocalTriangulated {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance generatorComparisonAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance generatorComparisonContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) :=
  C.continuousCompactAction

/-- The exact sheaf morphism displayed in the frozen pinning equation. -/
def literalRealOrbitGenerator : End C.orbitCoefficient :=
  (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)).hom ≫
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)).map
      (orbitGenerator (p := p) (X := OnePoint C.W)) ≫
    (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)).inv

/-- Inverse translation on the compactified chart, over the actual test map. -/
theorem orbitInverseTranslation_testMap_over (X : TestSpace) (t : C(C.Orbit, X.top)) :
    TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)) ≫
        TopCat.ofHom (t.comp C.orbitMap) = TopCat.ofHom (t.comp C.orbitMap) := by
  have h := congrArg (fun k : TopCat.of (OnePoint C.W) ⟶ TopCat.of C.Orbit =>
    k ≫ TopCat.ofHom t) (orbitInverseTranslation_over (p := p) (X := OnePoint C.W))
  exact h

/-- The actual canonical invariant-source action after the map to the test. -/
def testOrbitTranslation (X : TestSpace) (t : C(C.Orbit, X.top)) :
    End ((derivedPush (TopCat.ofHom (t.comp C.orbitMap))).obj
      (Chart.coefficient (TopCat.of (OnePoint C.W)))) :=
  derivedInvariantPushEnd ℝ (TopCat.ofHom (t.comp C.orbitMap))
    (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W)))
    (orbitInverseTranslation_testMap_over C X t)
    (canonicalConstantDerivedPush ℝ realComplexPlaneModule
      (TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W))))

/-- The fixed orbit-to-test comparison intertwines the displayed sheaf
generator and the literal canonical derived inverse translation. -/
theorem orbitComparison_literalRealOrbitGenerator
    (X : TestSpace) (t : C(C.Orbit, X.top)) :
    (derivedPush (TopCat.ofHom t)).map
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
          (literalRealOrbitGenerator C)) ≫ C.orbitComparison X t =
      C.orbitComparison X t ≫ testOrbitTranslation C X t := by
  let q := TopCat.ofHom C.orbitMap
  let g := TopCat.ofHom (orbitInverseTranslation (p := p) (X := OnePoint C.W))
  let f := TopCat.ofHom t
  let A := Chart.coefficient (TopCat.of (OnePoint C.W))
  let a := canonicalConstantDerivedPush ℝ realComplexPlaneModule g
  let hq : g ≫ q = q := orbitInverseTranslation_over (p := p) (X := OnePoint C.W)
  have hunit :
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
          (literalRealOrbitGenerator C) ≫ C.orbitUnit =
        C.orbitUnit ≫ derivedInvariantPushEnd ℝ q g hq a :=
    canonicalRealOrbitGenerator_derivedPushUnit (p := p) (X := OnePoint C.W)
  exact derivedInvariantPushEnd_intertwine_postcomp ℝ q g hq f a C.orbitUnit
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
      (literalRealOrbitGenerator C)) hunit

/-- The exact generator after restriction to the punctured test. -/
def restrictedLiteralGenerator (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top)) :=
  (restriction T X (t C.infinity)).map
    ((derivedPush (TopCat.ofHom t)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
        (literalRealOrbitGenerator C)))

/-- The same restriction applied to the actual invariant-source action. -/
def restrictedTestOrbitTranslation (T : Geometry j) (X : TestSpace)
    (t : C(C.Orbit, X.top)) :=
  (restriction T X (t C.infinity)).map (testOrbitTranslation C X t)

/-- The fixed restricted orbit comparison retains the literal generator
intertwining, before the collapse comparison. -/
theorem restrictedOrbitComparison_literalRealOrbitGenerator
    (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top)) :
    restrictedLiteralGenerator C T X t ≫
        (restriction T X (t C.infinity)).map (C.orbitComparison X t) =
      (restriction T X (t C.infinity)).map (C.orbitComparison X t) ≫
        restrictedTestOrbitTranslation C T X t := by
  simpa only [Functor.map_comp, restrictedLiteralGenerator,
    restrictedTestOrbitTranslation] using
    congrArg ((restriction T X (t C.infinity)).map)
      (orbitComparison_literalRealOrbitGenerator C X t)

/-- The actual inverse translation on the collapsed ambient model. -/
def collapsedLiteralGenerator (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (C.kappa T X t)] :=
  inv (C.kappa T X t) ≫ restrictedTestOrbitTranslation C T X t ≫ C.kappa T X t

/-- Every part of the prescribed model comparison intertwines the exact
generator, with the fixed collapse comparison retained in the target map. -/
theorem modelComparison_literalRealOrbitGenerator
    (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (C.kappa T X t)] :
    restrictedLiteralGenerator C T X t ≫ C.modelComparison T X t =
      C.modelComparison T X t ≫ collapsedLiteralGenerator C T X t := by
  dsimp only [Chart.modelComparison, collapsedLiteralGenerator]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  exact (reassoc_of% (restrictedOrbitComparison_literalRealOrbitGenerator C T X t))
    (C.kappa T X t)

/-- In the fixed collapsed coefficient presentation, the endomorphism
pinned in the frozen theorem is precisely the canonical inverse translation. -/
theorem pinnedGenerator_ambient_total
    (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (u : End (spectralForm T C X t).obj)
    (hu : (localInclusion (T.localData (puncture X (t C.infinity)))).map u =
      (orbitToNativeIso T C X t).inv ≫ restrictedLiteralGenerator C T X t ≫
        (orbitToNativeIso T C X t).hom) :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map u ≫
        (totalAmbientIso T C X t).hom =
      (totalAmbientIso T C X t).hom ≫ collapsedLiteralGenerator C T X t := by
  haveI := modelComparison_isIso T C X t
  rw [hu]
  dsimp only [orbitToNativeIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, asIso_hom, asIso_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (modelComparison_literalRealOrbitGenerator C T X t)]
  simp only [IsIso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
