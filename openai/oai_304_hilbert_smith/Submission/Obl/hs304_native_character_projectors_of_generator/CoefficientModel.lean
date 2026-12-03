-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/CoefficientModel.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/CoefficientModel.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.CanonicalCoefficientNaturality
import Submission.Obl.hs304_native_character_projectors_of_generator.SpectralCircle
import Submission.Obl.hs304_native_character_projectors_of_generator.RestrictionComparison

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_native_character_projectors_of_generator
namespace CoefficientModel

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance coefficientModelDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance coefficientModelLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

abbrev coefficientModule := Submission.Lib.HS304SheafCharacters.realComplexPlaneModule

def constantEnd (Z : TopCat.{0}) (m : coefficientModule ⟶ coefficientModule) :
    Chart.coefficient Z ⟶ Chart.coefficient Z :=
  (constantComplexFunctor Z).map m

/-- The literal ordinary orbit-coefficient map. -/
def orbitCoefficientEnd {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (m : coefficientModule ⟶ coefficientModule) : C.orbitCoefficient ⟶ C.orbitCoefficient :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom C.orbitMap)).map
    ((constantSheaf (Opens.grothendieckTopology (OnePoint C.W)) (ModuleCat.{0} ℝ)).map m)

/-- The exact collapse map respects every coefficient map. -/
theorem collapseComparison_naturality {j p : ℕ} [Fact p.Prime]
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    (m : coefficientModule ⟶ coefficientModule) :
    (derivedPush (TopCat.ofHom (t.comp C.orbitMap))).map
        (constantEnd (TopCat.of (OnePoint C.W)) m) ≫ C.collapseComparison X t =
      C.collapseComparison X t ≫ (derivedPush (TopCat.ofHom (C.testMap X t))).map
        (constantEnd (TestSpace.sphere (2 * j + 3)).top m) := by
  let c := TopCat.ofHom C.collapse
  let f := TopCat.ofHom (t.comp C.orbitMap)
  let F := derivedPush f
  let η := derivedPushforwardCompIso ℝ c f
  have hc := canonicalConstantDerivedPush_naturality ℝ c m
  change constantEnd (TopCat.of (OnePoint C.W)) m ≫
      Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ coefficientModule c =
    Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ coefficientModule c ≫
      (derivedPush c).map (constantEnd (TestSpace.sphere (2 * j + 3)).top m) at hc
  have hη := η.inv.naturality (constantEnd (TestSpace.sphere (2 * j + 3)).top m)
  change F.map ((derivedPush c).map (constantEnd (TestSpace.sphere (2 * j + 3)).top m)) ≫
      η.inv.app _ = η.inv.app _ ≫
        (derivedPush (TopCat.ofHom (C.testMap X t))).map
          (constantEnd (TestSpace.sphere (2 * j + 3)).top m) at hη
  dsimp only [Chart.collapseComparison]
  rw [← Category.assoc, ← F.map_comp, hc, F.map_comp, Category.assoc, hη]
  simp only [Category.assoc]
  rfl

/-- The actual orbit unit and actual derived composition comparison are
natural in the same coefficient map. -/
theorem orbitComparison_naturality {j p : ℕ} [Fact p.Prime]
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    (m : coefficientModule ⟶ coefficientModule) :
    (derivedPush (TopCat.ofHom t)).map
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
          (orbitCoefficientEnd C m)) ≫ C.orbitComparison X t =
      C.orbitComparison X t ≫ (derivedPush (TopCat.ofHom (t.comp C.orbitMap))).map
        (constantEnd (TopCat.of (OnePoint C.W)) m) := by
  let q := TopCat.ofHom C.orbitMap
  let F := derivedPush (TopCat.ofHom t)
  let η := derivedPushforwardCompIso ℝ q (TopCat.ofHom t)
  have hq := canonicalDegreeZeroPushUnit_naturality ℝ q
    ((constantSheaf (Opens.grothendieckTopology (OnePoint C.W)) (ModuleCat.{0} ℝ)).map m)
  change C.orbitUnit ≫ (derivedPush q).map (constantEnd (TopCat.of (OnePoint C.W)) m) =
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
      (orbitCoefficientEnd C m) ≫ C.orbitUnit at hq
  have hη := η.inv.naturality (constantEnd (TopCat.of (OnePoint C.W)) m)
  change F.map ((derivedPush q).map (constantEnd (TopCat.of (OnePoint C.W)) m)) ≫
      η.inv.app _ = η.inv.app _ ≫
        (derivedPush (TopCat.ofHom (t.comp C.orbitMap))).map
          (constantEnd (TopCat.of (OnePoint C.W)) m) at hη
  dsimp only [Chart.orbitComparison]
  rw [← Category.assoc, ← F.map_comp, ← hq, F.map_comp, Category.assoc, hη]
  simp only [Category.assoc]
  rfl

/-- The exact ambient orbit coefficient endomorphism after proper image
and punctured restriction. -/
def orbitEnd {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) (m : coefficientModule ⟶ coefficientModule) :=
  (restriction T X (t C.infinity)).map
    ((derivedPush (TopCat.ofHom t)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
        (orbitCoefficientEnd C m)))

/-- Every constituent of the fixed punctured model comparison respects
coefficient multiplication. -/
theorem modelComparison_naturality {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    (m : coefficientModule ⟶ coefficientModule) :
    orbitEnd T C X t m ≫ C.modelComparison T X t =
      C.modelComparison T X t ≫ (restriction T X (t C.infinity)).map
        ((derivedPush (TopCat.ofHom (C.testMap X t))).map
          (constantEnd (TestSpace.sphere (2 * j + 3)).top m)) := by
  let G := restriction T X (t C.infinity)
  have ho := orbitComparison_naturality C X t m
  have hc := collapseComparison_naturality C X t m
  dsimp only [orbitEnd, Chart.modelComparison, Chart.kappa]
  rw [← Category.assoc, ← G.map_comp, ho, G.map_comp, Category.assoc,
    ← G.map_comp, hc, G.map_comp]
  simp only [Category.assoc]
  rfl

/-- Under the literal orbit-to-native comparison, the actual orbit
coefficient scalar is the specified native spectral-circle isometry. -/
theorem orbitToNativeIso_circle {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) (z : Circle)
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :
    orbitEnd T C X t (complexPlaneScalarMap (z : ℂ)) ≫ (orbitToNativeIso T C X t).hom =
      (orbitToNativeIso T C X t).hom ≫
        (localInclusion (T.localData (puncture X (t C.infinity)))).map
          (spectralCircleIsometry T C X t z).iso.hom := by
  have hm := modelComparison_naturality T C X t (complexPlaneScalarMap (z : ℂ))
  have hs := totalAmbientIso_circle T C X t z
  apply (cancel_mono (totalAmbientIso T C X t).hom).mp
  simp only [orbitToNativeIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [hs]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact hm

/-- The conjugated orbit scalar is exactly the ambient hom of the actual
native spectral isometry. -/
theorem spectralCircleIsometry_map_eq {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) (z : Circle)
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        (spectralCircleIsometry T C X t z).iso.hom =
      (orbitToNativeIso T C X t).inv ≫ orbitEnd T C X t (complexPlaneScalarMap (z : ℂ)) ≫
        (orbitToNativeIso T C X t).hom := by
  apply (cancel_epi (orbitToNativeIso T C X t).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact (orbitToNativeIso_circle T C X t z).symm

/-- The fixed orbit scalar, lifted through the actual full inclusion,
preserves the native spectral form. -/
theorem nativeOrbitScalar_preserves {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) (z : Circle)
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :
    let J := localInclusion (T.localData (puncture X (t C.infinity)))
    let u := J.preimage ((orbitToNativeIso T C X t).inv ≫
      orbitEnd T C X t (complexPlaneScalarMap (z : ℂ)) ≫ (orbitToNativeIso T C X t).hom)
    u ≫ (spectralForm T C X t).pairing.hom ≫
        (T.localTheory.duality (puncture X (t C.infinity))).map u =
      (spectralForm T C X t).pairing.hom := by
  let J := localInclusion (T.localData (puncture X (t C.infinity)))
  let u := J.preimage ((orbitToNativeIso T C X t).inv ≫
    orbitEnd T C X t (complexPlaneScalarMap (z : ℂ)) ≫ (orbitToNativeIso T C X t).hom)
  have hu : u = (spectralCircleIsometry T C X t z).iso.hom := by
    apply J.map_injective
    change J.map (J.preimage _) = _
    rw [J.map_preimage]
    exact (spectralCircleIsometry_map_eq T C X t z).symm
  change u ≫ (spectralForm T C X t).pairing.hom ≫
    (T.localTheory.duality (puncture X (t C.infinity))).map u =
      (spectralForm T C X t).pairing.hom
  rw [hu]
  exact (spectralCircleIsometry T C X t z).preserves

end
end CoefficientModel
end Submission.Obl.hs304_native_character_projectors_of_generator
