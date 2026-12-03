-- Adapted from: here:o166
-- The elementary-duality wrappers follow o166/x0611 f903bd7,
-- Submission/Obl/hs304_concrete_character_measures/FormClassMap.lean.
-- The canonical collapse comparison follows the construction shared by
-- o166/x0611 at b4875f7, CollapseComparison.lean, using the actual derived unit.
import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Lib.HS304CategoricalForms.SpectralMeasure
import Submission.Lib.HS304SheafCharacters.RealCharacterSheaf
import Submission.Lib.HS304SheafCharacters.SheafCharacterProjectors
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304CharacterGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance (X : TestSpace) : T2Space X.top := testT2 X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- Forget only the translation data of the fixed geometric duality. -/
def elementaryDuality {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : HS304SheafWitt.Duality C) : HS304CategoricalForms.Duality C where
  functor := D.functor
  bidual := D.bidual
  coherence := D.coherence

/-- The same symmetric form in the elementary form presentation. -/
def elementaryForm {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : HS304SheafWitt.Duality C) (A : D.Form) : (elementaryDuality D).Form :=
  ⟨A.obj, A.pairing, A.symmetric⟩

/-- The actual orthogonal coefficient plane of the given sphere orientation. -/
def spherePlane {j : ℕ} (T : Geometry j) :
    (T.duality (TestSpace.sphere (2 * j + 3))).Form := by
  let D := T.duality (TestSpace.sphere (2 * j + 3))
  letI : (elementaryDuality D).functor.Additive := D.additive
  let A := (elementaryForm D T.orientation).orthogonalSum (elementaryForm D T.orientation)
  exact ⟨A.obj, A.pairing, A.symmetric⟩

/-- The real axis in the actual complex coefficient plane. -/
def realAxis : ModuleCat.of ℝ ℝ ⟶ HS304SheafCharacters.realComplexPlaneModule :=
  ModuleCat.ofHom Complex.ofRealLI.toLinearMap

/-- The imaginary axis in the actual complex coefficient plane. -/
def imaginaryAxis : ModuleCat.of ℝ ℝ ⟶ HS304SheafCharacters.realComplexPlaneModule :=
  ModuleCat.ofHom (Complex.I • Complex.ofRealLI.toLinearMap)

/-- The coefficient map is fixed by the two actual axes and orientationIso. -/
def planeCoefficientMap {j : ℕ} (T : Geometry j) :
    (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj (spherePlane T).obj ⟶
      (constantComplexFunctor (TestSpace.sphere (2 * j + 3)).top).obj
        HS304SheafCharacters.realComplexPlaneModule :=
  (testInclusion _).map biprod.fst ≫ T.orientationIso.hom ≫
      (constantComplexFunctor _).map realAxis +
    (testInclusion _).map biprod.snd ≫ T.orientationIso.hom ≫
      (constantComplexFunctor _).map imaginaryAxis

/-- The exact pushed coefficient-plane form, before puncturing. -/
def totalForm {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : (T.duality X).Form :=
  (T.push (TestSpace.sphere (2 * j + 3)) X (C.testMap X t)).mapForm (spherePlane T)

/-- Restrict a core form through the specified inclusion and local duality. -/
def restrictedForm {j : ℕ} (T : Geometry j) (X : TestSpace) (b : X.top)
    (A : (T.duality X).Form) : (T.localTheory.duality (puncture X b)).Form :=
  (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)).toDualityFunctor.mapForm
      ((T.inclusionDuality X).toDualityFunctor.mapForm A)

/-- The specified ambient restriction, pinned by its cochain comparison. -/
def restriction {j : ℕ} (T : Geometry j) (X : TestSpace) (b : X.top) :
    Ambient X.top ⥤ Ambient (puncture X b).top :=
  (T.localTheory.ambientRestriction X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)).functor

/-- Ambient comparison for the exact restricted native form. -/
def restrictedAmbientIso {j : ℕ} (T : Geometry j) (X : TestSpace) (b : X.top)
    (A : (T.duality X).Form) :
    (localInclusion (T.localData (puncture X b))).obj (restrictedForm T X b A).obj ≅
      (restriction T X b).obj ((testInclusion X.top).obj A.obj) :=
  (T.localTheory.restrictionUnderlying X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)).app ((T.inclusionDuality X).functor.obj A.obj) ≪≫
      (restriction T X b).mapIso
        ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app A.obj))

namespace Chart

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction

/-- Mathlib's real constant coefficient plane in degree zero. -/
def coefficient (Z : TopCat.{0}) : Ambient Z :=
  (constantComplexFunctor Z).obj HS304SheafCharacters.realComplexPlaneModule

/-- The actual canonical real orbit coefficient sheaf. -/
def orbitCoefficient : RealSheaf (TopCat.of C.Orbit) :=
  HS304SheafCharacters.canonicalRealOrbitCoefficientSheaf (p := p) (X := OnePoint C.W)

/-- The actual derived-functor unit at the coefficient plane. -/
def orbitUnit :
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient ⟶
      (derivedPush (TopCat.ofHom C.orbitMap)).obj (coefficient (TopCat.of (OnePoint C.W))) :=
  HS304TestTopology.canonicalDegreeZeroPushUnit ℝ (TopCat.ofHom C.orbitMap)
    (HS304TestTopology.constantModuleSheaf ℝ HS304SheafCharacters.realComplexPlaneModule
      (TopCat.of (OnePoint C.W)))

/-- Circle roots are sent to their exact complex eigenvalues. -/
def complexRoot (z : CommGroup.primaryComponent Circle p) : HS304SheafCharacters.PowerRoot ℂ p :=
  ⟨((z : Circle) : ℂ), by
    obtain ⟨k, hk⟩ := z.property
    exact ⟨k, by simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun a : Circle => (a : ℂ)) hk⟩⟩

/-- The orbit sheaf projector selecting precisely the indicated characters. -/
def orbitProjector (E : Set (CommGroup.primaryComponent Circle p)) :
    C.orbitCoefficient ⟶ C.orbitCoefficient :=
  (HS304SheafCharacters.canonicalRealOrbitCoefficientSheafIso
      (p := p) (X := OnePoint C.W)).hom ≫
    (HS304SheafCharacters.moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)).map
      (HS304SheafCharacters.sheafCharacterProjector
        (HS304SheafCharacters.orbitCoefficientSheaf (p := p) (X := OnePoint C.W))
        HS304SheafCharacters.orbitGenerator p (Fact.out : p.Prime).pos
        HS304SheafCharacters.orbitCoefficientStalk_locally_periodic (complexRoot '' E)) ≫
    (HS304SheafCharacters.canonicalRealOrbitCoefficientSheafIso
      (p := p) (X := OnePoint C.W)).inv

/-- The actual direct image of the orbit coefficient sheaf on a test target. -/
def orbitObject (X : TestSpace) (t : C(C.Orbit, X.top)) : Ambient X.top :=
  (derivedPush (TopCat.ofHom t)).obj
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient)

/-- The comparison uses the actual orbit unit and actual composition iso. -/
def orbitComparison (X : TestSpace) (t : C(C.Orbit, X.top)) :
    C.orbitObject X t ⟶
      (derivedPush (TopCat.ofHom (t.comp C.orbitMap))).obj
        (coefficient (TopCat.of (OnePoint C.W))) :=
  (derivedPush (TopCat.ofHom t)).map C.orbitUnit ≫
    (HS304DerivedSheaves.derivedPushforwardCompIso ℝ
      (TopCat.ofHom C.orbitMap) (TopCat.ofHom t)).inv.app
        (coefficient (TopCat.of (OnePoint C.W)))

/-- The fixed collapse morphism, before restriction to the punctured target. -/
def collapseComparison (X : TestSpace) (t : C(C.Orbit, X.top)) :
    (derivedPush (TopCat.ofHom (t.comp C.orbitMap))).obj
        (coefficient (TopCat.of (OnePoint C.W))) ⟶
      (derivedPush (TopCat.ofHom (C.testMap X t))).obj
        (coefficient (TestSpace.sphere (2 * j + 3)).top) :=
  (derivedPush (TopCat.ofHom (t.comp C.orbitMap))).map
      (HS304TestTopology.canonicalConstantDerivedPush ℝ
        HS304SheafCharacters.realComplexPlaneModule (TopCat.ofHom C.collapse)) ≫
    (HS304DerivedSheaves.derivedPushforwardCompIso ℝ (TopCat.ofHom C.collapse)
      (TopCat.ofHom (t.comp C.orbitMap))).inv.app
        (coefficient (TestSpace.sphere (2 * j + 3)).top)

/-- The canonical punctured collapse map whose invertibility is geometric. -/
def kappa (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top)) :=
  (restriction T X (t C.infinity)).map (C.collapseComparison X t)

/-- The orbit-to-collapsed comparison, with every constituent fixed. -/
def modelComparison (T : Geometry j) (X : TestSpace) (t : C(C.Orbit, X.top)) :=
  (restriction T X (t C.infinity)).map (C.orbitComparison X t) ≫ C.kappa T X t

end Chart

/-- The native local form on which the actual orbit projectors act. -/
def spectralForm {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) :=
  restrictedForm T X (t C.infinity) (totalForm T C X t)

/-- Its fixed ambient comparison with the collapsed constant coefficient plane. -/
def totalAmbientIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (puncture X (t C.infinity)))).obj (spectralForm T C X t).obj ≅
      (restriction T X (t C.infinity)).obj
        ((derivedPush (TopCat.ofHom (C.testMap X t))).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) :=
  restrictedAmbientIso T X (t C.infinity) (totalForm T C X t) ≪≫
    (restriction T X (t C.infinity)).mapIso
      ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) X (C.testMap X t)).app (spherePlane T).obj) ≪≫
    (restriction T X (t C.infinity)).mapIso
      ((derivedPush (TopCat.ofHom (C.testMap X t))).mapIso (asIso (planeCoefficientMap T)))

/-- The orbit comparison is invertible once its actual unit and kappa are. -/
theorem modelComparison_isIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :
    IsIso (C.modelComparison T X t) := by
  have : IsIso (C.orbitComparison X t) := by
    dsimp only [Chart.orbitComparison]
    infer_instance
  dsimp only [Chart.modelComparison]
  infer_instance

/-- The literal derived image of the actual orbit-sheaf projector. -/
def ambientOrbitProjector {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) (E : Set (CommGroup.primaryComponent Circle p)) :=
  (restriction T X (t C.infinity)).map
    ((derivedPush (TopCat.ofHom t)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
        (C.orbitProjector E)))

/-- The canonical orbit comparison as an isomorphism to the native form object. -/
def orbitToNativeIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (planeCoefficientMap T)]
    [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :=
  haveI := modelComparison_isIso T C X t
  asIso (C.modelComparison T X t) ≪≫ (totalAmbientIso T C X t).symm

/-- The actual projector lifted through the full local-subcategory inclusion.
Its value is fixed by canonical sheaf maps, rather than an existential measure. -/
def nativeProjector {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (planeCoefficientMap T)]
    [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (spectralForm T C X t).obj ⟶ (spectralForm T C X t).obj :=
  (localInclusion (T.localData (puncture X (t C.infinity)))).preimage
    ((orbitToNativeIso T C X t).inv ≫ ambientOrbitProjector T C X t E ≫
      (orbitToNativeIso T C X t).hom)

/-- Existence of this data is the geometric spectral theorem.
Every projector is pinned to nativeProjector by an equality. -/
structure SpectralData {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) where
  planeIso : IsIso (planeCoefficientMap T)
  orbitIso : IsIso C.orbitUnit
  collapseIso : IsIso (C.kappa T X t)
  projectors : HS304CategoricalForms.SpectralProjectors
    (elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)) (CommGroup.primaryComponent Circle p)
  projector_eq : letI := planeIso; letI := orbitIso; letI := collapseIso
    ∀ E : Set (CommGroup.primaryComponent Circle p),
      projectors.projector E = nativeProjector T C X t E

end
end Submission.Lib.HS304CharacterGeometry
