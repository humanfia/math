-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/PlaneScalarCompatibility.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/PlaneScalarCompatibility.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.PlaneCoefficient
import Submission.Obl.hs304_native_character_projectors_of_generator.ComplexPlane
import Submission.Obl.hs304_native_character_projectors_of_generator.FormClassMap
import Submission.Obl.hs304_verdier_sphere_line.ConstantComplexEndomorphisms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The exact complex coefficient map, with its real module structure. -/
def complexPlaneScalarMap (z : ℂ) :
    Submission.Lib.HS304SheafCharacters.realComplexPlaneModule ⟶
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule :=
  (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map (z • 𝟙 (ModuleCat.of ℂ ℂ))

theorem planeRealAxis_scalar (z : ℂ) :
    planeRealAxis ≫ complexPlaneScalarMap z =
      z.re • planeRealAxis + z.im • planeImaginaryAxis := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change z * (x : ℂ) = (z.re : ℂ) * (x : ℂ) + (z.im : ℂ) * (Complex.I * (x : ℂ))
  calc
    z * (x : ℂ) = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * (x : ℂ) :=
      congrArg (fun w : ℂ => w * (x : ℂ)) (Complex.re_add_im z).symm
    _ = _ := by ring

theorem planeImaginaryAxis_scalar (z : ℂ) :
    planeImaginaryAxis ≫ complexPlaneScalarMap z =
      (-z.im) • planeRealAxis + z.re • planeImaginaryAxis := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change z * (Complex.I * (x : ℂ)) = ((-z.im : ℝ) : ℂ) * (x : ℂ) +
    (z.re : ℂ) * (Complex.I * (x : ℂ))
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

section General

open Submission.Lib.HS304CategoricalForms

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  [HasBinaryBiproducts C] [Linear ℝ C] [Linear ℝ B]
  {D : Submission.Lib.HS304CategoricalForms.Duality C}
  [D.functor.Additive] [D.IsLinear ℝ]
  (H : C ⥤ B) [H.Additive] [H.Linear ℝ]
  (F : ModuleCat.{0} ℝ ⥤ B) [F.Additive] [F.Linear ℝ]
  (A : D.Form) (e : H.obj A.obj ≅ F.obj (ModuleCat.of ℝ ℝ))

omit [D.functor.Additive] [D.IsLinear ℝ] in
/-- The two fixed axes intertwine the actual coefficient scalar and the
real scalar matrix on the orthogonal double of any form. -/
theorem twoAxisCoefficientMap_scalar (z : ℂ) :
    H.map (planeScalar A z.re z.im) ≫ twoAxisCoefficientMap H F A.obj e =
      twoAxisCoefficientMap H F A.obj e ≫ F.map (complexPlaneScalarMap z) := by
  have hp : planeScalar A z.re z.im ≫ biprod.fst =
      z.re • (biprod.fst : A.obj ⊞ A.obj ⟶ A.obj) - z.im • biprod.snd := by
    simp [planeScalar, planeJ, sub_eq_add_neg]
  have hq : planeScalar A z.re z.im ≫ biprod.snd =
      z.re • (biprod.snd : A.obj ⊞ A.obj ⟶ A.obj) + z.im • biprod.fst := by
    simp [planeScalar, planeJ]
  simp only [twoAxisCoefficientMap, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc]
  rw [← H.map_comp_assoc, ← H.map_comp_assoc, hp, hq]
  rw [← F.map_comp, ← F.map_comp, planeRealAxis_scalar, planeImaginaryAxis_scalar]
  simp only [Functor.map_add, Functor.map_neg, Functor.map_smul,
    Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg, Linear.smul_comp, Linear.comp_smul, neg_smul,
    sub_eq_add_neg]
  abel

/-- Every actual unit coefficient map is the isometry already constructed
on the orthogonal double, through the prescribed axes. -/
theorem twoAxisCoefficientMap_circle (z : Circle) :
    H.map (planeCircleIsometry A z).iso.hom ≫ twoAxisCoefficientMap H F A.obj e =
      twoAxisCoefficientMap H F A.obj e ≫ F.map (complexPlaneScalarMap (z : ℂ)) :=
  twoAxisCoefficientMap_scalar H F A e (z : ℂ)

end General


section Constants

open Opposite

local instance planeScalarDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance planeScalarSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance planeScalarAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X

/-- The canonical constant module-sheaf functor preserves real coefficients. -/
theorem constantModuleFunctor_linear (X : TopCat.{0}) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ) :
      ModuleCat.{0} ℝ ⥤ RealSheaf X).Linear ℝ := by
  constructor
  intro A B f r
  apply ObjectProperty.hom_ext
  change sheafifyMap (Opens.grothendieckTopology X)
      ((Functor.const (TopologicalSpace.Opens X)ᵒᵖ).map (r • f)) =
    r • sheafifyMap (Opens.grothendieckTopology X)
      ((Functor.const (TopologicalSpace.Opens X)ᵒᵖ).map f)
  apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj B).property
  rw [Linear.comp_smul, ← toSheafify_naturality, ← toSheafify_naturality]
  change (r • (Functor.const (TopologicalSpace.Opens X)ᵒᵖ).map f) ≫ _ = _
  rw [Linear.smul_comp]

/-- The actual single functor in the bounded-below category is real linear. -/
theorem realSinglePlusFunctor_linear (X : TopCat.{0}) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).Linear ℝ := by
  constructor
  intro A B f r
  exact Submission.Obl.hs304_verdier_sphere_line.singleSheaf_map_smul X A B r f

theorem constantComplexFunctor_linear (X : TopCat.{0}) :
    (constantComplexFunctor X).Linear ℝ := by
  let C := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  have : (C : ModuleCat.{0} ℝ ⥤ RealSheaf X).Linear ℝ := constantModuleFunctor_linear X
  have : S.Linear ℝ := realSinglePlusFunctor_linear X
  constructor
  intro A B f r
  change S.map (C.map (r • f)) = r • S.map (C.map f)
  rw [C.map_smul, S.map_smul]


local instance planeScalarTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance planeScalarTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance planeScalarTestInclusionAdditive (X : TopCat.{0}) :
    (testInclusion X).Additive := ⟨by intros; rfl⟩
local instance planeScalarTestInclusionLinear (X : TopCat.{0}) :
    (testInclusion X).Linear ℝ := ⟨by intros; rfl⟩
local instance planeScalarConstantAdditive (X : TopCat.{0}) :
    (constantComplexFunctor X).Additive := constantComplexFunctor_additive X
local instance planeScalarConstantLinear (X : TopCat.{0}) :
    (constantComplexFunctor X).Linear ℝ := constantComplexFunctor_linear X
local instance planeScalarAbstractAdditive {j : ℕ} (T : Geometry j) (X : TestSpace) :
    (ConcreteBridge.forget (T.duality X)).functor.Additive := (T.duality X).additive
local instance planeScalarAbstractLinear {j : ℕ} (T : Geometry j) (X : TestSpace) :
    (ConcreteBridge.forget (T.duality X)).IsLinear ℝ where
  map_smul r f := T.linear X _ _ r f

/-- The literal coefficient circle action on the actual sphere plane is
an isometry of that same plane, without normalizing its sign. -/
def spherePlaneCircleIsometry {j : ℕ} (T : Geometry j) (z : Circle) :
    (spherePlane T).Isometry (spherePlane T) :=
  let e := planeCircleIsometry (ConcreteBridge.abstractForm _ T.orientation) z
  ⟨e.iso, e.preserves⟩

/-- The actual sphere-plane isometry is the fixed complex scalar under the
prescribed two-axis coefficient comparison. -/
theorem spherePlaneCoefficientMap_circle {j : ℕ} (T : Geometry j) (z : Circle) :
    (testInclusion (TestSpace.sphere (2 * j + 3)).top).map (spherePlaneCircleIsometry T z).iso.hom ≫
        spherePlaneCoefficientMap T =
      spherePlaneCoefficientMap T ≫
        (constantComplexFunctor (TestSpace.sphere (2 * j + 3)).top).map (complexPlaneScalarMap (z : ℂ)) :=
  twoAxisCoefficientMap_circle (testInclusion _) (constantComplexFunctor _)
    (ConcreteBridge.abstractForm _ T.orientation) T.orientationIso z


/-- Push the actual coefficient-circle isometry through the specified native
push functor. -/
def pushedSpherePlaneCircleIsometry {j : ℕ} (T : Geometry j)
    (X : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, X.top)) (z : Circle) :
    ((T.push (TestSpace.sphere (2 * j + 3)) X f).mapForm (spherePlane T)).Isometry
      ((T.push (TestSpace.sphere (2 * j + 3)) X f).mapForm (spherePlane T)) := by
  let e := (ConcreteBridge.elementaryFunctor
    (T.push (TestSpace.sphere (2 * j + 3)) X f)).mapIsometry
      (planeCircleIsometry (ConcreteBridge.abstractForm _ T.orientation) z)
  exact ⟨e.iso, e.preserves⟩

/-- The underlying coefficient comparison uses exactly the supplied
underlying-push comparison followed by the prescribed two-axis map. -/
def pushedSpherePlaneCoefficientIso {j : ℕ} (T : Geometry j)
    (X : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, X.top)) :
    (testInclusion X.top).obj
        ((T.push (TestSpace.sphere (2 * j + 3)) X f).mapForm (spherePlane T)).obj ≅
      (derivedPush (TopCat.ofHom f)).obj
        ((constantComplexFunctor (TestSpace.sphere (2 * j + 3)).top).obj
          Submission.Lib.HS304SheafCharacters.realComplexPlaneModule) := by
  letI : IsIso (spherePlaneCoefficientMap T) := spherePlaneCoefficientMap_isIso T
  exact (T.underlyingPush (TestSpace.sphere (2 * j + 3)) X f).app (spherePlane T).obj ≪≫
    (derivedPush (TopCat.ofHom f)).mapIso (asIso (spherePlaneCoefficientMap T))

/-- In the actual ambient direct image, the pushed coefficient isometry is
literally the direct image of complex scalar multiplication. -/
theorem pushedSpherePlaneCoefficientIso_circle {j : ℕ} (T : Geometry j)
    (X : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, X.top)) (z : Circle) :
    (testInclusion X.top).map (pushedSpherePlaneCircleIsometry T X f z).iso.hom ≫
        (pushedSpherePlaneCoefficientIso T X f).hom =
      (pushedSpherePlaneCoefficientIso T X f).hom ≫
        (derivedPush (TopCat.ofHom f)).map
          ((constantComplexFunctor (TestSpace.sphere (2 * j + 3)).top).map
            (complexPlaneScalarMap (z : ℂ))) := by
  let S := TestSpace.sphere (2 * j + 3)
  let G := derivedPush (TopCat.ofHom f)
  let η := T.underlyingPush S X f
  let u := (spherePlaneCircleIsometry T z).iso.hom
  let a := spherePlaneCoefficientMap T
  have hη := η.hom.naturality u
  change (testInclusion X.top).map ((T.push S X f).functor.map u) ≫
      (η.app (spherePlane T).obj).hom =
    (η.app (spherePlane T).obj).hom ≫ G.map ((testInclusion S.top).map u) at hη
  change (testInclusion X.top).map ((T.push S X f).functor.map u) ≫
      ((η.app (spherePlane T).obj).hom ≫ G.map a) =
    ((η.app (spherePlane T).obj).hom ≫ G.map a) ≫ _
  rw [← Category.assoc, hη]
  simp only [Category.assoc]
  rw [← G.map_comp, spherePlaneCoefficientMap_circle T z, G.map_comp]

end Constants

end
end Submission.Obl.hs304_native_character_projectors_of_generator
