-- Adapted from: here:o217
-- Definition-only context adapted from o217/x0777, 0379a6b:
-- SheetMultiplier.lean, RestrictedOrbit.lean, ChartOrbit.lean and AmbientMultiplier.lean.
import Submission.Lib.HS304SheetGeometry.Source
import Submission.Lib.HS304TestTopology.RegionMultiplier
import Submission.Lib.HS304TestTopology.OpenRestriction
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Lib.HS304SheetGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

/-- A finite character, evaluated on a multiple of the sheet label. No
injectivity assumption on the character is used. -/
def characterMultiplier {m : ℕ} {Z : Type*} [TopologicalSpace Z]
    (β : LocallyConstant Z (ZMod m))
    (χ : AddChar (ZMod m) Circle) (a : ZMod m) : LocallyConstant Z Circle :=
  β.map (fun b => χ (a * b))

/-- Forgetting the subgroup target retains an actual additive character. -/
def circleCharacter {m p : ℕ}
    (χ : AddChar (ZMod m) (CommGroup.primaryComponent Circle p)) :
    AddChar (ZMod m) Circle where
  toFun b := χ b
  map_zero_eq_one' := congrArg Subtype.val (AddChar.map_zero_eq_one χ)
  map_add_eq_mul' b c := congrArg Subtype.val (AddChar.map_add_eq_mul χ b c)

section Chart

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance multiplierChartAction : AddAction (PadicInt p) C.W := C.action
local instance multiplierCompactAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance multiplierContinuousAction : ContinuousVAdd (PadicInt p) (OnePoint C.W) :=
  C.continuousCompactAction

/-- Orbit translation fixes the quotient point. -/
theorem chart_orbitMap_vadd (b : PadicInt p) (x : OnePoint C.W) :
    C.orbitMap (b +ᵥ x) = C.orbitMap x := by
  exact Quotient.sound ⟨b, rfl⟩

/-- The actual invariant open region, with its inherited action. -/
abbrev sheetRegion (V : Set C.Orbit) : SubAddAction (PadicInt p) (OnePoint C.W) :=
  chartRegionAction C.orbitMap V (chart_orbitMap_vadd C)


/-- The actual finite-character multiplier on the compactified sheet region. -/
def regionCharacterMultiplier {k : ℕ} {V : Set C.Orbit}
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) : LocallyConstant (sheetRegion C V) Circle :=
  characterMultiplier
    (liftedRegionSheetLabel C.orbitMap V hinfty (chart_orbitMap_vadd C) β hβ)
    (circleCharacter χ) a

end Chart

/-- An actual complex multiplier on the restriction of the original direct
image sheaf. The label only has to exist over the selected open set. -/
def restrictedCoefficientMultiplier {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (β : LocallyConstant (q ⁻¹' (U : Set Y)) Circle) :
    (coefficientRestriction ℂ U).obj
        (Submission.Lib.HS304CoefficientSheaf.locallyConstantPushforward ℂ ℂ q) ≅
      (coefficientRestriction ℂ U).obj
        (Submission.Lib.HS304CoefficientSheaf.locallyConstantPushforward ℂ ℂ q) :=
  locallyConstantPushforwardRestrictionIso ℂ ℂ q U ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (restrictedProjection q U)).mapIso
      (complexMultiplier (TopCat.of (q ⁻¹' (U : Set Y))) β) ≪≫
    (locallyConstantPushforwardRestrictionIso ℂ ℂ q U).symm

section ChartOrbit

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance multiplierOrbitChartAction : AddAction (PadicInt p) C.W := C.action
local instance multiplierOrbitCompactAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance multiplierOrbitContinuousAction : ContinuousVAdd (PadicInt p) (OnePoint C.W) :=
  C.continuousCompactAction

/-- Restrict the sheet multiplier to any open subset of the labelled
region, including the preimage of a punctured test target. -/
def sheetMultiplierOverOpen {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    LocallyConstant ((TopCat.ofHom C.orbitMap) ⁻¹' (U : Set C.Orbit)) Circle :=
  (regionCharacterMultiplier C hinfty β hβ χ a).comap
    ⟨fun x => ⟨x.1, hUV x.2⟩, by fun_prop⟩

/-- The multiplier is an actual automorphism of the restricted original
complex orbit coefficient sheaf. -/
def sheetComplexIso {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (coefficientRestriction ℂ U).obj (orbitCoefficientSheaf (p := p) (X := OnePoint C.W)) ≅
      (coefficientRestriction ℂ U).obj
        (orbitCoefficientSheaf (p := p) (X := OnePoint C.W)) :=
  restrictedCoefficientMultiplier (TopCat.ofHom C.orbitMap) U
    (sheetMultiplierOverOpen C U hUV hinfty β hβ χ a)

/-- Restriction of the base and restriction of coefficients commute in the
explicit sectionwise models. -/
def realRestrictionScalarIso {Y : TopCat.{0}} (U : Opens Y)
    (F : Y.Sheaf (ModuleCat.{0} ℂ)) :
    (coefficientRestriction ℝ U).obj
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) Y).obj F) ≅
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).obj
        ((coefficientRestriction ℂ U).obj F) := Iso.refl _

/-- The exact comparison from the restricted canonical real orbit sheaf
to the restricted complex model with its scalars forgotten. -/
def sheetRealModelIso (U : Opens (TopCat.of C.Orbit)) :
    (coefficientRestriction ℝ U).obj C.orbitCoefficient ≅
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).obj
        ((coefficientRestriction ℂ U).obj
          (orbitCoefficientSheaf (p := p) (X := OnePoint C.W))) :=
  (coefficientRestriction ℝ U).mapIso
    (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)) ≪≫
    realRestrictionScalarIso U orbitCoefficientSheaf

/-- The actual restricted canonical real orbit coefficient multiplier. -/
def sheetRealIso {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (coefficientRestriction ℝ U).obj C.orbitCoefficient ≅
      (coefficientRestriction ℝ U).obj C.orbitCoefficient :=
  sheetRealModelIso C U ≪≫
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).mapIso
      (sheetComplexIso C U hUV hinfty β hβ χ a) ≪≫
    (sheetRealModelIso C U).symm

end ChartOrbit

local instance ambientMultiplierDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance ambientMultiplierCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance ambientMultiplierLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance ambientMultiplierRestrictionAdditive {Z : TopCat.{0}} (U : Opens Z) :
    (coefficientRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance ambientMultiplierTopologicalAdditive {Z : TopCat.{0}} (U : Opens Z) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance ambientMultiplierRestrictionExact {Z : TopCat.{0}} (U : Opens Z) :
    (coefficientRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- The specified native ambient restriction, compared using its cochain
pinning with the actual derived restriction on the punctured target. -/
def puncturedRestrictionIso {j : ℕ} (T : Geometry j) (X : TestSpace) (b : X.top) :
    restriction T X b ≅
      (topologicalRestriction ℝ (puncturedOpen X b)).rightDerivedFunctorPlus :=
  restrictionDerivedIso
    (punctureInclusion X b) (punctureInclusion_open X b)
    (T.localTheory.ambientRestriction X (puncture X b)
      (punctureInclusion X b) (punctureInclusion_open X b))

/-- The exact source open seen by the punctured test. -/
def orbitTestOpen {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : Opens (TopCat.of C.Orbit) :=
  (Opens.map (TopCat.ofHom t)).obj (puncturedOpen X (t C.infinity))

/-- Concentration on the sheet region puts the entire source open inside
that region. This does not require the source open to be nonempty. -/
theorem orbitTestOpen_subset {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) (V : Set C.Orbit)
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity) :
    (orbitTestOpen C X t : Set C.Orbit) ⊆ V := by
  intro y hy
  by_contra hV
  exact hy (ht y hV)

/-- The actual open-base-change and degree-zero comparisons identify the
restricted orbit object with the pushed restricted original orbit sheaf. -/
def orbitOpenModelIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) :
    (restriction T X (t C.infinity)).obj (C.orbitObject X t) ≅
      (derivedPush (restrictedProjection (TopCat.ofHom t)
        (puncturedOpen X (t C.infinity)))).obj
        ((DerivedCategory.Plus.singleFunctor
          (RealSheaf (TopCat.of (orbitTestOpen C X t))) 0).obj
          ((coefficientRestriction ℝ (orbitTestOpen C X t)).obj C.orbitCoefficient)) :=
by
  letI : (coefficientRestriction ℝ (orbitTestOpen C X t)).Additive := ⟨by intros; rfl⟩
  letI : (coefficientRestriction ℝ (orbitTestOpen C X t)).PreservesHomology :=
    openRestriction_exact ℝ (openInclusion (orbitTestOpen C X t))
      (openInclusion_isOpenEmbedding (orbitTestOpen C X t))
  exact (puncturedRestrictionIso T X (t C.infinity)).app (C.orbitObject X t) ≪≫
    (derivedPushforwardOpenRestrictionIso ℝ (TopCat.ofHom t)
      (puncturedOpen X (t C.infinity))).app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
        C.orbitCoefficient) ≪≫
    (derivedPush (restrictedProjection (TopCat.ofHom t)
      (puncturedOpen X (t C.infinity)))).mapIso
      (exactDerivedSingleIso
        (C := RealSheaf (TopCat.of C.Orbit))
        (D := RealSheaf (TopCat.of (orbitTestOpen C X t)))
        (coefficientRestriction ℝ (orbitTestOpen C X t))
        0 C.orbitCoefficient)

/-- The literal ambient finite-sheet multiplier, with no change of
coefficient model or choice of a native pairing. -/
def ambientSheetIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (restriction T X (t C.infinity)).obj (C.orbitObject X t) ≅
      (restriction T X (t C.infinity)).obj (C.orbitObject X t) :=
  orbitOpenModelIso T C X t ≪≫
    (derivedPush (restrictedProjection (TopCat.ofHom t)
      (puncturedOpen X (t C.infinity)))).mapIso
      ((DerivedCategory.Plus.singleFunctor
        (RealSheaf (TopCat.of (orbitTestOpen C X t))) 0).mapIso
        (sheetRealIso C (orbitTestOpen C X t) (orbitTestOpen_subset C X t V ht)
          hinfty β hβ χ a)) ≪≫
    (orbitOpenModelIso T C X t).symm

/-- The native automorphism specified by this same literal multiplier. -/
def nativeSheetIso {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (spectralForm T C X t).obj ≅ (spectralForm T C X t).obj :=
  (localInclusion (T.localData (puncture X (t C.infinity)))).preimageIso
    ((orbitToNativeIso T C X t).symm ≪≫
      ambientSheetIso T C X t ht hinfty β hβ χ a ≪≫ orbitToNativeIso T C X t)


end
end Submission.Lib.HS304SheetGeometry
