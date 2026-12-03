import Submission.Obl.hs304_sheet_projector_conjugacy.ChartOrbit
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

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
  Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso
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
end Submission.Obl.hs304_sheet_projector_conjugacy
