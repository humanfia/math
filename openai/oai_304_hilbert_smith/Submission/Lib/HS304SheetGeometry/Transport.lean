-- Adapted from: here:o217
import Submission.Lib.HS304SheetGeometry.Multiplier

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304SheetGeometry

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

local instance transportDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance transportCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance transportLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual sphere-source open above the punctured test target. -/
def sourceOpen {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)) :
    Opens (TestSpace.sphere (2 * j + 3)).top :=
  (Opens.map (TopCat.ofHom (C.testMap (TestSpace.sphere (2 * j + 3)) h))).obj
    (puncturedOpen (TestSpace.sphere (2 * j + 3)) (h C.infinity))

/-- Collapse identifies each point of the punctured source with a point
where the original orbit-sheet multiplier is defined. -/
def sourceToOrbitSource {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)) :
    C(sourceOpen C h,
      (TopCat.ofHom C.orbitMap) ⁻¹'
        (orbitTestOpen C (TestSpace.sphere (2 * j + 3)) h : Set C.Orbit)) :=
  ⟨fun x => ⟨C.collapse x.1, x.2⟩, by fun_prop⟩

/-- The same finite-character multiplier on the actual punctured sphere source. -/
def sourceSheetPhase {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)) {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) : LocallyConstant (sourceOpen C h) Circle :=
  (sheetMultiplierOverOpen C (orbitTestOpen C (TestSpace.sphere (2 * j + 3)) h)
    (orbitTestOpen_subset C (TestSpace.sphere (2 * j + 3)) h V ht)
    hinfty β hβ χ a).comap (sourceToOrbitSource C h)

/-- Preservation of the exact native target pairing by the specified sheet map. -/
def NativePreserves {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) : Prop :=
  let X := TestSpace.sphere (2 * j + 3)
  let f := nativeSheetIso T C X h ht hinfty β hβ χ a
  f.hom ≫ (spectralForm T C X h).pairing.hom ≫
    (T.localTheory.duality (puncture X (h C.infinity))).map f.hom =
      (spectralForm T C X h).pairing.hom

end
end Submission.Lib.HS304SheetGeometry
