-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/SpectralCircle.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/SpectralCircle.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.PlaneScalarCompatibility

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance spectralCircleDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance spectralCircleCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance spectralCircleLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The exact ambient comparison for a restricted form respects every
native endomorphism. -/
theorem restrictedAmbientIso_naturality {j : ℕ} (T : Geometry j) (X : TestSpace)
    (b : X.top) (A : (T.duality X).Form) (u : A.obj ⟶ A.obj) :
    (localInclusion (T.localData (puncture X b))).map
        ((T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
          (punctureInclusion_open X b)).functor.map ((T.inclusionDuality X).functor.map u)) ≫
          (restrictedAmbientIso T X b A).hom =
      (restrictedAmbientIso T X b A).hom ≫
        (restriction T X b).map ((testInclusion X.top).map u) := by
  let I := (T.inclusionDuality X).functor
  let J := localInclusion (T.localData (puncture X b))
  let K := localInclusion (T.localData X)
  let R := T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)
  let G := restriction T X b
  let η := T.localTheory.restrictionUnderlying X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)
  let θ := T.inclusionUnderlying X
  have hη := η.hom.naturality (I.map u)
  change J.map (R.functor.map (I.map u)) ≫ (η.app (I.obj A.obj)).hom =
    (η.app (I.obj A.obj)).hom ≫ G.map (K.map (I.map u)) at hη
  have hθ := θ.hom.naturality u
  change I.map u ≫ (θ.app A.obj).hom =
    (θ.app A.obj).hom ≫ (coreToLocal (T.localData X)).map u at hθ
  have hK := congrArg K.map hθ
  simp only [Functor.map_comp] at hK
  change K.map (I.map u) ≫ K.map (θ.app A.obj).hom =
    K.map (θ.app A.obj).hom ≫ (testInclusion X.top).map u at hK
  change J.map (R.functor.map (I.map u)) ≫
      ((η.app (I.obj A.obj)).hom ≫ G.map (K.map (θ.app A.obj).hom)) =
    ((η.app (I.obj A.obj)).hom ≫ G.map (K.map (θ.app A.obj).hom)) ≫ _
  rw [← Category.assoc, hη]
  simp only [Category.assoc]
  rw [← G.map_comp, hK, G.map_comp]

/-- The actual punctured spectral form has its coefficient-circle
isometry, through the specified native inclusion and restriction. -/
def spectralCircleIsometry {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) (z : Circle) :
    (spectralForm T C X t).Isometry (spectralForm T C X t) := by
  let e := pushedSpherePlaneCircleIsometry T X (C.testMap X t) z
  let e' : (ConcreteBridge.abstractForm _ (totalForm T C X t)).Isometry
      (ConcreteBridge.abstractForm _ (totalForm T C X t)) := ⟨e.iso, e.preserves⟩
  let I := ConcreteBridge.elementaryFunctor (T.inclusionDuality X).toDualityFunctor
  let R := ConcreteBridge.elementaryFunctor
    (T.localTheory.restrict X (puncture X (t C.infinity))
      (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity))).toDualityFunctor
  let a := R.mapIsometry (I.mapIsometry e')
  exact ⟨a.iso, a.preserves⟩

theorem spectralCircleIsometry_hom {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) (z : Circle) :
    (spectralCircleIsometry T C X t z).iso.hom =
      (T.localTheory.restrict X (puncture X (t C.infinity))
        (punctureInclusion X (t C.infinity))
        (punctureInclusion_open X (t C.infinity))).functor.map
          ((T.inclusionDuality X).functor.map
            (pushedSpherePlaneCircleIsometry T X (C.testMap X t) z).iso.hom) := rfl

set_option maxHeartbeats 400000 in
/-- Under the fixed ambient model, the coefficient isometry is precisely
the restriction of the actual pushed complex scalar map. -/
theorem totalAmbientIso_circle {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) (z : Circle)
    [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        (spectralCircleIsometry T C X t z).iso.hom ≫ (totalAmbientIso T C X t).hom =
      (totalAmbientIso T C X t).hom ≫
        (restriction T X (t C.infinity)).map
          ((derivedPush (TopCat.ofHom (C.testMap X t))).map
            ((constantComplexFunctor (TestSpace.sphere (2 * j + 3)).top).map
              (complexPlaneScalarMap (z : ℂ)))) := by
  let G := restriction T X (t C.infinity)
  let e := restrictedAmbientIso T X (t C.infinity) (totalForm T C X t)
  let a := pushedSpherePlaneCircleIsometry T X (C.testMap X t) z
  let c := pushedSpherePlaneCoefficientIso T X (C.testMap X t)
  have he := restrictedAmbientIso_naturality T X (t C.infinity) (totalForm T C X t) a.iso.hom
  have hc := pushedSpherePlaneCoefficientIso_circle T X (C.testMap X t) z
  have ht : (totalAmbientIso T C X t).hom = e.hom ≫ G.map c.hom := by
    simp only [c, e, G, spherePlane, spherePlaneCoefficientMap, totalAmbientIso, pushedSpherePlaneCoefficientIso, Iso.trans_hom,
      Functor.mapIso_hom, Functor.map_comp, asIso_hom]
  have hec := congrArg (fun m => m ≫ G.map c.hom) he
  have hcc := congrArg (fun m => e.hom ≫ G.map m) hc
  simp only [Functor.map_comp, Category.assoc] at hec hcc
  have h := hec.trans hcc
  simpa only [ht, spectralCircleIsometry_hom, Category.assoc] using h

end
end Submission.Obl.hs304_native_character_projectors_of_generator
