-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/NativeModel.lean.
-- Earlier source attributions are retained below.
import Submission.Obl.hs304_native_character_projectors_of_generator.CoefficientModel
import Submission.Obl.hs304_native_character_projectors_of_generator.CircleRoots
import Submission.Obl.hs304_native_character_projectors_of_generator.ProperCharacterLocal
import Submission.Obl.hs304_native_character_projectors_of_generator.OrbitScalarCompatibility

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

noncomputable section

private theorem liftedConjugation {B D : Type*} [Category* B] [Category* D]
    (J : B ⥤ D) [J.Full] [J.Faithful] {A A' : B}
    (e : J.obj A ≅ J.obj A') (f : A' ⟶ A') :
    (J.preimageIso e).hom ≫ f ≫ (J.preimageIso e).inv =
      J.preimage (e.hom ≫ J.map f ≫ e.inv) := by
  apply J.map_injective
  simp only [J.map_comp, Functor.preimageIso_hom, Functor.preimageIso_inv, J.map_preimage]

private theorem comparisonConjugation {B : Type*} [Category* B] {A B' C : B}
    (e : A ≅ B') (c : C ≅ B') (f : B' ⟶ B') :
    (e ≪≫ c.symm).hom ≫ (c.hom ≫ f ≫ c.inv) ≫ (e ≪≫ c.symm).inv =
      e.hom ≫ f ≫ e.inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc]

private theorem elementaryPreserves {B : Type*} [Category* B] [Preadditive B]
    [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated B] (D : Submission.Lib.HS304SheafWitt.Duality B) (A : D.Form)
    (u : A.obj ⟶ A.obj) (h : u ≫ A.pairing.hom ≫ D.map u = A.pairing.hom) :
    u ≫ (elementaryForm D A).pairing.hom ≫ (elementaryDuality D).map u =
      (elementaryForm D A).pairing.hom := h

local instance (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsStableUnderRetracts := L.retracts
local instance (X : TestSpace) : T2Space X.top := testT2 X

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  (X : TestSpace) (t : C(C.Orbit, X.top))

local instance : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction
local instance : MetrizableSpace (OnePoint C.W) := C.metrizable

abbrev puncturedInclusion : (puncture X (t C.infinity)).top ⟶ X.top :=
  TopCat.ofHom (punctureInclusion X (t C.infinity))

abbrev complexOrbit := orbitCoefficientSheaf (p := p) (X := OnePoint C.W)

/-- The canonical orbit-coefficient comparison transports an arbitrary
complex sheaf endomorphism to the prescribed real coefficient sheaf. -/
def canonicalOrbitEnd (f : complexOrbit C ⟶ complexOrbit C) :
    C.orbitCoefficient ⟶ C.orbitCoefficient :=
  (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)).hom ≫
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)).map f ≫
    (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)).inv

variable [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]

/-- The same literal conjugation and full-inclusion lift used by nativeProjector. -/
def nativeOrbitEnd (f : complexOrbit C ⟶ complexOrbit C) :
    (spectralForm T C X t).obj ⟶ (spectralForm T C X t).obj :=
  (localInclusion (T.localData (puncture X (t C.infinity)))).preimage
    ((orbitToNativeIso T C X t).inv ≫
      (restriction T X (t C.infinity)).map
        ((derivedPush (TopCat.ofHom t)).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (canonicalOrbitEnd C f))) ≫ (orbitToNativeIso T C X t).hom)

/-- The generator whose exact native pairing identity remains geometric. -/
abbrev nativeGenerator : (spectralForm T C X t).obj ⟶ (spectralForm T C X t).obj :=
  nativeOrbitEnd T C X t orbitGenerator

theorem nativeProjector_eq (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeProjector T C X t E = nativeOrbitEnd T C X t
      (sheafCharacterProjector (complexOrbit C) orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
          (Chart.complexRoot '' E)) := rfl

/-- The canonical real orbit sheaf and the ordinary complex-character
transport differ only by coefficient restriction and ambient restriction. -/
def ordinaryCanonicalIso :
    (restriction T X (t C.infinity)).obj (C.orbitObject X t) ≅
      (DerivedCharacter.properCharacterFunctor (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)).obj (complexOrbit C) :=
  (restriction T X (t C.infinity)).mapIso
      ((derivedPush (TopCat.ofHom t)).mapIso
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).mapIso
          (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)))) ≪≫
    (ambientRestrictionPullbackIso (punctureInclusion X (t C.infinity))
      (punctureInclusion_open X (t C.infinity))
      (T.localTheory.ambientRestriction X (puncture X (t C.infinity))
        (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity)))).app
      ((derivedPush (TopCat.ofHom t)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
          (realOrbitCoefficientSheaf (p := p) (X := OnePoint C.W))))

/-- Identify the ordinary complex-character model with the exact native
form object, through the pinned ambient restriction and orbit comparison. -/
def nativeOrdinaryAmbientIso :
    (localInclusion (T.localData (puncture X (t C.infinity)))).obj
        (spectralForm T C X t).obj ≅
      (DerivedCharacter.properCharacterFunctor (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)).obj (complexOrbit C) :=
  (orbitToNativeIso T C X t).symm ≪≫ ordinaryCanonicalIso T C X t

theorem ordinaryCanonicalIso_naturality (f : complexOrbit C ⟶ complexOrbit C) :
    (restriction T X (t C.infinity)).map
        ((derivedPush (TopCat.ofHom t)).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (canonicalOrbitEnd C f))) ≫ (ordinaryCanonicalIso T C X t).hom =
      (ordinaryCanonicalIso T C X t).hom ≫
        (DerivedCharacter.properCharacterFunctor (X := OnePoint C.W)
          (TopCat.ofHom t) (puncturedInclusion C X t)).map f := by
  let S := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)
  let H := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0 ⋙
    derivedPush (TopCat.ofHom t)
  let q : C.orbitCoefficient ≅ S.obj (complexOrbit C) :=
    canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)
  let R := restriction T X (t C.infinity)
  let η := ambientRestrictionPullbackIso (punctureInclusion X (t C.infinity))
    (punctureInclusion_open X (t C.infinity))
    (T.localTheory.ambientRestriction X (puncture X (t C.infinity))
      (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity)))
  have hq : H.map (canonicalOrbitEnd C f) ≫ H.map q.hom =
      H.map q.hom ≫ H.map (S.map f) := by
    change H.map (q.hom ≫ S.map f ≫ q.inv) ≫ H.map q.hom = _
    have hc : H.map q.inv ≫ H.map q.hom = 𝟙 _ := by
      rw [← H.map_comp, q.inv_hom_id, H.map_id]
    simp only [H.map_comp, Category.assoc, hc, Category.comp_id]
  have hη := η.hom.naturality (H.map (S.map f))
  change R.map (H.map (S.map f)) ≫ (η.app (H.obj (S.obj (complexOrbit C)))).hom =
    (η.app (H.obj (S.obj (complexOrbit C)))).hom ≫ _ at hη
  change R.map (H.map (canonicalOrbitEnd C f)) ≫
    (R.map (H.map q.hom) ≫ (η.app _).hom) =
      (R.map (H.map q.hom) ≫ (η.app _).hom) ≫ _
  rw [← Category.assoc, ← R.map_comp, hq, R.map_comp]
  simp only [Category.assoc]
  rw [hη]
  rfl

theorem nativeOrdinaryAmbientIso_conjugate (f : complexOrbit C ⟶ complexOrbit C) :
    (nativeOrdinaryAmbientIso T C X t).hom ≫
        (DerivedCharacter.properCharacterFunctor (X := OnePoint C.W)
          (TopCat.ofHom t) (puncturedInclusion C X t)).map f ≫
        (nativeOrdinaryAmbientIso T C X t).inv =
      (orbitToNativeIso T C X t).inv ≫
        (restriction T X (t C.infinity)).map
          ((derivedPush (TopCat.ofHom t)).map
            ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
              (canonicalOrbitEnd C f))) ≫ (orbitToNativeIso T C X t).hom := by
  have h := congrArg (fun a => a ≫ (ordinaryCanonicalIso T C X t).inv)
    (ordinaryCanonicalIso_naturality T C X t f)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  simpa only [nativeOrdinaryAmbientIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc] using
      congrArg (fun a => (orbitToNativeIso T C X t).inv ≫ a ≫
        (orbitToNativeIso T C X t).hom) h.symm

/-- Compare with the checked coproduct model; this introduces no pairing
or geometric-isometry assumption. -/
def nativeProperAmbientIso :
    (localInclusion (T.localData (puncture X (t C.infinity)))).obj
        (spectralForm T C X t).obj ≅
      DerivedCharacter.properOrbitObject (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t) :=
  nativeOrdinaryAmbientIso T C X t ≪≫
    (DerivedCharacter.properCoefficientModelIso (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t)).symm

/-- Membership of the concrete orbit model follows from its specified
isomorphism with the native local form. -/
theorem properObject_mem :
    (T.localData (puncture X (t C.infinity))).objects
      (DerivedCharacter.properOrbitObject (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)) :=
  ObjectProperty.prop_of_iso _ (nativeProperAmbientIso T C X t)
    (spectralForm T C X t).obj.property

/-- The comparison lifted through the actual full local inclusion. -/
def nativeProperIso : (spectralForm T C X t).obj ≅
    DerivedCharacter.properLocalObject (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t)
      (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t) :=
  (localInclusion (T.localData (puncture X (t C.infinity)))).preimageIso
    (nativeProperAmbientIso T C X t)

def properLocalEnd (f : complexOrbit C ⟶ complexOrbit C) :
    DerivedCharacter.properLocalObject (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t)
      (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t) ⟶
    DerivedCharacter.properLocalObject (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t)
      (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t) :=
  ObjectProperty.homMk (DerivedCharacter.properEndMap (X := OnePoint C.W)
    (TopCat.ofHom t) (puncturedInclusion C X t) f)

theorem nativeProperEnd_eq (f : complexOrbit C ⟶ complexOrbit C) :
    (nativeProperIso T C X t).hom ≫
        properLocalEnd T C X t f ≫
        (nativeProperIso T C X t).inv = nativeOrbitEnd T C X t f := by
  let J := localInclusion (T.localData (puncture X (t C.infinity)))
  let B := DerivedCharacter.properLocalObject (X := OnePoint C.W)
    (TopCat.ofHom t) (puncturedInclusion C X t)
    (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
  have hl := liftedConjugation J (A := (spectralForm T C X t).obj) (A' := B)
    (nativeProperAmbientIso T C X t) (properLocalEnd T C X t f)
  have hc : (nativeProperAmbientIso T C X t).hom ≫
      DerivedCharacter.properEndMap (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t) f ≫
      (nativeProperAmbientIso T C X t).inv =
      (nativeOrdinaryAmbientIso T C X t).hom ≫
        (DerivedCharacter.properCharacterFunctor (X := OnePoint C.W)
          (TopCat.ofHom t) (puncturedInclusion C X t)).map f ≫
        (nativeOrdinaryAmbientIso T C X t).inv :=
    comparisonConjugation (nativeOrdinaryAmbientIso T C X t)
      (DerivedCharacter.properCoefficientModelIso (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)) _
  exact hl.trans (congrArg J.preimage
    (hc.trans (nativeOrdinaryAmbientIso_conjugate T C X t f)))

theorem canonicalOrbitEnd_scalar (a : ℂ) :
    canonicalOrbitEnd C (a • 𝟙 (complexOrbit C)) =
      CoefficientModel.orbitCoefficientEnd C (complexPlaneScalarMap a) := by
  let q := canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)
  have h := Character.canonicalRealOrbitCoefficientSheafIso_scalar
    (p := p) (X := OnePoint C.W) a
  change CoefficientModel.orbitCoefficientEnd C (complexPlaneScalarMap a) ≫ q.hom =
    q.hom ≫ (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)).map
      (a • 𝟙 (complexOrbit C)) at h
  have hc := congrArg (fun m => m ≫ q.inv) h.symm
  simpa only [canonicalOrbitEnd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    using hc

theorem nativeOrbitEnd_circle (z : Circle) :
    nativeOrbitEnd T C X t ((z : ℂ) • 𝟙 (complexOrbit C)) =
      (spectralCircleIsometry T C X t z).iso.hom := by
  let J := localInclusion (T.localData (puncture X (t C.infinity)))
  apply J.map_injective
  change J.map (J.preimage _) = _
  rw [J.map_preimage, canonicalOrbitEnd_scalar]
  exact (CoefficientModel.spectralCircleIsometry_map_eq T C X t z).symm

theorem nativeOrbitEnd_scalar_preserves (a : PowerRoot ℂ p) :
    nativeOrbitEnd T C X t (a.val • 𝟙 (complexOrbit C)) ≫
        (spectralForm T C X t).pairing.hom ≫
        (T.localTheory.duality (puncture X (t C.infinity))).map
          (nativeOrbitEnd T C X t (a.val • 𝟙 (complexOrbit C))) =
      (spectralForm T C X t).pairing.hom := by
  obtain ⟨z, rfl⟩ := complexRoot_surjective (p := p) a
  have h := congrArg (fun m : (spectralForm T C X t).obj ⟶
      (spectralForm T C X t).obj => m ≫ (spectralForm T C X t).pairing.hom ≫
        (T.localTheory.duality (puncture X (t C.infinity))).map m)
    (nativeOrbitEnd_circle T C X t (z : Circle))
  exact h.trans (spectralCircleIsometry T C X t (z : Circle)).preserves

theorem nativeProperProjector_eq (S : Set (PowerRoot ℂ p)) :
    (nativeProperIso T C X t).hom ≫
        DerivedCharacter.properLocalProjector (X := OnePoint C.W)
          (TopCat.ofHom t) (puncturedInclusion C X t)
          (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t) S ≫
        (nativeProperIso T C X t).inv =
      nativeOrbitEnd T C X t (DerivedCharacter.complexProjector (X := OnePoint C.W) S) :=
  nativeProperEnd_eq T C X t _

theorem nativeProperScalar_eq (a : PowerRoot ℂ p) :
    ((nativeProperIso T C X t) ≪≫
      DerivedCharacter.properLocalScalar (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)
        (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t) a ≪≫
      (nativeProperIso T C X t).symm).hom =
        nativeOrbitEnd T C X t (a.val • 𝟙 (complexOrbit C)) := by
  exact nativeProperEnd_eq T C X t _

theorem nativeProperGenerator_eq :
    ((nativeProperIso T C X t) ≪≫
      DerivedCharacter.properLocalGenerator (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)
        (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t) ≪≫
      (nativeProperIso T C X t).symm).hom = nativeGenerator T C X t := by
  have h : (DerivedCharacter.properGeneratorIso (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t)).hom =
    DerivedCharacter.properEndMap (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t) orbitGenerator := by
    simp only [DerivedCharacter.properGeneratorIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Character.sheafGeneratorIso_hom,
      DerivedCharacter.properEndMap, DerivedCharacter.transportEnd,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hl : (DerivedCharacter.properLocalGenerator (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t)
      (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)).hom =
      properLocalEnd T C X t orbitGenerator := by
    apply ObjectProperty.hom_ext
    exact h
  exact (congrArg (fun m => (nativeProperIso T C X t).hom ≫ m ≫
    (nativeProperIso T C X t).inv) hl).trans (nativeProperEnd_eq T C X t _)

/-- The actual character coproduct and its inverse-generator resolvents
give self-adjointness on the exact native form once its literal generator
preserves that form. The scalar isometries have no remaining premise. -/
theorem nativeProjector_selfAdjoint_of_generator_preserves
    (hgen : nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
      (T.localTheory.duality (puncture X (t C.infinity))).map
        (nativeGenerator T C X t) = (spectralForm T C X t).pairing.hom)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)).SelfAdjoint (nativeProjector T C X t E) := by
  let D := T.localTheory.duality (puncture X (t C.infinity))
  letI : (elementaryDuality D).functor.Additive := D.additive
  let A := spectralForm T C X t
  let φ (m : A.obj ⟶ A.obj) := m ≫ A.pairing.hom ≫ D.map m
  have hg := (congrArg φ (nativeProperGenerator_eq T C X t)).trans hgen
  have hs (a : PowerRoot ℂ p) :=
    (congrArg φ (nativeProperScalar_eq T C X t a)).trans
      (nativeOrbitEnd_scalar_preserves T C X t a)
  have h := DerivedCharacter.properLocalProjector_selfAdjoint
    (X := OnePoint C.W) (TopCat.ofHom t) (puncturedInclusion C X t)
    (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
    (elementaryForm D A) (nativeProperIso T C X t)
    (Chart.complexRoot '' E)
    (elementaryPreserves D A _ hg)
    (fun a => elementaryPreserves D A _ (hs a.val))
  exact Eq.mp (congrArg (elementaryForm D A).SelfAdjoint
    (nativeProperProjector_eq T C X t (Chart.complexRoot '' E))) h

theorem nativeProjector_selfAdjoint_of_generator_map_eq
    (u : (spectralForm T C X t).obj ⟶ (spectralForm T C X t).obj)
    (hu : (localInclusion (T.localData (puncture X (t C.infinity)))).map u =
      (localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeGenerator T C X t))
    (hgen : u ≫ (spectralForm T C X t).pairing.hom ≫
      (T.localTheory.duality (puncture X (t C.infinity))).map u =
        (spectralForm T C X t).pairing.hom)
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)).SelfAdjoint (nativeProjector T C X t E) := by
  have h : u = nativeGenerator T C X t :=
    (localInclusion (T.localData (puncture X (t C.infinity)))).map_injective hu
  subst u
  exact nativeProjector_selfAdjoint_of_generator_preserves T C X t hgen E

end
end Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel
