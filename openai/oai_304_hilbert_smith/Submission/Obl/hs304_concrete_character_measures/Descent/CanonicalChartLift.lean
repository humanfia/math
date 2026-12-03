-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalChartLift.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalChartCoefficients
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeChartMetric
import Submission.Obl.hs304_compact_character_class_covariance.GlobalCompositionPin

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304TestTopology Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_orbit_generator_eq_punctured_deck
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartLiftDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartLiftCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance chartLiftLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance chartLiftOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl
local instance chartLiftSheafAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

/-- The two cochain-pinned constructions give the same restriction
comparison. The equality follows from their common localization square. -/
theorem ambientRestrictionDerivedIso_eq_sheet {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) (R : OpenRestriction X U i hi) :
    ambientRestrictionDerivedIso i hi R =
      Submission.Lib.HS304SheetGeometry.restrictionDerivedIso i hi R := by
  let Q := DerivedCategory.Plus.Q (C := RealSheaf X.top)
  let W := CochainComplex.Plus.quasiIso (RealSheaf X.top)
  let V := Localization.fullyFaithfulWhiskeringLeft Q W (Ambient U.top)
  letI : R.functor.IsRightDerivedFunctor R.comparison.hom W :=
    Functor.isRightDerivedFunctor_of_inverts _ R.functor R.comparison.symm
  apply Iso.ext
  apply V.map_injective
  change whiskerLeft Q (ambientRestrictionDerivedIso i hi R).hom =
    whiskerLeft Q (Submission.Lib.HS304SheetGeometry.restrictionDerivedIso i hi R).hom
  apply (cancel_epi R.comparison.hom).mp
  have h₁ : R.comparison.hom ≫
      whiskerLeft Q (ambientRestrictionDerivedIso i hi R).hom =
        (openSheafRestriction i hi).rightDerivedFunctorPlusUnit := by
    dsimp only [ambientRestrictionDerivedIso, Functor.rightDerivedUnique,
      Functor.rightDerivedNatIso_hom]
    simpa only [Iso.refl_hom, Category.id_comp] using
      Functor.rightDerivedNatTrans_fac R.functor
        (openSheafRestriction i hi).rightDerivedFunctorPlus R.comparison.hom
        (openSheafRestriction i hi).rightDerivedFunctorPlusUnit W (𝟙 _)
  have h₂ : whiskerLeft Q
      (Submission.Lib.HS304SheetGeometry.restrictionDerivedIso i hi R).hom =
        R.comparison.inv ≫ (openSheafRestriction i hi).rightDerivedFunctorPlusUnit := by
    exact V.map_preimage _
  rw [h₁, h₂, Iso.hom_inv_id_assoc]

/-- Cancelling the actual open pullback comparison leaves precisely the
cochain normalization used by the frozen deck comparison. -/
theorem ambientRestrictionPullbackIso_cochain {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) (R : OpenRestriction X U i hi) :
    ambientRestrictionPullbackIso i hi R ≪≫
      (derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom i) hi).symm =
        Submission.Lib.HS304SheetGeometry.restrictionDerivedIso i hi R := by
  let E := derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom i) hi
  change (ambientRestrictionDerivedIso i hi R ≪≫ E) ≪≫ E.symm = _
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl,
    ambientRestrictionDerivedIso_eq_sheet]

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]

/-- The canonical global lift carried to the actual whole-target push.
Its source comparison is the literal nativeCompositionIso. -/
def globalCanonicalSourceMap {B : TestCategory (space D).top}
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶
      (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj) :
    (T.push (space D) D.target (map D)).functor.obj B ⟶
      (T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).functor.obj
        (spherePlane T).obj :=
  ((nativeCompositionIso T (space D) (TestSpace.sphere (2 * j + 3)) D.target
    D.inclusion D.map).app B).inv ≫
  (T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).functor.map
    ((canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
      (space D) D.inclusion D.inclusion_open B (spherePlane T).obj).symm a)

/-- The canonical global source arrow retains precisely the actual
derived composition comparison and the actual ambient open lift. -/
theorem globalCanonicalSourceMap_ambient {B : TestCategory (space D).top}
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶
      (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj) :
    let p := (canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
      (space D) D.inclusion D.inclusion_open B (spherePlane T).obj).symm a
    (testInclusion D.target.top).map (globalCanonicalSourceMap D T a) ≫
      ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) D.target D.map).app
        (spherePlane T).obj).hom =
    ((T.underlyingPush (space D) D.target (map D)).app B).hom ≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom D.inclusion)
        (TopCat.ofHom D.map)).hom.app B.obj ≫
      (derivedPush (TopCat.ofHom D.map)).map
        (((T.underlyingPush (space D) (TestSpace.sphere (2 * j + 3))
          D.inclusion).app B).inv ≫
            (testInclusion (TestSpace.sphere (2 * j + 3)).top).map p) := by
  let p := (canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
    (space D) D.inclusion D.inclusion_open B (spherePlane T).obj).symm a
  have hn := (T.underlyingPush (TestSpace.sphere (2 * j + 3)) D.target D.map).hom.naturality p
  dsimp only
  rw [globalCanonicalSourceMap, Functor.map_comp, Category.assoc]
  erw [hn]
  erw [nativeCompositionIso_inv]
  simp only [nativeCompositionAmbientIso, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, isoWhiskerLeft_inv, isoWhiskerRight_inv,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Functor.map_comp, Category.assoc, Iso.app_inv, Iso.app_hom,
    Iso.inv_hom_id_app_assoc]
  rfl

/-- The canonical global chart class, followed by the specified native
puncturing. -/
def canonicalLiftedSourceMap {B : TestCategory (space D).top}
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶
      (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj) :
    (nativePush D T).obj B ⟶ (D.form T).obj :=
  (restrictedCoreFunctor T D.target D.omitted).functor.map
    (globalCanonicalSourceMap D T a)

section Diagram

variable {C B E V : Type*} [Category* C] [Category* B] [Category* E] [Category* V]

/-- The exact categorical calculation behind the source open square. -/
theorem sourceFactorization_under_open_square (F : C ⥤ B) (G : B ⥤ E)
    (H : C ⥤ E) (R : E ⥤ V) (α : H ≅ F ⋙ G)
    {A K : C} {P : B} {Q : V} (m : F.obj A ⟶ P) (u : P ⟶ F.obj K)
    (ρ : A ⟶ K) (b : R.obj (G.obj P) ⟶ Q) (c : R.obj (H.obj K) ⟶ Q)
    (hm : m ≫ u = F.map ρ)
    (hu : R.map (G.map u ≫ (α.app K).inv) ≫ c = b) :
    R.map ((α.app A).hom ≫ G.map m) ≫ b = R.map (H.map ρ) ≫ c := by
  rw [← hu, ← R.map_comp_assoc]
  congr 1
  congr 1
  simp only [Category.assoc, ← G.map_comp_assoc, hm]
  have hn := α.hom.naturality ρ
  change H.map ρ ≫ (α.app K).hom = (α.app A).hom ≫ G.map (F.map ρ) at hn
  rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Check equality of native source maps through one cochain-natural
comparison. The proof is independent of the concrete geometric models. -/
theorem native_source_map_eq_of_cochain (N : C ⥤ B) (I : C ⥤ E)
    (J : B ⥤ V) [J.Faithful] (R : E ⥤ V) (η : N ⋙ J ≅ I ⋙ R)
    {Q P : C} {Z : V} (d : J.obj (N.obj P) ≅ Z)
    (g : Q ⟶ P) (w : N.obj Q ⟶ N.obj P)
    (s : R.obj (I.obj P) ⟶ Z) (t : R.obj (I.obj Q) ⟶ Z)
    (hd : d.hom = (η.app P).hom ≫ s)
    (hw : J.map w ≫ d.hom = (η.app Q).hom ≫ t)
    (hg : R.map (I.map g) ≫ s = t) : N.map g = w := by
  apply J.map_injective
  apply (cancel_mono d.hom).mp
  rw [hw, hd, ← Category.assoc]
  have hn : J.map (N.map g) ≫ (η.app P).hom =
      (η.app Q).hom ≫ R.map (I.map g) := η.hom.naturality g
  rw [hn, Category.assoc, hg]

end Diagram

/-- The square in which the open chart inclusion restricts to the
identity on the full punctured source. -/
theorem inclusion_region_isPullback :
    IsPullback (TopCat.ofHom (regionInclusion D)) (𝟙 D.region.top)
      (TopCat.ofHom D.inclusion) (TopCat.ofHom D.regionInclusion) := by
  letI : Mono (TopCat.ofHom D.inclusion) :=
    (TopCat.mono_iff_injective _).mpr D.inclusion_open.injective
  exact IsPullback.of_vert_isIso_mono ⟨rfl⟩

/-- The actual coefficient-one chart source unit disappears only after
the two specified open squares and their canonical coefficient maps. -/
theorem canonicalSourceUnit_region :
    let R := (openModuleRestriction ℝ
      (TopCat.ofHom (punctureInclusion D.target D.omitted))
      (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus
    R.map ((derivedPush (TopCat.ofHom D.map)).map
        (canonicalConstantDerivedPush ℝ realComplexPlaneModule (TopCat.ofHom D.inclusion)) ≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom D.inclusion)
        (TopCat.ofHom D.map)).inv.app (Chart.coefficient (space D).top)) ≫
        (regionComparison D).hom =
      (Submission.Lib.HS304CompactSourceFunctors.ambientOpenBaseChange
        (TestSpace.sphere (2 * j + 3)) D.target D.region (puncture D.target D.omitted)
        D.map D.projection D.regionInclusion (punctureInclusion D.target D.omitted)
        D.regionInclusion_open (punctureInclusion_open D.target D.omitted)
        D.isPullback).hom.app (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) ≫
      (derivedPush (TopCat.ofHom D.projection)).map D.restrictedCoefficientIso.hom := by
  exact canonicalConstantSourceMap_openBaseChange ℝ realComplexPlaneModule
    (TopCat.ofHom D.inclusion) (TopCat.ofHom D.map) (TopCat.ofHom D.projection)
    (TopCat.ofHom (regionInclusion D)) (TopCat.ofHom D.regionInclusion)
    (TopCat.ofHom (punctureInclusion D.target D.omitted))
    (regionInclusion_open D) D.regionInclusion_open
    (punctureInclusion_open D.target D.omitted)
    (inclusion_region_isPullback D) D.isPullback (region_isPullback D)

/-- The native puncture comparison in cochain form, with the actual
inclusion and restriction components retained. -/
theorem coreRestrictionCochainIso_hom_formula (B : TestCategory D.target.top) :
    ((coreRestrictionCochainIso D T).app B).hom =
      ((T.localTheory.restrictionUnderlying D.target (puncture D.target D.omitted)
        (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted)).app
          ((T.inclusionDuality D.target).functor.obj B)).hom ≫
      (restriction T D.target D.omitted).map
        ((localInclusion (T.localData D.target)).map
          ((T.inclusionUnderlying D.target).app B).hom) ≫
      (Submission.Lib.HS304SheetGeometry.restrictionDerivedIso
        (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted)
        (T.localTheory.ambientRestriction D.target (puncture D.target D.omitted)
          (punctureInclusion D.target D.omitted)
          (punctureInclusion_open D.target D.omitted))).hom.app B.obj := by
  have h := congrArg (fun e => e.hom.app B.obj)
    (ambientRestrictionPullbackIso_cochain
      (punctureInclusion D.target D.omitted)
      (punctureInclusion_open D.target D.omitted)
      (T.localTheory.ambientRestriction D.target (puncture D.target D.omitted)
        (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted)))
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at h
  simp only [coreRestrictionCochainIso, nativeCoreOpenAmbientIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Iso.app_hom, Category.assoc]
  erw [h]
  rfl

/-- The frozen regional comparison in the same cochain frame as the
actual whole-chart native source maps. -/
theorem comparison_cochain :
    let R := (openModuleRestriction ℝ
      (TopCat.ofHom (punctureInclusion D.target D.omitted))
      (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus
    (D.comparison T).hom =
      ((coreRestrictionCochainIso D T).app
        ((T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).functor.obj
          (spherePlane T).obj)).hom ≫
      R.map (((T.underlyingPush (TestSpace.sphere (2 * j + 3)) D.target D.map).app
        (spherePlane T).obj).hom ≫
          (derivedPush (TopCat.ofHom D.map)).map (planeCoefficientMap T)) ≫
      (Submission.Lib.HS304CompactSourceFunctors.ambientOpenBaseChange
        (TestSpace.sphere (2 * j + 3)) D.target D.region (puncture D.target D.omitted)
        D.map D.projection D.regionInclusion (punctureInclusion D.target D.omitted)
        D.regionInclusion_open (punctureInclusion_open D.target D.omitted)
        D.isPullback).hom.app (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) ≫
      (derivedPush (TopCat.ofHom D.projection)).map D.restrictedCoefficientIso.hom := by
  let δ := Submission.Lib.HS304SheetGeometry.restrictionDerivedIso
    (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted)
    (T.localTheory.ambientRestriction D.target (puncture D.target D.omitted)
      (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted))
  let F := derivedPush (TopCat.ofHom D.map)
  let p := ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) D.target D.map).app
    (spherePlane T).obj).hom ≫ F.map (planeCoefficientMap T)
  have hn := δ.hom.naturality p
  dsimp only
  rw [coreRestrictionCochainIso_hom_formula]
  simp only [Data.comparison, Data.ambientIso, restrictedAmbientIso,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom, Functor.map_comp,
    Category.assoc]
  simp only [p, F, Functor.map_comp, Category.assoc] at hn
  erw [reassoc_of% hn]
  rfl

/-- The source class in the cochain comparison on the whole target core. -/
theorem nativeSourceMap_cochain
    (A : LocalCategory (T.localData (space D)))
    (c : A.obj ≅ Chart.coefficient (space D).top)
    {B : TestCategory (space D).top}
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    (localInclusion (T.localData (puncture D.target D.omitted))).map
        (nativeSourceMap D T A c a) ≫ (D.comparison T).hom =
      ((coreRestrictionCochainIso D T).app
        ((T.push (space D) D.target (map D)).functor.obj B)).hom ≫
      (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.map
          ((T.underlyingPush (space D) D.target (map D)).app B).hom ≫
        regionalSourceMap D T A c a := by
  rw [nativeSourceMap_comparison, nativePushCochainIso_hom_factor, Category.assoc]

/-- The class defined through the frozen Data.comparison is exactly the
punctured push of the canonical GLOBAL open lift. This is an equality of
native maps, retaining the literal native composition comparison. -/
theorem canonicalLiftedSourceMap_eq_nativeSourceMap {B : TestCategory (space D).top}
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶
      (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj) :
    canonicalLiftedSourceMap D T a =
      nativeSourceMap D T _ (nativeCoefficientUnitIso D T) a := by
  let S := TestSpace.sphere (2 * j + 3)
  let N := (restrictedCoreFunctor T D.target D.omitted).functor
  let J := localInclusion (T.localData (puncture D.target D.omitted))
  let I := testInclusion D.target.top
  let F := derivedPush (TopCat.ofHom D.inclusion)
  let G := derivedPush (TopCat.ofHom D.map)
  let H := derivedPush (TopCat.ofHom (map D))
  let R := (openModuleRestriction ℝ
    (TopCat.ofHom (punctureInclusion D.target D.omitted))
    (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus
  let α := derivedPushforwardCompIso ℝ (TopCat.ofHom D.inclusion) (TopCat.ofHom D.map)
  let η := T.underlyingPush S D.target D.map
  let ηw := T.underlyingPush (space D) D.target (map D)
  let g := globalCanonicalSourceMap D T a
  let p := (canonicalOpenSourceClassEquiv T S (space D) D.inclusion
    D.inclusion_open B (spherePlane T).obj).symm a
  let m := ((T.underlyingPush (space D) S D.inclusion).app B).inv ≫
    (testInclusion S.top).map p ≫ planeCoefficientMap T
  let ρ := sourceCoefficientMap D T _ (nativeCoefficientUnitIso D T) a
  let u := canonicalConstantDerivedPush ℝ realComplexPlaneModule (TopCat.ofHom D.inclusion)
  let b := (Submission.Lib.HS304CompactSourceFunctors.ambientOpenBaseChange
    S D.target D.region (puncture D.target D.omitted)
    D.map D.projection D.regionInclusion (punctureInclusion D.target D.omitted)
    D.regionInclusion_open (punctureInclusion_open D.target D.omitted)
    D.isPullback).hom.app (Chart.coefficient S.top) ≫
    (derivedPush (TopCat.ofHom D.projection)).map D.restrictedCoefficientIso.hom
  let c := (regionComparison D).hom
  have hm : m ≫ u = F.map ρ := by
    simpa only [m, u, F, ρ, p, S, Category.assoc] using
      canonicalLift_coefficient_factorization D T B a
  have hu : R.map (G.map u ≫ (α.app (Chart.coefficient (space D).top)).inv) ≫ c = b :=
    canonicalSourceUnit_region D
  have hcalc := sourceFactorization_under_open_square F G H R α m u ρ b c hm hu
  have hg : I.map g ≫ (η.app (spherePlane T).obj).hom ≫ G.map (planeCoefficientMap T) =
      (ηw.app B).hom ≫ (α.app B.obj).hom ≫ G.map m := by
    have h := congrArg (fun z => z ≫ G.map (planeCoefficientMap T))
      (globalCanonicalSourceMap_ambient D T a)
    simpa only [g, m, I, G, η, ηw, α, p, S, Iso.app_hom, Iso.app_inv,
      Functor.map_comp, Category.assoc] using h
  have hgR : R.map (I.map g) ≫
      R.map ((η.app (spherePlane T).obj).hom ≫ G.map (planeCoefficientMap T)) =
      R.map (ηw.app B).hom ≫ R.map ((α.app B.obj).hom ≫ G.map m) := by
    simp only [← R.map_comp, Category.assoc]
    exact congrArg R.map hg
  have hx : R.map (I.map g) ≫
      (R.map ((η.app (spherePlane T).obj).hom ≫ G.map (planeCoefficientMap T)) ≫ b) =
      R.map (ηw.app B).hom ≫ R.map (H.map ρ) ≫ c := by
    rw [← Category.assoc, hgR, Category.assoc]
    erw [hcalc]
  exact native_source_map_eq_of_cochain N I J R (coreRestrictionCochainIso D T)
    (D.comparison T) g (nativeSourceMap D T _ (nativeCoefficientUnitIso D T) a)
    (R.map ((η.app (spherePlane T).obj).hom ≫ G.map (planeCoefficientMap T)) ≫ b)
    (R.map (ηw.app B).hom ≫ R.map (H.map ρ) ≫ c)
    (comparison_cochain D T)
    (nativeSourceMap_cochain D T _ (nativeCoefficientUnitIso D T) a) hx

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
