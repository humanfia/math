-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalChartCoefficients.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalOpenLiftUnit
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeChartIntertwining
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenConstantSource

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology Submission.Lib.HS304ProperSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_orbit_generator_eq_punctured_deck
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartCoefficientUnitDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartCoefficientUnitCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance chartCoefficientUnitLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance chartCoefficientUnitAdditive (R : Type) [Ring R]
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

/-- The coefficient-one unit becomes invertible on its source open.
Only the accepted canonical self-open square and identity unit are used. -/
theorem openConstantDerivedPush_pullback_isIso (R : Type) [Ring R]
    (A : ModuleCat.{0} R) {X Y : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    IsIso ((derivedPullback (R := R) i).map (canonicalConstantDerivedPush R A i)) := by
  letI : Mono i := (TopCat.mono_iff_injective i).mpr hi.injective
  have sq : IsPullback (𝟙 X) (𝟙 X) i i :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have hid : IsOpenEmbedding (𝟙 X : X ⟶ X) := IsOpenEmbedding.id
  let L := (openModuleRestriction R i hi).rightDerivedFunctorPlus
  let F := derivedPushforward (R := R) (𝟙 X)
  let K := (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
    (constantModuleSheaf R A X)
  let b := (derivedPushforwardOpenSquareIso R i (𝟙 X) (𝟙 X) i hid hi sq).hom.app K
  let c := F.map (squareConstantRestrictionIso R A (𝟙 X) hid).hom
  letI : IsIso (canonicalConstantDerivedPush R A (𝟙 X)) :=
    canonicalConstantDerivedPush_isIso_of_iso R A (Iso.refl X)
  have h := canonicalConstantDerivedPush_openSquare R A i (𝟙 X) (𝟙 X) i hid hi sq
  haveI : IsIso (L.map (canonicalConstantDerivedPush R A i) ≫ b ≫ c) := by
    change IsIso (L.map (canonicalConstantDerivedPush R A i) ≫ b ≫ c)
    rw [h]
    infer_instance
  haveI : IsIso (L.map (canonicalConstantDerivedPush R A i)) :=
    (isIso_comp_right_iff _ (b ≫ c)).mp inferInstance
  exact (NatIso.isIso_map_iff (derivedOpenRestrictionPullbackIso R i hi)
    (canonicalConstantDerivedPush R A i)).mp inferInstance

/-- The coefficient frame is the actual adjoint transpose of the fixed
coefficient-one derived unit. This definition requires no equality of
unrelated constant restriction isomorphisms. -/
def openUnitCoefficientIso (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} [HasDerivedCategory.{1} (CoeffSheaf R X)]
    [HasDerivedCategory.{1} (CoeffSheaf R Y)] (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (derivedPullback (R := R) i).obj
      ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).obj
        (constantModuleSheaf R A Y)) ≅
      (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
        (constantModuleSheaf R A X) := by
  let adj := derivedPullbackPushforwardAdjunction (R := R) i
  let u := canonicalConstantDerivedPush R A i
  let m := ((adj.homEquiv _ _).symm u)
  letI := openConstantDerivedPush_pullback_isIso R A i hi
  letI := Embeddings.derivedInducingCounit_isIso R i hi.isEmbedding.isInducing
  haveI : IsIso m := by
    dsimp only [m]
    rw [Adjunction.homEquiv_counit]
    infer_instance
  exact asIso m

theorem openUnitCoefficientIso_hom (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} [HasDerivedCategory.{1} (CoeffSheaf R X)]
    [HasDerivedCategory.{1} (CoeffSheaf R Y)] (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openUnitCoefficientIso R A i hi).hom =
      ((derivedPullbackPushforwardAdjunction (R := R) i).homEquiv _ _).symm
        (canonicalConstantDerivedPush R A i) := rfl

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]

/-- The literal restricted sphere-plane object receives a canonical
constant-plane frame from its global coefficient unit. -/
def nativeCoefficientUnitIso :
    ((nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj).obj ≅
      Chart.coefficient (space D).top :=
  (nativeCoreOpenAmbientIso T (TestSpace.sphere (2 * j + 3)) (space D)
    D.inclusion D.inclusion_open).app (spherePlane T).obj ≪≫
  (derivedPullback (R := ℝ) (TopCat.ofHom D.inclusion)).mapIso
    (asIso (planeCoefficientMap T)) ≪≫
  openUnitCoefficientIso ℝ realComplexPlaneModule (TopCat.ofHom D.inclusion) D.inclusion_open

/-- Its map is the actual source transpose of the composite global
plane coefficient and coefficient-one open direct-image unit. -/
theorem nativeCoefficientUnitIso_hom :
    (nativeCoefficientUnitIso D T).hom =
      ((nativeCoreOpenAmbientIso T (TestSpace.sphere (2 * j + 3)) (space D)
        D.inclusion D.inclusion_open).app (spherePlane T).obj).hom ≫
      ((derivedPullbackPushforwardAdjunction (R := ℝ) (TopCat.ofHom D.inclusion)).homEquiv
        (spherePlane T).obj.obj (Chart.coefficient (space D).top)).symm
          (planeCoefficientMap T ≫ canonicalConstantDerivedPush ℝ realComplexPlaneModule
            (TopCat.ofHom D.inclusion)) := by
  simp only [nativeCoefficientUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, openUnitCoefficientIso_hom, Adjunction.homEquiv_counit,
    Functor.map_comp, Category.assoc]
  rfl

/-- The canonical global cutoff arrow factors through the exact global
coefficient-one unit by its whole-chart coefficient class. -/
theorem canonicalLift_coefficient_factorization
    (B : TestCategory (space D).top)
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶
      (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj) :
    let p := (canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
      (space D) D.inclusion D.inclusion_open B (spherePlane T).obj).symm a
    ((T.underlyingPush (space D) (TestSpace.sphere (2 * j + 3)) D.inclusion).app B).inv ≫
      (testInclusion (TestSpace.sphere (2 * j + 3)).top).map p ≫
      planeCoefficientMap T ≫ canonicalConstantDerivedPush ℝ realComplexPlaneModule
        (TopCat.ofHom D.inclusion) =
    (derivedPush (TopCat.ofHom D.inclusion)).map
      (sourceCoefficientMap D T _ (nativeCoefficientUnitIso D T) a) := by
  have h := canonicalOpenLift_ambient_factorization T (TestSpace.sphere (2 * j + 3))
    (space D) D.inclusion D.inclusion_open B (spherePlane T).obj a
    (Chart.coefficient (space D).top)
    (planeCoefficientMap T ≫ canonicalConstantDerivedPush ℝ realComplexPlaneModule
      (TopCat.ofHom D.inclusion))
  simpa only [sourceCoefficientMap, nativeCoefficientUnitIso_hom, Category.assoc] using h

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
