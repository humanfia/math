-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PureSourceMaps.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_compact_character_class_covariance.ExactCohomologyScalar
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedEmbeddingExact
import Submission.Lib.HS304PointWitt.PointCoefficients
import Submission.Lib.HS304SignatureAlgebra.HeartHomology
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

/-! The single-source observation is due to o254/x1309's message to x1314
at 2026-10-28 16:22 UTC. Only the source homeomorphism push is exact here;
an arbitrary subsequent outgoing push is allowed to have higher images. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance pureSourceMapsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pureSourceMapsCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pureSourceMapsLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance pureSourceMapsSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pureSourceMapsAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance pureSourceMapsTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X
local instance pureSourceMapsPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- For a genuine single-degree ambient object, its scalar cohomology
component determines the exact derived endomorphism. -/
theorem ambient_end_eq_scalar_of_single (X : TopCat.{0}) (q : ℤ)
    (A : Ambient X) (F : RealSheaf X)
    (e : A ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj F)
    (u : End A) (c : ℝ)
    (hu : (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map u = c • 𝟙 _) :
    u = c • 𝟙 _ := by
  let I := DerivedCategory.Plus.ι (C := RealSheaf X)
  let H := DerivedCategory.homologyFunctor (RealSheaf X) q
  letI : H.Linear ℝ := Submission.Lib.HS304PointWitt.derived_homology_linear q
  let d := I.mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) q).app F
  apply I.map_injective
  apply (cancel_epi d.inv).mp
  apply (cancel_mono d.hom).mp
  apply Submission.Lib.HS304SignatureAlgebra.homology_map_injective_single q
  have h : H.map (I.map u) = c • 𝟙 _ := hu
  have hs : H.map (I.map (c • 𝟙 A)) = c • 𝟙 _ := by
    erw [I.map_smul, I.map_id, H.map_smul, H.map_id]
  simpa only [Functor.map_comp, Category.assoc] using congrArg
    (fun v => H.map d.inv ≫ v ≫ H.map d.hom) (h.trans hs.symm)


/-- The actual core homeomorphism push of any source single is a single
in the same degree, through its specified native comparison. -/
def nativeHomeoSingleIso {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : X.top ≃ₜ Y.top) (q : ℤ) (B : TestCategory X.top) (F : RealSheaf X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj F) :
    ((T.push X Y (g : C(X.top, Y.top))).functor.obj B).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y.top) q).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom
          (g : C(X.top, Y.top)))).obj F) := by
  let f := TopCat.ofHom (g : C(X.top, Y.top))
  letI := closedEmbeddingPushforward_exact (K := ℝ) f g.isClosedEmbedding
  exact (T.underlyingPush X Y (g : C(X.top, Y.top))).app B ≪≫
    (derivedPush f).mapIso eB ≪≫
    exactDerivedSingleIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) q F

/-- The specified native outgoing push retains an EXACT scalar, with no
assumption that its ordinary direct image is exact. -/
theorem nativePush_map_exact_scalar {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) {B : TestCategory X.top} (u : End B) (c : ℝ)
    (hu : u = c • 𝟙 _) :
    (T.push X Y f).functor.map u = c • 𝟙 _ := by
  let I := testInclusion Y.top
  let P := (T.push X Y f).functor
  let e := (T.underlyingPush X Y f).app B
  let R := derivedPush (TopCat.ofHom f)
  letI : R.Linear ℝ := derivedPush_linear (TopCat.ofHom f)
  apply I.map_injective
  apply (cancel_mono e.hom).mp
  have hn := (T.underlyingPush X Y f).hom.naturality u
  change I.map (P.map u) ≫ e.hom =
    e.hom ≫ R.map ((testInclusion X.top).map u) at hn
  rw [hn, hu]
  change e.hom ≫ R.map (c • 𝟙 B.obj) = (c • 𝟙 _) ≫ e.hom
  erw [R.map_smul, R.map_id]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The ACTUAL target dual of that pushed defect has the identical
scalar. This uses Geometry.linear on an exact derived scalar equation. -/
theorem nativePush_dual_map_exact_scalar {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) {B : TestCategory X.top} (u : End B) (c : ℝ)
    (hu : u = c • 𝟙 _) :
    (T.duality Y).map ((T.push X Y f).functor.map u) = c • 𝟙 _ := by
  rw [nativePush_map_exact_scalar T X Y f u c hu, T.linear, Duality.map_id]

section ScalarNorm

variable {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [Linear ℝ C] [Linear ℝ B]

/-- Exact scalarity survives any further linear push, even when that
push has arbitrarily many nonzero cohomology objects. -/
theorem map_exact_scalar (F : C ⥤ B) [F.Linear ℝ]
    {A : C} (u : End A) (c : ℝ) (hu : u = c • 𝟙 _) :
    F.map u = c • 𝟙 _ := by rw [hu, F.map_smul, F.map_id]

/-- If the actual dual of the scalar source map has the same scalar,
the full source pairing block is multiplied by a nonnegative square. -/
theorem scalar_pairing_block_norm [HasShift C ℤ] {D : Duality C} (F : C ⥤ B) [F.Linear ℝ]
    {A A' : C} (a : End A) (b : End A') (p : A ⟶ D.obj A') (c : ℝ)
    (ha : a = c • 𝟙 _) (hb : D.map b = c • 𝟙 _) :
    F.map (a ≫ p ≫ D.map b) = (c * c) • F.map p ∧ 0 ≤ c * c := by
  constructor
  · rw [ha, hb, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, F.map_smul]
  · exact mul_self_nonneg c

end ScalarNorm
end
end Submission.hs304_concrete_character_measures.Descent
