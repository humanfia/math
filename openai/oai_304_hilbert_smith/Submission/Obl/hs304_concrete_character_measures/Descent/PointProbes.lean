-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PointProbes.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompactProbes
import Submission.Obl.hs304_compact_character_class_covariance.NativeComposition
import Submission.Obl.hs304_compact_cylinder_neutral.IntervalScalarUnit
import Submission.Obl.hs304_compact_source_germ_calculus.GermFinal

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_local_dual_stalk_costalk_zero
open scoped Classical

noncomputable section

local instance pointProbeDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pointProbeCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pointProbeSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pointProbeAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance pointProbeT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CharacterGeometry.testT2 X
local instance pointProbePointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance pointProbePointCompact : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton
local instance pointProbePointNonempty : Nonempty TestSpace.point.top := ⟨⟨0, rfl⟩⟩
local instance pointProbeBallCompact (n : ℕ) : CompactSpace (TestSpace.closedBall n).top := by
  change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance
local instance pointProbeBallPreconnected (n : ℕ) :
    PreconnectedSpace (TestSpace.closedBall n).top := by
  exact isPreconnected_iff_preconnectedSpace.mp Metric.isPreconnected_closedBall

/-- An evaluated natural end has the same scalar on isomorphic source
objects. No shift compatibility of the natural end is assumed. -/
theorem natEnd_scalar_of_iso {C B : Type*} [Category* C] [Category* B]
    [Preadditive B] [Linear ℝ B] (F : C ⥤ B) (τ : F ⟶ F)
    {A A' : C} (e : A ≅ A') (c : ℝ) (h : τ.app A = c • 𝟙 _) :
    τ.app A' = c • 𝟙 _ := by
  apply (cancel_epi (F.map e.hom)).mp
  rw [τ.naturality e.hom, h]
  simp

/-- Scalar coefficients are unique whenever the evaluated object is nonzero. -/
theorem end_scalar_unique {B : Type*} [Category* B] [Preadditive B] [Linear ℝ B]
    {A : B} (hA : ¬ IsZero A) {u : End A} {c d : ℝ}
    (hc : u = c • 𝟙 _) (hd : u = d • 𝟙 _) : c = d := by
  exact smul_left_injective ℝ
    (fun hz => hA ((IsZero.iff_id_eq_zero A).mpr hz)) (hc.symm.trans hd)

/-- The actual shifted point object in the chart core. -/
def pointProbe {j : ℕ} (T : Geometry j) (W : TestSpace) (q : ℤ) (x : W.top) :
    TestCategory W.top :=
  (T.push TestSpace.point W (ContinuousMap.const TestSpace.point.top x)).functor.obj
    (T.pointObject⟦-q⟧)

def shiftedPointProbeIso {j : ℕ} (T : Geometry j) (q : ℤ) :
    (T.pointObject⟦-q⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) q).obj
        (realConstant TestSpace.point.top) :=
  ((testInclusion TestSpace.point.top).commShiftIso (-q)).app T.pointObject ≪≫
    (shiftFunctor _ (-q)).mapIso T.pointObjectIso ≪≫ shiftedConstantSingleIso _ q

/-- The source probe itself is the actual skyscraper single. -/
def pointProbeSourceIso {j : ℕ} (T : Geometry j) (W : TestSpace)
    (q : ℤ) (x : W.top) :
    (pointProbe T W q x).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf W.top) q).obj
        ((skyscraperSheafFunctor x).obj (ModuleCat.of ℝ ℝ)) :=
  (T.underlyingPush TestSpace.point W (ContinuousMap.const TestSpace.point.top x)).app
      (T.pointObject⟦-q⟧) ≪≫
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top x))).mapIso
      (shiftedPointProbeIso T q) ≪≫
    singletonDerivedConstantPushIso TestSpace.point.top W.top ⟨0, rfl⟩ x q

/-- After outgoing direct image the point probe is exactly the skyscraper
single at its actual image point. -/
def pointProbePushIso {j : ℕ} (T : Geometry j) (W Y : TestSpace)
    (f : C(W.top, Y.top)) (q : ℤ) (x : W.top) :
    (derivedPush (TopCat.ofHom f)).obj (pointProbe T W q x).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y.top) q).obj
        ((skyscraperSheafFunctor (f x)).obj (ModuleCat.of ℝ ℝ)) :=
  (probePushIso T TestSpace.point W Y (ContinuousMap.const TestSpace.point.top x) f).app
      (T.pointObject⟦-q⟧) ≪≫
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top (f x)))).mapIso
      (shiftedPointProbeIso T q) ≪≫
    singletonDerivedConstantPushIso TestSpace.point.top Y.top ⟨0, rfl⟩ (f x) q

def pointProbeCohomologyIso {j : ℕ} (T : Geometry j) (W Y : TestSpace)
    (f : C(W.top, Y.top)) (q : ℤ) (x : W.top) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).obj
        ((derivedPush (TopCat.ofHom f)).obj (pointProbe T W q x).obj) ≅
      (skyscraperSheafFunctor (f x)).obj (ModuleCat.of ℝ ℝ) :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).mapIso
      (pointProbePushIso T W Y f q x) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf Y.top) q).app _

theorem pointProbeCohomology_not_isZero {j : ℕ} (T : Geometry j) (W Y : TestSpace)
    (f : C(W.top, Y.top)) (q : ℤ) (x : W.top) :
    ¬ IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).obj
      ((derivedPush (TopCat.ofHom f)).obj (pointProbe T W q x).obj)) := by
  intro hz
  have hs := hz.of_iso (pointProbeCohomologyIso T W Y f q x).symm
  let S := (skyscraperSheafFunctor (f x)).obj (ModuleCat.of ℝ ℝ)
  have hid : (𝟙 S) = (0 : S ⟶ S) := hs.eq_of_src _ _
  let e := skyscraperEvaluation (K := ℝ) (f x) ⊤ (by trivial)
  have h := congrArg (fun u : S ⟶ S => e.inv ≫ u.hom.app (op ⊤) ≫ e.hom) hid
  change e.inv ≫ 𝟙 _ ≫ e.hom = e.inv ≫ 0 ≫ e.hom at h
  have hR : (𝟙 (ModuleCat.of ℝ ℝ)) = (0 : ModuleCat.of ℝ ℝ ⟶ _) := by
    simpa only [Category.id_comp, Iso.inv_hom_id, comp_zero, zero_comp] using h
  have h1 := congrArg (fun u : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => u.hom 1) hR
  exact one_ne_zero h1

/-- All pushed point probes lying on one connected closed source have
one scalar, including those in different fibres of the outgoing map. -/
theorem connected_probe_point_scalar {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (B W Y : TestSpace) [PreconnectedSpace B.top]
    (k : C(B.top, W.top)) (f : C(W.top, Y.top))
    (hfk : IsClosedMap (f.comp k)) (q : ℤ) (B₀ : TestCategory B.top)
    (eB₀ : B₀.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf B.top) q).obj
      (realConstant B.top))
    (θ : testInclusion W.top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion W.top ⋙ derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ x : B.top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          (θ.app (pointProbe T W q (k x))) = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := probe_naturalEnd_homology_scalar T hT B W Y k f hfk q B₀ eB₀ θ
  refine ⟨c, ?_⟩
  intro x
  let A := (T.push TestSpace.point B (ContinuousMap.const TestSpace.point.top x)).functor.obj
    (T.pointObject⟦-q⟧)
  let e : (T.push B W k).functor.obj A ≅ pointProbe T W q (k x) :=
    (nativeCompositionIso T TestSpace.point B W
      (ContinuousMap.const TestSpace.point.top x) k).app (T.pointObject⟦-q⟧)
  exact natEnd_scalar_of_iso
    (testInclusion W.top ⋙ derivedPush (TopCat.ofHom f) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q)
    (whiskerRight θ (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q)) e c (hc A)

def shiftedBallProbeIso {j : ℕ} (T : Geometry j) (n : ℕ) (q : ℤ) :
    (T.ballObject n⟦-q⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) q).obj
        (realConstant (TestSpace.closedBall n).top) :=
  ((testInclusion (TestSpace.closedBall n).top).commShiftIso (-q)).app (T.ballObject n) ≪≫
    (shiftFunctor _ (-q)).mapIso (T.ballObjectIso n) ≪≫ shiftedConstantSingleIso _ q

/-- A single scalar controls the actual degree-q point probes on an
entire path connected chart, despite the absence of a compact constant
object on that chart. The outgoing map is arbitrary. -/
theorem point_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (W Y : TestSpace) [PathConnectedSpace W.top]
    (f : C(W.top, Y.top)) (q : ℤ)
    (θ : testInclusion W.top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion W.top ⋙ derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ x : W.top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          (θ.app (pointProbe T W q x)) = c • 𝟙 _ := by
  let x₀ : W.top := Classical.choice (inferInstance : Nonempty W.top)
  obtain ⟨c, hc⟩ := connected_probe_point_scalar T hT TestSpace.point W Y
    (ContinuousMap.const TestSpace.point.top x₀) f
    (f.comp (ContinuousMap.const TestSpace.point.top x₀)).continuous.isClosedMap
    q (T.pointObject⟦-q⟧) (shiftedPointProbeIso T q) θ
  have hc₀ := hc ⟨0, rfl⟩
  refine ⟨c, ?_⟩
  intro x
  let γ := PathConnectedSpace.somePath x₀ x
  let e := Submission.Obl.hs304_compact_cylinder_neutral.ballOneIntervalHomeomorph
  let k : C((TestSpace.closedBall 1).top, W.top) :=
    γ.toContinuousMap.comp (e : C((TestSpace.closedBall 1).top, unitInterval))
  obtain ⟨d, hd⟩ := connected_probe_point_scalar T hT (TestSpace.closedBall 1) W Y
    k f (f.comp k).continuous.isClosedMap
    q (T.ballObject 1⟦-q⟧) (shiftedBallProbeIso T 1 q) θ
  have hd₀ : (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
      (θ.app (pointProbe T W q x₀)) = d • 𝟙 _ := by
    have hk : k (e.symm 0) = x₀ := by
      change γ (e (e.symm 0)) = x₀
      rw [e.apply_symm_apply, γ.source]
    exact hk ▸ hd (e.symm 0)
  have hdc : d = c :=
    end_scalar_unique (pointProbeCohomology_not_isZero T W Y f q x₀) hd₀ hc₀
  have hk : k (e.symm 1) = x := by
    change γ (e (e.symm 1)) = x
    rw [e.apply_symm_apply, γ.target]
  subst d
  exact hk ▸ hd (e.symm 1)

/-- The connected Euclidean chart appearing in the frozen obligation
therefore has one degree-q scalar on all its actual shifted point probes. -/
theorem chart_point_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (Y : TestSpace) (f : C(W, Y.top)) (q : ℤ)
    (θ : testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top ⋙
        derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top ⋙
        derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ x : W,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          (θ.app (pointProbe T (TestSpace.euclideanOpen (2 * j + 3) W) q x)) = c • 𝟙 _ := by
  letI : PathConnectedSpace (TestSpace.euclideanOpen (2 * j + 3) W).top :=
    isPathConnected_iff_pathConnectedSpace.mp
      (W.isOpen.isConnected_iff_isPathConnected.mp hW)
  exact point_naturalEnd_homology_scalar T
    (Submission.Obl.hs304_compact_source_germ_calculus.germLocalization j T)
    (TestSpace.euclideanOpen (2 * j + 3) W) Y f q θ

end
end Submission.hs304_concrete_character_measures.Descent
