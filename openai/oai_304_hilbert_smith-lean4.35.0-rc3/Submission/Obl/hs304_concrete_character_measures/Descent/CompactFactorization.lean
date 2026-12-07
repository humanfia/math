-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CompactFactorization.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ConvexNeighborhoods
import Submission.Obl.hs304_concrete_character_measures.Descent.PointProbes
import Submission.Obl.hs304_open_support_witt_image.GeneratorRight

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_open_support_witt_image
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance factorDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance factorCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance factorCoreIso (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance
local instance factorSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X

/-- A compact connected carrier inside the actual Euclidean chart. -/
structure CompactSourceCarrier (n : ℕ) (W : Opens (EuclideanSpace ℝ (Fin n))) where
  carrier : Set (EuclideanSpace ℝ (Fin n))
  compact : IsCompact carrier
  connected : IsConnected carrier
  finiteConvex : FiniteConvexCover carrier
  subset : carrier ⊆ W

namespace CompactSourceCarrier

variable {n : ℕ} {W : Opens (EuclideanSpace ℝ (Fin n))} (C : CompactSourceCarrier n W)

def test : TestSpace where
  top := TopCat.of C.carrier
  euclidean := ⟨n, C.carrier, C.compact.isClosed.isLocallyClosed, ⟨Homeomorph.refl _⟩⟩

def inclusion : C(C.test.top, (TestSpace.euclideanOpen n W).top) :=
  ⟨fun x => ⟨x.val, C.subset x.property⟩, continuous_subtype_val.subtype_mk _⟩

local instance compactInstance : CompactSpace C.test.top :=
  isCompact_iff_compactSpace.mp C.compact
local instance connectedInstance : PreconnectedSpace C.test.top :=
  isPreconnected_iff_preconnectedSpace.mp C.connected.isPreconnected

/-- The carrier constant is a genuine compact-source object. This uses
the accepted finite-convex-union membership on arbitrary subspaces. -/
theorem constant_mem_test : testObjects C.test.top (realConstantComplex C.test.top) := by
  have h := Poly.subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    (EuclideanSpace ℝ (Fin n)) C.carrier C.carrier Set.Subset.rfl C.finiteConvex
  have hp : (Subtype.val : C.carrier → EuclideanSpace ℝ (Fin n)) ⁻¹' C.carrier = Set.univ := by
    ext x
    exact iff_true_intro x.property
  rw [hp] at h
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf C.test.top) 0
  let e : Poly.subsetCoefficientComplex C.test.top Set.univ ≅ realConstantComplex C.test.top :=
    J.mapIso (Submission.Obl.hs304_semialgebraic_sphere_duality.subsetCoefficientSheafUnivIso
      C.test.top) ≪≫
      J.mapIso (Poly.realConstantLocallyConstantIso C.test.top).symm
  exact (testObjects C.test.top).prop_of_iso e h

def constantObj : TestCategory C.test.top := ⟨realConstantComplex C.test.top, C.constant_mem_test⟩

def shiftedConstantIso (q : ℤ) :
    (C.constantObj⟦-q⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf C.test.top) q).obj
        (realConstant C.test.top) :=
  ((testInclusion C.test.top).commShiftIso (-q)).app C.constantObj ≪≫
    Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso _ q

end CompactSourceCarrier

/-- Every core object in a connected chart comes from a connected compact
finite-convex carrier. Accepted open-support object descent supplies the
interior object, which is then pushed to the compact carrier itself. -/
theorem chart_core_compact_factorization {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top) :
    ∃ (C : CompactSourceCarrier (2 * j + 3) W) (B : TestCategory C.test.top),
      Nonempty ((T.push C.test (TestSpace.euclideanOpen (2 * j + 3) W)
        C.inclusion).functor.obj B ≅ A) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  obtain ⟨K, hK, hA⟩ := (T.localData X).testCompactSupport A
  obtain ⟨x₀, hx₀⟩ := hW.nonempty
  obtain ⟨R, hR, hRc, hRf, hKR, _, hRW⟩ := finiteConvex_neighborhood_in_connected_open
    W.isOpen hW (hK.image continuous_subtype_val)
    (by rintro x ⟨w, _, rfl⟩; exact w.property) x₀ hx₀
  let C : CompactSourceCarrier (2 * j + 3) W := ⟨R, hR, hRc, hRf, hRW⟩
  let U : Opens X.top :=
    ⟨(Subtype.val : W → EuclideanSpace ℝ (Fin (2 * j + 3))) ⁻¹' interior R,
      isOpen_interior.preimage continuous_subtype_val⟩
  have hKU : K ⊆ U := by
    intro x hx
    exact hKR ⟨x, hx, rfl⟩
  let V := Submission.Obl.hs304_open_core_image_duality.testOpenSubspace X U
  let i : C(V.top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := U.isOpen.isOpenEmbedding_subtypeVal
  have hsupport : openSupport X V i A := by
    have hrange : K ⊆ Set.range i := fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩
    refine ⟨i ⁻¹' K, hi.isInducing.isCompact_preimage' hK hrange, ?_⟩
    intro x hx q
    exact hA x (fun hxK => hx ⟨⟨x, hKU hxK⟩, hxK, rfl⟩) q
  obtain ⟨B, ⟨e⟩⟩ := object_descent_of_cutoff T X V i hi A hsupport
    (testObjects_retractCutoff T X (generators_rightCutoff X) A.obj A.property)
  let k : C(V.top, C.test.top) :=
    ⟨fun u => ⟨u.val.val, interior_subset u.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hcomp : C.inclusion.comp k = i := by ext u; rfl
  let B' := (T.push V C.test k).functor.obj B
  refine ⟨C, B', ⟨?_⟩⟩
  have ecomp : (T.push C.test X C.inclusion).functor.obj B' ≅
      (T.push V X i).functor.obj B := by
    simpa only [B', Functor.comp_obj, hcomp] using
      (nativeCompositionIso T V C.test X k C.inclusion).app B
  exact ecomp ≪≫ e

/-- Every chart-core comparison defect is scalar on each cohomology
degree, simultaneously on all core objects. The outgoing map need not
be closed or proper: compact carriers provide that hypothesis locally
on the source, and paths identify their scalar with the point scalar. -/
theorem chart_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (Y : TestSpace) (f : C(W, Y.top)) (q : ℤ)
    (θ : testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top ⋙
        derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top ⋙
        derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map (θ.app A) = c • 𝟙 _ := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  let F := testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙ H
  let τ := Functor.whiskerRight θ H
  obtain ⟨c, hc⟩ := chart_point_naturalEnd_homology_scalar T W hW Y f q θ
  refine ⟨c, ?_⟩
  intro A
  obtain ⟨C, B, ⟨e⟩⟩ := chart_core_compact_factorization T W hW A
  letI : CompactSpace C.test.top := isCompact_iff_compactSpace.mp C.compact
  letI : PreconnectedSpace C.test.top :=
    isPreconnected_iff_preconnectedSpace.mp C.connected.isPreconnected
  letI : T2Space Y.top := Submission.Lib.HS304CharacterGeometry.testT2 Y
  obtain ⟨d, hd⟩ := probe_naturalEnd_homology_scalar T
    (germLocalization j T) C.test X Y C.inclusion f
    (f.comp C.inclusion).continuous.isClosedMap q
    (C.constantObj⟦-q⟧) (C.shiftedConstantIso q) θ
  have hAd : H.map (θ.app A) = d • 𝟙 _ :=
    natEnd_scalar_of_iso F τ e d (hd B)
  obtain ⟨x, hx⟩ := C.connected.nonempty
  let x' : C.test.top := ⟨x, hx⟩
  let P := (T.push TestSpace.point C.test
    (ContinuousMap.const TestSpace.point.top x')).functor.obj (T.pointObject⟦-q⟧)
  let ep : (T.push C.test X C.inclusion).functor.obj P ≅
      pointProbe T X q (C.inclusion x') :=
    (nativeCompositionIso T TestSpace.point C.test X
      (ContinuousMap.const TestSpace.point.top x') C.inclusion).app (T.pointObject⟦-q⟧)
  have hpd : H.map (θ.app (pointProbe T X q (C.inclusion x'))) = d • 𝟙 _ :=
    natEnd_scalar_of_iso F τ ep d (hd P)
  have hdc : d = c := end_scalar_unique
    (pointProbeCohomology_not_isZero T X Y f q (C.inclusion x')) hpd (hc (C.inclusion x'))
  simpa only [hdc] using hAd

end
end Submission.hs304_concrete_character_measures.Descent
