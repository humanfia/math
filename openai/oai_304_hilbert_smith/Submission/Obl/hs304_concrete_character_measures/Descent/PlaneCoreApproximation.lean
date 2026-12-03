-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PlaneCoreApproximation.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CutoffPlanes
import Submission.Obl.hs304_concrete_character_measures.Descent.SupportedSourceLift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 200000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus.Poly
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance planeApproxDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance planeApproxCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance planeApproxLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The specified native core inclusion has its literal ambient comparison. -/
def coreInclusionAmbientIso {j : ℕ} (T : Geometry j) (X : TestSpace) :
    (T.inclusionDuality X).functor ⋙ localInclusion (T.localData X) ≅ testInclusion X.top :=
  isoWhiskerRight (T.inclusionUnderlying X) (localInclusion (T.localData X))

/-- Lift an actual ambient core coefficient map through the full local inclusion. -/
def nativeCorePlaneMap {j : ℕ} (T : Geometry j) (X : TestSpace)
    (B : TestCategory X.top) (A : LocalCategory (T.localData X))
    (c : A.obj ≅ Chart.coefficient X.top) (ρ : B.obj ⟶ Chart.coefficient X.top) :
    (T.inclusionDuality X).functor.obj B ⟶ A :=
  (localInclusion (T.localData X)).preimage
    (((coreInclusionAmbientIso T X).app B).hom ≫ ρ ≫ c.inv)

theorem nativeCorePlaneMap_map {j : ℕ} (T : Geometry j) (X : TestSpace)
    (B : TestCategory X.top) (A : LocalCategory (T.localData X))
    (c : A.obj ≅ Chart.coefficient X.top) (ρ : B.obj ⟶ Chart.coefficient X.top) :
    (localInclusion (T.localData X)).map (nativeCorePlaneMap T X B A c ρ) =
      ((coreInclusionAmbientIso T X).app B).hom ≫ ρ ≫ c.inv :=
  (localInclusion (T.localData X)).map_preimage
    (X := (T.inclusionDuality X).functor.obj B) (Y := A) _

theorem nativeCorePlaneMap_pullback_isIso {j : ℕ} (T : Geometry j) (X : TestSpace)
    (B : TestCategory X.top) (A : LocalCategory (T.localData X))
    (c : A.obj ≅ Chart.coefficient X.top) (ρ : B.obj ⟶ Chart.coefficient X.top)
    {N : TopCat.{0}} (k : N ⟶ X.top) (hρ : IsIso ((derivedPullback (R := ℝ) k).map ρ)) :
    IsIso ((derivedPullback (R := ℝ) k).map
      ((localInclusion (T.localData X)).map (nativeCorePlaneMap T X B A c ρ))) := by
  rw [nativeCorePlaneMap_map, Functor.map_comp, Functor.map_comp]
  letI := hρ
  infer_instance

/-- Every compact set in the chart has an actual compact-source map into
the local coefficient plane, invertible on a neighborhood of that set.
Its source is the literal double of a real-line cutoff. -/
theorem exists_chart_plane_core_approximation {j : ℕ} (T : Geometry j)
    (n : ℕ) (W : Opens (EuclideanSpace ℝ (Fin n)))
    (F : Set (TestSpace.euclideanOpen n W).top) (hF : IsCompact F)
    (A : LocalCategory (T.localData (TestSpace.euclideanOpen n W)))
    (c : A.obj ≅ Chart.coefficient (TestSpace.euclideanOpen n W).top) :
    ∃ (O : Opens (TestSpace.euclideanOpen n W).top)
      (B : TestCategory (TestSpace.euclideanOpen n W).top)
      (a : (T.inclusionDuality (TestSpace.euclideanOpen n W)).functor.obj B ⟶ A),
      F ⊆ (O : Set (TestSpace.euclideanOpen n W).top) ∧
      IsIso ((derivedPullback (R := ℝ) (openInclusion O)).map
        ((localInclusion (T.localData (TestSpace.euclideanOpen n W))).map a)) := by
  let X := TestSpace.euclideanOpen n W
  obtain ⟨O, B, ρ, hFO, hρ⟩ := exists_chart_plane_ambient_cutoff n W F hF
  exact ⟨O, B, nativeCorePlaneMap T X B A c ρ, hFO,
    nativeCorePlaneMap_pullback_isIso T X B A c ρ (openInclusion O) hρ⟩

/-- Local invertibility of a chart class implies actual inverse-image
invertibility of its unique global core lift on the same source neighborhood. -/
theorem nativeOpenSourceClassEquiv_symm_pullback_isIso {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (B : TestCategory U.top) (A : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A)
    {N : TopCat.{0}} (k : N ⟶ U.top)
    (ha : IsIso ((derivedPullback (R := ℝ) k).map
      ((localInclusion (T.localData U)).map a))) :
    IsIso ((derivedPullback (R := ℝ) (k ≫ TopCat.ofHom i)).map
      ((testInclusion X.top).map ((nativeOpenSourceClassEquiv T X U i hi B A).symm a))) := by
  let p := (nativeOpenSourceClassEquiv T X U i hi B A).symm a
  let R := derivedPullback (R := ℝ) k
  let J := localInclusion (T.localData U)
  haveI : IsIso (((nativeCoreOpenRestriction T X U i hi ⋙ J) ⋙ R).map p) := by
    change IsIso (R.map (J.map ((nativeCoreOpenRestriction T X U i hi).map p)))
    rw [nativeOpenSourceClassEquiv_symm_restrict, J.map_comp, R.map_comp]
    letI := ha
    infer_instance
  let e := isoWhiskerRight (nativeCoreOpenAmbientIso T X U i hi) R
  haveI : IsIso (((testInclusion X.top ⋙ derivedPullback (R := ℝ) (TopCat.ofHom i)) ⋙ R).map p) :=
    (NatIso.isIso_map_iff e p).mp inferInstance
  let d := isoWhiskerLeft (testInclusion X.top) (derivedPullbackCompIso ℝ k (TopCat.ofHom i))
  exact (NatIso.isIso_map_iff d p).mpr
    (show IsIso (((testInclusion X.top ⋙ derivedPullback (R := ℝ) (TopCat.ofHom i)) ⋙ R).map p)
      from inferInstance)

end
end Submission.hs304_concrete_character_measures.Descent
