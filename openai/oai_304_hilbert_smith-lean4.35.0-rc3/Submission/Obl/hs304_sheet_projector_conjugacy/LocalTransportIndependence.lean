import Submission.Obl.hs304_sheet_projector_conjugacy.CompatibleComparison
import Submission.Obl.hs304_sheet_projector_conjugacy.NestedCutoff

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance localTransportDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance localTransportCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance localTransportLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- A finite source phase transported by any natural comparison preserves
the actual native pairing locally on the target. -/
theorem sourcePhase_locally_preserves {j : ℕ} (T : Geometry j) (X V : TestSpace)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (g : C((openSpace (TestSpace.sphere (2 * j + 3)) U).top, V.top))
    (k : C(V.top, X.top)) (hf : IsProperMap f) (hg : IsProperMap g)
    (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom (sourceInclusion U))
      (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k))
    [IsIso (planeCoefficientMap T)] {ι : Type} [Fintype ι]
    (β : LocallyConstant U ι) (z : ι → Circle)
    (hU : ∀ y : V.top, f ⁻¹' {k y} ⊆ U)
    (e : (T.push (TestSpace.sphere (2 * j + 3)) X f).functor ⋙
        (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X V k hk).functor ≅
      sourceNativeRestriction T U ⋙
        (T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).functor)
    (u : (restrictedPlanePushForm T X V f k hk).obj ⟶
      (restrictedPlanePushForm T X V f k hk).obj)
    (hu : u = e.hom.app (spherePlane T).obj ≫
        (T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).functor.map
          (sourceCircleIso T U (β.map z)).hom ≫ e.inv.app (spherePlane T).obj) :
    ∀ y : V.top, ∃ W : Opens V.top, y ∈ W ∧
      let R := T.localTheory.restrict V (openSpace V W) (localOpenInclusion V W)
        (localOpenInclusion_open V W)
      let A := R.mapForm (restrictedPlanePushForm T X V f k hk)
      R.functor.map u ≫ A.pairing.hom ≫ (T.localTheory.duality (openSpace V W)).map
        (R.functor.map u) = A.pairing.hom := by
  intro y
  obtain ⟨A₀, i₀, p₀, hp, hA⟩ := cutoffEnvelope (TestSpace.sphere (2 * j + 3)) T.orientation.obj
  let K := f ⁻¹' {k y}
  have hK : IsCompact K := hf.isCompact_preimage isCompact_singleton
  obtain ⟨W, hyW, hsplit⟩ :=
    NativeLabelCutoff.exists_native_nested_sum_retraction_splitEpi
      A₀ hA U β K hK (hU y) T X V f hf.isClosedMap k hk y (fun _ h => h) i₀ p₀ hp
  refine ⟨W, hyW, ?_⟩
  let R := T.localTheory.restrict V (openSpace V W) (localOpenInclusion V W)
    (localOpenInclusion_open V W)
  let F := nativeNestedOpenPush T (TestSpace.sphere (2 * j + 3)) X V f k hk W
  let H := (T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).functor
  letI : F.Additive := nativeNestedOpenPush_additive T _ X V f k hk W
  let v := pushedSourceCircleIsometry T X V U f g k hf hg hk sq (β.map z)
  have heq : R.functor.map u = R.functor.map v.iso.hom := by
    have h := finiteSourceComparisons_eq T U β z A₀ hA K hK (hU y) p₀ F
      (H ⋙ R.functor) (isoWhiskerRight e R.functor)
      (isoWhiskerRight (compatibleSourcePushIso T X V U f g k hf hg hk sq) R.functor)
      hsplit.exists_splitEpi.some
    rw [hu]
    change _ = R.functor.map
      (pushedSourceCircleIsometry T X V U f g k hf hg hk sq (β.map z)).iso.hom
    rw [pushedSourceCircleIsometry_hom]
    simpa only [isoWhiskerRight_hom, isoWhiskerRight_inv, whiskerRight_app,
      Functor.comp_map, CategoryTheory.Functor.map_comp, H, F] using h
  change R.functor.map u ≫ (R.mapForm (restrictedPlanePushForm T X V f k hk)).pairing.hom ≫
      (T.localTheory.duality (openSpace V W)).map (R.functor.map u) = _
  rw [heq]
  exact (nativeMapIsometry R.toDualityFunctor v).preserves

end
end Submission.Obl.hs304_sheet_projector_conjugacy
