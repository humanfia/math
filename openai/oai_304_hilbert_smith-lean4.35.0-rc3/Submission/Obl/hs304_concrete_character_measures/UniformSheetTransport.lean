import Submission.Obl.hs304_sheet_projector_conjugacy.CompatibleComparison
import Submission.Obl.hs304_sheet_projector_conjugacy.FiniteSourceComparison
import Submission.Obl.hs304_concrete_character_measures.NativeNestedGermNeighborhood

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Submission.Obl.hs304_concrete_character_measures
namespace Sheet

open Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance uniformSheetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance uniformSheetTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance uniformSheetLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Finite source phase transport preserves the pairing on ONE native
neighborhood of an arbitrary target locus with compact source preimage.
The finite cutoff source construction is adapted above from o217/x0861;
the whole-locus restriction and preservation argument are new here. -/
theorem sourcePhase_preserves_on_neighborhood {j : ℕ} (T : Geometry j) (X V : TestSpace)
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
          (sourceCircleIso T U (β.map z)).hom ≫ e.inv.app (spherePlane T).obj)
    (K : Set V.top) (hK : IsCompact (f ⁻¹' (k '' K))) :
    ∃ W : Opens V.top, K ⊆ W ∧
      let R := T.localTheory.restrict V (openSpace V W) (localOpenInclusion V W)
        (localOpenInclusion_open V W)
      let A := R.mapForm (restrictedPlanePushForm T X V f k hk)
      R.functor.map u ≫ A.pairing.hom ≫
        (T.localTheory.duality (openSpace V W)).map (R.functor.map u) = A.pairing.hom := by
  let S := TestSpace.sphere (2 * j + 3)
  obtain ⟨A₀, i₀, p₀, hp, hA⟩ := cutoffEnvelope S T.orientation.obj
  let K₀ := f ⁻¹' (k '' K)
  have hK₀ : IsCompact K₀ := hK
  have hKU : K₀ ⊆ U := by
    rintro x ⟨y, hy, heq⟩
    exact hU y (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using heq.symm)
  let N := LabelCutoff.neighborhood A₀.obj hA U β K₀ hK₀ hKU
  let d := NativeLabelCutoff.hom A₀ hA U β K₀ hK₀ hKU
  have hd : IsIso ((restrictTo N).map ((testInclusion S.top).map d)) :=
    LabelCutoff.sumMap_isIso A₀.obj hA U β K₀ hK₀ hKU
  obtain ⟨W, hW, hdW⟩ := exists_native_nested_denominator_neighborhood T S X V f
    hf.isClosedMap k hk N d hd K
    (LabelCutoff.subset_neighborhood A₀.obj hA U β K₀ hK₀ hKU)
  refine ⟨W, hW, ?_⟩
  let R := T.localTheory.restrict V (openSpace V W) (localOpenInclusion V W)
    (localOpenInclusion_open V W)
  let F := (T.push S X f).functor ⋙ (T.inclusionDuality X).functor ⋙
    (T.localTheory.restrict X V k hk).functor ⋙ R.functor
  let H := (T.localTheory.proper (openSpace S U) V g hg).functor
  letI : F.Additive := by
    letI := T.pushAdditive S X f
    letI := (T.inclusionDuality X).additive
    letI := (T.localTheory.restrict X V k hk).additive
    letI := R.additive
    dsimp only [F]
    infer_instance
  letI : IsIso (F.map d) := hdW
  haveI : IsIso (F.map (NativeLabelCutoff.nativeSumHom A₀ hA U β K₀ hK₀ hKU)) := by
    rw [NativeLabelCutoff.nativeSumHom_eq, CategoryTheory.Functor.map_comp]
    change IsIso (F.map (NativeLabelCutoff.nativeSumIso A₀ hA U β K₀ hK₀ hKU).hom ≫ F.map d)
    infer_instance
  let hsplit := mapCutoffRetractionSplitEpi F
    (NativeLabelCutoff.nativeSumHom A₀ hA U β K₀ hK₀ hKU) i₀ p₀ hp
  let v := pushedSourceCircleIsometry T X V U f g k hf hg hk sq (β.map z)
  have heq : R.functor.map u = R.functor.map v.iso.hom := by
    have h := finiteSourceComparisons_eq T U β z A₀ hA K₀ hK₀ hKU p₀ F
      (H ⋙ R.functor) (isoWhiskerRight e R.functor)
      (isoWhiskerRight (compatibleSourcePushIso T X V U f g k hf hg hk sq) R.functor)
      hsplit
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
end Sheet
end Submission.Obl.hs304_concrete_character_measures
