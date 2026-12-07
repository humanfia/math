import Submission.Obl.hs304_sheet_projector_conjugacy.NativeRestrictionIso
import Submission.Obl.hs304_sheet_projector_conjugacy.FiniteSourceComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance nestedCutoffDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nestedCutoffCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nestedCutoffLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The exact pushed native functor restricted first to a specified open
target, and then to a neighborhood within that target. -/
def nativeNestedOpenPush {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (k : C(Z.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    (O : Opens Z.top) :=
  (T.push X Y f).functor ⋙ (T.inclusionDuality Y).functor ⋙
    (T.localTheory.restrict Y Z k hk).functor ⋙
    (T.localTheory.restrict Z (openSpace Z O) (localOpenInclusion Z O)
      (localOpenInclusion_open Z O)).functor

theorem nativeNestedOpenPush_additive {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (k : C(Z.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    (O : Opens Z.top) : (nativeNestedOpenPush T X Y Z f k hk O).Additive := by
  letI := T.pushAdditive X Y f
  letI := (T.inclusionDuality Y).additive
  letI := (T.localTheory.restrict Y Z k hk).additive
  letI := (T.localTheory.restrict Z (openSpace Z O) (localOpenInclusion Z O)
    (localOpenInclusion_open Z O)).additive
  dsimp [nativeNestedOpenPush]
  infer_instance

namespace NativeLabelCutoff

variable {X : TestSpace} {ι : Type} [Fintype ι]
    (A : TestCategory X.top) (hA : HasCutoffs A.obj)
    (U : Opens X.top) (β : LocallyConstant U ι)
    (K : Set X.top) (hK : IsCompact K) (hKU : K ⊆ U)

/-- The cutoff row is split epimorphic on a neighborhood inside any
specified open target, including the punctured target. -/
theorem exists_native_nested_sum_retraction_splitEpi {j : ℕ} (T : Geometry j)
    (Y Z : TestSpace) (f : C(X.top, Y.top)) (hf : IsClosedMap f)
    (k : C(Z.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    (y : Z.top) (hy : f ⁻¹' {k y} ⊆ K)
    {P : TestCategory X.top} (i : P ⟶ A) (p : A ⟶ P) (hp : i ≫ p = 𝟙 P) :
    ∃ W : Opens Z.top, y ∈ W ∧
      IsSplitEpi ((nativeNestedOpenPush T X Y Z f k hk W).map
        (nativeSumHom A hA U β K hK hKU ≫ p)) := by
  obtain ⟨O, hyO, hiso⟩ := exists_native_map_isIso A hA U β K hK hKU T Y f hf (k y) hy
  let W : Opens Z.top := (Opens.map (TopCat.ofHom k)).obj O
  refine ⟨W, hyO, ?_⟩
  let v := (T.inclusionDuality Y).functor.map
    ((T.push X Y f).functor.map (nativeSumHom A hA U β K hK hKU))
  have h₀ : IsIso ((T.localTheory.restrict Y (openSpace Y O) (localOpenInclusion Y O)
      (localOpenInclusion_open Y O)).functor.map v) := by
    letI := hiso
    change IsIso ((nativeOpenPush T X Y f O).map (nativeSumHom A hA U β K hK hKU))
    rw [nativeSumHom_eq, CategoryTheory.Functor.map_comp]
    infer_instance
  have h₁ : IsIso ((nativeNestedOpenPush T X Y Z f k hk W).map
      (nativeSumHom A hA U β K hK hKU)) :=
    nativeNestedRestriction_map_isIso_of_image_subset T.localTheory Y Z (openSpace Z W)
      k (localOpenInclusion Z W) hk (localOpenInclusion_open Z W) v O
      (fun w => w.2) h₀
  letI := h₁
  exact ⟨⟨mapCutoffRetractionSplitEpi (nativeNestedOpenPush T X Y Z f k hk W)
    (nativeSumHom A hA U β K hK hKU) i p hp⟩⟩

end NativeLabelCutoff

end
end Submission.Obl.hs304_sheet_projector_conjugacy
