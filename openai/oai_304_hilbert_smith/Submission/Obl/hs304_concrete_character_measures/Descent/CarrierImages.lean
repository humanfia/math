-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CarrierImages.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompactCarriers
import Submission.Obl.hs304_concrete_character_measures.Descent.DirectedImages
import Submission.Lib.HS304CompactSourceFunctors.TestPush
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedEmbeddings

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance carrierImageDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance carrierImageCore (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance carrierImagePushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance carrierImagePushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

variable {n : ℕ} {W : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : W}

namespace CompactChartCarrier

variable (R : CompactChartCarrier W x₀)

/-- The actual ambient closed direct image of the compact carrier core. -/
def ambientPush : TestCategory R.space.top ⥤ Ambient (TopCat.of W) :=
  testInclusion R.space.top ⋙ derivedPush (TopCat.ofHom R.inclusion)

def ambientPushFullyFaithful : R.ambientPush.FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful (testInclusion R.space.top)).comp
    (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.Embeddings.derivedInducingFullyFaithful
      ℝ (TopCat.ofHom R.inclusion) R.inclusion_closed.isEmbedding.isInducing)

local instance : R.ambientPush.Full := R.ambientPushFullyFaithful.full
local instance : R.ambientPush.CommShift ℤ := by dsimp [ambientPush]; infer_instance
local instance : R.ambientPush.IsTriangulated := by dsimp [ambientPush]; infer_instance

theorem ambientPush_image_triangulated : R.ambientPush.essImage.IsTriangulated := by
  infer_instance

/-- Enlarging a compact carrier enlarges the full triangulated image. The
comparison is the actual derived composition isomorphism. -/
theorem ambientPush_image_mono (S : CompactChartCarrier W x₀)
    (hRS : R.carrier ⊆ S.carrier) : R.ambientPush.essImage ≤ S.ambientPush.essImage := by
  let k : R.space.top ⟶ S.space.top := TopCat.ofHom
    ⟨fun x => ⟨x.val, hRS x.property⟩,
      continuous_subtype_val.subtype_mk (fun x => hRS x.property)⟩
  have hk : k ≫ TopCat.ofHom S.inclusion = TopCat.ofHom R.inclusion := by
    ext x
    rfl
  let c : derivedPush (TopCat.ofHom R.inclusion) ≅
      derivedPush k ⋙ derivedPush (TopCat.ofHom S.inclusion) :=
    eqToIso (congrArg (fun f => derivedPush f) hk.symm) ≪≫
      Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ k
        (TopCat.ofHom S.inclusion)
  rintro A ⟨B, ⟨e⟩⟩
  exact ⟨(testPush k).obj B, ⟨(c.app B.obj).symm ≪≫ e⟩⟩

end CompactChartCarrier

theorem carrier_images_directed :
    Directed (· ≤ ·) (fun R : CompactChartCarrier W x₀ => R.ambientPush.essImage) := by
  intro R S
  exact ⟨R.union S, R.ambientPush_image_mono _ (R.subset_union_left S),
    S.ambientPush_image_mono _ (R.subset_union_right S)⟩

end
end Submission.hs304_concrete_character_measures.Descent
