-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CarrierCofinality.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CarrierImages
import Submission.Obl.hs304_verdier_core_stability.PolyhedronReduction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves ZeroObject

noncomputable section

local instance carrierCofinalDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance carrierCofinalCore (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance carrierCofinalPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by dsimp [derivedPush]; infer_instance

variable {n : ℕ} (W : Opens (EuclideanSpace ℝ (Fin n))) (x₀ : W)
  (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin n))))

include hW

/-- Every literal generator factors through one connected compact chart
carrier. The source polyhedron and all canonical derived maps are retained. -/
theorem generator_in_carrier_image :
    generators (TopCat.of W) ≤
      fun A => ∃ R : CompactChartCarrier W x₀, R.ambientPush.essImage A := by
  intro A hA
  rcases hA with rfl | ⟨N, K, hK, g, ⟨e⟩⟩
  · obtain ⟨R, _⟩ := exists_compactChartCarrier W x₀ hW ∅ isCompact_empty (empty_subset _)
    letI : R.ambientPush.Additive := by
      dsimp [CompactChartCarrier.ambientPush]
      infer_instance
    exact ⟨R, ⟨0, ⟨R.ambientPush.mapZeroObject⟩⟩⟩
  · letI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
      (polyhedron_isCompact N K hK)
    let L : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' Set.range g
    have hL : IsCompact L := (isCompact_range g.continuous).image continuous_subtype_val
    have hLW : L ⊆ W := by
      rintro z ⟨w, _, rfl⟩
      exact w.property
    obtain ⟨R, hLR⟩ := exists_compactChartCarrier W x₀ hW L hL hLW
    let k : C(↥K.space, R.space.top) :=
      ⟨fun x => ⟨(g x).val, interior_subset (hLR ⟨g x, ⟨x, rfl⟩, rfl⟩)⟩,
        (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
    have hk : TopCat.ofHom k ≫ TopCat.ofHom R.inclusion = TopCat.ofHom g := by
      ext x
      rfl
    let B := Submission.Obl.hs304_verdier_core_stability.polyhedronConstant N K hK
    let c : derivedPush (TopCat.ofHom g) ≅
        derivedPush (TopCat.ofHom k) ⋙ derivedPush (TopCat.ofHom R.inclusion) :=
      eqToIso (congrArg (fun f => derivedPush f) hk.symm) ≪≫
        Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ
          (TopCat.ofHom k) (TopCat.ofHom R.inclusion)
    exact ⟨R, ⟨(testPush (TopCat.ofHom k)).obj B, ⟨(c.app B.obj).symm ≪≫ e.symm⟩⟩⟩

/-- Thick generation adds only retracts after passing to the directed
union of the full closed-carrier images. -/
theorem testObjects_le_carrier_retracts :
    testObjects (TopCat.of W) ≤ ObjectProperty.retractClosure
      (fun A => ∃ R : CompactChartCarrier W x₀, R.ambientPush.essImage A) := by
  obtain ⟨R, _⟩ := exists_compactChartCarrier W x₀ hW ∅ isCompact_empty (empty_subset _)
  letI : Nonempty (CompactChartCarrier W x₀) := ⟨R⟩
  letI : ∀ R : CompactChartCarrier W x₀, R.ambientPush.essImage.IsTriangulated :=
    fun R => R.ambientPush_image_triangulated
  exact triangEnvelope_le_directed_retracts
    (fun R : CompactChartCarrier W x₀ => R.ambientPush.essImage)
    carrier_images_directed (generators (TopCat.of W)) (generator_in_carrier_image W x₀ hW)

/-- The usable cofinality endpoint: every chart test object is a retract
of the actual closed push of a test object on one connected compact carrier. -/
theorem testObject_retract_carrierPush (A : TestCategory (TopCat.of W)) :
    ∃ (R : CompactChartCarrier W x₀) (B : TestCategory R.space.top),
      Nonempty (Retract A.obj (R.ambientPush.obj B)) := by
  obtain ⟨Y, ⟨R, B, ⟨e⟩⟩, ⟨r⟩⟩ := testObjects_le_carrier_retracts W x₀ hW A.obj A.property
  exact ⟨R, B, ⟨r.trans e.symm.retract⟩⟩

end
end Submission.hs304_concrete_character_measures.Descent
