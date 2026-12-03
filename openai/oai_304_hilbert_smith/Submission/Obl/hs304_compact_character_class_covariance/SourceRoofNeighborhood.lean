import Submission.Obl.hs304_compact_character_class_covariance.SourceRoofLift
import Submission.Obl.hs304_compact_character_class_covariance.PullbackFactor
import Submission.Obl.hs304_compact_character_class_covariance.PreimageSquares

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance sourceRoofNeighborhoodChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance sourceRoofNeighborhoodRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)

/-- A roof valid near the whole source fiber lifts every transposed
target class on some target neighborhood. This uses closedness and the
actual canonical open-base-change mate. -/
theorem derivedClass_lift_near_fiber_of_source_roof {X Y N : TopCat.{0}}
    (f : X ⟶ Y) (hf : IsClosedMap f) (y : Y)
    (l : N ⟶ X) (hl : IsOpenEmbedding l) (hfiber : f ⁻¹' {y} ⊆ Set.range l)
    (P : Ambient Y) {A B M : Ambient X}
    (g : P ⟶ (derivedPushforward (R := ℝ) f).obj A)
    (p : (derivedPullback (R := ℝ) f).obj P ⟶ B) (a : B ⟶ A)
    (hgp : ((derivedPullbackPushforwardAdjunction (R := ℝ) f).homEquiv _ _).symm g = p ≫ a)
    (s : M ⟶ B) (t : M ⟶ A)
    (hs : IsIso ((derivedPullback (R := ℝ) l).map s))
    (ht : (derivedPullback (R := ℝ) l).map t =
      (derivedPullback (R := ℝ) l).map s ≫ (derivedPullback (R := ℝ) l).map a) :
    ∃ (W : Opens Y) (_hy : y ∈ W)
      (w : (derivedPullback (R := ℝ) (openInclusion W)).obj P ⟶
        (derivedPullback (R := ℝ) (openInclusion W)).obj
          ((derivedPushforward (R := ℝ) f).obj M)),
      w ≫ (derivedPullback (R := ℝ) (openInclusion W)).map
          ((derivedPushforward (R := ℝ) f).map t) =
        (derivedPullback (R := ℝ) (openInclusion W)).map g := by
  obtain ⟨W₀, hW₀, hy, hpre⟩ :=
    Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
      f hf y (Set.range l) hl.isOpen_range hfiber
  let W : Opens Y := ⟨W₀, hW₀⟩
  let u := openInclusion ((Opens.map f).obj W)
  have hrange : Set.range u ⊆ Set.range l := by
    rintro x ⟨z, rfl⟩
    exact hpre z.property
  obtain ⟨hiso, heq⟩ := derivedPullback_roof_of_range_subset l hl.isEmbedding u hrange
    s t a hs ht
  obtain ⟨w, hw⟩ := derivedClass_lift_of_source_roof_on_openSquare ℝ
    f (restrictedProjection f W) u (openInclusion W)
    (openInclusion_isOpenEmbedding ((Opens.map f).obj W))
    (openInclusion_isOpenEmbedding W) (preimageOpen_isPullback f W)
    P g p a hgp s t hiso heq
  exact ⟨W, hy, w, hw⟩

end
end Submission.Obl.hs304_compact_character_class_covariance
