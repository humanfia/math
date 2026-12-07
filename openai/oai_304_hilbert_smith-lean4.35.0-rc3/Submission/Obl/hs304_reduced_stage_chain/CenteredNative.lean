import Submission.Obl.hs304_reduced_stage_chain.Kernel
import Submission.Lib.HS304ReducedExcisionInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304ReducedExcisionInputs

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T) (hRC : RegionContraction T)

include hRC

/-- The original augmentation of a centered region is bijective. -/
theorem centeredNative_augmentation_bijective (s : Bool)
    (Y : Set (TestSpace.sphere (2 * j + 3)).top) (hY : CenteredPositive (2 * j + 3) Y)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ Y) (m : ℕ) :
    Function.Bijective (nativeMapWittGroup (nativeAugmentation T hT s Y m)) := by
  rcases hY with ⟨k, l, F, c, hF, hc, rfl⟩
  exact region_augmentation_bijective T hT hRC s l F c p hF hc hp m

/-- A centered region is reached by the actual point section at any of
its points. -/
theorem centeredNative_point_surjective (s : Bool)
    (Y : Set (TestSpace.sphere (2 * j + 3)).top) (hY : CenteredPositive (2 * j + 3) Y)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ Y) (m : ℕ) :
    Function.Surjective (nativeMapWittGroup (nativePointSection T hT s Y p hp m)) := by
  rcases hY with ⟨k, l, F, c, hF, hc, rfl⟩
  intro x
  exact ⟨(region_class_eq_section T hT hRC s l F c p hF hc hp m x).choose,
    (region_class_eq_section T hT hRC s l F c p hF hc hp m x).choose_spec.symm⟩

/-- Every smaller supported native group containing the chosen point
maps onto the centered region group. -/
theorem centeredNative_nested_surjective (s : Bool)
    (I Y : Set (TestSpace.sphere (2 * j + 3)).top) (hY : CenteredPositive (2 * j + 3) Y)
    (hI : I ⊆ Y) (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ I) (m : ℕ) :
    Function.Surjective (nativeMapWittGroup
      (nativeNested T hT (nativeProp_mono (s := s) (s' := s) le_rfl hI) m)) := by
  rcases hY with ⟨k, l, F, c, hF, hc, rfl⟩
  exact region_nested_surjective T hT hRC s l F c p hF hc (hI hp) m
    (nativeProp_mono (s := s) (s' := s) le_rfl hI) hp

/-- Actual-neutral boundary range and the centered contraction give the
missing direct native kernel position. -/
theorem centeredNative_kernel_exact (s : Bool) (m : ℕ)
    (I Y : Set (TestSpace.sphere (2 * j + 3)).top) (hY : CenteredPositive (2 * j + 3) Y)
    (hI : I ⊆ Y) (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ I)
    {Q : Type*} [AddCommGroup Q] (δ : Q →+ nativeWitt T hT s I m)
    (range : ∀ x, x ∈ δ.range ↔ x ∈ neutralImageClasses
      (nativeNested T hT (nativeProp_mono (s := s) (s' := s) le_rfl hI) m)) :
    Function.Exact δ (nativeMapWittGroup
      (nativeNested T hT (nativeProp_mono (s := s) (s' := s) le_rfl hI) m)) := by
  rcases hY with ⟨k, l, F, c, hF, hc, rfl⟩
  exact region_kernel_exact T hT m hRC s l F c p hF hc I hp hI δ range

end
end Submission.Obl.hs304_reduced_stage_chain
