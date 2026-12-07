import Submission.Obl.hs304_reduced_stage_chain.NativeRowMaps
import Submission.Obl.hs304_reduced_stage_chain.CenteredNative
import Submission.Obl.hs304_reduced_stage_chain.ReducedRowAlgebra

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
  (s : Bool) (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

abbrev flattenedBoundary {Q : Type*} [AddCommGroup Q]
    (δ : Q →+ WittGroup (nativeBoundaryDuality T hT W U m s)) :=
  (nativeSupportNeighborFlattenWittEquivalence T hT s W U m).toAddMonoidHom.comp δ

include hRC

/-- The preceding support inclusion is onto when `W` is centered and
the overlap contains a point. -/
theorem centeredFurther_surjective (hW : CenteredPositive (2 * j + 3) W)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W ∩ U) :
    Function.Surjective (nativeMapWittGroup (nativeFurtherInclusion T hT W U m s)) :=
  surjective_of_equivalence_factor _ (nativeSupportFlattenWittEquivalence T hT s W U m)
    (nativeMapWittGroup (nativeNested T hT
      (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left) m))
    (nativeFurtherInclusion_apply T hT W U m s)
    (centeredNative_nested_surjective T hT hRC s (W ∩ U) W hW Set.inter_subset_left p hp m)

/-- At the boundary target, the original augmentation has the same
kernel as the inclusion into the centered larger region. -/
theorem centeredBoundary_augmentation_exact (hW : CenteredPositive (2 * j + 3) W)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W ∩ U)
    {Q : Type*} [AddCommGroup Q]
    (δ : Q →+ WittGroup (nativeBoundaryDuality T hT W U m s))
    (range : BoundaryRange (nativeFurther_exact T hT W U m s)
      (nativeDuality_exact T hT s W m) (nativeFurtherInclusion T hT W U m s) δ) :
    Function.Exact (flattenedBoundary T hT s W U m δ)
      (nativeMapWittGroup (nativeAugmentation T hT s (W ∩ U) (m + 1))) :=
  exact_of_injective_augmentation _
    (nativeMapWittGroup (nativeNested T hT
      (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left) (m + 1)))
    _ (nativeMapWittGroup (nativeAugmentation T hT s W (m + 1)))
    (centeredNative_kernel_exact T hT hRC s (m + 1) (W ∩ U) W hW Set.inter_subset_left p hp _
      (nativeSupportBoundaryRange T hT s W U m δ range))
    (centeredNative_augmentation_bijective T hT hRC s W hW p hp.1 (m + 1)).1
    (fun x => (augmentation_nested T hT
      (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left)
      (m + 1) x).symm)

/-- The quotient map is onto if the support being killed is a centered
region. Only its original boundary range and point augmentation are used. -/
theorem centeredProjection_surjective (hI : CenteredPositive (2 * j + 3) (W ∩ U))
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W ∩ U)
    (δ : WittGroup (nativeSupportQuotientDuality T hT W U m s) →+
      WittGroup (nativeBoundaryDuality T hT W U m s))
    (hex : Function.Exact (nativeMapWittGroup (nativeSupportProjection T hT W U m s)) δ)
    (range : BoundaryRange (nativeFurther_exact T hT W U m s)
      (nativeDuality_exact T hT s W m) (nativeFurtherInclusion T hT W U m s) δ) :
    Function.Surjective (nativeMapWittGroup (nativeSupportProjection T hT W U m s)) := by
  let e := nativeSupportNeighborFlattenWittEquivalence T hT s W U m
  let I := nativeNested T hT
    (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left) (m + 1)
  have hinj : Function.Injective (nativeMapWittGroup I) :=
    injective_of_comp_eq _ (nativeMapWittGroup (nativeAugmentation T hT s W (m + 1)))
      (nativeMapWittGroup (nativeAugmentation T hT s (W ∩ U) (m + 1)))
      (augmentation_nested T hT
        (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left) (m + 1))
      (centeredNative_augmentation_bijective T hT hRC s (W ∩ U) hI p hp (m + 1)).1
  apply surjective_of_zero_boundary _ δ e hex
  intro q
  have hn := (nativeSupportBoundaryRange T hT s W U m δ range (e (δ q))).mp ⟨q, rfl⟩
  have hz : nativeMapWittGroup I (e (δ q)) = 0 :=
    (congrArg (nativeMapWittGroup I) hn.choose_spec.1).symm.trans
      ((nativeMapWittGroup_class I hn.choose).trans
        (nativeWittClass_neutral _ hn.choose_spec.2))
  exact hinj (hz.trans (nativeMapWittGroup I).map_zero.symm)

/-- The image of the centered killed support is exactly the image of the
actual point section in `W`, giving the exact point-quotient row. -/
theorem centeredPoint_exact (hI : CenteredPositive (2 * j + 3) (W ∩ U))
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W ∩ U)
    (hex : Function.Exact (nativeMapWittGroup (nativeFurtherInclusion T hT W U m s))
      (nativeMapWittGroup (nativeSupportProjection T hT W U m s))) :
    Function.Exact (nativeMapWittGroup (nativePointSection T hT s W p hp.1 m))
      (nativeMapWittGroup (nativeSupportProjection T hT W U m s)) :=
  exact_point_of_generated_equivalence _ _ (nativeSupportFlattenWittEquivalence T hT s W U m)
    (nativeMapWittGroup (nativeNested T hT
      (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left) m))
    _ (nativeMapWittGroup (nativePointSection T hT s (W ∩ U) p hp m))
    (nativeFurtherInclusion_apply T hT W U m s)
    (nested_pointSection T hT
      (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W) le_rfl Set.inter_subset_left)
      m p hp hp.1)
    (centeredNative_point_surjective T hT hRC s (W ∩ U) hI p hp m) hex

end
end Submission.Obl.hs304_reduced_stage_chain
