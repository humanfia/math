-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Base.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.Region
import Submission.Obl.hs304_hemisphere_two_region_base.BaseSplit
import Submission.Obl.hs304_hemisphere_two_region_base.QuotientEquivalence
import Submission.Obl.hs304_hemisphere_two_region_base.SupportedCover
import Submission.Obl.hs304_hemisphere_two_region_base.BaseAlgebra
import Submission.Obl.hs304_hemisphere_two_region_base.Stages
import Submission.Obl.hs304_hemisphere_two_region_base.SupportedPresentation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

/-!
# The two-region base

The last hemisphere stage `W_d = R_a ∪ R_b` is a disjoint union of two centered positive
regions. In the native degree-`m` Witt groups, both the semialgebraic and the continuous
groups of `W_d` are spanned by the two regions (object splitting), the continuous one
freely (Verdier quotient by one region), and the comparison of each region is bijective
(region contraction). So the semialgebraic-to-continuous comparison of `W_d` is bijective.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SignatureAlgebra
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- Any two paths of nested inclusions agree on Witt groups. -/
theorem nested_comp {s₁ s₂ s₃ : Bool} {W₁ W₂ W₃ : Set (TestSpace.sphere (2 * j + 3)).top}
    (h₁ : nativeProp (2 * j + 3) s₁ W₁ ≤ nativeProp (2 * j + 3) s₂ W₂)
    (h₂ : nativeProp (2 * j + 3) s₂ W₂ ≤ nativeProp (2 * j + 3) s₃ W₃)
    (h₃ : nativeProp (2 * j + 3) s₁ W₁ ≤ nativeProp (2 * j + 3) s₃ W₃) (m : ℕ)
    (x : nativeWitt T hT s₁ W₁ m) :
    nativeMapWittGroup (nativeNested T hT h₂ m) (nativeMapWittGroup (nativeNested T hT h₁ m) x) =
      nativeMapWittGroup (nativeNested T hT h₃ m) x :=
  nativeMap_comp_eq_of_isometry_after (nativeNested T hT h₁ m) (nativeNested T hT h₂ m)
    (nativeNested T hT h₃ m) (nativeInclusion T hT s₃ W₃ m) (fun X =>
      isometryTrans (nativeNestedIsometry T hT h₂ m _)
        (isometryTrans (nativeNestedIsometry T hT h₁ m X)
          (isometrySymm (nativeNestedIsometry T hT h₃ m X)))) x

/-- The base stage, its two regions and their elementary facts. -/
abbrev baseStage (j : ℕ) : Set (TestSpace.sphere (2 * j + 3)).top :=
  Stages.stage (2 * j + 3) (2 * j + 3)

abbrev regionA (j : ℕ) : Set (TestSpace.sphere (2 * j + 3)).top :=
  Stages.leftPiece (2 * j + 3) (2 * j + 3)

abbrev regionB (j : ℕ) : Set (TestSpace.sphere (2 * j + 3)).top :=
  Stages.rightPiece (2 * j + 3) (2 * j + 3)

theorem regionA_isOpen : IsOpen (regionA j) := Stages.positiveRegion_isOpen _ _
theorem regionB_isOpen : IsOpen (regionB j) := Stages.positiveRegion_isOpen _ _

theorem regions_disjoint : Disjoint (regionA j) (regionB j) :=
  Set.disjoint_iff_inter_eq_empty.mpr (Stages.left_inter_right_last _)

theorem baseStage_eq : baseStage j = regionA j ∪ regionB j := Stages.stage_eq_union _ _

theorem regionA_le (s : Bool) :
    nativeProp (2 * j + 3) s (regionA j) ≤ nativeProp (2 * j + 3) s (baseStage j) :=
  nativeProp_mono le_rfl (Stages.leftPiece_subset _ _)

theorem regionB_le (s : Bool) :
    nativeProp (2 * j + 3) s (regionB j) ≤ nativeProp (2 * j + 3) s (baseStage j) :=
  nativeProp_mono le_rfl (Stages.rightPiece_subset _ _)

theorem trueFalse_le (W : Set (TestSpace.sphere (2 * j + 3)).top) :
    nativeProp (2 * j + 3) true W ≤ nativeProp (2 * j + 3) false W :=
  nativeProp_mono (sphereObjects_true_le_false _) (Set.Subset.refl W)

variable (hRC : RegionContraction T) (m : ℕ)

include hRC in
/-- The native augmentation of the first region is bijective. -/
theorem regionA_augmentation_bijective (s : Bool) :
    Function.Bijective (nativeMapWittGroup (nativeAugmentation T hT s (regionA j) m)) :=
  region_augmentation_bijective T hT hRC s (Stages.coordFun (2 * j + 3))
    (Stages.leftFamily (2 * j + 3) (2 * j + 3)) (Stages.center (2 * j + 3) (Fin.last _))
    (Stages.leftPiece_nonempty (2 * j + 3) (2 * j + 3) le_rfl).choose
    (Stages.leftFamily_nonempty _ _) (Stages.leftFamily_center _ _ le_rfl)
    (Stages.leftPiece_nonempty (2 * j + 3) (2 * j + 3) le_rfl).choose_spec m

include hRC in
/-- The native augmentation of the second region is bijective. -/
theorem regionB_augmentation_bijective (s : Bool) :
    Function.Bijective (nativeMapWittGroup (nativeAugmentation T hT s (regionB j) m)) :=
  region_augmentation_bijective T hT hRC s (Stages.coordFun (2 * j + 3))
    (Stages.rightFamily (2 * j + 3) (2 * j + 3)) (Stages.center (2 * j + 3) ⟨2 * j + 3, by omega⟩)
    (Stages.rightPiece_nonempty (2 * j + 3) (2 * j + 3) le_rfl).choose
    (Stages.rightFamily_nonempty _ _) (Stages.rightFamily_center _ _ (by omega))
    (Stages.rightPiece_nonempty (2 * j + 3) (2 * j + 3) le_rfl).choose_spec m

include hRC in
/-- The semialgebraic-to-continuous comparison of a region is bijective. -/
theorem regionA_comparison_bijective :
    Function.Bijective (nativeMapWittGroup (nativeNested T hT (trueFalse_le (regionA j)) m)) :=
  bijective_of_comp_left _ _ _ (augmentation_nested T hT (trueFalse_le (regionA j)) m)
    (regionA_augmentation_bijective T hT hRC m false) (regionA_augmentation_bijective T hT hRC m true)

include hRC in
theorem regionB_comparison_bijective :
    Function.Bijective (nativeMapWittGroup (nativeNested T hT (trueFalse_le (regionB j)) m)) :=
  bijective_of_comp_left _ _ _ (augmentation_nested T hT (trueFalse_le (regionB j)) m)
    (regionB_augmentation_bijective T hT hRC m false) (regionB_augmentation_bijective T hT hRC m true)

local instance baseFurtherTriangulated (s : Bool) (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  cofinalCoreFurtherTriangulated _ _ _ _

section Union

variable (W : Set (TestSpace.sphere (2 * j + 3)).top) (hW : W = regionA j ∪ regionB j)

include hW in
theorem union_isOpen : IsOpen W := hW ▸ regionA_isOpen.union regionB_isOpen

include hW in
theorem regionA_le' (s : Bool) :
    nativeProp (2 * j + 3) s (regionA j) ≤ nativeProp (2 * j + 3) s W :=
  nativeProp_mono le_rfl (hW ▸ Set.subset_union_left)

include hW in
theorem regionB_le' (s : Bool) :
    nativeProp (2 * j + 3) s (regionB j) ≤ nativeProp (2 * j + 3) s W :=
  nativeProp_mono le_rfl (hW ▸ Set.subset_union_right)

include hW in
theorem union_cover :
    (⟨regionB j, regionB_isOpen⟩ : Opens (TestSpace.sphere (2 * j + 3)).top) ⊔
      ⟨regionA j, regionA_isOpen⟩ = ⟨W, union_isOpen W hW⟩ := by
  apply Opens.ext
  change regionB j ∪ regionA j = W
  rw [hW, Set.union_comm]

/-- Objects supported in both regions vanish. -/
theorem union_both_zero (X : NativeCat j false W)
    (hB : furtherNativeSupport (j := j) false W (regionB j) X)
    (hA : furtherNativeSupport (j := j) false W (regionA j) X) : IsZero X := by
  have h0 : IsZero ((nativeAmbient false W).obj X) := by
    rw [Submission.Obl.hs304_compact_source_germ_calculus.ambient_isZero_iff]
    intro x r
    by_cases hxB : x ∈ hB.choose
    · by_cases hxA : x ∈ hA.choose
      · exact absurd (Set.mem_inter (hA.choose_spec.2.1 hxA) (hB.choose_spec.2.1 hxB))
          (by rw [regions_disjoint.inter_eq]; exact id)
      · exact hA.choose_spec.2.2 x hxA r
    · exact hB.choose_spec.2.2 x hxB r
  rw [IsZero.iff_id_eq_zero]
  apply (nativeAmbient false W).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h0.eq_of_src _ _

/-- The inclusion of the first region, followed by the Verdier quotient by the second
region, is an equivalence. -/
theorem union_quotient_isEquivalence (cofinality : NativeOpenCoverCofinality) :
    (composeExact (nativeNested T hT (regionA_le' W hW false) m)
      (Verdier.nativeQuotientFunctor (furtherNativeSupport (j := j) false W (regionB j))
        (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
        (furtherNativeSupport_dual T hT false W (regionB j) m))).functor.IsEquivalence :=
  quotient_comp_isEquivalence (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
    (furtherNativeSupport (j := j) false W (regionB j))
    (furtherNativeSupport (j := j) false W (regionA j))
    (furtherNativeSupport_dual T hT false W (regionB j) m)
    (nativeNested T hT (regionA_le' W hW false) m)
    (union_both_zero W)
    (fun X => X.property.2)
    (fun Y => ⟨(nativeNested T hT (regionB_le' W hW false) m).functor.obj
        (basePart (regionB j) (regionA j) regionB_isOpen regionA_isOpen
          regions_disjoint.symm false W (hW ▸ (Set.union_comm _ _).le) Y),
      basePart (regionA j) (regionB j) regionA_isOpen regionB_isOpen regions_disjoint false W
        ((hW ▸ (Set.union_comm _ _).le).trans (Set.union_comm _ _).le) Y,
      (basePart (regionB j) (regionA j) regionB_isOpen regionA_isOpen
        regions_disjoint.symm false W (hW ▸ (Set.union_comm _ _).le) Y).property.2,
      ⟨baseSplitIso T hT (regionB j) (regionA j) regionB_isOpen regionA_isOpen
        regions_disjoint.symm false W (hW ▸ (Set.union_comm _ _).le)
        (regionB_le' W hW false) (regionA_le' W hW false) m Y⟩⟩)
    (sphereCoreCoverCofinal cofinality (2 * j + 3) false _ _ _ (union_cover W hW))

include hRC in
/-- On the continuous side, the two regions span the union freely. -/
theorem union_sum_injective (cofinality : NativeOpenCoverCofinality)
    (u : nativeWitt T hT false (regionA j) m) (v : nativeWitt T hT false (regionB j) m)
    (h : nativeMapWittGroup (nativeNested T hT (regionA_le' W hW false) m) u +
      nativeMapWittGroup (nativeNested T hT (regionB_le' W hW false) m) v = 0) :
    u = 0 ∧ v = 0 :=
  haveI := union_quotient_isEquivalence T hT m W hW cofinality
  sum_injective _ _
    (nativeMapWittGroup (Verdier.nativeQuotientFunctor (furtherNativeSupport (j := j) false W (regionB j))
      (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
      (furtherNativeSupport_dual T hT false W (regionB j) m)))
    (nativeMapWittGroup (composeExact (nativeNested T hT (regionA_le' W hW false) m)
      (Verdier.nativeQuotientFunctor (furtherNativeSupport (j := j) false W (regionB j))
        (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
        (furtherNativeSupport_dual T hT false W (regionB j) m))))
    (nativeMapWittGroup (nativeAugmentation T hT false W m))
    (nativeMapWittGroup (nativeAugmentation T hT false (regionB j) m))
    (fun u => (DFunLike.congr_fun (nativeMapWittGroup_composeExact _ _) u).symm)
    (nativeMapWittGroup_bijective_of_equivalence _).1
    (fun v => (DFunLike.congr_fun (nativeMapWittGroup_composeExact
        (nativeNested T hT (regionB_le' W hW false) m) _) v).symm.trans
      (quotient_class_zero (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
        (furtherNativeSupport (j := j) false W (regionB j))
        (furtherNativeSupport_dual T hT false W (regionB j) m)
        (nativeNested T hT (regionB_le' W hW false) m) (fun X => X.property.2) v))
    (augmentation_nested T hT (regionB_le' W hW false) m)
    (regionB_augmentation_bijective T hT hRC m false).1 u v h

include hRC hW in
/-- The semialgebraic-to-continuous comparison of the union of the two regions is bijective. -/
theorem union_comparison_bijective (cofinality : NativeOpenCoverCofinality) :
    Function.Bijective (nativeMapWittGroup (supportedNativeFunctor T hT W m)) :=
  comparison_bijective
    (nativeMapWittGroup (nativeNested T hT (regionA_le' W hW true) m))
    (nativeMapWittGroup (nativeNested T hT (regionB_le' W hW true) m))
    (nativeMapWittGroup (nativeNested T hT (regionA_le' W hW false) m))
    (nativeMapWittGroup (nativeNested T hT (regionB_le' W hW false) m))
    (nativeMapWittGroup (supportedNativeFunctor T hT W m))
    (nativeMapWittGroup (nativeNested T hT (trueFalse_le (regionA j)) m))
    (nativeMapWittGroup (nativeNested T hT (trueFalse_le (regionB j)) m))
    (native_sum_surjective T hT (regionA j) (regionB j) regionA_isOpen regionB_isOpen
      regions_disjoint true W (hW ▸ le_rfl) (regionA_le' W hW true) (regionB_le' W hW true) m)
    (native_sum_surjective T hT (regionA j) (regionB j) regionA_isOpen regionB_isOpen
      regions_disjoint false W (hW ▸ le_rfl) (regionA_le' W hW false) (regionB_le' W hW false) m)
    (union_sum_injective T hT hRC m W hW cofinality)
    (regionA_comparison_bijective T hT hRC m) (regionB_comparison_bijective T hT hRC m)
    (fun u => (nested_comp T hT (regionA_le' W hW true) (trueFalse_le W)
        (nativeProp_mono (sphereObjects_true_le_false _) (hW ▸ Set.subset_union_left)) m u).trans
      (nested_comp T hT (trueFalse_le (regionA j)) (regionA_le' W hW false)
        (nativeProp_mono (sphereObjects_true_le_false _) (hW ▸ Set.subset_union_left)) m u).symm)
    (fun v => (nested_comp T hT (regionB_le' W hW true) (trueFalse_le W)
        (nativeProp_mono (sphereObjects_true_le_false _) (hW ▸ Set.subset_union_right)) m v).trans
      (nested_comp T hT (trueFalse_le (regionB j)) (regionB_le' W hW false)
        (nativeProp_mono (sphereObjects_true_le_false _) (hW ▸ Set.subset_union_right)) m v).symm)

include hRC hW in
/-- The reduced comparison of the union of the two regions is an integral isomorphism. -/
theorem union_reduced_bound (cofinality : NativeOpenCoverCofinality) :
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound
      (supportedNativeReducedComparison T hT W m).map 1 :=
  reducedComparison_base _ _ (exponentBound_one_of_bijective _
    (union_comparison_bijective T hT hRC m W hW cofinality))

end Union

end

end Submission.Obl.hs304_hemisphere_two_region_base
