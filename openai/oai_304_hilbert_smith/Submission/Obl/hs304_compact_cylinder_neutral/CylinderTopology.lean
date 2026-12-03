import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Lib.HS304CharacterGeometry.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open Topology TopologicalSpace
open Submission.Lib.HS304SheafWitt

variable {X Z : TopCat.{0}}

/-- The projection of the specified cylinder model. -/
def cylinderProjection (e : unitInterval × X ≃ₜ Z) : C(Z, X) :=
  ⟨fun z => (e.symm z).2, continuous_snd.comp e.symm.continuous⟩

/-- The copy of the source over a specified interval coordinate. -/
def cylinderSlice (e : unitInterval × X ≃ₜ Z) (a : unitInterval) : C(X, Z) :=
  ⟨fun x => e (a, x), e.continuous.comp (continuous_const.prodMk continuous_id)⟩

@[simp] theorem cylinderProjection_slice (e : unitInterval × X ≃ₜ Z)
    (a : unitInterval) (x : X) : cylinderProjection e (cylinderSlice e a x) = x := by
  exact congrArg Prod.snd (e.symm_apply_apply (a, x))

theorem cylinderProjection_comp_slice (e : unitInterval × X ≃ₜ Z) (a : unitInterval) :
    (cylinderProjection e).comp (cylinderSlice e a) = ContinuousMap.id X := by
  ext x
  exact cylinderProjection_slice e a x

/-- Every slice is a closed embedding, also for a noncompact source. -/
theorem cylinderSlice_isClosedEmbedding (e : unitInterval × X ≃ₜ Z) (a : unitInterval) :
    IsClosedEmbedding (cylinderSlice e a) := by
  refine ⟨e.isEmbedding.comp (isEmbedding_prodMkRight a), ?_⟩
  have hr : Set.range (cylinderSlice e a) = e '' ({a} ×ˢ (Set.univ : Set X)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(a, x), ⟨Set.mem_singleton a, Set.mem_univ x⟩, rfl⟩
    · rintro ⟨⟨b, x⟩, ⟨hb, hx⟩, rfl⟩
      have : b = a := hb
      subst b
      exact ⟨x, rfl⟩
  rw [hr]
  exact e.isClosedMap _ (isClosed_singleton.prod isClosed_univ)

theorem cylinderSlice_isProper (e : unitInterval × X ≃ₜ Z) (a : unitInterval) :
    IsProperMap (cylinderSlice e a) := (cylinderSlice_isClosedEmbedding e a).isProperMap

/-- Distinct slices have disjoint closed images. -/
theorem cylinderSlice_disjoint (e : unitInterval × X ≃ₜ Z)
    (a b : unitInterval) (hab : a ≠ b) :
    Disjoint (Set.range (cylinderSlice e a)) (Set.range (cylinderSlice e b)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx⟩ ⟨y, hy⟩
  exact hab (congrArg Prod.fst (e.injective (hx.trans hy.symm)))

/-- Compactness transfers from the literal product to the specified model. -/
theorem cylinder_compact [CompactSpace X] (e : unitInterval × X ≃ₜ Z) :
    CompactSpace Z := e.compactSpace

/-- The projection of a compact cylinder is proper. -/
theorem cylinderProjection_isProper (X Z : TestSpace) [CompactSpace X.top]
    (e : unitInterval × X.top ≃ₜ Z.top) : IsProperMap (cylinderProjection e) := by
  let : CompactSpace Z.top := cylinder_compact e
  let : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  exact (cylinderProjection e).continuous.isProperMap

/-- The interior is an actual open subspace of the specified cylinder. -/
def cylinderInteriorOpen (e : unitInterval × X ≃ₜ Z) : Opens Z :=
  ⟨{z | (e.symm z).1 ∈ Set.Ioo (0 : unitInterval) 1},
    isOpen_Ioo.preimage (continuous_fst.comp e.symm.continuous)⟩

/-- Its test-space model is the accepted open-subspace construction. -/
noncomputable def cylinderInterior (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top) :
    TestSpace := Submission.Lib.HS304CharacterGeometry.openSpace Z (cylinderInteriorOpen e)

/-- The literal open inclusion of the interior. -/
def cylinderInteriorInclusion (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) : C((cylinderInterior X Z e).top, Z.top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem cylinderInteriorInclusion_isOpenEmbedding (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) :
    IsOpenEmbedding (cylinderInteriorInclusion X Z e) :=
  (cylinderInteriorOpen e).isOpen.isOpenEmbedding_subtypeVal

/-- The complement of the two endpoints is exactly the interior. -/
theorem cylinderInterior_compl (e : unitInterval × X ≃ₜ Z) :
    ((cylinderInteriorOpen e : Set Z)ᶜ) =
      Set.range (cylinderSlice e 0) ∪ Set.range (cylinderSlice e 1) := by
  ext z
  let a : unitInterval := (e.symm z).1
  let x : X := (e.symm z).2
  have hz : e (a, x) = z := e.apply_symm_apply z
  have ha0 : 0 ≤ a := bot_le
  have ha1 : a ≤ 1 := le_top
  change ¬ (0 < a ∧ a < 1) ↔ _
  constructor
  · intro h
    have hends : a = 0 ∨ a = 1 := by
      by_cases h0 : a = 0
      · exact Or.inl h0
      · right
        exact le_antisymm ha1 (le_of_not_gt (fun h1 => h ⟨lt_of_le_of_ne ha0 (Ne.symm h0), h1⟩))
    rcases hends with h0 | h1
    · left
      exact ⟨x, by change e (0, x) = z; simpa only [h0] using hz⟩
    · right
      exact ⟨x, by change e (1, x) = z; simpa only [h1] using hz⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · have h0 : a = 0 := by
        change (e.symm z).1 = 0
        rw [← hy]
        exact congrArg Prod.fst (e.symm_apply_apply (0, y))
      simp only [h0, lt_self_iff_false, false_and, not_false_eq_true]
    · have h1 : a = 1 := by
        change (e.symm z).1 = 1
        rw [← hy]
        exact congrArg Prod.fst (e.symm_apply_apply (1, y))
      simp only [h1, lt_self_iff_false, and_false, not_false_eq_true]

end Submission.Obl.hs304_compact_cylinder_neutral
