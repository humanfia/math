import Mathlib

namespace Submission.Obl.hs304_test_map_compactifications

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The canonical map from a space to the closure of its image. -/
def closureLift (f : X → Y) : X → closure (range f) :=
  fun x => ⟨f x, subset_closure (mem_range_self x)⟩

theorem closureLift_isOpenEmbedding {f : X → Y} (hf : IsEmbedding f)
    (hl : IsLocallyClosed (range f)) : IsOpenEmbedding (closureLift f) := by
  refine ⟨hf.codRestrict _ _, ?_⟩
  have hr : range (closureLift f) = Subtype.val ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_range_self x
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  rw [hr]
  exact hl.isOpen_preimage_val_closure

omit [TopologicalSpace X] in
theorem closureLift_denseRange (f : X → Y) : DenseRange (closureLift f) := by
  intro y
  rw [closure_subtype]
  have hr : Subtype.val '' range (closureLift f) = range f := by
    rw [← range_comp]
    rfl
  rw [hr]
  exact y.property

/-- The graph over an open embedding is locally closed in the product. -/
theorem isLocallyClosed_range_pair {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {a : X → Y} (ha : IsOpenEmbedding a) {f : X → Z} (hf : Continuous f) :
    IsLocallyClosed (range (fun x => (a x, f x))) := by
  have hgclosed : IsClosed (range (fun x : X => (x, f x))) := by
    have hr : range (fun x : X => (x, f x)) = {z : X × Z | f z.1 = z.2} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hz
        exact ⟨z.1, Prod.ext rfl hz⟩
    rw [hr]
    exact isClosed_eq (hf.comp continuous_fst) continuous_snd
  have he : IsOpenEmbedding (Prod.map a (id : Z → Z)) := ha.prodMap .id
  change IsLocallyClosed (range (Prod.map a id ∘ (fun x => (x, f x))))
  rw [range_comp]
  exact hgclosed.isLocallyClosed.image he.isEmbedding.isInducing he.isOpen_range.isLocallyClosed

end Submission.Obl.hs304_test_map_compactifications
