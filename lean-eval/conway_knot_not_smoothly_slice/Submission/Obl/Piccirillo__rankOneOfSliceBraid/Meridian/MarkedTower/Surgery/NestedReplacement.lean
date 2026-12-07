-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/NestedReplacement.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/NestedReplacement.lean.
-- Adapted from LOT o011, branch x0254, babb4d7, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/NestedReplacement.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

/-! Cutting out the annulus between a nested pair of parameter circles. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__collarTriangulatedRegion (Formulas)
open scoped Classical

noncomputable section

variable {X Y : Type*} {A B : Set X}

/-- Use the inner disk's parameters on the outer disk and the original
parameters everywhere else. A singular disk can be continuous after this
replacement because its two rim traces agree. -/
def cutParameter (e : B → A) (x : X) : X :=
  if hx : x ∈ B then (e ⟨x,hx⟩).val else x

theorem cut_inside (e : B → A) (x : B) : cutParameter e x.val = (e x).val :=
  dite_eq_left x.property

theorem cut_outside (e : B → A) {x : X} (hx : x ∉ B) : cutParameter e x = x :=
  dite_eq_right hx

theorem cut_injective (e : B → A) (inj : Injective e) (nested : A ⊆ B) :
    Injective (cutParameter e) := by
  intro x y same
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · rw [cut_inside e ⟨x,hx⟩, cut_inside e ⟨y,hy⟩] at same
    exact congrArg Subtype.val (inj (Subtype.ext same))
  · rw [cut_inside e ⟨x,hx⟩, cut_outside e hy] at same
    exact (hy (same ▸ nested (e ⟨x,hx⟩).property)).elim
  · rw [cut_outside e hx, cut_inside e ⟨y,hy⟩] at same
    exact (hx (same ▸ nested (e ⟨y,hy⟩).property)).elim
  · simpa only [cut_outside e hx,cut_outside e hy] using same

theorem cut_range (e : B → A) (onto : Surjective e) : range (cutParameter e) = A ∪ Bᶜ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    by_cases hy : y ∈ B
    · exact Or.inl (cut_inside e ⟨y,hy⟩ ▸ (e ⟨y,hy⟩).property)
    · exact Or.inr (by rwa [cut_outside e hy])
  · rintro (hx | hx)
    · obtain ⟨y,hy⟩ := onto (⟨x,hx⟩ : A)
      exact ⟨y.val,(cut_inside e y).trans (congrArg Subtype.val hy)⟩
    · exact ⟨x,cut_outside e hx⟩

theorem cut_formulas {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E} (e : B → A)
    (aff : ∃ S : Finset (E →ᵃ[ℝ] E), ∀ x : B, ∃ L ∈ S, (e x).val = L x.val) :
    Formulas (cutParameter e) := by
  classical
  obtain ⟨S,hS⟩ := aff
  refine ⟨insert (AffineMap.id ℝ E) S, fun x => ?_⟩
  by_cases hx : x ∈ B
  · obtain ⟨L,hL,eq⟩ := hS ⟨x,hx⟩
    exact ⟨L,Finset.mem_insert_of_mem hL,(cut_inside e ⟨x,hx⟩).trans eq⟩
  · exact ⟨_,Finset.mem_insert_self ..,cut_outside e hx⟩

section Topology
variable [TopologicalSpace X] (e : B ≃ₜ A)
include e

theorem continuousOn_cut_inside : ContinuousOn (cutParameter e) B := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_subtype_val.comp e.continuous).congr fun x => (cut_inside e x).symm

theorem continuousAt_cut_off_rim (closed : IsClosed B) {x : X} (hr : x ∉ frontier B) :
    ContinuousAt (cutParameter e) x := by
  by_cases hx : x ∈ B
  · exact (continuousOn_cut_inside e).continuousAt (mem_interior_iff_mem_nhds.mp
      (by_contra fun neg => hr ⟨subset_closure hx, neg⟩))
  · apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [closed.isOpen_compl.mem_nhds hx] with y hy
    exact cut_outside e hy

theorem cut_mem {D : Set X} (ain : A ⊆ D) {x : X} (hx : x ∈ D) : cutParameter e x ∈ D := by
  by_cases inB : x ∈ B
  · rw [cut_inside e ⟨x,inB⟩]
    exact ain (e ⟨x,inB⟩).property
  · rwa [cut_outside e inB]

theorem cut_avoids_outer_rim (closed : IsClosed B) (nested : A ⊆ interior B) (x : X) :
    cutParameter e x ∉ frontier B := by
  have kept : cutParameter e x ∈ A ∪ Bᶜ := cut_range e e.surjective ▸ mem_range_self x
  exact fun bad => kept.elim (fun a => bad.2 (nested a)) (fun b => b (closed.frontier_subset bad))

theorem continuousOn_cut_disk [TopologicalSpace Y] {D : Set X} (f : X → Y) (cf : ContinuousOn f D)
    (closed : IsClosed B) (cd : IsClosed D) (ain : A ⊆ D)
    (rim : ∀ x : B, x.val ∈ D → x.val ∈ frontier B → f (e x).val = f x.val) :
    ContinuousOn (f ∘ cutParameter e) D := by
  have inside : ContinuousOn (f ∘ cutParameter e) (D ∩ B) :=
    cf.comp ((continuousOn_cut_inside e).mono inter_subset_right) (fun _ hx => cut_mem e ain hx.1)
  have agrees : EqOn (f ∘ cutParameter e) f (D ∩ (interior B)ᶜ) := by
    intro x hx
    by_cases hB : x ∈ B
    · exact (congrArg f (cut_inside e ⟨x,hB⟩)).trans (rim ⟨x,hB⟩ hx.1 ⟨subset_closure hB,hx.2⟩)
    · exact congrArg f (cut_outside e hB)
  have outside := (cf.mono inter_subset_left).congr agrees
  have cover : (D ∩ B) ∪ (D ∩ (interior B)ᶜ) = D := by
    rw [← inter_union_distrib_left]
    have hu : B ∪ (interior B)ᶜ = univ :=
      eq_univ_of_forall fun x => (em (x ∈ interior B)).imp (fun h => interior_subset h) id
    simp [hu]
  exact cover ▸ inside.union_of_isClosed outside (cd.inter closed) (cd.inter isOpen_interior.isClosed_compl)

/-- After removing the intervening annulus, a former double point on the
new seam has only one parameter, provided its old fibre consisted of the two
marked rim points. -/
theorem singleton_over_cut_rim (f : X → Y) (nested : A ⊆ interior B)
    (fiber : ∀ x : B, x.val ∈ frontier B → ∀ y, f y = f (e x).val → y = x.val ∨ y = (e x).val)
    (x : B) (rx : x.val ∈ frontier B) {y : X}
    (hit : (f ∘ cutParameter e) y = (f ∘ cutParameter e) x.val) : y = x.val := by
  change f (cutParameter e y) = f (cutParameter e x.val) at hit
  rw [cut_inside e x] at hit
  rcases fiber x rx _ hit with old | new
  · have keep : x.val ∈ range (cutParameter e) := ⟨y,old⟩
    rw [cut_range e e.surjective] at keep
    exact (keep.elim (fun ha => rx.2 (nested ha)) (fun hb => hb x.property)).elim
  · exact cut_injective e e.injective (nested.trans interior_subset) (new.trans (cut_inside e x).symm)

/-- If every old double point lies on this pair of rims, excising the
annulus gives an embedded parametrized disk with its exterior unchanged. -/
theorem injective_after_nested_cut {D : Set X} (f : X → Y) (ain : A ⊆ D)
    (closed : IsClosed B) (nested : A ⊆ interior B)
    (doubles : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → f x = f y → x ∈ frontier B ∨ y ∈ frontier B) :
    InjOn (f ∘ cutParameter e) D := by
  intro x hx y hy same
  apply cut_injective e e.injective (nested.trans interior_subset)
  by_contra ne
  rcases doubles _ (cut_mem e ain hx) _ (cut_mem e ain hy) ne same with bad | bad
  · exact cut_avoids_outer_rim e closed nested x bad
  · exact cut_avoids_outer_rim e closed nested y bad

end Topology
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
