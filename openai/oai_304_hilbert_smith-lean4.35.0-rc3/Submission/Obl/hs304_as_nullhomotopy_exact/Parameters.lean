import Mathlib

namespace Submission.Obl.hs304_as_nullhomotopy_exact

open Set

/-- A continuous family on a compact space has nearby slices in common local target sets. -/
theorem nearby_slices {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] (H : T × X → Y) (hH : Continuous H)
    (P : Set Y → Prop) (hP : ∀ z : Y, ∃ W : Set Y, IsOpen W ∧ z ∈ W ∧ P W)
    (t : T) :
    ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ ∀ s ∈ V, ∀ x : X,
      ∃ U : Set X, ∃ W : Set Y, IsOpen U ∧ x ∈ U ∧ P W ∧
        ∀ y ∈ U, H (t, y) ∈ W ∧ H (s, y) ∈ W := by
  classical
  have hrect : ∀ x : X, ∃ V : Set T, ∃ U : Set X, ∃ W : Set Y,
      IsOpen V ∧ t ∈ V ∧ IsOpen U ∧ x ∈ U ∧ P W ∧
        ∀ s ∈ V, ∀ y ∈ U, H (s, y) ∈ W := by
    intro x
    obtain ⟨W, hWo, hxW, hWP⟩ := hP (H (t, x))
    obtain ⟨V, U, hVo, hUo, htV, hxU, hVU⟩ :=
      isOpen_prod_iff.mp (hWo.preimage hH) t x hxW
    exact ⟨V, U, W, hVo, htV, hUo, hxU, hWP, fun s hs y hy => hVU ⟨hs, hy⟩⟩
  choose V U W hVo htV hUo hxU hWP hmap using hrect
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUo (by
    intro x _
    exact mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨⋂ i ∈ F, V i, isOpen_biInter_finset (fun i _ => hVo i), ?_, ?_⟩
  · exact mem_iInter.mpr fun i => mem_iInter.mpr fun _ => htV i
  · intro s hs x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF (mem_univ x))
    obtain ⟨hiF, hxi⟩ := mem_iUnion.mp hi
    refine ⟨U i, W i, hUo i, hxi, hWP i, ?_⟩
    intro y hy
    exact ⟨hmap i t (htV i) y hy,
      hmap i s (mem_iInter.mp (mem_iInter.mp hs i) hiF) y hy⟩

end Submission.Obl.hs304_as_nullhomotopy_exact
