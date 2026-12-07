-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SurfaceOpenness.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

open Set Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Invariance of domain in intrinsic charts on both surfaces. -/
theorem open_surface_range {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ModelPlane M] [ChartedSpace ModelPlane N] {V : Set M}
    (hV : IsOpen V) (f : V → N) (hf : Continuous f) (hi : Function.Injective f) : IsOpen (range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,rfl⟩
  let c := (chartAt ModelPlane x.val).restrOpen V hV
  have hc : c.source = (chartAt ModelPlane x.val).source ∩ V := rfl
  have hx : x.val ∈ c.source := hc ▸ ⟨mem_chart_source ..,x.2⟩
  let i (p : c.target) : V := ⟨c.symm p.val,(hc ▸ c.map_target p.2).2⟩
  have hcont : Continuous i := (continuousOn_iff_continuous_domRestrict.mp c.continuousOn_symm).subtype_mk _
  have hinj : Function.Injective i := fun a b he => Subtype.ext (c.symm.injOn a.2 b.2 (congrArg Subtype.val he))
  have ho := open_range_disk c.open_target (f ∘ i) (hf.comp hcont) (hi.comp hinj)
  have hpoint : f x ∈ range (f ∘ i) :=
    ⟨⟨c x.val,c.map_source hx⟩,congrArg f (Subtype.ext (c.left_inv hx))⟩
  exact Filter.mem_of_superset (ho.mem_nhds hpoint) (range_comp_subset_range ..)

/-- The intersection with an open ambient window is relatively open in a
second surface whenever the first surface lies in the second on that window. -/
theorem surface_patch_open {X : Type*} [TopologicalSpace X] {M N W : Set X}
    [ChartedSpace ModelPlane M] [ChartedSpace ModelPlane N] (ho : IsOpen W) (h : M ∩ W ⊆ N) :
    IsOpen (Subtype.val ⁻¹' (M ∩ W) : Set N) := by
  let U : Set M := Subtype.val ⁻¹' W
  let f (x : U) : N := ⟨x.val.val,h ⟨x.val.2,x.2⟩⟩
  have hc : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) he))
  have eq : range f = Subtype.val ⁻¹' (M ∩ W) := by
    ext y
    exact ⟨fun ⟨x,he⟩ => he ▸ ⟨x.val.2,x.2⟩,fun hy => ⟨⟨⟨y.val,hy.1⟩,hy.2⟩,Subtype.ext rfl⟩⟩
  exact eq ▸ open_surface_range (ho.preimage continuous_subtype_val) f hc hi

/-- A connected portion of the second sheet inside the window is wholly on
the first surface if it meets it and the first surface is closed. -/
theorem surface_patch_contains {X : Type*} [TopologicalSpace X] {M N W V : Set X}
    [ChartedSpace ModelPlane M] [ChartedSpace ModelPlane N] (hm : IsClosed M)
    (ho : IsOpen W) (h : M ∩ W ⊆ N) (hv : V ⊆ N ∩ W) (hc : IsPreconnected V)
    (hne : (M ∩ V).Nonempty) : V ⊆ M := by
  let T := (Subtype.val ⁻¹' V : Set N)
  have hT : Subtype.val '' T = V := (Subtype.image_preimage_coe _ _).trans
    (inter_eq_right.mpr (hv.trans inter_subset_left))
  have hi : IsPreconnected T := IsInducing.subtypeVal.isPreconnected_image.mp (hT.symm ▸ hc)
  let A := (Subtype.val ⁻¹' (M ∩ W) : Set N)
  let B := (Subtype.val ⁻¹' Mᶜ : Set N)
  have hcov : T ⊆ A ∪ B := fun x hx => by
    by_cases he : x.val ∈ M
    · exact Or.inl ⟨he,(hv hx).2⟩
    · exact Or.inr he
  obtain ⟨x,hx,hv'⟩ := hne
  have hsub := hi.subset_left_of_subset_union (surface_patch_open ho h)
    (hm.isOpen_compl.preimage continuous_subtype_val)
    (show Disjoint A B from disjoint_left.mpr fun _ ha hb => hb ha.1) hcov
    (show (T ∩ A).Nonempty from ⟨⟨x,(hv hv').1⟩,hv',hx,(hv hv').2⟩)
  exact fun y hy => (hsub (show (⟨y,(hv hy).1⟩ : N) ∈ T from hy)).1

/-- A nonempty compact surface contained in a connected surface coincides with it. -/
theorem compact_surface_eq {X : Type*} [TopologicalSpace X] [T2Space X] {M N : Set X}
    [ChartedSpace ModelPlane M] [ChartedSpace ModelPlane N] (hM : IsCompact M)
    (hne : M.Nonempty) (hn : IsPreconnected N) (h : M ⊆ N) : M = N := by
  have op : IsOpen (Subtype.val ⁻¹' M : Set N) := by
    simpa using surface_patch_open (M := M) (N := N) isOpen_univ (inter_subset_left.trans h)
  let _ := isPreconnected_iff_preconnectedSpace.mp hn
  let U := (Subtype.val ⁻¹' M : Set N)
  have hu : IsClopen U := ⟨hM.isClosed.preimage continuous_subtype_val,op⟩
  obtain ⟨x,hx⟩ := hne
  have eq := hu.eq_univ ⟨⟨x,h hx⟩,hx⟩
  exact h.antisymm fun y hy => show (⟨y,hy⟩ : N) ∈ U from eq.symm.subset (mem_univ _)

/-- A compact surface without boundary cannot embed in a single plane. -/
theorem compact_surface_no_plane {M : Type*} [TopologicalSpace M] [ChartedSpace ModelPlane M]
    [CompactSpace M] [Nonempty M] (f : M → ModelPlane) (hc : Continuous f) : ¬ Function.Injective f := by
  intro hi
  let g := f ∘ (Subtype.val : ↥(univ : Set M) → M)
  have he : range g = range f := by simp [g,range_comp]
  have hop : IsOpen (range f) := he ▸ open_surface_range isOpen_univ g (hc.comp continuous_subtype_val)
    (hi.comp Subtype.val_injective)
  have hcpt := isCompact_range hc
  exact hcpt.ne_univ (IsClopen.eq_univ ⟨hcpt.isClosed,hop⟩ (range_nonempty _))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
