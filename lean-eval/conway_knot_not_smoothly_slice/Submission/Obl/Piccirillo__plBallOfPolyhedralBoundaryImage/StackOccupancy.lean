import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.WallStack
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceOpenness

open Set Topology
open scoped Classical
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism

/-- A permitted wall in an open cell is completely present or can be erased.
Invariance of domain is applied on the complement of all other closed walls
and all marked planes. -/
theorem StackedPanels.wall_or_erase {H : Finset ℝ} {F : Finset StackWall}
    (stack : WallStack H F) {S : Set (Plane × ℝ)} [ChartedSpace Plane S] (hs : IsClosed S)
    (cover : StackedPanels H F S) {w : StackWall} (hw : w ∈ F)
    [ChartedSpace Plane (frontier (w.loop.closedRegion ×ˢ w.band))] :
    w.side ⊆ S ∨ StackedPanels H (F.erase w) S := by
  classical
  let R := frontier (w.loop.closedRegion ×ˢ w.band)
  let other := ⋃ k ∈ F.erase w, k.side
  let W := (other ∪ Prod.snd ⁻¹' (H : Set ℝ))ᶜ
  have cother : IsClosed other := (F.erase w).finite_toSet.isClosed_biUnion (fun k _ => k.isClosed_side)
  have ho : IsOpen W := (cother.union (H.finite_toSet.isClosed.preimage continuous_snd)).isOpen_compl
  have hr : w.openSide ⊆ R := by
    dsimp only [R,StackWall.band]
    rw [frontier_prod_eq,w.loop.frontier_closedRegion,isClosed_Icc.closure_eq]
    exact fun x hx => Or.inr ⟨hx.1,Ioo_subset_Icc_self hx.2⟩
  have window : S ∩ W ⊆ R := by
    intro x hx
    rcases cover x hx.1 with hh|⟨k,hk,hh⟩
    · exact (hx.2 (Or.inr hh)).elim
    by_cases he : k = w
    · exact hr (he ▸ hh)
    exact (hx.2 (Or.inl (mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨he,hk⟩,hh.1,Ioo_subset_Icc_self hh.2⟩))).elim
  have subset : w.openSide ⊆ R ∩ W := by
    intro x hx
    refine ⟨hr hx,?_⟩
    rintro (ht|ht)
    · obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp ht
      obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
      exact disjoint_left.mp (stack.separated w hw k hk hne.symm) hx hh
    · exact disjoint_left.mp (stack.clear w hw) hx.2 ht
  by_cases hit : (S ∩ w.openSide).Nonempty
  · have all := surface_patch_contains (N := R) hs ho window subset
      (w.loop.isConnected_carrier.isPreconnected.prod isPreconnected_Ioo) hit
    have close : closure w.openSide = w.side := by
      rw [StackWall.openSide,StackWall.side,closure_prod_eq,w.loop.isClosed_carrier.closure_eq,
        closure_Ioo (stack.increasing w hw).ne]
      rfl
    exact Or.inl (close ▸ closure_minimal all hs)
  · right
    intro x hx
    refine (cover x hx).imp_right ?_
    rintro ⟨k,hk,hit'⟩
    exact ⟨k,Finset.mem_erase.mpr ⟨fun (h : k = w) => hit ⟨x,hx,h ▸ hit'⟩,hk⟩,hit'⟩

/-- On the plane of an innermost rim, its whole disk is present or its open
interior is empty. Walls in nonincident slabs are removed by an open window
in the height coordinate. -/
theorem StackedPanels.cap_or_clear {H : Finset ℝ} {F : Finset StackWall}
    {S : Set (Plane × ℝ)} [ChartedSpace Plane S] (hs : IsClosed S)
    (cover : StackedPanels H F S) {w : StackWall} {t : ℝ} (ht : t ∈ w.band)
    (inside : ∀ k ∈ F, (w.band ∩ k.band).Nonempty → Disjoint w.loop.interiorRegion k.loop.carrier)
    (rim : w.loop.carrier ×ˢ ({t} : Set ℝ) ⊆ S)
    [ChartedSpace Plane (univ ×ˢ ({t} : Set ℝ) : Set (Plane × ℝ))] :
    w.loop.closedRegion ×ˢ ({t} : Set ℝ) ⊆ S ∨
      w.loop.closedRegion ∩ (fun z => (z,t)) ⁻¹' S = w.loop.carrier := by
  classical
  let J := w.loop
  let N := (univ ×ˢ ({t} : Set ℝ) : Set (Plane × ℝ))
  let F' := F.filter fun k => t ∉ k.band
  let bad := (H.erase t : Set ℝ) ∪ ⋃ k ∈ F', k.band
  have hbad : IsClosed bad := (H.erase t).finite_toSet.isClosed.union
    (F'.finite_toSet.isClosed_biUnion fun k _ => isClosed_Icc)
  have hgood : t ∉ bad := by
    rintro (ht'|hm)
    · exact (Finset.mem_erase.mp ht').1 rfl
    · obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp hm
      exact (Finset.mem_filter.mp hk).2 hh
  let W := J.interiorRegion ×ˢ badᶜ
  let V := J.interiorRegion ×ˢ ({t} : Set ℝ)
  have window : S ∩ W ⊆ N := by
    intro x hx
    refine ⟨mem_univ _,?_⟩
    by_contra ne
    rcases cover x hx.1 with lev|⟨k,hk,onWall⟩
    · exact hx.2.2 (Or.inl (Finset.mem_erase.mpr ⟨ne,lev⟩))
    by_cases crosses : t ∈ k.band
    · exact disjoint_left.mp (inside k hk ⟨t,ht,crosses⟩) hx.2.1 onWall.1
    · exact hx.2.2 (Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,crosses⟩,
        Ioo_subset_Icc_self onWall.2⟩))
  by_cases hit : (S ∩ V).Nonempty
  · have sub : V ⊆ N ∩ W := fun x hx => ⟨⟨mem_univ _,hx.2⟩,hx.1,
        (show x.2 = t from hx.2).symm ▸ hgood⟩
    have all := surface_patch_contains hs (J.isOpen_interiorRegion.prod hbad.isOpen_compl) window sub
      (J.isConnected_interiorRegion.isPreconnected.prod isPreconnected_singleton) hit
    left
    intro x hx
    rcases J.closedRegion_eq_union.subset hx.1 with hi|hr
    · exact all ⟨hi,hx.2⟩
    · exact rim ⟨hr,hx.2⟩
  · right
    exact Subset.antisymm (fun z hz => (J.closedRegion_eq_union.subset hz.1).resolve_left
      (fun hi => hit ⟨(z,t),hz.2,hi,rfl⟩))
      (fun z hz => ⟨J.closedRegion_eq_union.symm.subset (Or.inr hz),rim ⟨hz,rfl⟩⟩)

/-- A compact marked surface cannot be confined to finitely many horizontal
planes. Its connected height image would be a singleton. -/
theorem StackedPanels.not_empty {H : Finset ℝ} {S : Set (Plane × ℝ)} [ChartedSpace Plane S]
    (hc : IsCompact S) (hs : IsConnected S) (cover : StackedPanels H ∅ S) : False := by
  have ss : Prod.snd '' S ⊆ (H : Set ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (cover x hx).resolve_right (fun ⟨w,hw,_⟩ => Finset.notMem_empty w hw)
  have conn := hs.isPreconnected.image Prod.snd continuous_snd.continuousOn
  have one := conn.isDiscrete_iff_subsingleton.mp (H.finite_toSet.subset ss).isDiscrete
  let _ := isCompact_iff_compactSpace.mp hc
  let _ := hs.nonempty.to_subtype
  apply compact_surface_no_plane (fun x : S => x.val.1) (continuous_fst.comp continuous_subtype_val)
  exact fun x y he => Subtype.ext (Prod.ext he (one (mem_image_of_mem _ x.2) (mem_image_of_mem _ y.2)))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
