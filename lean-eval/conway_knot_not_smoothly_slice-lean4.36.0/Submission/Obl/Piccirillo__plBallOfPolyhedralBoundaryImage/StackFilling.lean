import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.StackOccupancy
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PanelFilling

open Set Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Classical
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
open Slicing

/-- Cutting in one of the marked panel planes keeps all allowed walls and
retains an already present opposite disk in any child containing the wall. -/
private theorem force_wall_disk (s : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) (hg : AffineCharts g)
    {H : Finset ℝ} {F : Finset StackWall} {S : Set Space} (m : Marked s (g '' S))
    (cover : StackedPanels H F S) {w : StackWall} (full : w.side ⊆ S) {t o : ℝ}
    (level : t ∈ H) (ht : t ∈ w.band) (ho : o ∈ w.band) (hto : t ≠ o)
    (inside : ∀ k ∈ F, (w.band ∩ k.band).Nonempty → Disjoint w.loop.interiorRegion k.loop.carrier)
    (done' : ∀ T, Marked s (g '' T) → StackedPanels H F T → capFace w.loop t ⊆ T →
      (capFace w.loop o ⊆ S → w.side ⊆ T → capFace w.loop o ⊆ T) → BoundsPLBall (g '' T)) :
    BoundsPLBall (g '' S) := by
  obtain ⟨hat,hc,_⟩ := product_surface s g m
  let _ := hat.some
  let _ : ChartedSpace Plane (univ ×ˢ ({t} : Set ℝ) : Set Space) := (horizontalPlane t).chartedSpace
  have rim : w.loop.carrier ×ˢ ({t} : Set ℝ) ⊆ S := fun x hx =>
    full ⟨hx.1,(show x.2 = t from hx.2).symm ▸ ht⟩
  rcases cover.cap_or_clear hc.isClosed ht inside rim with has|clear
  · exact done' S m cover has (fun h _ => h)
  obtain ⟨z,hz⟩ := w.loop.carrier_nonempty
  obtain ⟨C⟩ := cut_end_panel s g hg m w.loop t clear ⟨(z,o),full ⟨hz,ho⟩,hto.symm⟩
  apply C.undo
  intro i
  refine done' _ (C.marked i) ?_ subset_union_right ?_
  · rintro x (hx|hx)
    · apply cover x (C.cover.subset ?_)
      cases i
      · exact Or.inl hx
      · exact Or.inr hx
    · exact Or.inl ((show x.2 = t from hx.2).symm ▸ level)
  · intro old wall
    have sub := C.retain_connected i
      (w.loop.isConnected_closedRegion.isPreconnected.prod isPreconnected_singleton) old
      (fun x hx he => hto ((show x.2 = o from hx.2).symm.trans he).symm)
      ⟨(z,o),⟨w.loop.closedRegion_eq_union.symm.subset (Or.inr hz),rfl⟩,wall ⟨hz,ho⟩⟩
    exact sub.trans subset_union_left

/-- A marked sphere supported on a finite stack of compatible polygonal walls
and arbitrary horizontal panels bounds a PL ball. Nested cups ending at
distinct heights are permitted. -/
theorem bounds_stacked_panels (s : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) (hg : AffineCharts g)
    (H : Finset ℝ) (F : Finset StackWall) (stack : WallStack H F)
    {S : Set Space} (m : Marked s (g '' S)) (cover : StackedPanels H F S) : BoundsPLBall (g '' S) := by
  classical
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases hF : F.Nonempty
    swap
    · obtain ⟨hat,hc,conn⟩ := product_surface s g m
      let _ := hat.some
      exact (StackedPanels.not_empty hc conn ((Finset.not_nonempty_iff_eq_empty.mp hF) ▸ cover)).elim
    obtain ⟨w,hw,inside⟩ := stack.innermost hF
    have inc := stack.increasing w hw
    obtain ⟨hlo,hhi⟩ := stack.ends w hw
    have lo : w.lo ∈ w.band := left_mem_Icc.mpr inc.le
    have hi : w.hi ∈ w.band := right_mem_Icc.mpr inc.le
    have with_wall (T : Set Space) (mt : Marked s (g '' T)) (hT : StackedPanels H F T)
        (done' : w.side ⊆ T → BoundsPLBall (g '' T)) : BoundsPLBall (g '' T) := by
      obtain ⟨hat,hc,_⟩ := product_surface s g mt
      let _ := hat.some
      let _ : ChartedSpace Plane (frontier (w.loop.closedRegion ×ˢ w.band)) :=
        (polygon_prism_surface w.loop inc).some
      rcases hT.wall_or_erase stack hc.isClosed hw with all|rest
      · exact done' all
      · exact ih (F.erase w) (Finset.erase_ssubset hw) (stack.mono (Finset.erase_subset ..)) mt rest
    apply with_wall S m cover
    intro full
    apply force_wall_disk s g hg m cover full hlo lo hi inc.ne inside
    intro T mt hT hasLo _
    apply with_wall T mt hT
    intro full'
    apply force_wall_disk s g hg mt hT full' hhi hi lo inc.ne.symm inside
    intro R mr hR hasHi keep
    apply with_wall R mr hR
    intro full''
    obtain ⟨hat,_,conn⟩ := product_surface s g mr
    let _ := hat.some
    have he := eq_prism_of_both_caps conn.isPreconnected w.loop inc full'' (keep hasLo full'') hasHi
    exact he ▸ polygon_prism_bounds w.loop inc g hg.forward

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
