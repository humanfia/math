-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PanelFilling.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PanelCut

open Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open scoped Classical
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
open Slicing

theorem PanelCut.retain_connected {s : AffineBasis (Fin 4) ℝ R3} {g : Space ≃ₜ R3} {S : Set Space}
    {J : PolygonalCircle} {t : ℝ} (C : PanelCut s g S J t) (i : Bool) {K : Set Space}
    (hc : IsPreconnected K) (hK : K ⊆ S) (off : ∀ x ∈ K, x.2 ≠ t)
    (hit : (K ∩ (C.side i ∪ capFace J t)).Nonempty) : K ⊆ C.side i := by
  have cov : C.side i ∪ C.side (!i) = S := by cases i <;> simpa [union_comm] using C.cover
  have meet {x} (hx : x ∈ C.side i ∩ C.side (!i)) : x.2 = t := by
    apply (show x ∈ C.side false ∩ C.side true → x.2 = t from fun hh => (C.common.subset hh).2)
    cases i
    · exact hx
    · exact ⟨hx.2,hx.1⟩
  have choice := isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _ (C.closed i) (C.closed _)
    (hK.trans cov.symm.subset) (eq_empty_iff_forall_notMem.mpr (fun x hh => off x hh.1 (meet hh.2)))
  obtain ⟨x,hx,hi⟩ := hit
  have hh := hi.resolve_right (fun hf => off x hx hf.2)
  exact choice.resolve_right fun ho => off x hx (meet ⟨hh,ho hx⟩)

theorem product_surface (s : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) {S : Set Space}
    (m : Marked s (g '' S)) : Nonempty (ChartedSpace Plane S) ∧ IsCompact S ∧ IsConnected S := by
  let _ := (charted_tetrahedron_boundary s).some
  let e := m.choose.trans (g.image S).symm
  have hc := (finite_range s).isCompact_convexHull ℝ
  let _ : CompactSpace (frontier (solid s)) := isCompact_iff_compactSpace.mp
    (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset)
  exact ⟨⟨e.chartedSpace⟩,isCompact_iff_compactSpace.mpr e.compactSpace,g.isConnected_image.mp m.connected⟩

/-- Fill or cut a single end disk. A cap already present at the opposite end
survives in every child retaining the corresponding vertical wall. -/
private theorem force_panel (s : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) (hg : AffineCharts g)
    {S : Set Space} (m : Marked s (g '' S)) {a b : ℝ} (hab : a < b) {F : Finset PolygonalCircle}
    (hF : EndPanels a b F S) (J : PolygonalCircle) (inside : ∀ K ∈ F, Disjoint J.interiorRegion K.carrier)
    (full : J.carrier ×ˢ Icc a b ⊆ S) {t o : ℝ} (ends : ({a,b} : Set ℝ) = {t,o}) (hto : t ≠ o)
    (done' : ∀ T, Marked s (g '' T) → EndPanels a b F T → capFace J t ⊆ T →
      (capFace J o ⊆ S → J.carrier ×ˢ Icc a b ⊆ T → capFace J o ⊆ T) → BoundsPLBall (g '' T)) :
    BoundsPLBall (g '' S) := by
  obtain ⟨hat,hc,_⟩ := product_surface s g m
  let _ := hat.some
  have interval {z : ℝ} (hz : z ∈ ({t,o} : Set ℝ)) : z ∈ Icc a b := by
    rcases ends.symm.subset hz with he|he
    · exact (show z = a from he).symm ▸ left_mem_Icc.mpr hab.le
    · exact (show z = b from he).symm ▸ right_mem_Icc.mpr hab.le
  have rim : J.carrier ×ˢ ({t} : Set ℝ) ⊆ S := fun x hx =>
    full ⟨hx.1,interval (Or.inl hx.2)⟩
  rcases hF.cap_or_clear hc.isClosed inside ends hto rim with filled|clean
  · exact done' S m hF filled (fun h _ => h)
  obtain ⟨z,hz⟩ := J.carrier_nonempty
  have ho : o ∈ Icc a b := interval (Or.inr rfl)
  obtain ⟨C⟩ := cut_end_panel s g hg m J t clean ⟨(z,o),full ⟨hz,ho⟩,hto.symm⟩
  apply C.undo
  intro i
  refine done' _ (C.marked i) ?_ subset_union_right ?_
  · intro x hx
    rcases hx with hx|hx
    · apply hF x
      apply C.cover.subset
      cases i
      · exact Or.inl hx
      · exact Or.inr hx
    · have he : x.2 ∈ ({a,b} : Set ℝ) := ends.symm.subset (Or.inl hx.2)
      exact he.imp_right Or.inl
  · intro old hw
    have hd := C.retain_connected i (J.isConnected_closedRegion.isPreconnected.prod isPreconnected_singleton)
      old (fun x hx he => hto ((show x.2 = o from hx.2).symm.trans he).symm)
      ⟨(z,o),⟨J.closedRegion_eq_union.symm.subset (Or.inr hz),rfl⟩,hw ⟨hz,ho⟩⟩
    exact hd.trans subset_union_left

private theorem no_walls {s : AffineBasis (Fin 4) ℝ R3} {g : Space ≃ₜ R3} {S : Set Space}
    (hm : Marked s (g '' S)) {a b : ℝ} (hab : a < b) (hF : EndPanels a b ∅ S) : False := by
  obtain ⟨hat,hc,hconn⟩ := product_surface s g hm
  let _ := hat.some
  let _ := isCompact_iff_compactSpace.mp hc
  let _ := hconn.nonempty.to_subtype
  let level (v : ℝ) : Set Space := Prod.snd ⁻¹' {v}
  have hcov : S ⊆ level a ∪ level b := by
    intro x hx
    rcases hF x hx with ha|hb|⟨_,_,hn,_⟩
    · exact Or.inl ha
    · exact Or.inr hb
    · exact (Finset.notMem_empty _ hn).elim
  have side := isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected _ _
    (isClosed_singleton.preimage continuous_snd) (isClosed_singleton.preimage continuous_snd) hcov
    (eq_empty_iff_forall_notMem.mpr (fun x hx => hab.ne ((show x.2 = a from hx.2.1).symm.trans hx.2.2)))
  have out (v : ℝ) (h : S ⊆ level v) : False :=
    compact_surface_no_plane (fun x : S => x.val.1) (continuous_fst.comp continuous_subtype_val)
      (fun x y he => Subtype.ext (Prod.ext he ((show x.val.2 = v from h x.2).trans (h y.2).symm)))
  exact side.elim (out a) (out b)

/-- A marked sphere between two parallel planes, whose open-slab part is
supported on finitely many disjoint polygon cylinders, bounds a PL ball.
The closed panels in the two end planes can be arbitrary. -/
theorem bounds_end_panels (s : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) (hg : AffineCharts g)
    {a b : ℝ} (hab : a < b) (F : Finset PolygonalCircle)
    (sep : ∀ J ∈ F, ∀ K ∈ F, J ≠ K → Disjoint J.carrier K.carrier)
    {S : Set Space} (m : Marked s (g '' S)) (hF : EndPanels a b F S) : BoundsPLBall (g '' S) := by
  classical
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases hne : F.Nonempty
    swap
    · exact (no_walls m hab ((Finset.not_nonempty_iff_eq_empty.mp hne) ▸ hF)).elim
    let _ : Nonempty F := hne.to_subtype
    obtain ⟨j,_,hi⟩ := innermost_polygon (fun j : F => j.val)
      (fun i k hk => sep i.val i.2 k.val k.2 (fun he => hk (Subtype.ext he)))
    let J := j.val
    have inside (K) (hk : K ∈ F) : Disjoint J.interiorRegion K.carrier :=
      hi.mono_right (subset_iUnion_of_subset (⟨K,hk⟩ : F) Subset.rfl)
    have with_wall (T : Set Space) (mt : Marked s (g '' T)) (hT : EndPanels a b F T)
        (done' : J.carrier ×ˢ Icc a b ⊆ T → BoundsPLBall (g '' T)) : BoundsPLBall (g '' T) := by
      obtain ⟨hat,hc,_⟩ := product_surface s g mt
      let _ := hat.some
      rcases hT.wall_or_erase hc.isClosed hab sep j.2 with h|h
      · exact done' h
      · exact ih (F.erase J) (Finset.erase_ssubset j.2)
          (fun L hL K hK => sep L (Finset.mem_of_mem_erase hL) K (Finset.mem_of_mem_erase hK)) mt h
    apply with_wall S m hF
    intro wall
    apply force_panel s g hg m hab hF J inside wall (t := a) (o := b) rfl hab.ne
    intro T mt hT hasA _
    apply with_wall T mt hT
    intro wall'
    apply force_panel s g hg mt hab hT J inside wall' (t := b) (o := a) (pair_comm ..) hab.ne.symm
    intro R mr hR hasB keep
    apply with_wall R mr hR
    intro wall''
    obtain ⟨hat,_,hc⟩ := product_surface s g mr
    let _ := hat.some
    have he := eq_prism_of_both_caps hc.isPreconnected J hab wall'' (keep hasA wall'') hasB
    exact he ▸ polygon_prism_bounds J hab g hg.forward

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
