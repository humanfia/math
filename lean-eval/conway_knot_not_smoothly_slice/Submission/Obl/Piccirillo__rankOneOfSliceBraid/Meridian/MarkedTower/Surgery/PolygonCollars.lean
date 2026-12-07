-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PolygonCollars.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PolygonCollars.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PolygonCollars.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PlaneCap
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.LiftedEdge

/-! Two-sided source neighborhoods of a marked polygonal rim. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology Metric Filter
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane)
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

noncomputable section

/-- Round coordinates for the cap, used only to choose a connected collar
on each side. The actual change of fillings retains its finite affine marking. -/
theorem polygon_round_region (J : PolygonalCircle) : ∃ e : DiskPlane ≃ₜ DiskPlane,
    e '' J.carrier = sphere 0 1 ∧ e '' J.closedRegion = closedBall 0 1 := by
  obtain ⟨s,_,⟨C,hC,rim,cap⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨t,_,region,edge⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hC.convex hC.infinite_interior.nonempty hC.isCompact.isBounded
  rw [hC.isCompact.isClosed.closure_eq] at region
  exact ⟨s.trans t,by change (t ∘ s) '' _ = _; rw [image_comp,rim,edge],
    by change (t ∘ s) '' _ = _; rw [image_comp,cap,region]⟩

private theorem annular_image (e : DiskPlane ≃ₜ DiskPlane) (I : Set ℝ) (positive : I ⊆ Ioi 0) :
    (fun z : ℝ × DiskPlane => e.symm (z.1 • z.2)) '' (I ×ˢ sphere 0 1) = {x | ‖e x‖ ∈ I} := by
  ext x
  constructor
  · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
    have normV : ‖v‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hv
    have positiveT : 0 < t := positive ht
    change ‖e (e.symm (t • v))‖ ∈ I
    simpa only [e.apply_symm_apply,norm_smul,Real.norm_eq_abs,abs_of_pos positiveT,normV,mul_one] using ht
  · intro hx
    have pos : 0 < ‖e x‖ := positive hx
    let v := ‖e x‖⁻¹ • e x
    have normV : ‖v‖ = 1 := by
      simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    refine ⟨(‖e x‖,v),⟨hx,mem_sphere_zero_iff_norm.mpr normV⟩,?_⟩
    change e.symm (‖e x‖ • (‖e x‖⁻¹ • e x)) = x
    rw [smul_inv_smul₀ pos.ne',e.symm_apply_apply]

/-- Every neighborhood of a polygonal rim contains a smaller open neighborhood
whose portion inside the polygon and whose portion outside are each connected. -/
theorem polygon_collar (J : PolygonalCircle) {U : Set DiskPlane} (op : IsOpen U) (contains : J.carrier ⊆ U) :
    ∃ W : Set DiskPlane, IsOpen W ∧ J.carrier ⊆ W ∧ W ⊆ U ∧
      IsPreconnected (W ∩ interior J.closedRegion) ∧ IsPreconnected (W \ J.closedRegion) := by
  obtain ⟨e,rim,cap⟩ := polygon_round_region J
  let circle : Set DiskPlane := sphere 0 1
  let : CompactSpace circle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have circleConnected : IsPreconnected circle := by
    change IsPreconnected (sphere (0 : DiskPlane) 1)
    rw [← rim]
    exact J.isConnected_carrier.isPreconnected.image e e.continuous.continuousOn
  have tube : ∀ᶠ t : ℝ in 𝓝 1, ∀ v : circle, e.symm (t • v.val) ∈ U := by
    apply SpatialPrism.uniform_at_fiber
    intro v
    have center : e.symm v.val ∈ J.carrier := by
      obtain ⟨x,hx,eq⟩ := show v.val ∈ e '' J.carrier from rim ▸ v.property
      simpa only [← eq,e.symm_apply_apply] using hx
    have c : Continuous (fun z : ℝ × circle => e.symm (z.1 • z.2.val)) :=
      e.symm.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    exact c.continuousAt (op.mem_nhds (show e.symm ((1:ℝ) • v.val) ∈ U by simpa using contains center))
  obtain ⟨δ,pos,hδ⟩ := Metric.mem_nhds_iff.mp tube
  let r := min (1/2:ℝ) (δ/2)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have lo : 0 < 1-r := by have := min_le_left (1/2:ℝ) (δ/2); dsimp [r]; linarith
  have near (t : ℝ) (ht : t ∈ Ioo (1-r) (1+r)) : t ∈ ball (1:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    have small := min_le_right (1/2:ℝ) (δ/2)
    change 1-min (1/2:ℝ) (δ/2) < t ∧ t < 1+min (1/2:ℝ) (δ/2) at ht
    constructor <;> linarith [ht.1,ht.2]
  let W := {x | ‖e x‖ ∈ Ioo (1-r) (1+r)}
  have normCap (x : DiskPlane) : x ∈ J.closedRegion ↔ ‖e x‖ ≤ 1 := by
    rw [← mem_closedBall_zero_iff,← cap,e.injective.mem_set_image]
  have normInner (x : DiskPlane) : x ∈ interior J.closedRegion ↔ ‖e x‖ < 1 := by
    rw [← mem_ball_zero_iff,← interior_closedBall (0 : DiskPlane) (one_ne_zero : (1:ℝ) ≠ 0),← cap,
      ← e.image_interior,e.injective.mem_set_image]
  have conn (s t : ℝ) (hs : 0 ≤ s) : IsPreconnected {x | ‖e x‖ ∈ Ioo s t} := by
    rw [← annular_image e (Ioo s t) (fun _ hx => hs.trans_lt hx.1)]
    exact (isPreconnected_Ioo.prod circleConnected).image _
      (e.symm.continuous.comp (continuous_fst.smul continuous_snd)).continuousOn
  refine ⟨W,isOpen_Ioo.preimage e.continuous.norm,?_,?_,?_,?_⟩
  · intro x hx
    have normOne : ‖e x‖ = 1 := mem_sphere_zero_iff_norm.mp (rim ▸ mem_image_of_mem e hx)
    change 1-r < ‖e x‖ ∧ ‖e x‖ < 1+r
    rw [normOne]
    constructor <;> linarith
  · intro x hx
    have hit : x ∈ {z | ‖e z‖ ∈ Ioo (1-r) (1+r)} := hx
    rw [← annular_image e (Ioo (1-r) (1+r)) (fun _ h => lo.trans h.1)] at hit
    obtain ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩ := hit
    exact hδ (near t ht) ⟨v,hv⟩
  · have eq : W ∩ interior J.closedRegion = {x | ‖e x‖ ∈ Ioo (1-r) 1} := by
      ext x
      change ((1-r < ‖e x‖ ∧ ‖e x‖ < 1+r) ∧ x ∈ interior J.closedRegion) ↔ _
      rw [normInner]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩
    rw [eq]
    exact conn _ _ lo.le
  · have eq : W \ J.closedRegion = {x | ‖e x‖ ∈ Ioo 1 (1+r)} := by
      ext x
      change ((1-r < ‖e x‖ ∧ ‖e x‖ < 1+r) ∧ x ∉ J.closedRegion) ↔ _
      rw [normCap,not_le]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩
    rw [eq]
    exact conn 1 _ zero_le_one

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
