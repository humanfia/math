import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

open Set Metric
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Each isolated boundary polygon of a closed planar set has every connected
subset of that set on one of its closed sides. The subset may follow the polygon
along whole edges. -/
theorem closed_section_side (J : PolygonalCircle) {D E A : Set Plane}
    (hd : IsClosed D) (he : IsCompact E) (sep : Disjoint J.carrier E)
    (hj : J.carrier ⊆ frontier D) (bd : frontier D ⊆ J.carrier ∪ E)
    (ha : IsPreconnected A) (had : A ⊆ D) :
    A ⊆ J.closedRegion ∨ Disjoint A J.interiorRegion := by
  obtain ⟨p,_,⟨T,hT,hp,hD⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨k,hi,hc,hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hT.convex hT.infinite_interior.nonempty hT.isCompact.isBounded
  rw [hT.isCompact.isClosed.closure_eq] at hc
  let g := p.trans k
  have disk : g '' J.closedRegion = closedBall 0 1 := by
    change (fun x => k (p x)) '' J.closedRegion = _
    rw [← image_image (⇑k) (⇑p),hD,hc]
  have rim : g '' J.carrier = sphere 0 1 := by
    change (fun x => k (p x)) '' J.carrier = _
    rw [← image_image (⇑k) (⇑p),hp,hs]
  have inner_eq : g '' J.interiorRegion = ball 0 1 := by
    rw [← J.interior_closedRegion,g.image_interior,disk,interior_closedBall _ one_ne_zero]
  let f (x : Plane) := ‖g x‖
  have cf : Continuous f := g.continuous.norm
  have L (x : Plane) : x ∈ J.closedRegion ↔ f x ≤ 1 := by
    rw [← g.injective.mem_set_image,disk,mem_closedBall_zero_iff]
  have R (x : Plane) : x ∈ J.carrier ↔ f x = 1 := by
    rw [← g.injective.mem_set_image,rim,mem_sphere_zero_iff_norm]
  have I (x : Plane) : x ∈ J.interiorRegion ↔ f x < 1 := by
    rw [← g.injective.mem_set_image,inner_eq,mem_ball_zero_iff]
  by_contra! both
  obtain ⟨x,hx,hx'⟩ := not_subset.mp both.1
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp both.2
  have hx1 : 1 < f x := lt_of_not_ge (fun h => hx' ((L x).mpr h))
  have hy1 := (I y).mp hy'
  let U := Ioo (f y) (f x) ∩ (f '' E)ᶜ
  have openU : IsOpen U := isOpen_Ioo.inter (he.image cf).isClosed.isOpen_compl
  have oneU : (1:ℝ) ∈ U := ⟨⟨hy1,hx1⟩,fun ⟨z,hz,eq⟩ => disjoint_left.mp sep ((R z).mpr eq) hz⟩
  have sub : f ⁻¹' U ⊆ D := by
    intro w hw
    by_cases h : f w = 1
    · exact hd.frontier_subset (hj ((R w).mpr h))
    let B := g ⁻¹' sphere 0 (f w)
    have memB (u : Plane) : u ∈ B ↔ f u = f w := mem_sphere_zero_iff_norm
    have hB : IsPreconnected B := g.isPreconnected_preimage.mpr
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) 0 (norm_nonneg _)).isPreconnected
    have away (u : Plane) (hu : u ∈ B) : u ∉ frontier D := by
      intro H
      rcases bd H with hr|hE
      · exact h (((memB u).mp hu).symm.trans ((R u).mp hr))
      · exact hw.2 ⟨u,hE,(memB u).mp hu⟩
    have cov : B ⊆ interior D ∪ Dᶜ := by
      intro z hz
      by_cases hz' : z ∈ D
      · exact Or.inl ((mem_interior_iff_notMem_frontier hz').mpr (away z hz))
      · exact Or.inr hz'
    obtain ⟨z,hz,hzw⟩ := (ha.image f cf.continuousOn).ordConnected.out
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hx) (Ioo_subset_Icc_self hw.1)
    have allB := (hB.subset_or_subset isOpen_interior hd.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) cov).resolve_right
      (fun outside => outside ((memB z).mpr hzw) (had hz))
    exact interior_subset (allB ((memB w).mpr rfl))
  obtain ⟨p,hp⟩ := J.carrier_nonempty
  exact (hj hp).2 (interior_maximal sub (openU.preimage cf) (by simpa only [mem_preimage,(R p).mp hp] using oneU))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
