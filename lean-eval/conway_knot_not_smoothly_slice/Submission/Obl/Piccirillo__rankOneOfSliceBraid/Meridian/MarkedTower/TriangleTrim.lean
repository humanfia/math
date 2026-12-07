-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TriangleTrim.lean.
-- Adapted from o150/x0392 at 715ed45, TriangleTrim.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Brouwer

open Set Function Metric Topology AffineMap
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (ballRetract continuous_ballRetract ballRetract_of_norm_le)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A sufficiently large inner homothetic triangle leaves its entire outer
annulus in a prescribed open rim collar. The core has an affine basis. -/
theorem inner_triangle_in_rim_collar (p : AffineBasis (Fin 3) ℝ Plane) {W : Set Plane}
    (op : IsOpen W) (rim : frontier (convexHull ℝ (range p)) ⊆ W) :
    ∃ b : AffineBasis (Fin 3) ℝ Plane,
      convexHull ℝ (range b) ⊆ interior (convexHull ℝ (range p)) ∧
      convexHull ℝ (range p) \ interior (convexHull ℝ (range b)) ⊆ W := by
  let T := convexHull ℝ (range p)
  obtain ⟨c,hc⟩ := (show (interior T).Nonempty from ⟨_,p.centroid_mem_interior_convexHull⟩)
  have ct : IsCompact T := (finite_range p).isCompact_convexHull ℝ
  let bad := T \ W
  let f (u : ℝ × Plane) := lineMap c u.2 u.1
  have cf : Continuous f := by
    simp only [f,lineMap_apply_module]
    fun_prop
  have base : ({1} : Set ℝ) ×ˢ bad ⊆ f ⁻¹' interior T := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    obtain rfl : t = 1 := ht
    change lineMap c z 1 ∈ interior T
    rw [lineMap_apply_one]
    exact not_not.mp fun no => hz.2 (rim ⟨subset_closure hz.1,no⟩)
  obtain ⟨V,B,vo,_,one,outer,inside⟩ := generalized_tube_lemma isCompact_singleton
    (ct.diff op) (isOpen_interior.preimage cf) base
  obtain ⟨ε,he,ballV⟩ := isOpen_iff.mp vo 1 (one rfl)
  let s := 1 + ε/2
  have hs : 1 < s := by dsimp [s]; linarith
  have hs0 := zero_lt_one.trans hs
  have sv : s ∈ V := ballV (by rw [mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < s-1)]; dsimp [s]; linarith)
  let e := AffineEquiv.homothetyUnitsMulHom c (Units.mk0 s⁻¹ (inv_pos.mpr hs0).ne')
  let h := e.toContinuousAffineEquiv.toHomeomorph
  have forward (x : Plane) : h x = lineMap c x s⁻¹ := homothety_eq_lineMap ..
  have backward (x : Plane) : h.symm x = lineMap c x s := by
    change homothety c (s⁻¹)⁻¹ x = _
    rw [inv_inv,homothety_eq_lineMap]
  have ind := p.ind.map' e.toAffineMap e.injective
  let b : AffineBasis (Fin 3) ℝ Plane := ⟨e ∘ p,ind,
    ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩
  have image : h '' T = convexHull ℝ (range b) := by
    change e.toAffineMap '' convexHull ℝ (range p) = _
    rw [e.toAffineMap.image_convexHull,← range_comp]
    rfl
  refine ⟨b,?_,fun x hx => ?_⟩
  · rw [← image]
    rintro _ ⟨x,hx,rfl⟩
    rw [forward]
    exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior hc hx
      (lineMap_mem_openSegment ℝ c x ⟨inv_pos.mpr hs0,inv_lt_one_of_one_lt₀ hs⟩)
  · by_contra out
    have hi : f (s,x) ∈ interior T := inside ⟨sv,outer ⟨hx.1,out⟩⟩
    have pre : h.symm x ∈ interior T := backward x ▸ hi
    apply hx.2
    rw [← image,← h.image_interior]
    exact ⟨_,pre,h.apply_symm_apply x⟩

/-- A compact convex planar core with interior retracts the full parameter
plane. Its seam with the complementary annulus is path connected upstairs. -/
theorem convex_trim_topology {C T : Set Plane} (cc : IsCompact C) (cv : Convex ℝ C)
    (ni : (interior C).Nonempty) (sub : C ⊆ T) :
    (∃ r : C(Plane,C), ∀ x : C, r x.val = x) ∧
      IsPathConnected (Subtype.val ⁻¹' C : Set (T \ interior C : Set Plane)) := by
  obtain ⟨h,_,hb,hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv ni cc.isBounded
  rw [cc.isClosed.closure_eq] at hb
  let e := (h.image C).trans (Homeomorph.setCongr hb)
  let unit : C(Plane,closedBall (0 : Plane) 1) := ⟨ballRetract,continuous_ballRetract⟩
  let r := (e.symm : C(closedBall (0 : Plane) 1,C)).comp (unit.comp (h : C(Plane,Plane)))
  refine ⟨⟨r,fun x => ?_⟩,?_⟩
  · apply e.injective
    change e (e.symm (unit (h x.val))) = e x
    rw [e.apply_symm_apply]
    apply Subtype.ext
    apply ballRetract_of_norm_le
    have z : h x.val ∈ closedBall (0 : Plane) 1 := hb.subset (mem_image_of_mem h x.property)
    simpa only [mem_closedBall,dist_zero_right] using z
  · have front : IsPathConnected (frontier C) := h.isEmbedding.isInducing.isPathConnected_iff.mpr
      (hs.symm ▸ isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) 0 zero_le_one)
    apply IsInducing.subtypeVal.isPathConnected_iff.mpr
    have eq : Subtype.val '' (Subtype.val ⁻¹' C : Set (T \ interior C : Set Plane)) = frontier C := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨subset_closure hx,x.property.2⟩
      · intro hz
        have zc := cc.isClosed.frontier_subset hz
        exact ⟨⟨z,sub zc,hz.2⟩,zc,rfl⟩
    rwa [eq]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
