-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PlanarFilling.lean.
-- Adapted from o150/x0392 at 715ed45, PlanarFilling.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.PolygonPartner

open Set Metric Topology
open scoped Pointwise
open Submission.Lib.SquareTubeGeometry (Square)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem center_convex_region {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hT : Convex ℝ T) (hB : IsCompact T) (hp : p ∈ interior T) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), e p = 0 ∧ e '' frontier T = sphere 0 1 := by
  let d := Homeomorph.addLeft (-p)
  let V := d '' T
  let B := ball (0 : ℝ × ℝ) 1
  have hc : Convex ℝ V := hT.vadd (-p)
  have hd : d p = 0 := neg_add_cancel p
  have h₀ : V ∈ 𝓝 0 := mem_interior_iff_mem_nhds.mp (by
    change 0 ∈ interior (d '' T)
    rw [← d.image_interior,← hd]
    exact mem_image_of_mem d hp)
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ (hB.image d.continuous).isBounded
  have b₀ : B ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  let k := gaugeRescaleHomeomorph V B hc h₀ hb (convex_ball _ _) b₀ (NormedSpace.isVonNBounded_ball ..)
  have hki : k '' interior V = interior B := image_gaugeRescaleHomeomorph_interior ..
  have hkf : k '' frontier V = sphere 0 1 := by
    have hkc : k '' closure V = closure B := image_gaugeRescaleHomeomorph_closure ..
    rw [frontier, image_sdiff k.injective,hki,hkc,← frontier]
    exact frontier_ball _ (by norm_num)
  refine ⟨d.trans k,?_,?_⟩
  · change gaugeRescale V B (d p) = 0
    rw [hd,gaugeRescale_zero]
  · change (k ∘ d) '' frontier T = _
    rw [image_comp,d.image_frontier]
    exact hkf

/-- Center a polygon at a prescribed point of its bounded component. -/
theorem centered_polygon_chart (J : Moise.PolygonalCircle) {p}
    (hp : p ∈ J.interiorRegion) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₜ (ℝ × ℝ),
      e p = 0 ∧ e '' J.carrier = sphere 0 1 := by
  obtain ⟨g,_,⟨C,⟨v,_,hv⟩,hg,hC⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let u := polygonCoordinates.symm.toHomeomorph
  let D := u '' C
  have co : Convex ℝ D := by
    change Convex ℝ (polygonCoordinates.symm '' C)
    rw [hv]
    exact (convex_convexHull ℝ _).linear_image polygonCoordinates.symm.toLinearMap
  have cp : IsCompact D := (hC ▸ J.isCompact_closedRegion.image g.continuous).image u.continuous
  have pi : u (g p) ∈ interior D := by
    change u (g p) ∈ interior (u '' C)
    rw [← u.image_interior,← hC,← g.image_interior,J.interior_closedRegion]
    exact mem_image_of_mem u (mem_image_of_mem g hp)
  obtain ⟨k,kp,kb⟩ := center_convex_region co cp pi
  refine ⟨(g.trans u).trans k,kp,?_⟩
  change (k ∘ (u ∘ g)) '' J.carrier = _
  rw [image_comp,image_comp,hg,u.image_frontier]
  exact kb

/-- A polygon that contracts in a planar subset encloses only points of that
subset. This uses the retraction of a punctured plane to its unit circle. -/
theorem polygon_filled_of_nullhomotopic (J : Moise.PolygonalCircle)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (h : J.carrier ⊆ W)
    (null : (ContinuousMap.inclusion h).Nullhomotopic) : J.closedRegion ⊆ W := by
  rw [J.closedRegion_eq_union]
  refine union_subset ?_ h
  intro p hp
  by_contra hW
  obtain ⟨e,ep,eb⟩ := centered_polygon_chart J hp
  let s : J.carrier ≃ₜ Square := (e.image J.carrier).trans (Homeomorph.setCongr eb)
  have nz (x : W) : e x.val ∈ ({0}ᶜ : Set (ℝ × ℝ)) := by
    change e x.val ≠ 0
    exact fun he => hW (e.injective (he.trans ep.symm) ▸ x.property)
  let w : C(W,({0}ᶜ : Set (ℝ × ℝ))) := ⟨fun x => ⟨e x.val,nz x⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk nz⟩
  let r : C(W,Square) := ⟨fun x => ((homeomorphUnitSphereProd (ℝ × ℝ)) (w x)).1,
    (homeomorphUnitSphereProd (ℝ × ℝ)).continuous.fst.comp w.continuous⟩
  have eq : (r.comp ((ContinuousMap.inclusion h).comp (s.symm : C(Square,J.carrier)))) =
      ContinuousMap.id Square := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    have idz : e (s.symm z).val = z.val := congrArg Subtype.val (s.apply_symm_apply z)
    change ((homeomorphUnitSphereProd _ (w ((ContinuousMap.inclusion h) (s.symm z)))).1.val) = z.val
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    change ‖e (s.symm z).val‖⁻¹ • e (s.symm z).val = z.val
    simp [idz,mem_sphere_zero_iff_norm.mp z.property]
  exact square_id_not_nullhomotopic (eq ▸ (null.comp_left (s.symm : C(Square,J.carrier))).comp_right r)

/-- A regular closed planar region with connected interior is the closed
polygonal disk as soon as one polygon on its frontier contracts in it. -/
theorem polygon_region_of_frontier_loop (J : Moise.PolygonalCircle)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (reg : closure (interior W) = W)
    (conn : IsPreconnected (interior W)) (bd : J.carrier ⊆ frontier W)
    (null : ∀ h : J.carrier ⊆ W, (ContinuousMap.inclusion h).Nullhomotopic) :
    W = J.closedRegion := by
  have cl : IsClosed W := reg ▸ isClosed_closure
  have sub := bd.trans cl.frontier_subset
  have filled := polygon_filled_of_nullhomotopic J sub (null sub)
  have cover : interior W ⊆ J.interiorRegion ∪ J.exteriorRegion := by
    rw [J.interior_union_exterior]
    exact fun x hx hxJ => (bd hxJ).2 hx
  have sides := conn.subset_or_subset J.isOpen_interiorRegion J.isOpen_exteriorRegion
    J.disjoint_interior_exterior cover
  obtain ⟨p,hp⟩ := J.isConnected_interiorRegion.nonempty
  have inside := interior_mono filled
  rw [J.interior_closedRegion] at inside
  have hi := sides.resolve_right (fun he =>
    disjoint_left.mp J.disjoint_interior_exterior hp (he (inside hp)))
  exact Subset.antisymm (reg ▸ closure_mono hi) filled

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
