-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/PolygonPartner.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.PlaneLifts
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleHomotopy
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

/-! Partner disks for meridian circles with polygonal plane lifts. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Topology Metric Submission.Lib.SquareTubeGeometry

/-- Linear coordinates for the polygons in the Euclidean plane. -/
def polygonCoordinates : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm

private theorem straighten_polygon_range (g : C(Square,Plane))
    (J : Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle)
    (hg : polygonCoordinates '' range g = J.carrier) :
    ∃ e : Plane ≃ₜ Plane, e '' sphere 0 1 = range g := by
  obtain ⟨h,_,⟨C,⟨v,_,hc⟩,hF,hC⟩,_⟩ := J.polygonal_schoenflies_rel _ isOpen_univ (subset_univ _)
  let u := polygonCoordinates.toHomeomorph
  let B := u.symm '' C
  have hco : Convex ℝ B := by
    change Convex ℝ (polygonCoordinates.symm '' C)
    rw [hc]
    exact (convex_convexHull ℝ (range v)).linear_image polygonCoordinates.symm.toLinearMap
  have hcm : IsCompact C := hC ▸ J.isCompact_closedRegion.image h.continuous
  have hne : (interior C).Nonempty := by
    rw [← hC, ← h.image_interior, J.interior_closedRegion]
    exact J.isConnected_interiorRegion.nonempty.image h
  have hneB : (interior B).Nonempty := by
    rw [show B = u.symm '' C from rfl, ← u.symm.image_interior]
    exact hne.image _
  obtain ⟨k,_,_,hk⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hco hneB
    (hcm.image u.symm.continuous).isBounded
  let G := ((u.trans h).trans u.symm).trans k
  have hG : G '' range g = sphere 0 1 := by
    change (k ∘ (u.symm ∘ (h ∘ u))) '' _ = _
    rw [image_comp,image_comp,image_comp,show u '' range g = J.carrier from hg,hF,u.symm.image_frontier]
    exact hk
  refine ⟨G.symm, ?_⟩
  rw [← hG,image_image]
  exact (image_congr (fun _ _ => G.symm_apply_apply _)).trans (image_id _)

/-- An embedded loop on the torus with a polygonal closed lift bounds an
embedded disk. The disk agrees with the loop at each individual boundary point. -/
theorem torus_disk_of_polygon_lift (f : C(Square,Torus)) (hf : Injective f)
    (g : C(Square,Plane)) (hl : ∀ z, planeToTorus (g z) = f z)
    (J : Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle)
    (hg : polygonCoordinates '' range g = J.carrier) :
    ∃ d : C(CellDisk Plane,Torus), Injective d ∧
      ∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z := by
  obtain ⟨e,he⟩ := straighten_polygon_range g J hg
  exact torus_disk_of_plane_straightening f hf g hl e he

/-- On a torus cut along a meridian annulus, a contractible intersection
circle lifts closed. It bounds a disk on the surface if its lift is polygonal
in the indicated torus coordinates. -/
theorem polygonal_partner_disk (a : Square) {S : Set Cylinder} (k : S ≃ₜ Torus)
    (hπ : ∀ x : S, Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x))
    (f : C(Square,S)) (hf : Injective f) (w : C(Square,unitInterval × Square))
    (hw : ∀ z, (f z).val = meridianInclusion a (w z)) (hn : w.Nullhomotopic)
    (poly : ∀ g : C(Square,Plane), (∀ z, planeToTorus (g z) = k (f z)) →
      ∃ J : Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle,
        polygonCoordinates '' range g = J.carrier) :
    ∃ d : C(CellDisk Plane,S), Injective d ∧
      ∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z := by
  let v := (k : C(S,Torus)).comp f
  have hv := (intersection_circle_null_iff a S hπ f w hw).mpr hn
  obtain ⟨g,hg⟩ := plane_lift_of_nullhomotopic v (hv.comp_right (k : C(S,Torus)))
  obtain ⟨J,hJ⟩ := poly g hg
  obtain ⟨d,di,db⟩ := torus_disk_of_polygon_lift v (k.injective.comp hf) g hg J hJ
  refine ⟨(k.symm : C(Torus,S)).comp d,k.symm.injective.comp di,fun z => ?_⟩
  change k.symm (d _) = f z
  rw [db]
  exact k.symm_apply_apply _

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
