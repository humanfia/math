-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamOwners.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.EdgeCuts

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

namespace CoarseEdge

variable {K : Mesh} (e : CoarseEdge K)

theorem hull_in_page (u : e.Page) : e.hull ⊆ convexHull ℝ (u.val.val : Set R3) :=
  convexHull_mono (show (e.val : Set R3) ⊆ (u.val.val : Set R3) from u.property)

theorem hull_on_rim (u : e.Page) {x : R3} (hx : x ∈ e.hull) :
    (SurfaceCuts.faceChart u.val).project x ∈ frontier (SurfaceCuts.faceChart u.val).body := by
  apply ((SurfaceCuts.faceChart u.val).on_frontier (e.hull_in_page u hx)).mpr
  have ends := e.ends
  refine ⟨_,u.property (ends.2 ▸ by simp),_,u.property (ends.2 ▸ by simp),ends.1,?_⟩
  simpa only [hull,ends.2,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using hx

end CoarseEdge

namespace SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n) (e : CoarseEdge K) (j : D.EdgeGap e)

noncomputable def planarSeam (u : e.Page) : Set Plane :=
  (faceChart u.val).project '' D.seam e j

theorem planarSeam_connected (u : e.Page) : IsConnected (D.planarSeam e j u) :=
  (D.seam_connected e j).image _ (faceChart u.val).project.continuous_of_finiteDimensional.continuousOn

theorem seam_hull : D.seam e j ⊆ e.hull :=
  (image_mono Ioo_subset_Icc_self).trans (D.closedSeam_hull e j)

theorem planarSeam_rim (u : e.Page) : D.planarSeam e j u ⊆ frontier (faceChart u.val).body := by
  rintro _ ⟨v,hv,rfl⟩
  exact e.hull_on_rim u (D.seam_hull e j hv)

theorem planarSeam_clear (u : e.Page) (Q : Set Plane) (member : Q ∈ D.cutSet u.val) :
    Disjoint (D.planarSeam e j u) Q := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp member
  have on : D.trace a.val ⊆ convexHull ℝ (u.val.val : Set R3) :=
    (congrArg (fun t : CoarseTriangle K => D.trace a.val ⊆ convexHull ℝ (t.val:Set R3)) a.property).mp
      (D.trace_in_face a.val)
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have same := (faceChart u.val).project_inj (on hy) (e.hull_in_page u (D.seam_hull e j hx)) eq
  apply Set.disjoint_left.mp (D.seam_clear e j a.val.1) hx
  exact same ▸ image_mono ((D.gaps a.val.1).order.closedGap_subset a.val.2) hy

theorem exists_seam_owner (u : e.Page) : ∃ J ∈ (D.disks u.val).rims,
    closure (D.planarSeam e j u) ⊆ J ∧
      ∀ x ∈ D.planarSeam e j u, (D.disks u.val).rims.filter (x ∈ ·) = {J} :=
  (D.disks u.val).seam (D.planarSeam_connected e j u) (D.planarSeam_rim e j u)
    (D.planarSeam_clear e j u)

noncomputable def owner (u : e.Page) : (D.disks u.val).rims :=
  ⟨(D.exists_seam_owner e j u).choose,(D.exists_seam_owner e j u).choose_spec.1⟩

noncomputable def seamTile (u : e.Page) : D.Tile := ⟨u.val,D.owner e j u⟩

theorem owner_closed (u : e.Page) {x : R3} (hx : x ∈ D.closedSeam e j) :
    (faceChart u.val).project x ∈ (D.owner e j u).val := by
  apply (D.exists_seam_owner e j u).choose_spec.2.1
  have toCl := (mapsTo_image (faceChart u.val).project (D.seam e j)).closure
    (faceChart u.val).project.continuous_of_finiteDimensional
  exact toCl (D.seam_in_closure e j ▸ hx)

theorem owner_unique (u : e.Page) {x : R3} (hx : x ∈ D.seam e j) (S : (D.disks u.val).rims) :
    (faceChart u.val).project x ∈ S.val ↔ S = D.owner e j u := by
  have only := (D.exists_seam_owner e j u).choose_spec.2.2 _ (mem_image_of_mem _ hx)
  refine ⟨fun inc => Subtype.ext (Finset.mem_singleton.mp (only ▸ Finset.mem_filter.mpr ⟨S.property,inc⟩)),?_⟩
  rintro rfl
  exact D.owner_closed e j u (image_mono Ioo_subset_Icc_self hx)

end SurfaceCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
