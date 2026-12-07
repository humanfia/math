-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/EdgeNeighbors.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamOwners
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamCrossing

open Set Geometry Filter Topology LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

namespace TriangleSheet

variable {s : Finset R3} (T : TriangleSheet s)

theorem body_closed : IsClosed T.body := by
  rw [← T.image_hull]
  exact ((s.finite_toSet.isCompact_convexHull ℝ).image T.project.continuous_of_finiteDimensional).isClosed

theorem place_in_hull {y : Plane} (hy : y ∈ T.body) : T.place y ∈ convexHull ℝ (s:Set R3) := by
  obtain ⟨x,hx,rfl⟩ := T.image_hull.symm.subset hy
  rwa [T.place_project hx]

end TriangleSheet

namespace CoarseEdge

variable {K : Mesh} (e : CoarseEdge K)

/-- Near an interior point of a coarse edge, each incident planar triangle
has only this edge on its outer boundary. -/
theorem nearby_rim (fin : K.faces.Finite) {x : R3} (inEdge : x ∈ e.hull) (off : x ∉ K.vertices)
    (u : e.Page) :
    ∀ᶠ y in 𝓝 ((SurfaceCuts.faceChart u.val).project x),
      y ∈ frontier (SurfaceCuts.faceChart u.val).body → (SurfaceCuts.faceChart u.val).place y ∈ e.hull := by
  let T := SurfaceCuts.faceChart u.val
  have back := T.place_project (e.hull_in_page u inEdge)
  have near : Tendsto T.place (𝓝 (T.project x)) (𝓝 x) := by
    have cb := T.place.continuous_of_finiteDimensional.tendsto (T.project x)
    rw [back] at cb
    exact cb
  filter_upwards [near.eventually (eventually_in_incident_faces fin x)] with y relevant rim
  have hull := T.place_in_hull (T.body_closed.frontier_subset rim)
  have member : T.project (T.place y) ∈ frontier T.body := by rw [T.project_place]; exact rim
  obtain ⟨v,hv,w,hw,vw,seg⟩ := (T.on_frontier hull).mp member
  have face := K.down_closed u.val.property.1
    (Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hw⟩) (by simp)
  let d : CoarseEdge K := ⟨{v,w},face,Finset.card_pair vw⟩
  have yd : T.place y ∈ d.hull := by simpa only [d,Finset.coe_insert,Finset.coe_singleton,convexHull_pair,CoarseEdge.hull] using seg
  have xd := relevant d.val d.property.1 yd
  exact (d.unique off xd inEdge) ▸ yd

end CoarseEdge

namespace SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

structure Neighbors (e : CoarseEdge K) (a : D.OnEdge e) where
  before : D.EdgeGap e
  after : D.EdgeGap e
  adjacent : before.succ = after.castSucc
  mark : (D.edgeOrder e).time before.succ = D.edgeParameter e a

noncomputable def neighbors (e : CoarseEdge K) (a : D.OnEdge e) : D.Neighbors e a := by
  have h := ((D.edgeOrder e).internal_iff (e.coord_interior (D.on_hull e a) (D.point_off a))).mp
    (Finset.mem_image_of_mem (D.edgeParameter e) (Finset.mem_univ a))
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩

/-- Both neighboring seam intervals are determined on the physical edge,
so the same pair works in every incident triangle. -/
theorem Neighbors.near {e : CoarseEdge K} {a : D.OnEdge e} (N : D.Neighbors e a)
    (fin : K.faces.Finite) (u : e.Page) :
    ∀ᶠ y in 𝓝 ((faceChart u.val).project (D.point a.val)),
      y ∈ frontier (faceChart u.val).body → y ≠ (faceChart u.val).project (D.point a.val) →
        y ∈ D.planarSeam e N.before u ∪ D.planarSeam e N.after u := by
  let P := D.edgeOrder e
  let T := faceChart u.val
  let z := D.point a.val
  have inz := D.on_hull e a
  have left : P.time N.before.castSucc < e.coord z := (P.increasing N.before).trans_eq N.mark
  have mid : P.time N.after.castSucc = e.coord z := (congrArg P.time N.adjacent).symm.trans N.mark
  have right : e.coord z < P.time N.after.succ := mid ▸ P.increasing N.after
  have coordNear : Tendsto (e.coord ∘ T.place) (𝓝 (T.project z)) (𝓝 (e.coord z)) := by
    have cb := (e.coord.continuous_of_finiteDimensional.comp T.place.continuous_of_finiteDimensional).tendsto
      (T.project z)
    change Tendsto (e.coord ∘ T.place) (𝓝 (T.project z)) (𝓝 (e.coord (T.place (T.project z)))) at cb
    rw [T.place_project (e.hull_in_page u inz)] at cb
    exact cb
  filter_upwards [e.nearby_rim fin inz (D.point_off a) u,coordNear.eventually (Ioo_mem_nhds left right)]
    with y inEdge within rim ne
  have hy := inEdge rim
  have recover : (faceChart u.val).project (e.line (e.coord (T.place y))) = y :=
    (congrArg T.project (e.line_coord hy)).trans (T.project_place y)
  have diff : e.coord (T.place y) ≠ e.coord z := by
    intro eq
    exact ne (recover.symm.trans (congrArg T.project ((congrArg e.line eq).trans (e.line_coord inz))))
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact Or.inl ⟨_,⟨_,⟨within.1,lt.trans_eq N.mark.symm⟩,rfl⟩,recover⟩
  · exact Or.inr ⟨_,⟨_,⟨mid.trans_lt gt,within.2⟩,rfl⟩,recover⟩

end SurfaceCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
