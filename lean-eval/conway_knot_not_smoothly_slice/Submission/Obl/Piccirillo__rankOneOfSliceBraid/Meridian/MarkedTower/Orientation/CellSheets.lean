-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/CellSheets.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/CellSheets.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/CellSheets.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.CreaseHalfspaces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.LiftedSupport

/-! The marked coordinates of a lifted cell read the original two source
sheets, including the incoming and outgoing triangles at a fold. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory Matrix Filter Topology
open scoped Matrix
open PolygonClocks.Meridian SpatialPrism
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
    {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
variable (S : M.SignedTraversal c q)

abbrev faceImage (v : M.nodes) :=
  pairHull c.planeMesh (fun i : K.vertices => q (f i)) (S.faces v)

def sheetHull (side : Bool) (v : M.nodes) :=
  faceHull c.planeMesh (fun i : K.vertices => q (f i)) (if side then (S.faces v).1 else (S.faces v).2).val

theorem in_sheet (H : ImmersedFaces K (q ∘ f)) (side : Bool) (v : M.nodes)
    {x : R3} (hx : x ∈ sourceHull (faceSide side (S.edgeAt v))) :
    q (f x) ∈ S.sheetHull side v := by
  have sideHull {u : Finset R3} (hu : u ∈ K.faces) (tri : u.card = 3) {y : R3} (hy : y ∈ sourceHull u) :
      q (f y) ∈ faceHull c.planeMesh (fun i : K.vertices => q (f i)) (planarFace c u hu tri).val := by
    apply (Set.ext_iff.mp (planar_hull c (q ∘ f) (face_vertices hu)) _).mpr
    exact (H.subface_iff hu (Finset.Subset.refl _) hy).mpr hy
  cases side
  · exact sideHull (S.edgeAt v).ht (S.edgeAt v).tc hx
  · exact sideHull (S.edgeAt v).hs (S.edgeAt v).sc hx

theorem start_in (H : ImmersedFaces K (q ∘ f)) (v : M.nodes) : q (f v.val.1) ∈ S.faceImage v :=
  placed_in_pair c q H ((S.edge_traverses v).start M)

theorem end_in (H : ImmersedFaces K (q ∘ f)) (v : M.nodes) : q (f (S.next v).val.1) ∈ S.faceImage v :=
  placed_in_pair c q H (((S.edge_traverses v).back M).start M)

theorem Fold.cut {i j : M.nodes} {a b : Vec} (fold : S.Fold i j a b) (H : ImmersedFaces K (q ∘ f))
    (D : Vec →ᵃ[ℝ] ℝ) (fa : D.linear a = 0) (fb : D.linear b = 0)
    {x d : R3} (hx : x ∈ S.faceImage i ∩ S.faceImage j) (zero : D (physicalCoordinates x) = 0)
    (hd : d ∈ S.faceImage j) (behind : D (physicalCoordinates d) < 0) (side : Bool) {y : R3}
    (hy : y ∈ S.sheetHull side j) (forward : 0 ≤ D (physicalCoordinates y)) : y ∈ S.sheetHull side i := by
  have faithful := faithful_on_mesh c H
  rcases fold with ⟨equal,along⟩|⟨equal,along⟩ <;> cases side
  · simpa only [sheetHull,Bool.false_eq_true,ite_false,equal] using hy
  · exact along.clip faithful D fa ⟨hx.1.1,hx.2.1⟩ zero hd.1 behind hy forward
  · exact along.clip faithful D fb ⟨hx.1.2,hx.2.2⟩ zero hd.2 behind hy forward
  · simpa only [sheetHull,ite_true,equal] using hy

namespace Cells
variable {S} (C : S.Cells)

theorem end_height (v : M.nodes) : (C.mark v).cell.height (point (q := q) (S.next v)) = 1 := by
  have eq : (C.mark v).cell.core 1 = point (q := q) (S.next v) := by rw [(C.mark v).core_eq,AffineMap.lineMap_apply_one]
  exact (congrArg (C.mark v).cell.height eq.symm).trans ((C.mark v).cell.height_place ((0,0),1))

/-- Enforcing the two transverse end cuts leaves only the current marked face
on each sheet, even when the source point lay in a different neighboring face. -/
theorem cut_neighbors (H : ImmersedFaces K (q ∘ f)) {v w : M.nodes} {side : Bool}
    (near : w = v ∨ w = S.next.symm v ∨ w = S.next v) {y : R3} (hy : y ∈ S.sheetHull side w)
    (lower : 0 ≤ (C.mark v).cell.height (physicalCoordinates y))
    (upper : (C.mark (S.next v)).cell.height (physicalCoordinates y) ≤ 0) : y ∈ S.sheetHull side v := by
  rcases near with rfl|rfl|rfl
  · exact hy
  · obtain ⟨zero,za,zb⟩ := cell_height_axes (C.mark v)
    have common : q (f v.val.1) ∈ S.faceImage (S.next.symm v) := by simpa using S.end_in H (S.next.symm v)
    have behind : (C.mark v).cell.height (point (q := q) (S.next.symm v)) < 0 := by
      have h := (C.joins (S.next.symm v)).direction
      rw [(C.mark _).base] at h
      exact (congrArg (fun i => (C.mark i).cell.height (point (q := q) (S.next.symm v)) < 0) (S.next.apply_symm_apply v)).mp h
    exact (C.crease v).cut S H _ za zb ⟨S.start_in H v,common⟩ zero (S.start_in H _) behind side hy lower
  · obtain ⟨zero,za,zb⟩ := cell_height_axes (C.mark (S.next v))
    have fold : S.Fold v (S.next v) (C.a (S.next v)) (C.b (S.next v)) := by simpa using (C.crease (S.next v)).symm S
    let h := (C.mark (S.next v)).cell.height
    apply fold.cut S H (-h) (by change -h.linear _ = 0; exact neg_eq_zero.mpr za)
      (by change -h.linear _ = 0; exact neg_eq_zero.mpr zb) ⟨S.end_in H v,S.start_in H _⟩
      (neg_eq_zero.mpr zero) (S.end_in H (S.next v)) _ side hy (neg_nonneg.mpr upper)
    change -h (point (q := q) (S.next (S.next v))) < 0
    exact neg_neg_of_pos ((C.end_height (S.next v)).symm ▸ zero_lt_one)

theorem cell_axis (H : ImmersedFaces K (q ∘ f)) {v : M.nodes} (side : Bool) {ε : ℝ} (pos : 0 ≤ ε)
    (lo : (|(C.mark v).cell.frame.l| + |(C.mark v).cell.frame.m|)*ε < 1)
    (hi : (|(C.mark v).cell.frame.l/(C.mark v).cell.frame.a| + |(C.mark v).cell.frame.m/(C.mark v).cell.frame.b|)*ε < 1)
    {p : PrismCoordinates} (hp : inBox ε p) {u : Finset R3} (near : S.NearbyOn side v u)
    {x : R3} (hx : x ∈ sourceHull u) (eq : physicalCoordinates (q (f x)) = (C.mark v).cell.cell ε p) :
    (if side then p.1.2 else p.1.1) = 0 := by
  obtain ⟨w,adj,rfl⟩ := near
  have own := C.cut_neighbors H adj (S.in_sheet H side w hx)
    (eq ▸ (C.mark v).cell.cell_height_nonneg pos lo p hp)
    (eq ▸ (C.mark v).cell.cell_before_following _ (C.joins v) pos hi p hp)
  obtain ⟨r,_,dir⟩ := C.oriented v
  have planes := (C.mark v).sheet_planes (C.start v) dir p (mul_nonneg pos hp.1.1)
  have origin := S.start_in H v
  have samePlane (T : c.planeMesh.triangles) {x y : R3}
      (a : x ∈ faceHull c.planeMesh (fun i : K.vertices => q (f i)) T.val)
      (b : y ∈ faceHull c.planeMesh (fun i : K.vertices => q (f i)) T.val) :
      (physicalCoordinates y-physicalCoordinates x) ⬝ᵥ faceNormal c.planeMesh (fun i : K.vertices => q (f i)) T = 0 := by
    have eq := Set.ext_iff.mp (physicalFace_hull c.planeMesh (fun i : K.vertices => q (f i)) T)
    exact displacement_in_plane _ ((eq _).mpr a) ((eq _).mpr b)
  cases side
  · apply planes.2.1.mp
    rw [← eq]
    exact samePlane _ origin.2 own
  · apply planes.1.mp
    rw [← eq]
    exact samePlane _ origin.1 own

end Cells
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal
