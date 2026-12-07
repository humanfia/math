-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/SourcePaths.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/SourcePaths.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/SourcePaths.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.FaceTurns
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourceLabels
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ImmersedFaces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoubleEdgeIncidence

/-! Turn data at an actual endpoint of two ordered source segments. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

def facePair (c : PlanarCoordinates K) [Fintype K.vertices] (e : CrossingPair K f) :
    c.planeMesh.triangles × c.planeMesh.triangles := (planarFace c e.s e.hs e.sc,planarFace c e.t e.ht e.tc)

namespace CrossingDiagram
variable (M : CrossingDiagram K f)

def Traverses (e : CrossingPair K f) (x y : R3 × R3) : Prop :=
  (x = M.a e ∧ y = M.b e) ∨ (x = M.b e ∧ y = M.a e)

theorem Traverses.start {e : CrossingPair K f} {x y : R3 × R3} (h : M.Traverses e x y) :
    x ∈ orderedFacePoints f e.s e.t := by
  rw [M.points]
  exact h.elim (fun h => h.1 ▸ left_mem_segment ..) (fun h => h.1 ▸ right_mem_segment ..)

theorem Traverses.back {e : CrossingPair K f} {x y : R3 × R3} (h : M.Traverses e x y) : M.Traverses e y x :=
  h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

theorem Traverses.leaves_edge {e : CrossingPair K f} {x y : R3 × R3} (walk : M.Traverses e x y)
    {u : Finset R3} (two : u.card = 2) (sub : u ⊆ e.s) (start : x.1 ∈ sourceHull u) : y.1 ∉ sourceHull u := by
  classical
  intro finish
  have missing : ¬ e.s ⊆ u := fun h => by
    have dim := Finset.card_le_card h
    rw [e.sc,two] at dim
    omega
  obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp missing
  have away : u ⊆ e.s.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨fun eq => hu (eq ▸ hj),sub hj⟩
  have center : (midpoint ℝ x y).1 ∈ sourceHull u := (convex_convexHull ..).midpoint_mem start finish
  have middle : midpoint ℝ x y ∈ openSegment ℝ (M.a e) (M.b e) := by
    rcases walk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact midpoint_mem_openSegment ..
    · rw [midpoint_comm]
      exact midpoint_mem_openSegment ..
  exact M.inner e _ middle i (Or.inl ⟨hi,convexHull_mono away center⟩)

theorem first_turn (c : PlanarCoordinates K) [Fintype K.vertices] {F : R3 → R3} (H : ImmersedFaces K F)
    {l r : CrossingPair K f} (ne : l ≠ r) {x y z : R3 × R3} (left : M.Traverses l x y) (right : M.Traverses r x z)
    (edge : (carrierFace K x.1).card = 2) (full : carrierFace K x.2 = l.t) :
    FirstSheetTurn c.planeMesh (fun i : K.vertices => F i) (facePair c l) (facePair c r) (F x.1) (F y.1) (F z.1) := by
  let u := carrierFace K x.1
  have xl := left.start M
  have xr := right.start M
  have sx := carrierFace_spec K (K.convexHull_subset_space l.hs xl.1)
  have sy := carrierFace_spec K (K.convexHull_subset_space l.ht xl.2.1)
  have ul : u ⊆ l.s := sx.2.2 _ l.hs xl.1
  have ur : u ⊆ r.s := sx.2.2 _ r.hs xr.1
  have equal : l.t = r.t := Finset.eq_of_subset_of_card_le (full ▸ sy.2.2 _ r.ht xr.2.1) (by rw [l.tc,r.tc])
  have vu : (u : Set R3) ⊆ K.vertices := face_vertices sx.1
  have lv := face_vertices l.hs
  have rv := face_vertices r.hs
  have diff : l.s ≠ r.s := fun h => ne (CrossingPair.eq_of_faces h equal)
  refine ⟨Subtype.ext (congrArg (labels K) equal),fun h => diff ?_,labels K u,
    (labels_card vu).trans edge,labels_mono ul,labels_mono ur,?_,?_,?_⟩
  · have e : labels K l.s = labels K r.s := congrArg Subtype.val h
    exact (labels_vertices lv).symm.trans ((congrArg sourceVertices e).trans (labels_vertices rv))
  · rw [planar_hull c F vu]
    exact (H.subface_iff l.hs ul xl.1).mpr sx.2.1
  · rw [planar_hull c F vu]
    exact fun meet => left.leaves_edge M edge ul sx.2.1 ((H.subface_iff l.hs ul ((left.back M).start M).1).mp meet)
  · rw [planar_hull c F vu]
    exact fun meet => right.leaves_edge M edge ur sx.2.1 ((H.subface_iff r.hs ur ((right.back M).start M).1).mp meet)

end CrossingDiagram
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
