-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellCrosscuts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MarkedCrosscut
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.BoundedShell

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open scoped Topology Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

/-- At a point of an open edge of a triangulated surface the number of
incident triangles is odd exactly at a half-plane chart. -/
def ShellEdgeParity : Prop :=
  ∀ (K : Mesh), K.faces.Finite → ∀ (p q : R3), p ≠ q → ({p,q} : Finset R3) ∈ K.faces →
    ∀ (t : ℝ), t ∈ Ioo 0 1 → ∀ b : Bool, ShellPointChart K.space (AffineMap.lineMap p q t) b →
      (Odd (thirds K p q).ncard ↔ b = true)

/-- Measured, pairwise separated proper crosscuts on refinements of one
fixed surface. Each end has its exact original axial parameter. -/
theorem MeasurableShell.sample_crosscuts {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    (parity : ShellEdgeParity) (n : ℕ) :
    ∃ (m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width)
        (fun y => ‖h.symm y‖) S.radius S.vertexRadii (1-S.width) 1 n) (p : Fin n → ℝ → R3),
      (∀ s ∈ m.K.faces, ∃ t ∈ S.mesh.faces, convexHull ℝ (s : Set R3) ⊆ convexHull ℝ (t : Set R3)) ∧
      ∀ i, Continuous (p i) ∧ Formulas (p i) ∧ p i 0 = h (axialPoint (-(m.level i))) ∧
        p i 1 = h (axialPoint (m.level i)) ∧ InjOn (p i) (Icc 0 1) ∧
        MapsTo (p i) (Icc 0 1) (m.K.space ∩ m.height ⁻¹' {m.level i}) ∧
        Disjoint (p i '' Ioo 0 1) S.boundary.space := by
  obtain ⟨m,mark,ends⟩ := S.sample n
  have choices (i : Fin n) := by
    obtain ⟨pair,ne,ch⟩ := ends i
    apply crosscut_of_marked_pair m.finite (m.mark none).1 m.affine (m.regular i) pair ne
    intro e
    let t := (m.level i - m.height e.low)/(m.height e.high - m.height e.low)
    have ht : t ∈ Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr e.below) (sub_pos.mpr (e.below.trans e.above)),
        (div_lt_one (sub_pos.mpr (e.below.trans e.above))).mpr (sub_lt_sub_right e.above _)⟩
    have ep : e.point ∈ m.K.space := m.K.convexHull_subset_space e.edge (by
      simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using e.point_mem)
    exact (parity m.K m.finite _ _ e.different e.edge t ht _
      (ch _ ep (e.point_height m.affine))).trans decide_eq_true_iff
  choose p spec using choices
  refine ⟨m,p,m.refines_of_face_marks S.mesh (Subset.rfl) (fun t ht => ⟨some ⟨t,ht⟩,rfl⟩),?_⟩
  simpa only [mark] using spec

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
