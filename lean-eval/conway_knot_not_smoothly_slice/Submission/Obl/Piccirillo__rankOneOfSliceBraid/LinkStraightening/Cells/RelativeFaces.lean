-- Adapted from this LOT tree, o088/x0337 at 9084d9d, Submission/Obl/Piccirillo__plApproximationOnOpenSet.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells.HandleReduction

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Straighten one segment with its two PL endpoint germs relative to the complement of its open support. -/
def RelativeEdges : Prop :=
  ∀ (a b : R3) (h : R3 ≃ₜ R3) (U : Set R3), a ≠ b → IsOpen U → openSegment ℝ a b ⊆ U →
    HasAffineFormulasAt h a → HasAffineFormulasAt h b →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ segment ℝ a b, HasAffineFormulasAt g x

/-- A two-vertex mesh face has the two endpoints of its segment as its rim. -/
theorem straighten_mesh_edge (edge : RelativeEdges) : FullBoundaryStraightening 2 := by
  classical
  intro s h U hs _ ho hU hPL
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  have hull : faceHull {a, b} = segment ℝ a b := by
    simp [faceHull, convexHull_pair]
  have rim : faceRim {a, b} = ({a, b} : Set R3) := by
    ext x
    simp [faceRim, faceHull, hab]
  rw [hull, rim] at hU
  rw [rim] at hPL
  rw [hull]
  apply edge a b h U hab ho
  · intro x hx
    refine hU ⟨openSegment_subset_segment ℝ a b hx, ?_⟩
    rintro (rfl | hxb)
    · exact hab (left_mem_openSegment_iff.mp hx)
    · obtain rfl : x = b := hxb
      exact hab (right_mem_openSegment_iff.mp hx)
  · exact hPL a (by simp)
  · exact hPL b (by simp)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells
