-- Adapted from this LOT tree, o154/x0408 at 45e6b78, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MeasuredShell.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellFrames
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.LevelPoles
import Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.FaceChart

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology Classical
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.PolyhedralRegions

/-- A single finite triangulation, its marked boundary subcomplex, and a
model for measuring the two polar intervals in the physical space. -/
structure MeasurableShell (h : R3 ≃ₜ R3) where
  width : ℝ
  bounds : width ∈ Ioo 0 1
  mesh : SimplicialComplex ℝ R3
  boundary : SimplicialComplex ℝ R3
  finite : mesh.faces.Finite
  subcomplex : boundary ≤ mesh
  identifies : ∀ x ∈ radialShell width, h x ∈ boundary.space ↔ x ∈ range axialPoint
  regular : ∀ y ∈ mesh.space, h.symm y ∈ radialShell width →
    ShellPointChart mesh.space y (decide (y ∈ boundary.space))
  radius : R3 → ℝ
  continuous : Continuous radius
  formulas : Formulas radius
  agrees : EqOn (fun y => ‖h.symm y‖) radius (polarMark h width)

theorem exists_measurable_shell (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) : Nonempty (MeasurableShell h) := by
  classical
  obtain ⟨e,s,K,J,he,fin,sub,loc⟩ := marked_shell_surface h neg pos
  obtain ⟨d,g,hd,small,cg,fg,agree⟩ := shrink_to_radius_model h neg pos he.1
  refine ⟨⟨d,hd,K,J,fin,sub,fun x hx => (loc x (radialShell_mono small hx)).1,?_,g,cg,fg,agree⟩⟩
  intro y hy shell
  obtain ⟨x,rfl⟩ := h.surjective y
  rw [h.symm_apply_apply] at shell
  obtain ⟨ident,on,off⟩ := loc x (radialShell_mono small shell)
  by_cases mark : h x ∈ J.space
  · obtain ⟨t,rfl⟩ := ident.mp mark
    simpa only [decide_eq_true mark] using boundary_shell_chart (S := K.space) h s t
      ((on (mem_range_self t)).mono (fun _ => And.left))
  · obtain ⟨G,L,v,_,fix,zero,unit,chart⟩ := off hy (fun hx => mark (ident.mpr hx))
    simpa only [decide_eq_false mark] using interior_shell_chart G L v fix zero unit chart

namespace MeasurableShell

variable {h : R3 ≃ₜ R3} (S : MeasurableShell h)

/-- The boundary and every closed coarse simplex remain marked in a common
refinement. -/
noncomputable def marks : Option S.mesh.faces → Set R3
  | none => S.boundary.space
  | some t => convexHull ℝ (t.val : Set R3)

noncomputable def vertexRadii : Set ℝ := (fun y => ‖h.symm y‖) '' S.mesh.vertices

/-- Choose arbitrarily many separated regular levels after fixing the coarse
mesh. Each whole level lies inside the true shell, avoids the coarse vertex
radii, and meets the boundary in precisely two prescribed points. -/
theorem sample (n : ℕ) :
    ∃ m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width)
        (fun y => ‖h.symm y‖) S.radius S.vertexRadii (1-S.width) 1 n,
      (m.marked none).space = S.boundary.space ∧
      ∀ i, ((m.marked none).space ∩ m.height ⁻¹' {m.level i} =
          {h (axialPoint (-(m.level i))),h (axialPoint (m.level i))}) ∧
        h (axialPoint (-(m.level i))) ≠ h (axialPoint (m.level i)) ∧
        ∀ y ∈ m.K.space, m.height y = m.level i →
          ShellPointChart m.K.space y (decide (y ∈ (m.marked none).space)) := by
  classical
  let := S.finite.to_subtype
  have front : S.boundary.space ⊆ S.mesh.space := by
    intro y hy
    obtain ⟨t,ht,hit⟩ := S.boundary.mem_space_iff.mp hy
    exact S.mesh.convexHull_subset_space (S.subcomplex ht) hit
  have cut : ∀ i, HasCutPlanes (S.marks i) := by
    rintro (_ | t)
    · exact cuts_complex _ (S.finite.subset S.subcomplex)
    · exact cuts_convexHull t.val
  have hv : S.mesh.vertices.Finite := S.mesh.vertices_eq ▸ S.finite.biUnion (fun s _ => s.finite_toSet)
  have compact := Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.compact_face_space S.finite
  obtain ⟨m⟩ := exists_measured_levels S.marks cut compact (cuts_complex _ S.finite) (compact_polar_mark ..)
    (fun y => ‖h.symm y‖) S.radius h.symm.continuous.norm.continuousOn S.continuous S.formulas S.agrees
    (hv.image (fun y => ‖h.symm y‖)) (show 1-S.width < 1 by linarith [S.bounds.1]) n
  have marked : (m.marked none).space = S.boundary.space :=
    (m.mark none).2.trans (inter_eq_right.mpr front)
  refine ⟨m,marked,fun i => ?_⟩
  obtain ⟨poles,diff⟩ := measured_level_poles m S.bounds S.agrees front S.identifies i
  refine ⟨marked ▸ poles,diff,fun y hy level => ?_⟩
  rw [m.space] at hy
  have inside := measured_surface_in_shell m S.bounds.1 i hy level
  simpa only [m.space,marked] using S.regular y hy inside

end MeasurableShell
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
