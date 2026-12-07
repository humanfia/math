-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellIncidence.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PageExistence
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellCrosscuts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open scoped Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds vertex_of_face)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

/-- The number of incident triangles is exactly one at a half-plane chart,
and exactly two at a plane chart, at every interior point of an edge. -/
theorem shell_incident_triangles (K : Mesh) (finite : K.faces.Finite) (p q : R3) (pq : p ≠ q)
    (edge : ({p,q} : Finset R3) ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo 0 1) (b : Bool)
    (chart : ShellPointChart K.space (AffineMap.lineMap p q t) b) :
    (thirds K p q).ncard = if b then 1 else 2 := by
  obtain ⟨r,hr⟩ := exists_edge_page finite pq edge ht chart
  cases b with
  | false =>
    obtain ⟨s,hs,sr⟩ := second_edge_page finite pq edge hr ht chart
    have eq : thirds K p q = {r,s} := subset_antisymm (two_pages_exhaust pq hr hs sr.symm ht (Subset.rfl) chart).2
      (insert_subset hr (singleton_subset_iff.mpr hs))
    simp [eq,sr.symm]
  | true =>
    have eq : thirds K p q = {r} := by
      apply subset_antisymm _ (singleton_subset_iff.mpr hr)
      intro s hs
      by_contra ns
      have sr : s ≠ r := ns
      exact Bool.noConfusion (two_pages_exhaust pq hr hs sr.symm ht (Subset.rfl) chart).1
    simp [eq]

theorem shell_edge_parity : ShellEdgeParity := by
  intro K finite p q pq edge t ht b chart
  rw [shell_incident_triangles K finite p q pq edge ht b chart]
  cases b <;> decide

/-- After restricting the fixed surface to an arbitrarily narrow shell,
choose as many disjoint polygonal proper crosscuts as requested. All use
one refinement and the prescribed true endpoints and radial windows. -/
theorem exists_proper_shell_crosscuts (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : MeasurableShell h, S.width ≤ δ ∧ (∀ s ∈ S.mesh.faces, s.card ≤ 3) ∧
      ∀ n : ℕ, ∃ (m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width)
        (fun y => ‖h.symm y‖) S.radius S.vertexRadii (1-S.width) 1 n) (p : Fin n → ℝ → R3),
      (∀ s ∈ m.K.faces, ∃ t ∈ S.mesh.faces, convexHull ℝ (s : Set R3) ⊆ convexHull ℝ (t : Set R3)) ∧
      ∀ i, Continuous (p i) ∧ Formulas (p i) ∧ p i 0 = h (axialPoint (-(m.level i))) ∧
        p i 1 = h (axialPoint (m.level i)) ∧ InjOn (p i) (Icc 0 1) ∧
        MapsTo (p i) (Icc 0 1) (m.K.space ∩ m.height ⁻¹' {m.level i}) ∧
        Disjoint (p i '' Ioo 0 1) S.boundary.space := by
  obtain ⟨original⟩ := exists_measurable_shell h neg pos
  obtain ⟨S,small,size,_⟩ := original.restrict_band hδ
  exact ⟨S,small,size,S.sample_crosscuts shell_edge_parity⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
