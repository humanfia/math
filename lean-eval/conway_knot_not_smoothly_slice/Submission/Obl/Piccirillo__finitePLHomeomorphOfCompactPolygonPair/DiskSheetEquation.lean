import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSheetNormals
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.OrientedEquation

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A disk with locally smooth sheets has a single ambient smooth function
vanishing on the disk with nonzero differential on the entire closed disk. -/
theorem regular_equation_of_disk_charts {d : ↥(closedBall (0:ℂ) 1) → R3}
    (cd : Continuous d) (inj : Injective d)
    (charts : ∀ x ∈ range d, ∃ D : DiskSheetChart (range d), x ∈ D.chart.source) :
    ∃ g : R3 → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ range d, g x = 0) ∧
      ∀ x ∈ range d, fderiv ℝ g x ≠ 0 := by
  obtain ⟨n,cn,hn⟩ := normal_of_disk_charts cd inj charts
  obtain ⟨g,sg,zero,positive⟩ := patch_oriented_equations (isCompact_range cd) n cn (by
    intro x
    obtain ⟨D,hx⟩ := charts x x.2
    have hz (y) (h : y ∈ range d ∩ D.chart.source) : D.height y = 0 :=
      ((D.member y h.2).mp h.1).1
    rcases lt_or_gt_of_ne (hn x D hx) with neg | pos
    · refine ⟨D.chart.source,-D.height,D.chart.open_source,hx,D.height_smooth.neg,
        fun y hy => by simp [hz y hy],?_⟩
      rw [(D.height_deriv hx).neg.fderiv]
      exact neg_pos.mpr neg
    · exact ⟨D.chart.source,D.height,D.chart.open_source,hx,D.height_smooth,hz,
        (D.height_deriv hx).fderiv.symm ▸ pos⟩)
  refine ⟨g,sg,zero,fun x hx h => ?_⟩
  have hp := positive ⟨x,hx⟩
  simp [h] at hp

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
