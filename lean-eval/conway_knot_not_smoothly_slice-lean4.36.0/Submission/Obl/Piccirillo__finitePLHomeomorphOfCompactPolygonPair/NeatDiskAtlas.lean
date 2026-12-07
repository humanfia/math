import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SheetTangents

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- The local smooth charts of a topologically parametrized disk. On its
rim the given ambient scalar level is the second transverse plane. -/
def NeatDiskCharts (d : ↥(closedBall (0:ℂ) 1) → R3) (ρ : R3 → ℝ) : Prop :=
  ∀ z, ∃ φ : OpenPartialHomeomorph R3 (ℂ × ℝ), d z ∈ φ.source ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    (‖z.val‖ < 1 → ∀ y ∈ φ.source, y ∈ range d ↔ (φ y).2 = 0) ∧
    (‖z.val‖ = 1 → ∀ y ∈ φ.source, (y ∈ range d ↔ (φ y).2 = 0 ∧ (φ y).1.re ≤ 0) ∧
      (ρ y = 0 ↔ (φ y).1.re = 0))

private theorem unique_left_half_plane : UniqueDiffOn ℝ {z : ℂ | z.re ≤ 0} := by
  apply uniqueDiffOn_convex (convex_halfSpace_re_le 0)
  have op : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  refine ⟨-1, interior_maximal (show {z : ℂ | z.re < 0} ⊆ {z | z.re ≤ 0} from fun z h => le_of_lt (show z.re < 0 from h)) op ?_⟩
  change (-1:ℂ).re < 0
  norm_num

theorem NeatDiskCharts.sheet {d : ↥(closedBall (0:ℂ) 1) → R3} {ρ : R3 → ℝ}
    (charts : NeatDiskCharts d ρ) (z : closedBall (0:ℂ) 1) :
    ∃ D : DiskSheetChart (range d), d z ∈ D.chart.source ∧
      (‖z.val‖ < 1 → D.allowed = univ) ∧
      (‖z.val‖ = 1 → D.allowed = {w | w.re ≤ 0} ∧
        ∀ y ∈ D.chart.source, ρ y = 0 ↔ (D.chart y).1.re = 0) := by
  obtain ⟨φ,hx,sf,sb,full,half⟩ := charts z
  rcases (mem_closedBall_zero_iff.mp z.2).lt_or_eq with lt | eq
  · let D : DiskSheetChart (range d) := ⟨φ,sf,sb,univ,uniqueDiffOn_univ,fun y hy => by simpa using full lt y hy⟩
    exact ⟨D,hx,fun _ => rfl,fun h => (lt.ne h).elim⟩
  · let D : DiskSheetChart (range d) := ⟨φ,sf,sb,_,unique_left_half_plane,fun y hy => (half eq y hy).1⟩
    exact ⟨D,hx,fun h => (h.ne eq).elim,fun _ => ⟨rfl,fun y hy => (half eq y hy).2⟩⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
