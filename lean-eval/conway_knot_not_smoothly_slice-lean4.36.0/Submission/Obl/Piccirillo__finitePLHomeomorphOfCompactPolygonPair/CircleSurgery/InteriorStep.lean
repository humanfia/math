import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Surgery

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery

open Set Topology

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ}

/-- Choose and round an innermost pair of interior circles. The planar
Schoenflies extension identifies the two source disks along the double curve. -/
theorem data_of_interior_component [PlaneGeometry.JordanTheorems]
    (hq : IsLocalHomeomorph q) (hρ : Continuous ρ) {d : C(Disk,Y)}
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (circle : ∃ a : collisionPairs id d, ∀ v ∈ connectedComponent a, ‖(v.val.1 : ℂ)‖ < 1) :
    Nonempty (SurgData q ρ d) := by
  obtain ⟨plan⟩ := exists_circlePlan hq hd hn circle
  obtain ⟨pre⟩ := surg_exists_pre hq hρ hd hn plan
  exact pre.toData hq

/-- Each interior double-circle surgery retains the level and smooth sheet
conditions, preserves the entire parametrized boundary, and strictly decreases
the number of connected components of the ordered double locus. -/
theorem interior_circle_reduction [PlaneGeometry.JordanTheorems]
    (hq : IsLocalHomeomorph q) (hρ : Continuous ρ) {d : C(Disk,Y)}
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (circle : ∃ a : collisionPairs id d, ∀ v ∈ connectedComponent a, ‖(v.val.1 : ℂ)‖ < 1) :
    ∃ e : C(Disk,Y), GoodImmersion q ρ e ∧ NormalCrossings q ρ e ∧
      EqOn e d {z : Disk | ‖(z : ℂ)‖ = 1} ∧ diagramComplexity e < diagramComplexity d := by
  obtain ⟨D⟩ := data_of_interior_component hq hρ hd hn circle
  exact ⟨D.e,⟨D.atMostDouble hd,D.level_iff hd,D.immersedCharts hq hd hn⟩,
    D.normalCrossings hq hd hn,fun z hz => (D.e_apply z).trans (D.emap_boundary hz),
    D.diagramComplexity_lt hq hd hn⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
