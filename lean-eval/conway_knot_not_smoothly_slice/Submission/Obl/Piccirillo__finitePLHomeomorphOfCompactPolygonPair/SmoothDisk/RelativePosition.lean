import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Main
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.FixedRim

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk

open Set Source.Obl.hs_neat_double_immersion_normal_position
open scoped ContDiff

/-- A neat smooth disk with an injective rim can be moved into normal position
while fixing an open neighborhood of its whole boundary. -/
theorem normal_position_preserving_rim [PlaneOpenImage]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk,Y)}
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (double : AtMostDouble d) (level : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    (charts : ImmersedCharts q ρ d) (rim : InjOn d {z : Disk | ‖(z : ℂ)‖ = 1}) :
    ∃ (e : C(Disk,Y)) (W : Set Y), IsOpen W ∧ {y | ρ (q y) = 0} ⊆ W ∧
      EqOn e d (d ⁻¹' W) ∧ AtMostDouble e ∧
      (∀ z : Disk, ρ (q (e z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
      ImmersedCharts q ρ e ∧ NormalCrossings q ρ e := by
  have hd : GoodImmersion q ρ d false := ⟨double,level,trivial,charts⟩
  obtain ⟨S⟩ := exists_finiteNormalSystem hd hq hρ.continuous
  obtain ⟨W,op,wall,fixed⟩ := normal_system_fixes_level_neighborhood S level rim
  obtain ⟨Q⟩ := exists_finitePairSystem S hd hq hρ hreg
  obtain ⟨a,e,raw,he,ha,cover⟩ := exists_generic_good S Q hd hq hρ.continuous
  refine ⟨e,W,op,wall,fun z hz => (raw z).trans (fixed a hz),he.1,he.2.1,he.2.2.2,?_⟩
  intro z w ne eq
  obtain ⟨i,hi⟩ := cover z w ne eq
  exact (Q.patch i).crossingAt (Q.collision i) hq hρ hreg hd he raw (ha i).1 (ha i).2 hi ne eq

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk
