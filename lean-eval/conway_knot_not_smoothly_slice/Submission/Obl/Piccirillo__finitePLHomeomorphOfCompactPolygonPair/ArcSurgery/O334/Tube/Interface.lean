
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeFunction, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Interface.lean:22-45, lib 73afa41051ce.
/-- A smooth function on a neighbourhood of the arc straightening both sheets and the level. -/
structure TubeFunction (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (ad : ArcData d)
    (Gα Gβ : Set Disk) (F : Y → ℝ × ℝ × ℝ) (L : ℝ) : Prop where
  L_pos : 0 < L
  γ_snd : ∀ s, (F (ad.γ s)).2 = 0
  γ_mono : StrictMono fun s => (F (ad.γ s)).1
  γ_zero : (F (ad.γ 0)).1 = 0
  γ_one : (F (ad.γ 1)).1 = L
  loc : ∀ s, ∃ O : Set Y, IsOpen O ∧ ad.γ s ∈ O ∧ InjOn q O ∧
    (∃ θ : OpenPartialHomeomorph E (ℝ × ℝ × ℝ), θ.source = q '' O ∧
      (∀ x ∈ O, θ (q x) = F x) ∧ ContDiffOn ℝ ∞ θ θ.source ∧
      ContDiffOn ℝ ∞ θ.symm θ.target) ∧
    d ⁻¹' O ⊆ Gα ∪ Gβ ∧
    (∀ y ∈ O, (F y).2.2 = 0 → 0 ≤ (F y).1 → (F y).1 ≤ L → ∃ z ∈ Gα, d z = y) ∧
    (∀ y ∈ O, (F y).2.1 = 0 → 0 ≤ (F y).1 → (F y).1 ≤ L → ∃ z ∈ Gβ, d z = y) ∧
    (∀ y ∈ O, ρ (q y) = 0 ↔ ((F y).1 = 0 ∨ (F y).1 = L)) ∧
    (∀ z ∈ Gα, d z ∈ O → (F (d z)).2.2 = 0 ∧
      (0 < (F (d z)).2.1 ↔ (ad.eα.symm z : ℂ).im < 0) ∧
      ((F (d z)).2.1 = 0 ↔ (ad.eα.symm z : ℂ).im = 0) ∧
      0 ≤ (F (d z)).1 ∧ (F (d z)).1 ≤ L) ∧
    (∀ z ∈ Gβ, d z ∈ O → (F (d z)).2.1 = 0 ∧
      (0 < (F (d z)).2.2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
      ((F (d z)).2.2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0) ∧
      0 ≤ (F (d z)).1 ∧ (F (d z)).1 ≤ L)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
