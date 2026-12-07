
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.EssentialChoice
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SurgeryX
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SurgeryY
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.arc_reduction, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction.lean:20-36, lib 73afa41051ce.
/-- The arc reduction in terms of the packaged conditions. -/
theorem arc_reduction {Y : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ}
    {d : C(Disk, Y)} (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ (↑(⊤ : ENat)) ρ)
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (hno : ¬ ∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1)
    (hni : ¬ Function.Injective d) :
    ∃ e : C(Disk, Y), GoodImmersion q ρ e ∧ NormalCrossings q ρ e ∧
      diagramComplexity e < diagramComplexity d := by
  obtain ⟨ad⟩ := exists_arcData hq hd hn hno hni
  obtain ⟨T⟩ := exists_tubeData hq hρ hd hn ad
  have hε : (0 : ℝ) < T.r / 8 := by linarith [T.r_pos]
  have hεr : 4 * (T.r / 8) < T.r := by linarith [T.r_pos]
  rcases essential_e0X_or_e0Y hq.continuous hd ad with hX | hY
  · exact ⟨eX ad T hε hεr, eX_goodImmersion hq hρ hd hn ad T hε hεr hX,
      eX_normalCrossings hq hρ hd hn ad T hε hεr, eX_complexity_lt hq hρ hd hn ad T hε hεr⟩
  · exact ⟨eY ad T hε hεr, eY_goodImmersion hq hρ hd hn ad T hε hεr hY,
      eY_normalCrossings hq hρ hd hn ad T hε hεr, eY_complexity_lt hq hρ hd hn ad T hε hεr⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_neat_normal_disk_arc_reduction, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction.lean:40-42, lib 73afa41051ce.
theorem Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.hs_neat_normal_disk_arc_reduction : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (q : Y → EuclideanSpace ℝ (Fin 3)) (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (d : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) Y), IsLocalHomeomorph q → ContDiff ℝ ↑(⊤ : ENat) ρ → ((∀ z w u : ↥(Metric.closedBall (0 : ℂ) 1), d z = d w → d z = d u → z = w ∨ z = u ∨ w = u) ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧ (¬ (∃ c : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) ↥({x : EuclideanSpace ℝ (Fin 3) | ρ x = 0}), ∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (c z : EuclideanSpace ℝ (Fin 3)) = q (d z))) ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ∃ (U : Set ↥(Metric.closedBall (0 : ℂ) 1)) (O : Set Y) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)), IsOpen U ∧ z ∈ U ∧ Set.InjOn d U ∧ Set.MapsTo d U O ∧ IsOpen O ∧ d z ∈ O ∧ Set.InjOn q O ∧ q '' O = φ.source ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ φ.source ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ.symm φ.target ∧ (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ d '' U ↔ (φ (q x)).2 = 0)) ∧ (‖(z : ℂ)‖ = 1 → ∀ x ∈ O, (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)))) → (∀ z w : ↥(Metric.closedBall (0 : ℂ) 1), z ≠ w → d z = d w → ∃ (U V : Set ↥(Metric.closedBall (0 : ℂ) 1)) (O : Set Y) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)), IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ Disjoint U V ∧ Set.InjOn d U ∧ Set.InjOn d V ∧ d ⁻¹' O = U ∪ V ∧ IsOpen O ∧ d z ∈ O ∧ Set.InjOn q O ∧ q '' O = φ.source ∧ φ (q (d z)) = (0, 0) ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ φ.source ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ.symm φ.target ∧ (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ d '' U ↔ (φ (q x)).2 = 0) ∧ (x ∈ d '' V ↔ (φ (q x)).1.im = 0)) ∧ (‖(z : ℂ)‖ = 1 → ∀ x ∈ O, (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (x ∈ d '' V ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))) → (¬ (∃ zw : ↥({zw : ↥(Metric.closedBall (0 : ℂ) 1) × ↥(Metric.closedBall (0 : ℂ) 1) | zw.1 ≠ zw.2 ∧ d zw.1 = d zw.2}), ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1)) → ¬ Function.Injective d → ∃ e : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) Y, ((∀ z w u : ↥(Metric.closedBall (0 : ℂ) 1), e z = e w → e z = e u → z = w ∨ z = u ∨ w = u) ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ρ (q (e z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧ (¬ (∃ c : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) ↥({x : EuclideanSpace ℝ (Fin 3) | ρ x = 0}), ∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (c z : EuclideanSpace ℝ (Fin 3)) = q (e z))) ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ∃ (U : Set ↥(Metric.closedBall (0 : ℂ) 1)) (O : Set Y) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)), IsOpen U ∧ z ∈ U ∧ Set.InjOn e U ∧ Set.MapsTo e U O ∧ IsOpen O ∧ e z ∈ O ∧ Set.InjOn q O ∧ q '' O = φ.source ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ φ.source ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ.symm φ.target ∧ (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0)) ∧ (‖(z : ℂ)‖ = 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)))) ∧ (∀ z w : ↥(Metric.closedBall (0 : ℂ) 1), z ≠ w → e z = e w → ∃ (U V : Set ↥(Metric.closedBall (0 : ℂ) 1)) (O : Set Y) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)), IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ Disjoint U V ∧ Set.InjOn e U ∧ Set.InjOn e V ∧ e ⁻¹' O = U ∪ V ∧ IsOpen O ∧ e z ∈ O ∧ Set.InjOn q O ∧ q '' O = φ.source ∧ φ (q (e z)) = (0, 0) ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ φ.source ∧ ContDiffOn ℝ ↑(⊤ : ENat) φ.symm φ.target ∧ (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0) ∧ (x ∈ e '' V ↔ (φ (q x)).1.im = 0)) ∧ (‖(z : ℂ)‖ = 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (x ∈ e '' V ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))) ∧ Nat.card (ConnectedComponents ↥({zw : ↥(Metric.closedBall (0 : ℂ) 1) × ↥(Metric.closedBall (0 : ℂ) 1) | zw.1 ≠ zw.2 ∧ e zw.1 = e zw.2})) < Nat.card (ConnectedComponents ↥({zw : ↥(Metric.closedBall (0 : ℂ) 1) × ↥(Metric.closedBall (0 : ℂ) 1) | zw.1 ≠ zw.2 ∧ d zw.1 = d zw.2})) := by
  intro Y _ _ q ρ d hq hρ hd hn hno hni
  exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.arc_reduction hq hρ hd hn hno hni

end

end
