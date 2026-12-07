-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct.lean.
import Mathlib
import Submission.Lib.FramedTorusCharts
import Submission.Lib.SurgeryVertex
import Submission.Lib.TetrahedronTorus
import Submission.Obl.Surgery__localizedTetrahedronTori.MomentEvaluation
import Submission.Obl.Surgery__localizedTetrahedronTori.EdgePullback

/-! Four marked charts for two stationary and two moving surgery vertices. -/

open Submission.Obl.Surgery__localizedTetrahedronTori
open Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Submission.Obl.Surgery__localizedTetrahedronTori.ChamberCoordinates
open Submission.Obl.Surgery__localizedTetrahedronTori.LabelledReadouts

theorem Submission.Obl.Surgery__localizedTetrahedronTori.framedTorusMomentProduct : ∀ (S : Submission.Lib.SurgeryVertex.Stationary) (M : Submission.Lib.SurgeryVertex.Moving), ∃ (C : Bool → Bool → Submission.Lib.FramedTorusCharts.Chart) (F : Fin 2 → Submission.Lib.SurgeryVertex.Stationary.Flags S) (G : Fin 2 → Submission.Lib.SurgeryVertex.Moving.Flags M) (n : ℕ), 0 < n ∧ |Submission.Lib.TetrahedronTorus.switchSum (fun a b ↦ Submission.Lib.FramedTorusCharts.Chart.period (C a b))| = 24 * (n : ℝ) * |Submission.Lib.SurgeryVertex.Stationary.moment S (F 0)| * |Submission.Lib.SurgeryVertex.Stationary.moment S (F 1)| * |Submission.Lib.SurgeryVertex.Moving.moment M (G 0)| * |Submission.Lib.SurgeryVertex.Moving.moment M (G 1)| := by
  intro P M
  let T := VertexSystem.system P M
  obtain ⟨F⟩ := exists_selection T
  obtain ⟨W⟩ := exists_weights T
  refine ⟨PhysicalCylinder.chart F W,stationaryFlags P M F,movingFlags P M F,1,by decide,?_⟩
  have h := MomentEvaluation.switch_charts P M F W (by
    intro a b x hx e
    apply EdgePullback.row F W a b (total T a b) e
    · rw [← image_domain P M a b]
      exact ⟨x,hx,rfl⟩
    · exact reflected_germ P M F a b e hx)
  simpa only [Nat.cast_one,mul_one] using h
