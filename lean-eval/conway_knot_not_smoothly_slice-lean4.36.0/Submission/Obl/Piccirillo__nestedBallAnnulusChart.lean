import Submission.Obl.Piccirillo__nestedBallAnnulusChart.EndpointModel
import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Support
import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Round

open LeanEval.KnotTheory Set Metric
open Submission.Obl.Piccirillo__nestedBallAnnulusChart

theorem Submission.Piccirillo.nestedBallAnnulusChart : ∀ (H : LeanEval.KnotTheory.TopAmbientIsotopy) (r R : ℝ), 0 < r → r < R → (∀ t : unitInterval, H.H (t : ℝ) '' Metric.closedBall 0 r ⊆ Metric.ball 0 R) → ∃ (b : (Metric.sphere (0 : LeanEval.KnotTheory.R3) 1) ≃ₜ (Metric.sphere (0 : LeanEval.KnotTheory.R3) 1)) (C : unitInterval × (Metric.sphere (0 : LeanEval.KnotTheory.R3) 1) → LeanEval.KnotTheory.R3), Continuous C ∧ Function.Injective C ∧ Set.range C = Metric.closedBall 0 R \ (H.H 1 '' Metric.ball 0 r) ∧ (∀ u, C (0, u) = H.H 1 (r • (u : LeanEval.KnotTheory.R3))) ∧ ∀ u, C (1, u) = R • (b u : LeanEval.KnotTheory.R3) := by
  intro H r R hr hrR htrack
  obtain ⟨F, L, hL, hfix, hagree⟩ := compact_endpoint_model H htrack
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall (0 : R3) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩ F.continuous.norm.continuousOn
  have hFp : ‖F p‖ < R := by
    rw [hagree hp]
    exact mem_ball_zero_iff.mp (htrack 1 (mem_image_of_mem _ hp))
  let m := max r ‖F p‖
  have hmR : m < R := max_lt hrR hFp
  obtain ⟨G, hext, hcore⟩ := fit_support (hr.trans_le (le_max_left ..)) hmR F hL hfix
  apply chart_of_localization (H.H 1) G hr hrR _ hext
  intro x hx
  exact (hcore x ((mem_closedBall_zero_iff.mp hx).trans (le_max_left ..))
    ((hmax hx).trans (le_max_right ..))).trans (hagree hx)
