import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_lift_cone_blowup.Lift
import Submission.Obl.iharm_lift_cone_blowup.BlowUp
set_option linter.unusedVariables false

/-!
# `Submission.iharm_lift_cone_blowup`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_lift_cone_blowup`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_lift_cone_blowup/`
belong to this obligation.
-/

theorem Submission.iharm_lift_cone_blowup : (∀ (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ), IsInfinityHarmonic (Metric.ball 0 1) u → IsInfinityHarmonic (Metric.ball 0 1) (fun Z : EuclideanSpace ℝ (Fin (d + 1)) => u (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i))) + Z (Fin.last d))) ∧ (∀ (n : ℕ) (w : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ), IsInfinityHarmonic (Metric.ball 0 1) w → (∀ Z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |w Z| ≤ M) → ∀ Z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8), ∀ W ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8), |w Z - w W| ≤ 32 * M * ‖Z - W‖) ∧ (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (R : ℕ → ℝ), IsOpen Ω → IsInfinityHarmonic Ω w → z ∈ Ω → (∀ i, 0 < R i) → Filter.Tendsto R Filter.atTop (nhds 0) → ∃ (φ : ℕ → ℕ) (P : EuclideanSpace ℝ (Fin n)), StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |w (z + R (φ i) • X) - w z - R (φ i) * inner ℝ P X| ≤ ε * R (φ i)) := by
  refine ⟨Submission.Obl.iharm_lift_cone_blowup.lift_clause, ?_, ?_⟩
  · intro n w M hw hM
    exact Submission.Obl.iharm_lift_cone_blowup.IsIH.lipschitz_seven_eighths
      ((Submission.Obl.iharm_lift_cone_blowup.isInfinityHarmonic_iff _ _).mp hw) hM
  · intro n Ω w z R hΩ hw hz hR hR0
    exact Submission.Obl.iharm_lift_cone_blowup.IsIH.blowup_linear hΩ
      ((Submission.Obl.iharm_lift_cone_blowup.isInfinityHarmonic_iff _ _).mp hw) hz hR hR0
