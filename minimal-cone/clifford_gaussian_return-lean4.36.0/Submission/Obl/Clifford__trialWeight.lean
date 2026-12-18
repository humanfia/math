import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordEllipse
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordJetTable
import Submission.Lib.CliffordJetTransport
import Submission.Lib.CliffordStripSeed
import Submission.Lib.CliffordStripTrial
import Submission.Lib.CliffordThinTrial
import Submission.Lib.CliffordTrialChart
import Submission.Obl.Clifford__trialWeight.RealError
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.trialWeight`

The first-jet comparison gives a real bound for the difference between
the scaled area and a triangular Bernstein polynomial. Interpolating
this bound into a complex tube keeps the area away from zero on small
balls, where the holomorphic square root gives the derivative estimates.
-/

open Submission.Obl.Clifford__trialWeight

theorem Submission.Clifford.trialWeight : (Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)) → ∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → (∀ p ∈ Submission.Lib.CliffordThinTrial.collar, ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun q => Submission.Lib.CliffordStripSeed.raw a (0,q)) p) ∧ (∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, 0 < 1 + (Submission.Lib.CliffordTrialChart.X p).1 * a (Submission.Lib.CliffordTrialChart.X p)^2 ∧ ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (Submission.Lib.CliffordTrialChart.weight a) p ∧ Submission.Lib.CliffordStripTrial.JBound 8 20 27000 (Submission.Lib.CliffordTrialChart.weight a) p) := by
  exact Root.weight_of_area area_test
