import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordEllipse
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordJetTable
import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordThinTrial
import Submission.Lib.CliffordTrialChart
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordHeightOrder
import Submission.Lib.CliffordTrialSlope
import Submission.Obl.Clifford__trialRealJets
import Submission.Obl.Clifford__trialChartBudget
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.trialHeight`

Glue of the split. `trialRealJets` bounds the jets of the polynomial G on the band,
`trialChartBudget` supplies the majorants of √K and of the inverse differential and
the scalar tests. Together they are a `CliffordHeightOrder.Order.Budget` at every
interior point of the band, so `Order.physical` gives the derivatives of T = q a of
orders two through nine on the collar and the size of a. The Hessian bound and the
first-jet comparison give the slope by `CliffordTrialSlope.Slope.collar_slope`.
-/

theorem Submission.Clifford.trialHeight : (Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)) → ∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → (∀ p ∈ Submission.Lib.CliffordThinTrial.collar, 1 + |Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordTriangle.Triangle.time a) p| ≤ 2 * Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordTriangle.Triangle.time a) p) ∧ (∀ p ∈ Submission.Lib.CliffordThinTrial.collar, ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordTriangle.Triangle.time a) p‖ ≤ 1000^j) ∧ Submission.Lib.CliffordStripDrive.Bound a (10^9-100) := by
  rintro ⟨hf, -⟩ a ha
  have hb : ∀ z ∈ interior Submission.Lib.CliffordJetTransport.band,
      Submission.Lib.CliffordHeightOrder.Order.Budget z := fun z hz =>
    (Submission.Clifford.trialChartBudget z hz).budget
      (fun i hi => Submission.Clifford.trialRealJets z (interior_subset hz) i hi)
  obtain ⟨hhigh, hsize⟩ := Submission.Lib.CliffordHeightOrder.Order.physical hb ha
  refine ⟨Submission.Lib.CliffordTrialSlope.Slope.collar_slope ha hf (fun p hp => ?_), hhigh, hsize⟩
  simpa using hhigh p hp 1 le_rfl (by norm_num)
