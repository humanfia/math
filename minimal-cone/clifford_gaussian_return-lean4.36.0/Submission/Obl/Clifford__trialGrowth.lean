import Submission.Lib.CliffordJetTable
import Submission.Lib.CliffordTrialChart
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordEllipse
import Submission.Obl.Clifford__trialGrowth.Repair.Properties

/-! ## A quantitative witness for the fixed trial polynomial -/
open Submission.Obl.Clifford__trialGrowth.Repair
set_option autoImplicit false

theorem Submission.Clifford.trialGrowth :
    Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧
    (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧
      (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧
      ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10) := by
  obtain ⟨P,hP,eP,hb⟩ := fixed_growth
  exact ⟨fixed_fits,P,hP.smooth,eP,hb⟩
