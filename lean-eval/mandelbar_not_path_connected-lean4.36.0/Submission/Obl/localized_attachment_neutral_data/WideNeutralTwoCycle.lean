import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData0
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData1
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData2
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData3
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData4
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData5
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData6
import Submission.Obl.localized_attachment_neutral_data.WideNeutralData7

open Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data

open ExactIntervals

/-- Certified exclusion on the larger critical-phase disk of radius `3/40`. -/
theorem localized_neutral_two_cycle_eq_wide {c p q : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hp : ‖p‖ ≤ 3 / 40) (hq : ‖q‖ ≤ 3 / 40)
    (hpq : (Tantibar c)^[5] p = q) (hqp : (Tantibar c)^[5] q = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1) : p = q := by
  obtain ⟨i, j, hij⟩ := exists_markedCoefficientCell hc
  have hcert : ∃ D : CoefficientCertificate, D.check (markedCoefficientCell i j) = true := by
    fin_cases i
    · exact wideCertificate_row0 j
    · exact wideCertificate_row1 j
    · exact wideCertificate_row2 j
    · exact wideCertificate_row3 j
    · exact wideCertificate_row4 j
    · exact wideCertificate_row5 j
    · exact wideCertificate_row6 j
    · exact wideCertificate_row7 j
  obtain ⟨D, hD⟩ := hcert
  exact D.neutral_two_cycle_eq hij hD hp hq hpq hqp hd

theorem localized_neutral_ten_fixed_five_wide {c p : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hp : ‖p‖ ≤ 3 / 40)
    (hq : ‖(Tantibar c)^[5] p‖ ≤ 3 / 40)
    (hfix : (Tantibar c)^[10] p = p) (hd : deriv ((Tantibar c)^[10]) p = 1) :
    (Tantibar c)^[5] p = p := by
  exact (localized_neutral_two_cycle_eq_wide hc hp hq rfl
    (by simpa only [show (10 : ℕ) = 5 + 5 by rfl, Function.iterate_add_apply] using hfix) hd).symm

end Submission.Obl.localized_attachment_neutral_data
