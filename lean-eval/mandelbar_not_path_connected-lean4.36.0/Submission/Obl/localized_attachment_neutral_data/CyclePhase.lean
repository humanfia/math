import Submission.Port.RealIrreducible
import Submission.Obl.simple_parabolic_five_component_gate.Assembly

open Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data

/-- The neutral multiplier survives a change of phase on a fifth-return cycle. -/
theorem neutral_five_phase {c p : ℂ}
    (hp : (Tantibar c)^[5] p = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1) (k : ℕ) :
    (Tantibar c)^[5] ((Tantibar c)^[k] p) = (Tantibar c)^[k] p ∧
      deriv ((Tantibar c)^[10]) ((Tantibar c)^[k] p) = 1 := by
  have hfix := Submission.Obl.simple_parabolic_five_component_gate.fixed_iterate hp k
  refine ⟨hfix, Submission.Obl.simple_parabolic_five_component_gate.deriv_ten_eq_one hfix ?_⟩
  rw [Submission.Obl.simple_parabolic_five_component_gate.norm_deriv_ten_iterate hp, hd,
    norm_one]

end Submission.Obl.localized_attachment_neutral_data
