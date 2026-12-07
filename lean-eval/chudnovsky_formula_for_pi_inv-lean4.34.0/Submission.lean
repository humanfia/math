import Mathlib.Analysis.Real.Pi.Chudnovsky
import Lake.Toml
import Lake.Util.Message
import Lean
import Submission.Helpers
import Submission.CM163ChudnovskySpecialization

open scoped Real

namespace Submission

theorem chudnovsky_formula_for_pi_inv :
    chudnovskySum = π⁻¹ := by
  exact CM163Certificate.chudnovsky_formula_for_pi_inv_certificate

end Submission
