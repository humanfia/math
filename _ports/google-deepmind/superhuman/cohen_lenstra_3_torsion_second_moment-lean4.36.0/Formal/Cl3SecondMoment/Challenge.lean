/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_neg_fund_disc_finset
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion

/-
# Challenge Specification: Linear Upper Bound for the Second Moment of 3-Torsion

States `Cl3SecondMoment.cl3_second_moment_upper` on the minimal pure `D_*`
definition trust boundary (`D_neg_fund_disc`, `D_neg_fund_disc_finset`,
`D_imag_quad`, and `D_cl_torsion`) with zero custom axioms.
-/

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Linear upper bound on the second moment of 3-torsion in ideal class groups of
imaginary quadratic fields over negative fundamental discriminants `-D` with
`0 < D <= X`: there exists an absolute constant `C > 0` such that
`sum_{D in negFundDiscFinset X} (#Cl(K_{-D})[3])^2 <= C * X` for all `X >= 1`. -/
theorem cl3_second_moment_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ D ∈ negFundDiscFinset X, ((clTorsionCard D 3 : ℝ) ^ 2) ≤ C * X := by
  sorry

end Cl3SecondMoment
end
