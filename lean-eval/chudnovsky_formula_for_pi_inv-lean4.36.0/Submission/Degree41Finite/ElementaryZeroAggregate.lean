import Submission.Degree41Finite.Newton

set_option warningAsError false

namespace Degree41Finite

theorem elementaryAt_zero_coeff (n : Fin cutoff) :
    coeff (elementaryAt 0) n = if (n : Nat) = 0 then 1 else 0 := by
  fin_cases n <;> decide +kernel

end Degree41Finite
