import Submission.Degree41TaylorDataPart08

set_option warningAsError false

namespace Degree41TaylorKernel

theorem oddPrefixTrunc_eq_power01 :
    oddPrefixTrunc = Degree41Finite.power01 := by
  exact oddPrefixTruncAux_eq_power01

end Degree41TaylorKernel
