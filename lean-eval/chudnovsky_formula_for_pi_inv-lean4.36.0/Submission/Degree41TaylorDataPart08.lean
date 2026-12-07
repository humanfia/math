import Submission.Degree41TaylorDataPart07

set_option warningAsError false

namespace Degree41TaylorKernel

theorem oddPrefixTruncAux_eq_power01 :
    oddPrefixTruncAux 71 = Degree41Finite.power01 := by
  calc
    oddPrefixTruncAux 71 =
        extendOddPrefixTrunc 63 8 (oddPrefixTruncAux 63) := by
      simpa using oddPrefixTruncAux_add 63 8
    _ = extendOddPrefixTrunc 63 8 oddPrefixCheckpoint63 := by
      rw [oddPrefixTruncAux_eq_checkpoint63]
    _ = Degree41Finite.power01 := by decide +kernel

end Degree41TaylorKernel
