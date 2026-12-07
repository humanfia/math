-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right15

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right13Parents_0 : audit (Coverage.parentPorts right13Cache.portBook right12Reduced) 0 154 = true := by decide +kernel

private theorem right13Parents : ∀ j < right12Reduced.size, (Coverage.parentPorts right13Cache.portBook right12Reduced) j = true :=
  fun j hj => audit_at right13Parents_0 (Nat.zero_le j) hj

theorem right13PortCoverage : Coverage.PortsCovered right13Cache.portBook right12Reduced :=
  ⟨right13Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right14Parents_0 : audit (Coverage.parentPorts right14Cache.portBook right13Reduced) 0 256 = true := by decide +kernel

private theorem right14Parents : ∀ j < right13Reduced.size, (Coverage.parentPorts right14Cache.portBook right13Reduced) j = true :=
  fun j hj => audit_at right14Parents_0 (Nat.zero_le j) hj

theorem right14PortCoverage : Coverage.PortsCovered right14Cache.portBook right13Reduced :=
  ⟨right14Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right15Parents_0 : audit (Coverage.parentPorts right15Cache.portBook right14Reduced) 0 256 = true := by decide +kernel

private theorem right15Parents_256 : audit (Coverage.parentPorts right15Cache.portBook right14Reduced) 256 82 = true := by decide +kernel

private theorem right15Parents_0_338 : audit (Coverage.parentPorts right15Cache.portBook right14Reduced) 0 338 = true :=
  @audit_join _ 0 256 82 right15Parents_0 right15Parents_256

private theorem right15Parents : ∀ j < right14Reduced.size, (Coverage.parentPorts right15Cache.portBook right14Reduced) j = true :=
  fun j hj => audit_at right15Parents_0_338 (Nat.zero_le j) hj

theorem right15PortCoverage : Coverage.PortsCovered right15Cache.portBook right14Reduced :=
  ⟨right15Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right16Parents_0 : audit (Coverage.parentPorts right16Cache.portBook right15Reduced) 0 256 = true := by decide +kernel

private theorem right16Parents_256 : audit (Coverage.parentPorts right16Cache.portBook right15Reduced) 256 76 = true := by decide +kernel

private theorem right16Parents_0_332 : audit (Coverage.parentPorts right16Cache.portBook right15Reduced) 0 332 = true :=
  @audit_join _ 0 256 76 right16Parents_0 right16Parents_256

private theorem right16Parents : ∀ j < right15Reduced.size, (Coverage.parentPorts right16Cache.portBook right15Reduced) j = true :=
  fun j hj => audit_at right16Parents_0_332 (Nat.zero_le j) hj

theorem right16PortCoverage : Coverage.PortsCovered right16Cache.portBook right15Reduced :=
  ⟨right16Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
