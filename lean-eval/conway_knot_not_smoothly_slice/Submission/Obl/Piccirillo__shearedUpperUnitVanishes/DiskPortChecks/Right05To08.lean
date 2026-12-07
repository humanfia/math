-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right05Parents_0 : audit (Coverage.parentPorts right05Cache.portBook right04Reduced) 0 10 = true := by decide +kernel

private theorem right05Parents : ∀ j < right04Reduced.size, (Coverage.parentPorts right05Cache.portBook right04Reduced) j = true :=
  fun j hj => audit_at right05Parents_0 (Nat.zero_le j) hj

theorem right05PortCoverage : Coverage.PortsCovered right05Cache.portBook right04Reduced :=
  ⟨right05Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right06Parents_0 : audit (Coverage.parentPorts right06Cache.portBook right05Reduced) 0 22 = true := by decide +kernel

private theorem right06Parents : ∀ j < right05Reduced.size, (Coverage.parentPorts right06Cache.portBook right05Reduced) j = true :=
  fun j hj => audit_at right06Parents_0 (Nat.zero_le j) hj

theorem right06PortCoverage : Coverage.PortsCovered right06Cache.portBook right05Reduced :=
  ⟨right06Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right07Parents_0 : audit (Coverage.parentPorts right07Cache.portBook right06Reduced) 0 32 = true := by decide +kernel

private theorem right07Parents : ∀ j < right06Reduced.size, (Coverage.parentPorts right07Cache.portBook right06Reduced) j = true :=
  fun j hj => audit_at right07Parents_0 (Nat.zero_le j) hj

theorem right07PortCoverage : Coverage.PortsCovered right07Cache.portBook right06Reduced :=
  ⟨right07Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right08Parents_0 : audit (Coverage.parentPorts right08Cache.portBook right07Reduced) 0 38 = true := by decide +kernel

private theorem right08Parents : ∀ j < right07Reduced.size, (Coverage.parentPorts right08Cache.portBook right07Reduced) j = true :=
  fun j hj => audit_at right08Parents_0 (Nat.zero_le j) hj

theorem right08PortCoverage : Coverage.PortsCovered right08Cache.portBook right07Reduced :=
  ⟨right08Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
