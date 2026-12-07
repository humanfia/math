-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left05Parents_0 : audit (Coverage.parentPorts left05Cache.portBook left04Reduced) 0 14 = true := by decide +kernel

private theorem left05Parents : ∀ j < left04Reduced.size, (Coverage.parentPorts left05Cache.portBook left04Reduced) j = true :=
  fun j hj => audit_at left05Parents_0 (Nat.zero_le j) hj

theorem left05PortCoverage : Coverage.PortsCovered left05Cache.portBook left04Reduced :=
  ⟨left05Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left06Parents_0 : audit (Coverage.parentPorts left06Cache.portBook left05Reduced) 0 18 = true := by decide +kernel

private theorem left06Parents : ∀ j < left05Reduced.size, (Coverage.parentPorts left06Cache.portBook left05Reduced) j = true :=
  fun j hj => audit_at left06Parents_0 (Nat.zero_le j) hj

theorem left06PortCoverage : Coverage.PortsCovered left06Cache.portBook left05Reduced :=
  ⟨left06Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left07Parents_0 : audit (Coverage.parentPorts left07Cache.portBook left06Reduced) 0 20 = true := by decide +kernel

private theorem left07Parents : ∀ j < left06Reduced.size, (Coverage.parentPorts left07Cache.portBook left06Reduced) j = true :=
  fun j hj => audit_at left07Parents_0 (Nat.zero_le j) hj

theorem left07PortCoverage : Coverage.PortsCovered left07Cache.portBook left06Reduced :=
  ⟨left07Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left08Parents_0 : audit (Coverage.parentPorts left08Cache.portBook left07Reduced) 0 44 = true := by decide +kernel

private theorem left08Parents : ∀ j < left07Reduced.size, (Coverage.parentPorts left08Cache.portBook left07Reduced) j = true :=
  fun j hj => audit_at left08Parents_0 (Nat.zero_le j) hj

theorem left08PortCoverage : Coverage.PortsCovered left08Cache.portBook left07Reduced :=
  ⟨left08Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
