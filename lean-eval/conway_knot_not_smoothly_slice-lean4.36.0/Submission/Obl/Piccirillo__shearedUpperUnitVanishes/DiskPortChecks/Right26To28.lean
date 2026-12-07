-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right26To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Right26ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Right27ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Right28ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Right26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right26Parents_0_2100 : audit (Coverage.parentPorts right26Cache.portBook right25Reduced) 0 2100 = true :=
  @audit_join _ 0 2048 52 Parts.right26ParentsPart0 Parts.right26ParentsPart1

private theorem right26Parents : ∀ j < right25Reduced.size, (Coverage.parentPorts right26Cache.portBook right25Reduced) j = true :=
  fun j hj => audit_at right26Parents_0_2100 (Nat.zero_le j) hj

theorem right26PortCoverage : Coverage.PortsCovered right26Cache.portBook right25Reduced :=
  ⟨right26Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right27Parents_0_2598 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 0 2598 = true :=
  @audit_join _ 0 2048 550 Parts.right27ParentsPart0 Parts.right27ParentsPart1

private theorem right27Parents : ∀ j < right26Reduced.size, (Coverage.parentPorts right27Cache.portBook right26Reduced) j = true :=
  fun j hj => audit_at right27Parents_0_2598 (Nat.zero_le j) hj

theorem right27PortCoverage : Coverage.PortsCovered right27Cache.portBook right26Reduced :=
  ⟨right27Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right28Parents_0_3593 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 0 3593 = true :=
  @audit_join _ 0 2048 1545 Parts.right28ParentsPart0 Parts.right28ParentsPart1

private theorem right28Parents : ∀ j < right27Reduced.size, (Coverage.parentPorts right28Cache.portBook right27Reduced) j = true :=
  fun j hj => audit_at right28Parents_0_3593 (Nat.zero_le j) hj

theorem right28PortCoverage : Coverage.PortsCovered right28Cache.portBook right27Reduced :=
  ⟨right28Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
