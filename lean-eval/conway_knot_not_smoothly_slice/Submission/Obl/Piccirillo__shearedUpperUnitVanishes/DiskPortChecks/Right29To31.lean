-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Right29ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Right30ParentsPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Right31ParentsPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right29Parents_0_4095 : audit (Coverage.parentPorts right29Cache.portBook right28Reduced) 0 4095 = true :=
  @audit_join _ 0 2048 2047 Parts.right29ParentsPart0 Parts.right29ParentsPart1

private theorem right29Parents : ∀ j < right28Reduced.size, (Coverage.parentPorts right29Cache.portBook right28Reduced) j = true :=
  fun j hj => audit_at right29Parents_0_4095 (Nat.zero_le j) hj

theorem right29PortCoverage : Coverage.PortsCovered right29Cache.portBook right28Reduced :=
  ⟨right29Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right30ParentsChunkAt0Count4096 : audit (Coverage.parentPorts right30Cache.portBook right29Reduced) 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.right30ParentsPart0 Parts.right30ParentsPart1

private theorem right30Parents_0_4133 : audit (Coverage.parentPorts right30Cache.portBook right29Reduced) 0 4133 = true :=
  @audit_join _ 0 4096 37 right30ParentsChunkAt0Count4096 Parts.right30ParentsPart2

private theorem right30Parents : ∀ j < right29Reduced.size, (Coverage.parentPorts right30Cache.portBook right29Reduced) j = true :=
  fun j hj => audit_at right30Parents_0_4133 (Nat.zero_le j) hj

theorem right30PortCoverage : Coverage.PortsCovered right30Cache.portBook right29Reduced :=
  ⟨right30Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Right31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right31ParentsChunkAt0Count4096 : audit (Coverage.parentPorts right31Cache.portBook right30Reduced) 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.right31ParentsPart0 Parts.right31ParentsPart1

private theorem right31Parents_0_5152 : audit (Coverage.parentPorts right31Cache.portBook right30Reduced) 0 5152 = true :=
  @audit_join _ 0 4096 1056 right31ParentsChunkAt0Count4096 Parts.right31ParentsPart2

private theorem right31Parents : ∀ j < right30Reduced.size, (Coverage.parentPorts right31Cache.portBook right30Reduced) j = true :=
  fun j hj => audit_at right31Parents_0_5152 (Nat.zero_le j) hj

theorem right31PortCoverage : Coverage.PortsCovered right31Cache.portBook right30Reduced :=
  ⟨right31Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
