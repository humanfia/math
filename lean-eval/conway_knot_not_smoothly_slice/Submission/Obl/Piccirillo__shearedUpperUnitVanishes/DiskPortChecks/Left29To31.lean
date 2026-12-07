-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left29ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left30ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left31ParentsPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left29Parents_0_3184 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 0 3184 = true :=
  @audit_join _ 0 2048 1136 Parts.left29ParentsPart0 Parts.left29ParentsPart1

private theorem left29Parents : ∀ j < left28Reduced.size, (Coverage.parentPorts left29Cache.portBook left28Reduced) j = true :=
  fun j hj => audit_at left29Parents_0_3184 (Nat.zero_le j) hj

theorem left29PortCoverage : Coverage.PortsCovered left29Cache.portBook left28Reduced :=
  ⟨left29Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left30Parents_0_3078 : audit (Coverage.parentPorts left30Cache.portBook left29Reduced) 0 3078 = true :=
  @audit_join _ 0 2048 1030 Parts.left30ParentsPart0 Parts.left30ParentsPart1

private theorem left30Parents : ∀ j < left29Reduced.size, (Coverage.parentPorts left30Cache.portBook left29Reduced) j = true :=
  fun j hj => audit_at left30Parents_0_3078 (Nat.zero_le j) hj

theorem left30PortCoverage : Coverage.PortsCovered left30Cache.portBook left29Reduced :=
  ⟨left30Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left31ParentsChunkAt0Count4096 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left31ParentsPart0 Parts.left31ParentsPart1

private theorem left31Parents_0_4396 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 0 4396 = true :=
  @audit_join _ 0 4096 300 left31ParentsChunkAt0Count4096 Parts.left31ParentsPart2

private theorem left31Parents : ∀ j < left30Reduced.size, (Coverage.parentPorts left31Cache.portBook left30Reduced) j = true :=
  fun j hj => audit_at left31Parents_0_4396 (Nat.zero_le j) hj

theorem left31PortCoverage : Coverage.PortsCovered left31Cache.portBook left30Reduced :=
  ⟨left31Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
