-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Left26ParentsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left26ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26ParentsPart0At0 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 0 256 = true := by decide +kernel

private theorem left26ParentsPart0At256 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 256 256 = true := by decide +kernel

private theorem left26ParentsPart0At512 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 512 256 = true := by decide +kernel

private theorem left26ParentsPart0At768 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 768 256 = true := by decide +kernel

private theorem left26ParentsPart0At1024 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1024 256 = true := by decide +kernel

private theorem left26ParentsPart0At1280 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1280 256 = true := by decide +kernel

private theorem left26ParentsPart0At1536 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1536 256 = true := by decide +kernel

private theorem left26ParentsPart0At1792 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1792 256 = true := by decide +kernel

private theorem left26ParentsPart0At0Count512 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left26ParentsPart0At0 left26ParentsPart0At256

private theorem left26ParentsPart0At512Count512 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left26ParentsPart0At512 left26ParentsPart0At768

private theorem left26ParentsPart0At1024Count512 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left26ParentsPart0At1024 left26ParentsPart0At1280

private theorem left26ParentsPart0At1536Count512 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 left26ParentsPart0At1536 left26ParentsPart0At1792

private theorem left26ParentsPart0At0Count1024 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left26ParentsPart0At0Count512 left26ParentsPart0At512Count512

private theorem left26ParentsPart0At1024Count1024 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left26ParentsPart0At1024Count512 left26ParentsPart0At1536Count512

theorem left26ParentsPart0 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left26ParentsPart0At0Count1024 left26ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left26ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26ParentsPart1At2048 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 2048 256 = true := by decide +kernel

private theorem left26ParentsPart1At2304 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 2304 256 = true := by decide +kernel

private theorem left26ParentsPart1At2560 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 2560 48 = true := by decide +kernel

private theorem left26ParentsPart1At2048Count512 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 2048 512 = true :=
  @audit_join _ 2048 256 256 left26ParentsPart1At2048 left26ParentsPart1At2304

theorem left26ParentsPart1 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 2048 560 = true :=
  @audit_join _ 2048 512 48 left26ParentsPart1At2048Count512 left26ParentsPart1At2560

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
