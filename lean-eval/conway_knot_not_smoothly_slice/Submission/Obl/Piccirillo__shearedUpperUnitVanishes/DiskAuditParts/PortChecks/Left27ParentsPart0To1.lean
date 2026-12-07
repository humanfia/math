-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Left27ParentsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left27ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left27ParentsPart0At0 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 0 256 = true := by decide +kernel

private theorem left27ParentsPart0At256 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 256 256 = true := by decide +kernel

private theorem left27ParentsPart0At512 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 512 256 = true := by decide +kernel

private theorem left27ParentsPart0At768 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 768 256 = true := by decide +kernel

private theorem left27ParentsPart0At1024 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1024 256 = true := by decide +kernel

private theorem left27ParentsPart0At1280 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1280 256 = true := by decide +kernel

private theorem left27ParentsPart0At1536 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1536 256 = true := by decide +kernel

private theorem left27ParentsPart0At1792 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1792 256 = true := by decide +kernel

private theorem left27ParentsPart0At0Count512 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left27ParentsPart0At0 left27ParentsPart0At256

private theorem left27ParentsPart0At512Count512 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left27ParentsPart0At512 left27ParentsPart0At768

private theorem left27ParentsPart0At1024Count512 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left27ParentsPart0At1024 left27ParentsPart0At1280

private theorem left27ParentsPart0At1536Count512 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 left27ParentsPart0At1536 left27ParentsPart0At1792

private theorem left27ParentsPart0At0Count1024 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left27ParentsPart0At0Count512 left27ParentsPart0At512Count512

private theorem left27ParentsPart0At1024Count1024 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left27ParentsPart0At1024Count512 left27ParentsPart0At1536Count512

theorem left27ParentsPart0 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left27ParentsPart0At0Count1024 left27ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left27ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left27ParentsPart1At2048 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 2048 256 = true := by decide +kernel

private theorem left27ParentsPart1At2304 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 2304 194 = true := by decide +kernel

theorem left27ParentsPart1 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 2048 450 = true :=
  @audit_join _ 2048 256 194 left27ParentsPart1At2048 left27ParentsPart1At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
