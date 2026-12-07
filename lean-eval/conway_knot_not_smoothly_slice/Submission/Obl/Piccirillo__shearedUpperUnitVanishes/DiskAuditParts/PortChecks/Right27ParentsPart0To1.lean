-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Right27ParentsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Right27ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27ParentsPart0At0 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 0 256 = true := by decide +kernel

private theorem right27ParentsPart0At256 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 256 256 = true := by decide +kernel

private theorem right27ParentsPart0At512 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 512 256 = true := by decide +kernel

private theorem right27ParentsPart0At768 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 768 256 = true := by decide +kernel

private theorem right27ParentsPart0At1024 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1024 256 = true := by decide +kernel

private theorem right27ParentsPart0At1280 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1280 256 = true := by decide +kernel

private theorem right27ParentsPart0At1536 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1536 256 = true := by decide +kernel

private theorem right27ParentsPart0At1792 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1792 256 = true := by decide +kernel

private theorem right27ParentsPart0At0Count512 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 right27ParentsPart0At0 right27ParentsPart0At256

private theorem right27ParentsPart0At512Count512 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 right27ParentsPart0At512 right27ParentsPart0At768

private theorem right27ParentsPart0At1024Count512 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 right27ParentsPart0At1024 right27ParentsPart0At1280

private theorem right27ParentsPart0At1536Count512 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 right27ParentsPart0At1536 right27ParentsPart0At1792

private theorem right27ParentsPart0At0Count1024 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 right27ParentsPart0At0Count512 right27ParentsPart0At512Count512

private theorem right27ParentsPart0At1024Count1024 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 right27ParentsPart0At1024Count512 right27ParentsPart0At1536Count512

theorem right27ParentsPart0 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right27ParentsPart0At0Count1024 right27ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Right27ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27ParentsPart1At2048 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 2048 256 = true := by decide +kernel

private theorem right27ParentsPart1At2304 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 2304 256 = true := by decide +kernel

private theorem right27ParentsPart1At2560 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 2560 38 = true := by decide +kernel

private theorem right27ParentsPart1At2048Count512 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 2048 512 = true :=
  @audit_join _ 2048 256 256 right27ParentsPart1At2048 right27ParentsPart1At2304

theorem right27ParentsPart1 : audit (Coverage.parentPorts right27Cache.portBook right26Reduced) 2048 550 = true :=
  @audit_join _ 2048 512 38 right27ParentsPart1At2048Count512 right27ParentsPart1At2560

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
