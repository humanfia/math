-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Right28ParentsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Right28ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28ParentsPart0At0 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 0 256 = true := by decide +kernel

private theorem right28ParentsPart0At256 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 256 256 = true := by decide +kernel

private theorem right28ParentsPart0At512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 512 256 = true := by decide +kernel

private theorem right28ParentsPart0At768 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 768 256 = true := by decide +kernel

private theorem right28ParentsPart0At1024 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1024 256 = true := by decide +kernel

private theorem right28ParentsPart0At1280 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1280 256 = true := by decide +kernel

private theorem right28ParentsPart0At1536 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1536 256 = true := by decide +kernel

private theorem right28ParentsPart0At1792 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1792 256 = true := by decide +kernel

private theorem right28ParentsPart0At0Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 right28ParentsPart0At0 right28ParentsPart0At256

private theorem right28ParentsPart0At512Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 right28ParentsPart0At512 right28ParentsPart0At768

private theorem right28ParentsPart0At1024Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 right28ParentsPart0At1024 right28ParentsPart0At1280

private theorem right28ParentsPart0At1536Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 right28ParentsPart0At1536 right28ParentsPart0At1792

private theorem right28ParentsPart0At0Count1024 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 right28ParentsPart0At0Count512 right28ParentsPart0At512Count512

private theorem right28ParentsPart0At1024Count1024 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 right28ParentsPart0At1024Count512 right28ParentsPart0At1536Count512

theorem right28ParentsPart0 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right28ParentsPart0At0Count1024 right28ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Right28ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28ParentsPart1At2048 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2048 256 = true := by decide +kernel

private theorem right28ParentsPart1At2304 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2304 256 = true := by decide +kernel

private theorem right28ParentsPart1At2560 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2560 256 = true := by decide +kernel

private theorem right28ParentsPart1At2816 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2816 256 = true := by decide +kernel

private theorem right28ParentsPart1At3072 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 3072 256 = true := by decide +kernel

private theorem right28ParentsPart1At3328 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 3328 256 = true := by decide +kernel

private theorem right28ParentsPart1At3584 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 3584 9 = true := by decide +kernel

private theorem right28ParentsPart1At2048Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2048 512 = true :=
  @audit_join _ 2048 256 256 right28ParentsPart1At2048 right28ParentsPart1At2304

private theorem right28ParentsPart1At2560Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2560 512 = true :=
  @audit_join _ 2560 256 256 right28ParentsPart1At2560 right28ParentsPart1At2816

private theorem right28ParentsPart1At3072Count512 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 3072 512 = true :=
  @audit_join _ 3072 256 256 right28ParentsPart1At3072 right28ParentsPart1At3328

private theorem right28ParentsPart1At2048Count1024 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2048 1024 = true :=
  @audit_join _ 2048 512 512 right28ParentsPart1At2048Count512 right28ParentsPart1At2560Count512

private theorem right28ParentsPart1At3072Count521 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 3072 521 = true :=
  @audit_join _ 3072 512 9 right28ParentsPart1At3072Count512 right28ParentsPart1At3584

theorem right28ParentsPart1 : audit (Coverage.parentPorts right28Cache.portBook right27Reduced) 2048 1545 = true :=
  @audit_join _ 2048 1024 521 right28ParentsPart1At2048Count1024 right28ParentsPart1At3072Count521

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
