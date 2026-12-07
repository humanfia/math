-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Left31ParentsPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left31ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ParentsPart0At0 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 0 256 = true := by decide +kernel

private theorem left31ParentsPart0At256 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 256 256 = true := by decide +kernel

private theorem left31ParentsPart0At512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 512 256 = true := by decide +kernel

private theorem left31ParentsPart0At768 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 768 256 = true := by decide +kernel

private theorem left31ParentsPart0At1024 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1024 256 = true := by decide +kernel

private theorem left31ParentsPart0At1280 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1280 256 = true := by decide +kernel

private theorem left31ParentsPart0At1536 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1536 256 = true := by decide +kernel

private theorem left31ParentsPart0At1792 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1792 256 = true := by decide +kernel

private theorem left31ParentsPart0At0Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left31ParentsPart0At0 left31ParentsPart0At256

private theorem left31ParentsPart0At512Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left31ParentsPart0At512 left31ParentsPart0At768

private theorem left31ParentsPart0At1024Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left31ParentsPart0At1024 left31ParentsPart0At1280

private theorem left31ParentsPart0At1536Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 left31ParentsPart0At1536 left31ParentsPart0At1792

private theorem left31ParentsPart0At0Count1024 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left31ParentsPart0At0Count512 left31ParentsPart0At512Count512

private theorem left31ParentsPart0At1024Count1024 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left31ParentsPart0At1024Count512 left31ParentsPart0At1536Count512

theorem left31ParentsPart0 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left31ParentsPart0At0Count1024 left31ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left31ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ParentsPart1At2048 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2048 256 = true := by decide +kernel

private theorem left31ParentsPart1At2304 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2304 256 = true := by decide +kernel

private theorem left31ParentsPart1At2560 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2560 256 = true := by decide +kernel

private theorem left31ParentsPart1At2816 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2816 256 = true := by decide +kernel

private theorem left31ParentsPart1At3072 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3072 256 = true := by decide +kernel

private theorem left31ParentsPart1At3328 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3328 256 = true := by decide +kernel

private theorem left31ParentsPart1At3584 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3584 256 = true := by decide +kernel

private theorem left31ParentsPart1At3840 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3840 256 = true := by decide +kernel

private theorem left31ParentsPart1At2048Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2048 512 = true :=
  @audit_join _ 2048 256 256 left31ParentsPart1At2048 left31ParentsPart1At2304

private theorem left31ParentsPart1At2560Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2560 512 = true :=
  @audit_join _ 2560 256 256 left31ParentsPart1At2560 left31ParentsPart1At2816

private theorem left31ParentsPart1At3072Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3072 512 = true :=
  @audit_join _ 3072 256 256 left31ParentsPart1At3072 left31ParentsPart1At3328

private theorem left31ParentsPart1At3584Count512 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3584 512 = true :=
  @audit_join _ 3584 256 256 left31ParentsPart1At3584 left31ParentsPart1At3840

private theorem left31ParentsPart1At2048Count1024 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2048 1024 = true :=
  @audit_join _ 2048 512 512 left31ParentsPart1At2048Count512 left31ParentsPart1At2560Count512

private theorem left31ParentsPart1At3072Count1024 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 3072 1024 = true :=
  @audit_join _ 3072 512 512 left31ParentsPart1At3072Count512 left31ParentsPart1At3584Count512

theorem left31ParentsPart1 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left31ParentsPart1At2048Count1024 left31ParentsPart1At3072Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left31ParentsPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ParentsPart2At4096 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 4096 256 = true := by decide +kernel

private theorem left31ParentsPart2At4352 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 4352 44 = true := by decide +kernel

theorem left31ParentsPart2 : audit (Coverage.parentPorts left31Cache.portBook left30Reduced) 4096 300 = true :=
  @audit_join _ 4096 256 44 left31ParentsPart2At4096 left31ParentsPart2At4352

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
