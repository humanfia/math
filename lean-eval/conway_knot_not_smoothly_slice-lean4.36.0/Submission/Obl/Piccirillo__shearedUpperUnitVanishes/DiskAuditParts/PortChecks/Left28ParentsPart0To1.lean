-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Left28ParentsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left28ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28ParentsPart0At0 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 0 256 = true := by decide +kernel

private theorem left28ParentsPart0At256 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 256 256 = true := by decide +kernel

private theorem left28ParentsPart0At512 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 512 256 = true := by decide +kernel

private theorem left28ParentsPart0At768 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 768 256 = true := by decide +kernel

private theorem left28ParentsPart0At1024 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1024 256 = true := by decide +kernel

private theorem left28ParentsPart0At1280 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1280 256 = true := by decide +kernel

private theorem left28ParentsPart0At1536 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1536 256 = true := by decide +kernel

private theorem left28ParentsPart0At1792 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1792 256 = true := by decide +kernel

private theorem left28ParentsPart0At0Count512 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left28ParentsPart0At0 left28ParentsPart0At256

private theorem left28ParentsPart0At512Count512 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left28ParentsPart0At512 left28ParentsPart0At768

private theorem left28ParentsPart0At1024Count512 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left28ParentsPart0At1024 left28ParentsPart0At1280

private theorem left28ParentsPart0At1536Count512 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 left28ParentsPart0At1536 left28ParentsPart0At1792

private theorem left28ParentsPart0At0Count1024 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left28ParentsPart0At0Count512 left28ParentsPart0At512Count512

private theorem left28ParentsPart0At1024Count1024 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left28ParentsPart0At1024Count512 left28ParentsPart0At1536Count512

theorem left28ParentsPart0 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left28ParentsPart0At0Count1024 left28ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left28ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28ParentsPart1At2048 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2048 256 = true := by decide +kernel

private theorem left28ParentsPart1At2304 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2304 256 = true := by decide +kernel

private theorem left28ParentsPart1At2560 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2560 256 = true := by decide +kernel

private theorem left28ParentsPart1At2816 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2816 240 = true := by decide +kernel

private theorem left28ParentsPart1At2048Count512 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2048 512 = true :=
  @audit_join _ 2048 256 256 left28ParentsPart1At2048 left28ParentsPart1At2304

private theorem left28ParentsPart1At2560Count496 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2560 496 = true :=
  @audit_join _ 2560 256 240 left28ParentsPart1At2560 left28ParentsPart1At2816

theorem left28ParentsPart1 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 2048 1008 = true :=
  @audit_join _ 2048 512 496 left28ParentsPart1At2048Count512 left28ParentsPart1At2560Count496

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
