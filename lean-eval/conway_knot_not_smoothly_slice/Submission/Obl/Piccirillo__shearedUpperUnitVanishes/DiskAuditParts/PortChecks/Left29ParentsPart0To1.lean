-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/PortChecks/Left29ParentsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left29ParentsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left29ParentsPart0At0 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 0 256 = true := by decide +kernel

private theorem left29ParentsPart0At256 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 256 256 = true := by decide +kernel

private theorem left29ParentsPart0At512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 512 256 = true := by decide +kernel

private theorem left29ParentsPart0At768 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 768 256 = true := by decide +kernel

private theorem left29ParentsPart0At1024 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1024 256 = true := by decide +kernel

private theorem left29ParentsPart0At1280 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1280 256 = true := by decide +kernel

private theorem left29ParentsPart0At1536 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1536 256 = true := by decide +kernel

private theorem left29ParentsPart0At1792 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1792 256 = true := by decide +kernel

private theorem left29ParentsPart0At0Count512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left29ParentsPart0At0 left29ParentsPart0At256

private theorem left29ParentsPart0At512Count512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left29ParentsPart0At512 left29ParentsPart0At768

private theorem left29ParentsPart0At1024Count512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left29ParentsPart0At1024 left29ParentsPart0At1280

private theorem left29ParentsPart0At1536Count512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1536 512 = true :=
  @audit_join _ 1536 256 256 left29ParentsPart0At1536 left29ParentsPart0At1792

private theorem left29ParentsPart0At0Count1024 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left29ParentsPart0At0Count512 left29ParentsPart0At512Count512

private theorem left29ParentsPart0At1024Count1024 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left29ParentsPart0At1024Count512 left29ParentsPart0At1536Count512

theorem left29ParentsPart0 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left29ParentsPart0At0Count1024 left29ParentsPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/PortChecks/Left29ParentsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left29ParentsPart1At2048 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2048 256 = true := by decide +kernel

private theorem left29ParentsPart1At2304 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2304 256 = true := by decide +kernel

private theorem left29ParentsPart1At2560 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2560 256 = true := by decide +kernel

private theorem left29ParentsPart1At2816 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2816 256 = true := by decide +kernel

private theorem left29ParentsPart1At3072 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 3072 112 = true := by decide +kernel

private theorem left29ParentsPart1At2048Count512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2048 512 = true :=
  @audit_join _ 2048 256 256 left29ParentsPart1At2048 left29ParentsPart1At2304

private theorem left29ParentsPart1At2560Count512 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2560 512 = true :=
  @audit_join _ 2560 256 256 left29ParentsPart1At2560 left29ParentsPart1At2816

private theorem left29ParentsPart1At2048Count1024 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2048 1024 = true :=
  @audit_join _ 2048 512 512 left29ParentsPart1At2048Count512 left29ParentsPart1At2560Count512

theorem left29ParentsPart1 : audit (Coverage.parentPorts left29Cache.portBook left28Reduced) 2048 1136 = true :=
  @audit_join _ 2048 1024 112 left29ParentsPart1At2048Count1024 left29ParentsPart1At3072

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
