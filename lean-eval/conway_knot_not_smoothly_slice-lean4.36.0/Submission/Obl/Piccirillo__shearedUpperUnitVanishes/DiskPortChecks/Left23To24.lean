-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left23To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left23ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left24ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left23Parents_0_2174 : audit (Coverage.parentPorts left23Cache.portBook left22Reduced) 0 2174 = true :=
  @audit_join _ 0 2048 126 Parts.left23ParentsPart0 Parts.left23ParentsPart1

private theorem left23Parents : ∀ j < left22Reduced.size, (Coverage.parentPorts left23Cache.portBook left22Reduced) j = true :=
  fun j hj => audit_at left23Parents_0_2174 (Nat.zero_le j) hj

theorem left23PortCoverage : Coverage.PortsCovered left23Cache.portBook left22Reduced :=
  ⟨left23Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left24Parents_0_2126 : audit (Coverage.parentPorts left24Cache.portBook left23Reduced) 0 2126 = true :=
  @audit_join _ 0 2048 78 Parts.left24ParentsPart0 Parts.left24ParentsPart1

private theorem left24Parents : ∀ j < left23Reduced.size, (Coverage.parentPorts left24Cache.portBook left23Reduced) j = true :=
  fun j hj => audit_at left24Parents_0_2126 (Nat.zero_le j) hj

theorem left24PortCoverage : Coverage.PortsCovered left24Cache.portBook left23Reduced :=
  ⟨left24Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
