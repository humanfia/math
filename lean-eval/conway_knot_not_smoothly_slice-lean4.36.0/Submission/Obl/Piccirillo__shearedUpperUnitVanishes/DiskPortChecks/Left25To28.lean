-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left25ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left26ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left27ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.PortChecks.Left28ParentsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left25Parents_0_2254 : audit (Coverage.parentPorts left25Cache.portBook left24Reduced) 0 2254 = true :=
  @audit_join _ 0 2048 206 Parts.left25ParentsPart0 Parts.left25ParentsPart1

private theorem left25Parents : ∀ j < left24Reduced.size, (Coverage.parentPorts left25Cache.portBook left24Reduced) j = true :=
  fun j hj => audit_at left25Parents_0_2254 (Nat.zero_le j) hj

theorem left25PortCoverage : Coverage.PortsCovered left25Cache.portBook left24Reduced :=
  ⟨left25Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left26Parents_0_2608 : audit (Coverage.parentPorts left26Cache.portBook left25Reduced) 0 2608 = true :=
  @audit_join _ 0 2048 560 Parts.left26ParentsPart0 Parts.left26ParentsPart1

private theorem left26Parents : ∀ j < left25Reduced.size, (Coverage.parentPorts left26Cache.portBook left25Reduced) j = true :=
  fun j hj => audit_at left26Parents_0_2608 (Nat.zero_le j) hj

theorem left26PortCoverage : Coverage.PortsCovered left26Cache.portBook left25Reduced :=
  ⟨left26Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left27Parents_0_2498 : audit (Coverage.parentPorts left27Cache.portBook left26Reduced) 0 2498 = true :=
  @audit_join _ 0 2048 450 Parts.left27ParentsPart0 Parts.left27ParentsPart1

private theorem left27Parents : ∀ j < left26Reduced.size, (Coverage.parentPorts left27Cache.portBook left26Reduced) j = true :=
  fun j hj => audit_at left27Parents_0_2498 (Nat.zero_le j) hj

theorem left27PortCoverage : Coverage.PortsCovered left27Cache.portBook left26Reduced :=
  ⟨left27Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskPortChecks/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left28Parents_0_3056 : audit (Coverage.parentPorts left28Cache.portBook left27Reduced) 0 3056 = true :=
  @audit_join _ 0 2048 1008 Parts.left28ParentsPart0 Parts.left28ParentsPart1

private theorem left28Parents : ∀ j < left27Reduced.size, (Coverage.parentPorts left28Cache.portBook left27Reduced) j = true :=
  fun j hj => audit_at left28Parents_0_3056 (Nat.zero_le j) hj

theorem left28PortCoverage : Coverage.PortsCovered left28Cache.portBook left27Reduced :=
  ⟨left28Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
