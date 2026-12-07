-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left01Parents_0 : audit (Coverage.parentPorts left01Cache.portBook emptyDisk) 0 1 = true := by decide +kernel

private theorem left01Parents : ∀ j < emptyDisk.size, (Coverage.parentPorts left01Cache.portBook emptyDisk) j = true :=
  fun j hj => audit_at left01Parents_0 (Nat.zero_le j) hj

theorem left01PortCoverage : Coverage.PortsCovered left01Cache.portBook emptyDisk :=
  ⟨left01Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left02Parents_0 : audit (Coverage.parentPorts left02Cache.portBook left01Reduced) 0 2 = true := by decide +kernel

private theorem left02Parents : ∀ j < left01Reduced.size, (Coverage.parentPorts left02Cache.portBook left01Reduced) j = true :=
  fun j hj => audit_at left02Parents_0 (Nat.zero_le j) hj

theorem left02PortCoverage : Coverage.PortsCovered left02Cache.portBook left01Reduced :=
  ⟨left02Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left03Parents_0 : audit (Coverage.parentPorts left03Cache.portBook left02Reduced) 0 5 = true := by decide +kernel

private theorem left03Parents : ∀ j < left02Reduced.size, (Coverage.parentPorts left03Cache.portBook left02Reduced) j = true :=
  fun j hj => audit_at left03Parents_0 (Nat.zero_le j) hj

theorem left03PortCoverage : Coverage.PortsCovered left03Cache.portBook left02Reduced :=
  ⟨left03Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left04Parents_0 : audit (Coverage.parentPorts left04Cache.portBook left03Reduced) 0 6 = true := by decide +kernel

private theorem left04Parents : ∀ j < left03Reduced.size, (Coverage.parentPorts left04Cache.portBook left03Reduced) j = true :=
  fun j hj => audit_at left04Parents_0 (Nat.zero_le j) hj

theorem left04PortCoverage : Coverage.PortsCovered left04Cache.portBook left03Reduced :=
  ⟨left04Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
