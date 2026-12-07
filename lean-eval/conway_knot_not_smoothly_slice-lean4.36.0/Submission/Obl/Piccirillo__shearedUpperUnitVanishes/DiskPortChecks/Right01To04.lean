-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right01Parents_0 : audit (Coverage.parentPorts right01Cache.portBook emptyDisk) 0 1 = true := by decide +kernel

private theorem right01Parents : ∀ j < emptyDisk.size, (Coverage.parentPorts right01Cache.portBook emptyDisk) j = true :=
  fun j hj => audit_at right01Parents_0 (Nat.zero_le j) hj

theorem right01PortCoverage : Coverage.PortsCovered right01Cache.portBook emptyDisk :=
  ⟨right01Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right02Parents_0 : audit (Coverage.parentPorts right02Cache.portBook right01Reduced) 0 2 = true := by decide +kernel

private theorem right02Parents : ∀ j < right01Reduced.size, (Coverage.parentPorts right02Cache.portBook right01Reduced) j = true :=
  fun j hj => audit_at right02Parents_0 (Nat.zero_le j) hj

theorem right02PortCoverage : Coverage.PortsCovered right02Cache.portBook right01Reduced :=
  ⟨right02Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right03Parents_0 : audit (Coverage.parentPorts right03Cache.portBook right02Reduced) 0 4 = true := by decide +kernel

private theorem right03Parents : ∀ j < right02Reduced.size, (Coverage.parentPorts right03Cache.portBook right02Reduced) j = true :=
  fun j hj => audit_at right03Parents_0 (Nat.zero_le j) hj

theorem right03PortCoverage : Coverage.PortsCovered right03Cache.portBook right02Reduced :=
  ⟨right03Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right04Parents_0 : audit (Coverage.parentPorts right04Cache.portBook right03Reduced) 0 9 = true := by decide +kernel

private theorem right04Parents : ∀ j < right03Reduced.size, (Coverage.parentPorts right04Cache.portBook right03Reduced) j = true :=
  fun j hj => audit_at right04Parents_0 (Nat.zero_le j) hj

theorem right04PortCoverage : Coverage.PortsCovered right04Cache.portBook right03Reduced :=
  ⟨right04Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
