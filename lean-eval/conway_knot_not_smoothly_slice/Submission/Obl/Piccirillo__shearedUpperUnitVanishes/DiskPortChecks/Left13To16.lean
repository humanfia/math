-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left13Parents_0 : audit (Coverage.parentPorts left13Cache.portBook left12Reduced) 0 224 = true := by decide +kernel

private theorem left13Parents : ∀ j < left12Reduced.size, (Coverage.parentPorts left13Cache.portBook left12Reduced) j = true :=
  fun j hj => audit_at left13Parents_0 (Nat.zero_le j) hj

theorem left13PortCoverage : Coverage.PortsCovered left13Cache.portBook left12Reduced :=
  ⟨left13Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left14Parents_0 : audit (Coverage.parentPorts left14Cache.portBook left13Reduced) 0 256 = true := by decide +kernel

private theorem left14Parents_256 : audit (Coverage.parentPorts left14Cache.portBook left13Reduced) 256 226 = true := by decide +kernel

private theorem left14Parents_0_482 : audit (Coverage.parentPorts left14Cache.portBook left13Reduced) 0 482 = true :=
  @audit_join _ 0 256 226 left14Parents_0 left14Parents_256

private theorem left14Parents : ∀ j < left13Reduced.size, (Coverage.parentPorts left14Cache.portBook left13Reduced) j = true :=
  fun j hj => audit_at left14Parents_0_482 (Nat.zero_le j) hj

theorem left14PortCoverage : Coverage.PortsCovered left14Cache.portBook left13Reduced :=
  ⟨left14Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left15Parents_0 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 0 256 = true := by decide +kernel

private theorem left15Parents_256 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 256 256 = true := by decide +kernel

private theorem left15Parents_512 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 512 256 = true := by decide +kernel

private theorem left15Parents_768 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 768 36 = true := by decide +kernel

private theorem left15Parents_0_512 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left15Parents_0 left15Parents_256

private theorem left15Parents_512_292 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 512 292 = true :=
  @audit_join _ 512 256 36 left15Parents_512 left15Parents_768

private theorem left15Parents_0_804 : audit (Coverage.parentPorts left15Cache.portBook left14Reduced) 0 804 = true :=
  @audit_join _ 0 512 292 left15Parents_0_512 left15Parents_512_292

private theorem left15Parents : ∀ j < left14Reduced.size, (Coverage.parentPorts left15Cache.portBook left14Reduced) j = true :=
  fun j hj => audit_at left15Parents_0_804 (Nat.zero_le j) hj

theorem left15PortCoverage : Coverage.PortsCovered left15Cache.portBook left14Reduced :=
  ⟨left15Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left16Parents_0 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 0 256 = true := by decide +kernel

private theorem left16Parents_256 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 256 256 = true := by decide +kernel

private theorem left16Parents_512 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 512 256 = true := by decide +kernel

private theorem left16Parents_768 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 768 32 = true := by decide +kernel

private theorem left16Parents_0_512 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left16Parents_0 left16Parents_256

private theorem left16Parents_512_288 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 512 288 = true :=
  @audit_join _ 512 256 32 left16Parents_512 left16Parents_768

private theorem left16Parents_0_800 : audit (Coverage.parentPorts left16Cache.portBook left15Reduced) 0 800 = true :=
  @audit_join _ 0 512 288 left16Parents_0_512 left16Parents_512_288

private theorem left16Parents : ∀ j < left15Reduced.size, (Coverage.parentPorts left16Cache.portBook left15Reduced) j = true :=
  fun j hj => audit_at left16Parents_0_800 (Nat.zero_le j) hj

theorem left16PortCoverage : Coverage.PortsCovered left16Cache.portBook left15Reduced :=
  ⟨left16Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
