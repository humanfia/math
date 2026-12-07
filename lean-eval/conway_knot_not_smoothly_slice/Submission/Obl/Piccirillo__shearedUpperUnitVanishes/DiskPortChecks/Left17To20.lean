-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left17Parents_0 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 0 256 = true := by decide +kernel

private theorem left17Parents_256 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 256 256 = true := by decide +kernel

private theorem left17Parents_512 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 512 256 = true := by decide +kernel

private theorem left17Parents_768 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 768 256 = true := by decide +kernel

private theorem left17Parents_1024 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 1024 28 = true := by decide +kernel

private theorem left17Parents_0_512 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left17Parents_0 left17Parents_256

private theorem left17Parents_512_512 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left17Parents_512 left17Parents_768

private theorem left17Parents_0_1024 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left17Parents_0_512 left17Parents_512_512

private theorem left17Parents_0_1052 : audit (Coverage.parentPorts left17Cache.portBook left16Reduced) 0 1052 = true :=
  @audit_join _ 0 1024 28 left17Parents_0_1024 left17Parents_1024

private theorem left17Parents : ∀ j < left16Reduced.size, (Coverage.parentPorts left17Cache.portBook left16Reduced) j = true :=
  fun j hj => audit_at left17Parents_0_1052 (Nat.zero_le j) hj

theorem left17PortCoverage : Coverage.PortsCovered left17Cache.portBook left16Reduced :=
  ⟨left17Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left18Parents_0 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 0 256 = true := by decide +kernel

private theorem left18Parents_256 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 256 256 = true := by decide +kernel

private theorem left18Parents_512 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 512 256 = true := by decide +kernel

private theorem left18Parents_768 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 768 244 = true := by decide +kernel

private theorem left18Parents_0_512 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left18Parents_0 left18Parents_256

private theorem left18Parents_512_500 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 512 500 = true :=
  @audit_join _ 512 256 244 left18Parents_512 left18Parents_768

private theorem left18Parents_0_1012 : audit (Coverage.parentPorts left18Cache.portBook left17Reduced) 0 1012 = true :=
  @audit_join _ 0 512 500 left18Parents_0_512 left18Parents_512_500

private theorem left18Parents : ∀ j < left17Reduced.size, (Coverage.parentPorts left18Cache.portBook left17Reduced) j = true :=
  fun j hj => audit_at left18Parents_0_1012 (Nat.zero_le j) hj

theorem left18PortCoverage : Coverage.PortsCovered left18Cache.portBook left17Reduced :=
  ⟨left18Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left19Parents_0 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 0 256 = true := by decide +kernel

private theorem left19Parents_256 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 256 256 = true := by decide +kernel

private theorem left19Parents_512 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 512 256 = true := by decide +kernel

private theorem left19Parents_768 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 768 256 = true := by decide +kernel

private theorem left19Parents_1024 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 1024 82 = true := by decide +kernel

private theorem left19Parents_0_512 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left19Parents_0 left19Parents_256

private theorem left19Parents_512_512 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left19Parents_512 left19Parents_768

private theorem left19Parents_0_1024 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left19Parents_0_512 left19Parents_512_512

private theorem left19Parents_0_1106 : audit (Coverage.parentPorts left19Cache.portBook left18Reduced) 0 1106 = true :=
  @audit_join _ 0 1024 82 left19Parents_0_1024 left19Parents_1024

private theorem left19Parents : ∀ j < left18Reduced.size, (Coverage.parentPorts left19Cache.portBook left18Reduced) j = true :=
  fun j hj => audit_at left19Parents_0_1106 (Nat.zero_le j) hj

theorem left19PortCoverage : Coverage.PortsCovered left19Cache.portBook left18Reduced :=
  ⟨left19Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left20Parents_0 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 0 256 = true := by decide +kernel

private theorem left20Parents_256 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 256 256 = true := by decide +kernel

private theorem left20Parents_512 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 512 256 = true := by decide +kernel

private theorem left20Parents_768 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 768 256 = true := by decide +kernel

private theorem left20Parents_1024 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 1024 256 = true := by decide +kernel

private theorem left20Parents_1280 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 1280 32 = true := by decide +kernel

private theorem left20Parents_0_512 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left20Parents_0 left20Parents_256

private theorem left20Parents_512_512 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left20Parents_512 left20Parents_768

private theorem left20Parents_1024_288 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 1024 288 = true :=
  @audit_join _ 1024 256 32 left20Parents_1024 left20Parents_1280

private theorem left20Parents_0_1024 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left20Parents_0_512 left20Parents_512_512

private theorem left20Parents_0_1312 : audit (Coverage.parentPorts left20Cache.portBook left19Reduced) 0 1312 = true :=
  @audit_join _ 0 1024 288 left20Parents_0_1024 left20Parents_1024_288

private theorem left20Parents : ∀ j < left19Reduced.size, (Coverage.parentPorts left20Cache.portBook left19Reduced) j = true :=
  fun j hj => audit_at left20Parents_0_1312 (Nat.zero_le j) hj

theorem left20PortCoverage : Coverage.PortsCovered left20Cache.portBook left19Reduced :=
  ⟨left20Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
