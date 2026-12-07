-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right17Parents_0 : audit (Coverage.parentPorts right17Cache.portBook right16Reduced) 0 256 = true := by decide +kernel

private theorem right17Parents_256 : audit (Coverage.parentPorts right17Cache.portBook right16Reduced) 256 68 = true := by decide +kernel

private theorem right17Parents_0_324 : audit (Coverage.parentPorts right17Cache.portBook right16Reduced) 0 324 = true :=
  @audit_join _ 0 256 68 right17Parents_0 right17Parents_256

private theorem right17Parents : ∀ j < right16Reduced.size, (Coverage.parentPorts right17Cache.portBook right16Reduced) j = true :=
  fun j hj => audit_at right17Parents_0_324 (Nat.zero_le j) hj

theorem right17PortCoverage : Coverage.PortsCovered right17Cache.portBook right16Reduced :=
  ⟨right17Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right18Parents_0 : audit (Coverage.parentPorts right18Cache.portBook right17Reduced) 0 256 = true := by decide +kernel

private theorem right18Parents_256 : audit (Coverage.parentPorts right18Cache.portBook right17Reduced) 256 124 = true := by decide +kernel

private theorem right18Parents_0_380 : audit (Coverage.parentPorts right18Cache.portBook right17Reduced) 0 380 = true :=
  @audit_join _ 0 256 124 right18Parents_0 right18Parents_256

private theorem right18Parents : ∀ j < right17Reduced.size, (Coverage.parentPorts right18Cache.portBook right17Reduced) j = true :=
  fun j hj => audit_at right18Parents_0_380 (Nat.zero_le j) hj

theorem right18PortCoverage : Coverage.PortsCovered right18Cache.portBook right17Reduced :=
  ⟨right18Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right19Parents_0 : audit (Coverage.parentPorts right19Cache.portBook right18Reduced) 0 256 = true := by decide +kernel

private theorem right19Parents_256 : audit (Coverage.parentPorts right19Cache.portBook right18Reduced) 256 178 = true := by decide +kernel

private theorem right19Parents_0_434 : audit (Coverage.parentPorts right19Cache.portBook right18Reduced) 0 434 = true :=
  @audit_join _ 0 256 178 right19Parents_0 right19Parents_256

private theorem right19Parents : ∀ j < right18Reduced.size, (Coverage.parentPorts right19Cache.portBook right18Reduced) j = true :=
  fun j hj => audit_at right19Parents_0_434 (Nat.zero_le j) hj

theorem right19PortCoverage : Coverage.PortsCovered right19Cache.portBook right18Reduced :=
  ⟨right19Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right20Parents_0 : audit (Coverage.parentPorts right20Cache.portBook right19Reduced) 0 256 = true := by decide +kernel

private theorem right20Parents_256 : audit (Coverage.parentPorts right20Cache.portBook right19Reduced) 256 156 = true := by decide +kernel

private theorem right20Parents_0_412 : audit (Coverage.parentPorts right20Cache.portBook right19Reduced) 0 412 = true :=
  @audit_join _ 0 256 156 right20Parents_0 right20Parents_256

private theorem right20Parents : ∀ j < right19Reduced.size, (Coverage.parentPorts right20Cache.portBook right19Reduced) j = true :=
  fun j hj => audit_at right20Parents_0_412 (Nat.zero_le j) hj

theorem right20PortCoverage : Coverage.PortsCovered right20Cache.portBook right19Reduced :=
  ⟨right20Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
