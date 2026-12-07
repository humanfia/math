-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right25Parents_0 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 0 256 = true := by decide +kernel

private theorem right25Parents_256 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 256 256 = true := by decide +kernel

private theorem right25Parents_512 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 512 256 = true := by decide +kernel

private theorem right25Parents_768 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 768 256 = true := by decide +kernel

private theorem right25Parents_1024 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 1024 256 = true := by decide +kernel

private theorem right25Parents_1280 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 1280 206 = true := by decide +kernel

private theorem right25Parents_0_512 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 right25Parents_0 right25Parents_256

private theorem right25Parents_512_512 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 right25Parents_512 right25Parents_768

private theorem right25Parents_1024_462 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 1024 462 = true :=
  @audit_join _ 1024 256 206 right25Parents_1024 right25Parents_1280

private theorem right25Parents_0_1024 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 right25Parents_0_512 right25Parents_512_512

private theorem right25Parents_0_1486 : audit (Coverage.parentPorts right25Cache.portBook right24Reduced) 0 1486 = true :=
  @audit_join _ 0 1024 462 right25Parents_0_1024 right25Parents_1024_462

private theorem right25Parents : ∀ j < right24Reduced.size, (Coverage.parentPorts right25Cache.portBook right24Reduced) j = true :=
  fun j hj => audit_at right25Parents_0_1486 (Nat.zero_le j) hj

theorem right25PortCoverage : Coverage.PortsCovered right25Cache.portBook right24Reduced :=
  ⟨right25Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
