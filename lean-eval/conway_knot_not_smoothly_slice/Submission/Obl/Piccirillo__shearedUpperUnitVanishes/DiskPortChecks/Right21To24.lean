-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right21Parents_0 : audit (Coverage.parentPorts right21Cache.portBook right20Reduced) 0 256 = true := by decide +kernel

private theorem right21Parents_256 : audit (Coverage.parentPorts right21Cache.portBook right20Reduced) 256 96 = true := by decide +kernel

private theorem right21Parents_0_352 : audit (Coverage.parentPorts right21Cache.portBook right20Reduced) 0 352 = true :=
  @audit_join _ 0 256 96 right21Parents_0 right21Parents_256

private theorem right21Parents : ∀ j < right20Reduced.size, (Coverage.parentPorts right21Cache.portBook right20Reduced) j = true :=
  fun j hj => audit_at right21Parents_0_352 (Nat.zero_le j) hj

theorem right21PortCoverage : Coverage.PortsCovered right21Cache.portBook right20Reduced :=
  ⟨right21Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right22Parents_0 : audit (Coverage.parentPorts right22Cache.portBook right21Reduced) 0 256 = true := by decide +kernel

private theorem right22Parents_256 : audit (Coverage.parentPorts right22Cache.portBook right21Reduced) 256 256 = true := by decide +kernel

private theorem right22Parents_512 : audit (Coverage.parentPorts right22Cache.portBook right21Reduced) 512 254 = true := by decide +kernel

private theorem right22Parents_0_512 : audit (Coverage.parentPorts right22Cache.portBook right21Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 right22Parents_0 right22Parents_256

private theorem right22Parents_0_766 : audit (Coverage.parentPorts right22Cache.portBook right21Reduced) 0 766 = true :=
  @audit_join _ 0 512 254 right22Parents_0_512 right22Parents_512

private theorem right22Parents : ∀ j < right21Reduced.size, (Coverage.parentPorts right22Cache.portBook right21Reduced) j = true :=
  fun j hj => audit_at right22Parents_0_766 (Nat.zero_le j) hj

theorem right22PortCoverage : Coverage.PortsCovered right22Cache.portBook right21Reduced :=
  ⟨right22Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right23Parents_0 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 0 256 = true := by decide +kernel

private theorem right23Parents_256 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 256 256 = true := by decide +kernel

private theorem right23Parents_512 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 512 256 = true := by decide +kernel

private theorem right23Parents_768 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 768 256 = true := by decide +kernel

private theorem right23Parents_1024 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 1024 160 = true := by decide +kernel

private theorem right23Parents_0_512 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 right23Parents_0 right23Parents_256

private theorem right23Parents_512_512 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 right23Parents_512 right23Parents_768

private theorem right23Parents_0_1024 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 right23Parents_0_512 right23Parents_512_512

private theorem right23Parents_0_1184 : audit (Coverage.parentPorts right23Cache.portBook right22Reduced) 0 1184 = true :=
  @audit_join _ 0 1024 160 right23Parents_0_1024 right23Parents_1024

private theorem right23Parents : ∀ j < right22Reduced.size, (Coverage.parentPorts right23Cache.portBook right22Reduced) j = true :=
  fun j hj => audit_at right23Parents_0_1184 (Nat.zero_le j) hj

theorem right23PortCoverage : Coverage.PortsCovered right23Cache.portBook right22Reduced :=
  ⟨right23Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right24Parents_0 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 0 256 = true := by decide +kernel

private theorem right24Parents_256 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 256 256 = true := by decide +kernel

private theorem right24Parents_512 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 512 256 = true := by decide +kernel

private theorem right24Parents_768 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 768 256 = true := by decide +kernel

private theorem right24Parents_1024 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 1024 256 = true := by decide +kernel

private theorem right24Parents_1280 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 1280 82 = true := by decide +kernel

private theorem right24Parents_0_512 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 right24Parents_0 right24Parents_256

private theorem right24Parents_512_512 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 right24Parents_512 right24Parents_768

private theorem right24Parents_1024_338 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 1024 338 = true :=
  @audit_join _ 1024 256 82 right24Parents_1024 right24Parents_1280

private theorem right24Parents_0_1024 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 right24Parents_0_512 right24Parents_512_512

private theorem right24Parents_0_1362 : audit (Coverage.parentPorts right24Cache.portBook right23Reduced) 0 1362 = true :=
  @audit_join _ 0 1024 338 right24Parents_0_1024 right24Parents_1024_338

private theorem right24Parents : ∀ j < right23Reduced.size, (Coverage.parentPorts right24Cache.portBook right23Reduced) j = true :=
  fun j hj => audit_at right24Parents_0_1362 (Nat.zero_le j) hj

theorem right24PortCoverage : Coverage.PortsCovered right24Cache.portBook right23Reduced :=
  ⟨right24Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
