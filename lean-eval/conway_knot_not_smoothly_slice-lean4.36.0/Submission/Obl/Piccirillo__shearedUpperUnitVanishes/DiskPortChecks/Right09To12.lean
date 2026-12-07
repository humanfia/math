-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Right09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right09Parents_0 : audit (Coverage.parentPorts right09Cache.portBook right08Reduced) 0 42 = true := by decide +kernel

private theorem right09Parents : ∀ j < right08Reduced.size, (Coverage.parentPorts right09Cache.portBook right08Reduced) j = true :=
  fun j hj => audit_at right09Parents_0 (Nat.zero_le j) hj

theorem right09PortCoverage : Coverage.PortsCovered right09Cache.portBook right08Reduced :=
  ⟨right09Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right10Parents_0 : audit (Coverage.parentPorts right10Cache.portBook right09Reduced) 0 52 = true := by decide +kernel

private theorem right10Parents : ∀ j < right09Reduced.size, (Coverage.parentPorts right10Cache.portBook right09Reduced) j = true :=
  fun j hj => audit_at right10Parents_0 (Nat.zero_le j) hj

theorem right10PortCoverage : Coverage.PortsCovered right10Cache.portBook right09Reduced :=
  ⟨right10Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right11Parents_0 : audit (Coverage.parentPorts right11Cache.portBook right10Reduced) 0 64 = true := by decide +kernel

private theorem right11Parents : ∀ j < right10Reduced.size, (Coverage.parentPorts right11Cache.portBook right10Reduced) j = true :=
  fun j hj => audit_at right11Parents_0 (Nat.zero_le j) hj

theorem right11PortCoverage : Coverage.PortsCovered right11Cache.portBook right10Reduced :=
  ⟨right11Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Right12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right12Parents_0 : audit (Coverage.parentPorts right12Cache.portBook right11Reduced) 0 72 = true := by decide +kernel

private theorem right12Parents : ∀ j < right11Reduced.size, (Coverage.parentPorts right12Cache.portBook right11Reduced) j = true :=
  fun j hj => audit_at right12Parents_0 (Nat.zero_le j) hj

theorem right12PortCoverage : Coverage.PortsCovered right12Cache.portBook right11Reduced :=
  ⟨right12Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
