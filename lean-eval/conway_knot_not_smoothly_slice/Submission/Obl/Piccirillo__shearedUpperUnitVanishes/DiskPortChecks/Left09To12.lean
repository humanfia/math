-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left09Parents_0 : audit (Coverage.parentPorts left09Cache.portBook left08Reduced) 0 56 = true := by decide +kernel

private theorem left09Parents : ∀ j < left08Reduced.size, (Coverage.parentPorts left09Cache.portBook left08Reduced) j = true :=
  fun j hj => audit_at left09Parents_0 (Nat.zero_le j) hj

theorem left09PortCoverage : Coverage.PortsCovered left09Cache.portBook left08Reduced :=
  ⟨left09Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left10Parents_0 : audit (Coverage.parentPorts left10Cache.portBook left09Reduced) 0 120 = true := by decide +kernel

private theorem left10Parents : ∀ j < left09Reduced.size, (Coverage.parentPorts left10Cache.portBook left09Reduced) j = true :=
  fun j hj => audit_at left10Parents_0 (Nat.zero_le j) hj

theorem left10PortCoverage : Coverage.PortsCovered left10Cache.portBook left09Reduced :=
  ⟨left10Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left11Parents_0 : audit (Coverage.parentPorts left11Cache.portBook left10Reduced) 0 200 = true := by decide +kernel

private theorem left11Parents : ∀ j < left10Reduced.size, (Coverage.parentPorts left11Cache.portBook left10Reduced) j = true :=
  fun j hj => audit_at left11Parents_0 (Nat.zero_le j) hj

theorem left11PortCoverage : Coverage.PortsCovered left11Cache.portBook left10Reduced :=
  ⟨left11Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left12Parents_0 : audit (Coverage.parentPorts left12Cache.portBook left11Reduced) 0 240 = true := by decide +kernel

private theorem left12Parents : ∀ j < left11Reduced.size, (Coverage.parentPorts left12Cache.portBook left11Reduced) j = true :=
  fun j hj => audit_at left12Parents_0 (Nat.zero_le j) hj

theorem left12PortCoverage : Coverage.PortsCovered left12Cache.portBook left11Reduced :=
  ⟨left12Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
