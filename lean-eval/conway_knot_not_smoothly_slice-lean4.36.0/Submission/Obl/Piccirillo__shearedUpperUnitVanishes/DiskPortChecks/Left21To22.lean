-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortChecks/Left21To22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left21Parents_0 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 0 256 = true := by decide +kernel

private theorem left21Parents_256 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 256 256 = true := by decide +kernel

private theorem left21Parents_512 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 512 256 = true := by decide +kernel

private theorem left21Parents_768 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 768 256 = true := by decide +kernel

private theorem left21Parents_1024 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1024 256 = true := by decide +kernel

private theorem left21Parents_1280 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1280 256 = true := by decide +kernel

private theorem left21Parents_1536 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1536 256 = true := by decide +kernel

private theorem left21Parents_1792 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1792 68 = true := by decide +kernel

private theorem left21Parents_0_512 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left21Parents_0 left21Parents_256

private theorem left21Parents_512_512 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left21Parents_512 left21Parents_768

private theorem left21Parents_1024_512 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left21Parents_1024 left21Parents_1280

private theorem left21Parents_1536_324 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1536 324 = true :=
  @audit_join _ 1536 256 68 left21Parents_1536 left21Parents_1792

private theorem left21Parents_0_1024 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left21Parents_0_512 left21Parents_512_512

private theorem left21Parents_1024_836 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 1024 836 = true :=
  @audit_join _ 1024 512 324 left21Parents_1024_512 left21Parents_1536_324

private theorem left21Parents_0_1860 : audit (Coverage.parentPorts left21Cache.portBook left20Reduced) 0 1860 = true :=
  @audit_join _ 0 1024 836 left21Parents_0_1024 left21Parents_1024_836

private theorem left21Parents : ∀ j < left20Reduced.size, (Coverage.parentPorts left21Cache.portBook left20Reduced) j = true :=
  fun j hj => audit_at left21Parents_0_1860 (Nat.zero_le j) hj

theorem left21PortCoverage : Coverage.PortsCovered left21Cache.portBook left20Reduced :=
  ⟨left21Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortChecks/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left22Parents_0 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 0 256 = true := by decide +kernel

private theorem left22Parents_256 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 256 256 = true := by decide +kernel

private theorem left22Parents_512 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 512 256 = true := by decide +kernel

private theorem left22Parents_768 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 768 256 = true := by decide +kernel

private theorem left22Parents_1024 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 1024 256 = true := by decide +kernel

private theorem left22Parents_1280 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 1280 256 = true := by decide +kernel

private theorem left22Parents_1536 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 1536 140 = true := by decide +kernel

private theorem left22Parents_0_512 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 0 512 = true :=
  @audit_join _ 0 256 256 left22Parents_0 left22Parents_256

private theorem left22Parents_512_512 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 512 512 = true :=
  @audit_join _ 512 256 256 left22Parents_512 left22Parents_768

private theorem left22Parents_1024_512 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 1024 512 = true :=
  @audit_join _ 1024 256 256 left22Parents_1024 left22Parents_1280

private theorem left22Parents_0_1024 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 0 1024 = true :=
  @audit_join _ 0 512 512 left22Parents_0_512 left22Parents_512_512

private theorem left22Parents_1024_652 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 1024 652 = true :=
  @audit_join _ 1024 512 140 left22Parents_1024_512 left22Parents_1536

private theorem left22Parents_0_1676 : audit (Coverage.parentPorts left22Cache.portBook left21Reduced) 0 1676 = true :=
  @audit_join _ 0 1024 652 left22Parents_0_1024 left22Parents_1024_652

private theorem left22Parents : ∀ j < left21Reduced.size, (Coverage.parentPorts left22Cache.portBook left21Reduced) j = true :=
  fun j hj => audit_at left22Parents_0_1676 (Nat.zero_le j) hj

theorem left22PortCoverage : Coverage.PortsCovered left22Cache.portBook left21Reduced :=
  ⟨left22Parents,by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
