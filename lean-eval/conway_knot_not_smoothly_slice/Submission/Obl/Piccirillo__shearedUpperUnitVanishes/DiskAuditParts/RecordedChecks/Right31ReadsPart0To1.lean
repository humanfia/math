-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RecordedChecks/Right31ReadsPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right31

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RecordedChecks/Right31ReadsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31ReadsPart0At0 : audit (Products.readsSlot right31Products) 0 512 = true := by decide +kernel

private theorem right31ReadsPart0At512 : audit (Products.readsSlot right31Products) 512 512 = true := by decide +kernel

private theorem right31ReadsPart0At1024 : audit (Products.readsSlot right31Products) 1024 512 = true := by decide +kernel

private theorem right31ReadsPart0At1536 : audit (Products.readsSlot right31Products) 1536 512 = true := by decide +kernel

private theorem right31ReadsPart0At2048 : audit (Products.readsSlot right31Products) 2048 512 = true := by decide +kernel

private theorem right31ReadsPart0At2560 : audit (Products.readsSlot right31Products) 2560 512 = true := by decide +kernel

private theorem right31ReadsPart0At3072 : audit (Products.readsSlot right31Products) 3072 512 = true := by decide +kernel

private theorem right31ReadsPart0At3584 : audit (Products.readsSlot right31Products) 3584 512 = true := by decide +kernel

private theorem right31ReadsPart0At0Count1024 : audit (Products.readsSlot right31Products) 0 1024 = true :=
  @audit_join _ 0 512 512 right31ReadsPart0At0 right31ReadsPart0At512

private theorem right31ReadsPart0At1024Count1024 : audit (Products.readsSlot right31Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 right31ReadsPart0At1024 right31ReadsPart0At1536

private theorem right31ReadsPart0At2048Count1024 : audit (Products.readsSlot right31Products) 2048 1024 = true :=
  @audit_join _ 2048 512 512 right31ReadsPart0At2048 right31ReadsPart0At2560

private theorem right31ReadsPart0At3072Count1024 : audit (Products.readsSlot right31Products) 3072 1024 = true :=
  @audit_join _ 3072 512 512 right31ReadsPart0At3072 right31ReadsPart0At3584

private theorem right31ReadsPart0At0Count2048 : audit (Products.readsSlot right31Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right31ReadsPart0At0Count1024 right31ReadsPart0At1024Count1024

private theorem right31ReadsPart0At2048Count2048 : audit (Products.readsSlot right31Products) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 right31ReadsPart0At2048Count1024 right31ReadsPart0At3072Count1024

theorem right31ReadsPart0 : audit (Products.readsSlot right31Products) 0 4096 = true :=
  @audit_join _ 0 2048 2048 right31ReadsPart0At0Count2048 right31ReadsPart0At2048Count2048

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RecordedChecks/Right31ReadsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31ReadsPart1At4096 : audit (Products.readsSlot right31Products) 4096 512 = true := by decide +kernel

private theorem right31ReadsPart1At4608 : audit (Products.readsSlot right31Products) 4608 512 = true := by decide +kernel

private theorem right31ReadsPart1At5120 : audit (Products.readsSlot right31Products) 5120 512 = true := by decide +kernel

private theorem right31ReadsPart1At5632 : audit (Products.readsSlot right31Products) 5632 512 = true := by decide +kernel

private theorem right31ReadsPart1At6144 : audit (Products.readsSlot right31Products) 6144 512 = true := by decide +kernel

private theorem right31ReadsPart1At6656 : audit (Products.readsSlot right31Products) 6656 512 = true := by decide +kernel

private theorem right31ReadsPart1At7168 : audit (Products.readsSlot right31Products) 7168 512 = true := by decide +kernel

private theorem right31ReadsPart1At7680 : audit (Products.readsSlot right31Products) 7680 512 = true := by decide +kernel

private theorem right31ReadsPart1At4096Count1024 : audit (Products.readsSlot right31Products) 4096 1024 = true :=
  @audit_join _ 4096 512 512 right31ReadsPart1At4096 right31ReadsPart1At4608

private theorem right31ReadsPart1At5120Count1024 : audit (Products.readsSlot right31Products) 5120 1024 = true :=
  @audit_join _ 5120 512 512 right31ReadsPart1At5120 right31ReadsPart1At5632

private theorem right31ReadsPart1At6144Count1024 : audit (Products.readsSlot right31Products) 6144 1024 = true :=
  @audit_join _ 6144 512 512 right31ReadsPart1At6144 right31ReadsPart1At6656

private theorem right31ReadsPart1At7168Count1024 : audit (Products.readsSlot right31Products) 7168 1024 = true :=
  @audit_join _ 7168 512 512 right31ReadsPart1At7168 right31ReadsPart1At7680

private theorem right31ReadsPart1At4096Count2048 : audit (Products.readsSlot right31Products) 4096 2048 = true :=
  @audit_join _ 4096 1024 1024 right31ReadsPart1At4096Count1024 right31ReadsPart1At5120Count1024

private theorem right31ReadsPart1At6144Count2048 : audit (Products.readsSlot right31Products) 6144 2048 = true :=
  @audit_join _ 6144 1024 1024 right31ReadsPart1At6144Count1024 right31ReadsPart1At7168Count1024

theorem right31ReadsPart1 : audit (Products.readsSlot right31Products) 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 right31ReadsPart1At4096Count2048 right31ReadsPart1At6144Count2048

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
