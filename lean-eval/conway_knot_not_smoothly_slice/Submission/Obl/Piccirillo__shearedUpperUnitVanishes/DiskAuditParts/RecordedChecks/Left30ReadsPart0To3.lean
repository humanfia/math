-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RecordedChecks/Left30ReadsPart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RecordedChecks/Left30ReadsPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30ReadsPart0At0 : audit (Products.readsSlot left30Products) 0 512 = true := by decide +kernel

private theorem left30ReadsPart0At512 : audit (Products.readsSlot left30Products) 512 512 = true := by decide +kernel

private theorem left30ReadsPart0At1024 : audit (Products.readsSlot left30Products) 1024 512 = true := by decide +kernel

private theorem left30ReadsPart0At1536 : audit (Products.readsSlot left30Products) 1536 512 = true := by decide +kernel

private theorem left30ReadsPart0At2048 : audit (Products.readsSlot left30Products) 2048 512 = true := by decide +kernel

private theorem left30ReadsPart0At2560 : audit (Products.readsSlot left30Products) 2560 512 = true := by decide +kernel

private theorem left30ReadsPart0At3072 : audit (Products.readsSlot left30Products) 3072 512 = true := by decide +kernel

private theorem left30ReadsPart0At3584 : audit (Products.readsSlot left30Products) 3584 512 = true := by decide +kernel

private theorem left30ReadsPart0At0Count1024 : audit (Products.readsSlot left30Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left30ReadsPart0At0 left30ReadsPart0At512

private theorem left30ReadsPart0At1024Count1024 : audit (Products.readsSlot left30Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left30ReadsPart0At1024 left30ReadsPart0At1536

private theorem left30ReadsPart0At2048Count1024 : audit (Products.readsSlot left30Products) 2048 1024 = true :=
  @audit_join _ 2048 512 512 left30ReadsPart0At2048 left30ReadsPart0At2560

private theorem left30ReadsPart0At3072Count1024 : audit (Products.readsSlot left30Products) 3072 1024 = true :=
  @audit_join _ 3072 512 512 left30ReadsPart0At3072 left30ReadsPart0At3584

private theorem left30ReadsPart0At0Count2048 : audit (Products.readsSlot left30Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left30ReadsPart0At0Count1024 left30ReadsPart0At1024Count1024

private theorem left30ReadsPart0At2048Count2048 : audit (Products.readsSlot left30Products) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left30ReadsPart0At2048Count1024 left30ReadsPart0At3072Count1024

theorem left30ReadsPart0 : audit (Products.readsSlot left30Products) 0 4096 = true :=
  @audit_join _ 0 2048 2048 left30ReadsPart0At0Count2048 left30ReadsPart0At2048Count2048

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RecordedChecks/Left30ReadsPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30ReadsPart1At4096 : audit (Products.readsSlot left30Products) 4096 512 = true := by decide +kernel

private theorem left30ReadsPart1At4608 : audit (Products.readsSlot left30Products) 4608 512 = true := by decide +kernel

private theorem left30ReadsPart1At5120 : audit (Products.readsSlot left30Products) 5120 512 = true := by decide +kernel

private theorem left30ReadsPart1At5632 : audit (Products.readsSlot left30Products) 5632 512 = true := by decide +kernel

private theorem left30ReadsPart1At6144 : audit (Products.readsSlot left30Products) 6144 512 = true := by decide +kernel

private theorem left30ReadsPart1At6656 : audit (Products.readsSlot left30Products) 6656 512 = true := by decide +kernel

private theorem left30ReadsPart1At7168 : audit (Products.readsSlot left30Products) 7168 512 = true := by decide +kernel

private theorem left30ReadsPart1At7680 : audit (Products.readsSlot left30Products) 7680 512 = true := by decide +kernel

private theorem left30ReadsPart1At4096Count1024 : audit (Products.readsSlot left30Products) 4096 1024 = true :=
  @audit_join _ 4096 512 512 left30ReadsPart1At4096 left30ReadsPart1At4608

private theorem left30ReadsPart1At5120Count1024 : audit (Products.readsSlot left30Products) 5120 1024 = true :=
  @audit_join _ 5120 512 512 left30ReadsPart1At5120 left30ReadsPart1At5632

private theorem left30ReadsPart1At6144Count1024 : audit (Products.readsSlot left30Products) 6144 1024 = true :=
  @audit_join _ 6144 512 512 left30ReadsPart1At6144 left30ReadsPart1At6656

private theorem left30ReadsPart1At7168Count1024 : audit (Products.readsSlot left30Products) 7168 1024 = true :=
  @audit_join _ 7168 512 512 left30ReadsPart1At7168 left30ReadsPart1At7680

private theorem left30ReadsPart1At4096Count2048 : audit (Products.readsSlot left30Products) 4096 2048 = true :=
  @audit_join _ 4096 1024 1024 left30ReadsPart1At4096Count1024 left30ReadsPart1At5120Count1024

private theorem left30ReadsPart1At6144Count2048 : audit (Products.readsSlot left30Products) 6144 2048 = true :=
  @audit_join _ 6144 1024 1024 left30ReadsPart1At6144Count1024 left30ReadsPart1At7168Count1024

theorem left30ReadsPart1 : audit (Products.readsSlot left30Products) 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 left30ReadsPart1At4096Count2048 left30ReadsPart1At6144Count2048

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RecordedChecks/Left30ReadsPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30ReadsPart2At8192 : audit (Products.readsSlot left30Products) 8192 512 = true := by decide +kernel

private theorem left30ReadsPart2At8704 : audit (Products.readsSlot left30Products) 8704 512 = true := by decide +kernel

private theorem left30ReadsPart2At9216 : audit (Products.readsSlot left30Products) 9216 512 = true := by decide +kernel

private theorem left30ReadsPart2At9728 : audit (Products.readsSlot left30Products) 9728 512 = true := by decide +kernel

private theorem left30ReadsPart2At10240 : audit (Products.readsSlot left30Products) 10240 512 = true := by decide +kernel

private theorem left30ReadsPart2At10752 : audit (Products.readsSlot left30Products) 10752 512 = true := by decide +kernel

private theorem left30ReadsPart2At11264 : audit (Products.readsSlot left30Products) 11264 512 = true := by decide +kernel

private theorem left30ReadsPart2At11776 : audit (Products.readsSlot left30Products) 11776 512 = true := by decide +kernel

private theorem left30ReadsPart2At8192Count1024 : audit (Products.readsSlot left30Products) 8192 1024 = true :=
  @audit_join _ 8192 512 512 left30ReadsPart2At8192 left30ReadsPart2At8704

private theorem left30ReadsPart2At9216Count1024 : audit (Products.readsSlot left30Products) 9216 1024 = true :=
  @audit_join _ 9216 512 512 left30ReadsPart2At9216 left30ReadsPart2At9728

private theorem left30ReadsPart2At10240Count1024 : audit (Products.readsSlot left30Products) 10240 1024 = true :=
  @audit_join _ 10240 512 512 left30ReadsPart2At10240 left30ReadsPart2At10752

private theorem left30ReadsPart2At11264Count1024 : audit (Products.readsSlot left30Products) 11264 1024 = true :=
  @audit_join _ 11264 512 512 left30ReadsPart2At11264 left30ReadsPart2At11776

private theorem left30ReadsPart2At8192Count2048 : audit (Products.readsSlot left30Products) 8192 2048 = true :=
  @audit_join _ 8192 1024 1024 left30ReadsPart2At8192Count1024 left30ReadsPart2At9216Count1024

private theorem left30ReadsPart2At10240Count2048 : audit (Products.readsSlot left30Products) 10240 2048 = true :=
  @audit_join _ 10240 1024 1024 left30ReadsPart2At10240Count1024 left30ReadsPart2At11264Count1024

theorem left30ReadsPart2 : audit (Products.readsSlot left30Products) 8192 4096 = true :=
  @audit_join _ 8192 2048 2048 left30ReadsPart2At8192Count2048 left30ReadsPart2At10240Count2048

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RecordedChecks/Left30ReadsPart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30ReadsPart3At12288 : audit (Products.readsSlot left30Products) 12288 512 = true := by decide +kernel

private theorem left30ReadsPart3At12800 : audit (Products.readsSlot left30Products) 12800 512 = true := by decide +kernel

private theorem left30ReadsPart3At13312 : audit (Products.readsSlot left30Products) 13312 512 = true := by decide +kernel

private theorem left30ReadsPart3At13824 : audit (Products.readsSlot left30Products) 13824 512 = true := by decide +kernel

private theorem left30ReadsPart3At14336 : audit (Products.readsSlot left30Products) 14336 512 = true := by decide +kernel

private theorem left30ReadsPart3At14848 : audit (Products.readsSlot left30Products) 14848 512 = true := by decide +kernel

private theorem left30ReadsPart3At15360 : audit (Products.readsSlot left30Products) 15360 512 = true := by decide +kernel

private theorem left30ReadsPart3At15872 : audit (Products.readsSlot left30Products) 15872 512 = true := by decide +kernel

private theorem left30ReadsPart3At12288Count1024 : audit (Products.readsSlot left30Products) 12288 1024 = true :=
  @audit_join _ 12288 512 512 left30ReadsPart3At12288 left30ReadsPart3At12800

private theorem left30ReadsPart3At13312Count1024 : audit (Products.readsSlot left30Products) 13312 1024 = true :=
  @audit_join _ 13312 512 512 left30ReadsPart3At13312 left30ReadsPart3At13824

private theorem left30ReadsPart3At14336Count1024 : audit (Products.readsSlot left30Products) 14336 1024 = true :=
  @audit_join _ 14336 512 512 left30ReadsPart3At14336 left30ReadsPart3At14848

private theorem left30ReadsPart3At15360Count1024 : audit (Products.readsSlot left30Products) 15360 1024 = true :=
  @audit_join _ 15360 512 512 left30ReadsPart3At15360 left30ReadsPart3At15872

private theorem left30ReadsPart3At12288Count2048 : audit (Products.readsSlot left30Products) 12288 2048 = true :=
  @audit_join _ 12288 1024 1024 left30ReadsPart3At12288Count1024 left30ReadsPart3At13312Count1024

private theorem left30ReadsPart3At14336Count2048 : audit (Products.readsSlot left30Products) 14336 2048 = true :=
  @audit_join _ 14336 1024 1024 left30ReadsPart3At14336Count1024 left30ReadsPart3At15360Count1024

theorem left30ReadsPart3 : audit (Products.readsSlot left30Products) 12288 4096 = true :=
  @audit_join _ 12288 2048 2048 left30ReadsPart3At12288Count2048 left30ReadsPart3At14336Count2048

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
