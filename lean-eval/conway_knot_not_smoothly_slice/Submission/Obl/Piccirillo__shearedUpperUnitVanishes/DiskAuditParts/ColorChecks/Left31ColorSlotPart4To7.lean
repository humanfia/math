-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/ColorChecks/Left31ColorSlotPart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhase

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left31ColorSlotPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ColorSlotPart4At8192 : audit left31ShapeSlot 8192 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8320 : audit left31ShapeSlot 8320 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8448 : audit left31ShapeSlot 8448 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8576 : audit left31ShapeSlot 8576 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8704 : audit left31ShapeSlot 8704 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8832 : audit left31ShapeSlot 8832 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8960 : audit left31ShapeSlot 8960 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9088 : audit left31ShapeSlot 9088 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9216 : audit left31ShapeSlot 9216 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9344 : audit left31ShapeSlot 9344 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9472 : audit left31ShapeSlot 9472 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9600 : audit left31ShapeSlot 9600 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9728 : audit left31ShapeSlot 9728 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9856 : audit left31ShapeSlot 9856 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At9984 : audit left31ShapeSlot 9984 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At10112 : audit left31ShapeSlot 10112 128 = true := by decide +kernel

private theorem left31ColorSlotPart4At8192Count256 : audit left31ShapeSlot 8192 256 = true :=
  @audit_join _ 8192 128 128 left31ColorSlotPart4At8192 left31ColorSlotPart4At8320

private theorem left31ColorSlotPart4At8448Count256 : audit left31ShapeSlot 8448 256 = true :=
  @audit_join _ 8448 128 128 left31ColorSlotPart4At8448 left31ColorSlotPart4At8576

private theorem left31ColorSlotPart4At8704Count256 : audit left31ShapeSlot 8704 256 = true :=
  @audit_join _ 8704 128 128 left31ColorSlotPart4At8704 left31ColorSlotPart4At8832

private theorem left31ColorSlotPart4At8960Count256 : audit left31ShapeSlot 8960 256 = true :=
  @audit_join _ 8960 128 128 left31ColorSlotPart4At8960 left31ColorSlotPart4At9088

private theorem left31ColorSlotPart4At9216Count256 : audit left31ShapeSlot 9216 256 = true :=
  @audit_join _ 9216 128 128 left31ColorSlotPart4At9216 left31ColorSlotPart4At9344

private theorem left31ColorSlotPart4At9472Count256 : audit left31ShapeSlot 9472 256 = true :=
  @audit_join _ 9472 128 128 left31ColorSlotPart4At9472 left31ColorSlotPart4At9600

private theorem left31ColorSlotPart4At9728Count256 : audit left31ShapeSlot 9728 256 = true :=
  @audit_join _ 9728 128 128 left31ColorSlotPart4At9728 left31ColorSlotPart4At9856

private theorem left31ColorSlotPart4At9984Count256 : audit left31ShapeSlot 9984 256 = true :=
  @audit_join _ 9984 128 128 left31ColorSlotPart4At9984 left31ColorSlotPart4At10112

private theorem left31ColorSlotPart4At8192Count512 : audit left31ShapeSlot 8192 512 = true :=
  @audit_join _ 8192 256 256 left31ColorSlotPart4At8192Count256 left31ColorSlotPart4At8448Count256

private theorem left31ColorSlotPart4At8704Count512 : audit left31ShapeSlot 8704 512 = true :=
  @audit_join _ 8704 256 256 left31ColorSlotPart4At8704Count256 left31ColorSlotPart4At8960Count256

private theorem left31ColorSlotPart4At9216Count512 : audit left31ShapeSlot 9216 512 = true :=
  @audit_join _ 9216 256 256 left31ColorSlotPart4At9216Count256 left31ColorSlotPart4At9472Count256

private theorem left31ColorSlotPart4At9728Count512 : audit left31ShapeSlot 9728 512 = true :=
  @audit_join _ 9728 256 256 left31ColorSlotPart4At9728Count256 left31ColorSlotPart4At9984Count256

private theorem left31ColorSlotPart4At8192Count1024 : audit left31ShapeSlot 8192 1024 = true :=
  @audit_join _ 8192 512 512 left31ColorSlotPart4At8192Count512 left31ColorSlotPart4At8704Count512

private theorem left31ColorSlotPart4At9216Count1024 : audit left31ShapeSlot 9216 1024 = true :=
  @audit_join _ 9216 512 512 left31ColorSlotPart4At9216Count512 left31ColorSlotPart4At9728Count512

theorem left31ColorSlotPart4 : audit left31ShapeSlot 8192 2048 = true :=
  @audit_join _ 8192 1024 1024 left31ColorSlotPart4At8192Count1024 left31ColorSlotPart4At9216Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left31ColorSlotPart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ColorSlotPart5At10240 : audit left31ShapeSlot 10240 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At10368 : audit left31ShapeSlot 10368 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At10496 : audit left31ShapeSlot 10496 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At10624 : audit left31ShapeSlot 10624 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At10752 : audit left31ShapeSlot 10752 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At10880 : audit left31ShapeSlot 10880 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11008 : audit left31ShapeSlot 11008 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11136 : audit left31ShapeSlot 11136 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11264 : audit left31ShapeSlot 11264 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11392 : audit left31ShapeSlot 11392 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11520 : audit left31ShapeSlot 11520 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11648 : audit left31ShapeSlot 11648 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11776 : audit left31ShapeSlot 11776 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At11904 : audit left31ShapeSlot 11904 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At12032 : audit left31ShapeSlot 12032 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At12160 : audit left31ShapeSlot 12160 128 = true := by decide +kernel

private theorem left31ColorSlotPart5At10240Count256 : audit left31ShapeSlot 10240 256 = true :=
  @audit_join _ 10240 128 128 left31ColorSlotPart5At10240 left31ColorSlotPart5At10368

private theorem left31ColorSlotPart5At10496Count256 : audit left31ShapeSlot 10496 256 = true :=
  @audit_join _ 10496 128 128 left31ColorSlotPart5At10496 left31ColorSlotPart5At10624

private theorem left31ColorSlotPart5At10752Count256 : audit left31ShapeSlot 10752 256 = true :=
  @audit_join _ 10752 128 128 left31ColorSlotPart5At10752 left31ColorSlotPart5At10880

private theorem left31ColorSlotPart5At11008Count256 : audit left31ShapeSlot 11008 256 = true :=
  @audit_join _ 11008 128 128 left31ColorSlotPart5At11008 left31ColorSlotPart5At11136

private theorem left31ColorSlotPart5At11264Count256 : audit left31ShapeSlot 11264 256 = true :=
  @audit_join _ 11264 128 128 left31ColorSlotPart5At11264 left31ColorSlotPart5At11392

private theorem left31ColorSlotPart5At11520Count256 : audit left31ShapeSlot 11520 256 = true :=
  @audit_join _ 11520 128 128 left31ColorSlotPart5At11520 left31ColorSlotPart5At11648

private theorem left31ColorSlotPart5At11776Count256 : audit left31ShapeSlot 11776 256 = true :=
  @audit_join _ 11776 128 128 left31ColorSlotPart5At11776 left31ColorSlotPart5At11904

private theorem left31ColorSlotPart5At12032Count256 : audit left31ShapeSlot 12032 256 = true :=
  @audit_join _ 12032 128 128 left31ColorSlotPart5At12032 left31ColorSlotPart5At12160

private theorem left31ColorSlotPart5At10240Count512 : audit left31ShapeSlot 10240 512 = true :=
  @audit_join _ 10240 256 256 left31ColorSlotPart5At10240Count256 left31ColorSlotPart5At10496Count256

private theorem left31ColorSlotPart5At10752Count512 : audit left31ShapeSlot 10752 512 = true :=
  @audit_join _ 10752 256 256 left31ColorSlotPart5At10752Count256 left31ColorSlotPart5At11008Count256

private theorem left31ColorSlotPart5At11264Count512 : audit left31ShapeSlot 11264 512 = true :=
  @audit_join _ 11264 256 256 left31ColorSlotPart5At11264Count256 left31ColorSlotPart5At11520Count256

private theorem left31ColorSlotPart5At11776Count512 : audit left31ShapeSlot 11776 512 = true :=
  @audit_join _ 11776 256 256 left31ColorSlotPart5At11776Count256 left31ColorSlotPart5At12032Count256

private theorem left31ColorSlotPart5At10240Count1024 : audit left31ShapeSlot 10240 1024 = true :=
  @audit_join _ 10240 512 512 left31ColorSlotPart5At10240Count512 left31ColorSlotPart5At10752Count512

private theorem left31ColorSlotPart5At11264Count1024 : audit left31ShapeSlot 11264 1024 = true :=
  @audit_join _ 11264 512 512 left31ColorSlotPart5At11264Count512 left31ColorSlotPart5At11776Count512

theorem left31ColorSlotPart5 : audit left31ShapeSlot 10240 2048 = true :=
  @audit_join _ 10240 1024 1024 left31ColorSlotPart5At10240Count1024 left31ColorSlotPart5At11264Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left31ColorSlotPart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ColorSlotPart6At12288 : audit left31ShapeSlot 12288 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At12416 : audit left31ShapeSlot 12416 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At12544 : audit left31ShapeSlot 12544 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At12672 : audit left31ShapeSlot 12672 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At12800 : audit left31ShapeSlot 12800 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At12928 : audit left31ShapeSlot 12928 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13056 : audit left31ShapeSlot 13056 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13184 : audit left31ShapeSlot 13184 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13312 : audit left31ShapeSlot 13312 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13440 : audit left31ShapeSlot 13440 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13568 : audit left31ShapeSlot 13568 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13696 : audit left31ShapeSlot 13696 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13824 : audit left31ShapeSlot 13824 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At13952 : audit left31ShapeSlot 13952 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At14080 : audit left31ShapeSlot 14080 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At14208 : audit left31ShapeSlot 14208 128 = true := by decide +kernel

private theorem left31ColorSlotPart6At12288Count256 : audit left31ShapeSlot 12288 256 = true :=
  @audit_join _ 12288 128 128 left31ColorSlotPart6At12288 left31ColorSlotPart6At12416

private theorem left31ColorSlotPart6At12544Count256 : audit left31ShapeSlot 12544 256 = true :=
  @audit_join _ 12544 128 128 left31ColorSlotPart6At12544 left31ColorSlotPart6At12672

private theorem left31ColorSlotPart6At12800Count256 : audit left31ShapeSlot 12800 256 = true :=
  @audit_join _ 12800 128 128 left31ColorSlotPart6At12800 left31ColorSlotPart6At12928

private theorem left31ColorSlotPart6At13056Count256 : audit left31ShapeSlot 13056 256 = true :=
  @audit_join _ 13056 128 128 left31ColorSlotPart6At13056 left31ColorSlotPart6At13184

private theorem left31ColorSlotPart6At13312Count256 : audit left31ShapeSlot 13312 256 = true :=
  @audit_join _ 13312 128 128 left31ColorSlotPart6At13312 left31ColorSlotPart6At13440

private theorem left31ColorSlotPart6At13568Count256 : audit left31ShapeSlot 13568 256 = true :=
  @audit_join _ 13568 128 128 left31ColorSlotPart6At13568 left31ColorSlotPart6At13696

private theorem left31ColorSlotPart6At13824Count256 : audit left31ShapeSlot 13824 256 = true :=
  @audit_join _ 13824 128 128 left31ColorSlotPart6At13824 left31ColorSlotPart6At13952

private theorem left31ColorSlotPart6At14080Count256 : audit left31ShapeSlot 14080 256 = true :=
  @audit_join _ 14080 128 128 left31ColorSlotPart6At14080 left31ColorSlotPart6At14208

private theorem left31ColorSlotPart6At12288Count512 : audit left31ShapeSlot 12288 512 = true :=
  @audit_join _ 12288 256 256 left31ColorSlotPart6At12288Count256 left31ColorSlotPart6At12544Count256

private theorem left31ColorSlotPart6At12800Count512 : audit left31ShapeSlot 12800 512 = true :=
  @audit_join _ 12800 256 256 left31ColorSlotPart6At12800Count256 left31ColorSlotPart6At13056Count256

private theorem left31ColorSlotPart6At13312Count512 : audit left31ShapeSlot 13312 512 = true :=
  @audit_join _ 13312 256 256 left31ColorSlotPart6At13312Count256 left31ColorSlotPart6At13568Count256

private theorem left31ColorSlotPart6At13824Count512 : audit left31ShapeSlot 13824 512 = true :=
  @audit_join _ 13824 256 256 left31ColorSlotPart6At13824Count256 left31ColorSlotPart6At14080Count256

private theorem left31ColorSlotPart6At12288Count1024 : audit left31ShapeSlot 12288 1024 = true :=
  @audit_join _ 12288 512 512 left31ColorSlotPart6At12288Count512 left31ColorSlotPart6At12800Count512

private theorem left31ColorSlotPart6At13312Count1024 : audit left31ShapeSlot 13312 1024 = true :=
  @audit_join _ 13312 512 512 left31ColorSlotPart6At13312Count512 left31ColorSlotPart6At13824Count512

theorem left31ColorSlotPart6 : audit left31ShapeSlot 12288 2048 = true :=
  @audit_join _ 12288 1024 1024 left31ColorSlotPart6At12288Count1024 left31ColorSlotPart6At13312Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left31ColorSlotPart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31ColorSlotPart7At14336 : audit left31ShapeSlot 14336 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At14464 : audit left31ShapeSlot 14464 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At14592 : audit left31ShapeSlot 14592 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At14720 : audit left31ShapeSlot 14720 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At14848 : audit left31ShapeSlot 14848 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At14976 : audit left31ShapeSlot 14976 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15104 : audit left31ShapeSlot 15104 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15232 : audit left31ShapeSlot 15232 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15360 : audit left31ShapeSlot 15360 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15488 : audit left31ShapeSlot 15488 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15616 : audit left31ShapeSlot 15616 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15744 : audit left31ShapeSlot 15744 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At15872 : audit left31ShapeSlot 15872 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At16000 : audit left31ShapeSlot 16000 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At16128 : audit left31ShapeSlot 16128 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At16256 : audit left31ShapeSlot 16256 128 = true := by decide +kernel

private theorem left31ColorSlotPart7At14336Count256 : audit left31ShapeSlot 14336 256 = true :=
  @audit_join _ 14336 128 128 left31ColorSlotPart7At14336 left31ColorSlotPart7At14464

private theorem left31ColorSlotPart7At14592Count256 : audit left31ShapeSlot 14592 256 = true :=
  @audit_join _ 14592 128 128 left31ColorSlotPart7At14592 left31ColorSlotPart7At14720

private theorem left31ColorSlotPart7At14848Count256 : audit left31ShapeSlot 14848 256 = true :=
  @audit_join _ 14848 128 128 left31ColorSlotPart7At14848 left31ColorSlotPart7At14976

private theorem left31ColorSlotPart7At15104Count256 : audit left31ShapeSlot 15104 256 = true :=
  @audit_join _ 15104 128 128 left31ColorSlotPart7At15104 left31ColorSlotPart7At15232

private theorem left31ColorSlotPart7At15360Count256 : audit left31ShapeSlot 15360 256 = true :=
  @audit_join _ 15360 128 128 left31ColorSlotPart7At15360 left31ColorSlotPart7At15488

private theorem left31ColorSlotPart7At15616Count256 : audit left31ShapeSlot 15616 256 = true :=
  @audit_join _ 15616 128 128 left31ColorSlotPart7At15616 left31ColorSlotPart7At15744

private theorem left31ColorSlotPart7At15872Count256 : audit left31ShapeSlot 15872 256 = true :=
  @audit_join _ 15872 128 128 left31ColorSlotPart7At15872 left31ColorSlotPart7At16000

private theorem left31ColorSlotPart7At16128Count256 : audit left31ShapeSlot 16128 256 = true :=
  @audit_join _ 16128 128 128 left31ColorSlotPart7At16128 left31ColorSlotPart7At16256

private theorem left31ColorSlotPart7At14336Count512 : audit left31ShapeSlot 14336 512 = true :=
  @audit_join _ 14336 256 256 left31ColorSlotPart7At14336Count256 left31ColorSlotPart7At14592Count256

private theorem left31ColorSlotPart7At14848Count512 : audit left31ShapeSlot 14848 512 = true :=
  @audit_join _ 14848 256 256 left31ColorSlotPart7At14848Count256 left31ColorSlotPart7At15104Count256

private theorem left31ColorSlotPart7At15360Count512 : audit left31ShapeSlot 15360 512 = true :=
  @audit_join _ 15360 256 256 left31ColorSlotPart7At15360Count256 left31ColorSlotPart7At15616Count256

private theorem left31ColorSlotPart7At15872Count512 : audit left31ShapeSlot 15872 512 = true :=
  @audit_join _ 15872 256 256 left31ColorSlotPart7At15872Count256 left31ColorSlotPart7At16128Count256

private theorem left31ColorSlotPart7At14336Count1024 : audit left31ShapeSlot 14336 1024 = true :=
  @audit_join _ 14336 512 512 left31ColorSlotPart7At14336Count512 left31ColorSlotPart7At14848Count512

private theorem left31ColorSlotPart7At15360Count1024 : audit left31ShapeSlot 15360 1024 = true :=
  @audit_join _ 15360 512 512 left31ColorSlotPart7At15360Count512 left31ColorSlotPart7At15872Count512

theorem left31ColorSlotPart7 : audit left31ShapeSlot 14336 2048 = true :=
  @audit_join _ 14336 1024 1024 left31ColorSlotPart7At14336Count1024 left31ColorSlotPart7At15360Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
