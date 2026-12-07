-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Left13JointPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left13

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left13JointPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left13JointPart0At0 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 24 = true := by decide +kernel

private theorem left13JointPart0At24 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 24 24 = true := by decide +kernel

private theorem left13JointPart0At48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 48 24 = true := by decide +kernel

private theorem left13JointPart0At72 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 72 24 = true := by decide +kernel

private theorem left13JointPart0At96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 96 24 = true := by decide +kernel

private theorem left13JointPart0At120 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 120 24 = true := by decide +kernel

private theorem left13JointPart0At144 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 144 24 = true := by decide +kernel

private theorem left13JointPart0At168 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 168 24 = true := by decide +kernel

private theorem left13JointPart0At192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 192 24 = true := by decide +kernel

private theorem left13JointPart0At216 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 216 24 = true := by decide +kernel

private theorem left13JointPart0At240 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 240 24 = true := by decide +kernel

private theorem left13JointPart0At264 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 264 24 = true := by decide +kernel

private theorem left13JointPart0At288 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 288 24 = true := by decide +kernel

private theorem left13JointPart0At312 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 312 24 = true := by decide +kernel

private theorem left13JointPart0At336 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 336 24 = true := by decide +kernel

private theorem left13JointPart0At360 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 360 24 = true := by decide +kernel

private theorem left13JointPart0At384 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 384 24 = true := by decide +kernel

private theorem left13JointPart0At408 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 408 24 = true := by decide +kernel

private theorem left13JointPart0At432 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 432 24 = true := by decide +kernel

private theorem left13JointPart0At456 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 456 24 = true := by decide +kernel

private theorem left13JointPart0At480 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 480 24 = true := by decide +kernel

private theorem left13JointPart0At0Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 48 = true :=
  @audit_join _ 0 24 24 left13JointPart0At0 left13JointPart0At24

private theorem left13JointPart0At48Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 48 48 = true :=
  @audit_join _ 48 24 24 left13JointPart0At48 left13JointPart0At72

private theorem left13JointPart0At96Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 96 48 = true :=
  @audit_join _ 96 24 24 left13JointPart0At96 left13JointPart0At120

private theorem left13JointPart0At144Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 144 48 = true :=
  @audit_join _ 144 24 24 left13JointPart0At144 left13JointPart0At168

private theorem left13JointPart0At192Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 192 48 = true :=
  @audit_join _ 192 24 24 left13JointPart0At192 left13JointPart0At216

private theorem left13JointPart0At240Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 240 48 = true :=
  @audit_join _ 240 24 24 left13JointPart0At240 left13JointPart0At264

private theorem left13JointPart0At288Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 288 48 = true :=
  @audit_join _ 288 24 24 left13JointPart0At288 left13JointPart0At312

private theorem left13JointPart0At336Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 336 48 = true :=
  @audit_join _ 336 24 24 left13JointPart0At336 left13JointPart0At360

private theorem left13JointPart0At384Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 384 48 = true :=
  @audit_join _ 384 24 24 left13JointPart0At384 left13JointPart0At408

private theorem left13JointPart0At432Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 432 48 = true :=
  @audit_join _ 432 24 24 left13JointPart0At432 left13JointPart0At456

private theorem left13JointPart0At0Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 96 = true :=
  @audit_join _ 0 48 48 left13JointPart0At0Count48 left13JointPart0At48Count48

private theorem left13JointPart0At96Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 96 96 = true :=
  @audit_join _ 96 48 48 left13JointPart0At96Count48 left13JointPart0At144Count48

private theorem left13JointPart0At192Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 192 96 = true :=
  @audit_join _ 192 48 48 left13JointPart0At192Count48 left13JointPart0At240Count48

private theorem left13JointPart0At288Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 288 96 = true :=
  @audit_join _ 288 48 48 left13JointPart0At288Count48 left13JointPart0At336Count48

private theorem left13JointPart0At384Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 384 96 = true :=
  @audit_join _ 384 48 48 left13JointPart0At384Count48 left13JointPart0At432Count48

private theorem left13JointPart0At0Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left13JointPart0At0Count96 left13JointPart0At96Count96

private theorem left13JointPart0At192Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 192 192 = true :=
  @audit_join _ 192 96 96 left13JointPart0At192Count96 left13JointPart0At288Count96

private theorem left13JointPart0At384Count120 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 384 120 = true :=
  @audit_join _ 384 96 24 left13JointPart0At384Count96 left13JointPart0At480

private theorem left13JointPart0At0Count384 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 384 = true :=
  @audit_join _ 0 192 192 left13JointPart0At0Count192 left13JointPart0At192Count192

theorem left13JointPart0 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 504 = true :=
  @audit_join _ 0 384 120 left13JointPart0At0Count384 left13JointPart0At384Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left13JointPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left13JointPart1At504 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 504 24 = true := by decide +kernel

private theorem left13JointPart1At528 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 528 24 = true := by decide +kernel

private theorem left13JointPart1At552 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 552 24 = true := by decide +kernel

private theorem left13JointPart1At576 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 576 24 = true := by decide +kernel

private theorem left13JointPart1At600 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 600 24 = true := by decide +kernel

private theorem left13JointPart1At624 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 624 24 = true := by decide +kernel

private theorem left13JointPart1At648 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 648 24 = true := by decide +kernel

private theorem left13JointPart1At672 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 672 24 = true := by decide +kernel

private theorem left13JointPart1At696 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 696 24 = true := by decide +kernel

private theorem left13JointPart1At720 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 720 24 = true := by decide +kernel

private theorem left13JointPart1At744 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 744 24 = true := by decide +kernel

private theorem left13JointPart1At768 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 768 24 = true := by decide +kernel

private theorem left13JointPart1At792 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 792 24 = true := by decide +kernel

private theorem left13JointPart1At816 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 816 24 = true := by decide +kernel

private theorem left13JointPart1At840 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 840 24 = true := by decide +kernel

private theorem left13JointPart1At864 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 864 24 = true := by decide +kernel

private theorem left13JointPart1At888 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 888 24 = true := by decide +kernel

private theorem left13JointPart1At912 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 912 24 = true := by decide +kernel

private theorem left13JointPart1At936 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 936 24 = true := by decide +kernel

private theorem left13JointPart1At960 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 960 24 = true := by decide +kernel

private theorem left13JointPart1At984 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 984 24 = true := by decide +kernel

private theorem left13JointPart1At504Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 504 48 = true :=
  @audit_join _ 504 24 24 left13JointPart1At504 left13JointPart1At528

private theorem left13JointPart1At552Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 552 48 = true :=
  @audit_join _ 552 24 24 left13JointPart1At552 left13JointPart1At576

private theorem left13JointPart1At600Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 600 48 = true :=
  @audit_join _ 600 24 24 left13JointPart1At600 left13JointPart1At624

private theorem left13JointPart1At648Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 648 48 = true :=
  @audit_join _ 648 24 24 left13JointPart1At648 left13JointPart1At672

private theorem left13JointPart1At696Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 696 48 = true :=
  @audit_join _ 696 24 24 left13JointPart1At696 left13JointPart1At720

private theorem left13JointPart1At744Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 744 48 = true :=
  @audit_join _ 744 24 24 left13JointPart1At744 left13JointPart1At768

private theorem left13JointPart1At792Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 792 48 = true :=
  @audit_join _ 792 24 24 left13JointPart1At792 left13JointPart1At816

private theorem left13JointPart1At840Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 840 48 = true :=
  @audit_join _ 840 24 24 left13JointPart1At840 left13JointPart1At864

private theorem left13JointPart1At888Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 888 48 = true :=
  @audit_join _ 888 24 24 left13JointPart1At888 left13JointPart1At912

private theorem left13JointPart1At936Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 936 48 = true :=
  @audit_join _ 936 24 24 left13JointPart1At936 left13JointPart1At960

private theorem left13JointPart1At504Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 504 96 = true :=
  @audit_join _ 504 48 48 left13JointPart1At504Count48 left13JointPart1At552Count48

private theorem left13JointPart1At600Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 600 96 = true :=
  @audit_join _ 600 48 48 left13JointPart1At600Count48 left13JointPart1At648Count48

private theorem left13JointPart1At696Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 696 96 = true :=
  @audit_join _ 696 48 48 left13JointPart1At696Count48 left13JointPart1At744Count48

private theorem left13JointPart1At792Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 792 96 = true :=
  @audit_join _ 792 48 48 left13JointPart1At792Count48 left13JointPart1At840Count48

private theorem left13JointPart1At888Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 888 96 = true :=
  @audit_join _ 888 48 48 left13JointPart1At888Count48 left13JointPart1At936Count48

private theorem left13JointPart1At504Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 504 192 = true :=
  @audit_join _ 504 96 96 left13JointPart1At504Count96 left13JointPart1At600Count96

private theorem left13JointPart1At696Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 696 192 = true :=
  @audit_join _ 696 96 96 left13JointPart1At696Count96 left13JointPart1At792Count96

private theorem left13JointPart1At888Count120 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 888 120 = true :=
  @audit_join _ 888 96 24 left13JointPart1At888Count96 left13JointPart1At984

private theorem left13JointPart1At504Count384 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 504 384 = true :=
  @audit_join _ 504 192 192 left13JointPart1At504Count192 left13JointPart1At696Count192

theorem left13JointPart1 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 504 504 = true :=
  @audit_join _ 504 384 120 left13JointPart1At504Count384 left13JointPart1At888Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left13JointPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left13JointPart2At1008 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1008 24 = true := by decide +kernel

private theorem left13JointPart2At1032 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1032 24 = true := by decide +kernel

private theorem left13JointPart2At1056 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1056 24 = true := by decide +kernel

private theorem left13JointPart2At1080 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1080 24 = true := by decide +kernel

private theorem left13JointPart2At1104 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1104 24 = true := by decide +kernel

private theorem left13JointPart2At1128 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1128 24 = true := by decide +kernel

private theorem left13JointPart2At1152 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1152 24 = true := by decide +kernel

private theorem left13JointPart2At1176 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1176 24 = true := by decide +kernel

private theorem left13JointPart2At1200 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1200 24 = true := by decide +kernel

private theorem left13JointPart2At1224 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1224 24 = true := by decide +kernel

private theorem left13JointPart2At1248 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1248 24 = true := by decide +kernel

private theorem left13JointPart2At1272 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1272 24 = true := by decide +kernel

private theorem left13JointPart2At1296 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1296 24 = true := by decide +kernel

private theorem left13JointPart2At1320 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1320 24 = true := by decide +kernel

private theorem left13JointPart2At1344 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1344 24 = true := by decide +kernel

private theorem left13JointPart2At1368 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1368 24 = true := by decide +kernel

private theorem left13JointPart2At1392 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1392 4 = true := by decide +kernel

private theorem left13JointPart2At1008Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1008 48 = true :=
  @audit_join _ 1008 24 24 left13JointPart2At1008 left13JointPart2At1032

private theorem left13JointPart2At1056Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1056 48 = true :=
  @audit_join _ 1056 24 24 left13JointPart2At1056 left13JointPart2At1080

private theorem left13JointPart2At1104Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1104 48 = true :=
  @audit_join _ 1104 24 24 left13JointPart2At1104 left13JointPart2At1128

private theorem left13JointPart2At1152Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1152 48 = true :=
  @audit_join _ 1152 24 24 left13JointPart2At1152 left13JointPart2At1176

private theorem left13JointPart2At1200Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1200 48 = true :=
  @audit_join _ 1200 24 24 left13JointPart2At1200 left13JointPart2At1224

private theorem left13JointPart2At1248Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1248 48 = true :=
  @audit_join _ 1248 24 24 left13JointPart2At1248 left13JointPart2At1272

private theorem left13JointPart2At1296Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1296 48 = true :=
  @audit_join _ 1296 24 24 left13JointPart2At1296 left13JointPart2At1320

private theorem left13JointPart2At1344Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1344 48 = true :=
  @audit_join _ 1344 24 24 left13JointPart2At1344 left13JointPart2At1368

private theorem left13JointPart2At1008Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1008 96 = true :=
  @audit_join _ 1008 48 48 left13JointPart2At1008Count48 left13JointPart2At1056Count48

private theorem left13JointPart2At1104Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1104 96 = true :=
  @audit_join _ 1104 48 48 left13JointPart2At1104Count48 left13JointPart2At1152Count48

private theorem left13JointPart2At1200Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1200 96 = true :=
  @audit_join _ 1200 48 48 left13JointPart2At1200Count48 left13JointPart2At1248Count48

private theorem left13JointPart2At1296Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1296 96 = true :=
  @audit_join _ 1296 48 48 left13JointPart2At1296Count48 left13JointPart2At1344Count48

private theorem left13JointPart2At1008Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1008 192 = true :=
  @audit_join _ 1008 96 96 left13JointPart2At1008Count96 left13JointPart2At1104Count96

private theorem left13JointPart2At1200Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1200 192 = true :=
  @audit_join _ 1200 96 96 left13JointPart2At1200Count96 left13JointPart2At1296Count96

private theorem left13JointPart2At1008Count384 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1008 384 = true :=
  @audit_join _ 1008 192 192 left13JointPart2At1008Count192 left13JointPart2At1200Count192

theorem left13JointPart2 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 1008 388 = true :=
  @audit_join _ 1008 384 4 left13JointPart2At1008Count384 left13JointPart2At1392

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
