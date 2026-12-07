-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Right22JointPart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right22

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right22JointPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22JointPart0At0 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 24 = true := by decide +kernel

private theorem right22JointPart0At24 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 24 24 = true := by decide +kernel

private theorem right22JointPart0At48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 48 24 = true := by decide +kernel

private theorem right22JointPart0At72 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 72 24 = true := by decide +kernel

private theorem right22JointPart0At96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 96 24 = true := by decide +kernel

private theorem right22JointPart0At120 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 120 24 = true := by decide +kernel

private theorem right22JointPart0At144 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 144 24 = true := by decide +kernel

private theorem right22JointPart0At168 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 168 24 = true := by decide +kernel

private theorem right22JointPart0At192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 192 24 = true := by decide +kernel

private theorem right22JointPart0At216 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 216 24 = true := by decide +kernel

private theorem right22JointPart0At240 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 240 24 = true := by decide +kernel

private theorem right22JointPart0At264 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 264 24 = true := by decide +kernel

private theorem right22JointPart0At288 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 288 24 = true := by decide +kernel

private theorem right22JointPart0At312 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 312 24 = true := by decide +kernel

private theorem right22JointPart0At336 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 336 24 = true := by decide +kernel

private theorem right22JointPart0At360 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 360 24 = true := by decide +kernel

private theorem right22JointPart0At384 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 384 24 = true := by decide +kernel

private theorem right22JointPart0At408 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 408 24 = true := by decide +kernel

private theorem right22JointPart0At432 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 432 24 = true := by decide +kernel

private theorem right22JointPart0At456 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 456 24 = true := by decide +kernel

private theorem right22JointPart0At480 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 480 24 = true := by decide +kernel

private theorem right22JointPart0At0Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right22JointPart0At0 right22JointPart0At24

private theorem right22JointPart0At48Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right22JointPart0At48 right22JointPart0At72

private theorem right22JointPart0At96Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right22JointPart0At96 right22JointPart0At120

private theorem right22JointPart0At144Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 144 48 = true :=
  @audit_join _ 144 24 24 right22JointPart0At144 right22JointPart0At168

private theorem right22JointPart0At192Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 192 48 = true :=
  @audit_join _ 192 24 24 right22JointPart0At192 right22JointPart0At216

private theorem right22JointPart0At240Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 240 48 = true :=
  @audit_join _ 240 24 24 right22JointPart0At240 right22JointPart0At264

private theorem right22JointPart0At288Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 288 48 = true :=
  @audit_join _ 288 24 24 right22JointPart0At288 right22JointPart0At312

private theorem right22JointPart0At336Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 336 48 = true :=
  @audit_join _ 336 24 24 right22JointPart0At336 right22JointPart0At360

private theorem right22JointPart0At384Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 384 48 = true :=
  @audit_join _ 384 24 24 right22JointPart0At384 right22JointPart0At408

private theorem right22JointPart0At432Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 432 48 = true :=
  @audit_join _ 432 24 24 right22JointPart0At432 right22JointPart0At456

private theorem right22JointPart0At0Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right22JointPart0At0Count48 right22JointPart0At48Count48

private theorem right22JointPart0At96Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 96 96 = true :=
  @audit_join _ 96 48 48 right22JointPart0At96Count48 right22JointPart0At144Count48

private theorem right22JointPart0At192Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 192 96 = true :=
  @audit_join _ 192 48 48 right22JointPart0At192Count48 right22JointPart0At240Count48

private theorem right22JointPart0At288Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 288 96 = true :=
  @audit_join _ 288 48 48 right22JointPart0At288Count48 right22JointPart0At336Count48

private theorem right22JointPart0At384Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 384 96 = true :=
  @audit_join _ 384 48 48 right22JointPart0At384Count48 right22JointPart0At432Count48

private theorem right22JointPart0At0Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right22JointPart0At0Count96 right22JointPart0At96Count96

private theorem right22JointPart0At192Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 192 192 = true :=
  @audit_join _ 192 96 96 right22JointPart0At192Count96 right22JointPart0At288Count96

private theorem right22JointPart0At384Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 384 120 = true :=
  @audit_join _ 384 96 24 right22JointPart0At384Count96 right22JointPart0At480

private theorem right22JointPart0At0Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 384 = true :=
  @audit_join _ 0 192 192 right22JointPart0At0Count192 right22JointPart0At192Count192

theorem right22JointPart0 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 504 = true :=
  @audit_join _ 0 384 120 right22JointPart0At0Count384 right22JointPart0At384Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right22JointPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22JointPart1At504 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 504 24 = true := by decide +kernel

private theorem right22JointPart1At528 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 528 24 = true := by decide +kernel

private theorem right22JointPart1At552 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 552 24 = true := by decide +kernel

private theorem right22JointPart1At576 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 576 24 = true := by decide +kernel

private theorem right22JointPart1At600 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 600 24 = true := by decide +kernel

private theorem right22JointPart1At624 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 624 24 = true := by decide +kernel

private theorem right22JointPart1At648 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 648 24 = true := by decide +kernel

private theorem right22JointPart1At672 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 672 24 = true := by decide +kernel

private theorem right22JointPart1At696 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 696 24 = true := by decide +kernel

private theorem right22JointPart1At720 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 720 24 = true := by decide +kernel

private theorem right22JointPart1At744 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 744 24 = true := by decide +kernel

private theorem right22JointPart1At768 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 768 24 = true := by decide +kernel

private theorem right22JointPart1At792 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 792 24 = true := by decide +kernel

private theorem right22JointPart1At816 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 816 24 = true := by decide +kernel

private theorem right22JointPart1At840 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 840 24 = true := by decide +kernel

private theorem right22JointPart1At864 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 864 24 = true := by decide +kernel

private theorem right22JointPart1At888 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 888 24 = true := by decide +kernel

private theorem right22JointPart1At912 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 912 24 = true := by decide +kernel

private theorem right22JointPart1At936 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 936 24 = true := by decide +kernel

private theorem right22JointPart1At960 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 960 24 = true := by decide +kernel

private theorem right22JointPart1At984 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 984 24 = true := by decide +kernel

private theorem right22JointPart1At504Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 504 48 = true :=
  @audit_join _ 504 24 24 right22JointPart1At504 right22JointPart1At528

private theorem right22JointPart1At552Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 552 48 = true :=
  @audit_join _ 552 24 24 right22JointPart1At552 right22JointPart1At576

private theorem right22JointPart1At600Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 600 48 = true :=
  @audit_join _ 600 24 24 right22JointPart1At600 right22JointPart1At624

private theorem right22JointPart1At648Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 648 48 = true :=
  @audit_join _ 648 24 24 right22JointPart1At648 right22JointPart1At672

private theorem right22JointPart1At696Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 696 48 = true :=
  @audit_join _ 696 24 24 right22JointPart1At696 right22JointPart1At720

private theorem right22JointPart1At744Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 744 48 = true :=
  @audit_join _ 744 24 24 right22JointPart1At744 right22JointPart1At768

private theorem right22JointPart1At792Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 792 48 = true :=
  @audit_join _ 792 24 24 right22JointPart1At792 right22JointPart1At816

private theorem right22JointPart1At840Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 840 48 = true :=
  @audit_join _ 840 24 24 right22JointPart1At840 right22JointPart1At864

private theorem right22JointPart1At888Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 888 48 = true :=
  @audit_join _ 888 24 24 right22JointPart1At888 right22JointPart1At912

private theorem right22JointPart1At936Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 936 48 = true :=
  @audit_join _ 936 24 24 right22JointPart1At936 right22JointPart1At960

private theorem right22JointPart1At504Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 504 96 = true :=
  @audit_join _ 504 48 48 right22JointPart1At504Count48 right22JointPart1At552Count48

private theorem right22JointPart1At600Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 600 96 = true :=
  @audit_join _ 600 48 48 right22JointPart1At600Count48 right22JointPart1At648Count48

private theorem right22JointPart1At696Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 696 96 = true :=
  @audit_join _ 696 48 48 right22JointPart1At696Count48 right22JointPart1At744Count48

private theorem right22JointPart1At792Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 792 96 = true :=
  @audit_join _ 792 48 48 right22JointPart1At792Count48 right22JointPart1At840Count48

private theorem right22JointPart1At888Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 888 96 = true :=
  @audit_join _ 888 48 48 right22JointPart1At888Count48 right22JointPart1At936Count48

private theorem right22JointPart1At504Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 504 192 = true :=
  @audit_join _ 504 96 96 right22JointPart1At504Count96 right22JointPart1At600Count96

private theorem right22JointPart1At696Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 696 192 = true :=
  @audit_join _ 696 96 96 right22JointPart1At696Count96 right22JointPart1At792Count96

private theorem right22JointPart1At888Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 888 120 = true :=
  @audit_join _ 888 96 24 right22JointPart1At888Count96 right22JointPart1At984

private theorem right22JointPart1At504Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 504 384 = true :=
  @audit_join _ 504 192 192 right22JointPart1At504Count192 right22JointPart1At696Count192

theorem right22JointPart1 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 504 504 = true :=
  @audit_join _ 504 384 120 right22JointPart1At504Count384 right22JointPart1At888Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right22JointPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22JointPart2At1008 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 24 = true := by decide +kernel

private theorem right22JointPart2At1032 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1032 24 = true := by decide +kernel

private theorem right22JointPart2At1056 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1056 24 = true := by decide +kernel

private theorem right22JointPart2At1080 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1080 24 = true := by decide +kernel

private theorem right22JointPart2At1104 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1104 24 = true := by decide +kernel

private theorem right22JointPart2At1128 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1128 24 = true := by decide +kernel

private theorem right22JointPart2At1152 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1152 24 = true := by decide +kernel

private theorem right22JointPart2At1176 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1176 24 = true := by decide +kernel

private theorem right22JointPart2At1200 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1200 24 = true := by decide +kernel

private theorem right22JointPart2At1224 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1224 24 = true := by decide +kernel

private theorem right22JointPart2At1248 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1248 24 = true := by decide +kernel

private theorem right22JointPart2At1272 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1272 24 = true := by decide +kernel

private theorem right22JointPart2At1296 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1296 24 = true := by decide +kernel

private theorem right22JointPart2At1320 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1320 24 = true := by decide +kernel

private theorem right22JointPart2At1344 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1344 24 = true := by decide +kernel

private theorem right22JointPart2At1368 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1368 24 = true := by decide +kernel

private theorem right22JointPart2At1392 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1392 24 = true := by decide +kernel

private theorem right22JointPart2At1416 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1416 24 = true := by decide +kernel

private theorem right22JointPart2At1440 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1440 24 = true := by decide +kernel

private theorem right22JointPart2At1464 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1464 24 = true := by decide +kernel

private theorem right22JointPart2At1488 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1488 24 = true := by decide +kernel

private theorem right22JointPart2At1008Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 48 = true :=
  @audit_join _ 1008 24 24 right22JointPart2At1008 right22JointPart2At1032

private theorem right22JointPart2At1056Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1056 48 = true :=
  @audit_join _ 1056 24 24 right22JointPart2At1056 right22JointPart2At1080

private theorem right22JointPart2At1104Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1104 48 = true :=
  @audit_join _ 1104 24 24 right22JointPart2At1104 right22JointPart2At1128

private theorem right22JointPart2At1152Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1152 48 = true :=
  @audit_join _ 1152 24 24 right22JointPart2At1152 right22JointPart2At1176

private theorem right22JointPart2At1200Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1200 48 = true :=
  @audit_join _ 1200 24 24 right22JointPart2At1200 right22JointPart2At1224

private theorem right22JointPart2At1248Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1248 48 = true :=
  @audit_join _ 1248 24 24 right22JointPart2At1248 right22JointPart2At1272

private theorem right22JointPart2At1296Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1296 48 = true :=
  @audit_join _ 1296 24 24 right22JointPart2At1296 right22JointPart2At1320

private theorem right22JointPart2At1344Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1344 48 = true :=
  @audit_join _ 1344 24 24 right22JointPart2At1344 right22JointPart2At1368

private theorem right22JointPart2At1392Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1392 48 = true :=
  @audit_join _ 1392 24 24 right22JointPart2At1392 right22JointPart2At1416

private theorem right22JointPart2At1440Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1440 48 = true :=
  @audit_join _ 1440 24 24 right22JointPart2At1440 right22JointPart2At1464

private theorem right22JointPart2At1008Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 96 = true :=
  @audit_join _ 1008 48 48 right22JointPart2At1008Count48 right22JointPart2At1056Count48

private theorem right22JointPart2At1104Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1104 96 = true :=
  @audit_join _ 1104 48 48 right22JointPart2At1104Count48 right22JointPart2At1152Count48

private theorem right22JointPart2At1200Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1200 96 = true :=
  @audit_join _ 1200 48 48 right22JointPart2At1200Count48 right22JointPart2At1248Count48

private theorem right22JointPart2At1296Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1296 96 = true :=
  @audit_join _ 1296 48 48 right22JointPart2At1296Count48 right22JointPart2At1344Count48

private theorem right22JointPart2At1392Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1392 96 = true :=
  @audit_join _ 1392 48 48 right22JointPart2At1392Count48 right22JointPart2At1440Count48

private theorem right22JointPart2At1008Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 192 = true :=
  @audit_join _ 1008 96 96 right22JointPart2At1008Count96 right22JointPart2At1104Count96

private theorem right22JointPart2At1200Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1200 192 = true :=
  @audit_join _ 1200 96 96 right22JointPart2At1200Count96 right22JointPart2At1296Count96

private theorem right22JointPart2At1392Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1392 120 = true :=
  @audit_join _ 1392 96 24 right22JointPart2At1392Count96 right22JointPart2At1488

private theorem right22JointPart2At1008Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 384 = true :=
  @audit_join _ 1008 192 192 right22JointPart2At1008Count192 right22JointPart2At1200Count192

theorem right22JointPart2 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 504 = true :=
  @audit_join _ 1008 384 120 right22JointPart2At1008Count384 right22JointPart2At1392Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right22JointPart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22JointPart3At1512 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1512 24 = true := by decide +kernel

private theorem right22JointPart3At1536 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1536 24 = true := by decide +kernel

private theorem right22JointPart3At1560 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1560 24 = true := by decide +kernel

private theorem right22JointPart3At1584 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1584 24 = true := by decide +kernel

private theorem right22JointPart3At1608 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1608 24 = true := by decide +kernel

private theorem right22JointPart3At1632 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1632 24 = true := by decide +kernel

private theorem right22JointPart3At1656 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1656 24 = true := by decide +kernel

private theorem right22JointPart3At1680 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1680 24 = true := by decide +kernel

private theorem right22JointPart3At1704 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1704 24 = true := by decide +kernel

private theorem right22JointPart3At1728 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1728 24 = true := by decide +kernel

private theorem right22JointPart3At1752 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1752 24 = true := by decide +kernel

private theorem right22JointPart3At1776 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1776 24 = true := by decide +kernel

private theorem right22JointPart3At1800 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1800 24 = true := by decide +kernel

private theorem right22JointPart3At1824 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1824 24 = true := by decide +kernel

private theorem right22JointPart3At1848 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1848 24 = true := by decide +kernel

private theorem right22JointPart3At1872 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1872 24 = true := by decide +kernel

private theorem right22JointPart3At1896 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1896 24 = true := by decide +kernel

private theorem right22JointPart3At1920 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1920 24 = true := by decide +kernel

private theorem right22JointPart3At1944 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1944 24 = true := by decide +kernel

private theorem right22JointPart3At1968 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1968 24 = true := by decide +kernel

private theorem right22JointPart3At1992 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1992 24 = true := by decide +kernel

private theorem right22JointPart3At1512Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1512 48 = true :=
  @audit_join _ 1512 24 24 right22JointPart3At1512 right22JointPart3At1536

private theorem right22JointPart3At1560Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1560 48 = true :=
  @audit_join _ 1560 24 24 right22JointPart3At1560 right22JointPart3At1584

private theorem right22JointPart3At1608Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1608 48 = true :=
  @audit_join _ 1608 24 24 right22JointPart3At1608 right22JointPart3At1632

private theorem right22JointPart3At1656Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1656 48 = true :=
  @audit_join _ 1656 24 24 right22JointPart3At1656 right22JointPart3At1680

private theorem right22JointPart3At1704Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1704 48 = true :=
  @audit_join _ 1704 24 24 right22JointPart3At1704 right22JointPart3At1728

private theorem right22JointPart3At1752Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1752 48 = true :=
  @audit_join _ 1752 24 24 right22JointPart3At1752 right22JointPart3At1776

private theorem right22JointPart3At1800Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1800 48 = true :=
  @audit_join _ 1800 24 24 right22JointPart3At1800 right22JointPart3At1824

private theorem right22JointPart3At1848Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1848 48 = true :=
  @audit_join _ 1848 24 24 right22JointPart3At1848 right22JointPart3At1872

private theorem right22JointPart3At1896Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1896 48 = true :=
  @audit_join _ 1896 24 24 right22JointPart3At1896 right22JointPart3At1920

private theorem right22JointPart3At1944Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1944 48 = true :=
  @audit_join _ 1944 24 24 right22JointPart3At1944 right22JointPart3At1968

private theorem right22JointPart3At1512Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1512 96 = true :=
  @audit_join _ 1512 48 48 right22JointPart3At1512Count48 right22JointPart3At1560Count48

private theorem right22JointPart3At1608Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1608 96 = true :=
  @audit_join _ 1608 48 48 right22JointPart3At1608Count48 right22JointPart3At1656Count48

private theorem right22JointPart3At1704Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1704 96 = true :=
  @audit_join _ 1704 48 48 right22JointPart3At1704Count48 right22JointPart3At1752Count48

private theorem right22JointPart3At1800Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1800 96 = true :=
  @audit_join _ 1800 48 48 right22JointPart3At1800Count48 right22JointPart3At1848Count48

private theorem right22JointPart3At1896Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1896 96 = true :=
  @audit_join _ 1896 48 48 right22JointPart3At1896Count48 right22JointPart3At1944Count48

private theorem right22JointPart3At1512Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1512 192 = true :=
  @audit_join _ 1512 96 96 right22JointPart3At1512Count96 right22JointPart3At1608Count96

private theorem right22JointPart3At1704Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1704 192 = true :=
  @audit_join _ 1704 96 96 right22JointPart3At1704Count96 right22JointPart3At1800Count96

private theorem right22JointPart3At1896Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1896 120 = true :=
  @audit_join _ 1896 96 24 right22JointPart3At1896Count96 right22JointPart3At1992

private theorem right22JointPart3At1512Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1512 384 = true :=
  @audit_join _ 1512 192 192 right22JointPart3At1512Count192 right22JointPart3At1704Count192

theorem right22JointPart3 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1512 504 = true :=
  @audit_join _ 1512 384 120 right22JointPart3At1512Count384 right22JointPart3At1896Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
