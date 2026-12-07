-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Right20JointPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right20

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right20JointPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right20JointPart0At0 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 24 = true := by decide +kernel

private theorem right20JointPart0At24 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 24 24 = true := by decide +kernel

private theorem right20JointPart0At48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 48 24 = true := by decide +kernel

private theorem right20JointPart0At72 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 72 24 = true := by decide +kernel

private theorem right20JointPart0At96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 96 24 = true := by decide +kernel

private theorem right20JointPart0At120 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 120 24 = true := by decide +kernel

private theorem right20JointPart0At144 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 144 24 = true := by decide +kernel

private theorem right20JointPart0At168 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 168 24 = true := by decide +kernel

private theorem right20JointPart0At192 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 192 24 = true := by decide +kernel

private theorem right20JointPart0At216 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 216 24 = true := by decide +kernel

private theorem right20JointPart0At240 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 240 24 = true := by decide +kernel

private theorem right20JointPart0At264 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 264 24 = true := by decide +kernel

private theorem right20JointPart0At288 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 288 24 = true := by decide +kernel

private theorem right20JointPart0At312 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 312 24 = true := by decide +kernel

private theorem right20JointPart0At336 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 336 24 = true := by decide +kernel

private theorem right20JointPart0At360 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 360 24 = true := by decide +kernel

private theorem right20JointPart0At384 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 384 24 = true := by decide +kernel

private theorem right20JointPart0At408 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 408 24 = true := by decide +kernel

private theorem right20JointPart0At432 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 432 24 = true := by decide +kernel

private theorem right20JointPart0At456 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 456 24 = true := by decide +kernel

private theorem right20JointPart0At480 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 480 24 = true := by decide +kernel

private theorem right20JointPart0At0Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right20JointPart0At0 right20JointPart0At24

private theorem right20JointPart0At48Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right20JointPart0At48 right20JointPart0At72

private theorem right20JointPart0At96Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right20JointPart0At96 right20JointPart0At120

private theorem right20JointPart0At144Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 144 48 = true :=
  @audit_join _ 144 24 24 right20JointPart0At144 right20JointPart0At168

private theorem right20JointPart0At192Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 192 48 = true :=
  @audit_join _ 192 24 24 right20JointPart0At192 right20JointPart0At216

private theorem right20JointPart0At240Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 240 48 = true :=
  @audit_join _ 240 24 24 right20JointPart0At240 right20JointPart0At264

private theorem right20JointPart0At288Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 288 48 = true :=
  @audit_join _ 288 24 24 right20JointPart0At288 right20JointPart0At312

private theorem right20JointPart0At336Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 336 48 = true :=
  @audit_join _ 336 24 24 right20JointPart0At336 right20JointPart0At360

private theorem right20JointPart0At384Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 384 48 = true :=
  @audit_join _ 384 24 24 right20JointPart0At384 right20JointPart0At408

private theorem right20JointPart0At432Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 432 48 = true :=
  @audit_join _ 432 24 24 right20JointPart0At432 right20JointPart0At456

private theorem right20JointPart0At0Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right20JointPart0At0Count48 right20JointPart0At48Count48

private theorem right20JointPart0At96Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 96 96 = true :=
  @audit_join _ 96 48 48 right20JointPart0At96Count48 right20JointPart0At144Count48

private theorem right20JointPart0At192Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 192 96 = true :=
  @audit_join _ 192 48 48 right20JointPart0At192Count48 right20JointPart0At240Count48

private theorem right20JointPart0At288Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 288 96 = true :=
  @audit_join _ 288 48 48 right20JointPart0At288Count48 right20JointPart0At336Count48

private theorem right20JointPart0At384Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 384 96 = true :=
  @audit_join _ 384 48 48 right20JointPart0At384Count48 right20JointPart0At432Count48

private theorem right20JointPart0At0Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right20JointPart0At0Count96 right20JointPart0At96Count96

private theorem right20JointPart0At192Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 192 192 = true :=
  @audit_join _ 192 96 96 right20JointPart0At192Count96 right20JointPart0At288Count96

private theorem right20JointPart0At384Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 384 120 = true :=
  @audit_join _ 384 96 24 right20JointPart0At384Count96 right20JointPart0At480

private theorem right20JointPart0At0Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 384 = true :=
  @audit_join _ 0 192 192 right20JointPart0At0Count192 right20JointPart0At192Count192

theorem right20JointPart0 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 504 = true :=
  @audit_join _ 0 384 120 right20JointPart0At0Count384 right20JointPart0At384Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right20JointPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right20JointPart1At504 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 504 24 = true := by decide +kernel

private theorem right20JointPart1At528 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 528 24 = true := by decide +kernel

private theorem right20JointPart1At552 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 552 24 = true := by decide +kernel

private theorem right20JointPart1At576 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 576 24 = true := by decide +kernel

private theorem right20JointPart1At600 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 600 24 = true := by decide +kernel

private theorem right20JointPart1At624 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 624 24 = true := by decide +kernel

private theorem right20JointPart1At648 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 648 24 = true := by decide +kernel

private theorem right20JointPart1At672 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 672 24 = true := by decide +kernel

private theorem right20JointPart1At696 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 696 24 = true := by decide +kernel

private theorem right20JointPart1At720 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 720 24 = true := by decide +kernel

private theorem right20JointPart1At744 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 744 24 = true := by decide +kernel

private theorem right20JointPart1At768 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 768 24 = true := by decide +kernel

private theorem right20JointPart1At792 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 792 24 = true := by decide +kernel

private theorem right20JointPart1At816 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 816 24 = true := by decide +kernel

private theorem right20JointPart1At840 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 840 24 = true := by decide +kernel

private theorem right20JointPart1At864 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 864 24 = true := by decide +kernel

private theorem right20JointPart1At888 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 888 24 = true := by decide +kernel

private theorem right20JointPart1At912 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 912 24 = true := by decide +kernel

private theorem right20JointPart1At936 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 936 24 = true := by decide +kernel

private theorem right20JointPart1At960 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 960 24 = true := by decide +kernel

private theorem right20JointPart1At984 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 984 24 = true := by decide +kernel

private theorem right20JointPart1At504Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 504 48 = true :=
  @audit_join _ 504 24 24 right20JointPart1At504 right20JointPart1At528

private theorem right20JointPart1At552Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 552 48 = true :=
  @audit_join _ 552 24 24 right20JointPart1At552 right20JointPart1At576

private theorem right20JointPart1At600Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 600 48 = true :=
  @audit_join _ 600 24 24 right20JointPart1At600 right20JointPart1At624

private theorem right20JointPart1At648Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 648 48 = true :=
  @audit_join _ 648 24 24 right20JointPart1At648 right20JointPart1At672

private theorem right20JointPart1At696Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 696 48 = true :=
  @audit_join _ 696 24 24 right20JointPart1At696 right20JointPart1At720

private theorem right20JointPart1At744Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 744 48 = true :=
  @audit_join _ 744 24 24 right20JointPart1At744 right20JointPart1At768

private theorem right20JointPart1At792Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 792 48 = true :=
  @audit_join _ 792 24 24 right20JointPart1At792 right20JointPart1At816

private theorem right20JointPart1At840Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 840 48 = true :=
  @audit_join _ 840 24 24 right20JointPart1At840 right20JointPart1At864

private theorem right20JointPart1At888Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 888 48 = true :=
  @audit_join _ 888 24 24 right20JointPart1At888 right20JointPart1At912

private theorem right20JointPart1At936Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 936 48 = true :=
  @audit_join _ 936 24 24 right20JointPart1At936 right20JointPart1At960

private theorem right20JointPart1At504Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 504 96 = true :=
  @audit_join _ 504 48 48 right20JointPart1At504Count48 right20JointPart1At552Count48

private theorem right20JointPart1At600Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 600 96 = true :=
  @audit_join _ 600 48 48 right20JointPart1At600Count48 right20JointPart1At648Count48

private theorem right20JointPart1At696Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 696 96 = true :=
  @audit_join _ 696 48 48 right20JointPart1At696Count48 right20JointPart1At744Count48

private theorem right20JointPart1At792Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 792 96 = true :=
  @audit_join _ 792 48 48 right20JointPart1At792Count48 right20JointPart1At840Count48

private theorem right20JointPart1At888Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 888 96 = true :=
  @audit_join _ 888 48 48 right20JointPart1At888Count48 right20JointPart1At936Count48

private theorem right20JointPart1At504Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 504 192 = true :=
  @audit_join _ 504 96 96 right20JointPart1At504Count96 right20JointPart1At600Count96

private theorem right20JointPart1At696Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 696 192 = true :=
  @audit_join _ 696 96 96 right20JointPart1At696Count96 right20JointPart1At792Count96

private theorem right20JointPart1At888Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 888 120 = true :=
  @audit_join _ 888 96 24 right20JointPart1At888Count96 right20JointPart1At984

private theorem right20JointPart1At504Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 504 384 = true :=
  @audit_join _ 504 192 192 right20JointPart1At504Count192 right20JointPart1At696Count192

theorem right20JointPart1 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 504 504 = true :=
  @audit_join _ 504 384 120 right20JointPart1At504Count384 right20JointPart1At888Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right20JointPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right20JointPart2At1008 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1008 24 = true := by decide +kernel

private theorem right20JointPart2At1032 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1032 24 = true := by decide +kernel

private theorem right20JointPart2At1056 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1056 24 = true := by decide +kernel

private theorem right20JointPart2At1080 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1080 24 = true := by decide +kernel

private theorem right20JointPart2At1104 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1104 9 = true := by decide +kernel

private theorem right20JointPart2At1008Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1008 48 = true :=
  @audit_join _ 1008 24 24 right20JointPart2At1008 right20JointPart2At1032

private theorem right20JointPart2At1056Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1056 48 = true :=
  @audit_join _ 1056 24 24 right20JointPart2At1056 right20JointPart2At1080

private theorem right20JointPart2At1008Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1008 96 = true :=
  @audit_join _ 1008 48 48 right20JointPart2At1008Count48 right20JointPart2At1056Count48

theorem right20JointPart2 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 1008 105 = true :=
  @audit_join _ 1008 96 9 right20JointPart2At1008Count96 right20JointPart2At1104

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
