-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Right19JointPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right19

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right19JointPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right19JointPart0At0 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 24 = true := by decide +kernel

private theorem right19JointPart0At24 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 24 24 = true := by decide +kernel

private theorem right19JointPart0At48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 48 24 = true := by decide +kernel

private theorem right19JointPart0At72 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 72 24 = true := by decide +kernel

private theorem right19JointPart0At96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 96 24 = true := by decide +kernel

private theorem right19JointPart0At120 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 120 24 = true := by decide +kernel

private theorem right19JointPart0At144 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 144 24 = true := by decide +kernel

private theorem right19JointPart0At168 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 168 24 = true := by decide +kernel

private theorem right19JointPart0At192 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 192 24 = true := by decide +kernel

private theorem right19JointPart0At216 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 216 24 = true := by decide +kernel

private theorem right19JointPart0At240 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 240 24 = true := by decide +kernel

private theorem right19JointPart0At264 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 264 24 = true := by decide +kernel

private theorem right19JointPart0At288 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 288 24 = true := by decide +kernel

private theorem right19JointPart0At312 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 312 24 = true := by decide +kernel

private theorem right19JointPart0At336 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 336 24 = true := by decide +kernel

private theorem right19JointPart0At360 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 360 24 = true := by decide +kernel

private theorem right19JointPart0At384 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 384 24 = true := by decide +kernel

private theorem right19JointPart0At408 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 408 24 = true := by decide +kernel

private theorem right19JointPart0At432 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 432 24 = true := by decide +kernel

private theorem right19JointPart0At456 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 456 24 = true := by decide +kernel

private theorem right19JointPart0At480 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 480 24 = true := by decide +kernel

private theorem right19JointPart0At0Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right19JointPart0At0 right19JointPart0At24

private theorem right19JointPart0At48Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right19JointPart0At48 right19JointPart0At72

private theorem right19JointPart0At96Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right19JointPart0At96 right19JointPart0At120

private theorem right19JointPart0At144Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 144 48 = true :=
  @audit_join _ 144 24 24 right19JointPart0At144 right19JointPart0At168

private theorem right19JointPart0At192Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 192 48 = true :=
  @audit_join _ 192 24 24 right19JointPart0At192 right19JointPart0At216

private theorem right19JointPart0At240Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 240 48 = true :=
  @audit_join _ 240 24 24 right19JointPart0At240 right19JointPart0At264

private theorem right19JointPart0At288Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 288 48 = true :=
  @audit_join _ 288 24 24 right19JointPart0At288 right19JointPart0At312

private theorem right19JointPart0At336Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 336 48 = true :=
  @audit_join _ 336 24 24 right19JointPart0At336 right19JointPart0At360

private theorem right19JointPart0At384Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 384 48 = true :=
  @audit_join _ 384 24 24 right19JointPart0At384 right19JointPart0At408

private theorem right19JointPart0At432Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 432 48 = true :=
  @audit_join _ 432 24 24 right19JointPart0At432 right19JointPart0At456

private theorem right19JointPart0At0Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right19JointPart0At0Count48 right19JointPart0At48Count48

private theorem right19JointPart0At96Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 96 96 = true :=
  @audit_join _ 96 48 48 right19JointPart0At96Count48 right19JointPart0At144Count48

private theorem right19JointPart0At192Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 192 96 = true :=
  @audit_join _ 192 48 48 right19JointPart0At192Count48 right19JointPart0At240Count48

private theorem right19JointPart0At288Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 288 96 = true :=
  @audit_join _ 288 48 48 right19JointPart0At288Count48 right19JointPart0At336Count48

private theorem right19JointPart0At384Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 384 96 = true :=
  @audit_join _ 384 48 48 right19JointPart0At384Count48 right19JointPart0At432Count48

private theorem right19JointPart0At0Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right19JointPart0At0Count96 right19JointPart0At96Count96

private theorem right19JointPart0At192Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 192 192 = true :=
  @audit_join _ 192 96 96 right19JointPart0At192Count96 right19JointPart0At288Count96

private theorem right19JointPart0At384Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 384 120 = true :=
  @audit_join _ 384 96 24 right19JointPart0At384Count96 right19JointPart0At480

private theorem right19JointPart0At0Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 384 = true :=
  @audit_join _ 0 192 192 right19JointPart0At0Count192 right19JointPart0At192Count192

theorem right19JointPart0 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 504 = true :=
  @audit_join _ 0 384 120 right19JointPart0At0Count384 right19JointPart0At384Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right19JointPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right19JointPart1At504 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 504 24 = true := by decide +kernel

private theorem right19JointPart1At528 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 528 24 = true := by decide +kernel

private theorem right19JointPart1At552 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 552 24 = true := by decide +kernel

private theorem right19JointPart1At576 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 576 24 = true := by decide +kernel

private theorem right19JointPart1At600 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 600 24 = true := by decide +kernel

private theorem right19JointPart1At624 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 624 24 = true := by decide +kernel

private theorem right19JointPart1At648 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 648 24 = true := by decide +kernel

private theorem right19JointPart1At672 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 672 24 = true := by decide +kernel

private theorem right19JointPart1At696 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 696 24 = true := by decide +kernel

private theorem right19JointPart1At720 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 720 24 = true := by decide +kernel

private theorem right19JointPart1At744 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 744 24 = true := by decide +kernel

private theorem right19JointPart1At768 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 768 24 = true := by decide +kernel

private theorem right19JointPart1At792 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 792 24 = true := by decide +kernel

private theorem right19JointPart1At816 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 816 24 = true := by decide +kernel

private theorem right19JointPart1At840 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 840 24 = true := by decide +kernel

private theorem right19JointPart1At864 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 864 24 = true := by decide +kernel

private theorem right19JointPart1At888 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 888 24 = true := by decide +kernel

private theorem right19JointPart1At912 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 912 24 = true := by decide +kernel

private theorem right19JointPart1At936 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 936 24 = true := by decide +kernel

private theorem right19JointPart1At960 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 960 24 = true := by decide +kernel

private theorem right19JointPart1At984 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 984 24 = true := by decide +kernel

private theorem right19JointPart1At504Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 504 48 = true :=
  @audit_join _ 504 24 24 right19JointPart1At504 right19JointPart1At528

private theorem right19JointPart1At552Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 552 48 = true :=
  @audit_join _ 552 24 24 right19JointPart1At552 right19JointPart1At576

private theorem right19JointPart1At600Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 600 48 = true :=
  @audit_join _ 600 24 24 right19JointPart1At600 right19JointPart1At624

private theorem right19JointPart1At648Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 648 48 = true :=
  @audit_join _ 648 24 24 right19JointPart1At648 right19JointPart1At672

private theorem right19JointPart1At696Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 696 48 = true :=
  @audit_join _ 696 24 24 right19JointPart1At696 right19JointPart1At720

private theorem right19JointPart1At744Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 744 48 = true :=
  @audit_join _ 744 24 24 right19JointPart1At744 right19JointPart1At768

private theorem right19JointPart1At792Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 792 48 = true :=
  @audit_join _ 792 24 24 right19JointPart1At792 right19JointPart1At816

private theorem right19JointPart1At840Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 840 48 = true :=
  @audit_join _ 840 24 24 right19JointPart1At840 right19JointPart1At864

private theorem right19JointPart1At888Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 888 48 = true :=
  @audit_join _ 888 24 24 right19JointPart1At888 right19JointPart1At912

private theorem right19JointPart1At936Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 936 48 = true :=
  @audit_join _ 936 24 24 right19JointPart1At936 right19JointPart1At960

private theorem right19JointPart1At504Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 504 96 = true :=
  @audit_join _ 504 48 48 right19JointPart1At504Count48 right19JointPart1At552Count48

private theorem right19JointPart1At600Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 600 96 = true :=
  @audit_join _ 600 48 48 right19JointPart1At600Count48 right19JointPart1At648Count48

private theorem right19JointPart1At696Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 696 96 = true :=
  @audit_join _ 696 48 48 right19JointPart1At696Count48 right19JointPart1At744Count48

private theorem right19JointPart1At792Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 792 96 = true :=
  @audit_join _ 792 48 48 right19JointPart1At792Count48 right19JointPart1At840Count48

private theorem right19JointPart1At888Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 888 96 = true :=
  @audit_join _ 888 48 48 right19JointPart1At888Count48 right19JointPart1At936Count48

private theorem right19JointPart1At504Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 504 192 = true :=
  @audit_join _ 504 96 96 right19JointPart1At504Count96 right19JointPart1At600Count96

private theorem right19JointPart1At696Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 696 192 = true :=
  @audit_join _ 696 96 96 right19JointPart1At696Count96 right19JointPart1At792Count96

private theorem right19JointPart1At888Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 888 120 = true :=
  @audit_join _ 888 96 24 right19JointPart1At888Count96 right19JointPart1At984

private theorem right19JointPart1At504Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 504 384 = true :=
  @audit_join _ 504 192 192 right19JointPart1At504Count192 right19JointPart1At696Count192

theorem right19JointPart1 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 504 504 = true :=
  @audit_join _ 504 384 120 right19JointPart1At504Count384 right19JointPart1At888Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right19JointPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right19JointPart2At1008 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1008 24 = true := by decide +kernel

private theorem right19JointPart2At1032 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1032 24 = true := by decide +kernel

private theorem right19JointPart2At1056 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1056 24 = true := by decide +kernel

private theorem right19JointPart2At1080 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1080 24 = true := by decide +kernel

private theorem right19JointPart2At1104 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1104 24 = true := by decide +kernel

private theorem right19JointPart2At1128 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1128 24 = true := by decide +kernel

private theorem right19JointPart2At1152 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1152 24 = true := by decide +kernel

private theorem right19JointPart2At1176 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1176 24 = true := by decide +kernel

private theorem right19JointPart2At1200 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1200 24 = true := by decide +kernel

private theorem right19JointPart2At1224 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1224 24 = true := by decide +kernel

private theorem right19JointPart2At1248 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1248 24 = true := by decide +kernel

private theorem right19JointPart2At1272 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1272 24 = true := by decide +kernel

private theorem right19JointPart2At1296 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1296 22 = true := by decide +kernel

private theorem right19JointPart2At1008Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1008 48 = true :=
  @audit_join _ 1008 24 24 right19JointPart2At1008 right19JointPart2At1032

private theorem right19JointPart2At1056Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1056 48 = true :=
  @audit_join _ 1056 24 24 right19JointPart2At1056 right19JointPart2At1080

private theorem right19JointPart2At1104Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1104 48 = true :=
  @audit_join _ 1104 24 24 right19JointPart2At1104 right19JointPart2At1128

private theorem right19JointPart2At1152Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1152 48 = true :=
  @audit_join _ 1152 24 24 right19JointPart2At1152 right19JointPart2At1176

private theorem right19JointPart2At1200Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1200 48 = true :=
  @audit_join _ 1200 24 24 right19JointPart2At1200 right19JointPart2At1224

private theorem right19JointPart2At1248Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1248 48 = true :=
  @audit_join _ 1248 24 24 right19JointPart2At1248 right19JointPart2At1272

private theorem right19JointPart2At1008Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1008 96 = true :=
  @audit_join _ 1008 48 48 right19JointPart2At1008Count48 right19JointPart2At1056Count48

private theorem right19JointPart2At1104Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1104 96 = true :=
  @audit_join _ 1104 48 48 right19JointPart2At1104Count48 right19JointPart2At1152Count48

private theorem right19JointPart2At1200Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1200 96 = true :=
  @audit_join _ 1200 48 48 right19JointPart2At1200Count48 right19JointPart2At1248Count48

private theorem right19JointPart2At1008Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1008 192 = true :=
  @audit_join _ 1008 96 96 right19JointPart2At1008Count96 right19JointPart2At1104Count96

private theorem right19JointPart2At1200Count118 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1200 118 = true :=
  @audit_join _ 1200 96 22 right19JointPart2At1200Count96 right19JointPart2At1296

theorem right19JointPart2 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 1008 310 = true :=
  @audit_join _ 1008 192 118 right19JointPart2At1008Count192 right19JointPart2At1200Count118

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
