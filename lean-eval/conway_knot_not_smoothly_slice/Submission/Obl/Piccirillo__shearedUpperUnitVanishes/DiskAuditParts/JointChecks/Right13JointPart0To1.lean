-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Right13JointPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right13

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right13JointPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right13JointPart0At0 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 24 = true := by decide +kernel

private theorem right13JointPart0At24 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 24 24 = true := by decide +kernel

private theorem right13JointPart0At48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 48 24 = true := by decide +kernel

private theorem right13JointPart0At72 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 72 24 = true := by decide +kernel

private theorem right13JointPart0At96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 96 24 = true := by decide +kernel

private theorem right13JointPart0At120 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 120 24 = true := by decide +kernel

private theorem right13JointPart0At144 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 144 24 = true := by decide +kernel

private theorem right13JointPart0At168 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 168 24 = true := by decide +kernel

private theorem right13JointPart0At192 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 192 24 = true := by decide +kernel

private theorem right13JointPart0At216 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 216 24 = true := by decide +kernel

private theorem right13JointPart0At240 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 240 24 = true := by decide +kernel

private theorem right13JointPart0At264 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 264 24 = true := by decide +kernel

private theorem right13JointPart0At288 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 288 24 = true := by decide +kernel

private theorem right13JointPart0At312 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 312 24 = true := by decide +kernel

private theorem right13JointPart0At336 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 336 24 = true := by decide +kernel

private theorem right13JointPart0At360 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 360 24 = true := by decide +kernel

private theorem right13JointPart0At384 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 384 24 = true := by decide +kernel

private theorem right13JointPart0At408 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 408 24 = true := by decide +kernel

private theorem right13JointPart0At432 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 432 24 = true := by decide +kernel

private theorem right13JointPart0At456 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 456 24 = true := by decide +kernel

private theorem right13JointPart0At480 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 480 24 = true := by decide +kernel

private theorem right13JointPart0At0Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right13JointPart0At0 right13JointPart0At24

private theorem right13JointPart0At48Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right13JointPart0At48 right13JointPart0At72

private theorem right13JointPart0At96Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right13JointPart0At96 right13JointPart0At120

private theorem right13JointPart0At144Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 144 48 = true :=
  @audit_join _ 144 24 24 right13JointPart0At144 right13JointPart0At168

private theorem right13JointPart0At192Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 192 48 = true :=
  @audit_join _ 192 24 24 right13JointPart0At192 right13JointPart0At216

private theorem right13JointPart0At240Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 240 48 = true :=
  @audit_join _ 240 24 24 right13JointPart0At240 right13JointPart0At264

private theorem right13JointPart0At288Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 288 48 = true :=
  @audit_join _ 288 24 24 right13JointPart0At288 right13JointPart0At312

private theorem right13JointPart0At336Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 336 48 = true :=
  @audit_join _ 336 24 24 right13JointPart0At336 right13JointPart0At360

private theorem right13JointPart0At384Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 384 48 = true :=
  @audit_join _ 384 24 24 right13JointPart0At384 right13JointPart0At408

private theorem right13JointPart0At432Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 432 48 = true :=
  @audit_join _ 432 24 24 right13JointPart0At432 right13JointPart0At456

private theorem right13JointPart0At0Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right13JointPart0At0Count48 right13JointPart0At48Count48

private theorem right13JointPart0At96Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 96 96 = true :=
  @audit_join _ 96 48 48 right13JointPart0At96Count48 right13JointPart0At144Count48

private theorem right13JointPart0At192Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 192 96 = true :=
  @audit_join _ 192 48 48 right13JointPart0At192Count48 right13JointPart0At240Count48

private theorem right13JointPart0At288Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 288 96 = true :=
  @audit_join _ 288 48 48 right13JointPart0At288Count48 right13JointPart0At336Count48

private theorem right13JointPart0At384Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 384 96 = true :=
  @audit_join _ 384 48 48 right13JointPart0At384Count48 right13JointPart0At432Count48

private theorem right13JointPart0At0Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right13JointPart0At0Count96 right13JointPart0At96Count96

private theorem right13JointPart0At192Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 192 192 = true :=
  @audit_join _ 192 96 96 right13JointPart0At192Count96 right13JointPart0At288Count96

private theorem right13JointPart0At384Count120 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 384 120 = true :=
  @audit_join _ 384 96 24 right13JointPart0At384Count96 right13JointPart0At480

private theorem right13JointPart0At0Count384 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 384 = true :=
  @audit_join _ 0 192 192 right13JointPart0At0Count192 right13JointPart0At192Count192

theorem right13JointPart0 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 504 = true :=
  @audit_join _ 0 384 120 right13JointPart0At0Count384 right13JointPart0At384Count120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right13JointPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right13JointPart1At504 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 504 24 = true := by decide +kernel

private theorem right13JointPart1At528 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 528 24 = true := by decide +kernel

private theorem right13JointPart1At552 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 552 24 = true := by decide +kernel

private theorem right13JointPart1At576 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 576 24 = true := by decide +kernel

private theorem right13JointPart1At600 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 600 24 = true := by decide +kernel

private theorem right13JointPart1At624 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 624 24 = true := by decide +kernel

private theorem right13JointPart1At648 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 648 24 = true := by decide +kernel

private theorem right13JointPart1At672 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 672 8 = true := by decide +kernel

private theorem right13JointPart1At504Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 504 48 = true :=
  @audit_join _ 504 24 24 right13JointPart1At504 right13JointPart1At528

private theorem right13JointPart1At552Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 552 48 = true :=
  @audit_join _ 552 24 24 right13JointPart1At552 right13JointPart1At576

private theorem right13JointPart1At600Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 600 48 = true :=
  @audit_join _ 600 24 24 right13JointPart1At600 right13JointPart1At624

private theorem right13JointPart1At648Count32 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 648 32 = true :=
  @audit_join _ 648 24 8 right13JointPart1At648 right13JointPart1At672

private theorem right13JointPart1At504Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 504 96 = true :=
  @audit_join _ 504 48 48 right13JointPart1At504Count48 right13JointPart1At552Count48

private theorem right13JointPart1At600Count80 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 600 80 = true :=
  @audit_join _ 600 48 32 right13JointPart1At600Count48 right13JointPart1At648Count32

theorem right13JointPart1 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 504 176 = true :=
  @audit_join _ 504 96 80 right13JointPart1At504Count96 right13JointPart1At600Count80

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
