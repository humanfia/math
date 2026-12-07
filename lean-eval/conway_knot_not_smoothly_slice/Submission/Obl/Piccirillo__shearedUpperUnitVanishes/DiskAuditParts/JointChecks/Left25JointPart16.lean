-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Left25JointPart16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left25

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left25JointPart16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left25JointPart16At8064 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8064 24 = true := by decide +kernel

private theorem left25JointPart16At8088 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8088 24 = true := by decide +kernel

private theorem left25JointPart16At8112 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8112 24 = true := by decide +kernel

private theorem left25JointPart16At8136 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8136 24 = true := by decide +kernel

private theorem left25JointPart16At8160 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8160 24 = true := by decide +kernel

private theorem left25JointPart16At8184 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8184 24 = true := by decide +kernel

private theorem left25JointPart16At8208 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8208 24 = true := by decide +kernel

private theorem left25JointPart16At8232 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8232 24 = true := by decide +kernel

private theorem left25JointPart16At8256 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8256 24 = true := by decide +kernel

private theorem left25JointPart16At8280 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8280 24 = true := by decide +kernel

private theorem left25JointPart16At8304 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8304 24 = true := by decide +kernel

private theorem left25JointPart16At8328 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8328 24 = true := by decide +kernel

private theorem left25JointPart16At8352 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8352 24 = true := by decide +kernel

private theorem left25JointPart16At8376 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8376 24 = true := by decide +kernel

private theorem left25JointPart16At8400 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8400 24 = true := by decide +kernel

private theorem left25JointPart16At8424 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8424 24 = true := by decide +kernel

private theorem left25JointPart16At8448 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8448 24 = true := by decide +kernel

private theorem left25JointPart16At8472 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8472 19 = true := by decide +kernel

private theorem left25JointPart16At8064Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8064 48 = true :=
  @audit_join _ 8064 24 24 left25JointPart16At8064 left25JointPart16At8088

private theorem left25JointPart16At8112Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8112 48 = true :=
  @audit_join _ 8112 24 24 left25JointPart16At8112 left25JointPart16At8136

private theorem left25JointPart16At8160Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8160 48 = true :=
  @audit_join _ 8160 24 24 left25JointPart16At8160 left25JointPart16At8184

private theorem left25JointPart16At8208Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8208 48 = true :=
  @audit_join _ 8208 24 24 left25JointPart16At8208 left25JointPart16At8232

private theorem left25JointPart16At8256Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8256 48 = true :=
  @audit_join _ 8256 24 24 left25JointPart16At8256 left25JointPart16At8280

private theorem left25JointPart16At8304Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8304 48 = true :=
  @audit_join _ 8304 24 24 left25JointPart16At8304 left25JointPart16At8328

private theorem left25JointPart16At8352Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8352 48 = true :=
  @audit_join _ 8352 24 24 left25JointPart16At8352 left25JointPart16At8376

private theorem left25JointPart16At8400Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8400 48 = true :=
  @audit_join _ 8400 24 24 left25JointPart16At8400 left25JointPart16At8424

private theorem left25JointPart16At8448Count43 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8448 43 = true :=
  @audit_join _ 8448 24 19 left25JointPart16At8448 left25JointPart16At8472

private theorem left25JointPart16At8064Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8064 96 = true :=
  @audit_join _ 8064 48 48 left25JointPart16At8064Count48 left25JointPart16At8112Count48

private theorem left25JointPart16At8160Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8160 96 = true :=
  @audit_join _ 8160 48 48 left25JointPart16At8160Count48 left25JointPart16At8208Count48

private theorem left25JointPart16At8256Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8256 96 = true :=
  @audit_join _ 8256 48 48 left25JointPart16At8256Count48 left25JointPart16At8304Count48

private theorem left25JointPart16At8352Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8352 96 = true :=
  @audit_join _ 8352 48 48 left25JointPart16At8352Count48 left25JointPart16At8400Count48

private theorem left25JointPart16At8064Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8064 192 = true :=
  @audit_join _ 8064 96 96 left25JointPart16At8064Count96 left25JointPart16At8160Count96

private theorem left25JointPart16At8256Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8256 192 = true :=
  @audit_join _ 8256 96 96 left25JointPart16At8256Count96 left25JointPart16At8352Count96

private theorem left25JointPart16At8064Count384 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8064 384 = true :=
  @audit_join _ 8064 192 192 left25JointPart16At8064Count192 left25JointPart16At8256Count192

theorem left25JointPart16 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 8064 427 = true :=
  @audit_join _ 8064 384 43 left25JointPart16At8064Count384 left25JointPart16At8448Count43

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
