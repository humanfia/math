-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Left14JointPart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left14

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left14JointPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left14JointPart4At2016 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2016 24 = true := by decide +kernel

private theorem left14JointPart4At2040 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2040 24 = true := by decide +kernel

private theorem left14JointPart4At2064 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2064 24 = true := by decide +kernel

private theorem left14JointPart4At2088 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2088 24 = true := by decide +kernel

private theorem left14JointPart4At2112 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2112 24 = true := by decide +kernel

private theorem left14JointPart4At2136 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2136 24 = true := by decide +kernel

private theorem left14JointPart4At2160 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2160 24 = true := by decide +kernel

private theorem left14JointPart4At2184 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2184 24 = true := by decide +kernel

private theorem left14JointPart4At2208 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2208 24 = true := by decide +kernel

private theorem left14JointPart4At2232 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2232 24 = true := by decide +kernel

private theorem left14JointPart4At2256 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2256 24 = true := by decide +kernel

private theorem left14JointPart4At2280 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2280 24 = true := by decide +kernel

private theorem left14JointPart4At2304 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2304 24 = true := by decide +kernel

private theorem left14JointPart4At2328 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2328 24 = true := by decide +kernel

private theorem left14JointPart4At2352 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2352 24 = true := by decide +kernel

private theorem left14JointPart4At2376 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2376 24 = true := by decide +kernel

private theorem left14JointPart4At2400 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2400 8 = true := by decide +kernel

private theorem left14JointPart4At2016Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2016 48 = true :=
  @audit_join _ 2016 24 24 left14JointPart4At2016 left14JointPart4At2040

private theorem left14JointPart4At2064Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2064 48 = true :=
  @audit_join _ 2064 24 24 left14JointPart4At2064 left14JointPart4At2088

private theorem left14JointPart4At2112Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2112 48 = true :=
  @audit_join _ 2112 24 24 left14JointPart4At2112 left14JointPart4At2136

private theorem left14JointPart4At2160Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2160 48 = true :=
  @audit_join _ 2160 24 24 left14JointPart4At2160 left14JointPart4At2184

private theorem left14JointPart4At2208Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2208 48 = true :=
  @audit_join _ 2208 24 24 left14JointPart4At2208 left14JointPart4At2232

private theorem left14JointPart4At2256Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2256 48 = true :=
  @audit_join _ 2256 24 24 left14JointPart4At2256 left14JointPart4At2280

private theorem left14JointPart4At2304Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2304 48 = true :=
  @audit_join _ 2304 24 24 left14JointPart4At2304 left14JointPart4At2328

private theorem left14JointPart4At2352Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2352 48 = true :=
  @audit_join _ 2352 24 24 left14JointPart4At2352 left14JointPart4At2376

private theorem left14JointPart4At2016Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2016 96 = true :=
  @audit_join _ 2016 48 48 left14JointPart4At2016Count48 left14JointPart4At2064Count48

private theorem left14JointPart4At2112Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2112 96 = true :=
  @audit_join _ 2112 48 48 left14JointPart4At2112Count48 left14JointPart4At2160Count48

private theorem left14JointPart4At2208Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2208 96 = true :=
  @audit_join _ 2208 48 48 left14JointPart4At2208Count48 left14JointPart4At2256Count48

private theorem left14JointPart4At2304Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2304 96 = true :=
  @audit_join _ 2304 48 48 left14JointPart4At2304Count48 left14JointPart4At2352Count48

private theorem left14JointPart4At2016Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2016 192 = true :=
  @audit_join _ 2016 96 96 left14JointPart4At2016Count96 left14JointPart4At2112Count96

private theorem left14JointPart4At2208Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2208 192 = true :=
  @audit_join _ 2208 96 96 left14JointPart4At2208Count96 left14JointPart4At2304Count96

private theorem left14JointPart4At2016Count384 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2016 384 = true :=
  @audit_join _ 2016 192 192 left14JointPart4At2016Count192 left14JointPart4At2208Count192

theorem left14JointPart4 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 2016 392 = true :=
  @audit_join _ 2016 384 8 left14JointPart4At2016Count384 left14JointPart4At2400

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
