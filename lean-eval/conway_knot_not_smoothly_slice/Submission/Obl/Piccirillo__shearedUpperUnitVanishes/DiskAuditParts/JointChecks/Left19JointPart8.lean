-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Left19JointPart8.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left19

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left19JointPart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left19JointPart8At4032 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4032 24 = true := by decide +kernel

private theorem left19JointPart8At4056 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4056 24 = true := by decide +kernel

private theorem left19JointPart8At4080 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4080 24 = true := by decide +kernel

private theorem left19JointPart8At4104 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4104 24 = true := by decide +kernel

private theorem left19JointPart8At4128 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4128 24 = true := by decide +kernel

private theorem left19JointPart8At4152 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4152 24 = true := by decide +kernel

private theorem left19JointPart8At4176 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4176 24 = true := by decide +kernel

private theorem left19JointPart8At4200 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4200 24 = true := by decide +kernel

private theorem left19JointPart8At4224 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4224 24 = true := by decide +kernel

private theorem left19JointPart8At4248 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4248 24 = true := by decide +kernel

private theorem left19JointPart8At4272 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4272 24 = true := by decide +kernel

private theorem left19JointPart8At4296 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4296 24 = true := by decide +kernel

private theorem left19JointPart8At4320 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4320 24 = true := by decide +kernel

private theorem left19JointPart8At4344 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4344 24 = true := by decide +kernel

private theorem left19JointPart8At4368 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4368 24 = true := by decide +kernel

private theorem left19JointPart8At4392 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4392 14 = true := by decide +kernel

private theorem left19JointPart8At4032Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4032 48 = true :=
  @audit_join _ 4032 24 24 left19JointPart8At4032 left19JointPart8At4056

private theorem left19JointPart8At4080Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4080 48 = true :=
  @audit_join _ 4080 24 24 left19JointPart8At4080 left19JointPart8At4104

private theorem left19JointPart8At4128Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4128 48 = true :=
  @audit_join _ 4128 24 24 left19JointPart8At4128 left19JointPart8At4152

private theorem left19JointPart8At4176Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4176 48 = true :=
  @audit_join _ 4176 24 24 left19JointPart8At4176 left19JointPart8At4200

private theorem left19JointPart8At4224Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4224 48 = true :=
  @audit_join _ 4224 24 24 left19JointPart8At4224 left19JointPart8At4248

private theorem left19JointPart8At4272Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4272 48 = true :=
  @audit_join _ 4272 24 24 left19JointPart8At4272 left19JointPart8At4296

private theorem left19JointPart8At4320Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4320 48 = true :=
  @audit_join _ 4320 24 24 left19JointPart8At4320 left19JointPart8At4344

private theorem left19JointPart8At4368Count38 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4368 38 = true :=
  @audit_join _ 4368 24 14 left19JointPart8At4368 left19JointPart8At4392

private theorem left19JointPart8At4032Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4032 96 = true :=
  @audit_join _ 4032 48 48 left19JointPart8At4032Count48 left19JointPart8At4080Count48

private theorem left19JointPart8At4128Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4128 96 = true :=
  @audit_join _ 4128 48 48 left19JointPart8At4128Count48 left19JointPart8At4176Count48

private theorem left19JointPart8At4224Count96 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4224 96 = true :=
  @audit_join _ 4224 48 48 left19JointPart8At4224Count48 left19JointPart8At4272Count48

private theorem left19JointPart8At4320Count86 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4320 86 = true :=
  @audit_join _ 4320 48 38 left19JointPart8At4320Count48 left19JointPart8At4368Count38

private theorem left19JointPart8At4032Count192 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4032 192 = true :=
  @audit_join _ 4032 96 96 left19JointPart8At4032Count96 left19JointPart8At4128Count96

private theorem left19JointPart8At4224Count182 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4224 182 = true :=
  @audit_join _ 4224 96 86 left19JointPart8At4224Count96 left19JointPart8At4320Count86

theorem left19JointPart8 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 4032 374 = true :=
  @audit_join _ 4032 192 182 left19JointPart8At4032Count192 left19JointPart8At4224Count182

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
