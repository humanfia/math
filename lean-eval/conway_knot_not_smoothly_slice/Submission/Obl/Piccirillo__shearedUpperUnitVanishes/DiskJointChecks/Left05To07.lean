-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left05To07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left05Joint0 : audit (Vectors.jointEntry left05Crossing left05Layout left05Cache) 0 24 = true := by decide +kernel

private theorem left05Joint24 : audit (Vectors.jointEntry left05Crossing left05Layout left05Cache) 24 7 = true := by decide +kernel

private theorem left05Joint0N31 : audit (Vectors.jointEntry left05Crossing left05Layout left05Cache) 0 31 = true :=
  @audit_join _ 0 24 7 left05Joint0 left05Joint24

theorem left05JointEntries : ∀ i < left05Cache.liftBook.size, (Joint.entryCheck left05Crossing left05Layout left05Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left05Joint0N31 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left06Joint0 : audit (Vectors.jointEntry left06Crossing left06Layout left06Cache) 0 24 = true := by decide +kernel

private theorem left06Joint24 : audit (Vectors.jointEntry left06Crossing left06Layout left06Cache) 24 12 = true := by decide +kernel

private theorem left06Joint0N36 : audit (Vectors.jointEntry left06Crossing left06Layout left06Cache) 0 36 = true :=
  @audit_join _ 0 24 12 left06Joint0 left06Joint24

theorem left06JointEntries : ∀ i < left06Cache.liftBook.size, (Joint.entryCheck left06Crossing left06Layout left06Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left06Joint0N36 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left07Joint0 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 0 24 = true := by decide +kernel

private theorem left07Joint24 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 24 24 = true := by decide +kernel

private theorem left07Joint48 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 48 24 = true := by decide +kernel

private theorem left07Joint72 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 72 16 = true := by decide +kernel

private theorem left07Joint0N48 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 0 48 = true :=
  @audit_join _ 0 24 24 left07Joint0 left07Joint24

private theorem left07Joint48N40 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 48 40 = true :=
  @audit_join _ 48 24 16 left07Joint48 left07Joint72

private theorem left07Joint0N88 : audit (Vectors.jointEntry left07Crossing left07Layout left07Cache) 0 88 = true :=
  @audit_join _ 0 48 40 left07Joint0N48 left07Joint48N40

theorem left07JointEntries : ∀ i < left07Cache.liftBook.size, (Joint.entryCheck left07Crossing left07Layout left07Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left07Joint0N88 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
