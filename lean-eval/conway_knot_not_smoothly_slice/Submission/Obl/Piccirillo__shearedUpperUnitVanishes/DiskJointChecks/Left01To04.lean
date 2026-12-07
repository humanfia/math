-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left01Joint0 : audit (Vectors.jointEntry left01Crossing left01Layout left01Cache) 0 2 = true := by decide +kernel

theorem left01JointEntries : ∀ i < left01Cache.liftBook.size, (Joint.entryCheck left01Crossing left01Layout left01Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left01Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left02Joint0 : audit (Vectors.jointEntry left02Crossing left02Layout left02Cache) 0 5 = true := by decide +kernel

theorem left02JointEntries : ∀ i < left02Cache.liftBook.size, (Joint.entryCheck left02Crossing left02Layout left02Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left02Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left03Joint0 : audit (Vectors.jointEntry left03Crossing left03Layout left03Cache) 0 9 = true := by decide +kernel

theorem left03JointEntries : ∀ i < left03Cache.liftBook.size, (Joint.entryCheck left03Crossing left03Layout left03Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left03Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left04Joint0 : audit (Vectors.jointEntry left04Crossing left04Layout left04Cache) 0 24 = true := by decide +kernel

private theorem left04Joint24 : audit (Vectors.jointEntry left04Crossing left04Layout left04Cache) 24 1 = true := by decide +kernel

private theorem left04Joint0N25 : audit (Vectors.jointEntry left04Crossing left04Layout left04Cache) 0 25 = true :=
  @audit_join _ 0 24 1 left04Joint0 left04Joint24

theorem left04JointEntries : ∀ i < left04Cache.liftBook.size, (Joint.entryCheck left04Crossing left04Layout left04Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left04Joint0N25 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
