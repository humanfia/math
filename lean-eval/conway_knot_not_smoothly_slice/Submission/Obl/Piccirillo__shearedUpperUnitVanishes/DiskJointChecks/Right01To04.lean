-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right01Joint0 : audit (Vectors.jointEntry right01Crossing right01Layout right01Cache) 0 2 = true := by decide +kernel

theorem right01JointEntries : ∀ i < right01Cache.liftBook.size, (Joint.entryCheck right01Crossing right01Layout right01Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right01Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right02Joint0 : audit (Vectors.jointEntry right02Crossing right02Layout right02Cache) 0 5 = true := by decide +kernel

theorem right02JointEntries : ∀ i < right02Cache.liftBook.size, (Joint.entryCheck right02Crossing right02Layout right02Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right02Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right03Joint0 : audit (Vectors.jointEntry right03Crossing right03Layout right03Cache) 0 15 = true := by decide +kernel

theorem right03JointEntries : ∀ i < right03Cache.liftBook.size, (Joint.entryCheck right03Crossing right03Layout right03Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right03Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right04Joint0 : audit (Vectors.jointEntry right04Crossing right04Layout right04Cache) 0 18 = true := by decide +kernel

theorem right04JointEntries : ∀ i < right04Cache.liftBook.size, (Joint.entryCheck right04Crossing right04Layout right04Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right04Joint0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
