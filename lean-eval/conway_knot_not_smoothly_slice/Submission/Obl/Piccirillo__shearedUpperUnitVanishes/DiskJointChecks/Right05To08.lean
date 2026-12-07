-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right05Joint0 : audit (Vectors.jointEntry right05Crossing right05Layout right05Cache) 0 24 = true := by decide +kernel

private theorem right05Joint24 : audit (Vectors.jointEntry right05Crossing right05Layout right05Cache) 24 24 = true := by decide +kernel

private theorem right05Joint48 : audit (Vectors.jointEntry right05Crossing right05Layout right05Cache) 48 2 = true := by decide +kernel

private theorem right05Joint0N48 : audit (Vectors.jointEntry right05Crossing right05Layout right05Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right05Joint0 right05Joint24

private theorem right05Joint0N50 : audit (Vectors.jointEntry right05Crossing right05Layout right05Cache) 0 50 = true :=
  @audit_join _ 0 48 2 right05Joint0N48 right05Joint48

theorem right05JointEntries : ∀ i < right05Cache.liftBook.size, (Joint.entryCheck right05Crossing right05Layout right05Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right05Joint0N50 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right06Joint0 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 0 24 = true := by decide +kernel

private theorem right06Joint24 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 24 24 = true := by decide +kernel

private theorem right06Joint48 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 48 24 = true := by decide +kernel

private theorem right06Joint72 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 72 13 = true := by decide +kernel

private theorem right06Joint0N48 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right06Joint0 right06Joint24

private theorem right06Joint48N37 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 48 37 = true :=
  @audit_join _ 48 24 13 right06Joint48 right06Joint72

private theorem right06Joint0N85 : audit (Vectors.jointEntry right06Crossing right06Layout right06Cache) 0 85 = true :=
  @audit_join _ 0 48 37 right06Joint0N48 right06Joint48N37

theorem right06JointEntries : ∀ i < right06Cache.liftBook.size, (Joint.entryCheck right06Crossing right06Layout right06Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right06Joint0N85 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right07Joint0 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 0 24 = true := by decide +kernel

private theorem right07Joint24 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 24 24 = true := by decide +kernel

private theorem right07Joint48 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 48 24 = true := by decide +kernel

private theorem right07Joint72 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 72 24 = true := by decide +kernel

private theorem right07Joint96 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 96 12 = true := by decide +kernel

private theorem right07Joint0N48 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right07Joint0 right07Joint24

private theorem right07Joint48N48 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right07Joint48 right07Joint72

private theorem right07Joint0N96 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right07Joint0N48 right07Joint48N48

private theorem right07Joint0N108 : audit (Vectors.jointEntry right07Crossing right07Layout right07Cache) 0 108 = true :=
  @audit_join _ 0 96 12 right07Joint0N96 right07Joint96

theorem right07JointEntries : ∀ i < right07Cache.liftBook.size, (Joint.entryCheck right07Crossing right07Layout right07Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right07Joint0N108 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right08Joint0 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 0 24 = true := by decide +kernel

private theorem right08Joint24 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 24 24 = true := by decide +kernel

private theorem right08Joint48 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 48 24 = true := by decide +kernel

private theorem right08Joint72 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 72 24 = true := by decide +kernel

private theorem right08Joint96 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 96 24 = true := by decide +kernel

private theorem right08Joint120 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 120 12 = true := by decide +kernel

private theorem right08Joint0N48 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right08Joint0 right08Joint24

private theorem right08Joint48N48 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right08Joint48 right08Joint72

private theorem right08Joint96N36 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 96 36 = true :=
  @audit_join _ 96 24 12 right08Joint96 right08Joint120

private theorem right08Joint0N96 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right08Joint0N48 right08Joint48N48

private theorem right08Joint0N132 : audit (Vectors.jointEntry right08Crossing right08Layout right08Cache) 0 132 = true :=
  @audit_join _ 0 96 36 right08Joint0N96 right08Joint96N36

theorem right08JointEntries : ∀ i < right08Cache.liftBook.size, (Joint.entryCheck right08Crossing right08Layout right08Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right08Joint0N132 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
