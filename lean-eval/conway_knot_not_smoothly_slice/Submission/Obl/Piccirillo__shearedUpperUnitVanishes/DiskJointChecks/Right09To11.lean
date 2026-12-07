-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right09To11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right09Joint0 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 0 24 = true := by decide +kernel

private theorem right09Joint24 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 24 24 = true := by decide +kernel

private theorem right09Joint48 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 48 24 = true := by decide +kernel

private theorem right09Joint72 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 72 24 = true := by decide +kernel

private theorem right09Joint96 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 96 24 = true := by decide +kernel

private theorem right09Joint120 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 120 24 = true := by decide +kernel

private theorem right09Joint144 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 144 13 = true := by decide +kernel

private theorem right09Joint0N48 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right09Joint0 right09Joint24

private theorem right09Joint48N48 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right09Joint48 right09Joint72

private theorem right09Joint96N48 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right09Joint96 right09Joint120

private theorem right09Joint0N96 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right09Joint0N48 right09Joint48N48

private theorem right09Joint96N61 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 96 61 = true :=
  @audit_join _ 96 48 13 right09Joint96N48 right09Joint144

private theorem right09Joint0N157 : audit (Vectors.jointEntry right09Crossing right09Layout right09Cache) 0 157 = true :=
  @audit_join _ 0 96 61 right09Joint0N96 right09Joint96N61

theorem right09JointEntries : ∀ i < right09Cache.liftBook.size, (Joint.entryCheck right09Crossing right09Layout right09Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right09Joint0N157 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right10Joint0 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 0 24 = true := by decide +kernel

private theorem right10Joint24 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 24 24 = true := by decide +kernel

private theorem right10Joint48 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 48 24 = true := by decide +kernel

private theorem right10Joint72 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 72 24 = true := by decide +kernel

private theorem right10Joint96 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 96 24 = true := by decide +kernel

private theorem right10Joint120 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 120 24 = true := by decide +kernel

private theorem right10Joint144 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 144 24 = true := by decide +kernel

private theorem right10Joint168 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 168 21 = true := by decide +kernel

private theorem right10Joint0N48 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right10Joint0 right10Joint24

private theorem right10Joint48N48 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right10Joint48 right10Joint72

private theorem right10Joint96N48 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right10Joint96 right10Joint120

private theorem right10Joint144N45 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 144 45 = true :=
  @audit_join _ 144 24 21 right10Joint144 right10Joint168

private theorem right10Joint0N96 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right10Joint0N48 right10Joint48N48

private theorem right10Joint96N93 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 96 93 = true :=
  @audit_join _ 96 48 45 right10Joint96N48 right10Joint144N45

private theorem right10Joint0N189 : audit (Vectors.jointEntry right10Crossing right10Layout right10Cache) 0 189 = true :=
  @audit_join _ 0 96 93 right10Joint0N96 right10Joint96N93

theorem right10JointEntries : ∀ i < right10Cache.liftBook.size, (Joint.entryCheck right10Crossing right10Layout right10Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right10Joint0N189 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right11Joint0 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 0 24 = true := by decide +kernel

private theorem right11Joint24 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 24 24 = true := by decide +kernel

private theorem right11Joint48 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 48 24 = true := by decide +kernel

private theorem right11Joint72 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 72 24 = true := by decide +kernel

private theorem right11Joint96 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 96 24 = true := by decide +kernel

private theorem right11Joint120 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 120 24 = true := by decide +kernel

private theorem right11Joint144 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 144 24 = true := by decide +kernel

private theorem right11Joint168 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 168 9 = true := by decide +kernel

private theorem right11Joint0N48 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right11Joint0 right11Joint24

private theorem right11Joint48N48 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right11Joint48 right11Joint72

private theorem right11Joint96N48 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right11Joint96 right11Joint120

private theorem right11Joint144N33 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 144 33 = true :=
  @audit_join _ 144 24 9 right11Joint144 right11Joint168

private theorem right11Joint0N96 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right11Joint0N48 right11Joint48N48

private theorem right11Joint96N81 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 96 81 = true :=
  @audit_join _ 96 48 33 right11Joint96N48 right11Joint144N33

private theorem right11Joint0N177 : audit (Vectors.jointEntry right11Crossing right11Layout right11Cache) 0 177 = true :=
  @audit_join _ 0 96 81 right11Joint0N96 right11Joint96N81

theorem right11JointEntries : ∀ i < right11Cache.liftBook.size, (Joint.entryCheck right11Crossing right11Layout right11Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at right11Joint0N177 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
