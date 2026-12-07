-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TerminalTables.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Degrees
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk

abbrev leftDisk := fromPacked leftTable 12 5870 (-7)
abbrev rightDisk := fromPacked rightTable 12 5578 3

theorem left_mark_known : leftDisk.data.oriented ∈ terminalCodes := by decide +kernel
theorem right_mark_known : rightDisk.data.oriented ∈ terminalCodes := by decide +kernel
theorem left_mark_hom : markDegree leftDisk.data = true := by decide +kernel
theorem right_mark_hom : markDegree rightDisk.data = true := by decide +kernel
theorem mark_circle_count : (circles 12 [leftDisk.data.oriented,rightDisk.data.oriented]).length = 5 := by
  decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
