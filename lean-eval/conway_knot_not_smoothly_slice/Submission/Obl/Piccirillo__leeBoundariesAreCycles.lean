import Submission.Lib.BraidLee
import Submission.Lib.LeeFiltered
import Submission.Obl.Piccirillo__leeBoundariesAreCycles.ColorCube

theorem Submission.Piccirillo.leeBoundariesAreCycles :
    ∀ b : Submission.Lib.BraidLee.KnotBraid,
      Submission.Lib.LeeFiltered.boundaries b ≤ Submission.Lib.LeeFiltered.cycles b :=
  Submission.Obl.Piccirillo__leeBoundariesAreCycles.boundaries_le_cycles
