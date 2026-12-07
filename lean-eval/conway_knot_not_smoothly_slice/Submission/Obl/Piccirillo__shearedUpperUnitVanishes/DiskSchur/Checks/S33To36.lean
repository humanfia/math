-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S33To36.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S33.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 1 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S34.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 1 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S35.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 1 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S36.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 1 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36

end
