-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S08

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S05.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S06.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S07.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S07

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S07

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S08.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S08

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S08

end
