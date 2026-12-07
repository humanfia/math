-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S41To44.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S41
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S42
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S43
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S44

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S41.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S41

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S41

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S42.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S42

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

private theorem run1 : stage.blockCheck 64 64 = true := by decide +kernel
private theorem info1 : stage.metadata 64 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 2 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S42

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S43.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S43

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

private theorem run1 : stage.blockCheck 64 64 = true := by decide +kernel
private theorem info1 : stage.metadata 64 64 = true := by decide +kernel

private theorem run2 : stage.blockCheck 128 64 = true := by decide +kernel
private theorem info2 : stage.metadata 128 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 3 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S43

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S44.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S44

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem run0 : stage.blockCheck 0 64 = true := by decide +kernel
private theorem info0 : stage.metadata 0 64 = true := by decide +kernel

private theorem run1 : stage.blockCheck 64 64 = true := by decide +kernel
private theorem info1 : stage.metadata 64 64 = true := by decide +kernel

private theorem run2 : stage.blockCheck 128 64 = true := by decide +kernel
private theorem info2 : stage.metadata 128 64 = true := by decide +kernel

private theorem run3 : stage.blockCheck 192 64 = true := by decide +kernel
private theorem info3 : stage.metadata 192 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 4 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S44

end
