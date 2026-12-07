-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S45To48.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S45
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S46
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S47
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S48

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S45.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S45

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

private theorem run4 : stage.blockCheck 256 64 = true := by decide +kernel
private theorem info4 : stage.metadata 256 64 = true := by decide +kernel

private theorem run5 : stage.blockCheck 320 64 = true := by decide +kernel
private theorem info5 : stage.metadata 320 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S45

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S46.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S46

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

private theorem run4 : stage.blockCheck 256 64 = true := by decide +kernel
private theorem info4 : stage.metadata 256 64 = true := by decide +kernel

private theorem run5 : stage.blockCheck 320 64 = true := by decide +kernel
private theorem info5 : stage.metadata 320 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S46

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S47.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S47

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

private theorem run4 : stage.blockCheck 256 64 = true := by decide +kernel
private theorem info4 : stage.metadata 256 64 = true := by decide +kernel

private theorem run5 : stage.blockCheck 320 64 = true := by decide +kernel
private theorem info5 : stage.metadata 320 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S47

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S48.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S48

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

private theorem run4 : stage.blockCheck 256 64 = true := by decide +kernel
private theorem info4 : stage.metadata 256 64 = true := by decide +kernel

private theorem run5 : stage.blockCheck 320 64 = true := by decide +kernel
private theorem info5 : stage.metadata 320 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S48

end
