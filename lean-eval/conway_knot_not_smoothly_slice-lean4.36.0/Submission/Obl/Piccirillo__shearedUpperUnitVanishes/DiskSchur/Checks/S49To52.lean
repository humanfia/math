-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S49To52.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S50
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S51
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S52

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S49.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49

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

private theorem run6 : stage.blockCheck 384 64 = true := by decide +kernel
private theorem info6 : stage.metadata 384 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      Fin.cases run6 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      Fin.cases info6 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S50.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S50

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

private theorem run6 : stage.blockCheck 384 64 = true := by decide +kernel
private theorem info6 : stage.metadata 384 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      Fin.cases run6 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      Fin.cases info6 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S50

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S51.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S51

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S51

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S52.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S52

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

private theorem run6 : stage.blockCheck 384 64 = true := by decide +kernel
private theorem info6 : stage.metadata 384 64 = true := by decide +kernel

private theorem run7 : stage.blockCheck 448 64 = true := by decide +kernel
private theorem info7 : stage.metadata 448 64 = true := by decide +kernel

private theorem run8 : stage.blockCheck 512 64 = true := by decide +kernel
private theorem info8 : stage.metadata 512 64 = true := by decide +kernel

private theorem run9 : stage.blockCheck 576 64 = true := by decide +kernel
private theorem info9 : stage.metadata 576 64 = true := by decide +kernel

private theorem run10 : stage.blockCheck 640 64 = true := by decide +kernel
private theorem info10 : stage.metadata 640 64 = true := by decide +kernel

private theorem run11 : stage.blockCheck 704 64 = true := by decide +kernel
private theorem info11 : stage.metadata 704 64 = true := by decide +kernel

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 12 (by decide) (by decide +kernel) (by decide +kernel)
  · exact
      Fin.cases run0 <|
      Fin.cases run1 <|
      Fin.cases run2 <|
      Fin.cases run3 <|
      Fin.cases run4 <|
      Fin.cases run5 <|
      Fin.cases run6 <|
      Fin.cases run7 <|
      Fin.cases run8 <|
      Fin.cases run9 <|
      Fin.cases run10 <|
      Fin.cases run11 <|
      fun i => Fin.elim0 i
  · exact
      Fin.cases info0 <|
      Fin.cases info1 <|
      Fin.cases info2 <|
      Fin.cases info3 <|
      Fin.cases info4 <|
      Fin.cases info5 <|
      Fin.cases info6 <|
      Fin.cases info7 <|
      Fin.cases info8 <|
      Fin.cases info9 <|
      Fin.cases info10 <|
      Fin.cases info11 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S52

end
