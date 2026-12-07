-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S16.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S16.Group04

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S16.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S16

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 17 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run12 <|
      Fin.cases run13 <|
      Fin.cases run14 <|
      Fin.cases run15 <|
      Fin.cases run16 <|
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
      Fin.cases info12 <|
      Fin.cases info13 <|
      Fin.cases info14 <|
      Fin.cases info15 <|
      Fin.cases info16 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S16
