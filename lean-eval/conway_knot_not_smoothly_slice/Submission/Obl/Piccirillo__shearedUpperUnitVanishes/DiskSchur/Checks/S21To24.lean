-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S21.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S21.Group04To06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S22.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S22.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S22.Group08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S23.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S23.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S23.Group08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S24.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S24.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S24.Group08

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S21.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S21

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 27 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run17 <|
      Fin.cases run18 <|
      Fin.cases run19 <|
      Fin.cases run20 <|
      Fin.cases run21 <|
      Fin.cases run22 <|
      Fin.cases run23 <|
      Fin.cases run24 <|
      Fin.cases run25 <|
      Fin.cases run26 <|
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
      Fin.cases info17 <|
      Fin.cases info18 <|
      Fin.cases info19 <|
      Fin.cases info20 <|
      Fin.cases info21 <|
      Fin.cases info22 <|
      Fin.cases info23 <|
      Fin.cases info24 <|
      Fin.cases info25 <|
      Fin.cases info26 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S21

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S22.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S22

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 34 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run17 <|
      Fin.cases run18 <|
      Fin.cases run19 <|
      Fin.cases run20 <|
      Fin.cases run21 <|
      Fin.cases run22 <|
      Fin.cases run23 <|
      Fin.cases run24 <|
      Fin.cases run25 <|
      Fin.cases run26 <|
      Fin.cases run27 <|
      Fin.cases run28 <|
      Fin.cases run29 <|
      Fin.cases run30 <|
      Fin.cases run31 <|
      Fin.cases run32 <|
      Fin.cases run33 <|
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
      Fin.cases info17 <|
      Fin.cases info18 <|
      Fin.cases info19 <|
      Fin.cases info20 <|
      Fin.cases info21 <|
      Fin.cases info22 <|
      Fin.cases info23 <|
      Fin.cases info24 <|
      Fin.cases info25 <|
      Fin.cases info26 <|
      Fin.cases info27 <|
      Fin.cases info28 <|
      Fin.cases info29 <|
      Fin.cases info30 <|
      Fin.cases info31 <|
      Fin.cases info32 <|
      Fin.cases info33 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S22

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S23.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S23

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 34 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run17 <|
      Fin.cases run18 <|
      Fin.cases run19 <|
      Fin.cases run20 <|
      Fin.cases run21 <|
      Fin.cases run22 <|
      Fin.cases run23 <|
      Fin.cases run24 <|
      Fin.cases run25 <|
      Fin.cases run26 <|
      Fin.cases run27 <|
      Fin.cases run28 <|
      Fin.cases run29 <|
      Fin.cases run30 <|
      Fin.cases run31 <|
      Fin.cases run32 <|
      Fin.cases run33 <|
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
      Fin.cases info17 <|
      Fin.cases info18 <|
      Fin.cases info19 <|
      Fin.cases info20 <|
      Fin.cases info21 <|
      Fin.cases info22 <|
      Fin.cases info23 <|
      Fin.cases info24 <|
      Fin.cases info25 <|
      Fin.cases info26 <|
      Fin.cases info27 <|
      Fin.cases info28 <|
      Fin.cases info29 <|
      Fin.cases info30 <|
      Fin.cases info31 <|
      Fin.cases info32 <|
      Fin.cases info33 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S23

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S24.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S24

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 36 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run17 <|
      Fin.cases run18 <|
      Fin.cases run19 <|
      Fin.cases run20 <|
      Fin.cases run21 <|
      Fin.cases run22 <|
      Fin.cases run23 <|
      Fin.cases run24 <|
      Fin.cases run25 <|
      Fin.cases run26 <|
      Fin.cases run27 <|
      Fin.cases run28 <|
      Fin.cases run29 <|
      Fin.cases run30 <|
      Fin.cases run31 <|
      Fin.cases run32 <|
      Fin.cases run33 <|
      Fin.cases run34 <|
      Fin.cases run35 <|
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
      Fin.cases info17 <|
      Fin.cases info18 <|
      Fin.cases info19 <|
      Fin.cases info20 <|
      Fin.cases info21 <|
      Fin.cases info22 <|
      Fin.cases info23 <|
      Fin.cases info24 <|
      Fin.cases info25 <|
      Fin.cases info26 <|
      Fin.cases info27 <|
      Fin.cases info28 <|
      Fin.cases info29 <|
      Fin.cases info30 <|
      Fin.cases info31 <|
      Fin.cases info32 <|
      Fin.cases info33 <|
      Fin.cases info34 <|
      Fin.cases info35 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S24

end
