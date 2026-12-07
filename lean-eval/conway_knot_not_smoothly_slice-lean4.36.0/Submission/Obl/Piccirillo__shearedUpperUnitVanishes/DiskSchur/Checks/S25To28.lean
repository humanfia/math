-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S25.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S25.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S25.Group08To10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S26.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S26.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S26.Group08To09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S27.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S27.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S27.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S28.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S28.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S28.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S28.Group12

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S25.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S25

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 41 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run36 <|
      Fin.cases run37 <|
      Fin.cases run38 <|
      Fin.cases run39 <|
      Fin.cases run40 <|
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
      Fin.cases info36 <|
      Fin.cases info37 <|
      Fin.cases info38 <|
      Fin.cases info39 <|
      Fin.cases info40 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S25

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S26.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S26

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 40 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run36 <|
      Fin.cases run37 <|
      Fin.cases run38 <|
      Fin.cases run39 <|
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
      Fin.cases info36 <|
      Fin.cases info37 <|
      Fin.cases info38 <|
      Fin.cases info39 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S26

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S27.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S27

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 48 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run36 <|
      Fin.cases run37 <|
      Fin.cases run38 <|
      Fin.cases run39 <|
      Fin.cases run40 <|
      Fin.cases run41 <|
      Fin.cases run42 <|
      Fin.cases run43 <|
      Fin.cases run44 <|
      Fin.cases run45 <|
      Fin.cases run46 <|
      Fin.cases run47 <|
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
      Fin.cases info36 <|
      Fin.cases info37 <|
      Fin.cases info38 <|
      Fin.cases info39 <|
      Fin.cases info40 <|
      Fin.cases info41 <|
      Fin.cases info42 <|
      Fin.cases info43 <|
      Fin.cases info44 <|
      Fin.cases info45 <|
      Fin.cases info46 <|
      Fin.cases info47 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S27

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S28.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S28

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 50 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run36 <|
      Fin.cases run37 <|
      Fin.cases run38 <|
      Fin.cases run39 <|
      Fin.cases run40 <|
      Fin.cases run41 <|
      Fin.cases run42 <|
      Fin.cases run43 <|
      Fin.cases run44 <|
      Fin.cases run45 <|
      Fin.cases run46 <|
      Fin.cases run47 <|
      Fin.cases run48 <|
      Fin.cases run49 <|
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
      Fin.cases info36 <|
      Fin.cases info37 <|
      Fin.cases info38 <|
      Fin.cases info39 <|
      Fin.cases info40 <|
      Fin.cases info41 <|
      Fin.cases info42 <|
      Fin.cases info43 <|
      Fin.cases info44 <|
      Fin.cases info45 <|
      Fin.cases info46 <|
      Fin.cases info47 <|
      Fin.cases info48 <|
      Fin.cases info49 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S28

end
