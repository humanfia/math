-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S17.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S18.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S18.Group04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S19.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S19.Group04To05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S20.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S20.Group04To07

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S17.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S17

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 16 (by decide) (by decide +kernel) (by decide +kernel)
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
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S17

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S18.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S18

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 18 (by decide) (by decide +kernel) (by decide +kernel)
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
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S18

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S19.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S19

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 21 (by decide) (by decide +kernel) (by decide +kernel)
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
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S19

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S20.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S20

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 30 (by decide) (by decide +kernel) (by decide +kernel)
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
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S20

end
