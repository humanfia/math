-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S57To60.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S57.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S57.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S57.Group08To10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S58.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S58.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S58.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S58.Group12To14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S59.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S59.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S59.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S59.Group12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S60.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S60.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S60.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S60.Group12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S60.Group16

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S57.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S57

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S57

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S58.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S58

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 57 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run50 <|
      Fin.cases run51 <|
      Fin.cases run52 <|
      Fin.cases run53 <|
      Fin.cases run54 <|
      Fin.cases run55 <|
      Fin.cases run56 <|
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
      Fin.cases info50 <|
      Fin.cases info51 <|
      Fin.cases info52 <|
      Fin.cases info53 <|
      Fin.cases info54 <|
      Fin.cases info55 <|
      Fin.cases info56 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S58

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S59.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S59

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 64 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run50 <|
      Fin.cases run51 <|
      Fin.cases run52 <|
      Fin.cases run53 <|
      Fin.cases run54 <|
      Fin.cases run55 <|
      Fin.cases run56 <|
      Fin.cases run57 <|
      Fin.cases run58 <|
      Fin.cases run59 <|
      Fin.cases run60 <|
      Fin.cases run61 <|
      Fin.cases run62 <|
      Fin.cases run63 <|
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
      Fin.cases info50 <|
      Fin.cases info51 <|
      Fin.cases info52 <|
      Fin.cases info53 <|
      Fin.cases info54 <|
      Fin.cases info55 <|
      Fin.cases info56 <|
      Fin.cases info57 <|
      Fin.cases info58 <|
      Fin.cases info59 <|
      Fin.cases info60 <|
      Fin.cases info61 <|
      Fin.cases info62 <|
      Fin.cases info63 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S59

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S60.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S60

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 65 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run50 <|
      Fin.cases run51 <|
      Fin.cases run52 <|
      Fin.cases run53 <|
      Fin.cases run54 <|
      Fin.cases run55 <|
      Fin.cases run56 <|
      Fin.cases run57 <|
      Fin.cases run58 <|
      Fin.cases run59 <|
      Fin.cases run60 <|
      Fin.cases run61 <|
      Fin.cases run62 <|
      Fin.cases run63 <|
      Fin.cases run64 <|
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
      Fin.cases info50 <|
      Fin.cases info51 <|
      Fin.cases info52 <|
      Fin.cases info53 <|
      Fin.cases info54 <|
      Fin.cases info55 <|
      Fin.cases info56 <|
      Fin.cases info57 <|
      Fin.cases info58 <|
      Fin.cases info59 <|
      Fin.cases info60 <|
      Fin.cases info61 <|
      Fin.cases info62 <|
      Fin.cases info63 <|
      Fin.cases info64 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S60

end
