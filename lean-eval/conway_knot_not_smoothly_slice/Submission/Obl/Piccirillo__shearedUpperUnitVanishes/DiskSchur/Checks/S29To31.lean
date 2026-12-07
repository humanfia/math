-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Checks/S29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S29.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S29.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S29.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S29.Group12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S30.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S30.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S30.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S30.Group12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S30.Group16To17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group00To02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group03To05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group06To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group12To14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group15To17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group18To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.CheckPages.S31.Group21To22

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S29.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S29

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 49 (by decide) (by decide +kernel) (by decide +kernel)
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
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S29

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S30.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S30

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 69 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run65 <|
      Fin.cases run66 <|
      Fin.cases run67 <|
      Fin.cases run68 <|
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
      Fin.cases info65 <|
      Fin.cases info66 <|
      Fin.cases info67 <|
      Fin.cases info68 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S30

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S31.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S31

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certified : stage.Certified := by
  apply Stage.certifiedOfBlocks stage 64 92 (by decide) (by decide +kernel) (by decide +kernel)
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
      Fin.cases run65 <|
      Fin.cases run66 <|
      Fin.cases run67 <|
      Fin.cases run68 <|
      Fin.cases run69 <|
      Fin.cases run70 <|
      Fin.cases run71 <|
      Fin.cases run72 <|
      Fin.cases run73 <|
      Fin.cases run74 <|
      Fin.cases run75 <|
      Fin.cases run76 <|
      Fin.cases run77 <|
      Fin.cases run78 <|
      Fin.cases run79 <|
      Fin.cases run80 <|
      Fin.cases run81 <|
      Fin.cases run82 <|
      Fin.cases run83 <|
      Fin.cases run84 <|
      Fin.cases run85 <|
      Fin.cases run86 <|
      Fin.cases run87 <|
      Fin.cases run88 <|
      Fin.cases run89 <|
      Fin.cases run90 <|
      Fin.cases run91 <|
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
      Fin.cases info65 <|
      Fin.cases info66 <|
      Fin.cases info67 <|
      Fin.cases info68 <|
      Fin.cases info69 <|
      Fin.cases info70 <|
      Fin.cases info71 <|
      Fin.cases info72 <|
      Fin.cases info73 <|
      Fin.cases info74 <|
      Fin.cases info75 <|
      Fin.cases info76 <|
      Fin.cases info77 <|
      Fin.cases info78 <|
      Fin.cases info79 <|
      Fin.cases info80 <|
      Fin.cases info81 <|
      Fin.cases info82 <|
      Fin.cases info83 <|
      Fin.cases info84 <|
      Fin.cases info85 <|
      Fin.cases info86 <|
      Fin.cases info87 <|
      Fin.cases info88 <|
      Fin.cases info89 <|
      Fin.cases info90 <|
      Fin.cases info91 <|
      fun i => Fin.elim0 i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S31

end
