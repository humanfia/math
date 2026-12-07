import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.DirectCone
import Submission.Lib.AnnularClaspData.Disks

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures Submission.Lib.ConwayKirbyFrames
open Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem onConwaySide_startLink (v : (Diagram.mk red (onConwaySide.survivor 0) onConwaySide.fixed).Valid) :
    BalancedCone (onConwaySide.survivor 0) onConwaySide.fixed :=
  DirectCone.balanced (o := ![31970023,-29300291,38901217]) v.2.1 v.2.2.1 v.2.2.2.2.2
    (by decide +kernel)

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
