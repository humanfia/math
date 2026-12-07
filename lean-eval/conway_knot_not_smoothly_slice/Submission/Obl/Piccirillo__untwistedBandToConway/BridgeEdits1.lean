import Submission.Obl.Piccirillo__untwistedBandToConway.BridgeFrames

namespace Submission.Obl.Piccirillo__untwistedBandToConway.Bridge

open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Section)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem stage0 : Section frame0 frame8 :=
  checked_section (v := vertex) (p := labels0) (q := labels8) edits0 (by decide +kernel)

private theorem stage8 : Section frame8 frame16 :=
  checked_section (v := vertex) (p := labels8) (q := labels16) edits8 (by decide +kernel)

private theorem stage16 : Section frame16 frame24 :=
  checked_section (v := vertex) (p := labels16) (q := labels24) edits16 (by decide +kernel)

private theorem stage24 : Section frame24 frame27 :=
  checked_section (v := vertex) (p := labels24) (q := labels27) edits24 (by decide +kernel)

theorem edits : Section frame0 frame27 :=
  stage0 |>.comp stage8 |>.comp stage16 |>.comp stage24

end Submission.Obl.Piccirillo__untwistedBandToConway.Bridge
