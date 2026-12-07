import Submission.Obl.Piccirillo__untwistedBandToConway.BandEdits2

namespace Submission.Obl.Piccirillo__untwistedBandToConway.Band

open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Section)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem stage192 : Section frame192 frame200 :=
  checked_section (v := vertex) (p := labels192) (q := labels200) edits192 (by decide +kernel)

private theorem stage200 : Section frame200 frame208 :=
  checked_section (v := vertex) (p := labels200) (q := labels208) edits200 (by decide +kernel)

private theorem stage208 : Section frame208 frame216 :=
  checked_section (v := vertex) (p := labels208) (q := labels216) edits208 (by decide +kernel)

private theorem stage216 : Section frame216 frame224 :=
  checked_section (v := vertex) (p := labels216) (q := labels224) edits216 (by decide +kernel)

private theorem stage224 : Section frame224 frame232 :=
  checked_section (v := vertex) (p := labels224) (q := labels232) edits224 (by decide +kernel)

private theorem stage232 : Section frame232 frame240 :=
  checked_section (v := vertex) (p := labels232) (q := labels240) edits232 (by decide +kernel)

private theorem stage240 : Section frame240 frame248 :=
  checked_section (v := vertex) (p := labels240) (q := labels248) edits240 (by decide +kernel)

private theorem stage248 : Section frame248 frame253 :=
  checked_section (v := vertex) (p := labels248) (q := labels253) edits248 (by decide +kernel)

theorem edits : Section frame0 frame253 :=
  through192 |>.comp stage192 |>.comp stage200 |>.comp stage208 |>.comp stage216 |>.comp stage224 |>.comp stage232 |>.comp stage240 |>.comp stage248

end Submission.Obl.Piccirillo__untwistedBandToConway.Band
