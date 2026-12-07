import Submission.Obl.Piccirillo__untwistedBandToConway.BandEdits1

namespace Submission.Obl.Piccirillo__untwistedBandToConway.Band

open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Section)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem stage96 : Section frame96 frame104 :=
  checked_section (v := vertex) (p := labels96) (q := labels104) edits96 (by decide +kernel)

private theorem stage104 : Section frame104 frame112 :=
  checked_section (v := vertex) (p := labels104) (q := labels112) edits104 (by decide +kernel)

private theorem stage112 : Section frame112 frame120 :=
  checked_section (v := vertex) (p := labels112) (q := labels120) edits112 (by decide +kernel)

private theorem stage120 : Section frame120 frame128 :=
  checked_section (v := vertex) (p := labels120) (q := labels128) edits120 (by decide +kernel)

private theorem stage128 : Section frame128 frame136 :=
  checked_section (v := vertex) (p := labels128) (q := labels136) edits128 (by decide +kernel)

private theorem stage136 : Section frame136 frame144 :=
  checked_section (v := vertex) (p := labels136) (q := labels144) edits136 (by decide +kernel)

private theorem stage144 : Section frame144 frame152 :=
  checked_section (v := vertex) (p := labels144) (q := labels152) edits144 (by decide +kernel)

private theorem stage152 : Section frame152 frame160 :=
  checked_section (v := vertex) (p := labels152) (q := labels160) edits152 (by decide +kernel)

private theorem stage160 : Section frame160 frame168 :=
  checked_section (v := vertex) (p := labels160) (q := labels168) edits160 (by decide +kernel)

private theorem stage168 : Section frame168 frame176 :=
  checked_section (v := vertex) (p := labels168) (q := labels176) edits168 (by decide +kernel)

private theorem stage176 : Section frame176 frame184 :=
  checked_section (v := vertex) (p := labels176) (q := labels184) edits176 (by decide +kernel)

private theorem stage184 : Section frame184 frame192 :=
  checked_section (v := vertex) (p := labels184) (q := labels192) edits184 (by decide +kernel)

theorem through192 : Section frame0 frame192 :=
  through96 |>.comp stage96 |>.comp stage104 |>.comp stage112 |>.comp stage120 |>.comp stage128 |>.comp stage136 |>.comp stage144 |>.comp stage152 |>.comp stage160 |>.comp stage168 |>.comp stage176 |>.comp stage184

end Submission.Obl.Piccirillo__untwistedBandToConway.Band
