import Submission.Obl.Piccirillo__untwistedBandToConway.BraidEdits1

namespace Submission.Obl.Piccirillo__untwistedBandToConway.Braid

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

private theorem stage152 : Section frame152 frame156 :=
  checked_section (v := vertex) (p := labels152) (q := labels156) edits152 (by decide +kernel)

theorem edits : Section frame0 frame156 :=
  through96 |>.comp stage96 |>.comp stage104 |>.comp stage112 |>.comp stage120 |>.comp stage128 |>.comp stage136 |>.comp stage144 |>.comp stage152

end Submission.Obl.Piccirillo__untwistedBandToConway.Braid
