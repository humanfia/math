import Submission.Obl.Piccirillo__untwistedBandToConway.BraidFrames

namespace Submission.Obl.Piccirillo__untwistedBandToConway.Braid

open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Section)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem stage0 : Section frame0 frame8 :=
  checked_section (v := vertex) (p := labels0) (q := labels8) edits0 (by decide +kernel)

private theorem stage8 : Section frame8 frame16 :=
  checked_section (v := vertex) (p := labels8) (q := labels16) edits8 (by decide +kernel)

private theorem stage16 : Section frame16 frame24 :=
  checked_section (v := vertex) (p := labels16) (q := labels24) edits16 (by decide +kernel)

private theorem stage24 : Section frame24 frame32 :=
  checked_section (v := vertex) (p := labels24) (q := labels32) edits24 (by decide +kernel)

private theorem stage32 : Section frame32 frame40 :=
  checked_section (v := vertex) (p := labels32) (q := labels40) edits32 (by decide +kernel)

private theorem stage40 : Section frame40 frame48 :=
  checked_section (v := vertex) (p := labels40) (q := labels48) edits40 (by decide +kernel)

private theorem stage48 : Section frame48 frame56 :=
  checked_section (v := vertex) (p := labels48) (q := labels56) edits48 (by decide +kernel)

private theorem stage56 : Section frame56 frame64 :=
  checked_section (v := vertex) (p := labels56) (q := labels64) edits56 (by decide +kernel)

private theorem stage64 : Section frame64 frame72 :=
  checked_section (v := vertex) (p := labels64) (q := labels72) edits64 (by decide +kernel)

private theorem stage72 : Section frame72 frame80 :=
  checked_section (v := vertex) (p := labels72) (q := labels80) edits72 (by decide +kernel)

private theorem stage80 : Section frame80 frame88 :=
  checked_section (v := vertex) (p := labels80) (q := labels88) edits80 (by decide +kernel)

private theorem stage88 : Section frame88 frame96 :=
  checked_section (v := vertex) (p := labels88) (q := labels96) edits88 (by decide +kernel)

theorem through96 : Section frame0 frame96 :=
  stage0 |>.comp stage8 |>.comp stage16 |>.comp stage24 |>.comp stage32 |>.comp stage40 |>.comp stage48 |>.comp stage56 |>.comp stage64 |>.comp stage72 |>.comp stage80 |>.comp stage88

end Submission.Obl.Piccirillo__untwistedBandToConway.Braid
