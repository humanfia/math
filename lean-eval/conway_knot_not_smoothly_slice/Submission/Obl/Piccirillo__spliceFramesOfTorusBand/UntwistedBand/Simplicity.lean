import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMotion
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand

open Submission.Lib.KirbyBands

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Each hexadecimal digit selects a separating direction for one pair of
half-open edges of the shortened polygon. -/
private def simplicityRows : List ℕ := [
  0x7136a1b530000003b900006ba11,
  0xa1307a30000000038000000099,
  0xa130660000000003800000000,
  0xa13b6b7000000003a9000000,
  0xa13411b6000000031900000,
  0x813a111960004403196000,
  0x11381111b703a20311900,
  0x113a11111775125311b5,
  0x113a111116661293111,
  0x113a11116303a70311,
  0x61391166600000031,
  0xa7aa77b000000009,
  0x222222222222222,
  0x11661111146611,
  0x1139111183033,
  0x113b11115b00,
  0x113b1111129,
  0x113b111111,
  0x113811111,
  0x213b1111,
  0x4134111,
  0xb13a21,
  0xb1308,
  0xb130,
  0x513,
  0x28,
  0x0,
  0x0]

theorem shortened_simple : Simple (shortened.map Vertex.point) := by
  have ok : IntegerMotion.check shortened shortened simplicityRows = true := by decide +kernel
  exact (IntegerMotion.checked ok).2.1

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand
