import Submission.Lib.BR3PacketScore.Contributor

/-! Compatibility names for the accepted packet-score library.

These declarations were first adapted from this LOT tree, o044, session x0159,
commit e5fc162. Once that code was accepted as `Submission.Lib.BR3PacketScore`,
the local copies were replaced by imports.
-/

namespace Submission.Obl.br3_packet_preliminary_rate.Score

export Submission.Lib.BR3PacketScore
  (conditional_congr_right contributor_score_le contributor_score_le_ae)

end Submission.Obl.br3_packet_preliminary_rate.Score
