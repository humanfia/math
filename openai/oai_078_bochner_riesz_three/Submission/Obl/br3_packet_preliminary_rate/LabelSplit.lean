import Submission.Lib.BR3PacketScore.LabelSplit
import Submission.Obl.br3_packet_preliminary_rate.ScoreLogSum

/-! Compatibility names for the accepted packet-score library.

These declarations were first adapted from this LOT tree, o044, session x0159,
commit e5fc162. Once that code was accepted as `Submission.Lib.BR3PacketScore`,
the local copies were replaced by imports.
-/

namespace Submission.Obl.br3_packet_preliminary_rate.Score

export Submission.Lib.BR3PacketScore
  (tagMass tagTable tagEntropy rowTag
   colTag tagMass_nonneg le_rowTag le_colTag
   rowTag_le_rowMass colTag_le_colMass tagMass_eq_sum_rowTag tagMass_eq_sum_colTag
   le_tagMass tagMass_mul_tagTable sum_table_tag_row sum_table_tag_col
   sum_table_tag sum_tagMass sum_tag_avg rowMass_tagTable
   colMass_tagTable sum_tag_obsLogSum sum_tag_condLogSum condLogSum_eq_sum
   obsLogSum_eq_sum' sum_tag_packetScoreNat_le packetScoreNat_le_tag_split tagEntropy_le_log_card)

end Submission.Obl.br3_packet_preliminary_rate.Score
