import Submission.Lib.BR3PacketScore.ScoreLogSum

/-! Compatibility names for the accepted packet-score library.

These declarations were first adapted from this LOT tree, o044, session x0159,
commit e5fc162. Once that code was accepted as `Submission.Lib.BR3PacketScore`,
the local copies were replaced by imports.
-/

namespace Submission.Obl.br3_packet_preliminary_rate.Score

export Submission.Lib.BR3PacketScore
  (fiberSum fiberSum_nonneg le_fiberSum sum_eq_sum_fiberSum
   sum_mul_fiber_eq fiber_log_sum_le rowMass colMass
   coarsenTable coarsenMass obsLogSum condLogSum
   packetScoreNat rowMass_coarsenTable colMass_coarsenTable sum_rowMass_mul_comp
   sum_table_mul_comp rowMass_nonneg obsLogSum_le_coarsen condLogSum_le_coarsen
   packetScoreNat_le_coarsen)

end Submission.Obl.br3_packet_preliminary_rate.Score
