-- The mixed-time divided phase difference. These declarations were adapted (through LOT o060,
-- session x0227, commit 813bd77) from LOT o083, session x0307, commit fee1729, MixedPhase.lean.
-- That code is now accepted as `Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase`
-- (o108); it is imported here and its names are re-exported for the adapted files.
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase

namespace Submission.Obl.br3_packet_preliminary_rate.MixedPhase

export Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase
  (E path meanDerivative displacement gradientDifference contDiff_path interpolated_time_mem
   path_eq_affine contDiff_meanDerivative norm_iteratedFDeriv_meanDerivative_le
   gradientDifference_eq norm_iteratedFDeriv_affine_le)

end Submission.Obl.br3_packet_preliminary_rate.MixedPhase
