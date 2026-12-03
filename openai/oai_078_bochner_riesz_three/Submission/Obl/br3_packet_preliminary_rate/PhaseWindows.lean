-- Window bounds for multiplication by a unit exponential. These declarations were adapted
-- (through LOT o060, session x0227) from LOT o016, session x0179, commit 3f0dd0d,
-- Submission/Obl/br3_measurable_endpoint_sampling/WindowBounds.lean. That code is now accepted
-- as `Submission.Obl.br3_measurable_endpoint_sampling.WindowBounds` (o045); it is imported here
-- and its names are re-exported for the adapted files.
import Submission.Obl.br3_measurable_endpoint_sampling.WindowBounds

namespace Submission.Obl.br3_packet_preliminary_rate.PhaseWindows

export Submission.Obl.br3_measurable_endpoint_sampling
  (norm_iteratedFDeriv_character phaseEnvelope one_le_phaseEnvelope
   norm_iteratedFDeriv_exp_phase_le norm_iteratedFDeriv_window_le)

end Submission.Obl.br3_packet_preliminary_rate.PhaseWindows
