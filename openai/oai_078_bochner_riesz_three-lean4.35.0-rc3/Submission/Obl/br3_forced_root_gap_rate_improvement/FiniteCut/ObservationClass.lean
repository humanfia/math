-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ObservationClass.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PhaseEnvelope
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Atoms
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ShearColors
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.TimeBoxes
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ObservationClass

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
namespace ClassBounds
export Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ClassBounds
  (withCanonicalTests valid_withCanonicalTests)
end ClassBounds
namespace PacketSystem
export Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketSystem
  (atDuration withObservations)
end PacketSystem
export Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
  (canonical_observation_class)
end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
