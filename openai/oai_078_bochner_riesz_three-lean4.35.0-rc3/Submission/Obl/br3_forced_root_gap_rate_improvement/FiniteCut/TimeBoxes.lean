-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/TimeBoxes.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PhaseEnvelope
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
namespace TimeBoxes
export Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes
  (exponent box center box_bounds center_mem dist_center_le width_le)
end TimeBoxes
namespace PacketSystem
export Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketSystem
  (box_anchor_natural)
end PacketSystem
end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
