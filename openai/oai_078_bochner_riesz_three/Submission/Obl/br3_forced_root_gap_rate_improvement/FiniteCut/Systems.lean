-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/Systems.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Interface
import Submission.Obl.br3_packet_preliminary_rate.Systems

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
export Submission.Obl.br3_packet_preliminary_rate
  (PhaseClass ClassBounds PacketSystem Aperture PacketGrowth)
namespace ClassBounds
export Submission.Obl.br3_packet_preliminary_rate.ClassBounds (Valid)
end ClassBounds
namespace PacketSystem
export Submission.Obl.br3_packet_preliminary_rate.PacketSystem
  (ℓ HP ρ0 ρt σt nt box boxCenter input pairing mass refPos InClass Admissible Compat
    EndpointLaw scoreNat RootBoundedS)
end PacketSystem
end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
