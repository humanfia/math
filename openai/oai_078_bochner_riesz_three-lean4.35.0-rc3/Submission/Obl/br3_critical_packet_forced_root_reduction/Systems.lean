/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Systems.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Interface
import Submission.Obl.br3_packet_preliminary_rate.Systems

/-! The finite systems and growth predicate are the accepted o110 objects. -/
namespace Submission.Obl.br3_critical_packet_forced_root_reduction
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
end Submission.Obl.br3_critical_packet_forced_root_reduction
