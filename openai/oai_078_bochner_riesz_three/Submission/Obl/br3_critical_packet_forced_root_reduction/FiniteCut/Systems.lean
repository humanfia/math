import Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut.Interface
import Submission.Obl.br3_packet_preliminary_rate.Systems

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut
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
end Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut
